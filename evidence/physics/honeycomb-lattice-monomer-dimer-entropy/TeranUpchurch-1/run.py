#!/usr/bin/env python3
r"""Rigorous enclosure of the honeycomb lattice monomer-dimer entropy h_hc.

Method (Friedland-Peled transfer-matrix bounds + exact multi-limb Collatz-Wielandt):
  For the toroidal brick-wall honeycomb graph T(2m, 2k) (m >= 1, k >= 2):
    M_per(2m, 2k) = tr((A_m B_m)^k) = tr((W_k W_k^T)^m),
  where A_m = A_0^{\otimes m} (with A_0 the 4x4 odd-column transfer matrix),
  B_m = Pi A_m Pi^{-1} (Pi = 1-bit cyclic shift), and T_k = W_k W_k^T is real
  symmetric positive semidefinite.

  From T_k >= 0:
    1) tr(T_k^{p m}) <= (tr(T_k^m))^p  ==>  h_hc <= ln(rho(A_m B_m)) / (4m).
    2) Log-convexity (Holder's inequality) of m -> tr(T_k^m) gives, for m1 < m2:
         h_hc >= (ln(rho(A_{m2} B_{m2})) - ln(rho(A_{m1} B_{m1}))) / (4 (m2 - m1)).

  Setting C_m = Pi^{-1} A_m >= 0, we have C_m^{2m} = (B_m A_m)^m, so
  rho(A_m B_m) = rho(C_m)^2, giving for m1 = 9, m2 = 10:
    (ln(rho(C_10)) - ln(rho(C_9))) / 2 <= h_hc <= ln(rho(C_10)) / 20.

  Each spectral radius rho(C_m) is certified in exact integer arithmetic via
  Collatz-Wielandt: for any strictly positive integer vector u and w = C_m u,
    P_lo / Q <= w[i] / u[i] <= P_hi / Q  for all i  ==>  P_lo / Q <= rho(C_m) <= P_hi / Q.
  Floating-point power iteration is used only as an untrusted oracle to produce u;
  the matrix-vector product w = C_m u, the positivity of u, the inequalities
  P_lo * u <= Q * w <= P_hi * u, and the logarithm bounds are all checked in exact
  integer / rational arithmetic.
"""

import gc
import json
import sys
from fractions import Fraction
import numpy as np

# Base 2^28 limbs stored in int64:
#   - Max growth of A_0^{\otimes m} is 5^m. For m = 11, 5^11 = 48,828,125,
#     so 5^11 * (2^28 - 1) < 1.32e16 << 2^62 < 2^63 - 1 (no int64 overflow).
#   - Limb-by-limb product (2^28 - 1)^2 < 2^56 << 2^63 - 1 (no int64 overflow).
BASE_BITS = 28
BASE = 1 << BASE_BITS
MASK = BASE - 1


def apply_A_int64(arr: np.ndarray, m: int) -> np.ndarray:
    r"""Exact application of A_m = A_0^{\otimes m} to a nonnegative int64 vector."""
    x = arr.copy()
    for axis in range(m):
        left = 1 << (2 * axis)
        right = 1 << (2 * (m - 1 - axis))
        y = x.reshape(left, 4, right)
        y0 = y[:, 0, :].copy()
        y1 = y[:, 1, :].copy()
        y2 = y[:, 2, :].copy()
        y3 = y[:, 3, :]
        # A_0 = [[2,1,1,1],[1,0,1,0],[1,1,0,0],[1,0,0,0]]
        y[:, 0, :] = (y0 << 1) + y1 + y2 + y3
        y[:, 1, :] = y0 + y2
        y[:, 2, :] = y0 + y1
        y[:, 3, :] = y0
        if int(x.max()) >= (1 << 62) or int(x.min()) < 0:
            raise OverflowError("int64 bound violated in apply_A_int64")
    return x


def apply_pi_inv(arr: np.ndarray, m: int) -> np.ndarray:
    """Cyclic 1-bit right shift Pi^{-1} on index bits (b_0, ..., b_{2m-1})."""
    bits = 2 * m
    return arr.reshape(1 << (bits - 1), 2).T.reshape(-1).copy()


def apply_C_float(v: np.ndarray, m: int) -> np.ndarray:
    """Untrusted float64 oracle for C_m v = Pi^{-1} A_m v."""
    x = v.copy()
    for axis in range(m):
        left = 1 << (2 * axis)
        right = 1 << (2 * (m - 1 - axis))
        y = x.reshape(left, 4, right)
        y0 = y[:, 0, :].copy()
        y1 = y[:, 1, :].copy()
        y2 = y[:, 2, :].copy()
        y3 = y[:, 3, :]
        y[:, 0, :] = 2.0 * y0 + y1 + y2 + y3
        y[:, 1, :] = y0 + y2
        y[:, 2, :] = y0 + y1
        y[:, 3, :] = y0
    return apply_pi_inv(x, m)


def apply_C_exact_limbs(limbs: list[np.ndarray], m: int) -> list[np.ndarray]:
    """Exact application of C_m = Pi^{-1} A_m to a nonnegative multi-limb vector."""
    out = []
    for arr in limbs:
        if int(arr.min()) < 0 or int(arr.max()) >= BASE:
            raise ValueError("Input limb out of canonical range [0, BASE)")
        y = apply_A_int64(arr, m)
        out.append(apply_pi_inv(y, m))
    carry = np.zeros_like(out[0])
    for r in range(len(out)):
        s = out[r] + carry
        out[r] = s & MASK
        carry = s >> BASE_BITS
    while np.any(carry):
        out.append(carry & MASK)
        carry = carry >> BASE_BITS
    return out


def normalize_limbs(limbs: list[np.ndarray], target_limbs: int = 3) -> list[np.ndarray]:
    """Shift a nonnegative multi-limb vector down to target_limbs limbs, keeping > 0."""
    while len(limbs) > 1 and not np.any(limbs[-1]):
        limbs.pop()
    max_top = int(limbs[-1].max())
    total_bits = (len(limbs) - 1) * BASE_BITS + max_top.bit_length()
    target_bits = target_limbs * BASE_BITS - 2
    shift = total_bits - target_bits
    if shift <= 0:
        return limbs
    limb_shift, bit_shift = divmod(shift, BASE_BITS)
    res = limbs[limb_shift:]
    if bit_shift > 0:
        inv_shift = BASE_BITS - bit_shift
        for r in range(len(res) - 1):
            res[r] = (res[r] >> bit_shift) | ((res[r + 1] << inv_shift) & MASK)
        res[-1] = res[-1] >> bit_shift
    zero_mask = np.ones(len(res[0]), dtype=bool)
    for arr in res:
        zero_mask &= (arr == 0)
    if np.any(zero_mask):
        res[0][zero_mask] = 1
    while len(res) > 1 and not np.any(res[-1]):
        res.pop()
    return res


def mul_limbs_by_int(limbs: list[np.ndarray], scalar: int) -> list[np.ndarray]:
    """Exact multiplication of a canonical multi-limb vector by a nonnegative int."""
    assert scalar >= 0
    s_limbs = []
    tmp = scalar
    while tmp > 0:
        s_limbs.append(tmp & MASK)
        tmp >>= BASE_BITS
    if not s_limbs:
        return [np.zeros_like(limbs[0])]
    n = len(limbs[0])
    out = [np.zeros(n, dtype=np.int64) for _ in range(len(limbs) + len(s_limbs))]
    for i, a in enumerate(limbs):
        for j, b in enumerate(s_limbs):
            if b == 0:
                continue
            prod = a * b  # <= (2^28 - 1)^2 < 2^56 << 2^63
            s = out[i + j] + (prod & MASK)
            out[i + j] = s & MASK
            c = (prod >> BASE_BITS) + (s >> BASE_BITS)
            idx = i + j + 1
            while np.any(c):
                s2 = out[idx] + c
                out[idx] = s2 & MASK
                c = s2 >> BASE_BITS
                idx += 1
    while len(out) > 1 and not np.any(out[-1]):
        out.pop()
    return out


def limbs_le(a: list[np.ndarray], b: list[np.ndarray]) -> bool:
    """Exact coordinate-wise check: a[i] <= b[i] for all i."""
    L = max(len(a), len(b))
    n = len(a[0])
    gt = np.zeros(n, dtype=bool)
    lt = np.zeros(n, dtype=bool)
    for r in reversed(range(L)):
        ar = a[r] if r < len(a) else 0
        br = b[r] if r < len(b) else 0
        undecided = ~(gt | lt)
        gt |= undecided & (ar > br)
        lt |= undecided & (ar < br)
    return not bool(np.any(gt))


def get_limb_int(limbs: list[np.ndarray], idx: int) -> int:
    val = 0
    for r in reversed(range(len(limbs))):
        val = (val << BASE_BITS) | int(limbs[r][idx])
    return val


def certify_rho_C(m: int, float_iters: int = 25, exact_iters: int = 7) -> tuple[Fraction, Fraction]:
    """Compute a rigorous rational enclosure [lo, hi] containing rho(C_m)."""
    n = 1 << (2 * m)
    # 1. Untrusted float64 power iteration to obtain a good initial positive vector.
    v = np.ones(n, dtype=np.float64)
    for _ in range(float_iters):
        v = apply_C_float(v, m)
        v /= v.max()
    u_int = np.maximum(1, np.round(v * (1 << 50)).astype(np.int64))
    u = [u_int & MASK, (u_int >> BASE_BITS) & MASK]
    del v, u_int

    # 2. Exact multi-limb power iteration to refine u beyond float64 precision.
    for _ in range(exact_iters):
        u = apply_C_exact_limbs(u, m)
        u = normalize_limbs(u, target_limbs=3)

    # 3. Exact matrix-vector product w = C_m u.
    w = apply_C_exact_limbs(u, m)

    # 4. Verify u[i] > 0 for every coordinate i.
    pos = np.zeros(n, dtype=bool)
    for arr in u:
        assert int(arr.min()) >= 0 and int(arr.max()) < BASE
        pos |= (arr > 0)
    assert bool(np.all(pos)), "Trial vector u must be strictly positive"
    del pos

    # 5. Choose exact candidate rational bounds P_lo / Q and P_hi / Q with Q = BASE^3.
    q_limbs = 3
    Q = BASE ** q_limbs

    uf = np.zeros(n, dtype=np.float64)
    wf = np.zeros(n, dtype=np.float64)
    for r in reversed(range(len(u))):
        uf = uf * BASE + u[r]
    for r in reversed(range(len(w))):
        wf = wf * BASE + w[r]
    ratios = wf / uf
    sample_idx = [int(np.argmin(ratios)), int(np.argmax(ratios)), 0, n - 1]
    del uf, wf, ratios

    qs = [(get_limb_int(w, idx) * Q) // get_limb_int(u, idx) for idx in sample_idx]
    P_lo = min(qs)
    P_hi = max(qs) + 1

    # 6. Rigorous exact-integer verification for ALL 2^(2m) coordinates:
    #    P_lo * u[i] <= Q * w[i] <= P_hi * u[i].
    zero = np.zeros(n, dtype=np.int64)
    w_shifted = [zero] * q_limbs + w

    step = max(1, (P_hi - P_lo) // 8)
    while not limbs_le(mul_limbs_by_int(u, P_lo), w_shifted):
        P_lo -= step
        step *= 2
    assert limbs_le(mul_limbs_by_int(u, P_lo), w_shifted)

    step = max(1, (P_hi - P_lo) // 8)
    while not limbs_le(w_shifted, mul_limbs_by_int(u, P_hi)):
        P_hi += step
        step *= 2
    assert limbs_le(w_shifted, mul_limbs_by_int(u, P_hi))

    del u, w, w_shifted, zero
    gc.collect()
    return Fraction(P_lo, Q), Fraction(P_hi, Q)


def ln_interval_pos(x: Fraction, terms: int = 35) -> tuple[Fraction, Fraction]:
    """Rigorous rational enclosure [lo, hi] containing ln(x) for rational x > 0.

    Uses range reduction x = 2^e * y with y in [1, 2), and
      ln(y) = 2 * sum_{j=0}^{infty} u^{2j+1} / (2j+1),  u = (y-1)/(y+1) in [0, 1/3).
    The tail after `terms` terms is bounded above by 2 u^{2*terms+1} / ((2*terms+1)(1 - u^2)).
    """
    assert x > 0
    e = x.numerator.bit_length() - x.denominator.bit_length()
    y = x / (1 << e) if e >= 0 else x * (1 << (-e))
    while y >= 2:
        y /= 2
        e += 1
    while y < 1:
        y *= 2
        e -= 1
    assert 1 <= y < 2

    def ln_reduced(z: Fraction) -> tuple[Fraction, Fraction]:
        u = (z - 1) / (z + 1)
        u2 = u * u
        pow_u = u
        s = Fraction(0)
        for j in range(terms):
            s += pow_u / (2 * j + 1)
            pow_u *= u2
        lo = 2 * s
        rem = (2 * pow_u) / ((2 * terms + 1) * (1 - u2))
        return lo, lo + rem

    ylo, yhi = ln_reduced(y)
    if e == 0:
        return ylo, yhi
    l2_lo, l2_hi = ln_reduced(Fraction(2))
    if e > 0:
        return ylo + e * l2_lo, yhi + e * l2_hi
    return ylo + e * l2_hi, yhi + e * l2_lo


def decimal_floor(f: Fraction, digits: int) -> str:
    scale = 10 ** digits
    n = (f.numerator * scale) // f.denominator
    s = str(n).rjust(digits + 1, "0")
    return s[:-digits] + "." + s[-digits:]


def decimal_ceil(f: Fraction, digits: int) -> str:
    scale = 10 ** digits
    n = -((-f.numerator * scale) // f.denominator)
    s = str(n).rjust(digits + 1, "0")
    return s[:-digits] + "." + s[-digits:]


def verify_small_cases() -> None:
    """Self-check matching counts from the statement and the toroidal trace duality."""
    # 1. Open brick-wall H(m, n) exact matching counts by direct DP along columns.
    def count_open_H(m: int, n: int) -> int:
        # dp[mask] = ways to match columns 1..j with horizontal edges `mask` going to j+1
        dp = {0: 1}
        for j in range(1, n + 1):
            nxt: dict[int, int] = {}
            # Vertical edges in column j: (i, j)-(i+1, j) for 1 <= i < m with i+j even
            v_edges = [i - 1 for i in range(1, m) if (i + j) % 2 == 0]
            for left_mask, ways in dp.items():
                # Choose right_mask disjoint from left_mask (must be 0 on last column j=n)
                right_masks = [0] if j == n else range(1 << m)
                for right_mask in right_masks:
                    if left_mask & right_mask:
                        continue
                    occ = left_mask | right_mask
                    free_v = sum(
                        1 for r in v_edges if not ((occ >> r) & 1) and not ((occ >> (r + 1)) & 1)
                    )
                    nxt[right_mask] = nxt.get(right_mask, 0) + ways * (1 << free_v)
            dp = nxt
        return dp[0]

    assert count_open_H(1, 2) == 2
    assert count_open_H(2, 3) == 18
    assert count_open_H(2, 5) == 148
    assert count_open_H(4, 4) == 2679

    # 2. Verify M_per(2m, 2k) = tr((A_m B_m)^k) = tr((W_k W_k^T)^m) and C_m^{2m} = (B_m A_m)^m.
    def build_W(k: int) -> np.ndarray:
        dim = 1 << k
        W = np.zeros((dim, dim), dtype=np.int64)
        F = [1, 1]
        for _ in range(2 * k + 2):
            F.append(F[-1] + F[-2])
        cyc_val = F[2 * k] + F[2 * k - 2]
        for x in range(dim):
            for y in range(dim):
                occ = [0] * (2 * k)
                for r in range(k):
                    if (y >> r) & 1:
                        occ[2 * r] = 1
                    if (x >> r) & 1:
                        occ[2 * r + 1] = 1
                if sum(occ) == 0:
                    W[x, y] = cyc_val
                else:
                    first = occ.index(1)
                    prod = 1
                    run = 0
                    for step in range(1, 2 * k + 1):
                        idx = (first + step) % (2 * k)
                        if occ[idx] == 0:
                            run += 1
                        else:
                            prod *= F[run]
                            run = 0
                    W[x, y] = prod
        return W

    for m in (2, 3):
        dim = 1 << (2 * m)
        A = np.zeros((dim, dim), dtype=np.int64)
        B = np.zeros((dim, dim), dtype=np.int64)
        C = np.zeros((dim, dim), dtype=np.int64)
        for col in range(dim):
            e = np.zeros(dim, dtype=np.int64)
            e[col] = 1
            Ae = apply_A_int64(e, m)
            A[:, col] = Ae
            C[:, col] = apply_pi_inv(Ae, m)
            # B = Pi A Pi^{-1}; Pi is inverse of Pi^{-1}
            e_pi_inv = apply_pi_inv(e, m)
            Ae_pi_inv = apply_A_int64(e_pi_inv, m)
            # Apply Pi: shift left by 1 bit
            B[:, col] = Ae_pi_inv.reshape(2, 1 << (2 * m - 1)).T.reshape(-1)
        assert np.array_equal(A, A.T)
        assert np.array_equal(B, B.T)
        AB = A @ B
        BA = B @ A
        if m == 2:
            assert np.array_equal(np.linalg.matrix_power(C, 2 * m), np.linalg.matrix_power(BA, m))
        for k in (2, 3):
            if m == 3 and k == 3:
                continue
            W = build_W(k)
            T = W @ W.T
            tr1 = int(np.trace(np.linalg.matrix_power(AB, k)))
            tr2 = int(np.trace(np.linalg.matrix_power(T, m)))
            assert tr1 == tr2


def main() -> None:
    print("Verifying small brick-wall counts and toroidal trace duality...", file=sys.stderr)
    verify_small_cases()

    print("Certifying rho(C_9) (m=18, dim=2^18)...", file=sys.stderr)
    r9_lo, r9_hi = certify_rho_C(9, float_iters=25, exact_iters=6)
    print(f"  rho(C_9) rel width = {float((r9_hi - r9_lo) / r9_lo):.3e}", file=sys.stderr)

    print("Certifying rho(C_10) (m=20, dim=2^20)...", file=sys.stderr)
    r10_lo, r10_hi = certify_rho_C(10, float_iters=25, exact_iters=6)
    print(f"  rho(C_10) rel width = {float((r10_hi - r10_lo) / r10_lo):.3e}", file=sys.stderr)

    ln9_lo, _ = ln_interval_pos(r9_lo, terms=35)
    _, ln9_hi = ln_interval_pos(r9_hi, terms=35)
    ln10_lo, _ = ln_interval_pos(r10_lo, terms=35)
    _, ln10_hi = ln_interval_pos(r10_hi, terms=35)

    # Lower bound: (ln rho(C_10) - ln rho(C_9)) / 2
    # Upper bound: ln rho(C_10) / 20
    h_lo = (ln10_lo - ln9_hi) / 2
    h_hi = ln10_hi / 20
    assert h_lo < h_hi

    lo_str = decimal_floor(h_lo, 22)
    hi_str = decimal_ceil(h_hi, 22)
    assert Fraction(lo_str) <= h_lo and h_hi <= Fraction(hi_str)

    print(f"Certified interval: [{lo_str}, {hi_str}] (width {float(h_hi - h_lo):.3e})", file=sys.stderr)
    print(json.dumps({"interval": [lo_str, hi_str]}))


if __name__ == "__main__":
    main()
