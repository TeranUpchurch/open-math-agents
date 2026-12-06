# Certified Enclosure for the Honeycomb Lattice Monomer-Dimer Entropy

## Result

We prove the rigorous enclosure
$$h_{\mathrm{hc}} \in [0.581700366379569558,\; 0.581700366379569566]$$
(width $8 \times 10^{-18}$, with `run.py` certifying $[0.58170036637956955864,\; 0.58170036637956956599]$ of width $\approx 7.34 \times 10^{-18}$ in ~12 seconds on one CPU core).

This improves the previously confirmed rigorous bound of Abért, Csikvári and Hubai (2015), $[0.58170036482,\; 0.58170036794]$ (width $3.12 \times 10^{-9}$), by eight orders of magnitude, and agrees with the non-rigorous tensor-network estimate $0.581700366379569 \pm 10^{-15}$ of Li, Liu and Wang (2026).

---

## Mathematical Proof of the Transfer-Matrix Bounds

We adapt the Friedland–Peled (2005) transfer-matrix method (*Adv. Appl. Math.* 34, 486–522) to the brick-wall honeycomb lattice $H(m, n)$.

### 1. Toroidal brick-wall graph and thermodynamic limit

For integers $m \ge 1$ and $k \ge 2$, let $T(2m, 2k)$ be the toroidal brick-wall graph on vertex set $(\mathbb{Z}/2m\mathbb{Z}) \times (\mathbb{Z}/2k\mathbb{Z})$ with:
- horizontal edges $(i, j) - (i, j+1 \bmod 2k)$ for all $i, j$, and
- vertical edges $(i, j) - (i+1 \bmod 2m, j)$ for all $i, j$ with $i + j \equiv 0 \pmod 2$.

Since $2k \ge 4$ and even/odd columns alternate vertical edge parities, $T(2m, 2k)$ is a simple 3-regular graph even for $m = 1$. Let $M_{\mathrm{per}}(2m, 2k)$ be its number of matchings.

Removing the $2m$ horizontal wrap-around edges $(i, 2k)-(i, 1)$ and $k$ vertical wrap-around edges $(2m, j)-(1, j)$ ($j$ even) from $T(2m, 2k)$ yields the open brick-wall graph $H(2m, 2k)$. Every matching of $H(2m, 2k)$ is a matching of $T(2m, 2k)$, and each matching of $T(2m, 2k)$ restricts to a matching of $H(2m, 2k)$ with at most $2^{2m+k}$ preimages:
$$M(2m, 2k) \le M_{\mathrm{per}}(2m, 2k) \le 2^{2m+k} M(2m, 2k).$$
Consequently,
$$\lim_{m, k \to \infty} \frac{\ln M_{\mathrm{per}}(2m, 2k)}{4mk} = \lim_{m, k \to \infty} \frac{\ln M(2m, 2k)}{4mk} = h_{\mathrm{hc}}.$$

### 2. Dual transfer-matrix representations

Slicing $T(2m, 2k)$ along the two coordinate directions gives two exact trace formulas for $M_{\mathrm{per}}(2m, 2k)$:

1. **Row-to-row transfer (symmetric positive semidefinite).**
   Between row $i$ and row $i+1$, there are exactly $k$ vertical edges (at odd $j$ when $i$ is odd, and at even $j$ when $i$ is even). Indexing vertical-edge occupations by $x, y \in \{0, 1\}^k$, an odd row has transfer matrix $W_k \in \mathbb{Z}_{>0}^{2^k \times 2^k}$ where $W_k(x, y)$ counts matchings of the cycle $C_{2k}$ after deleting the even vertices marked by $x$ and the odd vertices marked by $y$. An even row has transfer matrix $W_k^T$. Thus the 2-row transfer matrix is
   $$T_k = W_k W_k^T,$$
   which is real symmetric and **positive semidefinite** (all eigenvalues $\lambda_i \ge 0$), and
   $$M_{\mathrm{per}}(2m, 2k) = \operatorname{tr}(T_k^m) = \sum_{i=1}^{2^k} \lambda_i^m.$$

2. **Column-to-column transfer (Kronecker factored).**
   Between column $j$ and column $j+1$, there are $2m$ horizontal edges, indexed by $x, y \in \{0,1\}^{2m}$. In an odd column, the vertical edges are the $m$ disjoint pairs $(1,2), (3,4), \dots, (2m-1, 2m)$, so the odd-column transfer matrix factors as the Kronecker product
   $$A_m = A_0^{\otimes m}, \qquad A_0 = \begin{pmatrix} 2 & 1 & 1 & 1 \\ 1 & 0 & 1 & 0 \\ 1 & 1 & 0 & 0 \\ 1 & 0 & 0 & 0 \end{pmatrix}.$$
   In an even column, the vertical pairs are shifted by 1 mod $2m$, so the even-column transfer matrix is $B_m = \Pi A_m \Pi^{-1}$ where $\Pi$ is the 1-bit cyclic shift. Thus
   $$M_{\mathrm{per}}(2m, 2k) = \operatorname{tr}\big((A_m B_m)^k\big).$$
   Every entry of $A_m B_m$ is strictly positive (since $(A_m)_{x, 0} \ge 1$ and $(B_m)_{0, y} \ge 1$), so by Perron–Frobenius $\lim_{k \to \infty} \frac{1}{k} \ln \operatorname{tr}((A_m B_m)^k) = \ln \rho(A_m B_m)$.

3. **Reduction to $C_m = \Pi^{-1} A_m$.**
   Set $C_m = \Pi^{-1} A_m \ge 0$. Then $C_m^2 = \Pi^{-2} (\Pi A_m \Pi^{-1}) A_m = \Pi^{-2} B_m A_m$. Since $\Pi^{-2}$ shifts by one pair of rows, it commutes with $A_m$ and $B_m$, and $(\Pi^{-2})^m = I$. Hence $C_m^{2mt} = (B_m A_m)^{mt}$ for all $t \ge 1$, so by Gelfand's spectral radius formula $\rho(A_m B_m) = \rho(B_m A_m) = \rho(C_m)^2$.

### 3. Upper and lower bounds on $h_{\mathrm{hc}}$

Because $T_k = W_k W_k^T$ has eigenvalues $\lambda_i \ge 0$:

- **Upper bound:** For any integers $m, p \ge 1$ and $k \ge 2$,
  $$M_{\mathrm{per}}(2pm, 2k) = \sum_i \lambda_i^{pm} \le \left(\sum_i \lambda_i^m\right)^p = M_{\mathrm{per}}(2m, 2k)^p.$$
  Taking $\frac{1}{4pmk} \ln(\cdot)$ and letting $p, k \to \infty$ yields
  $$h_{\mathrm{hc}} \le \frac{\ln \rho(A_m B_m)}{4m} = \frac{\ln \rho(C_m)}{2m}.$$

- **Lower bound:** For any integers $1 \le m_1 < m_2 < m_3$ and $k \ge 2$, Hölder's inequality with $\theta = \frac{m_3 - m_2}{m_3 - m_1}$ gives $\sum_i \lambda_i^{m_2} \le (\sum_i \lambda_i^{m_1})^\theta (\sum_i \lambda_i^{m_3})^{1-\theta}$, equivalently
  $$\frac{\ln M_{\mathrm{per}}(2m_2, 2k) - \ln M_{\mathrm{per}}(2m_1, 2k)}{4k(m_2 - m_1)} \le \frac{\ln M_{\mathrm{per}}(2m_3, 2k) - \ln M_{\mathrm{per}}(2m_2, 2k)}{4k(m_3 - m_2)}.$$
  Setting $m_3 = k$ and letting $k \to \infty$, the right-hand side converges to $h_{\mathrm{hc}}$ while the left-hand side converges to $\frac{\ln \rho(A_{m_2} B_{m_2}) - \ln \rho(A_{m_1} B_{m_1})}{4(m_2 - m_1)}$. Thus
  $$h_{\mathrm{hc}} \ge \frac{\ln \rho(C_{m_2}) - \ln \rho(C_{m_1})}{2(m_2 - m_1)}.$$

Evaluating at $m_1 = 9$ ($2m_1 = 18$) and $m_2 = 10$ ($2m_2 = 20$) gives:
$$\frac{\ln \rho(C_{10}) - \ln \rho(C_{9})}{2} \le h_{\mathrm{hc}} \le \frac{\ln \rho(C_{10})}{20}.$$

---

## Certification and Error Analysis

No floating-point result is trusted in the proof:

1. **Exact Collatz–Wielandt spectral radius certification.**
   For any nonnegative matrix $M \ge 0$ and strictly positive vector $u > 0$, if $\alpha u \le M u \le \beta u$ entrywise, then $\alpha^t u \le M^t u \le \beta^t u$ for all $t \ge 1$, so by Gelfand's formula $\alpha \le \rho(M) \le \beta$.
   - `run.py` uses `float64` power iteration solely as an untrusted oracle to produce an initial positive integer vector $u$, then refines $u$ with exact multi-limb power iterations.
   - Multi-limb vectors are stored in base $B = 2^{28}$ using `int64` arrays. Applying $A_m = A_0^{\otimes m}$ multiplies entries by at most $5^m$; for $m = 11$, $5^{11} (2^{28} - 1) < 1.32 \times 10^{16} < 2^{62}$, and limb-by-limb products satisfy $(2^{28} - 1)^2 < 2^{56} < 2^{63}$, so `int64` overflow is mathematically impossible (and runtime assertions enforce $[0, 2^{62})$ at every step).
   - After computing $w = C_m u$ exactly, `run.py` verifies $u_i > 0$ and the exact integer inequalities $P_{\mathrm{lo}} u_i \le Q w_i \le P_{\mathrm{hi}} u_i$ (with $Q = B^3 = 2^{84}$) across **all** $2^{2m}$ coordinates simultaneously, certifying $\rho(C_m) \in [P_{\mathrm{lo}}/Q,\; P_{\mathrm{hi}}/Q]$.

2. **Exact rational logarithm enclosure.**
   For any positive rational $x$, `ln_interval_pos(x, terms=35)` reduces $x = 2^e y$ with $y \in [1, 2)$, sets $u = \frac{y-1}{y+1} \in [0, 1/3)$, and evaluates $S_N(u) = 2 \sum_{j=0}^{N-1} \frac{u^{2j+1}}{2j+1}$ in exact `fractions.Fraction` arithmetic. Since all series terms are nonnegative,
   $$S_N(u) \le \ln(y) \le S_N(u) + \frac{2 u^{2N+1}}{(2N+1)(1 - u^2)}.$$
   At $N = 35$, the tail bound is $< 10^{-33}$.

3. **Directed rounding and self-checks.**
   The final rational endpoints are rounded strictly downward (`decimal_floor`) and strictly upward (`decimal_ceil`) to 22 decimal places, verified by `Fraction(lo_str) <= h_lo` and `h_hi <= Fraction(hi_str)`. On startup, `run.py` also verifies the statement's small open-graph matching counts ($M(1,2)=2, M(2,3)=18, M(2,5)=148, M(4,4)=2679$) and the toroidal trace duality $\operatorname{tr}((A_m B_m)^k) = \operatorname{tr}((W_k W_k^T)^m)$ on small tori.

## References

- S. Friedland and U. N. Peled (2005), *Theory of Computation of Multidimensional Entropy with an Application to the Monomer-Dimer Problem*, Advances in Applied Mathematics 34(3), 486–522.
- M. Abért, P. Csikvári and T. Hubai (2015), *Matching measure, Benjamini-Schramm convergence and the monomer-dimer free energy*, J. Stat. Phys. 161, 16–34, arXiv:1405.6740.
- Li, Liu and Wang (2026), *Tensor network investigation of the monomer-dimer model on the honeycomb lattice*, arXiv:2609.07899.
