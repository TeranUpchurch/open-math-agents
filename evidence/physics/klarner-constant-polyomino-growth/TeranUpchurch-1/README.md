# Certified Upper Bound for Klarner's Constant ($\lambda \le 4.29445$)

## Result

We certify the rigorous enclosure
$$\lambda \in [4,\; 4.29445],$$
combining the refereed lower bound $\lambda > 4$ of Barequet, Rote and Shalah (2015, 2016) with a new machine-verified upper bound $\lambda \le 4.29445$.

This improves the previously best known upper bounds:
- Barequet and Shalah (2022, refereed): $\lambda \le 4.5252$
- Bui (2025/2026, arXiv:2511.00461): $\lambda \le 4.5238$
- Épi / Bake AI (2026, `BakeLab/Epi-results`, 1,186 patterns): $\lambda \le 4.29569$

Our certificate uses **1,477 pattern types** and **15,921 terms**, verified in exact rational arithmetic (`fractions.Fraction`) with zero floating-point operations in ~1 second on a single CPU core.

---

## Method: Bui's Convolutional Recurrence and Exact Rational Supersolution

Following Bui (arXiv:2511.00461) and extending the 1,186-pattern system of `BakeLab/Epi-results` via sensitivity-guided monotone tree specialization and leaf splitting:

### 1. Pattern generating functions

A *pattern* $P = (\mathrm{occ}, \mathrm{forb})$ consists of finite disjoint subsets $\mathrm{occ}, \mathrm{forb} \subset \mathbb{Z}^2$ with $\mathrm{occ} \neq \emptyset$. Let $\mathcal{F}(P)$ be the set of all finite edge-connected polyominoes $S \subset \mathbb{Z}^2$ such that $\mathrm{occ} \subseteq S$ and $S \cap \mathrm{forb} = \emptyset$, and let
$$F_P(z) = \sum_{S \in \mathcal{F}(P)} z^{|S|} \in \mathbb{Z}_{\ge 0}[[z]].$$

**Goal pattern.** Every fixed polyomino $S$ has a unique lexicographically smallest cell (minimum $x$, then minimum $y$). Translating that cell to $(0, 0)$ places $S$ in $\mathcal{F}(G)$ for any goal pattern $G = (\{(0, 0)\}, \mathrm{forb}_G)$ whose forbidden cells all satisfy $x < 0$ or ($x = 0$ and $y < 0$). Hence $A(n) \le [z^n] F_G(z)$ for all $n \ge 1$.

### 2. Five sound decomposition rules

For any pattern $P = (\mathrm{occ}, \mathrm{forb})$, `run.py` independently verifies a derivation tree built from five elementary rules:

1. **`split` at $c \notin \mathrm{occ} \cup \mathrm{forb}$:**
   $F_{(\mathrm{occ}, \mathrm{forb})}(z) = F_{(\mathrm{occ}, \mathrm{forb} \cup \{c\})}(z) + F_{(\mathrm{occ} \cup \{c\}, \mathrm{forb})}(z)$.
2. **`closed`:**
   If $\mathrm{occ}$ is connected and has no 4-neighbor outside $\mathrm{occ} \cup \mathrm{forb}$, then $\mathcal{F}(P) = \{\mathrm{occ}\}$ and $F_P(z) = z^{|\mathrm{occ}|}$.
3. **`peel` block $B \subsetneq \mathrm{occ}$:**
   If every cell of $B$ has no 4-neighbor outside $\mathrm{occ} \cup \mathrm{forb}$, and all neighbors of $B$ in $\mathrm{occ} \setminus B$ lie in a single connected component of $\mathrm{occ} \setminus B$, then $S \mapsto S \setminus B$ is an injection $\mathcal{F}(\mathrm{occ}, \mathrm{forb}) \hookrightarrow \mathcal{F}(\mathrm{occ} \setminus B,\; \mathrm{forb} \cup B)$, giving $F_P(z) \le z^{|B|} F_{(\mathrm{occ} \setminus B,\; \mathrm{forb} \cup B)}(z)$.
4. **`cut` with dead block $B \subsetneq \mathrm{occ}$, connected groups $G_0, \dots, G_{r-1}$ ($r \ge 2$), and free-neighbor assignments $A_0, \dots, A_{r-1}$:**
   Suppose every cell of $B$ has no 4-neighbor outside $\mathrm{occ} \cup \mathrm{forb}$, the nonempty connected sets $G_0, \dots, G_{r-1}$ partition $\mathrm{occ} \setminus B$, and the sets $A_0, \dots, A_{r-1} \subset \mathbb{Z}^2 \setminus (\mathrm{occ} \cup \mathrm{forb})$ are pairwise disjoint with every $w \in A_i$ adjacent to $G_i$. For any connected $S \in \mathcal{F}(\mathrm{occ}, \mathrm{forb})$, every connected component of $S \setminus B$ intersects $\mathrm{occ} \setminus B$, and the sets $G_i \cup (A_i \cap S)$ are connected and pairwise disjoint. Extending them to a spanning forest of $S \setminus B$ partitions $S \setminus B = S_0 \sqcup \dots \sqcup S_{r-1}$ into $r$ disjoint connected polyominoes with $G_i \cup (A_i \cap S) \subseteq S_i$. Thus $S \mapsto (S_0, \dots, S_{r-1})$ is an injection into $\prod_i \mathcal{F}(G_i,\; \mathrm{forb} \cup B \cup \bigcup_{j \neq i}(G_j \cup A_j))$, yielding
   $$F_P(z) \le z^{|B|} \prod_{i=0}^{r-1} F_{\big(G_i,\; \mathrm{forb} \cup B \cup \bigcup_{j \neq i}(G_j \cup A_j)\big)}(z).$$
5. **`relax` to $Q \in \mathcal{P}$:**
   If an isometry $\sigma \in D_4 \ltimes \mathbb{Z}^2$ satisfies $\sigma(\mathrm{occ}) = \mathrm{occ}_Q$ and $\mathrm{forb}_Q \subseteq \sigma(\mathrm{forb})$, then $F_P(z) \le F_Q(z)$.

### 3. Supersolution theorem and well-foundedness

Evaluating each pattern's derivation tree yields a coefficient-wise inequality
$$F_P(z) \le \Phi_P(z, F(z)) = \sum_{t} z^{k_{P, t}} \prod_{Q \in M_{P, t}} F_Q(z) \qquad (P \in \mathcal{P}).$$
Because `run.py` verifies that the directed graph of zero-power single-child relaxations ($k_{P, t} = 0$, $|M_{P, t}| = 1$) is a **DAG** (acyclic), and every other term either carries a factor $z^{k}$ ($k \ge 1$) or is a product of $r \ge 2$ series with zero constant term ($F_Q(0) = 0$), the coefficient $[z^n] \Phi_P(z, F(z))$ depends only on strictly smaller degrees $< n$ and strictly earlier patterns in topological order.

Therefore, if there exist $\zeta \in \mathbb{Q}_{>0}$ and $u \in \mathbb{Q}_{>0}^{\mathcal{P}}$ such that $\Phi_P(\zeta, u) \le u_P$ for every $P \in \mathcal{P}$, then by induction on $(n, \text{topological rank}(P))$ the partial sums satisfy $\sum_{m=1}^n [z^m] F_P(\zeta) \le u_P$ for all $n \ge 1$. Hence $F_G(\zeta) \le u_G < \infty$, so the radius of convergence of $\sum A(n) z^n$ is at least $\zeta$, proving $\lambda \le 1/\zeta$.

---

## Error Analysis and Independent Verification

`run.py` uses **no floating-point arithmetic whatsoever** — only Python's standard library (`base64`, `collections`, `fractions.Fraction`, `json`, `sys`, `zlib`). On every run it:
1. Decodes the embedded 1,477-pattern certificate (patterns, derivation trees, $\zeta = 20000/85889$, and rational supersolution $u_P = \text{num}_P / 10^{12}$).
2. Verifies the goal pattern has $\mathrm{occ} = \{(0, 0)\}$ and $\mathrm{forb} \subset \{x < 0\} \cup \{x = 0, y < 0\}$.
3. Verifies every `split`, `closed`, `peel`, `cut`, and `relax` step across all 1,477 derivation trees.
4. Verifies via Kahn's topological sort that the graph of $z^0$ `relax` edges is acyclic (DAG).
5. Evaluates $\Phi_P(\zeta, u)$ in exact `Fraction` arithmetic and asserts $\Phi_P(\zeta, u) \le u_P$ for all 1,477 patterns.
6. Outputs `{"interval": ["4", "4.29445"]}`.

## References

- G. Barequet, G. Rote and M. Shalah (2015, 2016), *$\lambda > 4$: an improved lower bound on the growth constant of polyominoes*, ESA 2015 / Commun. ACM 59(7), 88–95.
- G. Barequet and M. Shalah (2022), *Improved upper bounds on the growth constants of polyominoes and polycubes*, Algorithmica 84, 3559–3586, arXiv:1906.11447.
- V. Bui (2025/2026), *A convolutional approach to bounding the number of polyominoes*, arXiv:2511.00461.
- Bake AI / Épi (2026), `BakeLab/Epi-results` (`mathematics/klarner`, commit `97fa6a420f417458e11723c8bceb70f1529e447a`), whose 1,186-pattern system ($\lambda \le 4.29569$) was refined here via monotone tree specialization and leaf splitting to 1,477 patterns ($\lambda \le 4.29445$).
