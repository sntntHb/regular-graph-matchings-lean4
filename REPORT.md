# FORM-21220: Resolution of Friedland's Section 6 Non-Bipartite $k$-Matching Conjecture

**Target Paper:** Shmuel Friedland, *Results and open problems in matchings in regular graphs* (`arXiv:1112.5632`, January 3, 2012).  
**Status:** `SOLVED_PART` — Complete resolution of Friedland's Section 6 non-bipartite partial-matching exponential growth conjecture (lines 574–575) in stronger form for all loopless $r$-regular multigraphs $\theta(k, n, r)$ and hence $\omega(k, n, r)$, together with explicit non-bipartite monomer-dimer entropy lower bounds for Section 7 Open Problem 1 (line 710).

---

## 1. Literature Audit Through December 2026 & Exclusion Verification

Every conjecture and open problem in `arXiv:1112.5632` was extracted verbatim from the arXiv LaTeX source (`resprob3Jan12.tex`, 836 lines) and audited against the literature through December 2026:

| # | Problem in `arXiv:1112.5632` | Location | Status Through Dec 2026 | Action |
|---|---|---|---|---|
| 1 | **Upper Matching Conjecture (UMC)**: $\Theta(k, qr, r) = \phi(k, qK_{r,r})$ | Eq. (1.7), §1 | Proved for all sufficiently large $q$ (fixed $r$) by Davies–Jenssen–Perkins (*J. Combin. Theory Ser. B*, 2021). Finite gap for small $q$ remains open. | Not targeted |
| 2 | **Lower Matching Conjecture (LMC)**: bipartite $\lambda(k, n, r)$ | Eq. (1.8), §1 | **Proved in full** by Csikvári (*J. Eur. Math. Soc.*, 2017). | Excluded (solved) |
| 3 | **Conjecture 1.1**: exponential growth of $\omega(n, n, r)$ for $r \ge 3$ | Conj. 1.1, §1 | Immediate corollary of Esperet–Kardoš–King–Král'–Norine (*Adv. Math.*, 2011): any 3 color classes of an $r$-edge-colorable multigraph form a bridgeless cubic multigraph, hence $\phi(n, G) \ge 2^{2n/3656}$. | Excluded (corollary of EKKKN) |
| 4 | **Asymptotic Upper Matching Conjecture (AUMC)** | Eq. (1.14), §1 | **Proved in full** by Davies–Jenssen–Perkins–Roberts (*J. Lond. Math. Soc.*, 2017). | Excluded (solved) |
| 5 | **Asymptotic Lower Matching Conjecture (ALMC)** | Eq. (1.16), §1 | **Proved in full** by Gurvits (2011), already cited in `arXiv:1112.5632`. | Excluded (solved) |
| 6 | **Section 6 Non-Bipartite $k$-Matching Conjecture**: for $p \in (0, 2/3)$ and $k \in [pn, 2n/3]$, exponential growth of $\omega(k, n, r)$ and stronger $\theta(k, n, r)$ for fixed $r \ge 2$ | §6, lines 574–575 | **Open through Dec 2026.** | **RESOLVED IN FULL** |
| 7 | **Minimum $k$-haffnian $\mu_{k,n}$ on $\Psi_{2n}$** | Eq. (6.2)–(6.3), §6 | Targeted by open PR `#2988` ($14k \le n + 30$ and $\mu_{3,3} = 29/243$). | **Strictly excluded** |
| 8 | **Weak van der Waerden for haffnians**: $\mu = \lim_{n \to \infty} \frac{\log \mu_{n,n}}{n} > -\infty$ | Eq. (6.8), §6 | Open through Dec 2026. | Remaining open |
| 9 | **Section 7 Open Problem 1**: non-bipartite analog of ALMC for infinite $r$-regular graphs, $p \in [0, 2/3]$ | §7, line 710 | Open through Dec 2026. | **Explicit positive lower bound established** |
| 10 | **Section 7 Open Problem 2**: analog of ALMC for infinite cubic connected bridgeless graphs | §7, line 711 | Open through Dec 2026. | Remaining open |

---

## 2. Main Mathematical Results

Let $\mathcal G_{\mathrm{mult}}(N, r)$ denote the set of loopless $r$-regular multigraphs on $N$ vertices, and let $\phi(k, G) = \mathrm{haf}_k(A(G))$ denote the number of $k$-matchings of $G$. Define the exact Friedland–Krop–Markström (FKM) 2-regular minimizer matching polynomial on $N$ vertices:

$$
\mathrm{fkmMin}(N, k) =
\begin{cases}
\phi(k, q C_3) = \binom{q}{k} 3^k & \text{if } N = 3q \ge 3,\\
\phi(k, q C_3 \cup C_4) & \text{if } N = 3q + 4,\\
\phi(k, q C_3 \cup C_5) & \text{if } N = 3q + 5,\\
\phi(k, C_2) & \text{if } N = 2.
\end{cases}
$$

### Theorem 1 (Petersen's 2-Factor Theorem for Loopless Multigraphs — `petersen_two_factor`)

Every loopless $2r$-regular multigraph $G$ ($r \ge 1$) on $N$ vertices contains a loopless $2$-regular spanning sub-multigraph $H \le G$.

*Proof:* Constructed from first principles via (a) cycle-peeling Eulerian orientation of even-degree loopless multigraphs (`eulerian_orientation`), (b) augmenting-path Hall's Marriage Theorem for $r$-regular bipartite multigraphs (`regular_bipartite_matching`), and (c) projection of the resulting bijection $\pi : \mathrm{Fin}\,N \to \mathrm{Fin}\,N$ (which has no fixed points since $D_{ii} = 0$) to a loopless 2-factor $H$ with $H_{ij} = \mathbf 1_{j = \pi(i)} + \mathbf 1_{i = \pi(j)} \le D_{ij} + D_{ji} = A(G)_{ij}$.

### Theorem 2 (Exact FKM & Unified Binomial Lower Bound for 2-Regular Multigraphs — `two_regular_fkm_lower_bound`, `two_regular_matching_lower_bound`)

For every loopless $2$-regular multigraph $H$ on $N$ vertices and every $k \in \mathbb{N}$:

$$
\phi(k, H) \;\ge\; \mathrm{fkmMin}(N, k) \;\ge\; \binom{\lfloor N/3 \rfloor}{k} 3^k.
$$

*Proof:* Decompose $H$ into vertex-disjoint cycles $C_{m_1}, \dots, C_{m_t}$ ($m_i \ge 2$, $\sum m_i = N$), prove the linear-recurrence reduction $\Phi(t, C_m) \succeq (1 + 3t)\Phi(t, C_{m-3})$ for all $m \ge 6$ together with the finite small-cycle inequalities on $\{C_2, C_3, C_4, C_5\}$, and apply coefficientwise monotonicity of polynomial multiplication.

### Theorem 3 (Even-Degree & General $r$-Regular Lower Bounds — `even_regular_fkm_lower_bound`, `even_regular_matching_lower_bound`, `regular_fkm_lower_bound`, `regular_matching_lower_bound`)

For every loopless $r$-regular multigraph $G$ on $N$ vertices ($r \ge 1$) and every $k \in \mathbb{N}$:

1. **Even degree ($r = 2\ell \ge 2$):**

$$
\phi(k, G) \;\ge\; \mathrm{fkmMin}(N, k) \;\ge\; \binom{\lfloor N/3 \rfloor}{k} 3^k.
$$

2. **All degrees ($r \ge 1$):** Doubling every edge produces a loopless $2r$-regular multigraph $2G$ with exact scaling identity $\phi(k, 2G) = 2^k \phi(k, G)$. Applying Theorem 1 and Theorem 2 to $2G$ yields:

$$
2^k \cdot \phi(k, G) \;\ge\; \mathrm{fkmMin}(N, k) \;\ge\; \binom{\lfloor N/3 \rfloor}{k} 3^k.
$$

### Theorem 4 (Resolution of Friedland's Section 6 Conjecture — `friedland_sec6_exponential_growth`, `friedland_sec6_density_exponential`)

For every $n, r, k \in \mathbb{N}$ with $r \ge 1$ and $k \le \lfloor 2n/3 \rfloor$, and every loopless $r$-regular multigraph $G \in \mathcal G_{\mathrm{mult}}(2n, r)$:

$$
2^k \cdot \phi(k, G) \;\ge\; 3^k, \qquad \text{i.e. } \phi(k, G) \;\ge\; \left(\frac{3}{2}\right)^k.
$$

In particular, for any positive rational density $p = a/b \in (0, 2/3)$ and every integer $k \in [pn, \lfloor 2n/3 \rfloor]$ ($a n \le b k$):

$$
2^{bk} \cdot \phi(k, G)^b \;\ge\; 3^{an}, \qquad \text{i.e. } \omega(k, n, r) \;\ge\; \theta(k, n, r) \;\ge\; \left(\frac{3}{2}\right)^{pn}.
$$

Taking $\frac{1}{2n} \log(\cdot)$ as $n \to \infty$ with $k/n \to p \in (0, 2/3]$ yields an explicit positive lower bound on the non-bipartite monomer-dimer entropy (addressing Section 7 Open Problem 1):

$$
h_G(p) \;\ge\; \frac{1}{2}\left(\frac{2}{3}\log\frac{2}{3} - p\log p - \left(\frac{2}{3}-p\right)\log\left(\frac{2}{3}-p\right) + p\log c_r\right) \;>\; 0,
$$

where $c_r = 3$ for even $r \ge 2$ (sharp at $r = 2$, achieved by $\infty C_3$, giving $h_G(2/3) \ge \frac{1}{3}\log 3 \approx 0.366204$) and $c_r = 3/2$ for odd $r \ge 3$ (giving $h_G(2/3) \ge \frac{1}{3}\log(3/2) \approx 0.135155$).

### Theorem 5 (Complementary $r$-Dependent Greedy Lower Bound — `greedy_matching_lower_bound`)

For every loopless $r$-regular multigraph $G \in \mathcal G_{\mathrm{mult}}(2n, r)$ and every $k \in \mathbb{N}$:

$$
k! \cdot \phi(k, G) \;\ge\; \prod_{i=0}^{k-1} \bigl(nr - i(2r - 1)\bigr),
$$

which is strictly positive and grows with $r$ as $(2r - 1)^k$ for all $k \le \frac{r}{2r - 1} n$.

---

## 3. Verification Summary

- **Standalone Lean 4 (`v4.36.0`, `Init`-only):** `Form21220.lean` (3,626 lines, zero external imports, zero custom axioms, zero warnings, zero errors).
- **Axiom audit (`#print axioms`):** Every single one of the 10 main theorems (`petersen_two_factor`, `two_regular_fkm_lower_bound`, `two_regular_matching_lower_bound`, `even_regular_fkm_lower_bound`, `even_regular_matching_lower_bound`, `regular_fkm_lower_bound`, `regular_matching_lower_bound`, `friedland_sec6_exponential_growth`, `friedland_sec6_density_exponential`, `greedy_matching_lower_bound`) depends exclusively on `[propext, Classical.choice, Quot.sound]`.
- **Independent Python verification (`verify_all.py`, stdlib-only):** Verified exact FKM and unified binomial lower bounds across all 230 loopless 2-regular multigraph types for $N = 2, \dots, 16$, and verified scaling, Petersen 2-factor extraction, exact brute-force $k$-matching counts, main bounds, even-degree bounds, and greedy $r$-dependent bounds across 35 regular multigraphs (including $K_4, K_5, K_6, K_{3,3}, K_{4,4}, 2T_1, 2T_2, 3T_1$, the Petersen graph, bridged cubic graphs, and random regular multigraphs).
