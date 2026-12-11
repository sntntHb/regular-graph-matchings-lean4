# Regular Graph $k$-Matching Exponential Growth & Petersen 2-Factor in Lean 4 (`arXiv:1112.5632`)

[![Lean 4](https://img.shields.io/badge/Lean-4.36.0_(Init--only)-blue)](https://lean-lang.org/)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)
[![unsolved-science PR #4811](https://img.shields.io/badge/unsolved--science-PR_%234811-brightgreen)](https://github.com/Okidoki9903/unsolved-science/pull/4811)
[![Verify Lean 4](https://github.com/sntntHb/regular-graph-matchings-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/regular-graph-matchings-lean4/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25076082.svg)](https://doi.org/10.5281/zenodo.25076082)

Standalone pure Lean 4 (`v4.36.0`, `Init`-only, zero external imports, zero custom axioms) complete resolution of **Shmuel Friedland's Section 6 non-bipartite $k$-matching exponential growth conjecture** (`arXiv:1112.5632`, *Results and open problems in matchings in regular graphs*, `FORM-21220`) in stronger form for all loopless $r$-regular multigraphs $\theta(k, n, r)$ and hence $\omega(k, n, r)$, together with explicit positive non-bipartite monomer-dimer entropy lower bounds addressing **Section 7 Open Problem 1**.

## Main Results

1. **Petersen's 2-Factor Theorem for Loopless Multigraphs (`petersen_two_factor`):** Proved from first principles via cycle-peeling Eulerian orientation and augmenting-path Hall's Marriage Theorem.
2. **Exact FKM & Unified Binomial Lower Bound (`two_regular_fkm_lower_bound`, `even_regular_fkm_lower_bound`, `regular_fkm_lower_bound`):** Via exact edge-doubling $\phi(k, 2G) = 2^k \phi(k, G)$ and Petersen's 2-Factor Theorem, for every loopless $r$-regular multigraph $G$ ($r \ge 1$) on $N$ vertices and every $k$:

$$
2^k \cdot \phi(k, G) \;\ge\; \mathrm{fkmMin}(N, k) \;\ge\; \binom{\lfloor N/3 \rfloor}{k} 3^k.
$$

3. **Resolution of Friedland's Section 6 Conjecture (`friedland_sec6_exponential_growth`, `friedland_sec6_density_exponential`):** For all $r \ge 1$, $p = a/b \in (0, 2/3)$, and $k \in [pn, \lfloor 2n/3 \rfloor]$:

$$
\omega(k, n, r) \;\ge\; \theta(k, n, r) \;\ge\; \left(\frac{3}{2}\right)^{pn},
$$

yielding an explicit positive non-bipartite monomer-dimer entropy lower bound for all $p \in (0, 2/3]$ (addressing Section 7 Open Problem 1).
4. **Complementary $r$-Dependent Greedy Lower Bound (`greedy_matching_lower_bound`):** Proves $k! \cdot \phi(k, G) \ge \prod_{i=0}^{k-1} (nr - i(2r - 1))$ for all loopless $r$-regular multigraphs on $2n$ vertices.

*Scope note:* Completely disjoint from open PR `#2988` on `Okidoki9903/unsolved-science` (which addresses the minimum $k$-haffnian $\mu_{k,n}$ on $\Psi_{2n}$).

## Files

- [`Form21220.lean`](Form21220.lean) — 3,626-line standalone pure Lean 4 (`Init`-only) formalization (all 10 main theorems audited to `[propext, Classical.choice, Quot.sound]`).
- [`verify_all.py`](verify_all.py) — portable stdlib-only verifier checking all 230 loopless 2-regular multigraph types ($N = 2..16$) and 35 regular multigraphs.
- [`REPORT.md`](REPORT.md) — full literature audit (through Dec 2026), proof overview, and axiom audit.

## Verification

```bash
lean Form21220.lean
python3 verify_all.py
```
