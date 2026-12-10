# Independent Lean 4 Disproof of Uniqueness of Minimum-Surface Integral Boxes (`IntegralBoxUniqueness`)

Independent derivation and pure-kernel Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) formalization of non-uniqueness of minimum-surface integral boxes $(P_{n,k})$ for $k \ge 3$ (and uniqueness for $k = 2$), a question posed by:

- Jonathan Rotgé and Gérald Tenenbaum, *On integral boxes of minimal surface*, [arXiv:2602.02349](https://arxiv.org/abs/2602.02349) (2026) and *Journal of Number Theory* **289** (2026), 85–95, Section 1 (following equation (1.1)).

> **Prior work:** Earlier disproofs were posted before our deposit (2026-12-10 UTC) by Robert Smith ([github.com/robertbsmith/integral-box-uniqueness](https://github.com/robertbsmith/integral-box-uniqueness), commit `cd46b1f1f74798360c37f30d2eee985f9af66460`, 2026-11-29; smaller dimension-3 counterexample $n_0 = 3{,}232{,}819{,}590$ with Lean proof), Yi Yu ([doi:10.5281/zenodo.24889582](https://doi.org/10.5281/zenodo.24889582), 2026-12-06; hand-checkable proof of Smith's $n_0$ and lifting lemmas giving infinitely many non-unique volumes for every $k \ge 3$, after two-prime uniqueness preprints [doi:10.5281/zenodo.24712777](https://doi.org/10.5281/zenodo.24712777) and [doi:10.5281/zenodo.24752193](https://doi.org/10.5281/zenodo.24752193)), and Josh Roberts ([doi:10.5281/zenodo.25026287](https://doi.org/10.5281/zenodo.25026287), 2026-12-09T22:44Z; standalone Lean 4.36.0 dimension-3 disproof deposit, naming no counterexample volume in the record text). This package records our independent derivation and formalization at volume $V = 136{,}541{,}609{,}120$ (distinct from Smith's $n_0$), together with the sharp all-$k \ge 4$ prime-padding threshold $p \ge 3607$ for $V p^{k - 3}$.

## Question and Complete Dimension Dichotomy

Given a dimension $k \ge 2$ and positive integer volume $n \ge 1$, a sorted positive integer tuple $d_1 \le d_2 \le \dots \le d_k$ with $\prod_{i=1}^k d_i = n$ minimizes the box surface area $2 \sum_{i=1}^k \prod_{j \ne i} d_j$ if and only if it minimizes $\operatorname{halfSurfaceArea}(d) = \sum_{i=1}^k \prod_{j \ne i} d_j = n \sum_{i=1}^k 1/d_i$. Rotgé and Tenenbaum recall Tenenbaum's (1976) uniqueness result for $k = 2$, report numerical verification of uniqueness for $k \in \{3, 4, 5\}$ and $n \le 10^8$, and leave the general uniqueness question for $k \ge 3$ open.

This package establishes the sharp dimension dichotomy in pure-kernel Lean 4 (`0 sorry` in `Solution.lean` and all audited library declarations, `0 native_decide`, standard axioms `propext`, `Classical.choice`, `Quot.sound` only):

1. **Exact Disproof and Exact Multiplicity (`not_minimum_surface_box_unique`, `counterexample_dim_three`, `counterexample_dim_three_exact_minimizers`):**
   - At dimension $k = 3$ and volume $V = 136{,}541{,}609{,}120 = 2^5 \cdot 5 \cdot 7 \cdot 17 \cdot 19 \cdot 37 \cdot 101^2$ (strictly above the authors' verified range $n \le 10^8$), the two distinct sorted integral boxes
     $$d_1 = (3838, 5656, 6290) \quad \text{and} \quad d_2 = (4040, 4921, 6868)$$
     both attain the exact minimum half-surface area $S = 81{,}424{,}988$ (surface area $162{,}849{,}976$), and are the exact two minimizers in $\mathrm{SideTuple}(V, 3)$.
2. **Infinitely Many Counterexamples and Sharp Padding Cutoff in Every Dimension $k \ge 3$ (`counterexample_dim_three_prime_scale`, `nonunique_all_dims_infinitely_many`, `padded_boxes_minimal_iff_ge_3607`):**
   - At $k = 3$, for every prime $q > 81{,}424{,}988$, the volume $V q^3$ admits two distinct minimizers $(3838 q, 5656 q, 6290 q)$ and $(4040 q, 4921 q, 6868 q)$ of half-surface $S q^2$.
   - For every dimension $k \ge 4$ and every prime $p$, inserting $k - 3$ copies of $p$ in sorted order into $(3838, 5656, 6290)$ and $(4040, 4921, 6868)$ yields two distinct admissible boxes of volume $V p^{k - 3}$ (given by `paddedEdge`), each of which is a minimizer if and only if $p \ge 3607$ (and for every prime $p \ge 3607$ they are the exact two minimizers; for every prime $p < 3607$, sorting the competitor $(3838, 4040, 4403, 2p, p, \dots, p)$ yields a strictly smaller surface area).
3. **Positive Threshold at $k = 2$ (`unique_dim_two`):**
   - For every positive volume $n \ge 1$ in dimension $k = 2$, the minimum-surface sorted integral rectangle is unique, recovering equation (1.1) of Rotgé and Tenenbaum (2026) and Tenenbaum (1976).
4. **Model Equivalence (`halfSurfaceArea_eq_volume_mul_inv_sum`, `edge_le_volume`):**
   - Certifies $\operatorname{halfSurfaceArea}(d) = n \sum_i 1/d_i$ in $\mathbb{Q}$ for every admissible box and $d_i \le n$ for every positive factorization of $n$.

## Package Layout

- `Challenge.lean`: standalone statement-first specification declaring all definitions (`SideTuple`, `halfSurfaceArea`, `IsAdmissible`, `IsMinimizer`, `boxV`, `boxS`, `boxD1`, `boxD2`, `paddedEdge`) and the 9 compared theorems (`comparator.json`; holds 9 intentional `sorry` specification placeholders per the Palomar Comparator interface).
- `Solution.lean`: re-exports the 9 proved theorems from `IntegralBoxUniqueness`.
- `IntegralBoxUniqueness/Defs.lean`: shared definitions, `Decidable` instances, `edge_le_volume`, and `halfSurfaceArea_eq_volume_mul_inv_sum`.
- `IntegralBoxUniqueness/DimTwo.lean`: proof of `unique_dim_two`.
- `IntegralBoxUniqueness/DimThree.lean`: pure-kernel reflective divisor/pair certificates for $V = 136{,}541{,}609{,}120$ and $V/2 = 68{,}270{,}804{,}560$, proving `counterexample_dim_three`, `counterexample_dim_three_exact_minimizers`, `not_minimum_surface_box_unique`, and `counterexample_dim_three_prime_scale`.
- `IntegralBoxUniqueness/AllDims.lean`: prime-padding lower bounds, 3-variable and 4-variable algebraic AM-GM inequalities, and the sharp prime-padding threshold proof of `nonunique_all_dims_infinitely_many` and `padded_boxes_minimal_iff_ge_3607`.
- `IntegralBoxUniqueness/Sanity.lean`: affirmative, negative, and kernel-bound non-vacuity checks.
- `IntegralBoxUniqueness/Verify.lean`: `#print axioms` audit over the 14 public theorems and lemmas explicitly listed in `IntegralBoxUniqueness/Verify.lean`.

## Prior Work and Antecedents

- Jonathan Rotgé and Gérald Tenenbaum, *On integral boxes of minimal surface*, [arXiv:2602.02349](https://arxiv.org/abs/2602.02349) (2026) and *Journal of Number Theory* **289** (2026), 85–95: formulates problem $(P_{n,k})$, recalls Tenenbaum's (1976) uniqueness in dimension $k = 2$, reports numerical verification for $k \in \{3, 4, 5\}$ and $n \le 10^8$, and leaves uniqueness for $k \ge 3$ open (Section 1, after eq. (1.1)).
- Robert Smith, *Minimum-surface integral boxes are not always unique*, GitHub repository [`robertbsmith/integral-box-uniqueness`](https://github.com/robertbsmith/integral-box-uniqueness), commit `cd46b1f1f74798360c37f30d2eee985f9af66460` (2026-11-29): earlier dimension-3 counterexample $n_0 = 3{,}232{,}819{,}590 = 2 \cdot 3 \cdot 5 \cdot 7^3 \cdot 11 \cdot 13^4$ with boxes $(1183, 1617, 1690)$ and $(1274, 1365, 1859)$ (half-surface $6{,}644{,}911$), Lean proof of `not_minimum_surface_box_unique`, interleaving and at-most-three-prime uniqueness theorems in Lean, and C searches reporting uniqueness for all other $k = 3$, $n \le 10^{10}$ (and $k \le 27$, $n \le 10^8$).
- Yi Yu, *Integral boxes of minimal surface are non-unique in every dimension $k \ge 3$, for infinitely many volumes*, Zenodo preprint (2026-12-06), [doi:10.5281/zenodo.24889582](https://doi.org/10.5281/zenodo.24889582): earlier all-dimension disproof building on Smith's $n_0 = 3{,}232{,}819{,}590$ (with a hand-checkable proof) via prime-padding ($nT$, prime $T > n$) and prime-scaling ($t^k n$, prime $t \nmid n$ at least minimal half-surface) lemmas giving infinitely many volumes with exactly two minimal $k$-boxes for every $k \ge 3$.
- Josh Roberts, *Kernel-Verified Lean 4.36 Disproof of Rotge & Tenenbaum's Integral Box Uniqueness Conjecture (arXiv:2602.02349)*, Zenodo deposit (2026-12-09T22:44Z), [doi:10.5281/zenodo.25026287](https://doi.org/10.5281/zenodo.25026287): earlier Dec. 9 deposit describing a standalone Lean 4.36.0 dimension-3 disproof of `Arxiv.«2602.02349».minimum_surface_box_unique` (API record and `main.tex` consulted; full tarball not executed).
- Yi Yu, *Integral-Box Uniqueness at $p^a q^b$ Holds for $b \le 4$, and for $b \le 2k$ among $q^3$-Free Boxes* (2026-12-01, [doi:10.5281/zenodo.24712777](https://doi.org/10.5281/zenodo.24712777)) and *Rotgé–Tenenbaum Uniqueness Holds for Volumes With at Most Two Distinct Prime Factors* (2026-12-02, [doi:10.5281/zenodo.24752193](https://doi.org/10.5281/zenodo.24752193)): unrefereed Zenodo preprints (AI-produced written proofs, not formalized in Lean; API metadata/abstracts consulted) proving uniqueness for two-prime volumes $p^a q^b$.
- Gérald Tenenbaum, *Sur deux fonctions de diviseurs*, *J. London Math. Soc.* (2) **14** (1976), 521–526 (corrigendum *ibid.* (2) **17** (1978), 212; doi:`10.1112/jlms/s2-14.3.521`): introduces the two-dimensional localized divisor case $k = 2$ (cited via Rotgé and Tenenbaum, 2026, Section 1).
- Kevin Ford, *The distribution of integers with a divisor in a given interval*, *Ann. of Math.* **168** (2008), 367–433 (doi:`10.4007/annals.2008.168.367`): background divisor-distribution estimates for $\sum_{n \le x} \varrho_{2,1}(n)$ (cited via Rotgé and Tenenbaum, 2026, Section 1).
- Dimitris Koukoulopoulos, *Localized factorizations of integers*, *Proc. London Math. Soc.* (3) **101** (2010), no. 2, 392–426 (doi:`10.1112/plms/pdp056`): background localized $k$-factorization counts (cited via Rotgé and Tenenbaum, 2026, Section 3).
- Ahmed El Amine Youmbai, Arman Shamsi Zargar, and Maksym Voznyy, *Partitions into triples with equal products and families of elliptic curves*, [arXiv:2408.13867](https://arxiv.org/abs/2408.13867) (v2, 2025): neighboring-field study of positive integer triples with equal sum and equal product, which map via $(a, b, c) \mapsto (bc, ac, ab)$ to equal-surface, equal-volume cuboids without imposing global surface-area minimality.
- OEIS [A075777](https://oeis.org/A075777) (exact-volume minimum surface area of an integer rectangular solid) and [A400004](https://oeis.org/A400004) (related relaxed volume $\ge n$ variant).

## Formalization Scope and Verification Status

- **Claims formalized in Lean 4:** 9 of 9 claims (`C01`–`C09`) are proved in pure-kernel Lean 4 (`v4.35.0`) and compared against `Challenge.lean` via `comparator.json` (companion archive: `https://mathdiscoveries.org/results/integral-box-uniqueness-refutation`).
- **Axioms:** standard Lean/Mathlib axioms only (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry` in `Solution.lean` and all audited library declarations, zero `native_decide`, zero custom axioms.
- **Disclosure:** Generated and machine-checked by AI systems. No human mathematician has yet refereed the proof.

## Building

```bash
lake exe cache get
lake build IntegralBoxUniqueness Challenge Solution IntegralBoxUniqueness.Sanity
lake env lean IntegralBoxUniqueness/Verify.lean
```

Full Palomar Comparator checking of `Challenge.lean` against `Solution.lean` via `comparator.json` is pinned in `.github/workflows/palomar-preflight.yml` (`PalomarRegistry/PalomarSubmission/.github/workflows/submission.yml@14aa8d6b3c2f14a8540605e37144560b9a00e7e7`, `mode: full`).

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts are reissued on each recertification, so their digests can differ from the printed ones.
