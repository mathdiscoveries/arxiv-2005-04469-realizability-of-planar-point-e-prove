# Planar Angle Realizability on Fixed Branches and from a Single Fan (Lean 4)

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Overview

Pure-kernel Lean 4 (`v4.35.0` + targeted Mathlib imports) formalization resolving Conjecture 1
of Frederike Dümbgen, Majed El Helou, and Adam Scholefield (*"Realizability of Planar Point
Embeddings from Angle Measurements"*, `arXiv:2005.04469v1`, §4.4) on fixed reference branches
and establishing complete reference-free criteria from a single planar fan, uniform four-set
hub budgets, exact four-point branch-code classification, directed circular-order propagation,
and a reduced semicircular middle-comparison criterion.

**Form of the linear system.** Conjecture 1 states its single-point equations as sums of adjacent
angles along arcs. The compared theorems take them in the signed form `(S)` (`SatisfiesS` in
`Challenge.lean`), with one equation for each vertex and each triple of its neighbors. The
companion paper argues in prose, in its section on single-point equivalence, that the two
descriptions agree. That step is not formalized here.

`Solution.lean` and the audited library modules under `PlanarAngleRealizability/` prove all `9`
compared theorems (`C1`–`C9`) with `0 sorry`, `0 native_decide`, `0` external hypotheses, and
only Lean's three standard axioms `{propext, Quot.sound, Classical.choice}`. Independent
Palomar Comparator verification of `Solution.lean` against `Challenge.lean` runs in the Palomar
submission pipeline after submission; `Challenge.lean` intentionally holds the standalone
theorem specifications with `sorry` placeholders by design of the Comparator interface.

## Main Results (`9/9` Compared Core Theorems, Theorems 1–9 / `C1`–`C9`)

The nine Lean theorem declarations correspond one-to-one to **Theorems 1–9** (`C1`–`C9`) of the companion paper. The declaration names (`theorem1_part1_…` to `theorem4_part2_…`) and the library docstrings keep the numbering of `sources/target.md`, which groups the same nine results into four theorems: its Theorem 1 is `C1`–`C4`, Theorem 2 is `C5`, Theorem 3 is `C6`–`C7`, and Theorem 4 is `C8`–`C9`.

- **Theorem 1 (`C1`, `SinglePoint.lean` — `theorem1_part1_reference_conjecture`):** For every `N ≥ 3`, every noncollinear reference `p_ref`, every root `r`, and every choice of one ordering per four-set, the linear system `(S) + (T_r)` together with the sine-law equations `(5)` holds if and only if there is a planar realization with chirotope `chirotope p_ref`, unique up to similarity (including reflection). Existence of a passing branch is equivalent to unrestricted planar realizability, and sufficiency holds for arbitrary alternating `±1` signs `χ` without presupposing realizability.
- **Theorem 2 (`C2`, `SinglePoint.lean` — `theorem1_part2_pivot_cycle_span`):** The linear system `(S) + (T_r)` implies all triangle sums `(T)` and makes all four hub choices on every four-set equivalent as zero tests. For any pivot `o`, tests on `{o} ∪ t` (`t ∈ J ⊆ C(W, 3)`) suffice for all inputs on a branch if and only if the oriented boundaries of `J` span the real cycle space of `K_W`; the minimum size is `C(N - 2, 2)`, attained by all triangles through a fixed `s ∈ W`, and any non-spanning subset admits false positives arbitrarily close to every realization on that branch.
- **Theorem 3 (`C3`, `RankAffine.lean` — `theorem1_part3_rank_and_affine_hull`):** On any reference branch, `M = N * C(N - 1, 2)` and the linear rank is `L = N * C(N - 2, 2) + C(N - 1, 2) = M - C(N, 2) + 1`. The affine hull of realizable tables on the branch inside any `ε`-neighborhood of `p_ref` equals the entire affine solution space of `A_χ θ = b_χ`.
- **Theorem 4 (`C4`, `RankAffine.lean` — `theorem1_part4_clockwise_ambiguity`):** At `N = 4`, `twinConfig1 = ((0,0),(9,0),(0,9),(3,3))` and `twinConfig2 = ((0,0),(0,9),(3,3),(9,0))` share identical directed circular neighbor lists yet have distinct branch codes (`444*` vs `33*3`); the affine hull of the union of their branches is exactly `(T)`, and `witnessTablePi6` satisfies `(T)` and a four-set sine-law test without being realizable.
- **Theorem 5 (`C5`, `SingleFan.lean` — `theorem2_rank_criterion_and_local_sharpness`):** `ker B` is the 1D space of constant vectors and `ker Bᵀ` has dimension `R = 2 * C(N, 3) - C(N, 2) + 1 = C(N - 2, 2) + 2 * C(N - 1, 3)` with explicit basis `explicitBasisHubs o s`. Under `SingleFanAssumptions o θ`, realizability is equivalent to `logSineDiffVec θ ∈ range B`, and a hub collection `Q` guarantees realizability iff `testRank Q = R`. Fixing the fan at `o` of any realizable `p₀`, explicit real-analytic (`C^ω`, in particular `C^∞`) triangular charts show the passing locus has codimension `r(Q)` and the realizable locus has codimension `R - r(Q)` inside it (the compared statement writes `ContDiffOn ℝ ⊤` for both charts; in the pinned Mathlib the smoothness exponent has type `WithTop ℕ∞`, so `⊤` is `ω`, real-analytic, while `C^∞` would be the exponent `((⊤ : ℕ∞) : WithTop ℕ∞)`); when `r(Q) < R`, arbitrarily close fixed-fan false positives fail realization in every Euclidean dimension `ℝ^d`.
- **Theorem 6 (`C6`, `HubBudgets.lean` — `theorem3_uniform_hub_budgets`):** For `N ≥ 4` and `1 ≤ k ≤ 4`, the maximum rank achievable with at most `k` hubs per four-set is `min(R, k * C(N, 4))`, giving exact threshold budgets `3` (`N = 4, 5`), `2` (`6 ≤ N ≤ 9`), and `1` (`N ≥ 10`); every 3-hub choice suffices globally, while deficient 2-hub choices exist for every `N ≥ 4`.
- **Theorem 7 (`C7`, `FourPoint.lean` — `theorem3_four_point_branches_and_local_radius`):** At `N = 4` with all four fans and `(T)`, every distinct pair of hubs admits false positives while any 3 hubs suffice; locally around any realizable `θ₀` with margin `δ`, any single hub suffices within `‖θ - θ₀‖_∞ < 2δ/3`; among the `4^4 = 256` branch codes, exactly `37` are feasible (`7` reference codes of rank `7`, each realized by a noncollinear configuration, and `30` further codes of rank `8`, each in the `S₄`-orbit of `2311` or `2341`); and `witnessTablePi6` (code `3142`) passes hubs `0, 1`, fails `2, 3`, and fails `A_χ θ = b_χ` for every noncollinear `p_ref` and every `r`. For the `30` further codes the compared statement gives only the rank and the orbit. That no noncollinear configuration has one of these codes is not part of it; it follows by applying three separate library lemmas in `FourPoint.lean` to the realized angle table: `branchCodeOf4_mem_ref`, `satisfiesS_iff_branchCodeOf4` and `branchCode4_unique`.
- **Theorem 8 (`C8`, `CircularAndMiddle.lean` — `theorem4_part1_circular_orders`):** Four-point directed circular orders distinguish convex quadrilaterals from interior-point triangles and fix the CCW hull cycle; an extreme vertex `v` with bounding hull neighbors `(u, w)` and fourth extreme vertex `x` determines the entire chirotope from circular lists alone; unsigned short-arc additivity characterizes sector membership; `twinConfig1` and `twinConfig2` share circular orders but have different chirotopes; and there exist a valid four-point table satisfying `(T)` and passing hubs `0, 1`, and independent planar fans for it with the circular orders of a convex quadrilateral, for which the convex short-arc equation at vertex `1` fails. The compared statement asserts only that such a table exists; the proof in `CircularAndMiddle.lean` uses `witnessTablePi6`.
- **Theorem 9 (`C9`, `CircularAndMiddle.lean` — `theorem4_part2_middle_comparison_and_spanning_trees`):** Under `SingleFanAssumptions v θ` with a semicircular ordered fan `ord`, realizability is equivalent to the `C(N - 2, 2)` star hub tests at `v` plus the triple inequalities `(M)`. Every noncollinear configuration has an extreme semicircular vertex `v`; with fans at all vertices, in addition to the `C(N - 2, 2)` star hub tests at `v`, it suffices to test the middle comparison `U_b ≤ A_b` on any connected bipartite spanning tree of size `N - 3` at each of the `N - 3` interior positions (`(N - 3)^2` middle comparisons total).

## Definition Domain Conventions

The Lean specifications in `Challenge.lean` follow these explicit domain conventions:

1. **Strict open-interval angles (`IsValidAngleData`) and general position (`NoThreeCollinear`):**
   Following §3.1 of `arXiv:2005.04469v1`, angles lie strictly in `(0, π)` and no three points
   are collinear (which for `N ≥ 3` implies all points are distinct). `angleAt θ i j k` returns
   `0` as a totalized default when `i, j, k` are not pairwise distinct; every compared theorem
   evaluates `angleAt` exclusively on distinct triples.
2. **Similarities include reflections (`SimilarConfigs`):** `Q : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)` ranges
   over all orthogonal linear maps (`dot2 (Q u) (Q v) = dot2 u v`), matching §3.1 of
   `arXiv:2005.04469v1`.
3. **Natural-number arithmetic (`Choose` and `N - 3`):** All binomial counts and dimension
   formulas are guarded by `3 ≤ N` (or `4 ≤ N` for `C6` and `C8` part 2) and avoid underflow
   on every theorem statement (e.g., `L + N.choose 2 = M + 1` in `C3`).
4. **Conventions for `BranchCode4` and `offDiagAngle4`:** In 0-based `Fin 4` indexing, `code i = i`
   encodes the star symbol `*` (`s_i = 2π`) and `code i = j ≠ i` encodes middle ray `j`
   (`s_i = 2 x_{ij}`), matching 1-based symbols `2143, 3412, 4321, *111, 2*22, 33*3, 444*` and
   the `3142` witness `![2, 0, 3, 1]`.

## Verification

- `lake build PlanarAngleRealizability Challenge Solution PlanarAngleRealizability.Sanity`
- `lake env lean PlanarAngleRealizability/Verify.lean` (audits all explicitly listed library
  declarations for standard axioms only)
- `PlanarAngleRealizability/Sanity.lean` tests public definitions in `Challenge.lean`
  (affirmative and negative named theorems), provides `9` concrete instantiation checks (`inst_C1`–`inst_C9`),
  and provides `6` canonical hypothesis-satisfiability witnesses (`hyp_*`) for the outer-binder-carrying
  compared theorems (`C1`, `C2`, `C3`, `C5`, `C6`, `C9`; `C4`, `C7`, `C8` are binder-free).
- `PlanarAngleRealizability/BARRIERS.md` records scope boundaries (`0` outside-Lean barriers).

## Prior Work and Antecedents

- **Frederike Dümbgen, Majed El Helou, and Adam Scholefield**, *"Realizability of Planar Point Embeddings from Angle Measurements"* (`https://arxiv.org/abs/2005.04469`, `arXiv:2005.04469v1`, Proc. IEEE ICASSP 2020, 5710–5714, `DOI:10.1109/ICASSP40776.2020.9053903`) — Formulates the planar angle realizability linear and sine-law constraints (§§3.1, 4.1–4.4) and poses Conjecture 1. Verified from the full open-access arXiv preprint PDF.
- **Luis Felipe Prieto-Martínez**, *"A Solution to Two Old Problems by Menger Concerning Angle Spaces"* (*Mediterr. J. Math.* **19**(4) (2022), Art. 194, `DOI:10.1007/s00009-022-02092-5`, Zbl 1496.51005; open-access preprint `https://arxiv.org/abs/2011.12152`, `arXiv:2011.12152v3`, 2021) — Solves Menger's problems on conformal embeddability of angle spaces via four-point distance compatibility (Lemma 5, Theorem 6, Proposition 7(c) `(EC3)`/`(EC4)`), planar adjacent-angle tests via cosine Gram determinants (Theorem 9, Eq. (11)), and generalization to `E^n` (§5); contrasted with our fixed-branch single-hub reduction, cycle-space basis, single-fan rank, uniform budgets, and spanning-tree tests. Full open-access arXiv preprint read verbatim; paywalled Springer PDF unread.
- **Oswin Aichholzer, Jean Cardinal, Vincent Kusters, Stefan Langerman, and Pavel Valtr**, *"Reconstructing Point Set Order Types from Radial Orderings"* (*Internat. J. Comput. Geom. Appl.* **26**(3–4) (2016), 167–184, `DOI:10.1142/S0218195916600037`; preliminary version in ISAAC 2014; open-access preprint `https://publications.ist.tugraz.at/files/publications/geometry/acklv-rpsot.pdf`) — Studies reconstruction of point-set order types from directed circular neighbor lists. Open-access author preprint inspected.
- **Oswin Aichholzer, Vincent Kusters, Wolfgang Mulzer, Alexander Pilz, and Manuel Wettstein**, *"An Optimal Algorithm for Reconstructing Point Set Order Types from Radial Orderings"* (*Internat. J. Comput. Geom. Appl.* **27**(1–2) (2017), 57–83, `DOI:10.1142/S0218195917600044`; preprint `https://arxiv.org/abs/1507.08080`) — Optimal linear-time order-type reconstruction from directed radial systems. Open-access arXiv preprint abstract and introduction inspected.
- **Giuseppe Di Battista and Luca Vismara**, *"Angles of Planar Triangular Graphs"* (`https://doi.org/10.1137/S0895480194264010`, *SIAM J. Discrete Math.* **9**(3) (1996), 349–359, Zbl 0862.05033) — Characterizes angle assignments on a fixed planar triangulation via linear and wheel sine-law conditions. Abstract, zbMATH review, and secondary citation in `arXiv:2005.04469v1` inspected; paywalled SIAM full text not read.
- **Liangming Chen, Ming Cao, and Chuanjiang Li**, *"Angle Rigidity and Its Usage to Stabilize Multiagent Formations in 2-D"* (*IEEE Trans. Autom. Control* **66**(8) (2021), 3667–3681, `DOI:10.1109/TAC.2020.3025539`; preprint `https://arxiv.org/abs/1908.01542`) — Develops planar angle rigidity and formation stabilization rather than global angle-table realizability. Open-access arXiv preprint abstract and introduction inspected.
- **Gangshan Jing, Changhuang Wan, and Ran Dai**, *"Angle-Based Sensor Network Localization"* (*IEEE Trans. Autom. Control* **67**(2) (2022), 840–855, `DOI:10.1109/TAC.2021.3061980`; preprint `https://arxiv.org/abs/1912.01665`, 2021) — Studies angle-based localization and uniqueness up to similarity. Open-access arXiv preprint abstract and introduction inspected.
- **Jinpeng Huang, Gangshan Jing, Kai Zhao, and Yongduan Song**, *"Equivalent Graphical Conditions for Angle Rigidity and Angle-Based Network Localization"* (`https://arxiv.org/abs/2611.02764`, 2026) — Establishes equivalence between angle constraints and bearing constraints for rigidity and localization. Open-access arXiv preprint abstract and introduction inspected.
- **Paul Balister, Béla Bollobás, Zoltán Füredi, Imre Leader, and Mark Walters**, *"Subtended Angles"* (`https://arxiv.org/abs/1502.07869`, 2015) — Studies extremal bounds for point sets realizing prescribed subtended angles. Open-access arXiv preprint abstract and introduction inspected.
- **Ivan Dokmanić, Reza Parhizkar, Juri Ranieri, and Martin Vetterli**, *"Euclidean Distance Matrices: Essential Theory, Algorithms, and Applications"* (*IEEE Signal Process. Mag.* **32**(6) (2015), 12–30, `DOI:10.1109/MSP.2015.2398954`; preprint `https://arxiv.org/abs/1502.07541`) — Classical Euclidean distance matrix realizability framework motivating the inner-angle analogue. Open-access arXiv preprint abstract and introduction inspected.
- **Richard Rado**, *"A theorem on independence relations"* (*Quart. J. Math.* **os-13**(1) (1942), 83–89, `DOI:10.1093/qmath/os-13.1.83`) — Classical independent-transversal theorem for independence relations; the vector-space case used in `HubBudgets.lean` (`C6`) is reproved self-contained internally without external hypotheses. Metadata verified via Crossref; paywalled full text not read.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
