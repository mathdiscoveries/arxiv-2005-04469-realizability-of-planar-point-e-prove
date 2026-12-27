# Outside-Lean Barriers (`PlanarAngleRealizability`)

**Outside-Lean barriers: 0** (10/10 tracked core claims formalized in pure-kernel Lean 4).

AI systems generated and checked this work. No human mathematician has yet refereed the proof.

All 10 tracked core claims (`C1`–`C9`, corresponding one-to-one to **Theorems 1–9** of the
companion paper, and `C10`, the equivalence of the two forms of the single-point equations,
together resolving Conjecture 1 of Dümbgen, El Helou, and Scholefield
`arXiv:2005.04469v1`) are formalized unconditionally in pure-kernel Lean 4 (`v4.35.0` + targeted
Mathlib imports) with zero external hypotheses, zero `sorry` outside `Challenge.lean` Comparator
stubs, zero `native_decide`, and Lean's standard three axioms (`propext`, `Classical.choice`,
`Quot.sound`) only.

## Scope Limits and Non-Claims

- **Nondegenerate strict-angle regime:** Following §3.1 of `arXiv:2005.04469v1`, the data are
  complete labeled inner angles strictly in `(0, π)` and realizations are planar configurations
  of distinct points with no three collinear, determined up to similarity including reflection.
  Degenerate (`0` or `π`) angles and partial/missing angle tables are outside the specification.
- **Reference equations vs. clockwise equivalency class:** Theorems 1–3 (`C1`–`C3`) establish
  Conjecture 1 for `N ≥ 3` under the fixed-branch signed single-point equations `(S)` and rooted
  triangle equations `(T_r)` (correcting four printed typos/conventions in `arXiv:2005.04469v1`:
  the single-point rank sum in Eq. (3), the off-by-one upper index and reflex-branch term in
  §4.1, the augmented sample matrix in §4.2, and the independent sine-law count `C(N - 2, 2)`
  in Eq. (6)). Theorem 4 (`C4`) proves that pooling configurations sharing only directed
  clockwise neighbor lists can leave a strictly weaker affine system (at `N = 4`, two configurations
  with triangular hull leave `(T)` alone) and
  admits false positives.
- **Signed equations vs. adjacent-angle sums:** Conjecture 1 states its single-point equations as
  sums of adjacent angles along arcs, and `C1`–`C9` use the signed form `(S)` (`SatisfiesS`) wherever
  they need them. `C10` proves that the two forms agree for `N ≥ 3`, every reference with no three
  collinear points, every choice of counterclockwise listings of its rays, and every table, with no
  bounds on the table entries.
- **Exact branch-code census is `N = 4`-specific:** The exact `37 = 7 + 30` branch-code
  classification and quantitative `2δ/3` local sufficiency radius in Theorem 7 (`C7`) are specific
  to `N = 4`; general-`N` reference-free criteria are established by Theorems 5, 6, 8, and 9
  (`C5`, `C6`, `C8`, `C9`).

## Primary Antecedents and Literature Scope (Not Lean Hypotheses)

None of the works below is assumed as an external hypothesis in any Lean theorem; every theorem
in `PlanarAngleRealizability` is proved from scratch in pure-kernel Lean 4:

- **Frederike Dümbgen, Majed El Helou, and Adam Scholefield**, *Realizability of Planar Point
  Embeddings from Angle Measurements*, `arXiv:2005.04469v1` (Proc. IEEE ICASSP 2020, 5710–5714,
  `https://doi.org/10.1109/ICASSP40776.2020.9053903`): originates the planar angle realizability
  system (§§3.1, 4.1–4.4), states in Proposition 1 that realizable angles satisfy it, and poses the
  converse as Conjecture 1. `C1` proves both directions on a fixed reference branch. The full
  open-access arXiv preprint was read.
- **Luis Felipe Prieto-Martínez**, *A Solution to Two Old Problems by Menger Concerning Angle
  Spaces*, *Mediterr. J. Math.* **19**(4) (2022), Art. 194,
  `https://doi.org/10.1007/s00009-022-02092-5` (Zbl 1496.51005; open-access preprint
  `https://arxiv.org/abs/2011.12152`, `arXiv:2011.12152v3`, 2021): characterizes the existence of a
  Euclidean-compatible distance on an angle space, by the triangle sum for three noncollinear points
  (Proposition 7(a)) and by the four-point subspaces for four or more points that are not all
  collinear (Theorem 6; Proposition 7(c) tests four points without collinear triples by triangle sums
  `(EC1)` and the sine identities `(EC3)`/`(EC4)`), planar conformal embeddability via adjacent-angle conditions and 3-simplex
  cosine Gram determinants (Theorem 9, Eq. (11)), and generalization to `E^n` (§5). For strict
  tables that satisfy `(T)`, `C5` proves the four-point criterion again in logarithmic form (the hub
  rows span the left kernel of `B`). The full open-access arXiv preprint was read; the journal PDF
  was not.
- **Oswin Aichholzer, Jean Cardinal, Vincent Kusters, Stefan Langerman, and Pavel Valtr**,
  *Reconstructing Point Set Order Types from Radial Orderings*
  (*Internat. J. Comput. Geom. Appl.* **26**(3–4) (2016), 167–184,
  `https://doi.org/10.1142/S0218195916600037`; open-access preprint
  `https://publications.ist.tugraz.at/files/publications/geometry/acklv-rpsot.pdf`): Theorem 1
  shows, for at least five labels and undirected radial orderings, that the order type is unique
  when the hull has at least four vertices. `C8`, parts (1) and (2), gives a self-contained proof of
  this uniqueness for point configurations with directed lists, `N = 4` included, and separates it
  from independent unsigned fans. The introduction and the statements of Lemma 3 and Theorems 1 and
  2 were read in the author preprint.
- **Oswin Aichholzer, Vincent Kusters, Wolfgang Mulzer, Alexander Pilz, and Manuel Wettstein**,
  *An Optimal Algorithm for Reconstructing Point Set Order Types from Radial Orderings*
  (*Internat. J. Comput. Geom. Appl.* **27**(1–2) (2017), 57–83,
  `https://doi.org/10.1142/S0218195917600044`; preprint `https://arxiv.org/abs/1507.08080`):
  optimal linear-time algorithm for reconstructing order types from directed radial systems.
  Open-access arXiv preprint abstract and introduction inspected.
- **Giuseppe Di Battista and Luca Vismara**, *Angles of Planar Triangular Graphs*, *SIAM J.
  Discrete Math.* **9**(3) (1996), 349–359, `https://doi.org/10.1137/S0895480194264010`
  (Zbl 0862.05033): characterizes angle assignments on a fixed planar triangulation via linear
  and per-wheel sine-law conditions. Abstract, zbMATH review, and secondary citation in
  `arXiv:2005.04469v1` inspected; paywalled SIAM full text not read.
- **Liangming Chen, Ming Cao, and Chuanjiang Li**, *Angle Rigidity and Its Usage to Stabilize
  Multiagent Formations in 2-D*, *IEEE Trans. Autom. Control* **66**(8) (2021), 3667–3681,
  `https://doi.org/10.1109/TAC.2020.3025539` (preprint `https://arxiv.org/abs/1908.01542`):
  develops planar angle rigidity and formation stabilization rather than global angle-table
  realizability. Open-access arXiv preprint abstract and introduction inspected.
- **Gangshan Jing, Changhuang Wan, and Ran Dai**, *Angle-Based Sensor Network Localization*,
  *IEEE Trans. Autom. Control* **67**(2) (2022), 840–855,
  `https://doi.org/10.1109/TAC.2021.3061980` (preprint `https://arxiv.org/abs/1912.01665`, 2021):
  studies angle-based localization and uniqueness up to similarity rather than sufficiency for
  realizability. Open-access arXiv preprint abstract and introduction inspected.
- **Jinpeng Huang, Gangshan Jing, Kai Zhao, and Yongduan Song**, *Equivalent Graphical Conditions
  for Angle Rigidity and Angle-Based Network Localization*, `https://arxiv.org/abs/2611.02764`
  (2026): relates rigidity under angle constraints to rigidity under bearing constraints in the
  plane, for cycle compatible and for generic frameworks, with an application to localization. Open-access arXiv preprint abstract and introduction inspected.
- **Paul Balister, Béla Bollobás, Zoltán Füredi, Imre Leader, and Mark Walters**, *Subtended
  Angles*, `https://arxiv.org/abs/1502.07869` (2015): extremal bounds for point sets realizing
  prescribed subtended angles. Open-access arXiv preprint abstract and introduction inspected.
- **Ivan Dokmanić, Reza Parhizkar, Juri Ranieri, and Martin Vetterli**, *Euclidean Distance
  Matrices: Essential Theory, Algorithms, and Applications*, *IEEE Signal Process. Mag.*
  **32**(6) (2015), 12–30, `https://doi.org/10.1109/MSP.2015.2398954` (preprint
  `https://arxiv.org/abs/1502.07541`): classical Euclidean distance matrix realizability
  framework motivating the inner-angle analogue. Open-access arXiv preprint abstract and
  introduction inspected.
- **Richard Rado**, *A theorem on independence relations*, *The Quarterly Journal of
  Mathematics* **os-13**(1) (1942), 83–89, `https://doi.org/10.1093/qmath/os-13.1.83`:
  independent-transversal theorem for independence relations; its case for finite sets of vectors
  in a real vector space is proved again as `rado_linear_selection` in `HubBudgets.lean` and used
  for `C6`. Bibliographic metadata verified via Crossref; paywalled full text not read.
- **Tyler B. Hughes**, *When clockwise orders determine planar angle realizability for
  4 <= N <= 6*, `https://doi.org/10.5281/zenodo.25516218` (2026, produced with AI systems, not
  refereed): pools the tests over whole clockwise classes. Its Theorem 2 (reconstruction for
  arbitrary alternating signs from all triangle sums and one star of sine tests), Proposition 5 (no
  test of the star can be omitted) and Theorem 8 (at `N = 4` the triangle sums alone cut out the
  affine hull of each class with triangular hull) overlap with `C1`, `C2` and `C4`, which sharpen
  them. No file of its Lean package is used here.
