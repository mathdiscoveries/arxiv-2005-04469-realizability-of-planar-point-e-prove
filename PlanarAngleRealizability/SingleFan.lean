module

public import PlanarAngleRealizability.RankAffine
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Analysis.Calculus.ContDiff.Basic

@[expose] public section

/-!
# Single-Fan Rank Criterion, Explicit Basis of `ker Bᵀ`, and Fixed-Fan Smooth Submanifold

Proves Theorem 2 (`theorem2_rank_criterion_and_local_sharpness`) for `N ≥ 3`:
- `ker (lengthDiffMap N)` = constant edge vectors (`finrank = 1`),
- `hubRow` annihilates `range (lengthDiffMap N)` and `explicitBasisHubs o s` forms an explicit basis
  (for `s ≠ o`) of `ker Bᵀ` of exact size `R = 2 * C(N, 3) - C(N, 2) + 1 = C(N - 2, 2) + 2 * C(N -
  1, 3)`,
- single-fan realizability equivalence `IsRealizable θ ↔ ∃ x, lengthDiffMap N x = logSineDiffVec θ`
  for tables with angles in `(0, π)`, `(T)` and a fan at `o` (`SingleFanAssumptions o θ`),
- explicit real-analytic triangular diffeomorphism `(Φ, Ψ)` on `FixedFanOpenDomain o θ₀`
  straightening the `Q`-passing locus to codimension `testRank Q` and the realizable locus to
  dimension `N - 2`,
- when `testRank Q` is below `R`, local fixed-fan perturbations passing `Q` but failing
  `RealizableInDim d` for every Euclidean dimension `d`.
-/

open scoped BigOperators

namespace PlanarAngleRealizability

/-! ### Kernel of `B = lengthDiffMap N` and Pairing with `hubRow` -/

lemma ker_lengthDiffMap {N : ℕ} (hN : 3 ≤ N) :
    (∀ x : EdgeIdx N → ℝ,
      x ∈ LinearMap.ker (lengthDiffMap N) ↔ ∃ c : ℝ, ∀ e : EdgeIdx N, x e = c) ∧
    Module.finrank ℝ (LinearMap.ker (lengthDiffMap N)) = 1 := by
  let xval (x : EdgeIdx N → ℝ) (a b : Fin N) (hab : a ≠ b) : ℝ :=
    if h : a < b then x ⟨(a, b), h⟩ else x ⟨(b, a), lt_of_le_of_ne (not_lt.mp h) hab.symm⟩
  have hxsymm : ∀ x a b (hab : a ≠ b), xval x a b hab = xval x b a hab.symm := by
    intro x a b hab; dsimp only [xval]
    rcases lt_or_gt_of_ne hab with h | h
    · rw [dif_pos h, dif_neg (not_lt_of_gt h)]
    · rw [dif_neg (not_lt_of_gt h), dif_pos h]
  have hchar : ∀ x : EdgeIdx N → ℝ,
      x ∈ LinearMap.ker (lengthDiffMap N) ↔ ∃ c : ℝ, ∀ e : EdgeIdx N, x e = c := by
    intro x
    constructor
    · intro hx
      have htri : ∀ a b c : Fin N, (hab : a < b) → (hbc : b < c) →
          x ⟨(b, c), hbc⟩ = x ⟨(a, b), hab⟩ ∧
          x ⟨(a, c), lt_trans hab hbc⟩ = x ⟨(a, b), hab⟩ := by
        intro a b c hab hbc
        have h0 := congrFun hx (⟨(a, b, c), hab, hbc⟩, 0)
        have h1 := congrFun hx (⟨(a, b, c), hab, hbc⟩, 1)
        simp only [lengthDiffMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
          ↓reduceIte, Fin.isValue, Fin.reduceEq] at h0 h1
        exact ⟨sub_eq_zero.mp h0, sub_eq_zero.mp h1⟩
      have hinc : ∀ i j k : Fin N, (hij : i ≠ j) → (hik : i ≠ k) → (hjk : j ≠ k) →
          xval x i k hik = xval x i j hij := by
        intro i j k hij hik hjk
        rcases lt_or_gt_of_ne hij with h1 | h1 <;>
        rcases lt_or_gt_of_ne hik with h2 | h2 <;>
        rcases lt_or_gt_of_ne hjk with h3 | h3
        · have ⟨_, hb⟩ := htri i j k h1 h3
          simpa [xval, h1, h2] using hb
        · have ⟨_, hb⟩ := htri i k j h2 h3
          simpa [xval, h1, h2] using hb.symm
        · exact absurd (lt_trans h1 h3) (not_lt_of_gt h2)
        · have ⟨ha, hb⟩ := htri k i j h2 h1
          have h1' : xval x i k hik = x ⟨(k, i), h2⟩ := by simp [xval, not_lt_of_gt h2]
          have h2' : xval x i j hij = x ⟨(i, j), h1⟩ := by simp [xval, h1]
          rw [h1', h2', ha]
        · have ⟨ha, hb⟩ := htri j i k h1 h2
          have h1' : xval x i k hik = x ⟨(i, k), h2⟩ := by simp [xval, h2]
          have h2' : xval x i j hij = x ⟨(j, i), h1⟩ := by simp [xval, not_lt_of_gt h1]
          rw [h1', h2', ha]
        · exact absurd (lt_trans h3 h1) (not_lt_of_gt h2)
        · have ⟨ha, hb⟩ := htri j k i h3 h2
          have h1' : xval x i k hik = x ⟨(k, i), h2⟩ := by simp [xval, not_lt_of_gt h2]
          have h2' : xval x i j hij = x ⟨(j, i), h1⟩ := by simp [xval, not_lt_of_gt h1]
          rw [h1', h2', ha, hb]
        · have ⟨ha, hb⟩ := htri k j i h3 h1
          have h1' : xval x i k hik = x ⟨(k, i), h2⟩ := by simp [xval, not_lt_of_gt h2]
          have h2' : xval x i j hij = x ⟨(j, i), h1⟩ := by simp [xval, not_lt_of_gt h1]
          rw [h1', h2', ha, hb]
      let e0 : EdgeIdx N := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.lt_def]⟩
      refine ⟨x e0, ?_⟩
      intro e
      have hsame : ∀ a b c d : Fin N, (hab : a ≠ b) → (hcd : c ≠ d) → xval x a b hab = xval x c d hcd := by
        intro a b c d hab hcd
        by_cases hac : a = c
        · subst hac
          by_cases hbd : b = d
          · subst hbd; rfl
          · exact hinc a d b hcd hab (Ne.symm hbd)
        · by_cases hbc : b = c
          · subst hbc
            by_cases had : a = d
            · subst had; exact hxsymm x a b hab
            · rw [hxsymm x a b hab]; exact hinc b d a hcd (Ne.symm hab) (Ne.symm had)
          · calc xval x a b hab
                = xval x a c hac := (hinc a b c hab hac hbc).symm
              _ = xval x c a (Ne.symm hac) := hxsymm x a c hac
              _ = xval x c d hcd := by
                  by_cases had : a = d
                  · subst had; rfl
                  · exact (hinc c a d (Ne.symm hac) hcd had).symm
      have h1 : x e = xval x e.1.1 e.1.2 (ne_of_lt e.2) := by simp [xval, e.2]
      have h2 : x e0 = xval x e0.1.1 e0.1.2 (ne_of_lt e0.2) := by simp [xval, e0.2]
      rw [h1, h2]
      exact hsame e.1.1 e.1.2 e0.1.1 e0.1.2 (ne_of_lt e.2) (ne_of_lt e0.2)
    · rintro ⟨c, hc⟩
      change lengthDiffMap N x = 0
      funext coord
      simp only [lengthDiffMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
      split_ifs <;> rw [hc, hc, sub_self]
  refine ⟨hchar, ?_⟩
  have hspan : LinearMap.ker (lengthDiffMap N) = Submodule.span ℝ {(fun _ : EdgeIdx N => (1 : ℝ))} := by
    ext x
    rw [hchar, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨c, hc⟩; exact ⟨c, by funext e; simp [hc e]⟩
    · rintro ⟨c, rfl⟩; exact ⟨c, fun e => by simp⟩
  rw [hspan]
  have hne1 : (fun _ : EdgeIdx N => (1 : ℝ)) ≠ 0 := by
    intro h
    let e0 : EdgeIdx N := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.lt_def]⟩
    have := congrFun h e0
    norm_num at this
  exact finrank_span_singleton hne1

/-- Helper: given distinct `a, b, c`, construct the unique sorted `TriIdx N` on `{a, b, c}`. -/
def sortedTri {N : ℕ} (a b c : Fin N) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : TriIdx N :=
  if h1 : a < b then
    if h2 : b < c then ⟨(a, b, c), h1, h2⟩
    else if h3 : a < c then ⟨(a, c, b), h3, lt_of_le_of_ne (not_lt.mp h2) hbc.symm⟩
    else ⟨(c, a, b), lt_of_le_of_ne (not_lt.mp h3) hac.symm, h1⟩
  else
    have hba : b < a := lt_of_le_of_ne (not_lt.mp h1) hab.symm
    if h2 : a < c then ⟨(b, a, c), hba, h2⟩
    else if h3 : b < c then ⟨(b, c, a), h3, lt_of_le_of_ne (not_lt.mp h2) hac.symm⟩
    else ⟨(c, b, a), lt_of_le_of_ne (not_lt.mp h3) hbc.symm, hba⟩

lemma sortedTri_iff {N : ℕ} {a b c : Fin N} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (t : TriIdx N) :
    ((a = t.1.1 ∨ a = t.1.2.1 ∨ a = t.1.2.2) ∧
     (b = t.1.1 ∨ b = t.1.2.1 ∨ b = t.1.2.2) ∧
     (c = t.1.1 ∨ c = t.1.2.1 ∨ c = t.1.2.2)) ↔
    t = sortedTri a b c hab hac hbc := by
  have hset : ∀ (x y z : Fin N) (hxy : x < y) (hyz : y < z),
      (t.1.1 = x ∨ t.1.1 = y ∨ t.1.1 = z) →
      (t.1.2.1 = x ∨ t.1.2.1 = y ∨ t.1.2.1 = z) →
      (t.1.2.2 = x ∨ t.1.2.2 = y ∨ t.1.2.2 = z) →
      t = ⟨(x, y, z), hxy, hyz⟩ := by
    intro x y z hxy hyz h1 h2 h3
    apply Subtype.ext
    have hlt1 := t.2.1; have hlt2 := t.2.2
    rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> rcases h3 with h3 | h3 | h3
    all_goals try (rw [h1, h2] at hlt1; exact absurd hlt1 (not_lt_of_ge (by first | exact le_rfl | exact le_of_lt hxy | exact le_of_lt hyz | exact le_of_lt (lt_trans hxy hyz))))
    all_goals try (rw [h2, h3] at hlt2; exact absurd hlt2 (not_lt_of_ge (by first | exact le_rfl | exact le_of_lt hxy | exact le_of_lt hyz | exact le_of_lt (lt_trans hxy hyz))))
    exact Prod.ext h1 (Prod.ext h2 h3)
  have hmem_iff : ∀ (x y z : Fin N) (hxy : x < y) (hyz : y < z),
      ({x, y, z} : Finset (Fin N)) = {a, b, c} →
      (((a = t.1.1 ∨ a = t.1.2.1 ∨ a = t.1.2.2) ∧
        (b = t.1.1 ∨ b = t.1.2.1 ∨ b = t.1.2.2) ∧
        (c = t.1.1 ∨ c = t.1.2.1 ∨ c = t.1.2.2)) ↔ t = ⟨(x, y, z), hxy, hyz⟩) := by
    intro x y z hxy hyz hs
    constructor
    · rintro ⟨ha, hb, hc⟩
      have hsub : ({a, b, c} : Finset (Fin N)) ⊆ {t.1.1, t.1.2.1, t.1.2.2} := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
        rcases hu with rfl | rfl | rfl <;> assumption
      have hcard1 : ({a, b, c} : Finset (Fin N)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
      have hcard2 : ({t.1.1, t.1.2.1, t.1.2.2} : Finset (Fin N)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [ne_of_lt t.2.1, ne_of_lt (lt_trans t.2.1 t.2.2)]),
            Finset.card_pair (ne_of_lt t.2.2)]
      have heq : ({a, b, c} : Finset (Fin N)) = {t.1.1, t.1.2.1, t.1.2.2} :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      rw [← hs] at heq
      have hm : ∀ u ∈ ({t.1.1, t.1.2.1, t.1.2.2} : Finset (Fin N)), u = x ∨ u = y ∨ u = z := by
        intro u hu; rw [← heq] at hu; simpa using hu
      exact hset x y z hxy hyz (hm _ (by simp)) (hm _ (by simp)) (hm _ (by simp))
    · intro ht
      subst ht
      have hsub : ∀ u ∈ ({a, b, c} : Finset (Fin N)), u = x ∨ u = y ∨ u = z := by
        intro u hu; rw [← hs] at hu; simpa using hu
      exact ⟨hsub a (by simp), hsub b (by simp), hsub c (by simp)⟩
  unfold sortedTri
  by_cases h1 : a < b
  · rw [dif_pos h1]
    by_cases h2 : b < c
    · rw [dif_pos h2]; exact hmem_iff a b c h1 h2 rfl
    · rw [dif_neg h2]
      by_cases h3 : a < c
      · rw [dif_pos h3]
        exact hmem_iff a c b h3 (lt_of_le_of_ne (not_lt.mp h2) hbc.symm)
          (by ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
      · rw [dif_neg h3]
        exact hmem_iff c a b (lt_of_le_of_ne (not_lt.mp h3) hac.symm) h1
          (by ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
  · rw [dif_neg h1]
    have hba : b < a := lt_of_le_of_ne (not_lt.mp h1) hab.symm
    by_cases h2 : a < c
    · rw [dif_pos h2]
      exact hmem_iff b a c hba h2
        (by ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
    · rw [dif_neg h2]
      by_cases h3 : b < c
      · rw [dif_pos h3]
        exact hmem_iff b c a h3 (lt_of_le_of_ne (not_lt.mp h2) hac.symm)
          (by ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
      · rw [dif_neg h3]
        exact hmem_iff c b a (lt_of_le_of_ne (not_lt.mp h3) hbc.symm) hba
          (by ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)

/-- Exact pairing `⟨yCoeff a b c, logSineDiffVec θ⟩ = sineLogY θ a b c`. -/
lemma inner_yCoeff_logSineDiffVec {N : ℕ} (θ : AngleData N) {a b c : Fin N}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∑ coord : TriCoord N, yCoeff a b c coord * logSineDiffVec θ coord = sineLogY θ a b c := by
  let t0 := sortedTri a b c hab hac hbc
  rw [← Finset.sum_subset (Finset.subset_univ ({(t0, (0 : Fin 2)), (t0, 1)} : Finset (TriCoord N)))]
  · rw [Finset.sum_pair (by intro h; simp at h)]
    have ht0 : (a = t0.1.1 ∨ a = t0.1.2.1 ∨ a = t0.1.2.2) ∧
               (b = t0.1.1 ∨ b = t0.1.2.1 ∨ b = t0.1.2.2) ∧
               (c = t0.1.1 ∨ c = t0.1.2.1 ∨ c = t0.1.2.2) :=
      (sortedTri_iff hab hac hbc t0).mpr rfl
    simp only [yCoeff, logSineDiffVec, ↓reduceIte, Fin.isValue, Fin.reduceEq,
      ht0.1, ht0.2.1, ht0.2.2, hab, hac, hbc, and_self]
    set i := t0.1.1; set j := t0.1.2.1; set k := t0.1.2.2
    have hij : i ≠ j := ne_of_lt t0.2.1
    have hik : i ≠ k := ne_of_lt (lt_trans t0.2.1 t0.2.2)
    have hjk : j ≠ k := ne_of_lt t0.2.2
    rcases ht0.1 with ha | ha | ha <;> rcases ht0.2.1 with hb | hb | hb <;> rcases ht0.2.2 with hc | hc | hc <;>
      try (first | exact absurd (ha.trans hb.symm) hab | exact absurd (ha.trans hc.symm) hac | exact absurd (hb.trans hc.symm) hbc)
    all_goals
      rw [ha, hb, hc]
      unfold sineLogY
      simp [hij, hik, hjk, hij.symm, hik.symm, hjk.symm]
      try rw [angleAt_symm θ k j i]
      try rw [angleAt_symm θ i k j]
      try rw [angleAt_symm θ j k i]
      try ring
  · rintro ⟨t, c2⟩ _ hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    have hne : t ≠ t0 := by
      intro heq
      fin_cases c2
      · exact hnot.1 (Prod.ext heq rfl)
      · exact hnot.2 (Prod.ext heq rfl)
    have hcond : ¬ ((a = t.1.1 ∨ a = t.1.2.1 ∨ a = t.1.2.2) ∧
        (b = t.1.1 ∨ b = t.1.2.1 ∨ b = t.1.2.2) ∧
        (c = t.1.1 ∨ c = t.1.2.1 ∨ c = t.1.2.2) ∧
        a ≠ b ∧ a ≠ c ∧ b ≠ c) := by
      intro h; exact hne ((sortedTri_iff hab hac hbc t).mp ⟨h.1, h.2.1, h.2.2.1⟩)
    simp [yCoeff, hcond]

/-- Exact pairing `⟨yCoeff a b c, lengthDiffMap N x⟩ = x(a, c) - x(a, b)`. -/
lemma inner_yCoeff_lengthDiffMap {N : ℕ} (x : EdgeIdx N → ℝ) {a b c : Fin N}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    let xval (u v : Fin N) (huv : u ≠ v) : ℝ :=
      if h : u < v then x ⟨(u, v), h⟩ else x ⟨(v, u), lt_of_le_of_ne (not_lt.mp h) huv.symm⟩
    ∑ coord : TriCoord N, yCoeff a b c coord * lengthDiffMap N x coord =
      xval a c hac - xval a b hab := by
  intro xval
  let t0 := sortedTri a b c hab hac hbc
  rw [← Finset.sum_subset (Finset.subset_univ ({(t0, (0 : Fin 2)), (t0, 1)} : Finset (TriCoord N)))]
  · rw [Finset.sum_pair (by intro h; simp at h)]
    have ht0 : (a = t0.1.1 ∨ a = t0.1.2.1 ∨ a = t0.1.2.2) ∧
               (b = t0.1.1 ∨ b = t0.1.2.1 ∨ b = t0.1.2.2) ∧
               (c = t0.1.1 ∨ c = t0.1.2.1 ∨ c = t0.1.2.2) :=
      (sortedTri_iff hab hac hbc t0).mpr rfl
    simp only [yCoeff, lengthDiffMap, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte,
      Fin.isValue, Fin.reduceEq, ht0.1, ht0.2.1, ht0.2.2, hab, hac, hbc, and_self]
    have h12 := t0.2.1; have h23 := t0.2.2; have h13 := lt_trans h12 h23
    rcases ht0.1 with ha | ha | ha <;> rcases ht0.2.1 with hb | hb | hb <;> rcases ht0.2.2 with hc | hc | hc <;>
      try (first | exact absurd (ha.trans hb.symm) hab | exact absurd (ha.trans hc.symm) hac | exact absurd (hb.trans hc.symm) hbc)
    all_goals
      dsimp only [xval]
      simp [ha, hb, hc, h12, h23, h13, not_lt_of_gt h12, not_lt_of_gt h23, not_lt_of_gt h13,
        ne_of_lt h12, ne_of_lt h23, ne_of_lt h13, (ne_of_lt h12).symm, (ne_of_lt h23).symm,
        (ne_of_lt h13).symm]
  · rintro ⟨t, c2⟩ _ hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    have hne : t ≠ t0 := by
      intro heq
      fin_cases c2
      · exact hnot.1 (Prod.ext heq rfl)
      · exact hnot.2 (Prod.ext heq rfl)
    have hcond : ¬ ((a = t.1.1 ∨ a = t.1.2.1 ∨ a = t.1.2.2) ∧
        (b = t.1.1 ∨ b = t.1.2.1 ∨ b = t.1.2.2) ∧
        (c = t.1.1 ∨ c = t.1.2.1 ∨ c = t.1.2.2) ∧
        a ≠ b ∧ a ≠ c ∧ b ≠ c) := by
      intro h; exact hne ((sortedTri_iff hab hac hbc t).mp ⟨h.1, h.2.1, h.2.2.1⟩)
    simp [yCoeff, hcond]

lemma hubTuple_distinct {N : ℕ} (h : HubSpec N) :
    let t := hubTuple h
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
    t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 ∧
    t.2.1 < t.2.2.1 ∧ t.2.2.1 < t.2.2.2 := by
  rcases h with ⟨⟨⟨v0, v1, v2, v3⟩, h01, h12, h23⟩, idx⟩
  have h02 := lt_trans h01 h12
  have h03 := lt_trans h02 h23
  have h13 := lt_trans h12 h23
  fin_cases idx <;> dsimp only [hubTuple]
  · exact ⟨ne_of_lt h01, ne_of_lt h02, ne_of_lt h03, ne_of_lt h12, ne_of_lt h13, ne_of_lt h23, h12, h23⟩
  · exact ⟨(ne_of_lt h01).symm, ne_of_lt h12, ne_of_lt h13, ne_of_lt h02, ne_of_lt h03, ne_of_lt h23, h02, h23⟩
  · exact ⟨(ne_of_lt h02).symm, (ne_of_lt h12).symm, ne_of_lt h23, ne_of_lt h01, ne_of_lt h03, ne_of_lt h13, h01, h13⟩
  · exact ⟨(ne_of_lt h03).symm, (ne_of_lt h13).symm, (ne_of_lt h23).symm, ne_of_lt h01, ne_of_lt h02, ne_of_lt h12, h01, h12⟩

lemma inner_hubRow_logSineDiffVec {N : ℕ} (θ : AngleData N) (h : HubSpec N) :
    ∑ coord : TriCoord N, hubRow h coord * logSineDiffVec θ coord =
      let t := hubTuple h
      sineLogF θ t.1 t.2.1 t.2.2.1 t.2.2.2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, _, _⟩ := hubTuple_distinct h
  unfold hubRow
  simp only [add_mul, Finset.sum_add_distrib]
  rw [inner_yCoeff_logSineDiffVec θ h1 h2 h4,
      inner_yCoeff_logSineDiffVec θ h2 h3 h6,
      inner_yCoeff_logSineDiffVec θ h3 h1 h5.symm]
  rfl

lemma inner_hubRow_lengthDiffMap {N : ℕ} (h : HubSpec N) (x : EdgeIdx N → ℝ) :
    ∑ coord : TriCoord N, hubRow h coord * lengthDiffMap N x coord = 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, _, _⟩ := hubTuple_distinct h
  unfold hubRow
  simp only [add_mul, Finset.sum_add_distrib]
  rw [inner_yCoeff_lengthDiffMap x h1 h2 h4,
      inner_yCoeff_lengthDiffMap x h2 h3 h6,
      inner_yCoeff_lengthDiffMap x h3 h1 h5.symm]
  ring

/-! ### Explicit Basis `explicitBasisHubs o s` of `ker Bᵀ` -/

lemma choose_R_identity {N : ℕ} (hN : 3 ≤ N) :
    2 * N.choose 3 + 1 - N.choose 2 = (N - 2).choose 2 + 2 * (N - 1).choose 3 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have hs1 : k + 3 - 1 = k + 2 := by omega
  have hs2 : k + 3 - 2 = k + 1 := by omega
  simp only [hs1, hs2]
  have h1 : (k + 3).choose 3 = (k + 2).choose 2 + (k + 2).choose 3 := Nat.choose_succ_succ (k + 2) 2
  have h2 : (k + 3).choose 2 = (k + 2).choose 1 + (k + 2).choose 2 := Nat.choose_succ_succ (k + 2) 1
  have h3 : (k + 2).choose 2 = (k + 1).choose 1 + (k + 1).choose 2 := Nat.choose_succ_succ (k + 1) 1
  have h4 : (k + 2).choose 1 = k + 2 := Nat.choose_one_right (k + 2)
  have h5 : (k + 1).choose 1 = k + 1 := Nat.choose_one_right (k + 1)
  omega

/-- Helper building the unique `HubSpec N` with hub `a` on unordered four-set `{a, b, c, d'}`. -/
def mkHubSpec {N : ℕ} (a b c d' : Fin N)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d')
    (hbc : b ≠ c) (hbd : b ≠ d') (hcd : c ≠ d') : HubSpec N :=
  let S : Finset (Fin N) := {a, b, c, d'}
  have hcard : S.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
        Finset.card_insert_of_notMem (by simp [hbc, hbd]),
        Finset.card_pair hcd]
  let e := S.orderEmbOfFin hcard
  let q : QuadIdx N := ⟨(e 0, e 1, e 2, e 3),
    e.strictMono (by decide), e.strictMono (by decide), e.strictMono (by decide)⟩
  let idx : Fin 4 :=
    if a = e 0 then 0 else if a = e 1 then 1 else if a = e 2 then 2 else 3
  (q, idx)

lemma hubTuple_mkHubSpec {N : ℕ} {a b c d' : Fin N}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d')
    (hbc : b ≠ c) (hbd : b ≠ d') (hcd : c ≠ d') :
    let t := hubTuple (mkHubSpec a b c d' hab hac had hbc hbd hcd)
    t.1 = a ∧ ({t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin N)) = {b, c, d'} := by
  let S : Finset (Fin N) := {a, b, c, d'}
  have hcard : S.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
        Finset.card_insert_of_notMem (by simp [hbc, hbd]),
        Finset.card_pair hcd]
  let e := S.orderEmbOfFin hcard
  have hS_eq : ({e 0, e 1, e 2, e 3} : Finset (Fin N)) = S := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl) <;> exact Finset.orderEmbOfFin_mem S hcard _
    · intro hx
      have hmem : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hx
      obtain ⟨k, hk⟩ := hmem
      fin_cases k <;> simp [hk.symm]
  have ha_mem : a ∈ ({e 0, e 1, e 2, e 3} : Finset (Fin N)) := hS_eq.symm ▸ (by simp [S])
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem
  have he_inj : ∀ i j : Fin 4, i ≠ j → e i ≠ e j := fun i j hij => e.injective.ne hij
  have hrem : ∀ (x y z w : Fin N),
      x ≠ y → x ≠ z → x ≠ w → ({x, y, z, w} : Finset (Fin N)) = S → x = a →
      ({y, z, w} : Finset (Fin N)) = {b, c, d'} := by
    intro x y z w h1 h2 h3 hs hx
    subst hx
    have he := congrArg (fun u : Finset (Fin N) => u.erase x) hs
    simp only [S, Finset.erase_insert_eq_erase] at he
    rw [Finset.erase_eq_of_notMem (by simp [h1, h2, h3]),
        Finset.erase_eq_of_notMem (by simp [hab, hac, had])] at he
    exact he
  dsimp only [mkHubSpec]
  split_ifs with h0 h1 h2
  · refine ⟨h0.symm, hrem (e 0) (e 1) (e 2) (e 3)
      (he_inj 0 1 (by decide)) (he_inj 0 2 (by decide)) (he_inj 0 3 (by decide)) hS_eq h0.symm⟩
  · refine ⟨h1.symm, hrem (e 1) (e 0) (e 2) (e 3)
      (he_inj 1 0 (by decide)) (he_inj 1 2 (by decide)) (he_inj 1 3 (by decide))
      (by rw [← hS_eq]; ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto) h1.symm⟩
  · refine ⟨h2.symm, hrem (e 2) (e 0) (e 1) (e 3)
      (he_inj 2 0 (by decide)) (he_inj 2 1 (by decide)) (he_inj 2 3 (by decide))
      (by rw [← hS_eq]; ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto) h2.symm⟩
  · have h3 : a = e 3 := by tauto
    refine ⟨h3.symm, hrem (e 3) (e 0) (e 1) (e 2)
      (he_inj 3 0 (by decide)) (he_inj 3 1 (by decide)) (he_inj 3 2 (by decide))
      (by rw [← hS_eq]; ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto) h3.symm⟩

private abbrev OffEdge {N : ℕ} (o s : Fin N) := {e : WEdge o // e.1.1 ≠ s ∧ e.1.2 ≠ s}

private def basisHubOf {N : ℕ} {o s : Fin N} (hso : s ≠ o) :
    OffEdge o s ⊕ (WTri o × Fin 2) → HubSpec N
  | Sum.inl ⟨⟨⟨i, j⟩, hio, hjo, hij⟩, his, hjs⟩ =>
      mkHubSpec o s i j hso.symm hio.symm hjo.symm his.symm hjs.symm (ne_of_lt hij)
  | Sum.inr (⟨⟨i, j, k⟩, hio, hjo, hko, hij, hjk⟩, ⟨0, _⟩) =>
      mkHubSpec j o i k hjo (ne_of_lt hij).symm (ne_of_lt hjk) hio.symm hko.symm (ne_of_lt (lt_trans hij hjk))
  | Sum.inr (⟨⟨i, j, k⟩, hio, hjo, hko, hij, hjk⟩, ⟨1, _⟩) =>
      mkHubSpec i o j k hio (ne_of_lt hij) (ne_of_lt (lt_trans hij hjk)) hjo.symm hko.symm (ne_of_lt hjk)

private lemma basisHubOf_mem {N : ℕ} {o s : Fin N} (hso : s ≠ o)
    (z : OffEdge o s ⊕ (WTri o × Fin 2)) :
    basisHubOf hso z ∈ explicitBasisHubs o s := by
  unfold explicitBasisHubs
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  rcases z with ⟨⟨⟨i, j⟩, hio, hjo, hij⟩, his, hjs⟩ | ⟨⟨⟨i, j, k⟩, hio, hjo, hko, hij, hjk⟩, idx⟩
  · left
    have ht := hubTuple_mkHubSpec hso.symm hio.symm hjo.symm his.symm hjs.symm (ne_of_lt hij)
    dsimp only [basisHubOf]
    refine ⟨ht.1, ?_⟩
    have hs_in : s ∈ ({(hubTuple (mkHubSpec o s i j hso.symm hio.symm hjo.symm his.symm hjs.symm (ne_of_lt hij))).2.1,
        (hubTuple (mkHubSpec o s i j hso.symm hio.symm hjo.symm his.symm hjs.symm (ne_of_lt hij))).2.2.1,
        (hubTuple (mkHubSpec o s i j hso.symm hio.symm hjo.symm his.symm hjs.symm (ne_of_lt hij))).2.2.2} : Finset (Fin N)) := by
      rw [ht.2]; simp
    simpa [eq_comm] using hs_in
  · right
    fin_cases idx
    · let hm := mkHubSpec j o i k hjo (ne_of_lt hij).symm (ne_of_lt hjk) hio.symm hko.symm
        (ne_of_lt (lt_trans hij hjk))
      have ht := hubTuple_mkHubSpec hjo (ne_of_lt hij).symm (ne_of_lt hjk) hio.symm hko.symm
        (ne_of_lt (lt_trans hij hjk))
      dsimp only [basisHubOf]
      have ho_in : o ∈ ({(hubTuple hm).2.1, (hubTuple hm).2.2.1, (hubTuple hm).2.2.2} : Finset (Fin N)) := by
        rw [ht.2]; simp
      have hk_in : k ∈ ({(hubTuple hm).2.1, (hubTuple hm).2.2.1, (hubTuple hm).2.2.2} : Finset (Fin N)) := by
        rw [ht.2]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at ho_in hk_in
      refine ⟨ht.1.symm ▸ hjo, ?_, ?_⟩
      · rcases ho_in with h | h | h
        · exact Or.inl h.symm
        · exact Or.inr (Or.inl h.symm)
        · exact Or.inr (Or.inr h.symm)
      · rcases hk_in with h | h | h
        · left; exact ⟨h ▸ hko, by rw [ht.1, ← h]; exact hjk⟩
        · right; left; exact ⟨h ▸ hko, by rw [ht.1, ← h]; exact hjk⟩
        · right; right; exact ⟨h ▸ hko, by rw [ht.1, ← h]; exact hjk⟩
    · let hm := mkHubSpec i o j k hio (ne_of_lt hij) (ne_of_lt (lt_trans hij hjk)) hjo.symm hko.symm
        (ne_of_lt hjk)
      have ht := hubTuple_mkHubSpec hio (ne_of_lt hij) (ne_of_lt (lt_trans hij hjk)) hjo.symm hko.symm
        (ne_of_lt hjk)
      dsimp only [basisHubOf]
      have ho_in : o ∈ ({(hubTuple hm).2.1, (hubTuple hm).2.2.1, (hubTuple hm).2.2.2} : Finset (Fin N)) := by
        rw [ht.2]; simp
      have hk_in : k ∈ ({(hubTuple hm).2.1, (hubTuple hm).2.2.1, (hubTuple hm).2.2.2} : Finset (Fin N)) := by
        rw [ht.2]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at ho_in hk_in
      refine ⟨ht.1.symm ▸ hio, ?_, ?_⟩
      · rcases ho_in with h | h | h
        · exact Or.inl h.symm
        · exact Or.inr (Or.inl h.symm)
        · exact Or.inr (Or.inr h.symm)
      · rcases hk_in with h | h | h
        · left; exact ⟨h ▸ hko, by rw [ht.1, ← h]; exact lt_trans hij hjk⟩
        · right; left; exact ⟨h ▸ hko, by rw [ht.1, ← h]; exact lt_trans hij hjk⟩
        · right; right; exact ⟨h ▸ hko, by rw [ht.1, ← h]; exact lt_trans hij hjk⟩

private lemma basisHubOf_tri_eval {N : ℕ} {o s : Fin N} (hso : s ≠ o)
    (z : OffEdge o s ⊕ (WTri o × Fin 2)) (t : WTri o) (c2 : Fin 2) :
    let tc : TriCoord N := (⟨t.1, t.2.2.2.2.1, t.2.2.2.2.2⟩, c2)
    (z = Sum.inr (t, c2) → hubRow (basisHubOf hso z) tc = 1 ∨ hubRow (basisHubOf hso z) tc = -1) ∧
    (z ≠ Sum.inr (t, c2) → hubRow (basisHubOf hso z) tc = 0) := by
  intro tc
  have hno_o : o ≠ t.1.1 ∧ o ≠ t.1.2.1 ∧ o ≠ t.1.2.2 := ⟨t.2.1.symm, t.2.2.1.symm, t.2.2.2.1.symm⟩
  have hy_zero_of_o : ∀ a b c : Fin N, (a = o ∨ b = o ∨ c = o) → yCoeff a b c tc = 0 := by
    intro a b c ho
    unfold yCoeff; dsimp only
    by_cases hc : (a = tc.1.1.1 ∨ a = tc.1.1.2.1 ∨ a = tc.1.1.2.2) ∧
        (b = tc.1.1.1 ∨ b = tc.1.1.2.1 ∨ b = tc.1.1.2.2) ∧
        (c = tc.1.1.1 ∨ c = tc.1.1.2.1 ∨ c = tc.1.1.2.2) ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c
    · exfalso
      rcases ho with rfl | rfl | rfl
      · rcases hc.1 with h | h | h <;> [exact absurd h hno_o.1; exact absurd h hno_o.2.1; exact absurd h hno_o.2.2]
      · rcases hc.2.1 with h | h | h <;> [exact absurd h hno_o.1; exact absurd h hno_o.2.1; exact absurd h hno_o.2.2]
      · rcases hc.2.2.1 with h | h | h <;> [exact absurd h hno_o.1; exact absurd h hno_o.2.1; exact absurd h hno_o.2.2]
    · exact if_neg hc
  rcases z with ⟨⟨⟨i, j⟩, hio, hjo, hij⟩, his, hjs⟩ | ⟨t', idx⟩
  · constructor
    · intro h; cases h
    · intro _
      have ht := hubTuple_mkHubSpec hso.symm hio.symm hjo.symm his.symm hjs.symm (ne_of_lt hij)
      unfold hubRow
      dsimp only [basisHubOf]
      rw [ht.1, hy_zero_of_o o _ _ (Or.inl rfl), hy_zero_of_o o _ _ (Or.inl rfl),
          hy_zero_of_o o _ _ (Or.inl rfl)]
      ring
  · rcases t' with ⟨⟨i, j, k⟩, hio, hjo, hko, hij, hjk⟩
    have hik := lt_trans hij hjk
    -- Helper: given hub a ∈ {i, j, k} and other two b, c ∈ {i, j, k} with {b, c} = {i, j, k} \ {a},
    -- hubRow on tc only gets the single non-o term ± yCoeff a b c tc!
    have hterm_single : ∀ (h : HubSpec N) (a b c : Fin N),
        (hubTuple h).1 = a →
        ({(hubTuple h).2.1, (hubTuple h).2.2.1, (hubTuple h).2.2.2} : Finset (Fin N)) = {o, b, c} →
        a ≠ o → b ≠ o → c ≠ o → b ≠ c →
        hubRow h tc = yCoeff a b c tc ∨ hubRow h tc = -yCoeff a b c tc := by
      intro h a b c ha hset hao hbo hco hbc
      obtain ⟨_, _, _, h12, h13, h23, _, _⟩ := hubTuple_distinct h
      set u := (hubTuple h).2.1
      set v := (hubTuple h).2.2.1
      set w := (hubTuple h).2.2.2
      have hy_anti : ∀ x y : Fin N, yCoeff a y x tc = -yCoeff a x y tc := by
        intro x y; unfold yCoeff
        by_cases hc : (a = tc.1.1.1 ∨ a = tc.1.1.2.1 ∨ a = tc.1.1.2.2) ∧
            (x = tc.1.1.1 ∨ x = tc.1.1.2.1 ∨ x = tc.1.1.2.2) ∧
            (y = tc.1.1.1 ∨ y = tc.1.1.2.1 ∨ y = tc.1.1.2.2) ∧ a ≠ x ∧ a ≠ y ∧ x ≠ y
        · have hc' : (a = tc.1.1.1 ∨ a = tc.1.1.2.1 ∨ a = tc.1.1.2.2) ∧
              (y = tc.1.1.1 ∨ y = tc.1.1.2.1 ∨ y = tc.1.1.2.2) ∧
              (x = tc.1.1.1 ∨ x = tc.1.1.2.1 ∨ x = tc.1.1.2.2) ∧ a ≠ y ∧ a ≠ x ∧ y ≠ x :=
            ⟨hc.1, hc.2.2.1, hc.2.1, hc.2.2.2.2.1, hc.2.2.2.1, hc.2.2.2.2.2.symm⟩
          rw [if_pos hc', if_pos hc]; ring
        · have hc' : ¬ ((a = tc.1.1.1 ∨ a = tc.1.1.2.1 ∨ a = tc.1.1.2.2) ∧
              (y = tc.1.1.1 ∨ y = tc.1.1.2.1 ∨ y = tc.1.1.2.2) ∧
              (x = tc.1.1.1 ∨ x = tc.1.1.2.1 ∨ x = tc.1.1.2.2) ∧ a ≠ y ∧ a ≠ x ∧ y ≠ x) := by
            intro h'; exact hc ⟨h'.1, h'.2.2.1, h'.2.1, h'.2.2.2.2.1, h'.2.2.2.1, h'.2.2.2.2.2.symm⟩
          rw [if_neg hc', if_neg hc, neg_zero]
      have hu : u = o ∨ u = b ∨ u = c := by
        have : u ∈ ({o, b, c} : Finset (Fin N)) := hset ▸ (by simp [u])
        simpa using this
      have hv : v = o ∨ v = b ∨ v = c := by
        have : v ∈ ({o, b, c} : Finset (Fin N)) := hset ▸ (by simp [v])
        simpa using this
      have hw : w = o ∨ w = b ∨ w = c := by
        have : w ∈ ({o, b, c} : Finset (Fin N)) := hset ▸ (by simp [w])
        simpa using this
      unfold hubRow
      change yCoeff (hubTuple h).1 u v tc + yCoeff (hubTuple h).1 v w tc + yCoeff (hubTuple h).1 w u tc = yCoeff a b c tc ∨
        yCoeff (hubTuple h).1 u v tc + yCoeff (hubTuple h).1 v w tc + yCoeff (hubTuple h).1 w u tc = -yCoeff a b c tc
      rw [ha]
      rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv <;> rcases hw with hw | hw | hw <;>
        try (first | exact absurd (hu.trans hv.symm) h12 | exact absurd (hu.trans hw.symm) h13 | exact absurd (hv.trans hw.symm) h23)
      · rw [hu, hv, hw, hy_zero_of_o a o b (Or.inr (Or.inl rfl)), hy_zero_of_o a c o (Or.inr (Or.inr rfl))]; left; ring
      · rw [hu, hv, hw, hy_zero_of_o a o c (Or.inr (Or.inl rfl)), hy_zero_of_o a b o (Or.inr (Or.inr rfl)), hy_anti b c]; right; ring
      · rw [hu, hv, hw, hy_zero_of_o a b o (Or.inr (Or.inr rfl)), hy_zero_of_o a o c (Or.inr (Or.inl rfl)), hy_anti b c]; right; ring
      · rw [hu, hv, hw, hy_zero_of_o a c o (Or.inr (Or.inr rfl)), hy_zero_of_o a o b (Or.inr (Or.inl rfl))]; left; ring
      · rw [hu, hv, hw, hy_zero_of_o a c o (Or.inr (Or.inr rfl)), hy_zero_of_o a o b (Or.inr (Or.inl rfl))]; left; ring
      · rw [hu, hv, hw, hy_zero_of_o a b o (Or.inr (Or.inr rfl)), hy_zero_of_o a o c (Or.inr (Or.inl rfl)), hy_anti b c]; right; ring
    fin_cases idx
    · -- idx = 0: hub j on {o, i, j, k}
      have ht := hubTuple_mkHubSpec hjo (ne_of_lt hij).symm (ne_of_lt hjk) hio.symm hko.symm (ne_of_lt hik)
      have hpm := hterm_single _ j i k ht.1 ht.2 hjo hio hko (ne_of_lt hik)
      have hy_val : yCoeff j i k tc = if t.1 = (i, j, k) ∧ c2 = 0 then 1 else 0 := by
        unfold yCoeff; dsimp only
        have htri_iff := sortedTri_iff (ne_of_lt hij).symm (ne_of_lt hjk) (ne_of_lt hik) tc.1
        have hst : sortedTri j i k (ne_of_lt hij).symm (ne_of_lt hjk) (ne_of_lt hik) = ⟨(i, j, k), hij, hjk⟩ :=
          ((sortedTri_iff (ne_of_lt hij).symm (ne_of_lt hjk) (ne_of_lt hik) ⟨(i, j, k), hij, hjk⟩).mp (by simp)).symm
        by_cases hteq : t.1 = (i, j, k)
        · have ht1 : t.1.1 = i := congrArg Prod.fst hteq
          have ht2 : t.1.2.1 = j := congrArg (fun p => p.2.1) hteq
          have ht3 : t.1.2.2 = k := congrArg (fun p => p.2.2) hteq
          have hcond : (j = tc.1.1.1 ∨ j = tc.1.1.2.1 ∨ j = tc.1.1.2.2) ∧
              (i = tc.1.1.1 ∨ i = tc.1.1.2.1 ∨ i = tc.1.1.2.2) ∧
              (k = tc.1.1.1 ∨ k = tc.1.1.2.1 ∨ k = tc.1.1.2.2) ∧
              j ≠ i ∧ j ≠ k ∧ i ≠ k := by
            dsimp only [tc]; rw [ht1, ht2, ht3]
            exact ⟨by simp, by simp, by simp, (ne_of_lt hij).symm, ne_of_lt hjk, ne_of_lt hik⟩
          rw [if_pos hcond]
          dsimp only [tc]
          rw [ht1, ht2]
          fin_cases c2 <;>
            simp [hteq, ne_of_lt hij, ne_of_lt hik, ne_of_lt hjk,
              (ne_of_lt hij).symm, (ne_of_lt hik).symm, (ne_of_lt hjk).symm]
        · have hne_tri : tc.1 ≠ sortedTri j i k (ne_of_lt hij).symm (ne_of_lt hjk) (ne_of_lt hik) := by
            rw [hst]; intro he; exact hteq (congrArg Subtype.val he)
          have hnot : ¬ ((j = tc.1.1.1 ∨ j = tc.1.1.2.1 ∨ j = tc.1.1.2.2) ∧
              (i = tc.1.1.1 ∨ i = tc.1.1.2.1 ∨ i = tc.1.1.2.2) ∧
              (k = tc.1.1.1 ∨ k = tc.1.1.2.1 ∨ k = tc.1.1.2.2) ∧
              j ≠ i ∧ j ≠ k ∧ i ≠ k) := by
            intro hc; exact hne_tri (htri_iff.mp ⟨hc.1, hc.2.1, hc.2.2.1⟩)
          rw [if_neg hnot, if_neg (by intro hc; exact hteq hc.1)]
      constructor
      · intro heq
        have h1 : t = ⟨(i, j, k), hio, hjo, hko, hij, hjk⟩ := (Prod.mk.inj (Sum.inr.inj heq)).1.symm
        have h2 : c2 = 0 := (Prod.mk.inj (Sum.inr.inj heq)).2.symm
        have ht1 : t.1 = (i, j, k) := congrArg Subtype.val h1
        rw [if_pos ⟨ht1, h2⟩] at hy_val
        dsimp only [basisHubOf]
        rcases hpm with h | h <;> rw [h, hy_val] <;> simp
      · intro hne
        have hnot : ¬ (t.1 = (i, j, k) ∧ c2 = 0) := by
          rintro ⟨h1, h2⟩
          apply hne; congr 1; exact Prod.ext (Subtype.ext h1.symm) h2.symm
        rw [if_neg hnot] at hy_val
        dsimp only [basisHubOf]
        rcases hpm with h | h <;> rw [h, hy_val] <;> simp
    · -- idx = 1: hub i on {o, i, j, k}
      have ht := hubTuple_mkHubSpec hio (ne_of_lt hij) (ne_of_lt hik) hjo.symm hko.symm (ne_of_lt hjk)
      have hpm := hterm_single _ i j k ht.1 ht.2 hio hjo hko (ne_of_lt hjk)
      have hy_val : yCoeff i j k tc = if t.1 = (i, j, k) ∧ c2 = 1 then 1 else 0 := by
        unfold yCoeff; dsimp only
        have htri_iff := sortedTri_iff (ne_of_lt hij) (ne_of_lt hik) (ne_of_lt hjk) tc.1
        have hst : sortedTri i j k (ne_of_lt hij) (ne_of_lt hik) (ne_of_lt hjk) = ⟨(i, j, k), hij, hjk⟩ :=
          ((sortedTri_iff (ne_of_lt hij) (ne_of_lt hik) (ne_of_lt hjk) ⟨(i, j, k), hij, hjk⟩).mp (by simp)).symm
        by_cases hteq : t.1 = (i, j, k)
        · have ht1 : t.1.1 = i := congrArg Prod.fst hteq
          have ht2 : t.1.2.1 = j := congrArg (fun p => p.2.1) hteq
          have ht3 : t.1.2.2 = k := congrArg (fun p => p.2.2) hteq
          have hcond : (i = tc.1.1.1 ∨ i = tc.1.1.2.1 ∨ i = tc.1.1.2.2) ∧
              (j = tc.1.1.1 ∨ j = tc.1.1.2.1 ∨ j = tc.1.1.2.2) ∧
              (k = tc.1.1.1 ∨ k = tc.1.1.2.1 ∨ k = tc.1.1.2.2) ∧
              i ≠ j ∧ i ≠ k ∧ j ≠ k := by
            dsimp only [tc]; rw [ht1, ht2, ht3]
            exact ⟨by simp, by simp, by simp, ne_of_lt hij, ne_of_lt hik, ne_of_lt hjk⟩
          rw [if_pos hcond]
          dsimp only [tc]
          rw [ht1, ht2]
          fin_cases c2 <;>
            simp [hteq, ne_of_lt hij, ne_of_lt hik, ne_of_lt hjk,
              (ne_of_lt hij).symm, (ne_of_lt hik).symm, (ne_of_lt hjk).symm]
        · have hne_tri : tc.1 ≠ sortedTri i j k (ne_of_lt hij) (ne_of_lt hik) (ne_of_lt hjk) := by
            rw [hst]; intro he; exact hteq (congrArg Subtype.val he)
          have hnot : ¬ ((i = tc.1.1.1 ∨ i = tc.1.1.2.1 ∨ i = tc.1.1.2.2) ∧
              (j = tc.1.1.1 ∨ j = tc.1.1.2.1 ∨ j = tc.1.1.2.2) ∧
              (k = tc.1.1.1 ∨ k = tc.1.1.2.1 ∨ k = tc.1.1.2.2) ∧
              i ≠ j ∧ i ≠ k ∧ j ≠ k) := by
            intro hc; exact hne_tri (htri_iff.mp ⟨hc.1, hc.2.1, hc.2.2.1⟩)
          rw [if_neg hnot, if_neg (by intro hc; exact hteq hc.1)]
      constructor
      · intro heq
        have h1 : t = ⟨(i, j, k), hio, hjo, hko, hij, hjk⟩ := (Prod.mk.inj (Sum.inr.inj heq)).1.symm
        have h2 : c2 = 1 := (Prod.mk.inj (Sum.inr.inj heq)).2.symm
        have ht1 : t.1 = (i, j, k) := congrArg Subtype.val h1
        rw [if_pos ⟨ht1, h2⟩] at hy_val
        dsimp only [basisHubOf]
        rcases hpm with h | h <;> rw [h, hy_val] <;> simp
      · intro hne
        have hnot : ¬ (t.1 = (i, j, k) ∧ c2 = 1) := by
          rintro ⟨h1, h2⟩
          apply hne; congr 1; exact Prod.ext (Subtype.ext h1.symm) h2.symm
        rw [if_neg hnot] at hy_val
        dsimp only [basisHubOf]
        rcases hpm with h | h <;> rw [h, hy_val] <;> simp

private lemma basisHubOf_star_eval {N : ℕ} {o s : Fin N} (hso : s ≠ o) (w : OffEdge o s) :
    ∃ tc : TriCoord N,
      (hubRow (basisHubOf hso (Sum.inl w)) tc = 1 ∨ hubRow (basisHubOf hso (Sum.inl w)) tc = -1) ∧
      ∀ w' : OffEdge o s, w' ≠ w → hubRow (basisHubOf hso (Sum.inl w')) tc = 0 := by
    rcases w with ⟨⟨⟨i, j⟩, hio, hjo, hij⟩, his, hjs⟩
    let t0 := sortedTri o i j hio.symm hjo.symm (ne_of_lt hij)
    -- Choose c2 : Fin 2 whose vertex in t0 is i (if i = t0.1 then 0 else 1, since i < j implies i ≠ t0.2.2!)
    have hi_ne_max : i ≠ t0.1.2.2 := by
      have ht0 := (sortedTri_iff hio.symm hjo.symm (ne_of_lt hij) t0).mpr rfl
      intro him
      rcases ht0.2.2 with hj | hj | hj
      · exact not_lt_of_gt (lt_trans t0.2.1 t0.2.2) (him ▸ hj ▸ hij)
      · exact not_lt_of_gt t0.2.2 (him ▸ hj ▸ hij)
      · exact ne_of_lt hij (him.trans hj.symm)
    let c2 : Fin 2 := if i = t0.1.1 then 0 else 1
    let tc : TriCoord N := (t0, c2)
    have hno_s : s ≠ t0.1.1 ∧ s ≠ t0.1.2.1 ∧ s ≠ t0.1.2.2 := by
      have ht0 := (sortedTri_iff hio.symm hjo.symm (ne_of_lt hij) t0).mpr rfl
      have hsub : ({t0.1.1, t0.1.2.1, t0.1.2.2} : Finset (Fin N)) = {o, i, j} := by
        have h1 : ({o, i, j} : Finset (Fin N)) ⊆ {t0.1.1, t0.1.2.1, t0.1.2.2} := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl | rfl; exact ht0.1; exact ht0.2.1; exact ht0.2.2
        have hc1 : ({o, i, j} : Finset (Fin N)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hio.symm, hjo.symm]), Finset.card_pair (ne_of_lt hij)]
        have hc2 : ({t0.1.1, t0.1.2.1, t0.1.2.2} : Finset (Fin N)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [ne_of_lt t0.2.1, ne_of_lt (lt_trans t0.2.1 t0.2.2)]),
              Finset.card_pair (ne_of_lt t0.2.2)]
        exact (Finset.eq_of_subset_of_card_le h1 (by omega)).symm
      have hns : s ∉ ({t0.1.1, t0.1.2.1, t0.1.2.2} : Finset (Fin N)) := by
        rw [hsub]; simp [hso, his.symm, hjs.symm]
      simpa [not_or] using hns
    have hy_zero_s : ∀ a b c : Fin N, (a = s ∨ b = s ∨ c = s) → yCoeff a b c tc = 0 := by
      intro a b c hs
      unfold yCoeff; dsimp only
      by_cases hc : (a = tc.1.1.1 ∨ a = tc.1.1.2.1 ∨ a = tc.1.1.2.2) ∧
          (b = tc.1.1.1 ∨ b = tc.1.1.2.1 ∨ b = tc.1.1.2.2) ∧
          (c = tc.1.1.1 ∨ c = tc.1.1.2.1 ∨ c = tc.1.1.2.2) ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c
      · exfalso
        rcases hs with rfl | rfl | rfl
        · rcases hc.1 with h | h | h <;> [exact absurd h hno_s.1; exact absurd h hno_s.2.1; exact absurd h hno_s.2.2]
        · rcases hc.2.1 with h | h | h <;> [exact absurd h hno_s.1; exact absurd h hno_s.2.1; exact absurd h hno_s.2.2]
        · rcases hc.2.2.1 with h | h | h <;> [exact absurd h hno_s.1; exact absurd h hno_s.2.1; exact absurd h hno_s.2.2]
      · exact if_neg hc
    refine ⟨tc, ?_, ?_⟩
    · let hm := mkHubSpec o s i j hso.symm hio.symm hjo.symm his.symm hjs.symm (ne_of_lt hij)
      have ht := hubTuple_mkHubSpec hso.symm hio.symm hjo.symm his.symm hjs.symm (ne_of_lt hij)
      obtain ⟨_, _, _, h12, h13, h23, _, _⟩ := hubTuple_distinct hm
      set u := (hubTuple hm).2.1
      set v := (hubTuple hm).2.2.1
      set w3 := (hubTuple hm).2.2.2
      have hpm : hubRow hm tc = yCoeff o i j tc ∨
          hubRow hm tc = -yCoeff o i j tc := by
        have hy_anti : ∀ x y : Fin N, yCoeff o y x tc = -yCoeff o x y tc := by
          intro x y; unfold yCoeff
          by_cases hc : (o = tc.1.1.1 ∨ o = tc.1.1.2.1 ∨ o = tc.1.1.2.2) ∧
              (x = tc.1.1.1 ∨ x = tc.1.1.2.1 ∨ x = tc.1.1.2.2) ∧
              (y = tc.1.1.1 ∨ y = tc.1.1.2.1 ∨ y = tc.1.1.2.2) ∧ o ≠ x ∧ o ≠ y ∧ x ≠ y
          · have hc' : (o = tc.1.1.1 ∨ o = tc.1.1.2.1 ∨ o = tc.1.1.2.2) ∧
                (y = tc.1.1.1 ∨ y = tc.1.1.2.1 ∨ y = tc.1.1.2.2) ∧
                (x = tc.1.1.1 ∨ x = tc.1.1.2.1 ∨ x = tc.1.1.2.2) ∧ o ≠ y ∧ o ≠ x ∧ y ≠ x :=
              ⟨hc.1, hc.2.2.1, hc.2.1, hc.2.2.2.2.1, hc.2.2.2.1, hc.2.2.2.2.2.symm⟩
            rw [if_pos hc', if_pos hc]; ring
          · have hc' : ¬ ((o = tc.1.1.1 ∨ o = tc.1.1.2.1 ∨ o = tc.1.1.2.2) ∧
                (y = tc.1.1.1 ∨ y = tc.1.1.2.1 ∨ y = tc.1.1.2.2) ∧
                (x = tc.1.1.1 ∨ x = tc.1.1.2.1 ∨ x = tc.1.1.2.2) ∧ o ≠ y ∧ o ≠ x ∧ y ≠ x) := by
              intro h'; exact hc ⟨h'.1, h'.2.2.1, h'.2.1, h'.2.2.2.2.1, h'.2.2.2.1, h'.2.2.2.2.2.symm⟩
            rw [if_neg hc', if_neg hc, neg_zero]
        have hu : u = s ∨ u = i ∨ u = j := by
          have : u ∈ ({s, i, j} : Finset (Fin N)) := by rw [← ht.2]; simp [u, hm]
          simpa using this
        have hv : v = s ∨ v = i ∨ v = j := by
          have : v ∈ ({s, i, j} : Finset (Fin N)) := by rw [← ht.2]; simp [v, hm]
          simpa using this
        have hw3 : w3 = s ∨ w3 = i ∨ w3 = j := by
          have : w3 ∈ ({s, i, j} : Finset (Fin N)) := by rw [← ht.2]; simp [w3, hm]
          simpa using this
        unfold hubRow
        change yCoeff (hubTuple hm).1 u v tc + yCoeff (hubTuple hm).1 v w3 tc + yCoeff (hubTuple hm).1 w3 u tc = yCoeff o i j tc ∨
          yCoeff (hubTuple hm).1 u v tc + yCoeff (hubTuple hm).1 v w3 tc + yCoeff (hubTuple hm).1 w3 u tc = -yCoeff o i j tc
        rw [ht.1]
        rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv <;> rcases hw3 with hw3 | hw3 | hw3 <;>
          try (first | exact absurd (hu.trans hv.symm) h12 | exact absurd (hu.trans hw3.symm) h13 | exact absurd (hv.trans hw3.symm) h23)
        · rw [hu, hv, hw3, hy_zero_s o s i (Or.inr (Or.inl rfl)), hy_zero_s o j s (Or.inr (Or.inr rfl))]; left; ring
        · rw [hu, hv, hw3, hy_zero_s o s j (Or.inr (Or.inl rfl)), hy_zero_s o i s (Or.inr (Or.inr rfl)), hy_anti i j]; right; ring
        · rw [hu, hv, hw3, hy_zero_s o i s (Or.inr (Or.inr rfl)), hy_zero_s o s j (Or.inr (Or.inl rfl)), hy_anti i j]; right; ring
        · rw [hu, hv, hw3, hy_zero_s o j s (Or.inr (Or.inr rfl)), hy_zero_s o s i (Or.inr (Or.inl rfl))]; left; ring
        · rw [hu, hv, hw3, hy_zero_s o j s (Or.inr (Or.inr rfl)), hy_zero_s o s i (Or.inr (Or.inl rfl))]; left; ring
        · rw [hu, hv, hw3, hy_zero_s o i s (Or.inr (Or.inr rfl)), hy_zero_s o s j (Or.inr (Or.inl rfl)), hy_anti i j]; right; ring
      have hy_val : yCoeff o i j tc = 1 := by
        have ht0 := (sortedTri_iff hio.symm hjo.symm (ne_of_lt hij) t0).mpr rfl
        unfold yCoeff; dsimp only [tc]
        have hcond : (o = t0.1.1 ∨ o = t0.1.2.1 ∨ o = t0.1.2.2) ∧
            (i = t0.1.1 ∨ i = t0.1.2.1 ∨ i = t0.1.2.2) ∧
            (j = t0.1.1 ∨ j = t0.1.2.1 ∨ j = t0.1.2.2) ∧ o ≠ i ∧ o ≠ j ∧ i ≠ j :=
          ⟨ht0.1, ht0.2.1, ht0.2.2, hio.symm, hjo.symm, ne_of_lt hij⟩
        rw [if_pos hcond]
        dsimp only [c2]
        by_cases hi1 : i = t0.1.1
        · have hj1 : j ≠ t0.1.1 := fun h => ne_of_lt hij (hi1.trans h.symm)
          simp only [hi1, ↓reduceIte, Fin.isValue, hj1, sub_zero]
        · have hi2 : i = t0.1.2.1 := by rcases ht0.2.1 with h | h | h <;> [exact absurd h hi1; exact h; exact absurd h hi_ne_max]
          have hj2 : j ≠ t0.1.2.1 := fun h => ne_of_lt hij (hi2.trans h.symm)
          have hne21 : t0.1.2.1 ≠ t0.1.1 := (ne_of_lt t0.2.1).symm
          simp only [hi2, hne21, ↓reduceIte, Fin.isValue, Fin.reduceEq, hj2, sub_zero]
      dsimp only [basisHubOf]
      rcases hpm with h | h <;> rw [h, hy_val] <;> simp
    · intro w' hw'
      rcases w' with ⟨⟨⟨i', j'⟩, hio', hjo', hij'⟩, his', hjs'⟩
      have ht := hubTuple_mkHubSpec hso.symm hio'.symm hjo'.symm his'.symm hjs'.symm (ne_of_lt hij')
      have hne_pair : ({i', j'} : Finset (Fin N)) ≠ {i, j} := by
        intro heq
        apply hw'
        apply Subtype.ext; apply Subtype.ext
        have h1 : i' ∈ ({i, j} : Finset (Fin N)) := heq ▸ (by simp)
        have h2 : j' ∈ ({i, j} : Finset (Fin N)) := heq ▸ (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
        · exact absurd hij' (lt_irrefl _)
        · rfl
        · exact absurd (lt_trans hij' hij) (lt_irrefl _)
        · exact absurd hij' (lt_irrefl _)
      have ht0_sub : ∀ x : Fin N, (x = t0.1.1 ∨ x = t0.1.2.1 ∨ x = t0.1.2.2) → x = o ∨ x = i ∨ x = j := by
        have ht0 := (sortedTri_iff hio.symm hjo.symm (ne_of_lt hij) t0).mpr rfl
        have hsub : ({o, i, j} : Finset (Fin N)) ⊆ {t0.1.1, t0.1.2.1, t0.1.2.2} := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl | rfl; exact ht0.1; exact ht0.2.1; exact ht0.2.2
        have hc1 : ({o, i, j} : Finset (Fin N)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hio.symm, hjo.symm]), Finset.card_pair (ne_of_lt hij)]
        have hc2 : ({t0.1.1, t0.1.2.1, t0.1.2.2} : Finset (Fin N)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [ne_of_lt t0.2.1, ne_of_lt (lt_trans t0.2.1 t0.2.2)]),
              Finset.card_pair (ne_of_lt t0.2.2)]
        have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
        intro x hx
        have xm : x ∈ ({o, i, j} : Finset (Fin N)) := by
          rw [heq]; simp only [Finset.mem_insert, Finset.mem_singleton]; exact hx
        simpa using xm
      have hy0 : ∀ u v : Fin N, u ∈ ({s, i', j'} : Finset (Fin N)) → v ∈ ({s, i', j'} : Finset (Fin N)) →
          u ≠ v → yCoeff o u v tc = 0 := by
        intro u v hu hv huv
        by_cases hus : u = s
        · exact hy_zero_s o u v (Or.inr (Or.inl hus))
        · by_cases hvs : v = s
          · exact hy_zero_s o u v (Or.inr (Or.inr hvs))
          · unfold yCoeff; dsimp only
            by_cases hc : (o = tc.1.1.1 ∨ o = tc.1.1.2.1 ∨ o = tc.1.1.2.2) ∧
                (u = tc.1.1.1 ∨ u = tc.1.1.2.1 ∨ u = tc.1.1.2.2) ∧
                (v = tc.1.1.1 ∨ v = tc.1.1.2.1 ∨ v = tc.1.1.2.2) ∧ o ≠ u ∧ o ≠ v ∧ u ≠ v
            · exfalso
              have hu_ij : u = i ∨ u = j := by
                rcases ht0_sub u hc.2.1 with h | h | h
                · exact absurd h.symm hc.2.2.2.1
                · exact Or.inl h
                · exact Or.inr h
              have hv_ij : v = i ∨ v = j := by
                rcases ht0_sub v hc.2.2.1 with h | h | h
                · exact absurd h.symm hc.2.2.2.2.1
                · exact Or.inl h
                · exact Or.inr h
              have huv_eq : ({u, v} : Finset (Fin N)) = {i, j} := by
                rcases hu_ij with hu_eq | hu_eq <;> rcases hv_ij with hv_eq | hv_eq
                · exact absurd (hu_eq.trans hv_eq.symm) huv
                · rw [hu_eq, hv_eq]
                · rw [hu_eq, hv_eq]; exact Finset.pair_comm j i
                · exact absurd (hu_eq.trans hv_eq.symm) huv
              have huv_eq' : ({u, v} : Finset (Fin N)) = {i', j'} := by
                have hu' : u = i' ∨ u = j' := by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                  rcases hu with h | h | h
                  · exact absurd h hus
                  · exact Or.inl h
                  · exact Or.inr h
                have hv' : v = i' ∨ v = j' := by
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                  rcases hv with h | h | h
                  · exact absurd h hvs
                  · exact Or.inl h
                  · exact Or.inr h
                rcases hu' with hu_eq | hu_eq <;> rcases hv' with hv_eq | hv_eq
                · exact absurd (hu_eq.trans hv_eq.symm) huv
                · rw [hu_eq, hv_eq]
                · rw [hu_eq, hv_eq]; exact Finset.pair_comm j' i'
                · exact absurd (hu_eq.trans hv_eq.symm) huv
              exact hne_pair (huv_eq'.symm.trans huv_eq)
            · exact if_neg hc
      let hm' := mkHubSpec o s i' j' hso.symm hio'.symm hjo'.symm his'.symm hjs'.symm (ne_of_lt hij')
      obtain ⟨_, _, _, h12, h13, h23, _, _⟩ := hubTuple_distinct hm'
      unfold hubRow
      dsimp only [basisHubOf]
      change yCoeff (hubTuple hm').1 (hubTuple hm').2.1 (hubTuple hm').2.2.1 tc +
        yCoeff (hubTuple hm').1 (hubTuple hm').2.2.1 (hubTuple hm').2.2.2 tc +
        yCoeff (hubTuple hm').1 (hubTuple hm').2.2.2 (hubTuple hm').2.1 tc = 0
      rw [ht.1]
      have hm1 : (hubTuple hm').2.1 ∈ ({s, i', j'} : Finset (Fin N)) := by rw [← ht.2]; simp [hm']
      have hm2 : (hubTuple hm').2.2.1 ∈ ({s, i', j'} : Finset (Fin N)) := by rw [← ht.2]; simp [hm']
      have hm3 : (hubTuple hm').2.2.2 ∈ ({s, i', j'} : Finset (Fin N)) := by rw [← ht.2]; simp [hm']
      rw [hy0 _ _ hm1 hm2 h12, hy0 _ _ hm2 hm3 h23, hy0 _ _ hm3 hm1 h13.symm]
      ring

private lemma basisHubOf_li {N : ℕ} {o s : Fin N} (hso : s ≠ o) :
    LinearIndependent ℝ (fun z : OffEdge o s ⊕ (WTri o × Fin 2) => hubRow (basisHubOf hso z)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h_inr : ∀ t : WTri o, ∀ c2 : Fin 2, g (Sum.inr (t, c2)) = 0 := by
    intro t c2
    let tc : TriCoord N := (⟨t.1, t.2.2.2.2.1, t.2.2.2.2.2⟩, c2)
    have hev := congrFun hg tc
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hev
    rw [Finset.sum_eq_single (Sum.inr (t, c2))] at hev
    · rcases (basisHubOf_tri_eval hso (Sum.inr (t, c2)) t c2).1 rfl with h1 | h1 <;> rw [h1] at hev <;> linarith
    · intro z _ hne
      rw [(basisHubOf_tri_eval hso z t c2).2 hne, mul_zero]
    · simp
  have h_inl : ∀ w : OffEdge o s, g (Sum.inl w) = 0 := by
    intro w
    obtain ⟨tc, hpm, hzero⟩ := basisHubOf_star_eval hso w
    have hev := congrFun hg tc
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hev
    rw [Finset.sum_eq_single (Sum.inl w)] at hev
    · rcases hpm with h1 | h1 <;> rw [h1] at hev <;> linarith
    · intro z _ hne
      rcases z with w' | ⟨t, c2⟩
      · rw [hzero w' (fun h => hne (congrArg Sum.inl h)), mul_zero]
      · rw [h_inr t c2, zero_mul]
    · simp
  intro z
  rcases z with w | ⟨t, c2⟩
  · exact h_inl w
  · exact h_inr t c2

private lemma basisHubOf_surj {N : ℕ} {o s : Fin N} (hso : s ≠ o)
    (h : HubSpec N) (hh : h ∈ explicitBasisHubs o s) :
    ∃ z : OffEdge o s ⊕ (WTri o × Fin 2), basisHubOf hso z = h := by
  unfold explicitBasisHubs at hh
  have hcond := (Finset.mem_filter.mp hh).2
  obtain ⟨h1, h2, h3, h4, h5, h6, hbc, hcd⟩ := hubTuple_distinct h
  set a := (hubTuple h).1; set b := (hubTuple h).2.1
  set c := (hubTuple h).2.2.1; set d' := (hubTuple h).2.2.2
  have huniq_hub : ∀ h' : HubSpec N,
      (hubTuple h').1 = a →
      ({(hubTuple h').2.1, (hubTuple h').2.2.1, (hubTuple h').2.2.2} : Finset (Fin N)) = {b, c, d'} →
      h' = h := by
    intro h' ha' hset'
    -- Same 4-set implies h'.1 = h.1, same hub implies h'.2 = h.2!
    have hq4 : ∀ x : HubSpec N,
        ({x.1.1.1, x.1.1.2.1, x.1.1.2.2.1, x.1.1.2.2.2} : Finset (Fin N)) =
        {(hubTuple x).1, (hubTuple x).2.1, (hubTuple x).2.2.1, (hubTuple x).2.2.2} := by
      rintro ⟨q, idx⟩
      fin_cases idx <;> ext u <;> simp only [hubTuple, Finset.mem_insert, Finset.mem_singleton] <;>
        (constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp)
    have hq_eq : h'.1 = h.1 := by
      have hS : ({h'.1.1.1, h'.1.1.2.1, h'.1.1.2.2.1, h'.1.1.2.2.2} : Finset (Fin N)) =
          {h.1.1.1, h.1.1.2.1, h.1.1.2.2.1, h.1.1.2.2.2} := by
        rw [hq4 h', hq4 h, ha']
        ext u
        have hu : u ∈ ({(hubTuple h').2.1, (hubTuple h').2.2.1, (hubTuple h').2.2.2} : Finset (Fin N)) ↔
            u ∈ ({b, c, d'} : Finset (Fin N)) := by rw [hset']
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
        exact or_congr_right hu
      -- Two sorted 4-tuples with the same underlying Finset are equal!
      apply Subtype.ext
      let m1 : Fin 4 → Fin N := ![h'.1.1.1, h'.1.1.2.1, h'.1.1.2.2.1, h'.1.1.2.2.2]
      let m2 : Fin 4 → Fin N := ![h.1.1.1, h.1.1.2.1, h.1.1.2.2.1, h.1.1.2.2.2]
      have hm1 : StrictMono m1 := by
        intro i j hij
        fin_cases i <;> fin_cases j <;>
          simp only [Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two,
            show ((3 : Fin 4) : ℕ) = 3 from rfl] at hij <;>
          try omega
        all_goals
          dsimp only [m1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
          first | exact h'.1.2.1 | exact h'.1.2.2.1 | exact h'.1.2.2.2 |
            exact lt_trans h'.1.2.1 h'.1.2.2.1 | exact lt_trans h'.1.2.2.1 h'.1.2.2.2 |
            exact lt_trans (lt_trans h'.1.2.1 h'.1.2.2.1) h'.1.2.2.2
      have hm2 : StrictMono m2 := by
        intro i j hij
        fin_cases i <;> fin_cases j <;>
          simp only [Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two,
            show ((3 : Fin 4) : ℕ) = 3 from rfl] at hij <;>
          try omega
        all_goals
          dsimp only [m2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
          first | exact h.1.2.1 | exact h.1.2.2.1 | exact h.1.2.2.2 |
            exact lt_trans h.1.2.1 h.1.2.2.1 | exact lt_trans h.1.2.2.1 h.1.2.2.2 |
            exact lt_trans (lt_trans h.1.2.1 h.1.2.2.1) h.1.2.2.2
      have hr : Set.range m1 = Set.range m2 := by
        ext u
        have hrange_eq : ∀ (x0 x1 x2 x3 : Fin N),
            u ∈ Set.range (![x0, x1, x2, x3] : Fin 4 → Fin N) ↔ u ∈ ({x0, x1, x2, x3} : Finset (Fin N)) := by
          intro x0 x1 x2 x3
          simp only [Set.mem_range, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨k, rfl⟩
            fin_cases k <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one]
          · rintro (rfl | rfl | rfl | rfl)
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
            · exact ⟨2, rfl⟩
            · exact ⟨3, rfl⟩
        change u ∈ Set.range (![h'.1.1.1, h'.1.1.2.1, h'.1.1.2.2.1, h'.1.1.2.2.2] : Fin 4 → Fin N) ↔
          u ∈ Set.range (![h.1.1.1, h.1.1.2.1, h.1.1.2.2.1, h.1.1.2.2.2] : Fin 4 → Fin N)
        rw [hrange_eq, hrange_eq, hS]
      have heq := (StrictMono.range_inj_of_wellFoundedLT hm1 hm2).mp hr
      have e0 := congrFun heq 0; have e1 := congrFun heq 1
      have e2 := congrFun heq 2; have e3 := congrFun heq 3
      exact Prod.ext e0 (Prod.ext e1 (Prod.ext e2 e3))
    rcases h' with ⟨q', i'⟩; rcases h with ⟨q, i⟩
    dsimp only at hq_eq; subst hq_eq
    congr 1
    have ha_eq : (hubTuple (q', i')).1 = (hubTuple (q', i)).1 := ha'
    have h01 := q'.2.1; have h12 := q'.2.2.1; have h23 := q'.2.2.2
    fin_cases i' <;> fin_cases i <;> simp [hubTuple] at ha_eq ⊢ <;>
      first | exact absurd ha_eq (ne_of_lt h01) | exact absurd ha_eq (ne_of_lt (lt_trans h01 h12)) |
        exact absurd ha_eq (ne_of_lt (lt_trans (lt_trans h01 h12) h23)) |
        exact absurd ha_eq (ne_of_lt h12) | exact absurd ha_eq (ne_of_lt (lt_trans h12 h23)) |
        exact absurd ha_eq (ne_of_lt h23) |
        exact absurd ha_eq.symm (ne_of_lt h01) | exact absurd ha_eq.symm (ne_of_lt (lt_trans h01 h12)) |
        exact absurd ha_eq.symm (ne_of_lt (lt_trans (lt_trans h01 h12) h23)) |
        exact absurd ha_eq.symm (ne_of_lt h12) | exact absurd ha_eq.symm (ne_of_lt (lt_trans h12 h23)) |
        exact absurd ha_eq.symm (ne_of_lt h23)
  rcases hcond with ⟨hao, hsb | hsc | hsd⟩ | ⟨hao, hbo | hco | hdo, hlt_a⟩
  · -- a = o, b = s => W2 edge (c, d')
    have ha_o : a = o := hao
    have hb_s : b = s := hsb
    refine ⟨Sum.inl ⟨⟨(c, d'), fun hx => h2 (ha_o.trans hx.symm), fun hx => h3 (ha_o.trans hx.symm), hcd⟩,
      fun hx => h4 (hb_s.trans hx.symm), fun hx => h5 (hb_s.trans hx.symm)⟩, ?_⟩
    apply huniq_hub <;> dsimp only [basisHubOf]
    · rw [(hubTuple_mkHubSpec _ _ _ _ _ _).1, ha_o]
    · rw [(hubTuple_mkHubSpec _ _ _ _ _ _).2, hb_s]
  · -- a = o, c = s => W2 edge (b, d')
    have ha_o : a = o := hao
    have hc_s : c = s := hsc
    refine ⟨Sum.inl ⟨⟨(b, d'), fun hx => h1 (ha_o.trans hx.symm), fun hx => h3 (ha_o.trans hx.symm), lt_trans hbc hcd⟩,
      fun hx => h4 (hx.trans hc_s.symm), fun hx => h6 (hc_s.trans hx.symm)⟩, ?_⟩
    apply huniq_hub <;> dsimp only [basisHubOf]
    · rw [(hubTuple_mkHubSpec _ _ _ _ _ _).1, ha_o]
    · rw [(hubTuple_mkHubSpec _ _ _ _ _ _).2, hc_s]; ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (rfl | rfl | rfl) <;> simp
  · -- a = o, d' = s => W2 edge (b, c)
    have ha_o : a = o := hao
    have hd_s : d' = s := hsd
    refine ⟨Sum.inl ⟨⟨(b, c), fun hx => h1 (ha_o.trans hx.symm), fun hx => h2 (ha_o.trans hx.symm), hbc⟩,
      fun hx => h5 (hx.trans hd_s.symm), fun hx => h6 (hx.trans hd_s.symm)⟩, ?_⟩
    apply huniq_hub <;> dsimp only [basisHubOf]
    · rw [(hubTuple_mkHubSpec _ _ _ _ _ _).1, ha_o]
    · rw [(hubTuple_mkHubSpec _ _ _ _ _ _).2, hd_s]; ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (rfl | rfl | rfl) <;> simp
  · -- b = o, a ≠ o, remaining non-o are c < d'
    have hb_o : b = o := hbo
    have hc_o : c ≠ o := fun hx => h4 (hb_o.trans hx.symm)
    have hd_o : d' ≠ o := fun hx => h5 (hb_o.trans hx.symm)
    rcases lt_or_gt_of_ne h2 with hac | hca
    · -- a < c < d': WTri (a, c, d'), idx = 1 (hub = smallest = a)
      refine ⟨Sum.inr (⟨(a, c, d'), hao, hc_o, hd_o, hac, hcd⟩, 1), ?_⟩
      apply huniq_hub <;> dsimp only [basisHubOf]
      · exact (hubTuple_mkHubSpec _ _ _ _ _ _).1
      · rw [(hubTuple_mkHubSpec _ _ _ _ _ _).2, hb_o]
    · -- c < a < d' (since a < d' from hlt_a): WTri (c, a, d'), idx = 0 (hub = middle = a)
      have had_lt : a < d' := by
        rcases hlt_a with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩
        · exact absurd hb_o h
        · exact absurd (lt_trans hca h) (lt_irrefl _)
        · exact h
      refine ⟨Sum.inr (⟨(c, a, d'), hc_o, hao, hd_o, hca, had_lt⟩, 0), ?_⟩
      apply huniq_hub <;> dsimp only [basisHubOf]
      · exact (hubTuple_mkHubSpec _ _ _ _ _ _).1
      · rw [(hubTuple_mkHubSpec _ _ _ _ _ _).2, hb_o]
  · -- c = o, a ≠ o, remaining non-o are b < d'
    have hc_o : c = o := hco
    have hb_o : b ≠ o := fun hx => h4 (hx.trans hc_o.symm)
    have hd_o : d' ≠ o := fun hx => h6 (hc_o.trans hx.symm)
    rcases lt_or_gt_of_ne h1 with hab | hba
    · refine ⟨Sum.inr (⟨(a, b, d'), hao, hb_o, hd_o, hab, lt_trans hbc hcd⟩, 1), ?_⟩
      apply huniq_hub <;> dsimp only [basisHubOf]
      · exact (hubTuple_mkHubSpec _ _ _ _ _ _).1
      · rw [(hubTuple_mkHubSpec _ _ _ _ _ _).2, hc_o]; ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (rfl | rfl | rfl) <;> simp
    · have had_lt : a < d' := by
        rcases hlt_a with ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩
        · exact absurd (lt_trans hba h) (lt_irrefl _)
        · exact absurd hc_o h
        · exact h
      refine ⟨Sum.inr (⟨(b, a, d'), hb_o, hao, hd_o, hba, had_lt⟩, 0), ?_⟩
      apply huniq_hub <;> dsimp only [basisHubOf]
      · exact (hubTuple_mkHubSpec _ _ _ _ _ _).1
      · rw [(hubTuple_mkHubSpec _ _ _ _ _ _).2, hc_o]; ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (rfl | rfl | rfl) <;> simp
  · -- d' = o, a ≠ o, remaining non-o are b < c
    have hd_o : d' = o := hdo
    have hb_o : b ≠ o := fun hx => h5 (hx.trans hd_o.symm)
    have hc_o : c ≠ o := fun hx => h6 (hx.trans hd_o.symm)
    rcases lt_or_gt_of_ne h1 with hab | hba
    · refine ⟨Sum.inr (⟨(a, b, c), hao, hb_o, hc_o, hab, hbc⟩, 1), ?_⟩
      apply huniq_hub <;> dsimp only [basisHubOf]
      · exact (hubTuple_mkHubSpec _ _ _ _ _ _).1
      · rw [(hubTuple_mkHubSpec _ _ _ _ _ _).2, hd_o]; ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (rfl | rfl | rfl) <;> simp
    · have hac_lt : a < c := by
        rcases hlt_a with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩
        · exact absurd (lt_trans hba h) (lt_irrefl _)
        · exact h
        · exact absurd hd_o h
      refine ⟨Sum.inr (⟨(b, a, c), hb_o, hao, hc_o, hba, hac_lt⟩, 0), ?_⟩
      apply huniq_hub <;> dsimp only [basisHubOf]
      · exact (hubTuple_mkHubSpec _ _ _ _ _ _).1
      · rw [(hubTuple_mkHubSpec _ _ _ _ _ _).2, hd_o]; ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; constructor <;> rintro (rfl | rfl | rfl) <;> simp
private lemma card_offEdge {N : ℕ} {o s : Fin N} (hso : s ≠ o) :
    Fintype.card (OffEdge o s) = (N - 2).choose 2 := by
  let V2 := {x : Fin N // x ≠ o ∧ x ≠ s}
  have hcardV2 : Fintype.card V2 = N - 2 := by
    have h1 : Fintype.card ((Finset.univ.erase o).erase s) =
        ((Finset.univ.erase o).erase s : Finset (Fin N)).card := Fintype.card_coe _
    have h2 : ((Finset.univ.erase o).erase s : Finset (Fin N)).card = N - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hso, Finset.mem_univ s⟩),
          Finset.card_erase_of_mem (Finset.mem_univ o), Finset.card_univ, Fintype.card_fin]
      omega
    rw [← h2, ← h1]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun ⟨x, hx1, hx2⟩ => ⟨x, Finset.mem_erase.mpr ⟨hx2, Finset.mem_erase.mpr ⟨hx1, Finset.mem_univ x⟩⟩⟩
        invFun := fun ⟨x, hx⟩ => let h := Finset.mem_erase.mp hx; ⟨x, (Finset.mem_erase.mp h.2).1, h.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  let iso := (Fintype.orderIsoFinOfCardEq V2 hcardV2).symm
  rw [← card_strict_pairs (N - 2)]
  refine Fintype.card_congr ?_
  exact
    { toFun := fun w => ⟨(iso ⟨w.1.1.1, w.1.2.1, w.2.1⟩, iso ⟨w.1.1.2, w.1.2.2.1, w.2.2⟩),
        iso.strictMono w.1.2.2.2⟩
      invFun := fun p =>
        ⟨⟨((iso.symm p.1.1).1, (iso.symm p.1.2).1),
          (iso.symm p.1.1).2.1, (iso.symm p.1.2).2.1, iso.symm.strictMono p.2⟩,
          (iso.symm p.1.1).2.2, (iso.symm p.1.2).2.2⟩
      left_inv := fun ⟨⟨⟨_, _⟩, _, _, _⟩, _, _⟩ => by simp
      right_inv := fun ⟨⟨_, _⟩, _⟩ => by simp }

private noncomputable def basisHubOf_equiv {N : ℕ} {o s : Fin N} (hso : s ≠ o) :
    OffEdge o s ⊕ (WTri o × Fin 2) ≃ explicitBasisHubs o s :=
  Equiv.ofBijective (fun z => ⟨basisHubOf hso z, basisHubOf_mem hso z⟩)
    ⟨fun z₁ z₂ h => (basisHubOf_li hso).injective (congrArg (fun x : explicitBasisHubs o s => hubRow x.1) h),
     fun ⟨h, hh⟩ => let ⟨z, hz⟩ := basisHubOf_surj hso h hh; ⟨z, Subtype.ext hz⟩⟩

/-- `explicitBasisHubs o s` has exact cardinality `R`, is linearly independent, and spans `ker Bᵀ`. -/
lemma explicitBasisHubs_spec {N : ℕ} (hN : 3 ≤ N) (o s : Fin N) (hso : s ≠ o) :
    let R := 2 * N.choose 3 + 1 - N.choose 2
    let Bset := explicitBasisHubs o s
    Bset.card = R ∧
    LinearIndependent ℝ (fun h : Bset => hubRow h.1) ∧
    Submodule.span ℝ (hubRow '' (Bset : Set (HubSpec N))) =
      Submodule.span ℝ (Set.range (hubRow : HubSpec N → TriCoord N → ℝ)) ∧
    (∀ v : TriCoord N → ℝ,
      v ∈ Submodule.span ℝ (Set.range (hubRow : HubSpec N → TriCoord N → ℝ)) ↔
        ∀ x : EdgeIdx N → ℝ, ∑ c : TriCoord N, v c * lengthDiffMap N x c = 0) ∧
    Module.finrank ℝ (Submodule.span ℝ (Set.range (hubRow : HubSpec N → TriCoord N → ℝ))) = R := by
  intro R Bset
  let eBij := basisHubOf_equiv hso
  have hcardB : Bset.card = R := by
    dsimp only [R, Bset]
    rw [← Fintype.card_coe, ← Fintype.card_congr eBij, Fintype.card_sum, Fintype.card_prod,
        card_offEdge hso, card_wTri, Fintype.card_fin, mul_comm _ 2, ← choose_R_identity hN]
  have hliB : LinearIndependent ℝ (fun h : Bset => hubRow h.1) := by
    have hcomp : (fun z => hubRow (basisHubOf hso z)) = (fun h : Bset => hubRow h.1) ∘ eBij := rfl
    have hli := basisHubOf_li hso
    rw [hcomp] at hli
    exact (linearIndependent_equiv eBij).mp hli
  -- Subspace ker Bᵀ (annihilator of range (lengthDiffMap N))
  let Ann : Submodule ℝ (TriCoord N → ℝ) :=
    { carrier := {v | ∀ x : EdgeIdx N → ℝ, ∑ c : TriCoord N, v c * lengthDiffMap N x c = 0}
      zero_mem' := fun _ => by simp
      add_mem' := fun {a b} ha hb x => by simp [add_mul, Finset.sum_add_distrib, ha x, hb x]
      smul_mem' := fun c {a} ha x => by simp [mul_assoc, ← Finset.mul_sum, ha x] }
  have hAnn_dim : Module.finrank ℝ Ann = R := by
    have hrank_B : Module.finrank ℝ (LinearMap.range (lengthDiffMap N)) = N.choose 2 - 1 := by
      have h1 := LinearMap.finrank_range_add_finrank_ker (lengthDiffMap N)
      rw [(ker_lengthDiffMap hN).2, Module.finrank_pi, card_edgeIdx] at h1
      omega
    -- Orthogonal complement dimension: finrank Ann + finrank (range B) = 2 * C(N, 3)
    let evalB : (TriCoord N → ℝ) →ₗ[ℝ] Module.Dual ℝ (LinearMap.range (lengthDiffMap N)) :=
      { toFun := fun v =>
          { toFun := fun y => ∑ c : TriCoord N, v c * y.1 c
            map_add' := fun y₁ y₂ => by simp [mul_add, Finset.sum_add_distrib]
            map_smul' := fun a y => by
              simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro c _; ring }
        map_add' := fun v₁ v₂ => by ext y; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun a v => by ext y; simp [Finset.mul_sum, mul_assoc] }
    have hker_evalB : LinearMap.ker evalB = Ann := by
      ext v
      constructor
      · intro hv x
        have h := congrArg (fun l : Module.Dual ℝ (LinearMap.range (lengthDiffMap N)) =>
          l ⟨lengthDiffMap N x, ⟨x, rfl⟩⟩) hv
        exact h
      · intro hv
        ext ⟨y, x, rfl⟩
        exact hv x
    have hsurj_evalB : Function.Surjective evalB := by
      intro l
      obtain ⟨q, hq⟩ := Submodule.exists_isCompl (LinearMap.range (lengthDiffMap N))
      let l' : (TriCoord N → ℝ) →ₗ[ℝ] ℝ := l.comp (Submodule.projectionOnto _ q hq)
      have hl' : ∀ y : LinearMap.range (lengthDiffMap N), l' y.1 = l y := fun y => by
        dsimp only [l']
        rw [LinearMap.comp_apply, Submodule.projectionOnto_apply_left hq]
      refine ⟨fun c => l' (fun c' => if c' = c then 1 else 0), ?_⟩
      ext ⟨y, hy⟩
      have hy_exp : y = ∑ c : TriCoord N, y c • (fun c' => if c' = c then (1 : ℝ) else 0) := by
        funext c'; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      change ∑ c : TriCoord N, l' (fun c' => if c' = c then 1 else 0) * y c = l ⟨y, hy⟩
      rw [← hl' ⟨y, hy⟩]
      change _ = l' y
      conv_rhs => rw [hy_exp, map_sum]
      apply Finset.sum_congr rfl
      intro c _; rw [map_smul, smul_eq_mul, mul_comm]
    have hrn := LinearMap.finrank_range_add_finrank_ker evalB
    rw [LinearMap.range_eq_top.mpr hsurj_evalB, finrank_top, Subspace.dual_finrank_eq,
        hrank_B, hker_evalB, Module.finrank_pi, Fintype.card_prod, card_triIdx,
        Fintype.card_fin, mul_comm _ 2] at hrn
    have hchoose_ge : 1 ≤ N.choose 2 := by
      obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
      have h1 : (k + 3).choose 2 = (k + 2).choose 1 + (k + 2).choose 2 := Nat.choose_succ_succ (k + 2) 1
      have h2 : (k + 2).choose 1 = k + 2 := Nat.choose_one_right (k + 2)
      omega
    have hchoose_le : N.choose 2 ≤ 2 * N.choose 3 + 1 := by
      obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
      have h1 : (k + 3).choose 3 = (k + 2).choose 2 + (k + 2).choose 3 := Nat.choose_succ_succ (k + 2) 2
      have h2 : (k + 3).choose 2 = (k + 2).choose 1 + (k + 2).choose 2 := Nat.choose_succ_succ (k + 2) 1
      have h3 : (k + 2).choose 2 = (k + 1).choose 1 + (k + 1).choose 2 := Nat.choose_succ_succ (k + 1) 1
      have h4 : (k + 2).choose 1 = k + 2 := Nat.choose_one_right (k + 2)
      have h5 : (k + 1).choose 1 = k + 1 := Nat.choose_one_right (k + 1)
      omega
    dsimp only [R]
    omega
  have hB_le_all : Submodule.span ℝ (hubRow '' (Bset : Set (HubSpec N))) ≤
      Submodule.span ℝ (Set.range (hubRow : HubSpec N → TriCoord N → ℝ)) := by
    apply Submodule.span_mono
    rintro _ ⟨h, _, rfl⟩; exact ⟨h, rfl⟩
  have hall_le_Ann : Submodule.span ℝ (Set.range (hubRow : HubSpec N → TriCoord N → ℝ)) ≤ Ann := by
    rw [Submodule.span_le]
    rintro _ ⟨h, rfl⟩ x
    exact inner_hubRow_lengthDiffMap h x
  have hdim_B : Module.finrank ℝ (Submodule.span ℝ (hubRow '' (Bset : Set (HubSpec N)))) = R := by
    have himg : hubRow '' (Bset : Set (HubSpec N)) = Set.range (fun h : Bset => hubRow h.1) := by
      ext x; simp
    rw [himg, finrank_span_eq_card hliB, Fintype.card_coe, hcardB]
  have hB_eq_Ann : Submodule.span ℝ (hubRow '' (Bset : Set (HubSpec N))) = Ann :=
    Submodule.eq_of_le_of_finrank_eq (le_trans hB_le_all hall_le_Ann) (by rw [hdim_B, hAnn_dim])
  have hall_eq_Ann : Submodule.span ℝ (Set.range (hubRow : HubSpec N → TriCoord N → ℝ)) = Ann :=
    le_antisymm hall_le_Ann (hB_eq_Ann ▸ hB_le_all)
  refine ⟨hcardB, hliB, hB_eq_Ann.trans hall_eq_Ann.symm, ?_, by rw [hall_eq_Ann, hAnn_dim]⟩
  intro v; rw [hall_eq_Ann]; rfl

/-- Duality: `d ∈ range B` iff `d` is orthogonal to `ker Bᵀ` (= `span (range hubRow)`). -/
lemma mem_range_lengthDiffMap_iff {N : ℕ} (hN : 3 ≤ N) (d : TriCoord N → ℝ) :
    (∃ x : EdgeIdx N → ℝ, lengthDiffMap N x = d) ↔
      ∀ h : HubSpec N, ∑ c : TriCoord N, hubRow h c * d c = 0 := by
  let o : Fin N := ⟨0, by omega⟩
  let s : Fin N := ⟨1, by omega⟩
  have hso : s ≠ o := by intro h; simp [o, s, Fin.ext_iff] at h
  obtain ⟨_, _, _, hAnn, _⟩ := explicitBasisHubs_spec hN o s hso
  constructor
  · rintro ⟨x, rfl⟩ h
    exact inner_hubRow_lengthDiffMap h x
  · intro horth
    by_contra hnot
    have hd_not : d ∉ LinearMap.range (lengthDiffMap N) := hnot
    obtain ⟨l, hld, hlB⟩ := Submodule.exists_le_ker_of_notMem hd_not
    let v : TriCoord N → ℝ := fun c => l (fun c' => if c' = c then 1 else 0)
    have hl_eq : ∀ y : TriCoord N → ℝ, l y = ∑ c : TriCoord N, v c * y c := by
      intro y
      have hy : y = ∑ c : TriCoord N, y c • (fun c' => if c' = c then (1 : ℝ) else 0) := by
        funext c'; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      conv_lhs => rw [hy, map_sum]
      apply Finset.sum_congr rfl
      intro c _; rw [map_smul, smul_eq_mul, mul_comm]
    have hv_Ann : ∀ x : EdgeIdx N → ℝ, ∑ c : TriCoord N, v c * lengthDiffMap N x c = 0 := by
      intro x; rw [← hl_eq]; exact hlB ⟨x, rfl⟩
    have hv_span : v ∈ Submodule.span ℝ (Set.range (hubRow : HubSpec N → TriCoord N → ℝ)) :=
      (hAnn v).mpr hv_Ann
    have hvd0 : ∑ c : TriCoord N, v c * d c = 0 := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv_span
      · rintro _ ⟨h, rfl⟩; exact horth h
      · simp
      · intro x y _ _ hx hy; simp [add_mul, Finset.sum_add_distrib, hx, hy]
      · intro a x _ hx; simp [mul_assoc, ← Finset.mul_sum, hx]
    rw [← hl_eq] at hvd0
    exact hld hvd0

/-! ### Single-Fan Realizability Equivalence -/

lemma singleFan_realizable_iff {N : ℕ} (hN : 3 ≤ N) (o : Fin N) {θ : AngleData N}
    (hSF : SingleFanAssumptions o θ) :
    IsRealizable θ ↔ ∃ x : EdgeIdx N → ℝ, lengthDiffMap N x = logSineDiffVec θ := by
  obtain ⟨hθ, hT, u, hu_norm, hu_dot⟩ := hSF
  constructor
  · rintro ⟨p, hnc, htab⟩
    -- Use arbitrary-dimension Law of Sines at d = 2!
    apply realizableInDim_implies_length_consistent hθ
    refine ⟨fun i => ![((p i).1), ((p i).2)], ?_⟩
    intro i j k hij hik hjk
    have hdet := hnc i j k hij hik hjk
    have hlag := lagrange_identity_2d (sub2 (p j) (p i)) (sub2 (p k) (p i))
    have hdot_eq : ∑ m : Fin 2, ((![(p j).1, (p j).2] m) - (![(p i).1, (p i).2] m)) *
        ((![(p k).1, (p k).2] m) - (![(p i).1, (p i).2] m)) =
        dot2 (sub2 (p j) (p i)) (sub2 (p k) (p i)) := by
      simp [Fin.sum_univ_two, dot2, sub2]
    have hnj_eq : ∑ m : Fin 2, ((![(p j).1, (p j).2] m) - (![(p i).1, (p i).2] m)) ^ 2 =
        normSq2 (sub2 (p j) (p i)) := by
      simp [Fin.sum_univ_two, normSq2, sub2]
    have hnk_eq : ∑ m : Fin 2, ((![(p k).1, (p k).2] m) - (![(p i).1, (p i).2] m)) ^ 2 =
        normSq2 (sub2 (p k) (p i)) := by
      simp [Fin.sum_univ_two, normSq2, sub2]
    dsimp only
    rw [hdot_eq, hnj_eq, hnk_eq]
    refine ⟨by nlinarith [sq_pos_of_ne_zero hdet], ?_⟩
    rw [← htab, angleAt_realizedTable p hij hik hjk]
    rfl
  · rintro ⟨x, hx⟩
    let xval (a b : Fin N) (hab : a ≠ b) : ℝ :=
      if h : a < b then x ⟨(a, b), h⟩ else x ⟨(b, a), lt_of_le_of_ne (not_lt.mp h) hab.symm⟩
    have hxsymm : ∀ a b (hab : a ≠ b), xval a b hab = xval b a hab.symm := by
      intro a b hab; dsimp only [xval]
      rcases lt_or_gt_of_ne hab with h | h
      · rw [dif_pos h, dif_neg (not_lt_of_gt h)]
      · rw [dif_neg (not_lt_of_gt h), dif_pos h]
    -- On every triangle (a, b, c), exp(xval b c) / sin θ_a = exp(xval a c) / sin θ_b!
    have hlaw_x : ∀ a b c : Fin N, (hab : a ≠ b) → (hac : a ≠ c) → (hbc : b ≠ c) →
        Real.exp (xval b c hbc) * Real.sin (angleAt θ b a c) =
          Real.exp (xval a c hac) * Real.sin (angleAt θ a b c) := by
      intro a b c hab hac hbc
      have hy := inner_yCoeff_lengthDiffMap x hac.symm hbc.symm hab
      dsimp only at hy
      rw [hx, inner_yCoeff_logSineDiffVec θ hac.symm hbc.symm hab] at hy
      -- hy : sineLogY θ c a b = xval c b - xval c a
      unfold sineLogY at hy
      change Real.log (Real.sin (angleAt θ a c b)) - Real.log (Real.sin (angleAt θ b c a)) =
        xval c b hbc.symm - xval c a hac.symm at hy
      rw [angleAt_symm θ a c b, angleAt_symm θ b c a, hxsymm c b hbc.symm, hxsymm c a hac.symm] at hy
      have hsa := hθ.sin_pos hab hac hbc
      have hsb := hθ.sin_pos hab.symm hbc hac
      have hexp := congrArg Real.exp hy
      rw [Real.exp_sub, Real.exp_sub, Real.exp_log hsa, Real.exp_log hsb] at hexp
      field_simp [ne_of_gt hsb, ne_of_gt (Real.exp_pos (xval a c hac))] at hexp
      linarith
    -- Place p o = (0, 0) and p i = exp(xval o i) • u i for i ≠ o
    let p : Fin N → ℝ × ℝ := fun i =>
      if h : i = o then (0, 0)
      else (Real.exp (xval o i (Ne.symm h)) * (u ⟨i, h⟩).1,
            Real.exp (xval o i (Ne.symm h)) * (u ⟨i, h⟩).2)
    -- Every edge length norm2 (p j - p i) equals exp(xval i j)!
    have hlen : ∀ i j : Fin N, (hij : i ≠ j) → norm2 (sub2 (p j) (p i)) = Real.exp (xval i j hij) := by
      intro i j hij
      by_cases hio : i = o
      · subst hio
        simp only [p, dif_pos rfl, dif_neg hij.symm, sub2, sub_zero]
        unfold norm2 normSq2
        have h1 : (Real.exp (xval i j hij) * (u ⟨j, hij.symm⟩).1) ^ 2 +
            (Real.exp (xval i j hij) * (u ⟨j, hij.symm⟩).2) ^ 2 =
            Real.exp (xval i j hij) ^ 2 * normSq2 (u ⟨j, hij.symm⟩) := by unfold normSq2; ring
        rw [h1, hu_norm, mul_one, Real.sqrt_sq (le_of_lt (Real.exp_pos _))]
      · by_cases hjo : j = o
        · subst hjo
          rw [norm2_sub2_comm, hxsymm i j hij]
          simp only [p, dif_pos rfl, dif_neg hio, sub2, sub_zero]
          unfold norm2 normSq2
          have h1 : (Real.exp (xval j i hij.symm) * (u ⟨i, hio⟩).1) ^ 2 +
              (Real.exp (xval j i hij.symm) * (u ⟨i, hio⟩).2) ^ 2 =
              Real.exp (xval j i hij.symm) ^ 2 * normSq2 (u ⟨i, hio⟩) := by unfold normSq2; ring
          rw [h1, hu_norm, mul_one, Real.sqrt_sq (le_of_lt (Real.exp_pos _))]
        · -- Apply sas_triangle_angles on (o, i, j)
          have hrat := hlaw_x i j o hij hio hjo
          rw [angleAt_symm θ j i o, angleAt_symm θ i j o, hxsymm j o hjo, hxsymm i o hio] at hrat
          have hA := hθ.pos (Ne.symm hio) (Ne.symm hjo) hij
          have hB := hθ.pos hio hij (Ne.symm hjo)
          have hC := hθ.pos hjo hij.symm (Ne.symm hio)
          have hsum := hT o i j (Ne.symm hio) (Ne.symm hjo) hij
          have hdot := hu_dot ⟨i, hio⟩ ⟨j, hjo⟩ (fun h => hij (congrArg Subtype.val h))
          obtain ⟨_, hnormQP, _, _⟩ := sas_triangle_angles hA hB hC hsum
            (hu_norm ⟨i, hio⟩) (hu_norm ⟨j, hjo⟩) hdot
            (Real.exp_pos _) (Real.exp_pos _) hrat.symm
          simp only [p, dif_neg hio, dif_neg hjo]
          rw [hnormQP]
          have hrat2 := hlaw_x o j i (Ne.symm hjo) (Ne.symm hio) hij.symm
          rw [angleAt_symm θ o j i, hxsymm j i hij.symm] at hrat2
          have hsC := hθ.sin_pos hjo hij.symm (Ne.symm hio)
          rw [div_eq_iff (ne_of_gt hsC)]
          linarith
    -- Now on EVERY triple (i, j, k), the Law of Cosines gives cos(angle) = cos(θ_i(j, k)) and det2 ≠ 0!
    have hcos_all : ∀ i j k : Fin N, (hij : i ≠ j) → (hik : i ≠ k) → (hjk : j ≠ k) →
        dot2 (sub2 (p j) (p i)) (sub2 (p k) (p i)) /
          (norm2 (sub2 (p j) (p i)) * norm2 (sub2 (p k) (p i))) = Real.cos (angleAt θ i j k) := by
      intro i j k hij hik hjk
      set A := angleAt θ i j k
      set B := angleAt θ j i k
      set C := angleAt θ k i j
      have hsum : A + B + C = Real.pi := hT i j k hij hik hjk
      have hsA := hθ.sin_pos hij hik hjk
      have hsB := hθ.sin_pos hij.symm hjk hik
      have hsC := hθ.sin_pos hik.symm hjk.symm hij
      set a := Real.exp (xval j k hjk)
      set b := Real.exp (xval i k hik)
      set c := Real.exp (xval i j hij)
      have ha_pos : 0 < a := Real.exp_pos _
      have hb_pos : 0 < b := Real.exp_pos _
      have hc_pos : 0 < c := Real.exp_pos _
      have hlaw1 : a * Real.sin B = b * Real.sin A := hlaw_x i j k hij hik hjk
      have hlaw2 : a * Real.sin C = c * Real.sin A := by
        have h := hlaw_x i k j hik hij hjk.symm
        rw [hxsymm k j hjk.symm, angleAt_symm θ i k j] at h
        exact h
      have hdot_law : 2 * dot2 (sub2 (p j) (p i)) (sub2 (p k) (p i)) = c ^ 2 + b ^ 2 - a ^ 2 := by
        have h1 : normSq2 (sub2 (p k) (p j)) =
            normSq2 (sub2 (p j) (p i)) + normSq2 (sub2 (p k) (p i)) -
              2 * dot2 (sub2 (p j) (p i)) (sub2 (p k) (p i)) := by
          unfold normSq2 dot2 sub2; ring
        have ha2 : normSq2 (sub2 (p k) (p j)) = a ^ 2 := by rw [← norm2_sq, hlen j k hjk]
        have hb2 : normSq2 (sub2 (p k) (p i)) = b ^ 2 := by rw [← norm2_sq, hlen i k hik]
        have hc2 : normSq2 (sub2 (p j) (p i)) = c ^ 2 := by rw [← norm2_sq, hlen i j hij]
        linarith
      have htrig : Real.sin C ^ 2 + Real.sin B ^ 2 - Real.sin A ^ 2 =
          2 * Real.sin C * Real.sin B * Real.cos A := by
        have hAeq : A = Real.pi - (B + C) := by linarith
        rw [hAeq, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_add, Real.sin_add]
        nlinarith [Real.sin_sq_add_cos_sq B, Real.sin_sq_add_cos_sq C]
      rw [hlen i j hij, hlen i k hik]
      change dot2 (sub2 (p j) (p i)) (sub2 (p k) (p i)) / (c * b) = Real.cos A
      rw [div_eq_iff (mul_ne_zero (ne_of_gt hc_pos) (ne_of_gt hb_pos))]
      have hmulA : 2 * dot2 (sub2 (p j) (p i)) (sub2 (p k) (p i)) * Real.sin A ^ 2 =
          2 * (Real.cos A * (c * b)) * Real.sin A ^ 2 := by
        rw [hdot_law]
        have hc_eq : c * Real.sin A = a * Real.sin C := hlaw2.symm
        have hb_eq : b * Real.sin A = a * Real.sin B := hlaw1.symm
        calc (c ^ 2 + b ^ 2 - a ^ 2) * Real.sin A ^ 2
            = (c * Real.sin A) ^ 2 + (b * Real.sin A) ^ 2 - a ^ 2 * Real.sin A ^ 2 := by ring
          _ = (a * Real.sin C) ^ 2 + (a * Real.sin B) ^ 2 - a ^ 2 * Real.sin A ^ 2 := by rw [hc_eq, hb_eq]
          _ = a ^ 2 * (Real.sin C ^ 2 + Real.sin B ^ 2 - Real.sin A ^ 2) := by ring
          _ = a ^ 2 * (2 * Real.sin C * Real.sin B * Real.cos A) := by rw [htrig]
          _ = 2 * Real.cos A * ((a * Real.sin C) * (a * Real.sin B)) := by ring
          _ = 2 * Real.cos A * ((c * Real.sin A) * (b * Real.sin A)) := by rw [← hc_eq, ← hb_eq]
          _ = 2 * (Real.cos A * (c * b)) * Real.sin A ^ 2 := by ring
      have h2s : 2 * Real.sin A ^ 2 ≠ 0 := by positivity
      have hmulA' : dot2 (sub2 (p j) (p i)) (sub2 (p k) (p i)) * (2 * Real.sin A ^ 2) =
          (Real.cos A * (c * b)) * (2 * Real.sin A ^ 2) := by linarith
      exact mul_right_cancel₀ h2s hmulA'
    have hnc : NoThreeCollinear p := by
      intro i j k hij hik hjk hdet0
      have hlag := lagrange_identity_2d (sub2 (p j) (p i)) (sub2 (p k) (p i))
      rw [hdet0, zero_pow two_ne_zero, add_zero] at hlag
      have hc := hcos_all i j k hij hik hjk
      have hnj := hlen i j hij
      have hnk := hlen i k hik
      have hden : 0 < norm2 (sub2 (p j) (p i)) * norm2 (sub2 (p k) (p i)) := by
        rw [hnj, hnk]; positivity
      have hcos_sq : Real.cos (angleAt θ i j k) ^ 2 = 1 := by
        rw [← hc, div_pow, mul_pow, norm2_sq, norm2_sq, hlag, div_self (ne_of_gt (by
          rw [← norm2_sq, ← norm2_sq, ← mul_pow]; exact sq_pos_of_pos hden))]
      have hsin0 : Real.sin (angleAt θ i j k) ^ 2 = 0 := by
        linarith [Real.sin_sq_add_cos_sq (angleAt θ i j k)]
      exact ne_of_gt (sq_pos_of_pos (hθ.sin_pos hij hik hjk)) hsin0
    refine ⟨p, hnc, ?_⟩
    funext t
    change realizedAngle p t.1.1 t.1.2.1 t.1.2.2 = θ t
    unfold realizedAngle
    rw [hcos_all t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2.1 (ne_of_lt t.2.2.2),
        angleAt_eq_of_lt θ t.2.1 t.2.2.1 t.2.2.2,
        Real.arccos_cos (le_of_lt (hθ t).1) (le_of_lt (hθ t).2)]

/-! ### Fixed-Fan Smooth Submanifold Chart `(Φ, Ψ)` and Main Theorem `C5` -/

lemma fixedFanTable_properties {N : ℕ} (o : Fin N) {θ₀ : AngleData N}
    (hθ₀ : IsValidAngleData θ₀) (hFan₀ : HasFan θ₀ o)
    {u : FixedFanCoord o → ℝ} (hu : u ∈ FixedFanOpenDomain o θ₀) :
    SingleFanAssumptions o (fixedFanTable o θ₀ u) ∧
    (∀ e : WEdge o, angleAt (fixedFanTable o θ₀ u) e.1.1 o e.1.2 = u (Sum.inl e)) ∧
    (∀ e : WEdge o, angleAt (fixedFanTable o θ₀ u) e.1.2 o e.1.1 =
      Real.pi - angleAt θ₀ o e.1.1 e.1.2 - u (Sum.inl e)) ∧
    (∀ e : WEdge o, angleAt (fixedFanTable o θ₀ u) o e.1.1 e.1.2 = angleAt θ₀ o e.1.1 e.1.2) ∧
    (∀ t : WTri o, angleAt (fixedFanTable o θ₀ u) t.1.1 t.1.2.1 t.1.2.2 = u (Sum.inr (t, 0))) ∧
    (∀ t : WTri o, angleAt (fixedFanTable o θ₀ u) t.1.2.1 t.1.1 t.1.2.2 = u (Sum.inr (t, 1))) ∧
    (∀ t : WTri o, angleAt (fixedFanTable o θ₀ u) t.1.2.2 t.1.1 t.1.2.1 =
      Real.pi - u (Sum.inr (t, 0)) - u (Sum.inr (t, 1))) := by
  have hAt_o : ∀ j k : Fin N, j ≠ o → k ≠ o → j ≠ k →
      angleAt (fixedFanTable o θ₀ u) o j k = angleAt θ₀ o j k := by
    intro j k hjo hko hjk
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · rw [angleAt_eq_of_lt _ hjo.symm hko.symm hlt, angleAt_eq_of_lt _ hjo.symm hko.symm hlt]
      simp [fixedFanTable]
    · rw [angleAt_eq_of_gt _ hjo.symm hko.symm hgt, angleAt_eq_of_gt _ hjo.symm hko.symm hgt]
      simp [fixedFanTable]
  have hAt_e1 : ∀ e : WEdge o, angleAt (fixedFanTable o θ₀ u) e.1.1 o e.1.2 = u (Sum.inl e) := by
    intro ⟨⟨i, j⟩, hio, hjo, hij⟩
    rcases lt_or_gt_of_ne hjo.symm with hoj | hjo_lt
    · rw [angleAt_eq_of_lt _ hio (ne_of_lt hij) hoj]
      simp [fixedFanTable, hio, hij]
    · rw [angleAt_eq_of_gt _ hio (ne_of_lt hij) hjo_lt]
      simp [fixedFanTable, hio, hjo, hij]
  have hAt_e2 : ∀ e : WEdge o, angleAt (fixedFanTable o θ₀ u) e.1.2 o e.1.1 =
      Real.pi - angleAt θ₀ o e.1.1 e.1.2 - u (Sum.inl e) := by
    intro ⟨⟨i, j⟩, hio, hjo, hij⟩
    rcases lt_or_gt_of_ne hio.symm with hoi | hio_lt
    · rw [angleAt_eq_of_lt _ hjo (ne_of_lt hij).symm hoi]
      simp [fixedFanTable, hjo, not_lt_of_gt hij]
    · rw [angleAt_eq_of_gt _ hjo (ne_of_lt hij).symm hio_lt]
      simp [fixedFanTable, hio, hjo, not_lt_of_gt hij]
  have hAt_t0 : ∀ t : WTri o, angleAt (fixedFanTable o θ₀ u) t.1.1 t.1.2.1 t.1.2.2 = u (Sum.inr (t, 0)) := by
    intro ⟨⟨i, j, k⟩, hio, hjo, hko, hij, hjk⟩
    rw [angleAt_eq_of_lt _ (ne_of_lt hij) (ne_of_lt (lt_trans hij hjk)) hjk]
    simp [fixedFanTable, hio, hjo, hko, hij]
  have hAt_t1 : ∀ t : WTri o, angleAt (fixedFanTable o θ₀ u) t.1.2.1 t.1.1 t.1.2.2 = u (Sum.inr (t, 1)) := by
    intro ⟨⟨i, j, k⟩, hio, hjo, hko, hij, hjk⟩
    rw [angleAt_eq_of_lt _ (ne_of_lt hij).symm (ne_of_lt hjk) (lt_trans hij hjk)]
    simp [fixedFanTable, hio, hjo, hko, not_lt_of_gt hij, hjk]
  have hAt_t2 : ∀ t : WTri o, angleAt (fixedFanTable o θ₀ u) t.1.2.2 t.1.1 t.1.2.1 =
      Real.pi - u (Sum.inr (t, 0)) - u (Sum.inr (t, 1)) := by
    intro ⟨⟨i, j, k⟩, hio, hjo, hko, hij, hjk⟩
    rw [angleAt_eq_of_lt _ (ne_of_lt (lt_trans hij hjk)).symm (ne_of_lt hjk).symm hij]
    simp [fixedFanTable, hio, hjo, hko, not_lt_of_gt (lt_trans hij hjk), not_lt_of_gt hjk]
  have hval : IsValidAngleData (fixedFanTable o θ₀ u) := by
    intro t
    have ha_ne_b := t.2.1; have ha_ne_c := t.2.2.1; have hbc := t.2.2.2
    unfold fixedFanTable; dsimp only
    split_ifs with ha hb hlt1 hc hlt2 h1 h2
    · exact hθ₀ t
    · have hco : t.1.2.2 ≠ o := by intro h; exact ne_of_lt hbc (hb.trans h.symm)
      have h := hu.1 ⟨(t.1.1, t.1.2.2), ha, hco, hlt1⟩
      have hA := hθ₀.pos (Ne.symm ha) (Ne.symm hco) ha_ne_c
      exact ⟨h.1, by linarith⟩
    · have hco : t.1.2.2 ≠ o := by intro h; exact ne_of_lt hbc (hb.trans h.symm)
      have h := hu.1 ⟨(t.1.2.2, t.1.1), hco, ha, lt_of_le_of_ne (not_lt.mp hlt1) ha_ne_c.symm⟩
      have hA := hθ₀.pos (Ne.symm hco) (Ne.symm ha) ha_ne_c.symm
      exact ⟨by linarith, by linarith⟩
    · have h := hu.1 ⟨(t.1.1, t.1.2.1), ha, hb, hlt2⟩
      have hA := hθ₀.pos (Ne.symm ha) (Ne.symm hb) ha_ne_b
      exact ⟨h.1, by linarith⟩
    · have h := hu.1 ⟨(t.1.2.1, t.1.1), hb, ha, lt_of_le_of_ne (not_lt.mp hlt2) ha_ne_b.symm⟩
      have hA := hθ₀.pos (Ne.symm hb) (Ne.symm ha) ha_ne_b.symm
      exact ⟨by linarith, by linarith⟩
    · have h := hu.2 ⟨(t.1.1, t.1.2.1, t.1.2.2), ha, hb, hc, h1, hbc⟩
      exact ⟨h.1, by linarith⟩
    · have h := hu.2 ⟨(t.1.2.1, t.1.1, t.1.2.2), hb, ha, hc, lt_of_le_of_ne (not_lt.mp h1) ha_ne_b.symm, h2⟩
      exact ⟨h.2.1, by linarith⟩
    · have h := hu.2 ⟨(t.1.2.1, t.1.2.2, t.1.1), hb, hc, ha, hbc, lt_of_le_of_ne (not_lt.mp h2) ha_ne_c.symm⟩
      exact ⟨by linarith, by linarith⟩
  have hT_ok : SatisfiesT (fixedFanTable o θ₀ u) := by
    intro i j k hij hik hjk
    have hsort_T : ∀ a b c : Fin N, a < b → b < c →
        angleAt (fixedFanTable o θ₀ u) a b c + angleAt (fixedFanTable o θ₀ u) b a c +
          angleAt (fixedFanTable o θ₀ u) c a b = Real.pi := by
      intro a b c hab hbc
      by_cases hao : a = o
      · subst hao
        let e : WEdge a := ⟨(b, c), (ne_of_lt hab).symm, (ne_of_lt (lt_trans hab hbc)).symm, hbc⟩
        rw [hAt_o b c e.2.1 e.2.2.1 (ne_of_lt hbc), hAt_e1 e, hAt_e2 e]; ring
      · by_cases hbo : b = o
        · subst hbo
          let e : WEdge b := ⟨(a, c), hao, (ne_of_lt hbc).symm, lt_trans hab hbc⟩
          rw [hAt_e1 e, hAt_o a c e.2.1 e.2.2.1 (ne_of_lt e.2.2.2),
              angleAt_symm _ c a b, hAt_e2 e]; ring
        · by_cases hco : c = o
          · subst hco
            let e : WEdge c := ⟨(a, b), hao, hbo, hab⟩
            rw [angleAt_symm _ a b c, hAt_e1 e, angleAt_symm _ b a c, hAt_e2 e,
                hAt_o a b e.2.1 e.2.2.1 (ne_of_lt hab)]; ring
          · let t : WTri o := ⟨(a, b, c), hao, hbo, hco, hab, hbc⟩
            rw [hAt_t0 t, hAt_t1 t, hAt_t2 t]; ring
    rcases lt_or_gt_of_ne hij with h1 | h1 <;>
    rcases lt_or_gt_of_ne hik with h2 | h2 <;>
    rcases lt_or_gt_of_ne hjk with h3 | h3
    · exact hsort_T i j k h1 h3
    · have h := hsort_T i k j h2 h3
      rw [angleAt_symm _ i k j] at h; linarith
    · exact absurd (lt_trans h1 h3) (not_lt_of_gt h2)
    · have h := hsort_T k i j h2 h1
      rw [angleAt_symm _ i k j, angleAt_symm _ j k i] at h; linarith
    · have h := hsort_T j i k h1 h2
      rw [angleAt_symm _ k j i] at h; linarith
    · exact absurd (lt_trans h3 h1) (not_lt_of_gt h2)
    · have h := hsort_T j k i h3 h2
      rw [angleAt_symm _ j k i, angleAt_symm _ k j i] at h; linarith
    · have h := hsort_T k j i h3 h1
      rw [angleAt_symm _ k j i, angleAt_symm _ j k i, angleAt_symm _ i k j] at h; linarith
  have hFan : HasFan (fixedFanTable o θ₀ u) o := by
    obtain ⟨v, hv1, hv2⟩ := hFan₀
    refine ⟨v, hv1, fun j k hjk => ?_⟩
    rw [hAt_o j.1 k.1 j.2 k.2 (fun h => hjk (Subtype.ext h))]
    exact hv2 j k hjk
  exact ⟨⟨hval, hT_ok, hFan⟩, hAt_e1, hAt_e2, fun e => hAt_o _ _ e.2.1 e.2.2.1 (ne_of_lt e.2.2.2),
    hAt_t0, hAt_t1, hAt_t2⟩

lemma toFixedFanCoord_spec {N : ℕ} (o : Fin N) {θ₀ : AngleData N}
    (hθ₀ : IsValidAngleData θ₀) (hT₀ : SatisfiesT θ₀) :
    toFixedFanCoord o θ₀ ∈ FixedFanOpenDomain o θ₀ ∧
    fixedFanTable o θ₀ (toFixedFanCoord o θ₀) = θ₀ := by
  have hmem : toFixedFanCoord o θ₀ ∈ FixedFanOpenDomain o θ₀ := by
    constructor
    · intro ⟨⟨i, j⟩, hio, hjo, hij⟩
      dsimp only [toFixedFanCoord]
      have h1 := hθ₀.pos hio (ne_of_lt hij) hjo.symm
      have h2 := hθ₀.pos hjo (ne_of_lt hij).symm hio.symm
      have hs := hT₀ o i j hio.symm hjo.symm (ne_of_lt hij)
      exact ⟨h1, by linarith⟩
    · intro ⟨⟨i, j, k⟩, hio, hjo, hko, hij, hjk⟩
      dsimp only [toFixedFanCoord]
      have h1 := hθ₀.pos (ne_of_lt hij) (ne_of_lt (lt_trans hij hjk)) (ne_of_lt hjk)
      have h2 := hθ₀.pos (ne_of_lt hij).symm (ne_of_lt hjk) (ne_of_lt (lt_trans hij hjk))
      have h3 := hθ₀.pos (ne_of_lt (lt_trans hij hjk)).symm (ne_of_lt hjk).symm (ne_of_lt hij)
      have hs := hT₀ i j k (ne_of_lt hij) (ne_of_lt (lt_trans hij hjk)) (ne_of_lt hjk)
      exact ⟨h1, h2, by linarith⟩
  refine ⟨hmem, ?_⟩
  funext ⟨⟨a, b, c⟩, hab, hac, hbc⟩
  unfold fixedFanTable toFixedFanCoord; dsimp only
  split_ifs with ha hb hlt1 hc hlt2 h1 h2
  · rfl
  · subst hb; exact angleAt_eq_of_lt θ₀ hab hac hbc
  · subst hb
    have hsum := hT₀ b c a (ne_of_lt hbc) (Ne.symm ha) hac.symm
    have heq := angleAt_eq_of_lt θ₀ hab hac hbc
    linarith
  · subst hc; rw [angleAt_symm θ₀ a c b, angleAt_eq_of_lt θ₀ hab hac hbc]
  · subst hc
    have hsum := hT₀ c b a (Ne.symm hb) (Ne.symm ha) hab.symm
    rw [angleAt_symm θ₀ a c b] at hsum
    have heq := angleAt_eq_of_lt θ₀ hab hac hbc
    linarith
  · exact angleAt_eq_of_lt θ₀ hab hac hbc
  · exact angleAt_eq_of_lt θ₀ hab hac hbc
  · have hsum := hT₀ b c a (ne_of_lt hbc) hab.symm hac.symm
    have heq := angleAt_eq_of_lt θ₀ hab hac hbc
    linarith

lemma isOpen_fixedFanOpenDomain {N : ℕ} (o : Fin N) (θ₀ : AngleData N) :
    IsOpen (FixedFanOpenDomain o θ₀) := by
  have h1 : IsOpen {u : FixedFanCoord o → ℝ |
      ∀ e : WEdge o, 0 < u (Sum.inl e) ∧ u (Sum.inl e) < Real.pi - angleAt θ₀ o e.1.1 e.1.2} := by
    have heq : {u : FixedFanCoord o → ℝ |
        ∀ e : WEdge o, 0 < u (Sum.inl e) ∧ u (Sum.inl e) < Real.pi - angleAt θ₀ o e.1.1 e.1.2} =
        ⋂ e : WEdge o, {u | 0 < u (Sum.inl e)} ∩ {u | u (Sum.inl e) < Real.pi - angleAt θ₀ o e.1.1 e.1.2} := by
      ext u; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun e =>
      (isOpen_lt continuous_const (continuous_apply _)).inter
        (isOpen_lt (continuous_apply _) continuous_const)
  have h2 : IsOpen {u : FixedFanCoord o → ℝ |
      ∀ t : WTri o, 0 < u (Sum.inr (t, 0)) ∧ 0 < u (Sum.inr (t, 1)) ∧
        u (Sum.inr (t, 0)) + u (Sum.inr (t, 1)) < Real.pi} := by
    have heq : {u : FixedFanCoord o → ℝ |
        ∀ t : WTri o, 0 < u (Sum.inr (t, 0)) ∧ 0 < u (Sum.inr (t, 1)) ∧
          u (Sum.inr (t, 0)) + u (Sum.inr (t, 1)) < Real.pi} =
        ⋂ t : WTri o, ({u | 0 < u (Sum.inr (t, 0))} ∩ {u | 0 < u (Sum.inr (t, 1))}) ∩
          {u | u (Sum.inr (t, 0)) + u (Sum.inr (t, 1)) < Real.pi} := by
      ext u; simp [and_assoc]
    rw [heq]
    exact isOpen_iInter_of_finite fun t =>
      ((isOpen_lt continuous_const (continuous_apply (Sum.inr (t, 0)))).inter
        (isOpen_lt continuous_const (continuous_apply (Sum.inr (t, 1))))).inter
        (isOpen_lt ((continuous_apply (Sum.inr (t, 0))).add (continuous_apply (Sum.inr (t, 1)))) continuous_const)
  exact h1.inter h2

/-- Private helper constructing the smooth triangular diffeomorphism `(Φ, Ψ)` on
`FixedFanOpenDomain o θ₀` and identifying its non-star coordinates with the basis hub tests. -/
private lemma fixedFan_diffeo_aux {N : ℕ} (o s : Fin N) (hso : s ≠ o)
    (θ₀ : AngleData N) (hθ₀_valid : IsValidAngleData θ₀) (hFan₀ : HasFan θ₀ o) :
    ∃ (V : Set (FixedFanCoord o → ℝ))
      (Φ Ψ : (FixedFanCoord o → ℝ) → (FixedFanCoord o → ℝ)),
      IsOpen (FixedFanOpenDomain o θ₀) ∧ IsOpen V ∧
      (∀ u ∈ FixedFanOpenDomain o θ₀, Φ u ∈ V ∧ Ψ (Φ u) = u) ∧
      (∀ v ∈ V, Ψ v ∈ FixedFanOpenDomain o θ₀ ∧ Φ (Ψ v) = v) ∧
      ContDiffOn ℝ ⊤ Φ (FixedFanOpenDomain o θ₀) ∧
      ContDiffOn ℝ ⊤ Ψ V ∧
      (∀ u ∈ FixedFanOpenDomain o θ₀,
        (∀ e : WEdge o, e.1.1 ≠ s → e.1.2 ≠ s →
          Φ u (Sum.inl e) = sineLogF (fixedFanTable o θ₀ u) o s e.1.1 e.1.2) ∧
        (∀ t : WTri o,
          Φ u (Sum.inr (t, 0)) = sineLogF (fixedFanTable o θ₀ u) t.1.2.1 o t.1.1 t.1.2.2 ∧
          Φ u (Sum.inr (t, 1)) = sineLogF (fixedFanTable o θ₀ u) t.1.1 o t.1.2.1 t.1.2.2)) := by
  -- Helper: signed log-sine ratio y^o_{ij} for ANY distinct i, j ≠ o as a function of u : FixedFanCoord o → ℝ
  let yStar : (FixedFanCoord o → ℝ) → WEdge o → ℝ := fun u e =>
    Real.log (Real.sin (u (Sum.inl e))) -
      Real.log (Real.sin (Real.pi - angleAt θ₀ o e.1.1 e.1.2 - u (Sum.inl e)))
  let yDir : (FixedFanCoord o → ℝ) → (a b : Fin N) → a ≠ o → b ≠ o → a ≠ b → ℝ :=
    fun u a b hao hbo hab =>
      if hlt : a < b then yStar u ⟨(a, b), hao, hbo, hlt⟩
      else -yStar u ⟨(b, a), hbo, hao, lt_of_le_of_ne (not_lt.mp hlt) hab.symm⟩
  -- Star-angle lookup θ_a(o, b) as a smooth function of u (Sum.inl _)
  let starAng : (FixedFanCoord o → ℝ) → (a b : Fin N) → a ≠ o → b ≠ o → a ≠ b → ℝ :=
    fun u a b hao hbo hab =>
      if hlt : a < b then u (Sum.inl ⟨(a, b), hao, hbo, hlt⟩)
      else Real.pi - angleAt θ₀ o b a - u (Sum.inl ⟨(b, a), hbo, hao, lt_of_le_of_ne (not_lt.mp hlt) hab.symm⟩)
  -- Offset c_0(u, t) and c_1(u, t) for non-o triangle t = (i, j, k):
  -- F(j; o, i, k) = (log sin θ_i(j,k) - log sin θ_k(i,j)) + [log sin θ_o(j,i) - log sin θ_i(j,o) + log sin θ_k(j,o) - log sin θ_o(j,k)]
  -- F(i; o, j, k) = (log sin θ_j(i,k) - log sin θ_k(i,j)) + [log sin θ_o(i,j) - log sin θ_j(i,o) + log sin θ_k(i,o) - log sin θ_o(i,k)]
  let off0 : (FixedFanCoord o → ℝ) → WTri o → ℝ := fun u t =>
    let i := t.1.1; let j := t.1.2.1; let k := t.1.2.2
    Real.log (Real.sin (angleAt θ₀ o j i)) - Real.log (Real.sin (starAng u i j t.2.1 t.2.2.1 (ne_of_lt t.2.2.2.2.1))) +
    Real.log (Real.sin (starAng u k j t.2.2.2.1 t.2.2.1 (ne_of_lt t.2.2.2.2.2).symm)) -
    Real.log (Real.sin (angleAt θ₀ o j k))
  let off1 : (FixedFanCoord o → ℝ) → WTri o → ℝ := fun u t =>
    let i := t.1.1; let j := t.1.2.1; let k := t.1.2.2
    Real.log (Real.sin (angleAt θ₀ o i j)) - Real.log (Real.sin (starAng u j i t.2.2.1 t.2.1 (ne_of_lt t.2.2.2.2.1).symm)) +
    Real.log (Real.sin (starAng u k i t.2.2.2.1 t.2.1 (ne_of_lt (lt_trans t.2.2.2.2.1 t.2.2.2.2.2)).symm)) -
    Real.log (Real.sin (angleAt θ₀ o i k))
  -- Define forward map Φ : (FixedFanCoord o → ℝ) → (FixedFanCoord o → ℝ)
  -- On star edge e (s ∈ e): Φ u (inl e) = yStar u e
  -- On off edge e = (i, j) (s ∉ e): Φ u (inl e) = yDir u s i + yStar u e - yDir u s j = F(o; s, i, j)
  -- On (t, 0): Φ u (inr (t, 0)) = log sin (u (t, 0)) - log sin (π - u(t,0) - u(t,1)) + off0 u t = F(j; o, i, k)
  -- On (t, 1): Φ u (inr (t, 1)) = log sin (u (t, 1)) - log sin (π - u(t,0) - u(t,1)) + off1 u t = F(i; o, j, k)
  let Φ : (FixedFanCoord o → ℝ) → (FixedFanCoord o → ℝ) := fun u coord =>
    match coord with
    | Sum.inl e =>
        if hs : e.1.1 = s ∨ e.1.2 = s then yStar u e
        else
          have his : s ≠ e.1.1 := fun h => hs (Or.inl h.symm)
          have hjs : s ≠ e.1.2 := fun h => hs (Or.inr h.symm)
          yDir u s e.1.1 hso e.2.1 his + yStar u e - yDir u s e.1.2 hso e.2.2.1 hjs
    | Sum.inr (t, ⟨0, _⟩) =>
        Real.log (Real.sin (u (Sum.inr (t, 0)))) -
          Real.log (Real.sin (Real.pi - u (Sum.inr (t, 0)) - u (Sum.inr (t, 1)))) + off0 u t
    | Sum.inr (t, ⟨1, _⟩) =>
        Real.log (Real.sin (u (Sum.inr (t, 1)))) -
          Real.log (Real.sin (Real.pi - u (Sum.inr (t, 0)) - u (Sum.inr (t, 1)))) + off1 u t
  -- Define explicit triangular inverse Ψ : (FixedFanCoord o → ℝ) → (FixedFanCoord o → ℝ)!
  -- First recover star y-values yRec(v, e) for all e : WEdge o:
  let yStarRec : (FixedFanCoord o → ℝ) → (a : Fin N) → a ≠ o → a ≠ s → ℝ :=
    fun v a hao has =>
      if hlt : s < a then v (Sum.inl ⟨(s, a), hso, hao, hlt⟩)
      else -v (Sum.inl ⟨(a, s), hao, hso, lt_of_le_of_ne (not_lt.mp hlt) has⟩)
  let yAllRec : (FixedFanCoord o → ℝ) → WEdge o → ℝ := fun v e =>
    if hs : e.1.1 = s ∨ e.1.2 = s then v (Sum.inl e)
    else
      have his : e.1.1 ≠ s := fun h => hs (Or.inl h)
      have hjs : e.1.2 ≠ s := fun h => hs (Or.inr h)
      v (Sum.inl e) - yStarRec v e.1.1 e.2.1 his + yStarRec v e.1.2 e.2.2.1 hjs
  let uStarRec : (FixedFanCoord o → ℝ) → FixedFanCoord o → ℝ := fun v coord =>
    match coord with
    | Sum.inl e => invStarAngle (angleAt θ₀ o e.1.1 e.1.2) (yAllRec v e)
    | Sum.inr _ => 0
  let triLogOf : (FixedFanCoord o → ℝ) → WTri o → ℝ × ℝ := fun v t =>
    (v (Sum.inr (t, 0)) - off0 (uStarRec v) t,
     v (Sum.inr (t, 1)) - off1 (uStarRec v) t)
  let Ψ : (FixedFanCoord o → ℝ) → (FixedFanCoord o → ℝ) := fun v coord =>
    match coord with
    | Sum.inl e => invStarAngle (angleAt θ₀ o e.1.1 e.1.2) (yAllRec v e)
    | Sum.inr (t, ⟨0, _⟩) => (invFreeAngles (triLogOf v t)).1
    | Sum.inr (t, ⟨1, _⟩) => (invFreeAngles (triLogOf v t)).2
  let V : Set (FixedFanCoord o → ℝ) := {v | ∀ t : WTri o, triLogOf v t ∈ TriLogDomain}
  let U : Set (FixedFanCoord o → ℝ) := FixedFanOpenDomain o θ₀
  -- Check that off0 / off1 only depend on the Sum.inl coordinates of u!
  have hoff_inl : ∀ u₁ u₂ : FixedFanCoord o → ℝ, (∀ e : WEdge o, u₁ (Sum.inl e) = u₂ (Sum.inl e)) →
      ∀ t : WTri o, off0 u₁ t = off0 u₂ t ∧ off1 u₁ t = off1 u₂ t := by
    intro u₁ u₂ he t
    have hsa : ∀ a b hao hbo hab, starAng u₁ a b hao hbo hab = starAng u₂ a b hao hbo hab := by
      intro a b hao hbo hab; dsimp only [starAng]; split_ifs <;> rw [he]
    exact ⟨by dsimp only [off0]; simp_rw [hsa], by dsimp only [off1]; simp_rw [hsa]⟩
  -- Left inverse: ∀ u ∈ U, Ψ (Φ u) = u AND Φ u ∈ V!
  have hleft : ∀ u ∈ U, Φ u ∈ V ∧ Ψ (Φ u) = u := by
    intro u hu
    have hy_rec : ∀ e : WEdge o, yAllRec (Φ u) e = yStar u e := by
      intro e
      dsimp only [yAllRec]
      split_ifs with hs
      · dsimp only [Φ]; rw [dif_pos hs]
      · have his : e.1.1 ≠ s := fun h => hs (Or.inl h)
        have hjs : e.1.2 ≠ s := fun h => hs (Or.inr h)
        have h1 : yStarRec (Φ u) e.1.1 e.2.1 his = yDir u s e.1.1 hso e.2.1 his.symm := by
          dsimp only [yStarRec, yDir]
          split_ifs with hlt
          · dsimp only [Φ]; rw [dif_pos (Or.inl rfl)]
          · dsimp only [Φ]; rw [dif_pos (Or.inr rfl)]
        have h2 : yStarRec (Φ u) e.1.2 e.2.2.1 hjs = yDir u s e.1.2 hso e.2.2.1 hjs.symm := by
          dsimp only [yStarRec, yDir]
          split_ifs with hlt
          · dsimp only [Φ]; rw [dif_pos (Or.inl rfl)]
          · dsimp only [Φ]; rw [dif_pos (Or.inr rfl)]
        rw [h1, h2]
        dsimp only [Φ]; rw [dif_neg hs]; ring
    have hu_inl : ∀ e : WEdge o, uStarRec (Φ u) (Sum.inl e) = u (Sum.inl e) := by
      intro e
      dsimp only [uStarRec]
      rw [hy_rec e]
      have hA := hθ₀_valid.pos e.2.1.symm e.2.2.1.symm (ne_of_lt e.2.2.2)
      have heu := hu.1 e
      exact invStarAngle_log_sin_ratio hA heu.1 (by linarith)
    have htri_log : ∀ t : WTri o,
        triLogOf (Φ u) t =
          (Real.log (Real.sin (u (Sum.inr (t, 0)))) - Real.log (Real.sin (Real.pi - u (Sum.inr (t, 0)) - u (Sum.inr (t, 1)))),
           Real.log (Real.sin (u (Sum.inr (t, 1)))) - Real.log (Real.sin (Real.pi - u (Sum.inr (t, 0)) - u (Sum.inr (t, 1))))) := by
      intro t
      have ho := hoff_inl (uStarRec (Φ u)) u hu_inl t
      dsimp only [triLogOf, Φ]
      rw [ho.1, ho.2]
      ext <;> ring
    have hmemV : Φ u ∈ V := by
      intro t
      rw [htri_log t]
      have ht := hu.2 t
      exact (invFreeAngles_log_sin_ratios ht.1 ht.2.1 ht.2.2).1
    refine ⟨hmemV, ?_⟩
    funext coord
    rcases coord with e | ⟨t, idx⟩
    · exact hu_inl e
    · fin_cases idx
      · dsimp only [Ψ]; rw [htri_log t]
        have ht := hu.2 t
        exact congrArg Prod.fst (invFreeAngles_log_sin_ratios ht.1 ht.2.1 ht.2.2).2
      · dsimp only [Ψ]; rw [htri_log t]
        have ht := hu.2 t
        exact congrArg Prod.snd (invFreeAngles_log_sin_ratios ht.1 ht.2.1 ht.2.2).2
  -- Right inverse: ∀ v ∈ V, Ψ v ∈ U AND Φ (Ψ v) = v!
  have hright : ∀ v ∈ V, Ψ v ∈ U ∧ Φ (Ψ v) = v := by
    intro v hv
    have hmemU : Ψ v ∈ U := by
      constructor
      · intro e
        exact invStarAngle_bounds (hθ₀_valid.pos e.2.1.symm e.2.2.1.symm (ne_of_lt e.2.2.2))
          (hθ₀_valid.lt_pi e.2.1.symm e.2.2.1.symm (ne_of_lt e.2.2.2)) _
      · intro t
        obtain ⟨h1, h2, h3, _, _⟩ := invFreeAngles_spec (hv t)
        exact ⟨h1, h2, h3⟩
    refine ⟨hmemU, ?_⟩
    have hy_star : ∀ e : WEdge o, yStar (Ψ v) e = yAllRec v e := by
      intro e
      exact log_sin_ratio_invStarAngle
        (hθ₀_valid.pos e.2.1.symm e.2.2.1.symm (ne_of_lt e.2.2.2))
        (hθ₀_valid.lt_pi e.2.1.symm e.2.2.1.symm (ne_of_lt e.2.2.2)) _
    have hPsi_inl : ∀ e : WEdge o, Ψ v (Sum.inl e) = uStarRec v (Sum.inl e) := fun _ => rfl
    funext coord
    rcases coord with e | ⟨t, idx⟩
    · dsimp only [Φ]
      split_ifs with hs
      · rw [hy_star e]; dsimp only [yAllRec]; rw [dif_pos hs]
      · have his : e.1.1 ≠ s := fun h => hs (Or.inl h)
        have hjs : e.1.2 ≠ s := fun h => hs (Or.inr h)
        have h1 : yDir (Ψ v) s e.1.1 hso e.2.1 his.symm = yStarRec v e.1.1 e.2.1 his := by
          dsimp only [yDir, yStarRec]
          split_ifs with hlt
          · rw [hy_star]; dsimp only [yAllRec]; rw [dif_pos (Or.inl rfl)]
          · rw [hy_star]; dsimp only [yAllRec]; rw [dif_pos (Or.inr rfl)]
        have h2 : yDir (Ψ v) s e.1.2 hso e.2.2.1 hjs.symm = yStarRec v e.1.2 e.2.2.1 hjs := by
          dsimp only [yDir, yStarRec]
          split_ifs with hlt
          · rw [hy_star]; dsimp only [yAllRec]; rw [dif_pos (Or.inl rfl)]
          · rw [hy_star]; dsimp only [yAllRec]; rw [dif_pos (Or.inr rfl)]
        rw [h1, h2, hy_star e]
        dsimp only [yAllRec]; rw [dif_neg hs]; ring
    · have ho := hoff_inl (Ψ v) (uStarRec v) hPsi_inl t
      obtain ⟨_, _, _, hl1, hl2⟩ := invFreeAngles_spec (hv t)
      fin_cases idx
      · change Φ (Ψ v) (Sum.inr (t, 0)) = v (Sum.inr (t, 0))
        dsimp only [Φ, Ψ]
        rw [hl1, ho.1]
        dsimp only [triLogOf]; ring
      · change Φ (Ψ v) (Sum.inr (t, 1)) = v (Sum.inr (t, 1))
        dsimp only [Φ, Ψ]
        rw [hl2, ho.2]
        dsimp only [triLogOf]; ring
  -- Smoothness: ContDiffOn ℝ ⊤ Φ U, ContDiffOn ℝ ⊤ Ψ V, and IsOpen V!
  have hU_open : IsOpen U := isOpen_fixedFanOpenDomain o θ₀
  have hcd_coord : ∀ c : FixedFanCoord o, ContDiff ℝ ⊤ (fun u : FixedFanCoord o → ℝ => u c) :=
    fun c => contDiff_apply ℝ (fun _ : FixedFanCoord o => ℝ) c
  have hlog_sin_cd : ∀ (f : (FixedFanCoord o → ℝ) → ℝ) (S : Set (FixedFanCoord o → ℝ)),
      ContDiffOn ℝ ⊤ f S → (∀ u ∈ S, 0 < f u ∧ f u < Real.pi) →
      ContDiffOn ℝ ⊤ (fun u => Real.log (Real.sin (f u))) S := by
    intro f S hf hbd
    exact (Real.contDiff_sin.comp_contDiffOn hf).log fun u hu =>
      ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (hbd u hu).1 (hbd u hu).2)
  have hcd_starAng : ∀ a b hao hbo hab,
      ContDiffOn ℝ ⊤ (fun u => starAng u a b hao hbo hab) U ∧
      ∀ u ∈ U, 0 < starAng u a b hao hbo hab ∧ starAng u a b hao hbo hab < Real.pi := by
    intro a b hao hbo hab
    dsimp only [starAng]
    split_ifs with hlt
    · refine ⟨(hcd_coord _).contDiffOn, fun u hu => ?_⟩
      have h := hu.1 ⟨(a, b), hao, hbo, hlt⟩
      have hA := hθ₀_valid.pos hao.symm hbo.symm hab
      exact ⟨h.1, by linarith⟩
    · refine ⟨contDiffOn_const.sub (hcd_coord _).contDiffOn, fun u hu => ?_⟩
      have h := hu.1 ⟨(b, a), hbo, hao, lt_of_le_of_ne (not_lt.mp hlt) hab.symm⟩
      have hA := hθ₀_valid.pos hbo.symm hao.symm hab.symm
      exact ⟨by linarith, by linarith⟩
  have hcd_yStar : ∀ e : WEdge o, ContDiffOn ℝ ⊤ (fun u => yStar u e) U := by
    intro e
    have h1 := hlog_sin_cd (fun u => u (Sum.inl e)) U (hcd_coord _).contDiffOn
      (fun u hu => ⟨(hu.1 e).1, by linarith [(hu.1 e).2, hθ₀_valid.pos e.2.1.symm e.2.2.1.symm (ne_of_lt e.2.2.2)]⟩)
    have h2 := hlog_sin_cd (fun u => Real.pi - angleAt θ₀ o e.1.1 e.1.2 - u (Sum.inl e)) U
      (contDiffOn_const.sub (hcd_coord _).contDiffOn)
      (fun u hu => ⟨by linarith [(hu.1 e).2], by linarith [(hu.1 e).1, hθ₀_valid.pos e.2.1.symm e.2.2.1.symm (ne_of_lt e.2.2.2)]⟩)
    exact h1.sub h2
  have hcd_Φ : ContDiffOn ℝ ⊤ Φ U := by
    rw [contDiffOn_pi]
    intro coord
    rcases coord with e | ⟨t, idx⟩
    · dsimp only [Φ]
      split_ifs with hs
      · exact hcd_yStar e
      · have hcd_yDir : ∀ a b hao hbo hab, ContDiffOn ℝ ⊤ (fun u => yDir u a b hao hbo hab) U := by
          intro a b hao hbo hab; dsimp only [yDir]
          split_ifs with hlt
          · exact hcd_yStar _
          · exact (hcd_yStar _).neg
        exact ((hcd_yDir s e.1.1 hso e.2.1 (fun h => hs (Or.inl h.symm))).add (hcd_yStar e)).sub
          (hcd_yDir s e.1.2 hso e.2.2.1 (fun h => hs (Or.inr h.symm)))
    · have h0 := hlog_sin_cd (fun u => u (Sum.inr (t, 0))) U (hcd_coord _).contDiffOn
        (fun u hu => ⟨(hu.2 t).1, by linarith [(hu.2 t).2.1, (hu.2 t).2.2]⟩)
      have h1 := hlog_sin_cd (fun u => u (Sum.inr (t, 1))) U (hcd_coord _).contDiffOn
        (fun u hu => ⟨(hu.2 t).2.1, by linarith [(hu.2 t).1, (hu.2 t).2.2]⟩)
      have h2 := hlog_sin_cd (fun u => Real.pi - u (Sum.inr (t, 0)) - u (Sum.inr (t, 1))) U
        ((contDiffOn_const.sub (hcd_coord _).contDiffOn).sub (hcd_coord _).contDiffOn)
        (fun u hu => ⟨by linarith [(hu.2 t).2.2], by linarith [(hu.2 t).1, (hu.2 t).2.1]⟩)
      fin_cases idx
      · dsimp only [Φ, off0]
        have ha1 := hcd_starAng t.1.1 t.1.2.1 t.2.1 t.2.2.1 (ne_of_lt t.2.2.2.2.1)
        have ha2 := hcd_starAng t.1.2.2 t.1.2.1 t.2.2.2.1 t.2.2.1 (ne_of_lt t.2.2.2.2.2).symm
        exact (h0.sub h2).add (((contDiffOn_const.sub (hlog_sin_cd _ U ha1.1 ha1.2)).add
          (hlog_sin_cd _ U ha2.1 ha2.2)).sub contDiffOn_const)
      · dsimp only [Φ, off1]
        have ha1 := hcd_starAng t.1.2.1 t.1.1 t.2.2.1 t.2.1 (ne_of_lt t.2.2.2.2.1).symm
        have ha2 := hcd_starAng t.1.2.2 t.1.1 t.2.2.2.1 t.2.1 (ne_of_lt (lt_trans t.2.2.2.2.1 t.2.2.2.2.2)).symm
        exact (h1.sub h2).add (((contDiffOn_const.sub (hlog_sin_cd _ U ha1.1 ha1.2)).add
          (hlog_sin_cd _ U ha2.1 ha2.2)).sub contDiffOn_const)
  have hcd_yAllRec : ∀ e : WEdge o, ContDiff ℝ ⊤ (fun v => yAllRec v e) := by
    intro e
    dsimp only [yAllRec]
    split_ifs with hs
    · exact hcd_coord _
    · have hcd_sr : ∀ a hao has, ContDiff ℝ ⊤ (fun v => yStarRec v a hao has) := by
        intro a hao has; dsimp only [yStarRec]
        split_ifs
        · exact hcd_coord _
        · exact (hcd_coord _).neg
      exact ((hcd_coord (Sum.inl e)).sub (hcd_sr e.1.1 e.2.1 (fun h => hs (Or.inl h)))).add
        (hcd_sr e.1.2 e.2.2.1 (fun h => hs (Or.inr h)))
  have hcd_uStarRec : ∀ e : WEdge o,
      ContDiff ℝ ⊤ (fun v => uStarRec v (Sum.inl e)) ∧
      ∀ v, 0 < uStarRec v (Sum.inl e) ∧ uStarRec v (Sum.inl e) < Real.pi - angleAt θ₀ o e.1.1 e.1.2 := by
    intro e
    exact ⟨contDiff_invStarAngle.comp (hcd_yAllRec e), fun v =>
      invStarAngle_bounds (hθ₀_valid.pos e.2.1.symm e.2.2.1.symm (ne_of_lt e.2.2.2))
        (hθ₀_valid.lt_pi e.2.1.symm e.2.2.1.symm (ne_of_lt e.2.2.2)) _⟩
  have hcd_triLogOf : ∀ t : WTri o, ContDiff ℝ ⊤ (fun v => triLogOf v t) := by
    intro t
    have hcd_sa : ∀ a b hao hbo hab,
        ContDiff ℝ ⊤ (fun v => Real.log (Real.sin (starAng (uStarRec v) a b hao hbo hab))) := by
      intro a b hao hbo hab
      dsimp only [starAng]
      split_ifs with hlt
      · have h := hcd_uStarRec ⟨(a, b), hao, hbo, hlt⟩
        have hA := hθ₀_valid.pos hao.symm hbo.symm hab
        exact (Real.contDiff_sin.comp h.1).log fun v =>
          ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (h.2 v).1 (by linarith [(h.2 v).2]))
      · have h := hcd_uStarRec ⟨(b, a), hbo, hao, lt_of_le_of_ne (not_lt.mp hlt) hab.symm⟩
        have hA := hθ₀_valid.pos hbo.symm hao.symm hab.symm
        exact (Real.contDiff_sin.comp (contDiff_const.sub h.1)).log fun v =>
          ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by linarith [(h.2 v).2]) (by linarith [(h.2 v).1]))
    have h1 : ContDiff ℝ ⊤ (fun v => (triLogOf v t).1) :=
      (hcd_coord (Sum.inr (t, 0))).sub
        (((contDiff_const.sub (hcd_sa t.1.1 t.1.2.1 t.2.1 t.2.2.1 (ne_of_lt t.2.2.2.2.1))).add
          (hcd_sa t.1.2.2 t.1.2.1 t.2.2.2.1 t.2.2.1 (ne_of_lt t.2.2.2.2.2).symm)).sub contDiff_const)
    have h2 : ContDiff ℝ ⊤ (fun v => (triLogOf v t).2) :=
      (hcd_coord (Sum.inr (t, 1))).sub
        (((contDiff_const.sub (hcd_sa t.1.2.1 t.1.1 t.2.2.1 t.2.1 (ne_of_lt t.2.2.2.2.1).symm)).add
          (hcd_sa t.1.2.2 t.1.1 t.2.2.2.1 t.2.1 (ne_of_lt (lt_trans t.2.2.2.2.1 t.2.2.2.2.2)).symm)).sub contDiff_const)
    exact h1.prodMk h2
  have hV_open : IsOpen V := by
    have heq : V = ⋂ t : WTri o, (fun v => triLogOf v t) ⁻¹' TriLogDomain := by ext v; simp [V]
    rw [heq]
    exact isOpen_iInter_of_finite fun t => isOpen_triLogDomain.preimage (hcd_triLogOf t).continuous
  have hcd_Ψ : ContDiffOn ℝ ⊤ Ψ V := by
    rw [contDiffOn_pi]
    intro coord
    rcases coord with e | ⟨t, idx⟩
    · exact (hcd_uStarRec e).1.contDiffOn
    · have hc := contDiffOn_invFreeAngles.comp (hcd_triLogOf t).contDiffOn
        (fun v (hv : ∀ t', triLogOf v t' ∈ TriLogDomain) => hv t)
      fin_cases idx
      · exact contDiff_fst.comp_contDiffOn hc
      · exact contDiff_snd.comp_contDiffOn hc
  have hΦ_basis : ∀ u ∈ U,
      (∀ e : WEdge o, e.1.1 ≠ s → e.1.2 ≠ s →
        Φ u (Sum.inl e) = sineLogF (fixedFanTable o θ₀ u) o s e.1.1 e.1.2) ∧
      (∀ t : WTri o,
        Φ u (Sum.inr (t, 0)) = sineLogF (fixedFanTable o θ₀ u) t.1.2.1 o t.1.1 t.1.2.2 ∧
        Φ u (Sum.inr (t, 1)) = sineLogF (fixedFanTable o θ₀ u) t.1.1 o t.1.2.1 t.1.2.2) := by
    intro u hu
    obtain ⟨_, hE1, hE2, hEo, hT0, hT1, hT2⟩ := fixedFanTable_properties o hθ₀_valid hFan₀ hu
    have hyS : ∀ e : WEdge o, yStar u e = sineLogY (fixedFanTable o θ₀ u) o e.1.1 e.1.2 := by
      intro e; dsimp only [yStar]; unfold sineLogY; rw [hE1 e, hE2 e]
    have hyD : ∀ a b hao hbo hab, yDir u a b hao hbo hab = sineLogY (fixedFanTable o θ₀ u) o a b := by
      intro a b hao hbo hab; dsimp only [yDir]
      split_ifs with hlt
      · exact hyS ⟨(a, b), hao, hbo, hlt⟩
      · rw [hyS ⟨(b, a), hbo, hao, lt_of_le_of_ne (not_lt.mp hlt) hab.symm⟩,
            sineLogY_antisymm]; ring
    have hSA : ∀ a b hao hbo hab, starAng u a b hao hbo hab = angleAt (fixedFanTable o θ₀ u) a o b := by
      intro a b hao hbo hab; dsimp only [starAng]
      split_ifs with hlt
      · exact (hE1 ⟨(a, b), hao, hbo, hlt⟩).symm
      · exact (hE2 ⟨(b, a), hbo, hao, lt_of_le_of_ne (not_lt.mp hlt) hab.symm⟩).symm
    have hAo : ∀ a b : Fin N, a ≠ o → b ≠ o → a ≠ b → angleAt θ₀ o a b = angleAt (fixedFanTable o θ₀ u) o a b := by
      intro a b hao hbo hab
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact (hEo ⟨(a, b), hao, hbo, hlt⟩).symm
      · rw [angleAt_symm θ₀ o a b, angleAt_symm _ o a b]
        exact (hEo ⟨(b, a), hbo, hao, hgt⟩).symm
    refine ⟨?_, ?_⟩
    · intro e his hjs
      dsimp only [Φ]
      rw [dif_neg (fun h => h.elim his hjs), hyD _ _ hso e.2.1 his.symm, hyS e, hyD _ _ hso e.2.2.1 hjs.symm]
      unfold sineLogF
      rw [sineLogY_antisymm _ o e.1.2 s]; ring
    · intro t
      constructor
      · dsimp only [Φ, off0]
        rw [← hT2 t, ← hT0 t,
            hSA _ _ t.2.1 t.2.2.1 (ne_of_lt t.2.2.2.2.1),
            hSA _ _ t.2.2.2.1 t.2.2.1 (ne_of_lt t.2.2.2.2.2).symm,
            hAo _ _ t.2.2.1 t.2.1 (ne_of_lt t.2.2.2.2.1).symm,
            hAo _ _ t.2.2.1 t.2.2.2.1 (ne_of_lt t.2.2.2.2.2)]
        unfold sineLogF sineLogY
        rw [angleAt_symm _ t.1.1 t.1.2.1 t.1.2.2, angleAt_symm _ t.1.2.2 t.1.2.1 t.1.1,
            angleAt_symm _ t.1.1 t.1.2.1 o, angleAt_symm _ t.1.2.2 t.1.2.1 o]
        ring
      · dsimp only [Φ, off1]
        rw [← hT2 t, ← hT1 t,
            hSA _ _ t.2.2.1 t.2.1 (ne_of_lt t.2.2.2.2.1).symm,
            hSA _ _ t.2.2.2.1 t.2.1 (ne_of_lt (lt_trans t.2.2.2.2.1 t.2.2.2.2.2)).symm,
            hAo _ _ t.2.1 t.2.2.1 (ne_of_lt t.2.2.2.2.1),
            hAo _ _ t.2.1 t.2.2.2.1 (ne_of_lt (lt_trans t.2.2.2.2.1 t.2.2.2.2.2))]
        unfold sineLogF sineLogY
        rw [angleAt_symm _ t.1.2.1 t.1.1 t.1.2.2, angleAt_symm _ t.1.2.2 t.1.1 t.1.2.1,
            angleAt_symm _ t.1.2.1 t.1.1 o, angleAt_symm _ t.1.2.2 t.1.1 o]
        ring
  exact ⟨V, Φ, Ψ, hU_open, hV_open, hleft, hright, hcd_Φ, hcd_Ψ, hΦ_basis⟩

/-- Helper: build the explicit `C^∞` triangular local diffeomorphism `(Φ, Ψ)` on `FixedFanOpenDomain o θ₀`
for Theorem 2. -/
lemma fixedFan_smooth_chart {N : ℕ} (hN : 3 ≤ N) (o : Fin N)
    (p₀ : Fin N → ℝ × ℝ) (hp₀ : NoThreeCollinear p₀) (Q : Finset (HubSpec N)) :
    let R := 2 * N.choose 3 + 1 - N.choose 2
    let θ₀ := realizedTable p₀
    let u₀ := toFixedFanCoord o θ₀
    ∃ (U V : Set (FixedFanCoord o → ℝ))
      (Φ Ψ : (FixedFanCoord o → ℝ) → (FixedFanCoord o → ℝ))
      (S_pass S_real : Submodule ℝ (FixedFanCoord o → ℝ)),
      IsOpen U ∧ IsOpen V ∧ u₀ ∈ U ∧ U = FixedFanOpenDomain o θ₀ ∧
      Set.MapsTo Φ U V ∧ Set.MapsTo Ψ V U ∧
      (∀ u ∈ U, Ψ (Φ u) = u) ∧ (∀ v ∈ V, Φ (Ψ v) = v) ∧
      ContDiffOn ℝ ⊤ Φ U ∧ ContDiffOn ℝ ⊤ Ψ V ∧
      S_real ≤ S_pass ∧
      Module.finrank ℝ (FixedFanCoord o → ℝ) = (N - 2) + R ∧
      Module.finrank ℝ S_pass + testRank Q = (N - 2) + R ∧
      Module.finrank ℝ S_real = N - 2 ∧
      (∀ u ∈ U, (∀ h ∈ Q, PassesHubSpec (fixedFanTable o θ₀ u) h) ↔ Φ u ∈ S_pass) ∧
      (∀ u ∈ U, IsRealizable (fixedFanTable o θ₀ u) ↔ Φ u ∈ S_real) ∧
      (testRank Q < R →
        ∀ ε : ℝ, 0 < ε →
          ∃ u ∈ FixedFanOpenDomain o θ₀,
            let θ := fixedFanTable o θ₀ u
            SingleFanAssumptions o θ ∧
            (∀ h ∈ Q, PassesHubSpec θ h) ∧
            (∀ idx : AngleTriple N, |θ idx - θ₀ idx| < ε) ∧
            (∀ d : ℕ, ¬ RealizableInDim d θ)) := by
  intro R θ₀ u₀
  have hθ₀_valid := realizedTable_valid hp₀
  have hT₀ := realizedTable_satisfiesT hp₀
  have hFan₀ : HasFan θ₀ o := by
    have hne : ∀ i : {j : Fin N // j ≠ o}, sub2 (p₀ i.1) (p₀ o) ≠ (0, 0) := by
      intro i
      have hk : ∃ k : Fin N, k ≠ o ∧ k ≠ i.1 := by
        have hc : ((Finset.univ.erase o).erase i.1 : Finset (Fin N)).card ≥ 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩),
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          omega
        obtain ⟨k, hk⟩ := Finset.card_pos.mp hc
        exact ⟨k, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1, (Finset.mem_erase.mp hk).1⟩
      obtain ⟨k, hko, hki⟩ := hk
      exact ne_zero_of_det2_ne_zero_left (hp₀ o i.1 k i.2.symm hko.symm (fun h => hki h.symm))
    refine ⟨fun i => unit2 (sub2 (p₀ i.1) (p₀ o)), fun i => normSq2_unit2 (hne i), fun i j hij => ?_⟩
    rw [dot2_unit2, ← cos_realizedAngle (hp₀ o i.1 j.1 i.2.symm j.2.symm (fun h => hij (Subtype.ext h))),
        ← angleAt_realizedTable p₀ i.2.symm j.2.symm (fun h => hij (Subtype.ext h))]
  have hs_ex : ∃ s : Fin N, s ≠ o := by
    by_cases h0 : o = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by rw [h0]; simp [Fin.ext_iff]⟩
    · exact ⟨⟨0, by omega⟩, fun h => h0 h.symm⟩
  obtain ⟨s, hso⟩ := hs_ex
  have hdim_tot : Module.finrank ℝ (FixedFanCoord o → ℝ) = (N - 2) + R := by
    dsimp only [R]
    rw [Module.finrank_pi, Fintype.card_sum, Fintype.card_prod, card_wEdge, card_wTri,
        Fintype.card_fin, mul_comm _ 2, choose_R_identity hN]
    have hch : (N - 1).choose 2 = (N - 2) + (N - 2).choose 2 := by
      obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
      have hs1 : k + 3 - 1 = k + 2 := by omega
      have hs2 : k + 3 - 2 = k + 1 := by omega
      simp only [hs1, hs2]
      rw [Nat.choose_succ_succ (k + 1) 1, Nat.choose_one_right]
    omega
  let U : Set (FixedFanCoord o → ℝ) := FixedFanOpenDomain o θ₀
  obtain ⟨V, Φ, Ψ, hU_open, hV_open, hleft, hright, hcd_Φ, hcd_Ψ, hΦ_basis⟩ :=
    fixedFan_diffeo_aux o s hso θ₀ hθ₀_valid hFan₀
  let Bset := explicitBasisHubs o s
  obtain ⟨hcardB, hliB, hspanB, hAnn, hdimR⟩ := explicitBasisHubs_spec hN o s hso
  -- Express every hubRow h as a unique linear combination of (fun b : Bset => hubRow b.1)!
  let bBasis : Module.Basis Bset ℝ (Submodule.span ℝ (Set.range (hubRow : HubSpec N → TriCoord N → ℝ))) :=
    Module.Basis.mk
      (v := fun b : Bset => ⟨hubRow b.1, Submodule.subset_span ⟨b.1, rfl⟩⟩)
      (by
        have h := hliB
        rw [Fintype.linearIndependent_iff] at h ⊢
        intro g hg
        apply h g
        simpa [Submodule.coe_sum] using congrArg Subtype.val hg)
      (by
        intro ⟨v, hv⟩ _
        rw [← hspanB] at hv
        rw [Submodule.mem_span_range_iff_exists_fun]
        have hv' : v ∈ Submodule.span ℝ (Set.range (fun b : Bset => hubRow b.1)) := by
          simpa [Set.image_eq_range] using hv
        rw [Submodule.mem_span_range_iff_exists_fun] at hv'
        obtain ⟨c, hc⟩ := hv'
        exact ⟨c, Subtype.ext (by simpa [Submodule.coe_sum] using hc)⟩)
  -- Reuse basisHubOf_equiv directly for the injective coordinate map + signs on Bset!
  have hbCoord_explicit : ∃ (fCoord : Bset → FixedFanCoord o) (fSgn : Bset → ℝ),
      Function.Injective fCoord ∧
      (∀ b : Bset, fSgn b = 1 ∨ fSgn b = -1) ∧
      (∀ b : Bset, ∀ u ∈ U,
        let t := hubTuple b.1
        sineLogF (fixedFanTable o θ₀ u) t.1 t.2.1 t.2.2.1 t.2.2.2 = fSgn b * Φ u (fCoord b)) := by
    let eB := basisHubOf_equiv hso
    let coordOf : OffEdge o s ⊕ (WTri o × Fin 2) → FixedFanCoord o
      | Sum.inl w => Sum.inl w.1
      | Sum.inr p => Sum.inr p
    have hcoord_inj : Function.Injective coordOf := by
      rintro (⟨w₁, _⟩ | p₁) (⟨w₂, _⟩ | p₂) h <;> cases h <;> rfl
    have hperm_sgn : ∀ (x y z w y' z' w' : Fin N),
        y ≠ z → y ≠ w → z ≠ w → y' ≠ z' → y' ≠ w' → z' ≠ w' →
        ({y', z', w'} : Finset (Fin N)) = {y, z, w} →
        ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧
          ∀ θ : AngleData N, sineLogF θ x y' z' w' = sgn * sineLogF θ x y z w := by
      intro x y z w y' z' w' _ _ _ hyz' hyw' hzw' hs
      have hy' : y' ∈ ({y, z, w} : Finset (Fin N)) := hs ▸ (by simp)
      have hz' : z' ∈ ({y, z, w} : Finset (Fin N)) := hs ▸ (by simp)
      have hw' : w' ∈ ({y, z, w} : Finset (Fin N)) := hs ▸ (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy' hz' hw'
      rcases hy' with rfl | rfl | rfl <;> rcases hz' with rfl | rfl | rfl <;>
        rcases hw' with rfl | rfl | rfl <;>
        try (first | exact absurd rfl hyz' | exact absurd rfl hyw' | exact absurd rfl hzw')
      · exact ⟨1, Or.inl rfl, fun θ => by ring⟩
      · exact ⟨-1, Or.inr rfl, fun θ => by rw [sineLogF_cycle_rot θ x w' y' z', sineLogF_cycle_swap]; ring⟩
      · exact ⟨-1, Or.inr rfl, fun θ => by rw [sineLogF_cycle_swap]; ring⟩
      · exact ⟨1, Or.inl rfl, fun θ => by rw [sineLogF_cycle_rot]; ring⟩
      · exact ⟨1, Or.inl rfl, fun θ => by rw [← sineLogF_cycle_rot]; ring⟩
      · exact ⟨-1, Or.inr rfl, fun θ => by rw [sineLogF_cycle_swap, sineLogF_cycle_rot]; ring⟩
    have hz_sgn : ∀ z : OffEdge o s ⊕ (WTri o × Fin 2), ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧
        ∀ u ∈ U, let t := hubTuple (basisHubOf hso z)
          sineLogF (fixedFanTable o θ₀ u) t.1 t.2.1 t.2.2.1 t.2.2.2 = sgn * Φ u (coordOf z) := by
      rintro (⟨⟨⟨i, j⟩, hio, hjo, hij⟩, his, hjs⟩ | ⟨⟨⟨i, j, k⟩, hio, hjo, hko, hij, hjk⟩, idx⟩)
      · have ht := hubTuple_mkHubSpec hso.symm hio.symm hjo.symm his.symm hjs.symm (ne_of_lt hij)
        obtain ⟨_, _, _, h12, h13, h23, _, _⟩ :=
          hubTuple_distinct (mkHubSpec o s i j hso.symm hio.symm hjo.symm his.symm hjs.symm (ne_of_lt hij))
        obtain ⟨sgn, hsgn, hF⟩ := hperm_sgn o s i j _ _ _ his.symm hjs.symm (ne_of_lt hij) h12 h13 h23 ht.2
        refine ⟨sgn, hsgn, fun u hu => ?_⟩
        dsimp only [basisHubOf, coordOf]
        rw [ht.1, hF, (hΦ_basis u hu).1 ⟨(i, j), hio, hjo, hij⟩ his hjs]
      · fin_cases idx
        · have ht := hubTuple_mkHubSpec hjo (ne_of_lt hij).symm (ne_of_lt hjk) hio.symm hko.symm (ne_of_lt (lt_trans hij hjk))
          obtain ⟨_, _, _, h12, h13, h23, _, _⟩ :=
            hubTuple_distinct (mkHubSpec j o i k hjo (ne_of_lt hij).symm (ne_of_lt hjk) hio.symm hko.symm (ne_of_lt (lt_trans hij hjk)))
          obtain ⟨sgn, hsgn, hF⟩ := hperm_sgn j o i k _ _ _ hio.symm hko.symm (ne_of_lt (lt_trans hij hjk)) h12 h13 h23 ht.2
          refine ⟨sgn, hsgn, fun u hu => ?_⟩
          dsimp only [basisHubOf, coordOf]
          have h0f : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
          rw [ht.1, hF, h0f, ((hΦ_basis u hu).2 ⟨(i, j, k), hio, hjo, hko, hij, hjk⟩).1]
        · have ht := hubTuple_mkHubSpec hio (ne_of_lt hij) (ne_of_lt (lt_trans hij hjk)) hjo.symm hko.symm (ne_of_lt hjk)
          obtain ⟨_, _, _, h12, h13, h23, _, _⟩ :=
            hubTuple_distinct (mkHubSpec i o j k hio (ne_of_lt hij) (ne_of_lt (lt_trans hij hjk)) hjo.symm hko.symm (ne_of_lt hjk))
          obtain ⟨sgn, hsgn, hF⟩ := hperm_sgn i o j k _ _ _ hjo.symm hko.symm (ne_of_lt hjk) h12 h13 h23 ht.2
          refine ⟨sgn, hsgn, fun u hu => ?_⟩
          dsimp only [basisHubOf, coordOf]
          have h1f : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
          rw [ht.1, hF, h1f, ((hΦ_basis u hu).2 ⟨(i, j, k), hio, hjo, hko, hij, hjk⟩).2]
    choose zSgn hzSgn hzEval using hz_sgn
    refine ⟨fun b => coordOf (eB.symm b), fun b => zSgn (eB.symm b),
      hcoord_inj.comp eB.symm.injective, fun b => hzSgn (eB.symm b), fun b u hu => ?_⟩
    have h := hzEval (eB.symm b) u hu
    have heq : basisHubOf hso (eB.symm b) = b.1 := congrArg Subtype.val (eB.apply_symm_apply b)
    rwa [heq] at h
  obtain ⟨fCoord, fSgn, hfCoord_inj, hfSgn, hfEval⟩ := hbCoord_explicit
  -- Linear map `P_B : (FixedFanCoord o → ℝ) →ₗ[ℝ] (Bset → ℝ)` evaluating the R basis hubs at Φ u!
  let P_B : (FixedFanCoord o → ℝ) →ₗ[ℝ] (Bset → ℝ) :=
    { toFun := fun v b => fSgn b * v (fCoord b)
      map_add' := fun v₁ v₂ => by funext b; simp [mul_add]
      map_smul' := fun c v => by funext b; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hPB_surj : Function.Surjective P_B := by
    intro w
    let v : FixedFanCoord o → ℝ := fun coord =>
      if h : ∃ b : Bset, fCoord b = coord then
        fSgn (Classical.choose h) * w (Classical.choose h)
      else 0
    refine ⟨v, ?_⟩
    funext b
    change fSgn b * v (fCoord b) = w b
    have hex : ∃ b' : Bset, fCoord b' = fCoord b := ⟨b, rfl⟩
    simp only [v, dif_pos hex]
    have hch : Classical.choose hex = b := hfCoord_inj (Classical.choose_spec hex)
    rw [hch]
    rcases hfSgn b with h1 | h1 <;> rw [h1] <;> ring
  let spanAll := Submodule.span ℝ (Set.range (hubRow : HubSpec N → TriCoord N → ℝ))
  let coeffQ : Q → Bset → ℝ := fun h => bBasis.repr ⟨hubRow h.1, Submodule.subset_span ⟨h.1, rfl⟩⟩
  have hrowQ_comb : ∀ h : Q, hubRow h.1 = ∑ b : Bset, coeffQ h b • hubRow b.1 := by
    intro h
    have h1 := bBasis.sum_repr ⟨hubRow h.1, Submodule.subset_span ⟨h.1, rfl⟩⟩
    have hval := congrArg Subtype.val h1
    simpa [coeffQ, bBasis, Submodule.coe_sum] using hval.symm
  let H_Q : (Bset → ℝ) →ₗ[ℝ] (Q → ℝ) :=
    { toFun := fun y h => ∑ b : Bset, coeffQ h b * y b
      map_add' := fun y₁ y₂ => by funext h; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c y => by
        funext h
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro b _; ring }
  let S_real : Submodule ℝ (FixedFanCoord o → ℝ) := LinearMap.ker P_B
  let S_pass : Submodule ℝ (FixedFanCoord o → ℝ) := LinearMap.ker (H_Q.comp P_B)
  have hS_le : S_real ≤ S_pass := fun v hv => by
    change H_Q (P_B v) = 0
    have h0 : P_B v = 0 := hv
    rw [h0, map_zero]
  have hdim_real : Module.finrank ℝ S_real = N - 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker P_B
    rw [LinearMap.range_eq_top.mpr hPB_surj, finrank_top, Module.finrank_pi, Fintype.card_coe,
        hcardB, hdim_tot] at hrn
    dsimp only [R, S_real] at hrn ⊢
    omega
  have hrank_HQ : Module.finrank ℝ (LinearMap.range (H_Q.comp P_B)) = testRank Q := by
    have hrange_eq : LinearMap.range (H_Q.comp P_B) = LinearMap.range H_Q := by
      rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr hPB_surj, Submodule.map_top]
    rw [hrange_eq]
    let evalQ : (Bset → ℝ) →ₗ[ℝ] Module.Dual ℝ (Submodule.span ℝ (hubRow '' (Q : Set (HubSpec N)))) :=
      { toFun := fun y =>
          { toFun := fun w =>
              ∑ b : Bset, bBasis.repr ⟨w.1, Submodule.span_mono (by rintro _ ⟨h, _, rfl⟩; exact ⟨h, rfl⟩) w.2⟩ b * y b
            map_add' := fun w₁ w₂ => by
              simp only [Submodule.coe_add]
              have ha : (⟨w₁.1 + w₂.1, Submodule.span_mono (by rintro _ ⟨h, _, rfl⟩; exact ⟨h, rfl⟩) (Submodule.add_mem _ w₁.2 w₂.2)⟩ : spanAll) =
                ⟨w₁.1, Submodule.span_mono (by rintro _ ⟨h, _, rfl⟩; exact ⟨h, rfl⟩) w₁.2⟩ +
                ⟨w₂.1, Submodule.span_mono (by rintro _ ⟨h, _, rfl⟩; exact ⟨h, rfl⟩) w₂.2⟩ := rfl
              rw [ha, map_add]
              simp only [Finsupp.add_apply, add_mul, Finset.sum_add_distrib]
            map_smul' := fun c w => by
              simp only [SetLike.val_smul, RingHom.id_apply]
              have hs : (⟨c • w.1, Submodule.span_mono (by rintro _ ⟨h, _, rfl⟩; exact ⟨h, rfl⟩) (Submodule.smul_mem _ c w.2)⟩ : spanAll) =
                c • ⟨w.1, Submodule.span_mono (by rintro _ ⟨h, _, rfl⟩; exact ⟨h, rfl⟩) w.2⟩ := rfl
              rw [hs, map_smul]
              simp only [Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc] }
        map_add' := fun y₁ y₂ => by ext w; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c y => by
          ext w
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
            smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro b _; ring }
    have hker_eq : LinearMap.ker H_Q = LinearMap.ker evalQ := by
      ext y
      constructor
      · intro hy
        ext ⟨w, hw⟩
        change ∑ b : Bset, bBasis.repr ⟨w, _⟩ b * y b = 0
        have hmono : Submodule.span ℝ (hubRow '' (Q : Set (HubSpec N))) ≤ spanAll :=
          Submodule.span_mono (by rintro _ ⟨h, _, rfl⟩; exact ⟨h, rfl⟩)
        refine Submodule.span_induction (p := fun w hw =>
            ∑ b : Bset, bBasis.repr ⟨w, hmono hw⟩ b * y b = 0)
          ?_ ?_ ?_ ?_ hw
        · rintro _ ⟨h, hh, rfl⟩
          exact congrFun hy ⟨h, hh⟩
        · have hz : (⟨(0 : TriCoord N → ℝ), hmono (Submodule.zero_mem _)⟩ : spanAll) = 0 := rfl
          rw [hz, map_zero]; simp
        · intro x₁ x₂ hx₁ hx₂ ih₁ ih₂
          have ha : (⟨x₁ + x₂, hmono (Submodule.add_mem _ hx₁ hx₂)⟩ : spanAll) =
              ⟨x₁, hmono hx₁⟩ + ⟨x₂, hmono hx₂⟩ := rfl
          rw [ha, map_add]; simp only [Finsupp.add_apply, add_mul, Finset.sum_add_distrib, ih₁, ih₂, add_zero]
        · intro c x hx ih
          have hs : (⟨c • x, hmono (Submodule.smul_mem _ c hx)⟩ : spanAll) = c • ⟨x, hmono hx⟩ := rfl
          rw [hs, map_smul]; simp only [Finsupp.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ih, mul_zero]
      · intro hy
        funext ⟨h, hh⟩
        have hmem : hubRow h ∈ Submodule.span ℝ (hubRow '' (Q : Set (HubSpec N))) :=
          Submodule.subset_span ⟨h, hh, rfl⟩
        exact congrArg (fun l => l ⟨hubRow h, hmem⟩) hy
    have hevalQ_surj : Function.Surjective evalQ := by
      intro l
      let spanQ : Submodule ℝ spanAll :=
        Submodule.span ℝ (Set.range (fun h : Q => (⟨hubRow h.1, Submodule.subset_span ⟨h.1, rfl⟩⟩ : spanAll)))
      have hspanQ_mem : ∀ z : spanAll, z ∈ spanQ → z.1 ∈ Submodule.span ℝ (hubRow '' (Q : Set (HubSpec N))) := by
        intro z hz
        refine Submodule.span_induction (p := fun z _ => z.1 ∈ Submodule.span ℝ (hubRow '' (Q : Set (HubSpec N))))
          ?_ ?_ ?_ ?_ hz
        · rintro _ ⟨h, rfl⟩; exact Submodule.subset_span ⟨h.1, h.2, rfl⟩
        · exact Submodule.zero_mem _
        · intro a b _ _ ha hb; exact Submodule.add_mem _ ha hb
        · intro c a _ ha; exact Submodule.smul_mem _ c ha
      let l_sub : spanQ →ₗ[ℝ] ℝ :=
        { toFun := fun x => l ⟨x.1.1, hspanQ_mem x.1 x.2⟩
          map_add' := fun a b => map_add l ⟨a.1.1, hspanQ_mem a.1 a.2⟩ ⟨b.1.1, hspanQ_mem b.1 b.2⟩
          map_smul' := fun c a => map_smul l c ⟨a.1.1, hspanQ_mem a.1 a.2⟩ }
      obtain ⟨q_comp, hq_comp⟩ := Submodule.exists_isCompl spanQ
      let l_ext : spanAll →ₗ[ℝ] ℝ := l_sub.comp (Submodule.projectionOnto spanQ q_comp hq_comp)
      have hl_ext : ∀ x : spanQ, l_ext x.1 = l_sub x := fun x => by
        dsimp only [l_ext]
        rw [LinearMap.comp_apply, Submodule.projectionOnto_apply_left hq_comp]
      refine ⟨fun b => l_ext (bBasis b), ?_⟩
      ext ⟨w, hw⟩
      have hmono : Submodule.span ℝ (hubRow '' (Q : Set (HubSpec N))) ≤ spanAll :=
        Submodule.span_mono (by rintro _ ⟨h, _, rfl⟩; exact ⟨h, rfl⟩)
      change ∑ b : Bset, bBasis.repr ⟨w, hmono hw⟩ b * l_ext (bBasis b) = l ⟨w, hw⟩
      have hsum : ∑ b : Bset, bBasis.repr ⟨w, hmono hw⟩ b * l_ext (bBasis b) = l_ext ⟨w, hmono hw⟩ := by
        have h1 := bBasis.sum_repr ⟨w, hmono hw⟩
        conv_rhs => rw [← h1, map_sum]
        apply Finset.sum_congr rfl; intro b _; rw [map_smul, smul_eq_mul]
      rw [hsum]
      have hw_spanQ : (⟨w, hmono hw⟩ : spanAll) ∈ spanQ := by
        refine Submodule.span_induction (p := fun z hz => (⟨z, hmono hz⟩ : spanAll) ∈ spanQ)
          ?_ ?_ ?_ ?_ hw
        · rintro _ ⟨h, hh, rfl⟩; exact Submodule.subset_span ⟨⟨h, hh⟩, rfl⟩
        · exact Submodule.zero_mem _
        · intro a b _ _ ha hb; exact Submodule.add_mem _ ha hb
        · intro c a _ ha; exact Submodule.smul_mem _ c ha
      exact hl_ext ⟨⟨w, hmono hw⟩, hw_spanQ⟩
    have hr1 := LinearMap.finrank_range_add_finrank_ker H_Q
    have hr2 := LinearMap.finrank_range_add_finrank_ker evalQ
    rw [hker_eq] at hr1
    rw [LinearMap.range_eq_top.mpr hevalQ_surj, finrank_top, Subspace.dual_finrank_eq] at hr2
    unfold testRank
    omega
  have hdim_pass : Module.finrank ℝ S_pass + testRank Q = (N - 2) + R := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (H_Q.comp P_B)
    rw [hrank_HQ, hdim_tot] at hrn
    change Module.finrank ℝ (LinearMap.ker (H_Q.comp P_B)) + testRank Q = (N - 2) + R
    omega
  have hPB_eq : ∀ u ∈ U, ∀ b : Bset,
      P_B (Φ u) b = ∑ c : TriCoord N, hubRow b.1 c * logSineDiffVec (fixedFanTable o θ₀ u) c := by
    intro u hu b
    rw [inner_hubRow_logSineDiffVec]
    exact (hfEval b u hu).symm
  have hpass_iff : ∀ u ∈ U, (∀ h ∈ Q, PassesHubSpec (fixedFanTable o θ₀ u) h) ↔ Φ u ∈ S_pass := by
    intro u hu
    have hHQ_val : ∀ h : Q,
        (H_Q.comp P_B) (Φ u) h =
          ∑ c : TriCoord N, hubRow h.1 c * logSineDiffVec (fixedFanTable o θ₀ u) c := by
      intro h
      change ∑ b : Bset, coeffQ h b * P_B (Φ u) b = _
      simp_rw [hPB_eq u hu, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c _
      rw [hrowQ_comb h, Finset.sum_apply, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro b _; simp [Pi.smul_apply, smul_eq_mul]; ring
    constructor
    · intro hQ
      change (H_Q.comp P_B) (Φ u) = 0
      funext h
      rw [hHQ_val h, inner_hubRow_logSineDiffVec]
      exact hQ h.1 h.2
    · intro hmem h hh
      have h0 : (H_Q.comp P_B) (Φ u) ⟨h, hh⟩ = 0 := congrFun hmem ⟨h, hh⟩
      rw [hHQ_val ⟨h, hh⟩, inner_hubRow_logSineDiffVec] at h0
      exact h0
  have hreal_iff : ∀ u ∈ U, IsRealizable (fixedFanTable o θ₀ u) ↔ Φ u ∈ S_real := by
    intro u hu
    have hSF := (fixedFanTable_properties o hθ₀_valid hFan₀ hu).1
    rw [singleFan_realizable_iff hN o hSF, mem_range_lengthDiffMap_iff hN]
    constructor
    · intro hall
      change P_B (Φ u) = 0
      funext b
      rw [hPB_eq u hu b]
      exact hall b.1
    · intro hmem h
      have hmem_span : hubRow h ∈ Submodule.span ℝ (hubRow '' (Bset : Set (HubSpec N))) := by
        rw [hspanB]; exact Submodule.subset_span ⟨h, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem_span
      · rintro _ ⟨b, hb, rfl⟩
        rw [← hPB_eq u hu ⟨b, hb⟩]
        exact congrFun hmem ⟨b, hb⟩
      · simp
      · intro x y _ _ hx hy; simp [add_mul, Finset.sum_add_distrib, hx, hy]
      · intro a x _ hx; simp [mul_assoc, ← Finset.mul_sum, hx]
  have hu₀_spec := toFixedFanCoord_spec o hθ₀_valid hT₀
  refine ⟨U, V, Φ, Ψ, S_pass, S_real, hU_open, hV_open, hu₀_spec.1, rfl,
    fun u hu => (hleft u hu).1, fun v hv => (hright v hv).1,
    fun u hu => (hleft u hu).2, fun v hv => (hright v hv).2,
    hcd_Φ, hcd_Ψ, hS_le, hdim_tot, hdim_pass, hdim_real, hpass_iff, hreal_iff, ?_⟩
  intro hlt ε hε
  have hlt_sub : S_real < S_pass := by
    refine lt_of_le_of_ne hS_le ?_
    intro heq
    have hd : Module.finrank ℝ S_real = Module.finrank ℝ S_pass := by rw [heq]
    rw [hdim_real] at hd
    omega
  obtain ⟨z, hz_pass, hz_not_real⟩ := IsConcreteLE.exists_of_lt hlt_sub
  have hv₀_in_V : Φ u₀ ∈ V := (hleft u₀ hu₀_spec.1).1
  have hv₀_real : Φ u₀ ∈ S_real := by
    rw [← hreal_iff u₀ hu₀_spec.1, show fixedFanTable o θ₀ u₀ = θ₀ from hu₀_spec.2]
    exact ⟨p₀, hp₀, rfl⟩
  have hpath_cont : Continuous (fun t : ℝ => Φ u₀ + t • z) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hPsi_cont : ContinuousAt (fun t : ℝ => Ψ (Φ u₀ + t • z)) 0 := by
    have h0 : Φ u₀ + (0 : ℝ) • z = Φ u₀ := by simp
    have hc : ContinuousAt Ψ (Φ u₀) := (hcd_Ψ.continuousOn).continuousAt (hV_open.mem_nhds hv₀_in_V)
    rw [← h0] at hc
    exact ContinuousAt.comp (f := fun t : ℝ => Φ u₀ + t • z) (g := Ψ) hc (hpath_cont.continuousAt (x := (0 : ℝ)))
  have htab_cont : ∀ idx : AngleTriple N,
      Continuous (fun u : FixedFanCoord o → ℝ => fixedFanTable o θ₀ u idx) := by
    intro idx
    unfold fixedFanTable; dsimp only
    split_ifs
    · exact continuous_const
    · exact continuous_apply _
    · exact continuous_const.sub (continuous_apply _)
    · exact continuous_apply _
    · exact continuous_const.sub (continuous_apply _)
    · exact continuous_apply _
    · exact continuous_apply _
    · exact (continuous_const.sub (continuous_apply _)).sub (continuous_apply _)
  have hnhds_V : {t : ℝ | Φ u₀ + t • z ∈ V} ∈ nhds (0 : ℝ) :=
    hpath_cont.continuousAt.preimage_mem_nhds (by simpa using hV_open.mem_nhds hv₀_in_V)
  have hnhds_eps : ∀ idx : AngleTriple N,
      {t : ℝ | |fixedFanTable o θ₀ (Ψ (Φ u₀ + t • z)) idx - θ₀ idx| < ε} ∈ nhds (0 : ℝ) := by
    intro idx
    have hc : ContinuousAt (fun t : ℝ => |fixedFanTable o θ₀ (Ψ (Φ u₀ + t • z)) idx - θ₀ idx|) 0 :=
      continuous_abs.continuousAt.comp (((htab_cont idx).continuousAt.comp hPsi_cont).sub continuousAt_const)
    have hv0 : |fixedFanTable o θ₀ (Ψ (Φ u₀ + (0 : ℝ) • z)) idx - θ₀ idx| < ε := by
      rw [zero_smul, add_zero, (hleft u₀ hu₀_spec.1).2,
          show fixedFanTable o θ₀ u₀ = θ₀ from hu₀_spec.2, sub_self, abs_zero]
      exact hε
    exact hc.preimage_mem_nhds (Iio_mem_nhds hv0)
  have hnhds_all : ({t : ℝ | Φ u₀ + t • z ∈ V} ∩
      ⋂ idx : AngleTriple N, {t : ℝ | |fixedFanTable o θ₀ (Ψ (Φ u₀ + t • z)) idx - θ₀ idx| < ε}) ∈ nhds (0 : ℝ) :=
    Filter.inter_mem hnhds_V (Filter.iInter_mem.mpr hnhds_eps)
  rw [Metric.mem_nhds_iff] at hnhds_all
  obtain ⟨δ, hδ_pos, hball⟩ := hnhds_all
  have ht_mem := hball (show δ / 2 ∈ Metric.ball (0 : ℝ) δ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)
  set v := Φ u₀ + (δ / 2) • z
  have hv_V : v ∈ V := ht_mem.1
  have hv_eps : ∀ idx : AngleTriple N, |fixedFanTable o θ₀ (Ψ v) idx - θ₀ idx| < ε :=
    fun idx => (Set.mem_iInter.mp ht_mem.2) idx
  have hu_U : Ψ v ∈ U := (hright v hv_V).1
  have hΦ_eq : Φ (Ψ v) = v := (hright v hv_V).2
  have hv_pass : v ∈ S_pass := Submodule.add_mem _ (hS_le hv₀_real) (Submodule.smul_mem _ _ hz_pass)
  have hv_not_real : v ∉ S_real := by
    intro hmem
    have hsub : (δ / 2) • z ∈ S_real := by
      have h := Submodule.sub_mem _ hmem hv₀_real
      rwa [show v - Φ u₀ = (δ / 2) • z by dsimp only [v]; abel] at h
    have hz_in : z ∈ S_real := by
      have h := Submodule.smul_mem _ (δ / 2)⁻¹ hsub
      rwa [smul_smul, inv_mul_cancel₀ (ne_of_gt (half_pos hδ_pos)), one_smul] at h
    exact hz_not_real hz_in
  refine ⟨Ψ v, hu_U, (fixedFanTable_properties o hθ₀_valid hFan₀ hu_U).1,
    (hpass_iff (Ψ v) hu_U).mpr (by rw [hΦ_eq]; exact hv_pass),
    hv_eps, ?_⟩
  intro d hdim_real
  have hvalid := (fixedFanTable_properties o hθ₀_valid hFan₀ hu_U).1.1
  have hcons := realizableInDim_implies_length_consistent hvalid hdim_real
  have hreal2 : IsRealizable (fixedFanTable o θ₀ (Ψ v)) :=
    (singleFan_realizable_iff hN o (fixedFanTable_properties o hθ₀_valid hFan₀ hu_U).1).mpr hcons
  have hmem_r := (hreal_iff (Ψ v) hu_U).mp hreal2
  rw [hΦ_eq] at hmem_r
  exact hv_not_real hmem_r

/-- **C5 (Theorem 2):** Let `N ≥ 3`. `ker B` consists of the constant edge vectors. The hub rows
span `ker Bᵀ`, of dimension `R = 2 * C(N, 3) - C(N, 2) + 1 = C(N - 2, 2) + 2 * C(N - 1, 3)`, and for
`s ≠ o` the rows of `explicitBasisHubs o s` are a basis. Among tables with angles in `(0, π)`, `(T)`
and a fan at `o`, a table is realizable iff `B x = d(θ)` is solvable, and passing a hub collection
`Q` guarantees realizability for all of them iff `testRank Q = R`. For every realizable table and
every `Q`, on the open domain with its fan at `o` fixed, real-analytic charts turn the `Q`-passing
and the realizable loci into linear subspaces of codimensions `testRank Q` and `R`, the second
inside the first. If `testRank Q < R`, tables of that domain that pass `Q` and have no realization
in any `ℝ^d` lie arbitrarily close to the given one. -/
theorem theorem2_rank_criterion_and_local_sharpness {N : ℕ} (hN : 3 ≤ N) :
    let R := 2 * N.choose 3 + 1 - N.choose 2
    (∀ x : EdgeIdx N → ℝ,
      x ∈ LinearMap.ker (lengthDiffMap N) ↔ ∃ c : ℝ, ∀ e : EdgeIdx N, x e = c) ∧
    Module.finrank ℝ (LinearMap.ker (lengthDiffMap N)) = 1 ∧
    R = (N - 2).choose 2 + 2 * (N - 1).choose 3 ∧
    (∀ o s : Fin N, s ≠ o →
      let Bset := explicitBasisHubs o s
      Bset.card = R ∧
      LinearIndependent ℝ (fun h : Bset => hubRow h.1) ∧
      Submodule.span ℝ (hubRow '' (Bset : Set (HubSpec N))) =
        Submodule.span ℝ (Set.range (hubRow : HubSpec N → TriCoord N → ℝ)) ∧
      (∀ v : TriCoord N → ℝ,
        v ∈ Submodule.span ℝ (Set.range (hubRow : HubSpec N → TriCoord N → ℝ)) ↔
          ∀ x : EdgeIdx N → ℝ, ∑ c : TriCoord N, v c * lengthDiffMap N x c = 0) ∧
      Module.finrank ℝ (Submodule.span ℝ (Set.range (hubRow : HubSpec N → TriCoord N → ℝ))) = R) ∧
    (∀ (o : Fin N) (θ : AngleData N), SingleFanAssumptions o θ →
      (IsRealizable θ ↔ ∃ x : EdgeIdx N → ℝ, lengthDiffMap N x = logSineDiffVec θ)) ∧
    (∀ (o : Fin N) (Q : Finset (HubSpec N)),
      ((∀ θ : AngleData N, SingleFanAssumptions o θ →
          (∀ h ∈ Q, PassesHubSpec θ h) → IsRealizable θ) ↔
        testRank Q = R)) ∧
    (∀ (o : Fin N) (p₀ : Fin N → ℝ × ℝ), NoThreeCollinear p₀ →
      let θ₀ := realizedTable p₀
      let u₀ := toFixedFanCoord o θ₀
      ∀ (Q : Finset (HubSpec N)),
        ∃ (U V : Set (FixedFanCoord o → ℝ))
          (Φ Ψ : (FixedFanCoord o → ℝ) → (FixedFanCoord o → ℝ))
          (S_pass S_real : Submodule ℝ (FixedFanCoord o → ℝ)),
          IsOpen U ∧ IsOpen V ∧ u₀ ∈ U ∧ U = FixedFanOpenDomain o θ₀ ∧
          Set.MapsTo Φ U V ∧ Set.MapsTo Ψ V U ∧
          (∀ u ∈ U, Ψ (Φ u) = u) ∧ (∀ v ∈ V, Φ (Ψ v) = v) ∧
          ContDiffOn ℝ ⊤ Φ U ∧ ContDiffOn ℝ ⊤ Ψ V ∧
          S_real ≤ S_pass ∧
          Module.finrank ℝ (FixedFanCoord o → ℝ) = (N - 2) + R ∧
          Module.finrank ℝ S_pass + testRank Q = (N - 2) + R ∧
          Module.finrank ℝ S_real = N - 2 ∧
          (∀ u ∈ U, (∀ h ∈ Q, PassesHubSpec (fixedFanTable o θ₀ u) h) ↔ Φ u ∈ S_pass) ∧
          (∀ u ∈ U, IsRealizable (fixedFanTable o θ₀ u) ↔ Φ u ∈ S_real) ∧
          (testRank Q < R →
            ∀ ε : ℝ, 0 < ε →
              ∃ u ∈ FixedFanOpenDomain o θ₀,
                let θ := fixedFanTable o θ₀ u
                SingleFanAssumptions o θ ∧
                (∀ h ∈ Q, PassesHubSpec θ h) ∧
                (∀ idx : AngleTriple N, |θ idx - θ₀ idx| < ε) ∧
                (∀ d : ℕ, ¬ RealizableInDim d θ))) := by
  refine ⟨(ker_lengthDiffMap hN).1, (ker_lengthDiffMap hN).2, choose_R_identity hN,
    fun o s hso => explicitBasisHubs_spec hN o s hso,
    fun o θ hSF => singleFan_realizable_iff hN o hSF, ?_,
    fun o p₀ hp₀ Q => fixedFan_smooth_chart hN o p₀ hp₀ Q⟩
  -- Sufficiency iff testRank Q = R
  intro o Q
  let R := 2 * N.choose 3 + 1 - N.choose 2
  have hs_ex : ∃ s : Fin N, s ≠ o := by
    by_cases h0 : o = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by rw [h0]; simp [Fin.ext_iff]⟩
    · exact ⟨⟨0, by omega⟩, fun h => h0 h.symm⟩
  obtain ⟨s, hso⟩ := hs_ex
  obtain ⟨_, _, _, _, hdim_all⟩ := explicitBasisHubs_spec hN o s hso
  constructor
  · intro hsuff
    have hle : testRank Q ≤ R := by
      dsimp only [R]
      rw [← hdim_all]
      apply Submodule.finrank_mono
      apply Submodule.span_mono
      rintro _ ⟨h, _, rfl⟩; exact ⟨h, rfl⟩
    by_contra hne
    have hlt : testRank Q < R := lt_of_le_of_ne hle hne
    -- Construct a concrete noncollinear configuration p₀ on the parabola (i, i^2)!
    let p₀ : Fin N → ℝ × ℝ := fun i => ((i.1 : ℝ), ((i.1 : ℝ) ^ 2))
    have hp₀ : NoThreeCollinear p₀ := by
      intro i j k hij hik hjk
      have hdet : det2 (sub2 (p₀ j) (p₀ i)) (sub2 (p₀ k) (p₀ i)) =
          ((j.1 : ℝ) - (i.1 : ℝ)) * ((k.1 : ℝ) - (i.1 : ℝ)) * ((k.1 : ℝ) - (j.1 : ℝ)) := by
        unfold det2 sub2 p₀; ring
      rw [hdet]
      have h1 : (j.1 : ℝ) - (i.1 : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne (Fin.val_ne_of_ne hij.symm))
      have h2 : (k.1 : ℝ) - (i.1 : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne (Fin.val_ne_of_ne hik.symm))
      have h3 : (k.1 : ℝ) - (j.1 : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne (Fin.val_ne_of_ne hjk.symm))
      exact mul_ne_zero (mul_ne_zero h1 h2) h3
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpert⟩ :=
      fixedFan_smooth_chart hN o p₀ hp₀ Q
    obtain ⟨u, _, hSF, hQ, _, hnot_dim⟩ := hpert hlt 1 one_pos
    obtain ⟨p, hnc, htab⟩ := hsuff _ hSF hQ
    apply hnot_dim 2
    refine ⟨fun i => ![((p i).1), ((p i).2)], ?_⟩
    intro i j k hij hik hjk
    have hdet := hnc i j k hij hik hjk
    have hlag := lagrange_identity_2d (sub2 (p j) (p i)) (sub2 (p k) (p i))
    have hdot_eq : ∑ m : Fin 2, ((![(p j).1, (p j).2] m) - (![(p i).1, (p i).2] m)) *
        ((![(p k).1, (p k).2] m) - (![(p i).1, (p i).2] m)) =
        dot2 (sub2 (p j) (p i)) (sub2 (p k) (p i)) := by simp [Fin.sum_univ_two, dot2, sub2]
    have hnj_eq : ∑ m : Fin 2, ((![(p j).1, (p j).2] m) - (![(p i).1, (p i).2] m)) ^ 2 =
        normSq2 (sub2 (p j) (p i)) := by simp [Fin.sum_univ_two, normSq2, sub2]
    have hnk_eq : ∑ m : Fin 2, ((![(p k).1, (p k).2] m) - (![(p i).1, (p i).2] m)) ^ 2 =
        normSq2 (sub2 (p k) (p i)) := by simp [Fin.sum_univ_two, normSq2, sub2]
    dsimp only; rw [hdot_eq, hnj_eq, hnk_eq]
    refine ⟨by nlinarith [sq_pos_of_ne_zero hdet], ?_⟩
    rw [← htab, angleAt_realizedTable p hij hik hjk]; rfl
  · intro hrk θ hSF hQ
    rw [singleFan_realizable_iff hN o hSF, mem_range_lengthDiffMap_iff hN]
    have hspan_eq : Submodule.span ℝ (hubRow '' (Q : Set (HubSpec N))) =
        Submodule.span ℝ (Set.range (hubRow : HubSpec N → TriCoord N → ℝ)) := by
      apply Submodule.eq_of_le_of_finrank_eq
      · apply Submodule.span_mono; rintro _ ⟨h, _, rfl⟩; exact ⟨h, rfl⟩
      · exact hrk.trans hdim_all.symm
    intro h
    have hmem : hubRow h ∈ Submodule.span ℝ (hubRow '' (Q : Set (HubSpec N))) := by
      rw [hspan_eq]; exact Submodule.subset_span ⟨h, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨h', hh', rfl⟩
      rw [inner_hubRow_logSineDiffVec]
      exact hQ h' hh'
    · simp
    · intro x y _ _ hx hy; simp [add_mul, Finset.sum_add_distrib, hx, hy]
    · intro a x _ hx; simp [mul_assoc, ← Finset.mul_sum, hx]

end PlanarAngleRealizability
