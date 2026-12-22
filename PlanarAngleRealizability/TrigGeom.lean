module

public import PlanarAngleRealizability.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Planar Geometry, Trigonometry, Law of Sines/Cosines, and Smooth Angle Inverses

Foundational geometry library for `PlanarAngleRealizability`:
- combinatorial cardinality identities for `AngleTriple`, `EdgeIdx`, `TriIdx`, `QuadIdx`,
- 2D inner product, determinant, Lagrange identity, unit-vector angles, orthogonal maps,
- planar and arbitrary-dimension `ℝ^d` Law of Sines, SAS triangle reconstruction,
- explicit `C^∞` closed-form inverses for star and non-star triangle log-sine ratios.
-/

open scoped BigOperators

namespace PlanarAngleRealizability

/-! ### Basic `angleAt` and `AngleData` Lemmas -/

lemma angleAt_symm {N : ℕ} (θ : AngleData N) (i j k : Fin N) :
    angleAt θ i j k = angleAt θ i k j := by
  unfold angleAt
  by_cases h : i ≠ j ∧ i ≠ k ∧ j ≠ k
  · have h' : i ≠ k ∧ i ≠ j ∧ k ≠ j := ⟨h.2.1, h.1, h.2.2.symm⟩
    rw [dif_pos h, dif_pos h']
    by_cases hlt : j < k
    · have hnot : ¬ k < j := not_lt_of_gt hlt
      rw [dif_pos hlt, dif_neg hnot]
    · have hgt : k < j := lt_of_le_of_ne (not_lt.mp hlt) h.2.2.symm
      rw [dif_neg hlt, dif_pos hgt]
  · have h' : ¬ (i ≠ k ∧ i ≠ j ∧ k ≠ j) := by
      intro ⟨h1, h2, h3⟩; exact h ⟨h2, h1, h3.symm⟩
    rw [dif_neg h, dif_neg h']

lemma angleAt_eq_of_lt {N : ℕ} (θ : AngleData N) {i j k : Fin N}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j < k) :
    angleAt θ i j k = θ ⟨(i, j, k), hij, hik, hjk⟩ := by
  unfold angleAt
  rw [dif_pos ⟨hij, hik, ne_of_lt hjk⟩, dif_pos hjk]

lemma angleAt_eq_of_gt {N : ℕ} (θ : AngleData N) {i j k : Fin N}
    (hij : i ≠ j) (hik : i ≠ k) (hkj : k < j) :
    angleAt θ i j k = θ ⟨(i, k, j), hik, hij, hkj⟩ := by
  rw [angleAt_symm, angleAt_eq_of_lt θ hik hij hkj]

lemma angleAt_self_left {N : ℕ} (θ : AngleData N) (i k : Fin N) :
    angleAt θ i i k = 0 := by
  unfold angleAt; simp

lemma angleAt_self_right {N : ℕ} (θ : AngleData N) (i j : Fin N) :
    angleAt θ i j i = 0 := by
  unfold angleAt; simp

lemma angleAt_self_pair {N : ℕ} (θ : AngleData N) (i j : Fin N) :
    angleAt θ i j j = 0 := by
  unfold angleAt; simp

lemma angleAt_zero {N : ℕ} (i j k : Fin N) :
    angleAt (0 : AngleData N) i j k = 0 := by
  unfold angleAt; split_ifs <;> rfl

lemma angleAt_add {N : ℕ} (θ₁ θ₂ : AngleData N) (i j k : Fin N) :
    angleAt (θ₁ + θ₂) i j k = angleAt θ₁ i j k + angleAt θ₂ i j k := by
  unfold angleAt; split_ifs <;> simp

lemma angleAt_sub {N : ℕ} (θ₁ θ₂ : AngleData N) (i j k : Fin N) :
    angleAt (θ₁ - θ₂) i j k = angleAt θ₁ i j k - angleAt θ₂ i j k := by
  unfold angleAt; split_ifs <;> simp

lemma angleAt_smul {N : ℕ} (c : ℝ) (θ : AngleData N) (i j k : Fin N) :
    angleAt (c • θ) i j k = c * angleAt θ i j k := by
  unfold angleAt; split_ifs <;> simp

lemma IsValidAngleData.pos {N : ℕ} {θ : AngleData N} (hθ : IsValidAngleData θ)
    {i j k : Fin N} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    0 < angleAt θ i j k := by
  unfold angleAt
  rw [dif_pos ⟨hij, hik, hjk⟩]
  split_ifs
  · exact (hθ _).1
  · exact (hθ _).1

lemma IsValidAngleData.lt_pi {N : ℕ} {θ : AngleData N} (hθ : IsValidAngleData θ)
    {i j k : Fin N} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    angleAt θ i j k < Real.pi := by
  unfold angleAt
  rw [dif_pos ⟨hij, hik, hjk⟩]
  split_ifs
  · exact (hθ _).2
  · exact (hθ _).2

lemma IsValidAngleData.sin_pos {N : ℕ} {θ : AngleData N} (hθ : IsValidAngleData θ)
    {i j k : Fin N} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    0 < Real.sin (angleAt θ i j k) :=
  Real.sin_pos_of_pos_of_lt_pi (hθ.pos hij hik hjk) (hθ.lt_pi hij hik hjk)

/-! ### Combinatorial Cardinalities -/

lemma card_strict_pairs (n : ℕ) :
    Fintype.card {p : Fin n × Fin n // p.1 < p.2} = n.choose 2 := by
  let f : {p : Fin n × Fin n // p.1 < p.2} → {s : Finset (Fin n) // s.card = 2} :=
    fun p => ⟨{p.1.1, p.1.2}, Finset.card_pair (ne_of_lt p.2)⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro ⟨⟨a, b⟩, hab⟩ ⟨⟨c, d⟩, hcd⟩ h
      have hs : ({a, b} : Finset (Fin n)) = {c, d} := congrArg Subtype.val h
      have ha : a ∈ ({c, d} : Finset (Fin n)) := hs ▸ Finset.mem_insert_self a {b}
      have hb : b ∈ ({c, d} : Finset (Fin n)) := hs ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd hab (lt_irrefl _)
      · rfl
      · exact absurd (lt_trans hab hcd) (lt_irrefl _)
      · exact absurd hab (lt_irrefl _)
    · intro ⟨s, hs⟩
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs
      rcases lt_or_gt_of_ne hab with h | h
      · exact ⟨⟨(a, b), h⟩, Subtype.ext rfl⟩
      · refine ⟨⟨(b, a), h⟩, Subtype.ext ?_⟩
        exact Finset.pair_comm b a
  rw [Fintype.card_of_bijective hbij]
  have hpow : Fintype.card {s : Finset (Fin n) // s.card = 2} =
      (Finset.powersetCard 2 (Finset.univ : Finset (Fin n))).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun ⟨s, hs⟩ => ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hs⟩⟩
        invFun := fun ⟨s, hs⟩ => ⟨s, (Finset.mem_powersetCard.mp hs).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

lemma card_strict_triples (n : ℕ) :
    Fintype.card {t : Fin n × Fin n × Fin n // t.1 < t.2.1 ∧ t.2.1 < t.2.2} = n.choose 3 := by
  let f : {t : Fin n × Fin n × Fin n // t.1 < t.2.1 ∧ t.2.1 < t.2.2} →
      {s : Finset (Fin n) // s.card = 3} :=
    fun t =>
      ⟨{t.1.1, t.1.2.1, t.1.2.2}, by
        rw [Finset.card_insert_of_notMem, Finset.card_pair (ne_of_lt t.2.2)]
        simp [ne_of_lt t.2.1, ne_of_lt (lt_trans t.2.1 t.2.2)]⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro ⟨⟨a, b, c⟩, hab, hbc⟩ ⟨⟨d, e, g⟩, hde, heg⟩ h
      have hs : ({a, b, c} : Finset (Fin n)) = {d, e, g} := congrArg Subtype.val h
      have hmin1 : ({a, b, c} : Finset (Fin n)).min' (by simp) = a := by
        apply le_antisymm
        · exact Finset.min'_le _ _ (by simp)
        · apply Finset.le_min'; intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact le_rfl
          · exact le_of_lt hab
          · exact le_of_lt (lt_trans hab hbc)
      have hmin2 : ({d, e, g} : Finset (Fin n)).min' (by simp) = d := by
        apply le_antisymm
        · exact Finset.min'_le _ _ (by simp)
        · apply Finset.le_min'; intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact le_rfl
          · exact le_of_lt hde
          · exact le_of_lt (lt_trans hde heg)
      have had : a = d := by rw [← hmin1, ← hmin2]; congr 1
      subst had
      have hmax1 : ({a, b, c} : Finset (Fin n)).max' (by simp) = c := by
        apply le_antisymm
        · apply Finset.max'_le; intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact le_of_lt (lt_trans hab hbc)
          · exact le_of_lt hbc
          · exact le_rfl
        · exact Finset.le_max' _ _ (by simp)
      have hmax2 : ({a, e, g} : Finset (Fin n)).max' (by simp) = g := by
        apply le_antisymm
        · apply Finset.max'_le; intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact le_of_lt (lt_trans hde heg)
          · exact le_of_lt heg
          · exact le_rfl
        · exact Finset.le_max' _ _ (by simp)
      have hcg : c = g := by rw [← hmax1, ← hmax2]; congr 1
      subst hcg
      have hb : b ∈ ({a, e, c} : Finset (Fin n)) := hs ▸ (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl
      · exact absurd hab (lt_irrefl _)
      · rfl
      · exact absurd hbc (lt_irrefl _)
    · intro ⟨s, hs⟩
      obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hs
      have hsort : ∃ a b c : Fin n, a < b ∧ b < c ∧ ({a, b, c} : Finset (Fin n)) = {x, y, z} := by
        rcases lt_or_gt_of_ne hxy with h1 | h1 <;>
        rcases lt_or_gt_of_ne hxz with h2 | h2 <;>
        rcases lt_or_gt_of_ne hyz with h3 | h3
        · exact ⟨x, y, z, h1, h3, rfl⟩
        · exact ⟨x, z, y, h2, h3, by ext w; simp [or_comm, or_left_comm]⟩
        · exact absurd (lt_trans h1 h3) (not_lt_of_gt h2)
        · exact ⟨z, x, y, h2, h1, by ext w; simp [or_comm, or_left_comm]⟩
        · exact ⟨y, x, z, h1, h2, by ext w; simp [or_comm, or_left_comm]⟩
        · exact absurd (lt_trans h3 h1) (not_lt_of_gt h2)
        · exact ⟨y, z, x, h3, h2, by ext w; simp [or_comm, or_left_comm]⟩
        · exact ⟨z, y, x, h3, h1, by ext w; simp [or_comm, or_left_comm]⟩
      obtain ⟨a, b, c, hab, hbc, heq⟩ := hsort
      exact ⟨⟨(a, b, c), hab, hbc⟩, Subtype.ext heq⟩
  rw [Fintype.card_of_bijective hbij]
  have hpow : Fintype.card {s : Finset (Fin n) // s.card = 3} =
      (Finset.powersetCard 3 (Finset.univ : Finset (Fin n))).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun ⟨s, hs⟩ => ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hs⟩⟩
        invFun := fun ⟨s, hs⟩ => ⟨s, (Finset.mem_powersetCard.mp hs).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

lemma card_strict_quads (n : ℕ) :
    Fintype.card (QuadIdx n) = n.choose 4 := by
  let f : {s : Finset (Fin n) // s.card = 4} → QuadIdx n := fun ⟨s, hs⟩ =>
    let e := s.orderEmbOfFin hs
    ⟨(e 0, e 1, e 2, e 3),
      e.strictMono (by decide), e.strictMono (by decide), e.strictMono (by decide)⟩
  let g : QuadIdx n → {s : Finset (Fin n) // s.card = 4} := fun q =>
    ⟨{q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2}, by
      have h12 : q.1.1 ≠ q.1.2.1 := ne_of_lt q.2.1
      have h13 : q.1.1 ≠ q.1.2.2.1 := ne_of_lt (lt_trans q.2.1 q.2.2.1)
      have h14 : q.1.1 ≠ q.1.2.2.2 := ne_of_lt (lt_trans (lt_trans q.2.1 q.2.2.1) q.2.2.2)
      have h23 : q.1.2.1 ≠ q.1.2.2.1 := ne_of_lt q.2.2.1
      have h24 : q.1.2.1 ≠ q.1.2.2.2 := ne_of_lt (lt_trans q.2.2.1 q.2.2.2)
      have h34 : q.1.2.2.1 ≠ q.1.2.2.2 := ne_of_lt q.2.2.2
      rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
          Finset.card_insert_of_notMem (by simp [h23, h24]),
          Finset.card_pair h34]⟩
  have hfg : Function.LeftInverse g f := by
    intro ⟨s, hs⟩
    apply Subtype.ext
    ext x
    simp only [f, g, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl) <;> exact Finset.orderEmbOfFin_mem s hs _
    · intro hx
      have hmem : x ∈ Set.range (s.orderEmbOfFin hs) := by
        rw [Finset.range_orderEmbOfFin]; exact hx
      obtain ⟨k, hk⟩ := hmem
      fin_cases k <;> simp [hk.symm]
  have hgf : Function.RightInverse g f := by
    intro ⟨⟨a, b, c, d⟩, hab, hbc, hcd⟩
    apply Subtype.ext
    set s : Finset (Fin n) := {a, b, c, d}
    have hs : s.card = 4 := (g ⟨(a, b, c, d), hab, hbc, hcd⟩).2
    let e := s.orderEmbOfFin hs
    let m : Fin 4 → Fin n := ![a, b, c, d]
    have hm_strict : StrictMono m := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [m] at hij ⊢ <;>
        first | exact hab | exact hbc | exact hcd | exact lt_trans hab hbc |
          exact lt_trans hbc hcd | exact lt_trans (lt_trans hab hbc) hcd
    have hm_range : Set.range m = (s : Set (Fin n)) := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp [m, s]
      · intro hx
        simp only [s, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
    have heq : ⇑e = m :=
      (StrictMono.range_inj_of_wellFoundedLT e.strictMono hm_strict).mp
        (by rw [Finset.range_orderEmbOfFin, hm_range])
    change (e 0, e 1, e 2, e 3) = (a, b, c, d)
    rw [heq]; rfl
  have hcard1 : Fintype.card (QuadIdx n) = Fintype.card {s : Finset (Fin n) // s.card = 4} :=
    Fintype.card_congr ⟨g, f, hgf, hfg⟩
  rw [hcard1]
  have hpow : Fintype.card {s : Finset (Fin n) // s.card = 4} =
      (Finset.powersetCard 4 (Finset.univ : Finset (Fin n))).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun ⟨s, hs⟩ => ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hs⟩⟩
        invFun := fun ⟨s, hs⟩ => ⟨s, (Finset.mem_powersetCard.mp hs).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

lemma card_edgeIdx (n : ℕ) : Fintype.card (EdgeIdx n) = n.choose 2 :=
  card_strict_pairs n

lemma card_triIdx (n : ℕ) : Fintype.card (TriIdx n) = n.choose 3 :=
  card_strict_triples n

/-- Order-preserving equivalence between `{j : Fin N // j ≠ i}` and `Fin (N - 1)`. -/
def neEquivFinPred {N : ℕ} (i : Fin N) : {j : Fin N // j ≠ i} ≃o Fin (N - 1) := by
  have hcard : Fintype.card {j : Fin N // j ≠ i} = N - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  exact (Fintype.orderIsoFinOfCardEq _ hcard).symm

lemma card_angleTriple (N : ℕ) :
    Fintype.card (AngleTriple N) = N * (N - 1).choose 2 := by
  have h1 : Fintype.card (AngleTriple N) =
      Fintype.card ((i : Fin N) × {p : {j : Fin N // j ≠ i} × {j : Fin N // j ≠ i} // p.1 < p.2}) := by
    refine Fintype.card_congr ?_
    exact
      { toFun := fun t => ⟨t.1.1, ⟨(⟨t.1.2.1, t.2.1.symm⟩, ⟨t.1.2.2, t.2.2.1.symm⟩), t.2.2.2⟩⟩
        invFun := fun s => ⟨(s.1, s.2.1.1.1, s.2.1.2.1), s.2.1.1.2.symm, s.2.1.2.2.symm, s.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [h1, Fintype.card_sigma]
  have hfiber : ∀ i : Fin N,
      Fintype.card {p : {j : Fin N // j ≠ i} × {j : Fin N // j ≠ i} // p.1 < p.2} =
      (N - 1).choose 2 := by
    intro i
    let e := neEquivFinPred i
    rw [← card_strict_pairs (N - 1)]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun p => ⟨(e p.1.1, e p.1.2), e.strictMono p.2⟩
        invFun := fun p => ⟨(e.symm p.1.1, e.symm p.1.2), e.symm.strictMono p.2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => by simp
        right_inv := fun ⟨⟨_, _⟩, _⟩ => by simp }
  simp [hfiber]

lemma card_wEdge {N : ℕ} (o : Fin N) :
    Fintype.card (WEdge o) = (N - 1).choose 2 := by
  let e := neEquivFinPred o
  rw [← card_strict_pairs (N - 1)]
  refine Fintype.card_congr ?_
  exact
    { toFun := fun p => ⟨(e ⟨p.1.1, p.2.1⟩, e ⟨p.1.2, p.2.2.1⟩), e.strictMono p.2.2.2⟩
      invFun := fun p =>
        ⟨((e.symm p.1.1).1, (e.symm p.1.2).1),
          (e.symm p.1.1).2, (e.symm p.1.2).2, e.symm.strictMono p.2⟩
      left_inv := fun ⟨⟨_, _⟩, _, _, _⟩ => by simp
      right_inv := fun ⟨⟨_, _⟩, _⟩ => by simp }

lemma card_wTri {N : ℕ} (o : Fin N) :
    Fintype.card (WTri o) = (N - 1).choose 3 := by
  let e := neEquivFinPred o
  rw [← card_strict_triples (N - 1)]
  refine Fintype.card_congr ?_
  exact
    { toFun := fun t =>
        ⟨(e ⟨t.1.1, t.2.1⟩, e ⟨t.1.2.1, t.2.2.1⟩, e ⟨t.1.2.2, t.2.2.2.1⟩),
          e.strictMono t.2.2.2.2.1, e.strictMono t.2.2.2.2.2⟩
      invFun := fun t =>
        ⟨((e.symm t.1.1).1, (e.symm t.1.2.1).1, (e.symm t.1.2.2).1),
          (e.symm t.1.1).2, (e.symm t.1.2.1).2, (e.symm t.1.2.2).2,
          e.symm.strictMono t.2.1, e.symm.strictMono t.2.2⟩
      left_inv := fun ⟨⟨_, _, _⟩, _, _, _, _, _⟩ => by simp
      right_inv := fun ⟨⟨_, _, _⟩, _, _⟩ => by simp }

/-! ### 2D Vector Geometry and Angle Identities -/

lemma dot2_comm (u v : ℝ × ℝ) : dot2 u v = dot2 v u := by
  unfold dot2; ring

lemma det2_anticomm (u v : ℝ × ℝ) : det2 u v = -det2 v u := by
  unfold det2; ring

lemma det2_self (u : ℝ × ℝ) : det2 u u = 0 := by
  unfold det2; ring

lemma normSq2_nonneg (u : ℝ × ℝ) : 0 ≤ normSq2 u := by
  unfold normSq2; positivity

lemma normSq2_eq_zero_iff (u : ℝ × ℝ) : normSq2 u = 0 ↔ u = (0, 0) := by
  unfold normSq2
  constructor
  · intro h
    have h1 : u.1 ^ 2 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
    have h2 : u.2 ^ 2 = 0 := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
    exact Prod.ext (sq_eq_zero_iff.mp h1) (sq_eq_zero_iff.mp h2)
  · intro h; rw [h]; norm_num

lemma normSq2_pos_of_ne_zero {u : ℝ × ℝ} (hu : u ≠ (0, 0)) : 0 < normSq2 u :=
  lt_of_le_of_ne (normSq2_nonneg u) (Ne.symm (mt (normSq2_eq_zero_iff u).mp hu))

lemma norm2_sq (u : ℝ × ℝ) : norm2 u ^ 2 = normSq2 u :=
  Real.sq_sqrt (normSq2_nonneg u)

lemma norm2_pos_of_ne_zero {u : ℝ × ℝ} (hu : u ≠ (0, 0)) : 0 < norm2 u :=
  Real.sqrt_pos.mpr (normSq2_pos_of_ne_zero hu)

lemma lagrange_identity_2d (u v : ℝ × ℝ) :
    dot2 u v ^ 2 + det2 u v ^ 2 = normSq2 u * normSq2 v := by
  unfold dot2 det2 normSq2; ring

lemma ne_zero_of_det2_ne_zero_left {u v : ℝ × ℝ} (h : det2 u v ≠ 0) : u ≠ (0, 0) := by
  intro hu; rw [hu] at h; simp [det2] at h

lemma ne_zero_of_det2_ne_zero_right {u v : ℝ × ℝ} (h : det2 u v ≠ 0) : v ≠ (0, 0) := by
  intro hv; rw [hv] at h; simp [det2] at h

lemma sub2_eq_zero_iff (a b : ℝ × ℝ) : sub2 a b = (0, 0) ↔ a = b := by
  unfold sub2
  constructor
  · intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    dsimp only at h1 h2
    exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)
  · intro h; rw [h]; simp

lemma sub2_neg (a b : ℝ × ℝ) : sub2 a b = (-(sub2 b a).1, -(sub2 b a).2) := by
  unfold sub2; ext <;> ring

lemma det2_triangle_cyclic (a b c : ℝ × ℝ) :
    det2 (sub2 b a) (sub2 c a) = det2 (sub2 c b) (sub2 a b) := by
  unfold det2 sub2; ring

lemma det2_triangle_swap (a b c : ℝ × ℝ) :
    det2 (sub2 b a) (sub2 c a) = -det2 (sub2 c a) (sub2 b a) := by
  unfold det2 sub2; ring

lemma normSq2_sub2_comm (a b : ℝ × ℝ) : normSq2 (sub2 a b) = normSq2 (sub2 b a) := by
  unfold normSq2 sub2; ring

lemma norm2_sub2_comm (a b : ℝ × ℝ) : norm2 (sub2 a b) = norm2 (sub2 b a) := by
  unfold norm2; rw [normSq2_sub2_comm]

/-- Unit vector in `ℝ²` at polar angle `φ`. -/
noncomputable def uVec (φ : ℝ) : ℝ × ℝ :=
  (Real.cos φ, Real.sin φ)

lemma normSq2_uVec (φ : ℝ) : normSq2 (uVec φ) = 1 := by
  unfold normSq2 uVec; exact Real.cos_sq_add_sin_sq φ

lemma dot2_uVec (α β : ℝ) : dot2 (uVec α) (uVec β) = Real.cos (β - α) := by
  unfold dot2 uVec
  rw [Real.cos_sub]
  ring

lemma det2_uVec (α β : ℝ) : det2 (uVec α) (uVec β) = Real.sin (β - α) := by
  unfold det2 uVec
  rw [Real.sin_sub]
  ring

/-- Every planar unit vector has a polar angle `φ ∈ (-π, π]`. -/
lemma exists_uVec_of_normSq2_eq_one {u : ℝ × ℝ} (hu : normSq2 u = 1) :
    ∃ φ : ℝ, uVec φ = u := by
  have hu1_le : |u.1| ≤ 1 := by
    rw [abs_le]
    have hsq : u.1 ^ 2 ≤ 1 := by unfold normSq2 at hu; nlinarith [sq_nonneg u.2]
    constructor <;> nlinarith
  have hsin_eq : Real.sin (Real.arccos u.1) = |u.2| := by
    rw [Real.sin_arccos]
    have h1 : 1 - u.1 ^ 2 = u.2 ^ 2 := by unfold normSq2 at hu; linarith
    rw [h1, Real.sqrt_sq_eq_abs]
  by_cases h2 : 0 ≤ u.2
  · refine ⟨Real.arccos u.1, ?_⟩
    unfold uVec
    ext
    · exact Real.cos_arccos (abs_le.mp hu1_le).1 (abs_le.mp hu1_le).2
    · rw [hsin_eq, abs_of_nonneg h2]
  · refine ⟨-Real.arccos u.1, ?_⟩
    unfold uVec
    ext
    · rw [Real.cos_neg]
      exact Real.cos_arccos (abs_le.mp hu1_le).1 (abs_le.mp hu1_le).2
    · rw [Real.sin_neg, hsin_eq, abs_of_neg (lt_of_not_ge h2), neg_neg]

lemma uVec_eq_iff (α β : ℝ) : uVec α = uVec β ↔ ∃ k : ℤ, β - α = 2 * Real.pi * k := by
  constructor
  · intro h
    have hc : Real.cos (β - α) = 1 := by
      rw [← dot2_uVec, h]
      have hd : dot2 (uVec β) (uVec β) = normSq2 (uVec β) := by unfold dot2 normSq2; ring
      rw [hd]
      exact normSq2_uVec β
    obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.mp (hc.trans Real.cos_zero.symm)
    · exact ⟨-k, by push_cast; linarith⟩
    · exact ⟨k, by linarith⟩
  · rintro ⟨k, hk⟩
    have hβ : β = α + k * (2 * Real.pi) := by linarith
    unfold uVec
    rw [hβ, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- Normalize a nonzero planar vector to unit length. -/
noncomputable def unit2 (u : ℝ × ℝ) : ℝ × ℝ :=
  (u.1 / norm2 u, u.2 / norm2 u)

lemma normSq2_unit2 {u : ℝ × ℝ} (hu : u ≠ (0, 0)) : normSq2 (unit2 u) = 1 := by
  have hn : 0 < norm2 u := norm2_pos_of_ne_zero hu
  have hsq : norm2 u ^ 2 = normSq2 u := norm2_sq u
  unfold normSq2 unit2 at *
  field_simp [ne_of_gt hn]
  linarith

lemma dot2_unit2 (u v : ℝ × ℝ) :
    dot2 (unit2 u) (unit2 v) = dot2 u v / (norm2 u * norm2 v) := by
  unfold dot2 unit2; ring

lemma det2_unit2 (u v : ℝ × ℝ) :
    det2 (unit2 u) (unit2 v) = det2 u v / (norm2 u * norm2 v) := by
  unfold det2 unit2; ring

lemma cos_ratio_bounds {u v : ℝ × ℝ} (hdet : det2 u v ≠ 0) :
    -1 < dot2 u v / (norm2 u * norm2 v) ∧ dot2 u v / (norm2 u * norm2 v) < 1 := by
  have hu := ne_zero_of_det2_ne_zero_left hdet
  have hv := ne_zero_of_det2_ne_zero_right hdet
  have hnu := norm2_pos_of_ne_zero hu
  have hnv := norm2_pos_of_ne_zero hv
  have hlag := lagrange_identity_2d u v
  have hsq_pos : 0 < det2 u v ^ 2 := sq_pos_of_ne_zero hdet
  have hlt : dot2 u v ^ 2 < (norm2 u * norm2 v) ^ 2 := by
    rw [mul_pow, norm2_sq, norm2_sq]; linarith
  have hdiv : (dot2 u v / (norm2 u * norm2 v)) ^ 2 < 1 := by
    rw [div_pow, div_lt_one (sq_pos_of_pos (mul_pos hnu hnv))]
    exact hlt
  constructor <;> nlinarith

lemma realizedAngle_pos_and_lt_pi {N : ℕ} {p : Fin N → ℝ × ℝ} {i j k : Fin N}
    (hdet : det2 (sub2 (p j) (p i)) (sub2 (p k) (p i)) ≠ 0) :
    0 < realizedAngle p i j k ∧ realizedAngle p i j k < Real.pi := by
  have hb := cos_ratio_bounds hdet
  unfold realizedAngle
  constructor
  · exact Real.arccos_pos.mpr hb.2
  · exact Real.arccos_lt_pi.mpr hb.1

lemma realizedAngle_symm {N : ℕ} (p : Fin N → ℝ × ℝ) (i j k : Fin N) :
    realizedAngle p i j k = realizedAngle p i k j := by
  unfold realizedAngle
  rw [dot2_comm, mul_comm (norm2 (sub2 (p j) (p i)))]

lemma cos_realizedAngle {N : ℕ} {p : Fin N → ℝ × ℝ} {i j k : Fin N}
    (hdet : det2 (sub2 (p j) (p i)) (sub2 (p k) (p i)) ≠ 0) :
    Real.cos (realizedAngle p i j k) =
      dot2 (sub2 (p j) (p i)) (sub2 (p k) (p i)) /
        (norm2 (sub2 (p j) (p i)) * norm2 (sub2 (p k) (p i))) := by
  have hb := cos_ratio_bounds hdet
  exact Real.cos_arccos (le_of_lt hb.1) (le_of_lt hb.2)

lemma sin_realizedAngle {N : ℕ} {p : Fin N → ℝ × ℝ} {i j k : Fin N}
    (hdet : det2 (sub2 (p j) (p i)) (sub2 (p k) (p i)) ≠ 0) :
    Real.sin (realizedAngle p i j k) =
      |det2 (sub2 (p j) (p i)) (sub2 (p k) (p i))| /
        (norm2 (sub2 (p j) (p i)) * norm2 (sub2 (p k) (p i))) := by
  have hu := ne_zero_of_det2_ne_zero_left hdet
  have hv := ne_zero_of_det2_ne_zero_right hdet
  have hnu := norm2_pos_of_ne_zero hu
  have hnv := norm2_pos_of_ne_zero hv
  have hden : 0 < norm2 (sub2 (p j) (p i)) * norm2 (sub2 (p k) (p i)) := mul_pos hnu hnv
  unfold realizedAngle
  rw [Real.sin_arccos]
  have hlag := lagrange_identity_2d (sub2 (p j) (p i)) (sub2 (p k) (p i))
  have hsq : 1 - (dot2 (sub2 (p j) (p i)) (sub2 (p k) (p i)) /
      (norm2 (sub2 (p j) (p i)) * norm2 (sub2 (p k) (p i)))) ^ 2 =
      (det2 (sub2 (p j) (p i)) (sub2 (p k) (p i)) /
        (norm2 (sub2 (p j) (p i)) * norm2 (sub2 (p k) (p i)))) ^ 2 := by
    rw [div_pow, div_pow, one_sub_div (ne_of_gt (sq_pos_of_pos hden))]
    congr 1
    rw [mul_pow, norm2_sq, norm2_sq]
    linarith
  rw [hsq, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hden]

lemma realizedTable_valid {N : ℕ} {p : Fin N → ℝ × ℝ} (hp : NoThreeCollinear p) :
    IsValidAngleData (realizedTable p) := by
  intro t
  exact realizedAngle_pos_and_lt_pi (hp t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2.1 (ne_of_lt t.2.2.2))

lemma angleAt_realizedTable {N : ℕ} (p : Fin N → ℝ × ℝ) {i j k : Fin N}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    angleAt (realizedTable p) i j k = realizedAngle p i j k := by
  unfold angleAt realizedTable
  rw [dif_pos ⟨hij, hik, hjk⟩]
  split_ifs
  · rfl
  · exact realizedAngle_symm p i k j

/-- Signed turn between two unit vectors `uVec α` and `uVec β` with `det2 ≠ 0`. -/
lemma polar_diff_of_det2_ne_zero {α β : ℝ} (hdet : det2 (uVec α) (uVec β) ≠ 0) :
    let s : ℝ := if 0 < det2 (uVec α) (uVec β) then 1 else -1
    ∃ k : ℤ, β - α = s * Real.arccos (dot2 (uVec α) (uVec β)) + 2 * Real.pi * k := by
  intro s
  have hnu : norm2 (uVec α) = 1 := by unfold norm2; rw [normSq2_uVec, Real.sqrt_one]
  have hnv : norm2 (uVec β) = 1 := by unfold norm2; rw [normSq2_uVec, Real.sqrt_one]
  have hb := cos_ratio_bounds hdet
  rw [hnu, hnv, mul_one, div_one] at hb
  have hcos_eq : Real.cos (β - α) = Real.cos (s * Real.arccos (dot2 (uVec α) (uVec β))) := by
    rw [← dot2_uVec]
    have hs : s = 1 ∨ s = -1 := by dsimp only [s]; split_ifs <;> simp
    rcases hs with hs1 | hs2
    · rw [hs1, one_mul, Real.cos_arccos (le_of_lt hb.1) (le_of_lt hb.2)]
    · rw [hs2, neg_one_mul, Real.cos_neg, Real.cos_arccos (le_of_lt hb.1) (le_of_lt hb.2)]
  have hsin_eq : Real.sin (β - α) = Real.sin (s * Real.arccos (dot2 (uVec α) (uVec β))) := by
    rw [← det2_uVec]
    have hlag := lagrange_identity_2d (uVec α) (uVec β)
    rw [normSq2_uVec, normSq2_uVec, mul_one] at hlag
    have hsabs : Real.sin (Real.arccos (dot2 (uVec α) (uVec β))) = |det2 (uVec α) (uVec β)| := by
      rw [Real.sin_arccos]
      have h1 : 1 - dot2 (uVec α) (uVec β) ^ 2 = det2 (uVec α) (uVec β) ^ 2 := by linarith
      rw [h1, Real.sqrt_sq_eq_abs]
    dsimp only [s]
    split_ifs with hpos
    · rw [one_mul, hsabs, abs_of_pos hpos]
    · have hneg : det2 (uVec α) (uVec β) < 0 := lt_of_le_of_ne (not_lt.mp hpos) hdet
      rw [neg_one_mul, Real.sin_neg, hsabs, abs_of_neg hneg, neg_neg]
  have hu : uVec (s * Real.arccos (dot2 (uVec α) (uVec β))) = uVec (β - α) := by
    unfold uVec; ext <;> [exact hcos_eq.symm; exact hsin_eq.symm]
  obtain ⟨k, hk⟩ := (uVec_eq_iff _ _).mp hu
  exact ⟨k, by linarith⟩

/-- Planar Law of Sines for any noncollinear triangle `(p_i, p_j, p_k)`. -/
lemma planar_law_of_sines {N : ℕ} {p : Fin N → ℝ × ℝ} {i j k : Fin N}
    (hdet : det2 (sub2 (p j) (p i)) (sub2 (p k) (p i)) ≠ 0) :
    norm2 (sub2 (p j) (p k)) / Real.sin (realizedAngle p i j k) =
      norm2 (sub2 (p i) (p k)) / Real.sin (realizedAngle p j i k) := by
  have hdet' : det2 (sub2 (p i) (p j)) (sub2 (p k) (p j)) ≠ 0 := by
    have h1 : det2 (sub2 (p i) (p j)) (sub2 (p k) (p j)) = -det2 (sub2 (p j) (p i)) (sub2 (p k) (p i)) := by
      unfold det2 sub2; ring
    rw [h1]; exact neg_ne_zero.mpr hdet
  have hsin_i := sin_realizedAngle hdet
  have hsin_j := sin_realizedAngle hdet'
  have habs : |det2 (sub2 (p i) (p j)) (sub2 (p k) (p j))| =
      |det2 (sub2 (p j) (p i)) (sub2 (p k) (p i))| := by
    have h1 : det2 (sub2 (p i) (p j)) (sub2 (p k) (p j)) = -det2 (sub2 (p j) (p i)) (sub2 (p k) (p i)) := by
      unfold det2 sub2; ring
    rw [h1, abs_neg]
  have harea : 0 < |det2 (sub2 (p j) (p i)) (sub2 (p k) (p i))| := abs_pos.mpr hdet
  rw [hsin_i, hsin_j, habs, norm2_sub2_comm (p j) (p i), norm2_sub2_comm (p j) (p k),
      norm2_sub2_comm (p i) (p k)]
  field_simp [ne_of_gt harea]

/-- Law of Sines in arbitrary Euclidean dimension `ℝ^d`: any `d`-dimensional realization
of `θ` satisfies `lengthDiffMap N x = logSineDiffVec θ` with `x e = log ‖p e.2 - p e.1‖`. -/
lemma realizableInDim_implies_length_consistent {N d : ℕ} {θ : AngleData N}
    (hθ : IsValidAngleData θ) (hreal : RealizableInDim d θ) :
    ∃ x : EdgeIdx N → ℝ, lengthDiffMap N x = logSineDiffVec θ := by
  obtain ⟨p, hp⟩ := hreal
  let distSq : Fin N → Fin N → ℝ := fun a b => ∑ m : Fin d, (p b m - p a m) ^ 2
  have hdistSq_symm : ∀ a b, distSq a b = distSq b a := by
    intro a b; apply Finset.sum_congr rfl; intro m _; ring
  -- Law of sines for any distinct triple a, b, c
  have hlaw : ∀ a b c : Fin N, a ≠ b → a ≠ c → b ≠ c →
      Real.sqrt (distSq b c) / Real.sin (angleAt θ a b c) =
        Real.sqrt (distSq a c) / Real.sin (angleAt θ b a c) := by
    intro a b c hab hac hbc
    have ha := hp a b c hab hac hbc
    have hb := hp b a c hab.symm hbc hac
    have ha_dot_sq : (∑ m : Fin d, (p b m - p a m) * (p c m - p a m)) ^ 2 <
        distSq a b * distSq a c := ha.1
    have hb_dot_sq : (∑ m : Fin d, (p a m - p b m) * (p c m - p b m)) ^ 2 <
        distSq b a * distSq b c := hb.1
    have hda_pos : 0 < distSq a b := by
      have hnn1 : 0 ≤ distSq a b := Finset.sum_nonneg (fun m _ => sq_nonneg _)
      have hnn2 : 0 ≤ distSq a c := Finset.sum_nonneg (fun m _ => sq_nonneg _)
      by_contra hle
      have hz : distSq a b = 0 := le_antisymm (not_lt.mp hle) hnn1
      rw [hz, zero_mul] at ha_dot_sq
      nlinarith [sq_nonneg (∑ m : Fin d, (p b m - p a m) * (p c m - p a m))]
    have hdc_pos : 0 < distSq a c := by
      have hnn1 : 0 ≤ distSq a b := Finset.sum_nonneg (fun m _ => sq_nonneg _)
      have hnn2 : 0 ≤ distSq a c := Finset.sum_nonneg (fun m _ => sq_nonneg _)
      by_contra hle
      have hz : distSq a c = 0 := le_antisymm (not_lt.mp hle) hnn2
      rw [hz, mul_zero] at ha_dot_sq
      nlinarith [sq_nonneg (∑ m : Fin d, (p b m - p a m) * (p c m - p a m))]
    have hdbc_pos : 0 < distSq b c := by
      have hnn1 : 0 ≤ distSq b a := Finset.sum_nonneg (fun m _ => sq_nonneg _)
      have hnn2 : 0 ≤ distSq b c := Finset.sum_nonneg (fun m _ => sq_nonneg _)
      by_contra hle
      have hz : distSq b c = 0 := le_antisymm (not_lt.mp hle) hnn2
      rw [hz, mul_zero] at hb_dot_sq
      nlinarith [sq_nonneg (∑ m : Fin d, (p a m - p b m) * (p c m - p b m))]
    -- Cosine law algebraic identity: 2 * dot(b-a, c-a) = distSq a b + distSq a c - distSq b c
    have hcos_a : 2 * (∑ m : Fin d, (p b m - p a m) * (p c m - p a m)) =
        distSq a b + distSq a c - distSq b c := by
      simp only [distSq, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro m _; ring
    have hcos_b : 2 * (∑ m : Fin d, (p a m - p b m) * (p c m - p b m)) =
        distSq a b + distSq b c - distSq a c := by
      simp only [distSq, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro m _; ring
    -- Compute sin^2(angleAt θ a b c) * 4 * distSq a b * distSq a c = Heron
    have hsin_sq_a : Real.sin (angleAt θ a b c) ^ 2 =
        1 - (∑ m : Fin d, (p b m - p a m) * (p c m - p a m)) ^ 2 / (distSq a b * distSq a c) := by
      rw [← ha.2, Real.sin_arccos, Real.sq_sqrt]
      · rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt hda_pos), Real.sq_sqrt (le_of_lt hdc_pos)]
      · rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt hda_pos), Real.sq_sqrt (le_of_lt hdc_pos)]
        rw [sub_nonneg, div_le_one (mul_pos hda_pos hdc_pos)]
        exact le_of_lt ha_dot_sq
    have hsin_sq_b : Real.sin (angleAt θ b a c) ^ 2 =
        1 - (∑ m : Fin d, (p a m - p b m) * (p c m - p b m)) ^ 2 / (distSq a b * distSq b c) := by
      have hba_eq : (∑ m : Fin d, (p a m - p b m) ^ 2) = distSq a b := hdistSq_symm b a
      have hbc_eq : (∑ m : Fin d, (p c m - p b m) ^ 2) = distSq b c := rfl
      rw [← hb.2, Real.sin_arccos, Real.sq_sqrt]
      · rw [div_pow, mul_pow, hba_eq, hbc_eq,
            Real.sq_sqrt (le_of_lt hda_pos), Real.sq_sqrt (le_of_lt hdbc_pos)]
      · rw [div_pow, mul_pow, hba_eq, hbc_eq,
            Real.sq_sqrt (le_of_lt hda_pos), Real.sq_sqrt (le_of_lt hdbc_pos),
            sub_nonneg, div_le_one (mul_pos hda_pos hdbc_pos)]
        rw [hdistSq_symm b a] at hb_dot_sq
        exact le_of_lt hb_dot_sq
    have hheron : 4 * distSq a b * distSq a c * Real.sin (angleAt θ a b c) ^ 2 =
        4 * distSq a b * distSq b c * Real.sin (angleAt θ b a c) ^ 2 := by
      rw [hsin_sq_a, hsin_sq_b]
      have h1 : 4 * distSq a b * distSq a c *
          (1 - (∑ m : Fin d, (p b m - p a m) * (p c m - p a m)) ^ 2 / (distSq a b * distSq a c)) =
          4 * distSq a b * distSq a c - (2 * (∑ m : Fin d, (p b m - p a m) * (p c m - p a m))) ^ 2 := by
        field_simp [ne_of_gt hda_pos, ne_of_gt hdc_pos]; ring
      have h2 : 4 * distSq a b * distSq b c *
          (1 - (∑ m : Fin d, (p a m - p b m) * (p c m - p b m)) ^ 2 / (distSq a b * distSq b c)) =
          4 * distSq a b * distSq b c - (2 * (∑ m : Fin d, (p a m - p b m) * (p c m - p b m))) ^ 2 := by
        field_simp [ne_of_gt hda_pos, ne_of_gt hdbc_pos]; ring
      rw [h1, h2, hcos_a, hcos_b]
      ring
    have hsa := hθ.sin_pos hab hac hbc
    have hsb := hθ.sin_pos hab.symm hbc hac
    have hsq_eq : (Real.sqrt (distSq b c) / Real.sin (angleAt θ a b c)) ^ 2 =
        (Real.sqrt (distSq a c) / Real.sin (angleAt θ b a c)) ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt (le_of_lt hdbc_pos), Real.sq_sqrt (le_of_lt hdc_pos)]
      rw [div_eq_div_iff (ne_of_gt (sq_pos_of_pos hsa)) (ne_of_gt (sq_pos_of_pos hsb))]
      nlinarith
    have hpos1 : 0 ≤ Real.sqrt (distSq b c) / Real.sin (angleAt θ a b c) :=
      div_nonneg (Real.sqrt_nonneg _) (le_of_lt hsa)
    have hpos2 : 0 ≤ Real.sqrt (distSq a c) / Real.sin (angleAt θ b a c) :=
      div_nonneg (Real.sqrt_nonneg _) (le_of_lt hsb)
    nlinarith
  refine ⟨fun e => Real.log (Real.sqrt (distSq e.1.1 e.1.2)), ?_⟩
  funext ⟨⟨⟨i, j, k⟩, hij, hjk⟩, idx⟩
  have hik : i < k := lt_trans hij hjk
  have h1 := hlaw i j k (ne_of_lt hij) (ne_of_lt hik) (ne_of_lt hjk)
  have h2 := hlaw j k i (ne_of_lt hjk) (ne_of_lt hij).symm (ne_of_lt hik).symm
  have h3 := hlaw k i j (ne_of_lt hik).symm (ne_of_lt hjk).symm (ne_of_lt hij)
  have hpos_edge : ∀ a b : Fin N, a ≠ b → ∀ c : Fin N, c ≠ a → c ≠ b → 0 < distSq a b := by
    intro a b hab c hca hcb
    have ha := hp a b c hab hca.symm hcb.symm
    have hnn1 : 0 ≤ distSq a b := Finset.sum_nonneg (fun m _ => sq_nonneg _)
    by_contra hle
    have hz : distSq a b = 0 := le_antisymm (not_lt.mp hle) hnn1
    have h := ha.1
    change (∑ m : Fin d, (p b m - p a m) * (p c m - p a m)) ^ 2 < distSq a b * distSq a c at h
    rw [hz, zero_mul] at h
    nlinarith [sq_nonneg (∑ m : Fin d, (p b m - p a m) * (p c m - p a m))]
  have hd_ij := Real.sqrt_pos.mpr (hpos_edge i j (ne_of_lt hij) k (ne_of_lt hik).symm (ne_of_lt hjk).symm)
  have hd_jk := Real.sqrt_pos.mpr (hpos_edge j k (ne_of_lt hjk) i (ne_of_lt hij) (ne_of_lt hik))
  have hd_ik := Real.sqrt_pos.mpr (hpos_edge i k (ne_of_lt hik) j (ne_of_lt hij).symm (ne_of_lt hjk))
  have hsi := hθ.sin_pos (ne_of_lt hij) (ne_of_lt hik) (ne_of_lt hjk)
  have hsj := hθ.sin_pos (ne_of_lt hij).symm (ne_of_lt hjk) (ne_of_lt hik)
  have hsk := hθ.sin_pos (ne_of_lt hik).symm (ne_of_lt hjk).symm (ne_of_lt hij)
  fin_cases idx
  · -- idx = 0: edge (j, k) vs base (i, j)
    change Real.log (Real.sqrt (distSq j k)) - Real.log (Real.sqrt (distSq i j)) =
      Real.log (Real.sin (angleAt θ i j k)) - Real.log (Real.sin (angleAt θ k i j))
    have hrat : Real.sqrt (distSq j k) / Real.sin (angleAt θ i j k) =
        Real.sqrt (distSq i j) / Real.sin (angleAt θ k i j) := by
      have h5 := hlaw i k j (ne_of_lt hik) (ne_of_lt hij) (ne_of_lt hjk).symm
      rw [angleAt_symm θ i k j, hdistSq_symm k j] at h5
      exact h5
    have hmul : Real.sqrt (distSq j k) * Real.sin (angleAt θ k i j) =
        Real.sqrt (distSq i j) * Real.sin (angleAt θ i j k) := by
      rwa [div_eq_div_iff (ne_of_gt hsi) (ne_of_gt hsk)] at hrat
    have hlog := congrArg Real.log hmul
    rw [Real.log_mul (ne_of_gt hd_jk) (ne_of_gt hsk),
        Real.log_mul (ne_of_gt hd_ij) (ne_of_gt hsi)] at hlog
    linarith
  · -- idx = 1: edge (i, k) vs base (i, j)
    change Real.log (Real.sqrt (distSq i k)) - Real.log (Real.sqrt (distSq i j)) =
      Real.log (Real.sin (angleAt θ j i k)) - Real.log (Real.sin (angleAt θ k i j))
    have hrat : Real.sqrt (distSq i k) / Real.sin (angleAt θ j i k) =
        Real.sqrt (distSq i j) / Real.sin (angleAt θ k i j) := by
      have h5 := hlaw j k i (ne_of_lt hjk) (ne_of_lt hij).symm (ne_of_lt hik).symm
      rw [angleAt_symm θ j k i, hdistSq_symm k i, hdistSq_symm j i, angleAt_symm θ k j i] at h5
      exact h5
    have hmul : Real.sqrt (distSq i k) * Real.sin (angleAt θ k i j) =
        Real.sqrt (distSq i j) * Real.sin (angleAt θ j i k) := by
      rwa [div_eq_div_iff (ne_of_gt hsj) (ne_of_gt hsk)] at hrat
    have hlog := congrArg Real.log hmul
    rw [Real.log_mul (ne_of_gt hd_ik) (ne_of_gt hsk),
        Real.log_mul (ne_of_gt hd_ij) (ne_of_gt hsj)] at hlog
    linarith

/-! ### SAS Triangle Reconstruction Lemma -/

/-- Given angles `A, B, C > 0` with `A + B + C = π`, unit vectors `u, v` with
`dot2 u v = cos A`, and positive radii `r_u, r_v > 0` satisfying `r_u * sin B = r_v * sin C`,
the triangle `(0, r_u • u, r_v • v)` is noncollinear and realizes side length
`norm2 (r_v • v - r_u • u) = r_u * sin A / sin C` and inner angles `A, B, C`. -/
lemma sas_triangle_angles {A B C r_u r_v : ℝ} {u v : ℝ × ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hsum : A + B + C = Real.pi)
    (hu : normSq2 u = 1) (hv : normSq2 v = 1) (hdot : dot2 u v = Real.cos A)
    (hru : 0 < r_u) (hrv : 0 < r_v)
    (hrat : r_u * Real.sin B = r_v * Real.sin C) :
    let P : ℝ × ℝ := (r_u * u.1, r_u * u.2)
    let Q : ℝ × ℝ := (r_v * v.1, r_v * v.2)
    det2 P Q ≠ 0 ∧
    norm2 (sub2 Q P) = r_u * Real.sin A / Real.sin C ∧
    dot2 (sub2 (0, 0) P) (sub2 Q P) / (norm2 (sub2 (0, 0) P) * norm2 (sub2 Q P)) = Real.cos B ∧
    dot2 (sub2 (0, 0) Q) (sub2 P Q) / (norm2 (sub2 (0, 0) Q) * norm2 (sub2 P Q)) = Real.cos C := by
  intro P Q
  have hApi : A < Real.pi := by linarith
  have hBpi : B < Real.pi := by linarith
  have hCpi : C < Real.pi := by linarith
  have hsA : 0 < Real.sin A := Real.sin_pos_of_pos_of_lt_pi hA hApi
  have hsB : 0 < Real.sin B := Real.sin_pos_of_pos_of_lt_pi hB hBpi
  have hsC : 0 < Real.sin C := Real.sin_pos_of_pos_of_lt_pi hC hCpi
  have hdet_uv_sq : det2 u v ^ 2 = Real.sin A ^ 2 := by
    have hlag := lagrange_identity_2d u v
    rw [hu, hv, mul_one, hdot] at hlag
    nlinarith [Real.sin_sq_add_cos_sq A]
  have hdet_uv_ne : det2 u v ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hdet_uv_sq
    nlinarith [sq_pos_of_pos hsA]
  have hdet_PQ : det2 P Q ≠ 0 := by
    have h1 : det2 P Q = r_u * r_v * det2 u v := by unfold det2; dsimp [P, Q]; ring
    rw [h1]; exact mul_ne_zero (mul_ne_zero (ne_of_gt hru) (ne_of_gt hrv)) hdet_uv_ne
  -- Compute normSq2 (Q - P) via law of cosines + sin identities
  have hrv_eq : r_v = r_u * Real.sin B / Real.sin C := by
    rw [eq_div_iff (ne_of_gt hsC)]; linarith
  have htrig1 : Real.sin C ^ 2 + Real.sin B ^ 2 - 2 * Real.sin C * Real.sin B * Real.cos A =
      Real.sin A ^ 2 := by
    have hAeq : A = Real.pi - (B + C) := by linarith
    rw [hAeq, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_add, Real.sin_add]
    have hsB2 := Real.sin_sq_add_cos_sq B
    have hsC2 := Real.sin_sq_add_cos_sq C
    nlinarith
  have hnormSq_QP : normSq2 (sub2 Q P) = (r_u * Real.sin A / Real.sin C) ^ 2 := by
    have hexp : normSq2 (sub2 Q P) = r_u ^ 2 * normSq2 u + r_v ^ 2 * normSq2 v -
        2 * r_u * r_v * dot2 u v := by
      unfold normSq2 sub2 dot2; dsimp [P, Q]; ring
    rw [hexp, hu, hv, hdot, hrv_eq]
    field_simp [ne_of_gt hsC]
    nlinarith [htrig1]
  have hnorm_QP : norm2 (sub2 Q P) = r_u * Real.sin A / Real.sin C := by
    unfold norm2
    rw [hnormSq_QP, Real.sqrt_sq (by positivity)]
  have hnorm_0P : norm2 (sub2 (0, 0) P) = r_u := by
    unfold norm2
    have h1 : normSq2 (sub2 (0, 0) P) = r_u ^ 2 := by
      have : normSq2 (sub2 (0, 0) P) = r_u ^ 2 * normSq2 u := by unfold normSq2 sub2; dsimp [P]; ring
      rw [this, hu, mul_one]
    rw [h1, Real.sqrt_sq (le_of_lt hru)]
  have hnorm_0Q : norm2 (sub2 (0, 0) Q) = r_v := by
    unfold norm2
    have h1 : normSq2 (sub2 (0, 0) Q) = r_v ^ 2 := by
      have : normSq2 (sub2 (0, 0) Q) = r_v ^ 2 * normSq2 v := by unfold normSq2 sub2; dsimp [Q]; ring
      rw [this, hv, mul_one]
    rw [h1, Real.sqrt_sq (le_of_lt hrv)]
  have hdot_P : dot2 (sub2 (0, 0) P) (sub2 Q P) = r_u ^ 2 - r_u * r_v * Real.cos A := by
    have h1 : dot2 (sub2 (0, 0) P) (sub2 Q P) = r_u ^ 2 * normSq2 u - r_u * r_v * dot2 u v := by
      unfold dot2 sub2 normSq2; dsimp [P, Q]; ring
    rw [h1, hu, hdot, mul_one]
  have hdot_Q : dot2 (sub2 (0, 0) Q) (sub2 P Q) = r_v ^ 2 - r_u * r_v * Real.cos A := by
    have h1 : dot2 (sub2 (0, 0) Q) (sub2 P Q) = r_v ^ 2 * normSq2 v - r_u * r_v * dot2 u v := by
      unfold dot2 sub2 normSq2; dsimp [P, Q]; ring
    rw [h1, hv, hdot, mul_one]
  have htrigB : Real.sin C - Real.sin B * Real.cos A = Real.sin A * Real.cos B := by
    have hCeq : C = Real.pi - (A + B) := by linarith
    rw [hCeq, Real.sin_pi_sub, Real.sin_add]
    ring
  have htrigC : Real.sin B - Real.sin C * Real.cos A = Real.sin A * Real.cos C := by
    have hBeq : B = Real.pi - (A + C) := by linarith
    rw [hBeq, Real.sin_pi_sub, Real.sin_add]
    ring
  refine ⟨hdet_PQ, hnorm_QP, ?_, ?_⟩
  · rw [hdot_P, hnorm_0P, hnorm_QP, hrv_eq]
    have hnum : r_u ^ 2 - r_u * (r_u * Real.sin B / Real.sin C) * Real.cos A =
        r_u ^ 2 * Real.sin A * Real.cos B / Real.sin C := by
      have h1 : r_u ^ 2 * (Real.sin C - Real.sin B * Real.cos A) =
          r_u ^ 2 * (Real.sin A * Real.cos B) := by rw [htrigB]
      have hsC_ne : Real.sin C ≠ 0 := ne_of_gt hsC
      rw [eq_div_iff hsC_ne]
      calc (r_u ^ 2 - r_u * (r_u * Real.sin B / Real.sin C) * Real.cos A) * Real.sin C
          = r_u ^ 2 * Real.sin C - r_u ^ 2 * Real.cos A *
              (Real.sin B / Real.sin C * Real.sin C) := by ring
        _ = r_u ^ 2 * (Real.sin C - Real.sin B * Real.cos A) := by
              rw [div_mul_cancel₀ _ hsC_ne]; ring
        _ = r_u ^ 2 * (Real.sin A * Real.cos B) := h1
        _ = r_u ^ 2 * Real.sin A * Real.cos B := by ring
    rw [hnum]
    field_simp [ne_of_gt hru, ne_of_gt hsA, ne_of_gt hsC]
  · rw [hdot_Q, hnorm_0Q, norm2_sub2_comm P Q, hnorm_QP, hrv_eq]
    have hnum : (r_u * Real.sin B / Real.sin C) ^ 2 -
          r_u * (r_u * Real.sin B / Real.sin C) * Real.cos A =
        r_u ^ 2 * Real.sin B * Real.sin A * Real.cos C / Real.sin C ^ 2 := by
      have h1 : r_u ^ 2 * Real.sin B * (Real.sin B - Real.sin C * Real.cos A) =
          r_u ^ 2 * Real.sin B * (Real.sin A * Real.cos C) := by rw [htrigC]
      have hsC_ne : Real.sin C ≠ 0 := ne_of_gt hsC
      rw [eq_div_iff (pow_ne_zero 2 hsC_ne)]
      calc ((r_u * Real.sin B / Real.sin C) ^ 2 -
              r_u * (r_u * Real.sin B / Real.sin C) * Real.cos A) * Real.sin C ^ 2
          = r_u ^ 2 * Real.sin B ^ 2 * ((Real.sin C ^ 2)⁻¹ * Real.sin C ^ 2) -
              r_u ^ 2 * Real.sin B * Real.cos A * Real.sin C *
              ((Real.sin C)⁻¹ * Real.sin C) := by
                simp only [div_eq_mul_inv, mul_pow]; ring
        _ = r_u ^ 2 * Real.sin B * (Real.sin B - Real.sin C * Real.cos A) := by
              rw [inv_mul_cancel₀ (pow_ne_zero 2 hsC_ne), inv_mul_cancel₀ hsC_ne]; ring
        _ = r_u ^ 2 * Real.sin B * (Real.sin A * Real.cos C) := h1
        _ = r_u ^ 2 * Real.sin B * Real.sin A * Real.cos C := by ring
    rw [hnum]
    field_simp [ne_of_gt hru, ne_of_gt hsA, ne_of_gt hsB, ne_of_gt hsC]

/-! ### Orthogonal Maps and Fan Rigidity -/

/-- Construct an orthogonal linear map on `ℝ²` mapping a linearly independent pair `(u₀, u₁)`
to `(v₀, v₁)` with matching inner products. -/
noncomputable def orthoOfPair {u₀ u₁ v₀ v₁ : ℝ × ℝ} : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  let D := det2 u₀ u₁
  { toFun := fun w =>
      let a := det2 w u₁ / D
      let b := det2 u₀ w / D
      (a * v₀.1 + b * v₁.1, a * v₀.2 + b * v₁.2)
    map_add' := by
      intro x y
      ext <;> simp only [Prod.fst_add, Prod.snd_add, det2] <;> ring
    map_smul' := by
      intro c x
      ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, det2] <;> ring }

lemma orthoOfPair_spec {u₀ u₁ v₀ v₁ : ℝ × ℝ}
    (hdet : det2 u₀ u₁ ≠ 0)
    (h00 : normSq2 u₀ = normSq2 v₀)
    (h11 : normSq2 u₁ = normSq2 v₁)
    (h01 : dot2 u₀ u₁ = dot2 v₀ v₁) :
    orthoOfPair (u₀ := u₀) (u₁ := u₁) (v₀ := v₀) (v₁ := v₁) u₀ = v₀ ∧
    orthoOfPair (u₀ := u₀) (u₁ := u₁) (v₀ := v₀) (v₁ := v₁) u₁ = v₁ ∧
    ∀ x y : ℝ × ℝ,
      dot2 (orthoOfPair (u₀ := u₀) (u₁ := u₁) (v₀ := v₀) (v₁ := v₁) x)
           (orthoOfPair (u₀ := u₀) (u₁ := u₁) (v₀ := v₀) (v₁ := v₁) y) = dot2 x y := by
  have hQ0 : orthoOfPair (u₀ := u₀) (u₁ := u₁) (v₀ := v₀) (v₁ := v₁) u₀ = v₀ := by
    simp only [orthoOfPair, LinearMap.coe_mk, AddHom.coe_mk, det2_self, zero_div, div_self hdet]
    ext <;> simp
  have hQ1 : orthoOfPair (u₀ := u₀) (u₁ := u₁) (v₀ := v₀) (v₁ := v₁) u₁ = v₁ := by
    simp only [orthoOfPair, LinearMap.coe_mk, AddHom.coe_mk, det2_self, zero_div, div_self hdet]
    ext <;> simp
  refine ⟨hQ0, hQ1, ?_⟩
  intro x y
  -- Any w = a • u₀ + b • u₁ with a = det2 w u₁ / D, b = det2 u₀ w / D (Cramer's rule)
  have hcramer : ∀ w : ℝ × ℝ,
      w = ((det2 w u₁ / det2 u₀ u₁) * u₀.1 + (det2 u₀ w / det2 u₀ u₁) * u₁.1,
           (det2 w u₁ / det2 u₀ u₁) * u₀.2 + (det2 u₀ w / det2 u₀ u₁) * u₁.2) := by
    intro w
    have hd : det2 u₀ u₁ ≠ 0 := hdet
    ext <;> dsimp only
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hd]
      unfold det2; ring
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hd]
      unfold det2; ring
  set ax := det2 x u₁ / det2 u₀ u₁
  set bx := det2 u₀ x / det2 u₀ u₁
  set ay := det2 y u₁ / det2 u₀ u₁
  set by_ := det2 u₀ y / det2 u₀ u₁
  have hx := hcramer x
  have hy := hcramer y
  change dot2 (ax * v₀.1 + bx * v₁.1, ax * v₀.2 + bx * v₁.2)
      (ay * v₀.1 + by_ * v₁.1, ay * v₀.2 + by_ * v₁.2) = dot2 x y
  conv_rhs => rw [hx, hy]
  unfold dot2 at h01 ⊢
  unfold normSq2 at h00 h11
  linear_combination -(ax * ay) * h00 - (bx * by_) * h11 - (ax * by_ + bx * ay) * h01

/-- Any two fans with matching pairwise dot products (and at least two noncollinear rays)
are related by an orthogonal linear map on `ℝ²`. -/
lemma fan_rigidity {I : Type*} {u v : I → ℝ × ℝ} {i₀ i₁ : I}
    (hdet : det2 (u i₀) (u i₁) ≠ 0)
    (hdot : ∀ i j : I, dot2 (u i) (u j) = dot2 (v i) (v j)) :
    ∃ Q : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ),
      (∀ x y : ℝ × ℝ, dot2 (Q x) (Q y) = dot2 x y) ∧
      ∀ i : I, Q (u i) = v i := by
  have h00 : normSq2 (u i₀) = normSq2 (v i₀) := by
    have h := hdot i₀ i₀; unfold dot2 at h; unfold normSq2; linarith
  have h11 : normSq2 (u i₁) = normSq2 (v i₁) := by
    have h := hdot i₁ i₁; unfold dot2 at h; unfold normSq2; linarith
  have h01 : dot2 (u i₀) (u i₁) = dot2 (v i₀) (v i₁) := hdot i₀ i₁
  let Q := orthoOfPair (u₀ := u i₀) (u₁ := u i₁) (v₀ := v i₀) (v₁ := v i₁)
  obtain ⟨hQ0, hQ1, hQdot⟩ := orthoOfPair_spec hdet h00 h11 h01
  have hdetv : det2 (v i₀) (v i₁) ≠ 0 := by
    have hlu := lagrange_identity_2d (u i₀) (u i₁)
    have hlv := lagrange_identity_2d (v i₀) (v i₁)
    rw [h00, h11, h01] at hlu
    intro h0; rw [h0, zero_pow two_ne_zero] at hlv
    have : det2 (u i₀) (u i₁) ^ 2 = 0 := by linarith
    exact hdet (sq_eq_zero_iff.mp this)
  refine ⟨Q, hQdot, ?_⟩
  intro i
  have hd0 : dot2 (sub2 (Q (u i)) (v i)) (v i₀) = 0 := by
    have h1 : dot2 (Q (u i)) (v i₀) = dot2 (v i) (v i₀) := by
      calc dot2 (Q (u i)) (v i₀)
          = dot2 (Q (u i)) (Q (u i₀)) := by rw [hQ0]
        _ = dot2 (u i) (u i₀) := hQdot _ _
        _ = dot2 (v i) (v i₀) := hdot _ _
    unfold dot2 at h1 ⊢; unfold sub2; linarith
  have hd1 : dot2 (sub2 (Q (u i)) (v i)) (v i₁) = 0 := by
    have h1 : dot2 (Q (u i)) (v i₁) = dot2 (v i) (v i₁) := by
      calc dot2 (Q (u i)) (v i₁)
          = dot2 (Q (u i)) (Q (u i₁)) := by rw [hQ1]
        _ = dot2 (u i) (u i₁) := hQdot _ _
        _ = dot2 (v i) (v i₁) := hdot _ _
    unfold dot2 at h1 ⊢; unfold sub2; linarith
  set w := sub2 (Q (u i)) (v i)
  have hw1 : w.1 * det2 (v i₀) (v i₁) = 0 := by
    unfold dot2 at hd0 hd1; unfold det2; linear_combination (v i₁).2 * hd0 - (v i₀).2 * hd1
  have hw2 : w.2 * det2 (v i₀) (v i₁) = 0 := by
    unfold dot2 at hd0 hd1; unfold det2; linear_combination -(v i₁).1 * hd0 + (v i₀).1 * hd1
  have hwz : w = (0, 0) :=
    Prod.ext ((mul_eq_zero.mp hw1).resolve_right hdetv) ((mul_eq_zero.mp hw2).resolve_right hdetv)
  exact (sub2_eq_zero_iff _ _).mp hwz

/-- Uniqueness of planar realizations up to similarity (translations, positive scaling,
and orthogonal maps including reflections). -/
lemma realizes_unique_similar {N : ℕ} (hN : 3 ≤ N) {θ : AngleData N}
    {p q : Fin N → ℝ × ℝ} (hp : Realizes p θ) (hq : Realizes q θ) :
    SimilarConfigs p q := by
  let o : Fin N := ⟨0, by omega⟩
  let i₀ : Fin N := ⟨1, by omega⟩
  let i₁ : Fin N := ⟨2, by omega⟩
  have h01 : o ≠ i₀ := by intro h; simp [o, i₀, Fin.ext_iff] at h
  have h02 : o ≠ i₁ := by intro h; simp [o, i₁, Fin.ext_iff] at h
  have h12 : i₀ ≠ i₁ := by intro h; simp [i₀, i₁, Fin.ext_iff] at h
  let up : {i : Fin N // i ≠ o} → ℝ × ℝ := fun i => unit2 (sub2 (p i.1) (p o))
  let uq : {i : Fin N // i ≠ o} → ℝ × ℝ := fun i => unit2 (sub2 (q i.1) (q o))
  have hne_p : ∀ i : {i : Fin N // i ≠ o}, sub2 (p i.1) (p o) ≠ (0, 0) := by
    intro i
    have hk : ∃ k : Fin N, k ≠ o ∧ k ≠ i.1 := by
      by_cases h1 : i.1 = i₀
      · exact ⟨i₁, h02.symm, by rw [h1]; exact h12.symm⟩
      · exact ⟨i₀, h01.symm, fun h => h1 h.symm⟩
    obtain ⟨k, hko, hki⟩ := hk
    exact ne_zero_of_det2_ne_zero_left (hp.1 o i.1 k i.2.symm hko.symm (fun h => hki h.symm))
  have hne_q : ∀ i : {i : Fin N // i ≠ o}, sub2 (q i.1) (q o) ≠ (0, 0) := by
    intro i
    have hk : ∃ k : Fin N, k ≠ o ∧ k ≠ i.1 := by
      by_cases h1 : i.1 = i₀
      · exact ⟨i₁, h02.symm, by rw [h1]; exact h12.symm⟩
      · exact ⟨i₀, h01.symm, fun h => h1 h.symm⟩
    obtain ⟨k, hko, hki⟩ := hk
    exact ne_zero_of_det2_ne_zero_left (hq.1 o i.1 k i.2.symm hko.symm (fun h => hki h.symm))
  have hdot : ∀ i j : {i : Fin N // i ≠ o}, dot2 (up i) (up j) = dot2 (uq i) (uq j) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have h1 : dot2 (up i) (up i) = normSq2 (up i) := by unfold dot2 normSq2; ring
      have h2 : dot2 (uq i) (uq i) = normSq2 (uq i) := by unfold dot2 normSq2; ring
      rw [h1, h2, normSq2_unit2 (hne_p i), normSq2_unit2 (hne_q i)]
    · have hij' : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
      rw [dot2_unit2, dot2_unit2,
          ← cos_realizedAngle (hp.1 o i.1 j.1 i.2.symm j.2.symm hij'),
          ← cos_realizedAngle (hq.1 o i.1 j.1 i.2.symm j.2.symm hij'),
          ← angleAt_realizedTable p i.2.symm j.2.symm hij',
          ← angleAt_realizedTable q i.2.symm j.2.symm hij',
          hp.2, hq.2]
  have hdet_u : det2 (up ⟨i₀, h01.symm⟩) (up ⟨i₁, h02.symm⟩) ≠ 0 := by
    rw [det2_unit2]
    exact div_ne_zero (hp.1 o i₀ i₁ h01 h02 h12)
      (mul_ne_zero (ne_of_gt (norm2_pos_of_ne_zero (hne_p ⟨i₀, h01.symm⟩)))
                   (ne_of_gt (norm2_pos_of_ne_zero (hne_p ⟨i₁, h02.symm⟩))))
  obtain ⟨Q, hQdot, hQu⟩ := fan_rigidity hdet_u hdot
  let lam := norm2 (sub2 (q i₀) (q o)) / norm2 (sub2 (p i₀) (p o))
  have hlam : 0 < lam :=
    div_pos (norm2_pos_of_ne_zero (hne_q ⟨i₀, h01.symm⟩))
            (norm2_pos_of_ne_zero (hne_p ⟨i₀, h01.symm⟩))
  -- Every radius scales by the same factor lam via planar law of sines
  have hrad : ∀ i : Fin N, i ≠ o →
      norm2 (sub2 (q i) (q o)) = lam * norm2 (sub2 (p i) (p o)) := by
    intro i hio
    by_cases hi0 : i = i₀
    · subst hi0; dsimp only [lam]
      field_simp [ne_of_gt (norm2_pos_of_ne_zero (hne_p ⟨i₀, h01.symm⟩))]
    · have hlp := planar_law_of_sines (hp.1 o i₀ i h01 hio.symm (fun h => hi0 h.symm))
      have hlq := planar_law_of_sines (hq.1 o i₀ i h01 hio.symm (fun h => hi0 h.symm))
      have hlp2 := planar_law_of_sines (hp.1 i₀ o i h01.symm (fun h => hi0 h.symm) hio.symm)
      have hlq2 := planar_law_of_sines (hq.1 i₀ o i h01.symm (fun h => hi0 h.symm) hio.symm)
      have hlp3 := planar_law_of_sines (hp.1 i o i₀ hio hi0 h01)
      have hlq3 := planar_law_of_sines (hq.1 i o i₀ hio hi0 h01)
      -- Use triangle (i₀, i, o): |p_i - p_o| / sin θ_{i₀}(i, o) = |p_{i₀} - p_o| / sin θ_i(i₀, o)
      have hratio_p : norm2 (sub2 (p i) (p o)) / Real.sin (realizedAngle p i₀ o i) =
          norm2 (sub2 (p i₀) (p o)) / Real.sin (realizedAngle p i o i₀) := by
        have h := planar_law_of_sines (hp.1 i₀ i o (fun h => hi0 h.symm) h01.symm hio)
        rw [realizedAngle_symm p i₀ i o, realizedAngle_symm p i i₀ o] at h
        exact h
      have hratio_q : norm2 (sub2 (q i) (q o)) / Real.sin (realizedAngle q i₀ o i) =
          norm2 (sub2 (q i₀) (q o)) / Real.sin (realizedAngle q i o i₀) := by
        have h := planar_law_of_sines (hq.1 i₀ i o (fun h => hi0 h.symm) h01.symm hio)
        rw [realizedAngle_symm q i₀ i o, realizedAngle_symm q i i₀ o] at h
        exact h
      have ha1 : realizedAngle p i₀ o i = realizedAngle q i₀ o i := by
        rw [← angleAt_realizedTable p h01.symm (fun h => hi0 h.symm) hio.symm,
            ← angleAt_realizedTable q h01.symm (fun h => hi0 h.symm) hio.symm, hp.2, hq.2]
      have ha2 : realizedAngle p i o i₀ = realizedAngle q i o i₀ := by
        rw [← angleAt_realizedTable p hio hi0 h01,
            ← angleAt_realizedTable q hio hi0 h01, hp.2, hq.2]
      have hs1 := (realizedAngle_pos_and_lt_pi (hp.1 i₀ o i h01.symm (fun h => hi0 h.symm) hio.symm))
      have hs2 := (realizedAngle_pos_and_lt_pi (hp.1 i o i₀ hio hi0 h01))
      have hs1p : 0 < Real.sin (realizedAngle p i₀ o i) := Real.sin_pos_of_pos_of_lt_pi hs1.1 hs1.2
      have hs2p : 0 < Real.sin (realizedAngle p i o i₀) := Real.sin_pos_of_pos_of_lt_pi hs2.1 hs2.2
      rw [← ha1, ← ha2] at hratio_q
      have hnp0 := norm2_pos_of_ne_zero (hne_p ⟨i₀, h01.symm⟩)
      dsimp only [lam]
      have hmul_p : norm2 (sub2 (p i) (p o)) * Real.sin (realizedAngle p i o i₀) =
          norm2 (sub2 (p i₀) (p o)) * Real.sin (realizedAngle p i₀ o i) := by
        rwa [div_eq_div_iff (ne_of_gt hs1p) (ne_of_gt hs2p)] at hratio_p
      have hmul_q : norm2 (sub2 (q i) (q o)) * Real.sin (realizedAngle p i o i₀) =
          norm2 (sub2 (q i₀) (q o)) * Real.sin (realizedAngle p i₀ o i) := by
        rwa [div_eq_div_iff (ne_of_gt hs1p) (ne_of_gt hs2p)] at hratio_q
      rw [div_mul_eq_mul_div, eq_div_iff (ne_of_gt hnp0)]
      have hcross : norm2 (sub2 (q i) (q o)) * norm2 (sub2 (p i₀) (p o)) *
            Real.sin (realizedAngle p i o i₀) =
          norm2 (sub2 (q i₀) (q o)) * norm2 (sub2 (p i) (p o)) *
            Real.sin (realizedAngle p i o i₀) := by
        calc norm2 (sub2 (q i) (q o)) * norm2 (sub2 (p i₀) (p o)) *
              Real.sin (realizedAngle p i o i₀)
            = norm2 (sub2 (p i₀) (p o)) *
                (norm2 (sub2 (q i) (q o)) * Real.sin (realizedAngle p i o i₀)) := by ring
          _ = norm2 (sub2 (p i₀) (p o)) *
                (norm2 (sub2 (q i₀) (q o)) * Real.sin (realizedAngle p i₀ o i)) := by rw [hmul_q]
          _ = norm2 (sub2 (q i₀) (q o)) *
                (norm2 (sub2 (p i₀) (p o)) * Real.sin (realizedAngle p i₀ o i)) := by ring
          _ = norm2 (sub2 (q i₀) (q o)) *
                (norm2 (sub2 (p i) (p o)) * Real.sin (realizedAngle p i o i₀)) := by rw [← hmul_p]
          _ = norm2 (sub2 (q i₀) (q o)) * norm2 (sub2 (p i) (p o)) *
                Real.sin (realizedAngle p i o i₀) := by ring
      exact mul_right_cancel₀ (ne_of_gt hs2p) hcross
  let t : ℝ × ℝ := ((q o).1 - lam * (Q (p o)).1, (q o).2 - lam * (Q (p o)).2)
  refine ⟨t, lam, Q, hlam, hQdot, ?_⟩
  intro i
  by_cases hio : i = o
  · subst hio; ext <;> dsimp only [t] <;> ring
  · have hQdiff : Q (sub2 (p i) (p o)) = (norm2 (sub2 (p i) (p o)) * (uq ⟨i, hio⟩).1,
        norm2 (sub2 (p i) (p o)) * (uq ⟨i, hio⟩).2) := by
      have hlin : sub2 (p i) (p o) = norm2 (sub2 (p i) (p o)) • up ⟨i, hio⟩ := by
        have hnp := norm2_pos_of_ne_zero (hne_p ⟨i, hio⟩)
        ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, up, unit2] <;>
          field_simp [ne_of_gt hnp]
      conv_lhs => rw [hlin]
      rw [map_smul, hQu ⟨i, hio⟩]
      rfl
    have hQsub : Q (sub2 (p i) (p o)) = sub2 (Q (p i)) (Q (p o)) := by
      have : sub2 (p i) (p o) = p i - p o := rfl
      rw [this, map_sub]; rfl
    have hq_rec : sub2 (q i) (q o) = (norm2 (sub2 (q i) (q o)) * (uq ⟨i, hio⟩).1,
        norm2 (sub2 (q i) (q o)) * (uq ⟨i, hio⟩).2) := by
      have hnq := norm2_pos_of_ne_zero (hne_q ⟨i, hio⟩)
      ext <;> simp only [uq, unit2] <;> field_simp [ne_of_gt hnq]
    have h1 := congrArg Prod.fst hQdiff
    have h2 := congrArg Prod.snd hQdiff
    rw [hQsub] at h1 h2
    have hq1 := congrArg Prod.fst hq_rec
    have hq2 := congrArg Prod.snd hq_rec
    have hr := hrad i hio
    unfold sub2 at h1 h2 hq1 hq2 hr
    dsimp only at h1 h2 hq1 hq2 hr
    ext <;> dsimp only [t]
    · linear_combination hq1 - lam * h1 + (uq ⟨i, hio⟩).1 * hr
    · linear_combination hq2 - lam * h2 + (uq ⟨i, hio⟩).2 * hr

/-! ### Explicit `C^∞` Closed-Form Inverses for Triangle Log-Sine Ratios -/

/-- Closed-form inverse of `B ↦ log(sin B) - log(sin(π - A - B))` for fixed `A ∈ (0, π)`. -/
noncomputable def invStarAngle (A y : ℝ) : ℝ :=
  Real.pi / 2 - Real.arctan ((Real.exp (-y) - Real.cos A) / Real.sin A)

lemma invStarAngle_bounds {A : ℝ} (hA0 : 0 < A) (hApi : A < Real.pi) (y : ℝ) :
    0 < invStarAngle A y ∧ invStarAngle A y < Real.pi - A := by
  have hsA : 0 < Real.sin A := Real.sin_pos_of_pos_of_lt_pi hA0 hApi
  unfold invStarAngle
  constructor
  · linarith [Real.arctan_lt_pi_div_two ((Real.exp (-y) - Real.cos A) / Real.sin A)]
  · have harg : Real.tan (A - Real.pi / 2) < (Real.exp (-y) - Real.cos A) / Real.sin A := by
      have htan : Real.tan (A - Real.pi / 2) = -Real.cos A / Real.sin A := by
        rw [Real.tan_eq_sin_div_cos, Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two]
      rw [htan, div_lt_div_iff_of_pos_right hsA]
      linarith [Real.exp_pos (-y)]
    have hlt : A - Real.pi / 2 < Real.arctan ((Real.exp (-y) - Real.cos A) / Real.sin A) := by
      have h1 : A - Real.pi / 2 = Real.arctan (Real.tan (A - Real.pi / 2)) :=
        (Real.arctan_tan (by linarith) (by linarith)).symm
      rw [h1]
      exact Real.arctan_strictMono harg
    linarith

lemma log_sin_ratio_invStarAngle {A : ℝ} (hA0 : 0 < A) (hApi : A < Real.pi) (y : ℝ) :
    Real.log (Real.sin (invStarAngle A y)) -
      Real.log (Real.sin (Real.pi - A - invStarAngle A y)) = y := by
  have hsA : 0 < Real.sin A := Real.sin_pos_of_pos_of_lt_pi hA0 hApi
  set B := invStarAngle A y
  obtain ⟨hB0, hBpi⟩ := invStarAngle_bounds hA0 hApi y
  have hC0 : 0 < Real.pi - A - B := by linarith
  have hCpi : Real.pi - A - B < Real.pi := by linarith
  have hsB : 0 < Real.sin B := Real.sin_pos_of_pos_of_lt_pi hB0 (by linarith)
  have hsC : 0 < Real.sin (Real.pi - A - B) := Real.sin_pos_of_pos_of_lt_pi hC0 hCpi
  have hcot : Real.cos B / Real.sin B = (Real.exp (-y) - Real.cos A) / Real.sin A := by
    have hBdef : Real.pi / 2 - B = Real.arctan ((Real.exp (-y) - Real.cos A) / Real.sin A) := by
      dsimp only [B, invStarAngle]; ring
    have htan := congrArg Real.tan hBdef
    rw [Real.tan_arctan, Real.tan_pi_div_two_sub, Real.tan_eq_sin_div_cos, inv_div] at htan
    exact htan
  have hsin_C : Real.sin (Real.pi - A - B) = Real.sin B * Real.exp (-y) := by
    have h1 : Real.pi - A - B = Real.pi - (A + B) := by ring
    rw [h1, Real.sin_pi_sub, Real.sin_add]
    have h2 : Real.cos B * Real.sin A = Real.sin B * (Real.exp (-y) - Real.cos A) := by
      have := hcot
      field_simp [ne_of_gt hsB, ne_of_gt hsA] at this
      linarith
    linarith
  rw [hsin_C, Real.log_mul (ne_of_gt hsB) (ne_of_gt (Real.exp_pos (-y))), Real.log_exp]
  ring

lemma invStarAngle_log_sin_ratio {A B : ℝ} (hA0 : 0 < A) (hB0 : 0 < B) (hAB : A + B < Real.pi) :
    invStarAngle A (Real.log (Real.sin B) - Real.log (Real.sin (Real.pi - A - B))) = B := by
  have hApi : A < Real.pi := by linarith
  have hsA : 0 < Real.sin A := Real.sin_pos_of_pos_of_lt_pi hA0 hApi
  have hsB : 0 < Real.sin B := Real.sin_pos_of_pos_of_lt_pi hB0 (by linarith)
  have hsC : 0 < Real.sin (Real.pi - A - B) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hexp : Real.exp (-(Real.log (Real.sin B) - Real.log (Real.sin (Real.pi - A - B)))) =
      Real.sin (Real.pi - A - B) / Real.sin B := by
    rw [neg_sub, Real.exp_sub, Real.exp_log hsC, Real.exp_log hsB]
  unfold invStarAngle
  rw [hexp]
  have h1 : Real.pi - A - B = Real.pi - (A + B) := by ring
  have harg : (Real.sin (Real.pi - A - B) / Real.sin B - Real.cos A) / Real.sin A =
      Real.tan (Real.pi / 2 - B) := by
    rw [h1, Real.sin_pi_sub, Real.sin_add, Real.tan_pi_div_two_sub, Real.tan_eq_sin_div_cos, inv_div]
    field_simp [ne_of_gt hsA, ne_of_gt hsB]
    ring
  rw [harg, Real.arctan_tan (by linarith) (by linarith)]
  ring

lemma contDiff_invStarAngle {A : ℝ} : ContDiff ℝ ⊤ (invStarAngle A) := by
  unfold invStarAngle
  have h1 : ContDiff ℝ ⊤ (fun y : ℝ => (Real.exp (-y) - Real.cos A) / Real.sin A) :=
    ((Real.contDiff_exp.comp contDiff_neg).sub contDiff_const).div_const _
  exact contDiff_const.sub (Real.contDiff_arctan.comp h1)

/-- Open triangle-inequality domain for log side-ratios `(u, v) = (log a, log b)` with `c = 1`. -/
def TriLogDomain : Set (ℝ × ℝ) :=
  {p | 1 < Real.exp p.1 + Real.exp p.2 ∧
       Real.exp p.2 < Real.exp p.1 + 1 ∧
       Real.exp p.1 < Real.exp p.2 + 1}

lemma isOpen_triLogDomain : IsOpen TriLogDomain := by
  unfold TriLogDomain
  have h1 : IsOpen {p : ℝ × ℝ | 1 < Real.exp p.1 + Real.exp p.2} :=
    isOpen_lt continuous_const ((Real.continuous_exp.comp continuous_fst).add
      (Real.continuous_exp.comp continuous_snd))
  have h2 : IsOpen {p : ℝ × ℝ | Real.exp p.2 < Real.exp p.1 + 1} :=
    isOpen_lt (Real.continuous_exp.comp continuous_snd)
      ((Real.continuous_exp.comp continuous_fst).add continuous_const)
  have h3 : IsOpen {p : ℝ × ℝ | Real.exp p.1 < Real.exp p.2 + 1} :=
    isOpen_lt (Real.continuous_exp.comp continuous_fst)
      ((Real.continuous_exp.comp continuous_snd).add continuous_const)
  exact h1.inter (h2.inter h3)

/-- Explicit closed-form inverse recovering triangle angles `(A, B)` from
`(u, v) = (log(sin A / sin C), log(sin B / sin C))`. -/
noncomputable def invFreeAngles (p : ℝ × ℝ) : ℝ × ℝ :=
  let a := Real.exp p.1
  let b := Real.exp p.2
  (Real.arccos ((b ^ 2 + 1 - a ^ 2) / (2 * b)),
   Real.arccos ((a ^ 2 + 1 - b ^ 2) / (2 * a)))

lemma invFreeAngles_cos_bounds {p : ℝ × ℝ} (hp : p ∈ TriLogDomain) :
    let a := Real.exp p.1
    let b := Real.exp p.2
    (-1 : ℝ) < (b ^ 2 + 1 - a ^ 2) / (2 * b) ∧ (b ^ 2 + 1 - a ^ 2) / (2 * b) < 1 ∧
    (-1 : ℝ) < (a ^ 2 + 1 - b ^ 2) / (2 * a) ∧ (a ^ 2 + 1 - b ^ 2) / (2 * a) < 1 ∧
    (-1 : ℝ) < (a ^ 2 + b ^ 2 - 1) / (2 * a * b) ∧ (a ^ 2 + b ^ 2 - 1) / (2 * a * b) < 1 := by
  rcases hp with ⟨h1, h2, h3⟩
  set a := Real.exp p.1
  set b := Real.exp p.2
  have ha : 0 < a := Real.exp_pos p.1
  have hb : 0 < b := Real.exp_pos p.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ (by linarith)]; nlinarith
  · rw [div_lt_iff₀ (by linarith)]; nlinarith
  · rw [lt_div_iff₀ (by linarith)]; nlinarith
  · rw [div_lt_iff₀ (by linarith)]; nlinarith
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

lemma invFreeAngles_spec {p : ℝ × ℝ} (hp : p ∈ TriLogDomain) :
    let A := (invFreeAngles p).1
    let B := (invFreeAngles p).2
    0 < A ∧ 0 < B ∧ A + B < Real.pi ∧
    Real.log (Real.sin A) - Real.log (Real.sin (Real.pi - A - B)) = p.1 ∧
    Real.log (Real.sin B) - Real.log (Real.sin (Real.pi - A - B)) = p.2 := by
  set a := Real.exp p.1
  set b := Real.exp p.2
  have ha : 0 < a := Real.exp_pos p.1
  have hb : 0 < b := Real.exp_pos p.2
  obtain ⟨hA1, hA2, hB1, hB2, hC1, hC2⟩ := invFreeAngles_cos_bounds hp
  set A := Real.arccos ((b ^ 2 + 1 - a ^ 2) / (2 * b))
  set B := Real.arccos ((a ^ 2 + 1 - b ^ 2) / (2 * a))
  set C := Real.arccos ((a ^ 2 + b ^ 2 - 1) / (2 * a * b))
  have hApos : 0 < A := Real.arccos_pos.mpr hA2
  have hAlt : A < Real.pi := Real.arccos_lt_pi.mpr hA1
  have hBpos : 0 < B := Real.arccos_pos.mpr hB2
  have hBlt : B < Real.pi := Real.arccos_lt_pi.mpr hB1
  have hCpos : 0 < C := Real.arccos_pos.mpr hC2
  have hClt : C < Real.pi := Real.arccos_lt_pi.mpr hC1
  have hcA : Real.cos A = (b ^ 2 + 1 - a ^ 2) / (2 * b) :=
    Real.cos_arccos (le_of_lt hA1) (le_of_lt hA2)
  have hcB : Real.cos B = (a ^ 2 + 1 - b ^ 2) / (2 * a) :=
    Real.cos_arccos (le_of_lt hB1) (le_of_lt hB2)
  have hcC : Real.cos C = (a ^ 2 + b ^ 2 - 1) / (2 * a * b) :=
    Real.cos_arccos (le_of_lt hC1) (le_of_lt hC2)
  have hsA : 0 < Real.sin A := Real.sin_pos_of_pos_of_lt_pi hApos hAlt
  have hsB : 0 < Real.sin B := Real.sin_pos_of_pos_of_lt_pi hBpos hBlt
  have hsC : 0 < Real.sin C := Real.sin_pos_of_pos_of_lt_pi hCpos hClt
  -- Construct triangle vertices in ℝ²: O=(0,0), X=(1,0), Y=(b cos A, b sin A)
  -- Check sin A / a = sin B / b = sin C / 1 via Heron!
  set H := 4 * a ^ 2 * b ^ 2 - (a ^ 2 + b ^ 2 - 1) ^ 2
  have hH_pos : 0 < H := by
    have : H = (a + b + 1) * (a + b - 1) * (a + 1 - b) * (b + 1 - a) := by dsimp [H]; ring
    rcases hp with ⟨h1, h2, h3⟩
    rw [this]; positivity
  have hsA_sq : Real.sin A ^ 2 = H / (4 * b ^ 2) := by
    have h1 := Real.sin_sq_add_cos_sq A
    rw [hcA] at h1
    have h2 : Real.sin A ^ 2 = 1 - ((b ^ 2 + 1 - a ^ 2) / (2 * b)) ^ 2 := by linarith
    rw [h2]; dsimp [H]; field_simp [ne_of_gt hb]; ring
  have hsB_sq : Real.sin B ^ 2 = H / (4 * a ^ 2) := by
    have h1 := Real.sin_sq_add_cos_sq B
    rw [hcB] at h1
    have h2 : Real.sin B ^ 2 = 1 - ((a ^ 2 + 1 - b ^ 2) / (2 * a)) ^ 2 := by linarith
    rw [h2]; dsimp [H]; field_simp [ne_of_gt ha]; ring
  have hsC_sq : Real.sin C ^ 2 = H / (4 * a ^ 2 * b ^ 2) := by
    have h1 := Real.sin_sq_add_cos_sq C
    rw [hcC] at h1
    have h2 : Real.sin C ^ 2 = 1 - ((a ^ 2 + b ^ 2 - 1) / (2 * a * b)) ^ 2 := by linarith
    rw [h2]; dsimp [H]; field_simp [ne_of_gt ha, ne_of_gt hb]; ring
  have hsA_eq : Real.sin A = a * Real.sin C := by
    have hsq : Real.sin A ^ 2 = (a * Real.sin C) ^ 2 := by
      rw [hsA_sq, mul_pow, hsC_sq]; field_simp [ne_of_gt ha, ne_of_gt hb]
    nlinarith [hsA, mul_pos ha hsC]
  have hsB_eq : Real.sin B = b * Real.sin C := by
    have hsq : Real.sin B ^ 2 = (b * Real.sin C) ^ 2 := by
      rw [hsB_sq, mul_pow, hsC_sq]; field_simp [ne_of_gt ha, ne_of_gt hb]
    nlinarith [hsB, mul_pos hb hsC]
  -- Now prove A + B = π - C by checking cos(A + B) = -cos C and sin(A + B) = sin C!
  have hcos_AB : Real.cos (A + B) = -Real.cos C := by
    rw [Real.cos_add, hcA, hcB, hcC, hsA_eq, hsB_eq]
    have hss : a * Real.sin C * (b * Real.sin C) = a * b * Real.sin C ^ 2 := by ring
    rw [hss, hsC_sq]
    dsimp [H]; field_simp [ne_of_gt ha, ne_of_gt hb]; ring
  have hsin_AB : Real.sin (A + B) = Real.sin C := by
    rw [Real.sin_add, hsA_eq, hsB_eq, hcA, hcB]
    have h1 : a * Real.sin C * ((a ^ 2 + 1 - b ^ 2) / (2 * a)) +
        (b ^ 2 + 1 - a ^ 2) / (2 * b) * (b * Real.sin C) = Real.sin C := by
      field_simp [ne_of_gt ha, ne_of_gt hb]; ring
    exact h1
  have hAB_lt : A + B < Real.pi := by
    by_contra hge
    have hle : Real.pi ≤ A + B := not_lt.mp hge
    have hlt2 : A + B < 2 * Real.pi := by linarith
    have hsin_le : Real.sin (A + B) ≤ 0 := by
      have h1 : A + B = (A + B - Real.pi) + Real.pi := by ring
      rw [h1, Real.sin_add_pi]
      have : 0 ≤ Real.sin (A + B - Real.pi) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      linarith
    linarith
  have hC_eq : Real.pi - A - B = C := by
    have hcos_eq : Real.cos (Real.pi - A - B) = Real.cos C := by
      have h1 : Real.pi - A - B = Real.pi - (A + B) := by ring
      rw [h1, Real.cos_pi_sub, hcos_AB, neg_neg]
    exact Real.injOn_cos ⟨by linarith, by linarith⟩ ⟨le_of_lt hCpos, le_of_lt hClt⟩ hcos_eq
  refine ⟨hApos, hBpos, hAB_lt, ?_, ?_⟩
  · change Real.log (Real.sin A) - Real.log (Real.sin (Real.pi - A - B)) = p.1
    rw [hC_eq, hsA_eq, Real.log_mul (ne_of_gt ha) (ne_of_gt hsC), Real.log_exp]; ring
  · change Real.log (Real.sin B) - Real.log (Real.sin (Real.pi - A - B)) = p.2
    rw [hC_eq, hsB_eq, Real.log_mul (ne_of_gt hb) (ne_of_gt hsC), Real.log_exp]; ring

lemma invFreeAngles_log_sin_ratios {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (hAB : A + B < Real.pi) :
    let C := Real.pi - A - B
    let p : ℝ × ℝ := (Real.log (Real.sin A) - Real.log (Real.sin C),
                      Real.log (Real.sin B) - Real.log (Real.sin C))
    p ∈ TriLogDomain ∧ invFreeAngles p = (A, B) := by
  intro C p
  have hC0 : 0 < C := by dsimp [C]; linarith
  have hsA : 0 < Real.sin A := Real.sin_pos_of_pos_of_lt_pi hA (by linarith)
  have hsB : 0 < Real.sin B := Real.sin_pos_of_pos_of_lt_pi hB (by linarith)
  have hsC : 0 < Real.sin C := Real.sin_pos_of_pos_of_lt_pi hC0 (by linarith)
  have hexp1 : Real.exp p.1 = Real.sin A / Real.sin C := by
    dsimp [p]; rw [Real.exp_sub, Real.exp_log hsA, Real.exp_log hsC]
  have hexp2 : Real.exp p.2 = Real.sin B / Real.sin C := by
    dsimp [p]; rw [Real.exp_sub, Real.exp_log hsB, Real.exp_log hsC]
  -- Triangle inequality for sines of triangle angles A + B + C = π
  have hsin_tri : ∀ X Y Z : ℝ, 0 < X → 0 < Y → 0 < Z → X + Y + Z = Real.pi →
      Real.sin Z < Real.sin X + Real.sin Y := by
    intro X Y Z hX hY hZ hXYZ
    have hZeq : Z = Real.pi - (X + Y) := by linarith
    rw [hZeq, Real.sin_pi_sub, Real.sin_add]
    have hcX : Real.cos X < 1 := by
      have h1 : Real.cos X ≠ 1 := by
        intro hc1
        have hsin0 : Real.sin X = 0 := by
          have := Real.sin_sq_add_cos_sq X; rw [hc1] at this; nlinarith
        exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hX (by linarith)) hsin0
      exact lt_of_le_of_ne (Real.cos_le_one X) h1
    have hcY : Real.cos Y < 1 := by
      have h1 : Real.cos Y ≠ 1 := by
        intro hc1
        have hsin0 : Real.sin Y = 0 := by
          have := Real.sin_sq_add_cos_sq Y; rw [hc1] at this; nlinarith
        exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hY (by linarith)) hsin0
      exact lt_of_le_of_ne (Real.cos_le_one Y) h1
    have hsX := Real.sin_pos_of_pos_of_lt_pi hX (by linarith)
    have hsY := Real.sin_pos_of_pos_of_lt_pi hY (by linarith)
    nlinarith
  have hmem : p ∈ TriLogDomain := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hexp1, hexp2, ← add_div, one_lt_div hsC]
      exact hsin_tri A B C hA hB hC0 (by dsimp [C]; linarith)
    · rw [hexp1, hexp2, div_add_one (ne_of_gt hsC), div_lt_div_iff_of_pos_right hsC]
      exact hsin_tri A C B hA hC0 hB (by dsimp [C]; linarith)
    · rw [hexp1, hexp2, div_add_one (ne_of_gt hsC), div_lt_div_iff_of_pos_right hsC]
      exact hsin_tri B C A hB hC0 hA (by dsimp [C]; linarith)
  refine ⟨hmem, ?_⟩
  have hcos_law_A : ((Real.sin B / Real.sin C) ^ 2 + 1 - (Real.sin A / Real.sin C) ^ 2) /
      (2 * (Real.sin B / Real.sin C)) = Real.cos A := by
    have h1 : Real.sin C ^ 2 + Real.sin B ^ 2 - Real.sin A ^ 2 =
        2 * Real.sin B * Real.sin C * Real.cos A := by
      have hAeq : A = Real.pi - (B + C) := by dsimp [C]; linarith
      rw [hAeq, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_add, Real.sin_add]
      nlinarith [Real.sin_sq_add_cos_sq B, Real.sin_sq_add_cos_sq C]
    field_simp [ne_of_gt hsB, ne_of_gt hsC]
    nlinarith [h1]
  have hcos_law_B : ((Real.sin A / Real.sin C) ^ 2 + 1 - (Real.sin B / Real.sin C) ^ 2) /
      (2 * (Real.sin A / Real.sin C)) = Real.cos B := by
    have h1 : Real.sin C ^ 2 + Real.sin A ^ 2 - Real.sin B ^ 2 =
        2 * Real.sin A * Real.sin C * Real.cos B := by
      have hBeq : B = Real.pi - (A + C) := by dsimp [C]; linarith
      rw [hBeq, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_add, Real.sin_add]
      nlinarith [Real.sin_sq_add_cos_sq A, Real.sin_sq_add_cos_sq C]
    field_simp [ne_of_gt hsA, ne_of_gt hsC]
    nlinarith [h1]
  unfold invFreeAngles
  dsimp only
  rw [hexp1, hexp2, hcos_law_A, hcos_law_B,
      Real.arccos_cos (le_of_lt hA) (by linarith),
      Real.arccos_cos (le_of_lt hB) (by linarith)]

lemma contDiffOn_invFreeAngles : ContDiffOn ℝ ⊤ invFreeAngles TriLogDomain := by
  have h_a : ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ => Real.exp p.1) TriLogDomain :=
    (Real.contDiff_exp.comp contDiff_fst).contDiffOn
  have h_b : ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ => Real.exp p.2) TriLogDomain :=
    (Real.contDiff_exp.comp contDiff_snd).contDiffOn
  have h_f1 : ContDiffOn ℝ ⊤
      (fun p : ℝ × ℝ => (Real.exp p.2 ^ 2 + 1 - Real.exp p.1 ^ 2) / (2 * Real.exp p.2))
      TriLogDomain := by
    refine (((h_b.pow 2).add contDiffOn_const).sub (h_a.pow 2)).div
      (contDiffOn_const.mul h_b) ?_
    intro p _; exact mul_ne_zero two_ne_zero (ne_of_gt (Real.exp_pos p.2))
  have h_f2 : ContDiffOn ℝ ⊤
      (fun p : ℝ × ℝ => (Real.exp p.1 ^ 2 + 1 - Real.exp p.2 ^ 2) / (2 * Real.exp p.1))
      TriLogDomain := by
    refine (((h_a.pow 2).add contDiffOn_const).sub (h_b.pow 2)).div
      (contDiffOn_const.mul h_a) ?_
    intro p _; exact mul_ne_zero two_ne_zero (ne_of_gt (Real.exp_pos p.1))
  have h_arc : ContDiffOn ℝ ⊤ Real.arccos (Set.Ioo (-1) 1) := by
    intro x hx
    exact (Real.contDiffAt_arccos (ne_of_gt hx.1) (ne_of_lt hx.2)).contDiffWithinAt
  have h1 : ContDiffOn ℝ ⊤ (fun p => (invFreeAngles p).1) TriLogDomain := by
    refine h_arc.comp h_f1 ?_
    intro p hp
    obtain ⟨hA1, hA2, _⟩ := invFreeAngles_cos_bounds hp
    exact ⟨hA1, hA2⟩
  have h2 : ContDiffOn ℝ ⊤ (fun p => (invFreeAngles p).2) TriLogDomain := by
    refine h_arc.comp h_f2 ?_
    intro p hp
    obtain ⟨_, _, hB1, hB2, _⟩ := invFreeAngles_cos_bounds hp
    exact ⟨hB1, hB2⟩
  exact h1.prodMk h2

end PlanarAngleRealizability
