module

public import PlanarAngleRealizability.Defs
public import PlanarAngleRealizability.TrigGeom
public import PlanarAngleRealizability.SinglePoint
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

@[expose] public section

/-!
# Adjacent-Angle Sums and the Signed Single-Point Equations (`C10`)

Proves `single_point_equations_iff_adjacent_sums`: for every `N ≥ 3` and every reference
configuration with no three collinear points, each vertex has a counterclockwise listing of
its `N - 1` rays, and for every choice of such listings and every table `θ : AngleData N`
(no bounds on `θ` are assumed) the adjacent-angle sums hold at every vertex if and only if
`θ` satisfies the signed rows `(S)` of the reference chirotope.

1. `ccwTurn_*`, `uVec_add_ccwTurn`, `IsRayCycle.*`: turns between listed rays lie in `(0, 2π)`, avoid `π`, and add.
2. `exists_isRayCycle`: sorting polar angles gives a listing at every vertex.
3. `adjacent_sums_iff_additive*`: the adjacent sums say that the lifted angles
   (`x` for a turn below `π`, `2π - x` for a turn above `π`) add along the listing.
4. `signedRow_*`: a signed row does not depend on the order of its three neighbors, and
   for three rays in counterclockwise order it says that the lifted angles add.
-/

open scoped BigOperators

namespace PlanarAngleRealizability

/-! ### Counterclockwise turns -/

lemma ccwTurn_mem {N : ℕ} {p : Fin N → ℝ × ℝ} (hp : NoThreeCollinear p) {i j k : Fin N}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    0 < ccwTurn p i j k ∧ ccwTurn p i j k < 2 * Real.pi ∧ ccwTurn p i j k ≠ Real.pi := by
  have h := realizedAngle_pos_and_lt_pi (hp i j k hij hik hjk)
  unfold ccwTurn
  split_ifs
  · exact ⟨h.1, by linarith [h.2, Real.pi_pos], ne_of_lt h.2⟩
  · exact ⟨by linarith [h.2, Real.pi_pos], by linarith [h.1], fun h' => by linarith [h.2]⟩

lemma ccwTurn_lt_pi_iff {N : ℕ} {p : Fin N → ℝ × ℝ} (hp : NoThreeCollinear p) {i j k : Fin N}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ccwTurn p i j k < Real.pi ↔ 0 < det2 (sub2 (p j) (p i)) (sub2 (p k) (p i)) := by
  have h := realizedAngle_pos_and_lt_pi (hp i j k hij hik hjk)
  unfold ccwTurn
  split_ifs with hd
  · exact ⟨fun _ => hd, fun _ => h.2⟩
  · exact ⟨fun h' => absurd h' (not_lt.mpr (by linarith [h.2])), fun h' => absurd h' hd⟩

lemma ccwTurn_swap {N : ℕ} {p : Fin N → ℝ × ℝ} (hp : NoThreeCollinear p) {i j k : Fin N}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ccwTurn p i k j = 2 * Real.pi - ccwTurn p i j k := by
  have hne := hp i j k hij hik hjk
  have ha := det2_anticomm (sub2 (p j) (p i)) (sub2 (p k) (p i))
  unfold ccwTurn
  rw [realizedAngle_symm p i k j]
  rcases lt_or_gt_of_ne hne with h | h
  · rw [if_pos (by linarith), if_neg (by linarith)]; ring
  · rw [if_neg (by linarith), if_pos h]

/-- Turning the unit ray to `j` by `ccwTurn p i j k` gives the unit ray to `k`. -/
lemma uVec_add_ccwTurn {N : ℕ} {p : Fin N → ℝ × ℝ} (hp : NoThreeCollinear p) {i j k : Fin N}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {φ : ℝ}
    (hφ : uVec φ = unit2 (sub2 (p j) (p i))) :
    uVec (φ + ccwTurn p i j k) = unit2 (sub2 (p k) (p i)) := by
  have hne := hp i j k hij hik hjk
  have hcosR := cos_realizedAngle hne
  have hsinR := sin_realizedAngle hne
  have hu0 := normSq2_uVec φ
  set u := sub2 (p j) (p i)
  set v := sub2 (p k) (p i)
  have hcos : Real.cos (ccwTurn p i j k) = dot2 (unit2 u) (unit2 v) := by
    rw [dot2_unit2, ← hcosR]
    unfold ccwTurn
    split_ifs
    · rfl
    · exact Real.cos_two_pi_sub _
  have hsin : Real.sin (ccwTurn p i j k) = det2 (unit2 u) (unit2 v) := by
    rw [det2_unit2]
    unfold ccwTurn
    split_ifs with hd
    · rw [hsinR, abs_of_pos hd]
    · rw [Real.sin_two_pi_sub, hsinR, abs_of_neg (lt_of_le_of_ne (not_lt.mp hd) hne)]
      ring
  rw [← hφ] at hcos hsin
  unfold uVec at hφ ⊢
  unfold dot2 uVec at hcos
  unfold det2 uVec at hsin
  have hsq := Real.sin_sq_add_cos_sq φ
  rw [Real.cos_add, Real.sin_add, hcos, hsin]
  ext
  · simp only
    linear_combination (unit2 v).1 * hsq
  · simp only
    linear_combination (unit2 v).2 * hsq

lemma exists_polar {N : ℕ} {p : Fin N → ℝ × ℝ} (hp : NoThreeCollinear p) {i j k : Fin N}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ φ : ℝ, uVec φ = unit2 (sub2 (p j) (p i)) :=
  exists_uVec_of_normSq2_eq_one
    (normSq2_unit2 (ne_zero_of_det2_ne_zero_left (hp i j k hij hik hjk)))

/-- A lift of the turn that lies in `(0, 2π)` is the turn. -/
lemma ccwTurn_eq_of_uVec {N : ℕ} {p : Fin N → ℝ × ℝ} (hp : NoThreeCollinear p) {i j k : Fin N}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {φ ψ : ℝ}
    (hφ : uVec φ = unit2 (sub2 (p j) (p i))) (hψ : uVec ψ = unit2 (sub2 (p k) (p i)))
    (h0 : 0 < ψ - φ) (h1 : ψ - φ < 2 * Real.pi) :
    ccwTurn p i j k = ψ - φ := by
  have hm := ccwTurn_mem hp hij hik hjk
  have h := uVec_add_ccwTurn hp hij hik hjk hφ
  rw [← hψ, uVec_eq_iff] at h
  obtain ⟨z, hz⟩ := h
  have hpi := Real.pi_pos
  have hz1 : (z : ℝ) < 1 := by
    by_contra hc
    nlinarith [not_lt.mp hc, hm.1]
  have hz2 : (-1 : ℝ) < z := by
    by_contra hc
    nlinarith [not_lt.mp hc, hm.2.1]
  have hz0 : z = 0 := by
    have a : z < 1 := by exact_mod_cast hz1
    have b : -1 < z := by exact_mod_cast hz2
    omega
  rw [hz0] at hz
  simp only [Int.cast_zero, mul_zero] at hz
  linarith

/-- Turns add when the first turn is the smaller one. -/
lemma ccwTurn_add {N : ℕ} {p : Fin N → ℝ × ℝ} (hp : NoThreeCollinear p) {i j k l : Fin N}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (h : ccwTurn p i j k < ccwTurn p i j l) :
    ccwTurn p i j l = ccwTurn p i j k + ccwTurn p i k l := by
  obtain ⟨φ, hφ⟩ := exists_polar hp hij hik hjk
  have hk := uVec_add_ccwTurn hp hij hik hjk hφ
  have hl := uVec_add_ccwTurn hp hij hil hjl hφ
  have h1 := ccwTurn_mem hp hij hik hjk
  have h2 := ccwTurn_mem hp hij hil hjl
  have := ccwTurn_eq_of_uVec hp hik hil hkl hk hl (by linarith) (by linarith [h1.1, h2.2.1])
  linarith

/-- Rays in counterclockwise order `j, k, l` have increasing turns from `j`. -/
lemma ccwTurn_lt_of_ccw {N : ℕ} {p : Fin N → ℝ × ℝ} (hp : NoThreeCollinear p) {i j k l : Fin N}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (h : IsCCWTripleAt p i j k l) : ccwTurn p i j k < ccwTurn p i j l := by
  have sgn : ∀ {a b : Fin N}, i ≠ a → i ≠ b → a ≠ b →
      (ccwTurn p i a b < Real.pi ∧ chirotope p i a b = 1) ∨
        (Real.pi < ccwTurn p i a b ∧ chirotope p i a b = -1) := by
    intro a b ha hb hab
    have hne := hp i a b ha hb hab
    have hiff := ccwTurn_lt_pi_iff hp ha hb hab
    unfold chirotope
    rcases lt_or_gt_of_ne hne with hd | hd
    · exact Or.inr ⟨lt_of_le_of_ne (not_lt.mp fun h' => hd.not_gt (hiff.mp h'))
        (ccwTurn_mem hp ha hb hab).2.2.symm, by rw [if_neg hd.not_gt, if_pos hd]⟩
    · exact Or.inl ⟨hiff.mpr hd, by rw [if_pos hd]⟩
  have m1 := ccwTurn_mem hp hij hik hjk
  have m3 := ccwTurn_mem hp hij hil hjl
  have hs := ccwTurn_swap hp hij hil hjl
  have hs' := ccwTurn_swap hp hik hil hkl
  unfold IsCCWTripleAt at h
  rcases lt_trichotomy (ccwTurn p i j k) (ccwTurn p i j l) with h' | h' | h'
  · exact h'
  · obtain ⟨φ, hφ⟩ := exists_polar hp hij hik hjk
    have hk := uVec_add_ccwTurn hp hij hik hjk hφ
    have hl := uVec_add_ccwTurn hp hij hil hjl hφ
    have hd := hp i k l hik hil hkl
    have h0 := det2_unit2 (sub2 (p k) (p i)) (sub2 (p l) (p i))
    rw [← hk, ← hl, h', det2_self] at h0
    exact absurd h0.symm (div_ne_zero hd (mul_pos
      (norm2_pos_of_ne_zero (ne_zero_of_det2_ne_zero_left hd))
      (norm2_pos_of_ne_zero (ne_zero_of_det2_ne_zero_right hd))).ne')
  · have ha := ccwTurn_add hp hij hil hik hjl hjk hkl.symm h'
    exfalso
    rcases sgn hij hik hjk with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;>
      rcases sgn hik hil hkl with ⟨a2, b2⟩ | ⟨a2, b2⟩ <;>
      rcases sgn hil hij hjl.symm with ⟨a3, b3⟩ | ⟨a3, b3⟩ <;>
      rw [b1, b2, b3] at h <;> linarith

/-! ### Ray listings -/

namespace IsRayCycle

variable {N : ℕ} {p : Fin N → ℝ × ℝ} {i : Fin N} {ray : ℕ → Fin N}

lemma ray_mod (h : IsRayCycle p i ray) (t : ℕ) : ray (t % (N - 1)) = ray t :=
  Function.Periodic.map_mod_nat (f := ray) h.2.1 t

lemma ray_ne (h : IsRayCycle p i ray) (hN : 3 ≤ N) {s t : ℕ} (hst : s < t)
    (hts : t < s + (N - 1)) : ray s ≠ ray t := by
  have hinj : Set.InjOn ray (Finset.range (N - 1) : Set ℕ) := by
    apply Finset.injOn_of_surjOn_of_card_le (t := Finset.univ.erase i)
    · intro t _
      simpa using h.1 t
    · intro j hj
      obtain ⟨t, ht, rfl⟩ := h.2.2.1 j (by simpa using hj)
      exact ⟨t, by simpa using ht, rfl⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        Finset.card_range]
  intro heq
  rw [← h.ray_mod s, ← h.ray_mod t] at heq
  have hpos : 0 < N - 1 := by omega
  have hmod := hinj (by simpa using Nat.mod_lt s hpos) (by simpa using Nat.mod_lt t hpos) heq
  have hdvd : (N - 1) ∣ t - s := (Nat.modEq_iff_dvd' hst.le).mp hmod
  have := Nat.le_of_dvd (by omega) hdvd
  omega

lemma turn_add (h : IsRayCycle p i ray) (hp : NoThreeCollinear p) (hN : 3 ≤ N) {s t u : ℕ}
    (hst : s < t) (htu : t < u) (hus : u < s + (N - 1)) :
    ccwTurn p i (ray s) (ray u) =
      ccwTurn p i (ray s) (ray t) + ccwTurn p i (ray t) (ray u) :=
  ccwTurn_add hp (h.1 s).symm (h.1 t).symm (h.1 u).symm (h.ray_ne hN hst (by omega))
    (h.ray_ne hN (by omega) hus) (h.ray_ne hN htu (by omega)) (h.2.2.2 s t u hst htu hus)

end IsRayCycle

/-- Every vertex of a noncollinear configuration with at least three points has a
counterclockwise listing of its rays. -/
lemma exists_isRayCycle {N : ℕ} (hN : 3 ≤ N) {p : Fin N → ℝ × ℝ} (hp : NoThreeCollinear p)
    (i : Fin N) : ∃ ray : ℕ → Fin N, IsRayCycle p i ray := by
  have hpi := Real.pi_pos
  have h2pi : (0 : ℝ) < 2 * Real.pi := by linarith
  have hpos : 0 < N - 1 := by omega
  let e := neEquivFinPred i
  -- polar angles in `[0, 2π)`
  have hpol : ∀ a : Fin (N - 1), ∃ φ : ℝ, (0 ≤ φ ∧ φ < 2 * Real.pi) ∧
      uVec φ = unit2 (sub2 (p (e.symm a).1) (p i)) := by
    intro a
    obtain ⟨b, hb⟩ : ∃ b : Fin (N - 1), b ≠ a := by
      by_cases ha : a = ⟨0, hpos⟩
      · exact ⟨⟨1, by omega⟩, by rw [ha]; simp [Fin.ext_iff]⟩
      · exact ⟨⟨0, hpos⟩, fun h => ha h.symm⟩
    have hab : (e.symm a).1 ≠ (e.symm b).1 := fun h =>
      hb (e.symm.injective (Subtype.ext h)).symm
    obtain ⟨φ, hφ⟩ := exists_polar hp (e.symm a).2.symm (e.symm b).2.symm hab
    refine ⟨toIcoMod h2pi 0 φ, ?_, ?_⟩
    · have := toIcoMod_mem_Ico h2pi 0 φ
      rw [zero_add] at this
      exact this
    · rw [← hφ, uVec_eq_iff]
      refine ⟨toIcoDiv h2pi 0 φ, ?_⟩
      have := toIcoMod_add_toIcoDiv_zsmul h2pi 0 φ
      rw [zsmul_eq_mul] at this
      linarith
  choose f hf hfu using hpol
  have hinj : Function.Injective f := by
    intro a b hab
    by_contra hne
    have hab' : (e.symm a).1 ≠ (e.symm b).1 := fun h =>
      hne (e.symm.injective (Subtype.ext h))
    have hd := hp i _ _ (e.symm a).2.symm (e.symm b).2.symm hab'
    have h1 := det2_unit2 (sub2 (p (e.symm a).1) (p i)) (sub2 (p (e.symm b).1) (p i))
    rw [← hfu a, ← hfu b, hab, det2_self] at h1
    have hn1 := norm2_pos_of_ne_zero (ne_zero_of_det2_ne_zero_left hd)
    have hn2 := norm2_pos_of_ne_zero (ne_zero_of_det2_ne_zero_right hd)
    exact (div_ne_zero hd (mul_pos hn1 hn2).ne') h1.symm
  let σ := Tuple.sort f
  have hmono : StrictMono (f ∘ σ) :=
    (Tuple.monotone_sort f).strictMono_of_injective (hinj.comp σ.injective)
  let q : ℕ → Fin (N - 1) := fun t => σ ⟨t % (N - 1), Nat.mod_lt t hpos⟩
  let ray : ℕ → Fin N := fun t => (e.symm (q t)).1
  let Φ : ℕ → ℝ := fun t => f (q t) + 2 * Real.pi * ((t / (N - 1) : ℕ) : ℝ)
  have hΦu : ∀ t, uVec (Φ t) = unit2 (sub2 (p (ray t)) (p i)) := by
    intro t
    rw [← hfu (q t), uVec_eq_iff]
    refine ⟨-((t / (N - 1) : ℕ) : ℤ), ?_⟩
    simp only [Φ]
    rw [Int.cast_neg, Int.cast_natCast]
    ring
  have hΦmono : ∀ s t, s < t → Φ s < Φ t := by
    intro s t hst
    have hdiv : s / (N - 1) ≤ t / (N - 1) := Nat.div_le_div_right hst.le
    simp only [Φ]
    rcases Nat.eq_or_lt_of_le hdiv with h | h
    · rw [h]
      have hlt : s % (N - 1) < t % (N - 1) := by
        have h1 := Nat.div_add_mod s (N - 1)
        have h2 := Nat.div_add_mod t (N - 1)
        rw [h] at h1
        omega
      have := hmono (a := ⟨s % (N - 1), Nat.mod_lt s hpos⟩)
        (b := ⟨t % (N - 1), Nat.mod_lt t hpos⟩) hlt
      simp only [Function.comp] at this
      linarith
    · have h' : ((s / (N - 1) : ℕ) : ℝ) + 1 ≤ ((t / (N - 1) : ℕ) : ℝ) := by exact_mod_cast h
      have h1 := (hf (q s)).2
      have h2 := (hf (q t)).1
      nlinarith
  have hq : ∀ t, q (t + (N - 1)) = q t := by
    intro t
    simp only [q, Nat.add_mod_right]
  have hΦper : ∀ t, Φ (t + (N - 1)) = Φ t + 2 * Real.pi := by
    intro t
    simp only [Φ, hq, Nat.add_div_right t hpos]
    push_cast
    ring
  have hrne : ∀ t, ray t ≠ i := fun t => (e.symm (q t)).2
  have hray_ne : ∀ s t, s < t → t < s + (N - 1) → ray s ≠ ray t := by
    intro s t hst hts heq
    have h1 : q s = q t := e.symm.injective (Subtype.ext heq)
    have h2 : s % (N - 1) = t % (N - 1) := by
      have := σ.injective h1
      simpa [Fin.ext_iff] using this
    have hdvd : (N - 1) ∣ t - s := (Nat.modEq_iff_dvd' hst.le).mp h2
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have hturn : ∀ s t, s < t → t < s + (N - 1) →
      ccwTurn p i (ray s) (ray t) = Φ t - Φ s := by
    intro s t hst hts
    refine ccwTurn_eq_of_uVec hp (hrne s).symm (hrne t).symm (hray_ne s t hst hts)
      (hΦu s) (hΦu t) (by linarith [hΦmono s t hst]) ?_
    have := hΦmono t (s + (N - 1)) hts
    rw [hΦper] at this
    linarith
  refine ⟨ray, hrne, ?_, ?_, ?_⟩
  · intro t
    simp only [ray, hq]
  · intro j hj
    let a := σ.symm (e ⟨j, hj⟩)
    refine ⟨a.1, a.2, ?_⟩
    have hqa : q a.1 = e ⟨j, hj⟩ := by
      have : (⟨a.1 % (N - 1), Nat.mod_lt a.1 hpos⟩ : Fin (N - 1)) = a :=
        Fin.ext (Nat.mod_eq_of_lt a.2)
      simp only [q]
      rw [this]
      exact σ.apply_symm_apply _
    simp only [ray, hqa, OrderIso.symm_apply_apply]
  · intro s t u hst htu hus
    rw [hturn s t hst (by omega), hturn s u (by omega) hus]
    linarith [hΦmono t u htu]

/-! ### Additivity of the lifted angles -/

section Additive

variable {m : ℕ} {x T D : ℕ → ℕ → ℝ}

/-- Beyond a gap larger than `π`, all turns up to the next copy of the gap are below `π`. -/
lemma turn_lt_pi_after_gap
    (hT0 : ∀ s t, s < t → t < s + m → 0 < T s t ∧ T s t < 2 * Real.pi)
    (hadd : ∀ s t u, s < t → t < u → u < s + m → T s u = T s t + T t u)
    (hTper : ∀ s t, s < t → t < s + m → T t (s + m) = 2 * Real.pi - T s t)
    {g : ℕ} (hg : Real.pi < T g (g + 1)) {s t : ℕ} (hgs : g < s) (hst : s < t)
    (htg : t ≤ g + m) : T s t < Real.pi := by
  have hs : Real.pi < T g s := by
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hgs) with h | h
    · rw [← h]; exact hg
    · rw [hadd g (g + 1) s (by omega) h (by omega)]
      linarith [(hT0 (g + 1) s h (by omega)).1]
  rcases Nat.eq_or_lt_of_le htg with h | h
  · rw [h, hTper g s hgs (by omega)]
    linarith
  · have h1 := hadd g s t hgs hst h
    have h2 := (hT0 g t (by omega) h).2
    linarith

lemma arc_split (x : ℕ → ℕ → ℝ) (s a b : ℕ) :
    ∑ k ∈ Finset.range (a + b), x (s + k) (s + k + 1) =
      ∑ k ∈ Finset.range a, x (s + k) (s + k + 1) +
        ∑ k ∈ Finset.range b, x (s + a + k) (s + a + k + 1) := by
  rw [Finset.sum_range_add]
  simp only [Nat.add_assoc]

/-- If the lifted angles add, the adjacent sums hold. -/
lemma adjacent_sums_of_additive (hm : 2 ≤ m)
    (hT0 : ∀ s t, s < t → t < s + m → 0 < T s t ∧ T s t < 2 * Real.pi)
    (hadd : ∀ s t u, s < t → t < u → u < s + m → T s u = T s t + T t u)
    (hTper : ∀ s t, s < t → t < s + m → T t (s + m) = 2 * Real.pi - T s t)
    (hxper : ∀ s t, s < t → t < s + m → x t (s + m) = x s t)
    (hne : ∀ s t, s < t → t < s + m → T s t ≠ Real.pi)
    (hD1 : ∀ s t, T s t < Real.pi → D s t = x s t)
    (hD2 : ∀ s t, Real.pi < T s t → D s t = 2 * Real.pi - x s t)
    (hD : ∀ s t u, s < t → t < u → u < s + m → D s u = D s t + D t u) :
    (∀ g, Real.pi < T g (g + 1) → ∀ s t, g < s → s + 1 < t → t ≤ g + m →
      x s t = ∑ k ∈ Finset.range (t - s), x (s + k) (s + k + 1)) ∧
    ((∀ g, ¬ Real.pi < T g (g + 1)) →
      ∑ k ∈ Finset.range m, x (0 + k) (0 + k + 1) = 2 * Real.pi ∧
      ∀ s n, 2 ≤ n → n + 2 ≤ m → T s (s + n) < Real.pi →
        x s (s + n) = ∑ k ∈ Finset.range n, x (s + k) (s + k + 1)) := by
  have harc : ∀ s n, 1 ≤ n → n < m →
      D s (s + n) = ∑ k ∈ Finset.range n, D (s + k) (s + k + 1) := by
    intro s n hn
    induction n, hn using Nat.le_induction with
    | base => intro _; simp
    | succ n hn ih =>
      intro hlt
      rw [Finset.sum_range_succ, ← ih (by omega)]
      exact hD s (s + n) (s + n + 1) (by omega) (by omega) (by omega)
  constructor
  · intro g hg s t hgs hst htg
    have hlt : ∀ a b, g < a → a < b → b ≤ g + m → D a b = x a b := fun a b ha hab hb =>
      hD1 a b (turn_lt_pi_after_gap hT0 hadd hTper hg ha hab hb)
    have h := harc s (t - s) (by omega) (by omega)
    rw [show s + (t - s) = t by omega] at h
    rw [← hlt s t hgs (by omega) htg, h]
    refine Finset.sum_congr rfl fun k hk => ?_
    have := Finset.mem_range.mp hk
    exact hlt _ _ (by omega) (by omega) (by omega)
  · intro hng
    have hcons : ∀ a, D a (a + 1) = x a (a + 1) := fun a =>
      hD1 _ _ (lt_of_le_of_ne (not_lt.mp (hng a)) (hne a (a + 1) (by omega) (by omega)))
    constructor
    · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      have h := harc 0 n (by omega) (by omega)
      rw [Finset.sum_range_succ]
      simp only [hcons] at h
      rw [← h]
      have hl := hcons (0 + n)
      have hp1 := hTper 0 (0 + n) (by omega) (by omega)
      have hp2 := hxper 0 (0 + n) (by omega) (by omega)
      rw [show 0 + (n + 1) = 0 + n + 1 by omega] at hp1 hp2
      have hlt : T (0 + n) (0 + n + 1) < Real.pi :=
        lt_of_le_of_ne (not_lt.mp (hng (0 + n))) (hne _ _ (by omega) (by omega))
      rw [hD2 0 (0 + n) (by linarith), hp2]
      ring
    · intro s n hn hnm hlt
      have h := harc s n (by omega) (by omega)
      simp only [hcons] at h
      rw [← h, hD1 _ _ hlt]

/-- If the adjacent sums hold, the lifted angles add on some full window of the listing. -/
lemma additive_of_adjacent_sums (hm : 2 ≤ m)
    (hT0 : ∀ s t, s < t → t < s + m → 0 < T s t ∧ T s t < 2 * Real.pi)
    (hadd : ∀ s t u, s < t → t < u → u < s + m → T s u = T s t + T t u)
    (hTper : ∀ s t, s < t → t < s + m → T t (s + m) = 2 * Real.pi - T s t)
    (hxper : ∀ s t, s < t → t < s + m → x t (s + m) = x s t)
    (hne : ∀ s t, s < t → t < s + m → T s t ≠ Real.pi)
    (hD1 : ∀ s t, T s t < Real.pi → D s t = x s t)
    (hD2 : ∀ s t, Real.pi < T s t → D s t = 2 * Real.pi - x s t)
    (hgap : ∀ g, Real.pi < T g (g + 1) → ∀ s t, g < s → s + 1 < t → t ≤ g + m →
      x s t = ∑ k ∈ Finset.range (t - s), x (s + k) (s + k + 1))
    (hnogap : (∀ g, ¬ Real.pi < T g (g + 1)) →
      ∑ k ∈ Finset.range m, x (0 + k) (0 + k + 1) = 2 * Real.pi ∧
      ∀ s n, 2 ≤ n → n + 2 ≤ m → T s (s + n) < Real.pi →
        x s (s + n) = ∑ k ∈ Finset.range n, x (s + k) (s + k + 1)) :
    ∃ a, ∀ s t u, a ≤ s → s < t → t < u → u < a + m → D s u = D s t + D t u := by
  -- it is enough that every lifted angle in the window is the sum of the consecutive angles
  have key : ∀ a, (∀ s n, a ≤ s → 1 ≤ n → s + n < a + m →
      D s (s + n) = ∑ k ∈ Finset.range n, x (s + k) (s + k + 1)) →
      ∀ s t u, a ≤ s → s < t → t < u → u < a + m → D s u = D s t + D t u := by
    intro a h s t u has hst htu hu
    obtain ⟨b, rfl⟩ : ∃ b, t = s + b := ⟨t - s, by omega⟩
    obtain ⟨c, rfl⟩ : ∃ c, u = s + b + c := ⟨u - (s + b), by omega⟩
    rw [h s b has (by omega) (by omega), h (s + b) c (by omega) (by omega) hu,
      ← arc_split, ← h s (b + c) has (by omega) (by omega), Nat.add_assoc]
  by_cases hg : ∃ g, Real.pi < T g (g + 1)
  · obtain ⟨g, hg⟩ := hg
    refine ⟨g + 1, key (g + 1) ?_⟩
    intro s n hs hn hsn
    rw [hD1 _ _ (turn_lt_pi_after_gap hT0 hadd hTper hg (by omega) (by omega) (by omega))]
    rcases Nat.eq_or_lt_of_le hn with h | h
    · rw [← h]; simp
    · have := hgap g hg s (s + n) (by omega) (by omega) (by omega)
      rwa [Nat.add_sub_cancel_left] at this
  · have hng : ∀ g, ¬ Real.pi < T g (g + 1) := not_exists.mp hg
    obtain ⟨htot, hpair⟩ := hnogap hng
    have hlt1 : ∀ a, T a (a + 1) < Real.pi := fun a =>
      lt_of_le_of_ne (not_lt.mp (hng a)) (hne a (a + 1) (by omega) (by omega))
    -- the full consecutive sum does not depend on its starting ray
    have hfull : ∀ s, ∑ k ∈ Finset.range m, x (s + k) (s + k + 1) = 2 * Real.pi := by
      intro s
      induction s with
      | zero => exact htot
      | succ s ih =>
        have h1 := arc_split x s 1 m
        have h2 := arc_split x s m 1
        rw [Nat.add_comm 1 m, h2, ih] at h1
        have h3 : x (s + m) (s + m + 1) = x s (s + 1) := by
          have a := hxper s (s + 1) (by omega) (by omega)
          have b := hxper (s + 1) (s + m) (by omega) (by omega)
          rw [show s + 1 + m = s + m + 1 by omega] at b
          rw [b, a]
        simp only [Finset.sum_range_one, Nat.add_zero] at h1
        linarith
    -- turns below `π`
    have hsmall : ∀ s n, 1 ≤ n → n < m → T s (s + n) < Real.pi →
        x s (s + n) = ∑ k ∈ Finset.range n, x (s + k) (s + k + 1) := by
      intro s n hn hnm hlt
      rcases Nat.eq_or_lt_of_le hn with h | h
      · rw [← h]; simp
      · refine hpair s n h ?_ hlt
        by_contra hc
        have h1 := hTper s (s + n) (by omega) (by omega)
        have h2 := hlt1 (s + n)
        rw [show s + n + 1 = s + m by omega] at h2
        linarith
    refine ⟨0, key 0 ?_⟩
    intro s n _ hn hsn
    have hnm : n < m := by omega
    rcases lt_or_gt_of_ne (hne s (s + n) (by omega) (by omega)) with h | h
    · rw [hD1 _ _ h, hsmall s n hn hnm h]
    · have h1 := hTper s (s + n) (by omega) (by omega)
      have h2 := hxper s (s + n) (by omega) (by omega)
      have h3 := hsmall (s + n) (m - n) (by omega) (by omega)
        (by rw [show s + n + (m - n) = s + m by omega]; linarith)
      rw [show s + n + (m - n) = s + m by omega] at h3
      have h4 := arc_split x s n (m - n)
      rw [show n + (m - n) = m by omega, hfull s] at h4
      rw [hD2 _ _ h, ← h2, h3]
      linarith

end Additive

/-! ### Signed rows -/

/-- The row `(S)` at vertex `i` for the neighbors `j, k, l`, in the given order. -/
def SignedRow {N : ℕ} (χ : Fin N → Fin N → Fin N → ℝ) (θ : AngleData N)
    (i j k l : Fin N) : Prop :=
  χ i j k * angleAt θ i j k + χ i k l * angleAt θ i k l + χ i l j * angleAt θ i l j =
    if χ i j k = χ i k l ∧ χ i k l = χ i l j then 2 * Real.pi * χ i j k else 0

lemma signedRow_rotate {N : ℕ} {χ : Fin N → Fin N → Fin N → ℝ} {θ : AngleData N}
    {i j k l : Fin N} (h : SignedRow χ θ i j k l) : SignedRow χ θ i k l j := by
  unfold SignedRow at h ⊢
  by_cases hc : χ i j k = χ i k l ∧ χ i k l = χ i l j
  · rw [if_pos hc] at h
    have h' : 2 * Real.pi * χ i j k = 2 * Real.pi * χ i k l := by rw [hc.1]
    rw [if_pos ⟨hc.2, (hc.1.trans hc.2).symm⟩]
    linarith
  · rw [if_neg hc] at h
    rw [if_neg (fun h' => hc ⟨(h'.1.trans h'.2).symm, h'.1⟩)]
    linarith

lemma signedRow_swap {N : ℕ} {χ : Fin N → Fin N → Fin N → ℝ} (hχ : IsAltSign χ)
    {θ : AngleData N} {i j k l : Fin N} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (h : SignedRow χ θ i j k l) : SignedRow χ θ i k j l := by
  unfold SignedRow at h ⊢
  rw [hχ.2.1 i j k hij hik hjk, hχ.2.1 i l j hil hij hjl.symm, hχ.2.1 i k l hik hil hkl,
    angleAt_symm θ i k j, angleAt_symm θ i j l, angleAt_symm θ i l k]
  by_cases hc : χ i j k = χ i k l ∧ χ i k l = χ i l j
  · rw [if_pos hc] at h
    rw [if_pos ⟨by rw [hc.1, hc.2], by rw [hc.2]⟩]
    linarith
  · rw [if_neg hc] at h
    rw [if_neg (fun h' => hc
      ⟨by linarith [h'.1, h'.2], by linarith [h'.2]⟩)]
    linarith

/-- A row whose neighbors are sorted by an injective key gives the row in any order. -/
lemma signedRow_of_sorted {N : ℕ} {χ : Fin N → Fin N → Fin N → ℝ} (hχ : IsAltSign χ)
    {θ : AngleData N} {i : Fin N} {α : Type} [LinearOrder α] {f : α → Fin N}
    (hf : ∀ a, i ≠ f a) {P : α → Prop} (hinj : ∀ a b, P a → P b → a ≠ b → f a ≠ f b)
    (h : ∀ a b c, P a → P b → P c → a < b → b < c → SignedRow χ θ i (f a) (f b) (f c))
    {a b c : α} (ha : P a) (hb : P b) (hc : P c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    SignedRow χ θ i (f a) (f b) (f c) := by
  have sw : ∀ {a b c : α}, P a → P b → P c → a ≠ b → a ≠ c → b ≠ c →
      SignedRow χ θ i (f a) (f b) (f c) → SignedRow χ θ i (f b) (f a) (f c) :=
    fun {a b c} ha hb hc hab hac hbc h' =>
      signedRow_swap hχ (hf a) (hf b) (hf c) (hinj a b ha hb hab) (hinj a c ha hc hac)
        (hinj b c hb hc hbc) h'
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hbc with h2 | h2 <;>
    rcases lt_or_gt_of_ne hac with h3 | h3
  · exact h a b c ha hb hc h1 h2
  · exact absurd (h1.trans h2) (not_lt.mpr h3.le)
  · exact signedRow_rotate (sw ha hc hb hac hab hbc.symm (h a c b ha hc hb h3 h2))
  · exact signedRow_rotate (h c a b hc ha hb h3 h1)
  · exact sw hb ha hc hab.symm hbc hac (h b a c hb ha hc h1 h3)
  · exact signedRow_rotate (signedRow_rotate (h b c a hb hc ha h2 h3))
  · exact absurd (h2.trans h1) (not_lt.mpr h3.le)
  · exact signedRow_rotate (signedRow_rotate
      (sw hc hb ha hbc.symm hac.symm hab.symm (h c b a hc hb ha h2 h1)))

lemma chirotope_eq_ite_turn {N : ℕ} {p : Fin N → ℝ × ℝ} (hp : NoThreeCollinear p)
    {i j k : Fin N} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    chirotope p i j k = if ccwTurn p i j k < Real.pi then 1 else -1 := by
  have hne := hp i j k hij hik hjk
  unfold chirotope
  by_cases h : 0 < det2 (sub2 (p j) (p i)) (sub2 (p k) (p i))
  · rw [if_pos h, if_pos ((ccwTurn_lt_pi_iff hp hij hik hjk).mpr h)]
  · rw [if_neg h, if_pos (lt_of_le_of_ne (not_lt.mp h) hne),
      if_neg (fun h' => h ((ccwTurn_lt_pi_iff hp hij hik hjk).mp h'))]

/-- Angle lifted to `(0, 2π)`: the table entry for a turn below `π`, and `2π` minus the
table entry for a turn above `π`. -/
noncomputable def liftedAngle {N : ℕ} (p : Fin N → ℝ × ℝ) (θ : AngleData N)
    (i j k : Fin N) : ℝ :=
  if ccwTurn p i j k < Real.pi then angleAt θ i j k else 2 * Real.pi - angleAt θ i j k

/-- For three rays in counterclockwise order the signed row says that lifted angles add. -/
lemma signedRow_iff_lifted_add {N : ℕ} {p : Fin N → ℝ × ℝ} (hp : NoThreeCollinear p)
    (θ : AngleData N) {i j k l : Fin N} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hT : ccwTurn p i j l = ccwTurn p i j k + ccwTurn p i k l) :
    SignedRow (chirotope p) θ i j k l ↔
      liftedAngle p θ i j l = liftedAngle p θ i j k + liftedAngle p θ i k l := by
  have m1 := ccwTurn_mem hp hij hik hjk
  have m2 := ccwTurn_mem hp hik hil hkl
  have m3 := ccwTurn_mem hp hij hil hjl
  unfold SignedRow liftedAngle
  rw [chirotope_eq_ite_turn hp hij hik hjk, chirotope_eq_ite_turn hp hik hil hkl,
    chirotope_eq_ite_turn hp hil hij hjl.symm, ccwTurn_swap hp hij hil hjl,
    angleAt_symm θ i l j]
  rcases lt_or_gt_of_ne m1.2.2 with h1 | h1 <;> rcases lt_or_gt_of_ne m2.2.2 with h2 | h2 <;>
    rcases lt_or_gt_of_ne m3.2.2 with h3 | h3
  · have h3' : ¬ 2 * Real.pi - ccwTurn p i j l < Real.pi := not_lt.mpr (by linarith)
    rw [if_pos h1, if_pos h2, if_neg h3', if_pos h1, if_pos h2, if_pos h3]
    norm_num
    constructor <;> intro h <;> linarith
  · have h3' : 2 * Real.pi - ccwTurn p i j l < Real.pi := by linarith
    rw [if_pos h1, if_pos h2, if_pos h3', if_pos h1, if_pos h2, if_neg h3.not_gt]
    norm_num
    constructor <;> intro h <;> linarith
  · exact absurd h3 (not_lt.mpr (by linarith [m1.1]))
  · have h3' : 2 * Real.pi - ccwTurn p i j l < Real.pi := by linarith
    rw [if_pos h1, if_neg h2.not_gt, if_pos h3', if_pos h1, if_neg h2.not_gt,
      if_neg h3.not_gt]
    norm_num
    constructor <;> intro h <;> linarith
  · exact absurd h3 (not_lt.mpr (by linarith [m2.1]))
  · have h3' : 2 * Real.pi - ccwTurn p i j l < Real.pi := by linarith
    rw [if_neg h1.not_gt, if_pos h2, if_pos h3', if_neg h1.not_gt, if_pos h2,
      if_neg h3.not_gt]
    norm_num
    constructor <;> intro h <;> linarith
  · exact absurd h3 (not_lt.mpr (by linarith))
  · exact absurd m3.2.1 (not_lt.mpr (by linarith))

/-! ### The equivalence -/

/-- At one vertex, for any counterclockwise listing of its rays, the adjacent sums hold if
and only if every signed row at that vertex holds. -/
lemma adjacentSums_iff_signedRows {N : ℕ} (hN : 3 ≤ N) {p : Fin N → ℝ × ℝ}
    (hp : NoThreeCollinear p) (θ : AngleData N) {i : Fin N} {ray : ℕ → Fin N}
    (hr : IsRayCycle p i ray) :
    SatisfiesAdjacentSums p θ i ray ↔
      ∀ j k l : Fin N, i ≠ j → i ≠ k → i ≠ l → j < k → k < l →
        SignedRow (chirotope p) θ i j k l := by
  have halt := chirotope_isAltSign hp
  have hm : 2 ≤ N - 1 := by omega
  have hi : ∀ t, i ≠ ray t := fun t => (hr.1 t).symm
  have hmem : ∀ s t, s < t → t < s + (N - 1) →
      0 < ccwTurn p i (ray s) (ray t) ∧ ccwTurn p i (ray s) (ray t) < 2 * Real.pi ∧
        ccwTurn p i (ray s) (ray t) ≠ Real.pi := fun s t hst hts =>
    ccwTurn_mem hp (hi s) (hi t) (hr.ray_ne hN hst hts)
  have hT0 : ∀ s t, s < t → t < s + (N - 1) →
      0 < ccwTurn p i (ray s) (ray t) ∧ ccwTurn p i (ray s) (ray t) < 2 * Real.pi :=
    fun s t hst hts => ⟨(hmem s t hst hts).1, (hmem s t hst hts).2.1⟩
  have hne : ∀ s t, s < t → t < s + (N - 1) → ccwTurn p i (ray s) (ray t) ≠ Real.pi :=
    fun s t hst hts => (hmem s t hst hts).2.2
  have hadd : ∀ s t u, s < t → t < u → u < s + (N - 1) →
      ccwTurn p i (ray s) (ray u) =
        ccwTurn p i (ray s) (ray t) + ccwTurn p i (ray t) (ray u) :=
    fun s t u hst htu hus => hr.turn_add hp hN hst htu hus
  have hswap : ∀ s t, s < t → t < s + (N - 1) →
      ccwTurn p i (ray t) (ray s) = 2 * Real.pi - ccwTurn p i (ray s) (ray t) :=
    fun s t hst hts => ccwTurn_swap hp (hi s) (hi t) (hr.ray_ne hN hst hts)
  have hTper : ∀ s t, s < t → t < s + (N - 1) →
      ccwTurn p i (ray t) (ray (s + (N - 1))) =
        2 * Real.pi - ccwTurn p i (ray s) (ray t) := by
    intro s t hst hts
    rw [hr.2.1 s, hswap s t hst hts]
  have hxper : ∀ s t, s < t → t < s + (N - 1) →
      angleAt θ i (ray t) (ray (s + (N - 1))) = angleAt θ i (ray s) (ray t) := by
    intro s t _ _
    rw [hr.2.1 s, angleAt_symm]
  have hD1 : ∀ s t, ccwTurn p i (ray s) (ray t) < Real.pi →
      liftedAngle p θ i (ray s) (ray t) = angleAt θ i (ray s) (ray t) :=
    fun s t h => if_pos h
  have hD2 : ∀ s t, Real.pi < ccwTurn p i (ray s) (ray t) →
      liftedAngle p θ i (ray s) (ray t) = 2 * Real.pi - angleAt θ i (ray s) (ray t) :=
    fun s t h => if_neg h.not_gt
  have hrow : ∀ s t u, s < t → t < u → u < s + (N - 1) →
      (SignedRow (chirotope p) θ i (ray s) (ray t) (ray u) ↔
        liftedAngle p θ i (ray s) (ray u) =
          liftedAngle p θ i (ray s) (ray t) + liftedAngle p θ i (ray t) (ray u)) :=
    fun s t u hst htu hus =>
      signedRow_iff_lifted_add hp θ (hi s) (hi t) (hi u) (hr.ray_ne hN hst (by omega))
        (hr.ray_ne hN (by omega) hus) (hr.ray_ne hN htu (by omega)) (hadd s t u hst htu hus)
  constructor
  · intro hA j k l hij hik hil hjk hkl
    obtain ⟨a, ha⟩ := additive_of_adjacent_sums (m := N - 1)
      (x := fun s t => angleAt θ i (ray s) (ray t))
      (T := fun s t => ccwTurn p i (ray s) (ray t))
      (D := fun s t => liftedAngle p θ i (ray s) (ray t))
      hm hT0 hadd hTper hxper hne hD1 hD2 hA.1
      (fun hng => ⟨(hA.2 hng).1, fun s n h2 hnm hlt => (hA.2 hng).2 s n h2 hnm (by
        rw [hswap s (s + n) (by omega) (by omega)]; linarith)⟩)
    -- every neighbor appears in the window starting at `a`
    have hwin : ∀ b, b ≠ i → ∃ t, (a ≤ t ∧ t < a + (N - 1)) ∧ ray t = b := by
      intro b hb
      obtain ⟨t, ht, rfl⟩ := hr.2.2.1 b hb
      have hpos : 0 < N - 1 := by omega
      refine ⟨a + (t + (N - 1) - a % (N - 1)) % (N - 1),
        ⟨by omega, by have := Nat.mod_lt (t + (N - 1) - a % (N - 1)) hpos; omega⟩, ?_⟩
      rw [← hr.ray_mod, ← hr.ray_mod t]
      congr 1
      have h1 := Nat.mod_lt a hpos
      have h2 := Nat.div_add_mod a (N - 1)
      rw [Nat.add_mod_mod]
      have h3 : a + (t + (N - 1) - a % (N - 1)) = t + (N - 1) * (a / (N - 1) + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [h3, Nat.add_mul_mod_self_left]
    obtain ⟨s, hs, rfl⟩ := hwin j hij.symm
    obtain ⟨t, ht, rfl⟩ := hwin k hik.symm
    obtain ⟨u, hu, rfl⟩ := hwin l hil.symm
    refine signedRow_of_sorted halt hi (P := fun t => a ≤ t ∧ t < a + (N - 1)) ?_ ?_ hs ht hu
      (fun h => hjk.ne (by rw [h])) (fun h => (hjk.trans hkl).ne (by rw [h]))
      (fun h => hkl.ne (by rw [h]))
    · intro b c hb hc hbc
      rcases lt_or_gt_of_ne hbc with h | h
      · exact hr.ray_ne hN h (by omega)
      · exact (hr.ray_ne hN h (by omega)).symm
    · intro b c d hb hc hd hbc hcd
      exact (hrow b c d hbc hcd (by omega)).mpr (ha b c d hb.1 hbc hcd hd.2)
  · intro hS
    have hall : ∀ s t u, s < t → t < u → u < s + (N - 1) →
        liftedAngle p θ i (ray s) (ray u) =
          liftedAngle p θ i (ray s) (ray t) + liftedAngle p θ i (ray t) (ray u) := by
      intro s t u hst htu hus
      refine (hrow s t u hst htu hus).mp ?_
      let f : {j : Fin N // j ≠ i} → Fin N := Subtype.val
      exact signedRow_of_sorted (f := f) (P := fun _ => True) halt (fun a => a.2.symm)
        (fun a b _ _ h h' => h (Subtype.ext h'))
        (fun a b c _ _ _ hab hbc => hS a.1 b.1 c.1 a.2.symm b.2.symm c.2.symm hab hbc)
        (a := ⟨ray s, hr.1 s⟩) (b := ⟨ray t, hr.1 t⟩) (c := ⟨ray u, hr.1 u⟩)
        trivial trivial trivial
        (fun h => hr.ray_ne hN hst (by omega) (congrArg Subtype.val h))
        (fun h => hr.ray_ne hN (hst.trans htu) hus (congrArg Subtype.val h))
        (fun h => hr.ray_ne hN htu (by omega) (congrArg Subtype.val h))
    have h := adjacent_sums_of_additive (m := N - 1)
      (x := fun s t => angleAt θ i (ray s) (ray t))
      (T := fun s t => ccwTurn p i (ray s) (ray t))
      (D := fun s t => liftedAngle p θ i (ray s) (ray t))
      hm hT0 hadd hTper hxper hne hD1 hD2 hall
    refine ⟨h.1, fun hng => ⟨(h.2 hng).1, fun s n h2 hnm hlt => (h.2 hng).2 s n h2 hnm ?_⟩⟩
    rw [hswap s (s + n) (by omega) (by omega)] at hlt
    show ccwTurn p i (ray s) (ray (s + n)) < Real.pi
    linarith

/-- **The two forms of the single-point equations (`C10`).** Let `N ≥ 3` and let `p_ref` have
no three collinear points. Every vertex has a counterclockwise listing of its `N - 1` rays, and
for every choice of such listings and every table `θ` (no bounds on `θ` are assumed), `θ` has
the adjacent-angle sums of the reference at every vertex if and only if `θ` satisfies the signed
rows `(S)` of the reference chirotope. For `N = 3` both sides are empty conditions. -/
theorem single_point_equations_iff_adjacent_sums {N : ℕ} (hN : 3 ≤ N)
    (p_ref : Fin N → ℝ × ℝ) (hp : NoThreeCollinear p_ref) :
    (∀ i : Fin N, ∃ ray : ℕ → Fin N, IsRayCycle p_ref i ray) ∧
    ∀ ray : Fin N → ℕ → Fin N, (∀ i, IsRayCycle p_ref i (ray i)) →
      ∀ θ : AngleData N,
        (∀ i, SatisfiesAdjacentSums p_ref θ i (ray i)) ↔ SatisfiesS (chirotope p_ref) θ := by
  refine ⟨exists_isRayCycle hN hp, fun ray hr θ => ?_⟩
  constructor
  · intro h i j k l hij hik hil hjk hkl
    exact (adjacentSums_iff_signedRows hN hp θ (hr i)).mp (h i) j k l hij hik hil hjk hkl
  · intro h i
    exact (adjacentSums_iff_signedRows hN hp θ (hr i)).mpr
      (fun j k l hij hik hil hjk hkl => h i j k l hij hik hil hjk hkl)

end PlanarAngleRealizability
