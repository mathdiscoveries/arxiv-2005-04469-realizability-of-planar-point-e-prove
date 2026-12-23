module

public import PlanarAngleRealizability.TrigGeom
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Single-Point Linear System, Reconstruction, and Pivot Cycle-Space Criterion

Proves Theorem 1(1) (`theorem1_part1_reference_conjecture`) and Theorem 1(2)
(`theorem1_part2_pivot_cycle_span`), both for `N ≥ 3`:
- `chirotope` is alternating and every configuration with no three collinear points satisfies `(S)`,
  `(T)`, `(5)`/`(F)`;
- for any alternating `χ` (without assuming realizability) and any table with angles in `(0, π)`,
  `(S) + (T_r)` constructs aligned ray angles `α_{ij}`, proves `(T)`, and makes all hub choices on
  each four-set equivalent;
- when the pivot tests also pass, reconstruction via log-radii and SAS gives a realization with
  `chirotope p = χ`;
- cycle space of `K_W` has dimension `C(N - 2, 2)`, star basis through `s ∈ W`, and on a reference
  branch a non-spanning `J` admits false positives with angles in `(0, π)` arbitrarily close to
  every realizable table, via `invStarAngle`.
-/

open scoped BigOperators

namespace PlanarAngleRealizability

/-! ### Chirotope and Realization Necessity -/

lemma chirotope_isAltSign {N : ℕ} {p : Fin N → ℝ × ℝ} (hp : NoThreeCollinear p) :
    IsAltSign (chirotope p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j k hij hik hjk
    have hdet := hp i j k hij hik hjk
    unfold chirotope
    rcases lt_or_gt_of_ne hdet with hlt | hgt
    · rw [if_neg (not_lt_of_gt hlt), if_pos hlt]; right; rfl
    · rw [if_pos hgt]; left; rfl
  · intro i j k hij hik hjk
    have hdet := hp i j k hij hik hjk
    have hsw := det2_triangle_swap (p i) (p j) (p k)
    unfold chirotope
    rcases lt_or_gt_of_ne hdet with hlt | hgt
    · have hgt' : 0 < det2 (sub2 (p k) (p i)) (sub2 (p j) (p i)) := by linarith
      rw [if_pos hgt', if_neg (not_lt_of_gt hlt), if_pos hlt]; norm_num
    · have hlt' : det2 (sub2 (p k) (p i)) (sub2 (p j) (p i)) < 0 := by linarith
      rw [if_neg (not_lt_of_gt hlt'), if_pos hlt', if_pos hgt]
  · intro i j k hij hik hjk
    have hcyc := det2_triangle_cyclic (p i) (p j) (p k)
    unfold chirotope
    rw [← hcyc]

lemma chirotope_eq_one_iff {N : ℕ} {p : Fin N → ℝ × ℝ} {i j k : Fin N}
    (hdet : det2 (sub2 (p j) (p i)) (sub2 (p k) (p i)) ≠ 0) :
    chirotope p i j k = 1 ↔ 0 < det2 (sub2 (p j) (p i)) (sub2 (p k) (p i)) := by
  unfold chirotope
  rcases lt_or_gt_of_ne hdet with hlt | hgt
  · rw [if_neg (not_lt_of_gt hlt), if_pos hlt]
    constructor <;> intro h <;> linarith
  · rw [if_pos hgt]
    simp [hgt]

lemma chirotope_eq_neg_one_iff {N : ℕ} {p : Fin N → ℝ × ℝ} {i j k : Fin N}
    (hdet : det2 (sub2 (p j) (p i)) (sub2 (p k) (p i)) ≠ 0) :
    chirotope p i j k = -1 ↔ det2 (sub2 (p j) (p i)) (sub2 (p k) (p i)) < 0 := by
  unfold chirotope
  rcases lt_or_gt_of_ne hdet with hlt | hgt
  · rw [if_neg (not_lt_of_gt hlt), if_pos hlt]
    simp [hlt]
  · rw [if_pos hgt]
    constructor <;> intro h <;> linarith

lemma altSign_swap_first_two {N : ℕ} {χ : Fin N → Fin N → Fin N → ℝ}
    (hχ : IsAltSign χ) {i j k : Fin N} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    χ j i k = -χ i j k := by
  have h1 := hχ.2.2 j i k hij.symm hjk hik
  have h2 := hχ.2.1 i k j hik hij hjk.symm
  linarith

lemma altSign_cyclic2 {N : ℕ} {χ : Fin N → Fin N → Fin N → ℝ}
    (hχ : IsAltSign χ) {i j k : Fin N} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    χ k i j = χ i j k :=
  (hχ.2.2 k i j hik.symm hjk.symm hij).symm

/-- Helper: an integer multiple of `2π` strictly inside `(-2π, 2π)` is `0`. -/
lemma eq_zero_of_int_mul_two_pi {x : ℝ} {m : ℤ}
    (hx : x = 2 * Real.pi * m) (hlo : -(2 * Real.pi) < x) (hhi : x < 2 * Real.pi) :
    x = 0 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hm1 : (-1 : ℝ) < (m : ℝ) := by nlinarith
  have hm2 : (m : ℝ) < 1 := by nlinarith
  have hm1' : (-1 : ℤ) < m := by exact_mod_cast hm1
  have hm2' : m < (1 : ℤ) := by exact_mod_cast hm2
  have hm0 : m = 0 := by omega
  rw [hx, hm0]; simp

lemma eq_two_pi_of_int_mul_two_pi {x : ℝ} {m : ℤ}
    (hx : x = 2 * Real.pi * m) (hlo : 0 < x) (hhi : x < 4 * Real.pi) :
    x = 2 * Real.pi := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hm1 : (0 : ℝ) < (m : ℝ) := by nlinarith
  have hm2 : (m : ℝ) < 2 := by nlinarith
  have hm1' : (0 : ℤ) < m := by exact_mod_cast hm1
  have hm2' : m < (2 : ℤ) := by exact_mod_cast hm2
  have hm1eq : m = 1 := by omega
  rw [hx, hm1eq]; ring

lemma eq_neg_two_pi_of_int_mul_two_pi {x : ℝ} {m : ℤ}
    (hx : x = 2 * Real.pi * m) (hlo : -(4 * Real.pi) < x) (hhi : x < 0) :
    x = -(2 * Real.pi) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hm1 : (-2 : ℝ) < (m : ℝ) := by nlinarith
  have hm2 : (m : ℝ) < 0 := by nlinarith
  have hm1' : (-2 : ℤ) < m := by exact_mod_cast hm1
  have hm2' : m < (0 : ℤ) := by exact_mod_cast hm2
  have hm1eq : m = -1 := by omega
  rw [hx, hm1eq]; ring

/-- Every noncollinear planar configuration satisfies `(S)` for its own chirotope. -/
lemma realizedTable_satisfiesS {N : ℕ} {p : Fin N → ℝ × ℝ} (hp : NoThreeCollinear p) :
    SatisfiesS (chirotope p) (realizedTable p) := by
  intro i j k l hij hik hil hjk hkl
  have hjl : j < l := lt_trans hjk hkl
  have hne : ∀ a : Fin N, a ≠ i → sub2 (p a) (p i) ≠ (0, 0) := by
    intro a hai
    by_cases haj : a = j
    · rw [haj]; exact ne_zero_of_det2_ne_zero_left (hp i j k hij hik (ne_of_lt hjk))
    · exact ne_zero_of_det2_ne_zero_right (hp i j a hij hai.symm (fun h => haj h.symm))
  have hphi : ∀ a : Fin N, a ≠ i → ∃ φ : ℝ, uVec φ = unit2 (sub2 (p a) (p i)) := fun a hai =>
    exists_uVec_of_normSq2_eq_one (normSq2_unit2 (hne a hai))
  obtain ⟨φj, hφj⟩ := hphi j hij.symm
  obtain ⟨φk, hφk⟩ := hphi k hik.symm
  obtain ⟨φl, hφl⟩ := hphi l hil.symm
  have hturn : ∀ (a b : Fin N) (φa φb : ℝ),
      i ≠ a → i ≠ b → a ≠ b →
      uVec φa = unit2 (sub2 (p a) (p i)) → uVec φb = unit2 (sub2 (p b) (p i)) →
      ∃ m : ℤ, φb - φa = chirotope p i a b * angleAt (realizedTable p) i a b + 2 * Real.pi * m := by
    intro a b φa φb hia hib hab hfa hfb
    have hdet := hp i a b hia hib hab
    have hna := norm2_pos_of_ne_zero (hne a hia.symm)
    have hnb := norm2_pos_of_ne_zero (hne b hib.symm)
    have hdetu : det2 (uVec φa) (uVec φb) ≠ 0 := by
      rw [hfa, hfb, det2_unit2]
      exact div_ne_zero hdet (mul_ne_zero (ne_of_gt hna) (ne_of_gt hnb))
    obtain ⟨m, hm⟩ := polar_diff_of_det2_ne_zero hdetu
    have hsgn : (if 0 < det2 (uVec φa) (uVec φb) then (1 : ℝ) else -1) = chirotope p i a b := by
      have hpos_iff : 0 < det2 (uVec φa) (uVec φb) ↔ 0 < det2 (sub2 (p a) (p i)) (sub2 (p b) (p i)) := by
        rw [hfa, hfb, det2_unit2, div_pos_iff_of_pos_right (mul_pos hna hnb)]
      unfold chirotope
      rcases lt_or_gt_of_ne hdet with hlt | hgt
      · rw [if_neg (mt hpos_iff.mp (not_lt_of_gt hlt)), if_neg (not_lt_of_gt hlt), if_pos hlt]
      · rw [if_pos (hpos_iff.mpr hgt), if_pos hgt]
    have hang : Real.arccos (dot2 (uVec φa) (uVec φb)) = angleAt (realizedTable p) i a b := by
      rw [hfa, hfb, dot2_unit2, angleAt_realizedTable p hia hib hab]
      rfl
    rw [hsgn, hang] at hm
    exact ⟨m, hm⟩
  obtain ⟨m1, hm1⟩ := hturn j k φj φk hij hik (ne_of_lt hjk) hφj hφk
  obtain ⟨m2, hm2⟩ := hturn k l φk φl hik hil (ne_of_lt hkl) hφk hφl
  obtain ⟨m3, hm3⟩ := hturn l j φl φj hil hij (ne_of_lt hjl).symm hφl hφj
  set cjk := chirotope p i j k
  set ckl := chirotope p i k l
  set clj := chirotope p i l j
  set tjk := angleAt (realizedTable p) i j k
  set tkl := angleAt (realizedTable p) i k l
  set tlj := angleAt (realizedTable p) i l j
  have hval := realizedTable_valid hp
  have htjk0 := hval.pos hij hik (ne_of_lt hjk)
  have htjk1 := hval.lt_pi hij hik (ne_of_lt hjk)
  have htkl0 := hval.pos hik hil (ne_of_lt hkl)
  have htkl1 := hval.lt_pi hik hil (ne_of_lt hkl)
  have htlj0 := hval.pos hil hij (ne_of_lt hjl).symm
  have htlj1 := hval.lt_pi hil hij (ne_of_lt hjl).symm
  have halt := chirotope_isAltSign hp
  have hcj : cjk = 1 ∨ cjk = -1 := halt.1 i j k hij hik (ne_of_lt hjk)
  have hck : ckl = 1 ∨ ckl = -1 := halt.1 i k l hik hil (ne_of_lt hkl)
  have hcl : clj = 1 ∨ clj = -1 := halt.1 i l j hil hij (ne_of_lt hjl).symm
  have hsum : cjk * tjk + ckl * tkl + clj * tlj = 2 * Real.pi * (-(m1 + m2 + m3) : ℤ) := by
    push_cast; linarith
  dsimp only
  rcases hcj with h1 | h1 <;> rcases hck with h2 | h2 <;> rcases hcl with h3 | h3
  · rw [if_pos ⟨by rw [h1, h2], by rw [h2, h3]⟩]
    have hval' := eq_two_pi_of_int_mul_two_pi hsum (by rw [h1, h2, h3]; linarith)
      (by rw [h1, h2, h3]; linarith)
    rw [hval', h1, mul_one]
  · rw [if_neg (by intro ⟨_, h⟩; linarith)]
    exact eq_zero_of_int_mul_two_pi hsum (by rw [h1, h2, h3]; linarith)
      (by rw [h1, h2, h3]; linarith)
  · rw [if_neg (by intro ⟨h, _⟩; linarith)]
    exact eq_zero_of_int_mul_two_pi hsum (by rw [h1, h2, h3]; linarith)
      (by rw [h1, h2, h3]; linarith)
  · rw [if_neg (by intro ⟨h, _⟩; linarith)]
    exact eq_zero_of_int_mul_two_pi hsum (by rw [h1, h2, h3]; linarith)
      (by rw [h1, h2, h3]; linarith)
  · rw [if_neg (by intro ⟨h, _⟩; linarith)]
    exact eq_zero_of_int_mul_two_pi hsum (by rw [h1, h2, h3]; linarith)
      (by rw [h1, h2, h3]; linarith)
  · rw [if_neg (by intro ⟨h, _⟩; linarith)]
    exact eq_zero_of_int_mul_two_pi hsum (by rw [h1, h2, h3]; linarith)
      (by rw [h1, h2, h3]; linarith)
  · rw [if_neg (by intro ⟨_, h⟩; linarith)]
    exact eq_zero_of_int_mul_two_pi hsum (by rw [h1, h2, h3]; linarith)
      (by rw [h1, h2, h3]; linarith)
  · rw [if_pos ⟨by rw [h1, h2], by rw [h2, h3]⟩]
    have hval' := eq_neg_two_pi_of_int_mul_two_pi hsum (by rw [h1, h2, h3]; linarith)
      (by rw [h1, h2, h3]; linarith)
    rw [hval', h1]; ring

/-- Every noncollinear planar configuration satisfies `(T)` (triangle angle sums equal `π`). -/
lemma realizedTable_satisfiesT {N : ℕ} {p : Fin N → ℝ × ℝ} (hp : NoThreeCollinear p) :
    SatisfiesT (realizedTable p) := by
  intro i j k hij hik hjk
  have hdet_i := hp i j k hij hik hjk
  have hdet_j := hp j k i hjk hij.symm hik.symm
  have hdet_k := hp k i j hik.symm hjk.symm hij
  have hne_ij := ne_zero_of_det2_ne_zero_left hdet_i
  have hne_ik := ne_zero_of_det2_ne_zero_right hdet_i
  have hne_jk := ne_zero_of_det2_ne_zero_left hdet_j
  obtain ⟨αij, hαij⟩ := exists_uVec_of_normSq2_eq_one (normSq2_unit2 hne_ij)
  obtain ⟨αjk, hαjk⟩ := exists_uVec_of_normSq2_eq_one (normSq2_unit2 hne_jk)
  obtain ⟨αki, hαki⟩ := exists_uVec_of_normSq2_eq_one
    (normSq2_unit2 (ne_zero_of_det2_ne_zero_left hdet_k))
  have hopp : ∀ (a b : Fin N) (φ : ℝ),
      uVec φ = unit2 (sub2 (p b) (p a)) → uVec (φ + Real.pi) = unit2 (sub2 (p a) (p b)) := by
    intro a b φ hφ
    have h1 : uVec (φ + Real.pi) = (-(uVec φ).1, -(uVec φ).2) := by
      unfold uVec; rw [Real.cos_add_pi, Real.sin_add_pi]
    rw [h1, hφ]
    unfold unit2
    rw [norm2_sub2_comm (p a) (p b)]
    unfold sub2
    ext <;> dsimp only <;> ring
  have hαji := hopp i j αij hαij
  have hαkj := hopp j k αjk hαjk
  have hαik := hopp k i αki hαki
  have hturn : ∀ (a b c : Fin N) (φ1 φ2 : ℝ),
      a ≠ b → a ≠ c → b ≠ c →
      uVec φ1 = unit2 (sub2 (p b) (p a)) → uVec φ2 = unit2 (sub2 (p c) (p a)) →
      ∃ m : ℤ, φ2 - φ1 = chirotope p a b c * angleAt (realizedTable p) a b c + 2 * Real.pi * m := by
    intro a b c φ1 φ2 hab hac hbc hf1 hf2
    have hd := hp a b c hab hac hbc
    have hna := norm2_pos_of_ne_zero (ne_zero_of_det2_ne_zero_left hd)
    have hnb := norm2_pos_of_ne_zero (ne_zero_of_det2_ne_zero_right hd)
    have hdu : det2 (uVec φ1) (uVec φ2) ≠ 0 := by
      rw [hf1, hf2, det2_unit2]
      exact div_ne_zero hd (mul_ne_zero (ne_of_gt hna) (ne_of_gt hnb))
    obtain ⟨m, hm⟩ := polar_diff_of_det2_ne_zero hdu
    have hsgn : (if 0 < det2 (uVec φ1) (uVec φ2) then (1 : ℝ) else -1) = chirotope p a b c := by
      have hpos_iff : 0 < det2 (uVec φ1) (uVec φ2) ↔ 0 < det2 (sub2 (p b) (p a)) (sub2 (p c) (p a)) := by
        rw [hf1, hf2, det2_unit2, div_pos_iff_of_pos_right (mul_pos hna hnb)]
      unfold chirotope
      rcases lt_or_gt_of_ne hd with hlt | hgt
      · rw [if_neg (mt hpos_iff.mp (not_lt_of_gt hlt)), if_neg (not_lt_of_gt hlt), if_pos hlt]
      · rw [if_pos (hpos_iff.mpr hgt), if_pos hgt]
    have hang : Real.arccos (dot2 (uVec φ1) (uVec φ2)) = angleAt (realizedTable p) a b c := by
      rw [hf1, hf2, dot2_unit2, angleAt_realizedTable p hab hac hbc]; rfl
    rw [hsgn, hang] at hm
    exact ⟨m, hm⟩
  obtain ⟨m1, hm1⟩ := hturn i j k αij (αki + Real.pi) hij hik hjk hαij hαik
  obtain ⟨m2, hm2⟩ := hturn j k i αjk (αij + Real.pi) hjk hij.symm hik.symm hαjk hαji
  obtain ⟨m3, hm3⟩ := hturn k i j αki (αjk + Real.pi) hik.symm hjk.symm hij hαki hαkj
  have halt := chirotope_isAltSign hp
  have hc2 : chirotope p j k i = chirotope p i j k := halt.2.2 i j k hij hik hjk
  have hc3 : chirotope p k i j = chirotope p i j k := altSign_cyclic2 halt hij hik hjk
  rw [hc2, angleAt_symm (realizedTable p) j k i] at hm2
  rw [hc3] at hm3
  set s := angleAt (realizedTable p) i j k + angleAt (realizedTable p) j i k +
    angleAt (realizedTable p) k i j
  have hval := realizedTable_valid hp
  have hs0 : 0 < s := by
    dsimp [s]
    linarith [hval.pos hij hik hjk, hval.pos hij.symm hjk hik, hval.pos hik.symm hjk.symm hij]
  have hs3 : s < 3 * Real.pi := by
    dsimp [s]
    linarith [hval.lt_pi hij hik hjk, hval.lt_pi hij.symm hjk hik, hval.lt_pi hik.symm hjk.symm hij]
  rcases halt.1 i j k hij hik hjk with hpos | hneg
  · have hm : s - Real.pi = 2 * Real.pi * ((1 - m1 - m2 - m3 : ℤ) : ℝ) := by
      push_cast; rw [hpos] at hm1 hm2 hm3; dsimp [s]; linarith
    have h0 := eq_zero_of_int_mul_two_pi hm (by linarith) (by linarith)
    linarith
  · have hm : s - Real.pi = 2 * Real.pi * ((m1 + m2 + m3 - 2 : ℤ) : ℝ) := by
      push_cast; rw [hneg] at hm1 hm2 hm3; dsimp [s]; linarith
    have h0 := eq_zero_of_int_mul_two_pi hm (by linarith) (by linarith)
    linarith

lemma realizedTable_satisfiesTr {N : ℕ} {p : Fin N → ℝ × ℝ} (hp : NoThreeCollinear p) (r : Fin N) :
    SatisfiesTr r (realizedTable p) := by
  intro j k hjr hkr hjk
  exact realizedTable_satisfiesT hp r j k hjr.symm hkr.symm hjk

lemma sineLogF_eq_zero_iff_sineRatioProd {N : ℕ} {θ : AngleData N} (hθ : IsValidAngleData θ)
    {a b c d' : Fin N} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d')
    (hbc : b ≠ c) (hbd : b ≠ d') (hcd : c ≠ d') :
    sineLogF θ a b c d' = 0 ↔ sineRatioProd θ a b c d' = 0 := by
  have hs1 := hθ.sin_pos hab.symm hbc hac
  have hs2 := hθ.sin_pos hab.symm hbd had
  have hs3 := hθ.sin_pos hac.symm hcd had
  have hs4 := hθ.sin_pos hac.symm hbc.symm hab
  have hs5 := hθ.sin_pos had.symm hbd.symm hab
  have hs6 := hθ.sin_pos had.symm hcd.symm hac
  have hP_pos : 0 < (Real.sin (angleAt θ b a c) / Real.sin (angleAt θ b a d')) *
      (Real.sin (angleAt θ c a d') / Real.sin (angleAt θ c a b)) *
      (Real.sin (angleAt θ d' a b) / Real.sin (angleAt θ d' a c)) := by
    positivity
  have hlog : sineLogF θ a b c d' =
      Real.log ((Real.sin (angleAt θ b a c) / Real.sin (angleAt θ b a d')) *
        (Real.sin (angleAt θ c a d') / Real.sin (angleAt θ c a b)) *
        (Real.sin (angleAt θ d' a b) / Real.sin (angleAt θ d' a c))) := by
    unfold sineLogF sineLogY
    rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_div (ne_of_gt hs1) (ne_of_gt hs2),
        Real.log_div (ne_of_gt hs3) (ne_of_gt hs4),
        Real.log_div (ne_of_gt hs5) (ne_of_gt hs6)]
    ring
  rw [hlog, Real.log_eq_zero]
  unfold sineRatioProd
  constructor
  · intro h
    rcases h with h0 | h1 | hneg
    · linarith
    · linarith
    · linarith
  · intro h; right; left; linarith

lemma realizedTable_sineLogF_eq_zero {N : ℕ} {p : Fin N → ℝ × ℝ} (hp : NoThreeCollinear p)
    {a b c d' : Fin N} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d')
    (hbc : b ≠ c) (hbd : b ≠ d') (hcd : c ≠ d') :
    sineLogF (realizedTable p) a b c d' = 0 := by
  have hy : ∀ x y : Fin N, a ≠ x → a ≠ y → x ≠ y →
      sineLogY (realizedTable p) a x y =
        Real.log (norm2 (sub2 (p y) (p a))) - Real.log (norm2 (sub2 (p x) (p a))) := by
    intro x y hax hay hxy
    have hval := realizedTable_valid hp
    have hsx := hval.sin_pos hax.symm hxy hay
    have hsy := hval.sin_pos hay.symm hxy.symm hax
    have hnx := norm2_pos_of_ne_zero (ne_zero_of_det2_ne_zero_left (hp a x y hax hay hxy))
    have hny := norm2_pos_of_ne_zero (ne_zero_of_det2_ne_zero_right (hp a x y hax hay hxy))
    rw [angleAt_realizedTable p hax.symm hxy hay] at hsx
    rw [angleAt_realizedTable p hay.symm hxy.symm hax] at hsy
    have hlaw2 := planar_law_of_sines (hp x y a hxy hax.symm hay.symm)
    rw [realizedAngle_symm p x y a, realizedAngle_symm p y x a] at hlaw2
    have hmul : norm2 (sub2 (p y) (p a)) * Real.sin (realizedAngle p y a x) =
        norm2 (sub2 (p x) (p a)) * Real.sin (realizedAngle p x a y) := by
      rwa [div_eq_div_iff (ne_of_gt hsx) (ne_of_gt hsy)] at hlaw2
    have hlog := congrArg Real.log hmul
    rw [Real.log_mul (ne_of_gt hny) (ne_of_gt hsy),
        Real.log_mul (ne_of_gt hnx) (ne_of_gt hsx)] at hlog
    unfold sineLogY
    rw [angleAt_realizedTable p hax.symm hxy hay, angleAt_realizedTable p hay.symm hxy.symm hax]
    linarith
  unfold sineLogF
  rw [hy b c hab hac hbc, hy c d' hac had hcd, hy d' b had hab hbd.symm]
  ring

/-! ### From `(S)` + `(T_r)` to Aligned Ray Angles and `(T)` -/

/-- `(S)` holds for arbitrary distinct `(j, k, l)` (not just `j < k < l`) modulo `2π`,
i.e., in `Real.Angle`. -/
lemma satisfiesS_angle {N : ℕ} {χ : Fin N → Fin N → Fin N → ℝ} {θ : AngleData N}
    (hχ : IsAltSign χ) (hS : SatisfiesS χ θ)
    {i j k l : Fin N} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    ((χ i j k * angleAt θ i j k + χ i k l * angleAt θ i k l +
        χ i l j * angleAt θ i l j : ℝ) : Real.Angle) = 0 := by
  have hord : ∀ a b c : Fin N, i ≠ a → i ≠ b → i ≠ c → a < b → b < c →
      ((χ i a b * angleAt θ i a b + χ i b c * angleAt θ i b c +
          χ i c a * angleAt θ i c a : ℝ) : Real.Angle) = 0 := by
    intro a b c hia hib hic hab hbc
    have h := hS i a b c hia hib hic hab hbc
    dsimp only at h
    rw [h]
    split_ifs
    · rcases hχ.1 i a b hia hib (ne_of_lt hab) with h1 | h1
      · rw [h1, mul_one]; exact Real.Angle.coe_two_pi
      · rw [h1, mul_neg_one, Real.Angle.coe_neg, Real.Angle.coe_two_pi, neg_zero]
    · simp
  have hrev : ∀ a b c : Fin N, i ≠ a → i ≠ b → i ≠ c → a ≠ b → a ≠ c → b ≠ c →
      (χ i a c * angleAt θ i a c + χ i c b * angleAt θ i c b + χ i b a * angleAt θ i b a) =
      -(χ i a b * angleAt θ i a b + χ i b c * angleAt θ i b c + χ i c a * angleAt θ i c a) := by
    intro a b c hia hib hic hab hac hbc
    rw [hχ.2.1 i a c hia hic hac, hχ.2.1 i c b hic hib hbc.symm, hχ.2.1 i b a hib hia hab.symm,
        angleAt_symm θ i a c, angleAt_symm θ i c b, angleAt_symm θ i b a]
    ring
  rcases lt_or_gt_of_ne hjk with h1 | h1 <;>
  rcases lt_or_gt_of_ne hjl with h2 | h2 <;>
  rcases lt_or_gt_of_ne hkl with h3 | h3
  · exact hord j k l hij hik hil h1 h3
  · rw [hrev j l k hij hil hik hjl hjk hkl.symm, Real.Angle.coe_neg,
        hord j l k hij hil hik h2 h3, neg_zero]
  · exact absurd (lt_trans h1 h3) (not_lt_of_gt h2)
  · have heq : χ i j k * angleAt θ i j k + χ i k l * angleAt θ i k l + χ i l j * angleAt θ i l j =
        χ i l j * angleAt θ i l j + χ i j k * angleAt θ i j k + χ i k l * angleAt θ i k l := by ring
    rw [heq]; exact hord l j k hil hij hik h2 h1
  · have heq : χ i j k * angleAt θ i j k + χ i k l * angleAt θ i k l + χ i l j * angleAt θ i l j =
        χ i k l * angleAt θ i k l + χ i l j * angleAt θ i l j + χ i j k * angleAt θ i j k := by ring
    rw [heq]
    rw [show χ i k l * angleAt θ i k l + χ i l j * angleAt θ i l j + χ i j k * angleAt θ i j k =
        χ i k l * angleAt θ i k l + χ i l j * angleAt θ i l j + χ i j k * angleAt θ i j k from rfl]
    have := hrev k j l hik hij hil hjk.symm hkl hjl
    have h0 := hord k j l hik hij hil h1 h2
    have hneg : χ i j k * angleAt θ i j k + χ i k l * angleAt θ i k l + χ i l j * angleAt θ i l j =
        -(χ i k j * angleAt θ i k j + χ i j l * angleAt θ i j l + χ i l k * angleAt θ i l k) := by
      linarith
    rw [← heq, hneg, Real.Angle.coe_neg, h0, neg_zero]
  · exact absurd (lt_trans h1 h2) (not_lt_of_gt h3)
  · have heq : χ i j k * angleAt θ i j k + χ i k l * angleAt θ i k l + χ i l j * angleAt θ i l j =
        χ i k l * angleAt θ i k l + χ i l j * angleAt θ i l j + χ i j k * angleAt θ i j k := by ring
    rw [heq]; exact hord k l j hik hil hij h3 h2
  · have := hrev l k j hil hik hij hkl.symm hjl.symm hjk.symm
    have h0 := hord l k j hil hik hij h3 h1
    have hneg : χ i j k * angleAt θ i j k + χ i k l * angleAt θ i k l + χ i l j * angleAt θ i l j =
        -(χ i l k * angleAt θ i l k + χ i k j * angleAt θ i k j + χ i j l * angleAt θ i j l) := by
      linarith
    rw [hneg, Real.Angle.coe_neg, h0, neg_zero]

/-- From `(S)` + `(T_r)` for ANY alternating `χ`, construct globally aligned ray angles
`α : Fin N → Fin N → Real.Angle` satisfying:
1. `α i k - α i j = χ i j k * θ_i(j, k)` in `Real.Angle`,
2. `α j i = α i j + π` in `Real.Angle` (opposite rays are exact negatives),
3. `SatisfiesT θ` (all triangles sum to `π`). -/
lemma aligned_angles_of_linear {N : ℕ} (hN : 3 ≤ N)
    {χ : Fin N → Fin N → Fin N → ℝ} {r : Fin N} {θ : AngleData N}
    (hχ : IsAltSign χ) (hθ : IsValidAngleData θ) (hlin : SatisfiesLinear χ r θ) :
    (∃ α : Fin N → Fin N → Real.Angle,
      (∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k →
        α i k - α i j = ((χ i j k * angleAt θ i j k : ℝ) : Real.Angle)) ∧
      (∀ i j : Fin N, i ≠ j → α j i = α i j + (Real.pi : Real.Angle))) ∧
    SatisfiesT θ := by
  -- Pick a fixed neighbor j0(i) ≠ i for each i
  have hnb : ∀ i : Fin N, ∃ j : Fin N, j ≠ i := by
    intro i
    by_cases h0 : i = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by rw [h0]; simp [Fin.ext_iff]⟩
    · exact ⟨⟨0, by omega⟩, fun h => h0 h.symm⟩
  choose j0 hj0 using hnb
  let β : Fin N → Fin N → Real.Angle := fun i k =>
    if k = j0 i then 0 else ((χ i (j0 i) k * angleAt θ i (j0 i) k : ℝ) : Real.Angle)
  have hβ_diff : ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k →
      β i k - β i j = ((χ i j k * angleAt θ i j k : ℝ) : Real.Angle) := by
    intro i j k hij hik hjk
    by_cases hjj0 : j = j0 i
    · subst hjj0
      have hkj0 : k ≠ j0 i := hjk.symm
      simp [β, hkj0]
    · by_cases hkj0 : k = j0 i
      · subst hkj0
        simp only [β, if_pos rfl, if_neg hjj0, zero_sub, ← Real.Angle.coe_neg]
        congr 1
        rw [hχ.2.1 i j (j0 i) hij hik hjk, angleAt_symm θ i (j0 i) j]
        ring
      · simp only [β, if_neg hjj0, if_neg hkj0, ← Real.Angle.coe_sub]
        have hS := satisfiesS_angle hχ hlin.1 (hj0 i).symm hij hik
          (fun h => hjj0 h.symm) (fun h => hkj0 h.symm) hjk
        have hswap : χ i k (j0 i) = -χ i (j0 i) k := hχ.2.1 i (j0 i) k (hj0 i).symm hik (fun h => hkj0 h.symm)
        rw [hswap, angleAt_symm θ i k (j0 i)] at hS
        have hsub : ((χ i (j0 i) k * angleAt θ i (j0 i) k - χ i (j0 i) j * angleAt θ i (j0 i) j : ℝ) : Real.Angle) -
            ((χ i j k * angleAt θ i j k : ℝ) : Real.Angle) = 0 := by
          rw [← Real.Angle.coe_sub]
          have heq : χ i (j0 i) k * angleAt θ i (j0 i) k - χ i (j0 i) j * angleAt θ i (j0 i) j -
              χ i j k * angleAt θ i j k =
              -(χ i (j0 i) j * angleAt θ i (j0 i) j + χ i j k * angleAt θ i j k +
                -χ i (j0 i) k * angleAt θ i (j0 i) k) := by ring
          rw [heq, Real.Angle.coe_neg, hS, neg_zero]
        exact sub_eq_zero.mp hsub
  let g : Fin N → Fin N → Real.Angle := fun i j =>
    if i = j then 0 else β i j + (Real.pi : Real.Angle) - β j i
  have hg_anti : ∀ i j : Fin N, g j i = -g i j := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp [g]
    · simp only [g, if_neg hij, if_neg (Ne.symm hij)]
      have h2pi : (Real.pi : Real.Angle) + (Real.pi : Real.Angle) = 0 := by
        rw [← Real.Angle.coe_add, ← two_mul]; exact Real.Angle.coe_two_pi
      have hsum : (β j i + (Real.pi : Real.Angle) - β i j) + (β i j + (Real.pi : Real.Angle) - β j i) = 0 := by
        calc (β j i + (Real.pi : Real.Angle) - β i j) + (β i j + (Real.pi : Real.Angle) - β j i)
            = (Real.pi : Real.Angle) + (Real.pi : Real.Angle) := by abel
          _ = 0 := h2pi
      exact eq_neg_of_add_eq_zero_left hsum
  have hg_tri : ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k →
      g i j + g j k + g k i =
        ((3 * Real.pi - χ i j k * (angleAt θ i j k + angleAt θ j i k + angleAt θ k i j) : ℝ) : Real.Angle) := by
    intro i j k hij hik hjk
    simp only [g, if_neg hij, if_neg hjk, if_neg hik.symm]
    have h1 := hβ_diff i j k hij hik hjk
    have h2 := hβ_diff j k i hjk hij.symm hik.symm
    have h3 := hβ_diff k i j hik.symm hjk.symm hij
    rw [hχ.2.2 i j k hij hik hjk, angleAt_symm θ j k i] at h2
    rw [altSign_cyclic2 hχ hij hik hjk] at h3
    have halg : (β i j + ↑Real.pi - β j i) + (β j k + ↑Real.pi - β k j) + (β k i + ↑Real.pi - β i k) =
        ((3 * Real.pi : ℝ) : Real.Angle) - ((β i k - β i j) + (β j i - β j k) + (β k j - β k i)) := by
      have h3pi : ((3 * Real.pi : ℝ) : Real.Angle) = (Real.pi : Real.Angle) + Real.pi + Real.pi := by
        rw [← Real.Angle.coe_add, ← Real.Angle.coe_add]; congr 1; ring
      rw [h3pi]; abel
    rw [halg, h1, h2, h3, ← Real.Angle.coe_add, ← Real.Angle.coe_add, ← Real.Angle.coe_sub]
    congr 1; ring
  have hg_pot : ∀ i j : Fin N, g i j = g r j - g r i := by
    intro i j
    by_cases hir : i = r
    · subst hir; simp [g]
    · by_cases hjr : j = r
      · rw [hjr, hg_anti r i]; simp [g]
      · by_cases hij : i = j
        · subst hij; simp [g]
        · have ht := hg_tri r i j (Ne.symm hir) (Ne.symm hjr) hij
          have htr := hlin.2 i j hir hjr hij
          rw [htr] at ht
          have hzero : ((3 * Real.pi - χ r i j * Real.pi : ℝ) : Real.Angle) = 0 := by
            rcases hχ.1 r i j (Ne.symm hir) (Ne.symm hjr) hij with h1 | h1
            · rw [h1, one_mul]
              have : 3 * Real.pi - Real.pi = 2 * Real.pi := by ring
              rw [this]; exact Real.Angle.coe_two_pi
            · rw [h1]
              have : 3 * Real.pi - (-1) * Real.pi = 2 * Real.pi + 2 * Real.pi := by ring
              rw [this, Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]
          rw [hzero] at ht
          have hgrj : g j r = -g r j := hg_anti r j
          rw [hgrj] at ht
          exact eq_sub_of_add_eq' (by
            have : g r i + g i j = g r j := eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_assoc] using ht)
            simpa [add_comm] using this)
  let α : Fin N → Fin N → Real.Angle := fun i j => β i j + g r i
  have hα_diff : ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k →
      α i k - α i j = ((χ i j k * angleAt θ i j k : ℝ) : Real.Angle) := by
    intro i j k hij hik hjk
    dsimp only [α]
    rw [add_sub_add_right_eq_sub]
    exact hβ_diff i j k hij hik hjk
  have hα_opp : ∀ i j : Fin N, i ≠ j → α j i = α i j + (Real.pi : Real.Angle) := by
    intro i j hij
    have hpot := hg_pot i j
    simp only [g, if_neg hij] at hpot
    dsimp only [α]
    have hsub : β i j + ↑Real.pi - β j i = g r j - g r i := hpot
    have hadd : β i j + ↑Real.pi + g r i = β j i + g r j := by
      have := congrArg (fun z => z + β j i + g r i) hsub
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this
    simpa [add_assoc, add_left_comm, add_comm] using hadd.symm
  have hT : SatisfiesT θ := by
    intro i j k hij hik hjk
    have ht := hg_tri i j k hij hik hjk
    have hsum_g : g i j + g j k + g k i = 0 := by
      rw [hg_pot i j, hg_pot j k, hg_pot k i]; abel
    rw [hsum_g] at ht
    obtain ⟨m, hm⟩ := Real.Angle.coe_eq_zero_iff.mp ht.symm
    rw [zsmul_eq_mul] at hm
    set S := angleAt θ i j k + angleAt θ j i k + angleAt θ k i j
    have hS0 : 0 < S := by
      dsimp [S]
      linarith [hθ.pos hij hik hjk, hθ.pos hij.symm hjk hik, hθ.pos hik.symm hjk.symm hij]
    have hS3 : S < 3 * Real.pi := by
      dsimp [S]
      linarith [hθ.lt_pi hij hik hjk, hθ.lt_pi hij.symm hjk hik, hθ.lt_pi hik.symm hjk.symm hij]
    rcases hχ.1 i j k hij hik hjk with h1 | h1
    · rw [h1, one_mul] at hm
      have hdiff : S - Real.pi = 2 * Real.pi * ((1 - m : ℤ) : ℝ) := by push_cast; linarith
      have h0 := eq_zero_of_int_mul_two_pi hdiff (by linarith) (by linarith)
      linarith
    · rw [h1] at hm
      have hdiff : S - Real.pi = 2 * Real.pi * ((m - 2 : ℤ) : ℝ) := by push_cast; linarith
      have h0 := eq_zero_of_int_mul_two_pi hdiff (by linarith) (by linarith)
      linarith
  exact ⟨⟨α, hα_diff, hα_opp⟩, hT⟩

/-! ### Reconstruction from Aligned Ray Angles and Log-Radii -/

/-- Reconstruct a noncollinear planar configuration `p` realizing `θ` with `chirotope p = χ`
from aligned ray angles `α` and log-radii `ρ : Fin N → ℝ` at pivot `o`. -/
lemma reconstruct_from_aligned_angles {N : ℕ} {χ : Fin N → Fin N → Fin N → ℝ}
    {θ : AngleData N} {o : Fin N} {α : Fin N → Fin N → Real.Angle}
    (hχ : IsAltSign χ) (hθ : IsValidAngleData θ) (hT : SatisfiesT θ)
    (hα_diff : ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k →
      α i k - α i j = ((χ i j k * angleAt θ i j k : ℝ) : Real.Angle))
    (hα_opp : ∀ i j : Fin N, i ≠ j → α j i = α i j + (Real.pi : Real.Angle))
    (ρ : Fin N → ℝ)
    (hρ : ∀ i j : Fin N, i ≠ o → j ≠ o → i ≠ j → ρ j - ρ i = sineLogY θ o i j) :
    ∃ p : Fin N → ℝ × ℝ, Realizes p θ ∧
      ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k → chirotope p i j k = χ i j k := by
  let ray : Fin N → Fin N → ℝ × ℝ := fun i j => (Real.Angle.cos (α i j), Real.Angle.sin (α i j))
  have hray_norm : ∀ i j, normSq2 (ray i j) = 1 := by
    intro i j; unfold normSq2 ray; exact Real.Angle.cos_sq_add_sin_sq (α i j)
  have hray_dot : ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k →
      dot2 (ray i j) (ray i k) = Real.cos (angleAt θ i j k) := by
    intro i j k hij hik hjk
    have hsub_cos : ∀ x y : Real.Angle,
        Real.Angle.cos (x - y) = Real.Angle.cos x * Real.Angle.cos y + Real.Angle.sin x * Real.Angle.sin y := by
      intro x y
      refine Real.Angle.induction_on x (fun a => Real.Angle.induction_on y (fun b => ?_))
      rw [← Real.Angle.coe_sub, Real.Angle.cos_coe, Real.Angle.cos_coe, Real.Angle.cos_coe,
          Real.Angle.sin_coe, Real.Angle.sin_coe, Real.cos_sub]
    unfold dot2 ray
    have hc := hsub_cos (α i k) (α i j)
    rw [hα_diff i j k hij hik hjk, Real.Angle.cos_coe] at hc
    rcases hχ.1 i j k hij hik hjk with h1 | h1
    · rw [h1, one_mul] at hc; linarith
    · rw [h1, neg_one_mul, Real.cos_neg] at hc; linarith
  have hray_det : ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k →
      det2 (ray i j) (ray i k) = χ i j k * Real.sin (angleAt θ i j k) := by
    intro i j k hij hik hjk
    have hsub_sin : ∀ x y : Real.Angle,
        Real.Angle.sin (x - y) = Real.Angle.sin x * Real.Angle.cos y - Real.Angle.cos x * Real.Angle.sin y := by
      intro x y
      refine Real.Angle.induction_on x (fun a => Real.Angle.induction_on y (fun b => ?_))
      rw [← Real.Angle.coe_sub, Real.Angle.sin_coe, Real.Angle.sin_coe, Real.Angle.cos_coe,
          Real.Angle.cos_coe, Real.Angle.sin_coe, Real.sin_sub]
    unfold det2 ray
    have hs := hsub_sin (α i k) (α i j)
    rw [hα_diff i j k hij hik hjk, Real.Angle.sin_coe] at hs
    rcases hχ.1 i j k hij hik hjk with h1 | h1
    · rw [h1, one_mul] at hs ⊢; linarith
    · rw [h1, neg_one_mul, Real.sin_neg] at hs; rw [h1]; linarith
  have hray_opp : ∀ i j : Fin N, i ≠ j → ray j i = (-(ray i j).1, -(ray i j).2) := by
    intro i j hij
    unfold ray
    rw [hα_opp i j hij, Real.Angle.cos_add_pi, Real.Angle.sin_add_pi]
  let p : Fin N → ℝ × ℝ := fun i =>
    if i = o then (0, 0) else (Real.exp (ρ i) * (ray o i).1, Real.exp (ρ i) * (ray o i).2)
  -- Key claim: for EVERY distinct i, j, sub2 (p j) (p i) is a positive multiple of ray i j!
  have hray_dir : ∀ i j : Fin N, i ≠ j →
      ∃ c : ℝ, 0 < c ∧ sub2 (p j) (p i) = (c * (ray i j).1, c * (ray i j).2) := by
    intro i j hij
    by_cases hio : i = o
    · subst hio
      refine ⟨Real.exp (ρ j), Real.exp_pos _, ?_⟩
      simp [p, hij.symm, sub2]
    · by_cases hjo : j = o
      · refine ⟨Real.exp (ρ i), Real.exp_pos _, ?_⟩
        rw [hjo]
        have hio' : i ≠ o := hio
        simp only [p, if_pos rfl, if_neg hio', sub2, hray_opp o i hio'.symm]
        ext <;> dsimp only <;> ring
      · -- Triangle (o, i, j): apply sas_triangle_angles!
        have hio' : i ≠ o := hio
        have hjo' : j ≠ o := hjo
        have hA := hθ.pos hio'.symm hjo'.symm hij
        have hB := hθ.pos hio' hij hjo'.symm
        have hC := hθ.pos hjo' hij.symm hio'.symm
        have hsum := hT o i j hio'.symm hjo'.symm hij
        have hrat : Real.exp (ρ i) * Real.sin (angleAt θ i o j) =
            Real.exp (ρ j) * Real.sin (angleAt θ j o i) := by
          have h1 := hρ i j hio' hjo' hij
          unfold sineLogY at h1
          have hsi := hθ.sin_pos hio' hij hjo'.symm
          have hsj := hθ.sin_pos hjo' hij.symm hio'.symm
          have hexp := congrArg Real.exp h1
          rw [Real.exp_sub, Real.exp_sub, Real.exp_log hsi, Real.exp_log hsj] at hexp
          field_simp [ne_of_gt (Real.exp_pos (ρ i)), ne_of_gt hsj] at hexp
          linarith
        obtain ⟨hdetPQ, hnormQP, hdotP, _⟩ := sas_triangle_angles hA hB hC hsum
          (hray_norm o i) (hray_norm o j) (hray_dot o i j hio'.symm hjo'.symm hij)
          (Real.exp_pos (ρ i)) (Real.exp_pos (ρ j)) hrat
        have hp_i : p i = (Real.exp (ρ i) * (ray o i).1, Real.exp (ρ i) * (ray o i).2) := by
          simp [p, hio']
        have hp_j : p j = (Real.exp (ρ j) * (ray o j).1, Real.exp (ρ j) * (ray o j).2) := by
          simp [p, hjo']
        set d := norm2 (sub2 (p j) (p i))
        have hd_pos : 0 < d := by
          have hsA := hθ.sin_pos hio'.symm hjo'.symm hij
          have hsC := hθ.sin_pos hjo' hij.symm hio'.symm
          dsimp only [d]
          rw [hp_i, hp_j, hnormQP]; positivity
        let w : ℝ × ℝ := unit2 (sub2 (p j) (p i))
        -- Compare w with ray i j by dot and det against ray i o = -ray o i!
        have hw_dot : dot2 (ray i o) w = Real.cos (angleAt θ i o j) := by
          rw [hray_opp o i hio'.symm]
          have hsub0P : sub2 (0, 0) (p i) = (Real.exp (ρ i) * (-(ray o i).1),
              Real.exp (ρ i) * (-(ray o i).2)) := by
            rw [hp_i]; unfold sub2; ext <;> dsimp only <;> ring
          have hnorm0P : norm2 (sub2 (0, 0) (p i)) = Real.exp (ρ i) := by
            rw [hsub0P]; unfold norm2 normSq2
            have h1 : (Real.exp (ρ i) * -(ray o i).1) ^ 2 + (Real.exp (ρ i) * -(ray o i).2) ^ 2 =
                Real.exp (ρ i) ^ 2 * normSq2 (ray o i) := by unfold normSq2; ring
            rw [h1, hray_norm o i, mul_one, Real.sqrt_sq (le_of_lt (Real.exp_pos (ρ i)))]
          have hdot' : dot2 (sub2 (0, 0) (p i)) (sub2 (p j) (p i)) /
              (norm2 (sub2 (0, 0) (p i)) * norm2 (sub2 (p j) (p i))) =
              Real.cos (angleAt θ i o j) := by
            rw [hp_i, hp_j]; exact hdotP
          rw [← hdot', hnorm0P, hsub0P]
          unfold dot2 w unit2
          field_simp [ne_of_gt (Real.exp_pos (ρ i)), ne_of_gt hd_pos]
        have hw_det_sign : det2 (ray i o) w * (χ i o j) > 0 := by
          have hdet_eq : det2 (ray i o) (sub2 (p j) (p i)) =
              -Real.exp (ρ j) * det2 (ray o i) (ray o j) := by
            rw [hray_opp o i hio'.symm, hp_i, hp_j]
            unfold det2 sub2; ring
          have hdet_w : det2 (ray i o) w = det2 (ray i o) (sub2 (p j) (p i)) / d := by
            unfold det2 w unit2 d; ring
          rw [hdet_w, hdet_eq, hray_det o i j hio'.symm hjo'.symm hij]
          have hχ_eq : χ i o j = -χ o i j := altSign_swap_first_two hχ hio'.symm hjo'.symm hij
          rw [hχ_eq]
          have hsq1 : χ o i j ^ 2 = 1 := by
            rcases hχ.1 o i j hio'.symm hjo'.symm hij with h1 | h1 <;> rw [h1] <;> norm_num
          have hsA := hθ.sin_pos hio'.symm hjo'.symm hij
          have hnum : -Real.exp (ρ j) * (χ o i j * Real.sin (angleAt θ o i j)) / d * -χ o i j =
              Real.exp (ρ j) * Real.sin (angleAt θ o i j) * χ o i j ^ 2 / d := by ring
          rw [hnum, hsq1, mul_one]; positivity
        have hw_norm : normSq2 w = 1 := normSq2_unit2 (by
          intro h0; dsimp only [d] at hd_pos; rw [h0] at hd_pos; simp [norm2, normSq2] at hd_pos)
        have hlag_w := lagrange_identity_2d (ray i o) w
        rw [hray_norm i o, hw_norm, mul_one, hw_dot] at hlag_w
        have hdet_w_sq : det2 (ray i o) w ^ 2 = Real.sin (angleAt θ i o j) ^ 2 := by
          nlinarith [Real.sin_sq_add_cos_sq (angleAt θ i o j)]
        have hsB := hθ.sin_pos hio' hij hjo'.symm
        have hw_det : det2 (ray i o) w = χ i o j * Real.sin (angleAt θ i o j) := by
          rcases hχ.1 i o j hio' hij hjo'.symm with h1 | h1
          · rw [h1] at hw_det_sign ⊢; nlinarith
          · rw [h1] at hw_det_sign ⊢; nlinarith
        -- Now w and ray i j have the SAME dot and det with unit vector ray i o, hence w = ray i j!
        have hw_eq : w = ray i j := by
          have hdot_r := hray_dot i o j hio' hij hjo'.symm
          have hdet_r := hray_det i o j hio' hij hjo'.symm
          set u := ray i o
          have hu1 := hray_norm i o
          unfold dot2 at hw_dot hdot_r
          unfold det2 at hw_det hdet_r
          unfold normSq2 at hu1
          ext
          · linear_combination u.1 * (hw_dot - hdot_r) - u.2 * (hw_det - hdet_r) +
              (w.1 - (ray i j).1) * (1 - hu1)
          · linear_combination u.2 * (hw_dot - hdot_r) + u.1 * (hw_det - hdet_r) +
              (w.2 - (ray i j).2) * (1 - hu1)
        refine ⟨d, hd_pos, ?_⟩
        rw [← hw_eq]
        unfold w unit2 d
        ext <;> dsimp only <;> exact (mul_div_cancel₀ _ (ne_of_gt hd_pos)).symm
  -- Deduce NoThreeCollinear p, realizedTable p = θ, and chirotope p = χ!
  have hnc : NoThreeCollinear p := by
    intro i j k hij hik hjk
    obtain ⟨cj, hcj, hdj⟩ := hray_dir i j hij
    obtain ⟨ck, hck, hdk⟩ := hray_dir i k hik
    rw [hdj, hdk]
    have hdet : det2 (cj * (ray i j).1, cj * (ray i j).2) (ck * (ray i k).1, ck * (ray i k).2) =
        cj * ck * det2 (ray i j) (ray i k) := by unfold det2; ring
    rw [hdet, hray_det i j k hij hik hjk]
    have hχne : χ i j k ≠ 0 := by rcases hχ.1 i j k hij hik hjk with h1 | h1 <;> rw [h1] <;> norm_num
    exact mul_ne_zero (mul_ne_zero (ne_of_gt hcj) (ne_of_gt hck))
      (mul_ne_zero hχne (ne_of_gt (hθ.sin_pos hij hik hjk)))
  have htab : realizedTable p = θ := by
    funext t
    have hij := t.2.1
    have hik := t.2.2.1
    have hjk := ne_of_lt t.2.2.2
    obtain ⟨cj, hcj, hdj⟩ := hray_dir t.1.1 t.1.2.1 hij
    obtain ⟨ck, hck, hdk⟩ := hray_dir t.1.1 t.1.2.2 hik
    have hnj : norm2 (sub2 (p t.1.2.1) (p t.1.1)) = cj := by
      rw [hdj]; unfold norm2 normSq2
      have h1 : (cj * (ray t.1.1 t.1.2.1).1) ^ 2 + (cj * (ray t.1.1 t.1.2.1).2) ^ 2 =
          cj ^ 2 * normSq2 (ray t.1.1 t.1.2.1) := by unfold normSq2; ring
      rw [h1, hray_norm, mul_one, Real.sqrt_sq (le_of_lt hcj)]
    have hnk : norm2 (sub2 (p t.1.2.2) (p t.1.1)) = ck := by
      rw [hdk]; unfold norm2 normSq2
      have h1 : (ck * (ray t.1.1 t.1.2.2).1) ^ 2 + (ck * (ray t.1.1 t.1.2.2).2) ^ 2 =
          ck ^ 2 * normSq2 (ray t.1.1 t.1.2.2) := by unfold normSq2; ring
      rw [h1, hray_norm, mul_one, Real.sqrt_sq (le_of_lt hck)]
    change realizedAngle p t.1.1 t.1.2.1 t.1.2.2 = θ t
    unfold realizedAngle
    rw [hnj, hnk, hdj, hdk]
    have hdot_eq : dot2 (cj * (ray t.1.1 t.1.2.1).1, cj * (ray t.1.1 t.1.2.1).2)
        (ck * (ray t.1.1 t.1.2.2).1, ck * (ray t.1.1 t.1.2.2).2) / (cj * ck) =
        dot2 (ray t.1.1 t.1.2.1) (ray t.1.1 t.1.2.2) := by
      unfold dot2; field_simp [ne_of_gt hcj, ne_of_gt hck]
    rw [hdot_eq, hray_dot t.1.1 t.1.2.1 t.1.2.2 hij hik hjk,
        angleAt_eq_of_lt θ hij hik t.2.2.2,
        Real.arccos_cos (le_of_lt (hθ t).1) (le_of_lt (hθ t).2)]
  have hchi : ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k → chirotope p i j k = χ i j k := by
    intro i j k hij hik hjk
    obtain ⟨cj, hcj, hdj⟩ := hray_dir i j hij
    obtain ⟨ck, hck, hdk⟩ := hray_dir i k hik
    have hdet : det2 (sub2 (p j) (p i)) (sub2 (p k) (p i)) =
        cj * ck * (χ i j k * Real.sin (angleAt θ i j k)) := by
      rw [hdj, hdk, ← hray_det i j k hij hik hjk]
      unfold det2; ring
    have hs := hθ.sin_pos hij hik hjk
    unfold chirotope
    rw [hdet]
    rcases hχ.1 i j k hij hik hjk with h1 | h1
    · rw [h1, one_mul, if_pos (by positivity)]
    · rw [h1, neg_one_mul]
      have hneg : cj * ck * -Real.sin (angleAt θ i j k) < 0 := by nlinarith [mul_pos hcj hck, hs]
      rw [if_neg (not_lt_of_gt hneg), if_pos hneg]
  exact ⟨p, ⟨hnc, htab⟩, hchi⟩

lemma chirotope_eq_of_eq_distinct {N : ℕ} {p q : Fin N → ℝ × ℝ}
    (h : ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k → chirotope p i j k = chirotope q i j k) :
    chirotope p = chirotope q := by
  funext i j k
  by_cases hd : i ≠ j ∧ i ≠ k ∧ j ≠ k
  · exact h i j k hd.1 hd.2.1 hd.2.2
  · have hz : ∀ r : Fin N → ℝ × ℝ, det2 (sub2 (r j) (r i)) (sub2 (r k) (r i)) = 0 := by
      intro r
      by_cases h1 : i = j
      · subst h1; simp [sub2, det2]
      · by_cases h2 : i = k
        · subst h2; simp [sub2, det2]
        · have h3 : j = k := by tauto
          subst h3; exact det2_self _
    unfold chirotope
    rw [hz p, hz q]

/-! ### Four-Set Hub Equivalence under `(S) + (T_r)` -/

lemma sineLogY_antisymm {N : ℕ} (θ : AngleData N) (a b c : Fin N) :
    sineLogY θ a c b = -sineLogY θ a b c := by
  unfold sineLogY; ring

lemma sineLogF_cycle_swap {N : ℕ} (θ : AngleData N) (a b c d' : Fin N) :
    sineLogF θ a c b d' = -sineLogF θ a b c d' := by
  unfold sineLogF
  rw [sineLogY_antisymm θ a b c, sineLogY_antisymm θ a d' b, sineLogY_antisymm θ a c d']
  ring

lemma sineLogF_cycle_rot {N : ℕ} (θ : AngleData N) (a b c d' : Fin N) :
    sineLogF θ a c d' b = sineLogF θ a b c d' := by
  unfold sineLogF; ring

/-- On any four-set `{a, b, c, d'}`, aligned ray angles plus `sineLogF θ a b c d' = 0`
realize the 4-point sub-table, making every hub choice equivalent as a zero test. -/
lemma hub_equiv_of_aligned_angles {N : ℕ} {χ : Fin N → Fin N → Fin N → ℝ}
    {θ : AngleData N} {α : Fin N → Fin N → Real.Angle}
    (hχ : IsAltSign χ) (hθ : IsValidAngleData θ) (hT : SatisfiesT θ)
    (hα_diff : ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k →
      α i k - α i j = ((χ i j k * angleAt θ i j k : ℝ) : Real.Angle))
    (hα_opp : ∀ i j : Fin N, i ≠ j → α j i = α i j + (Real.pi : Real.Angle))
    {a b c d' : Fin N} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d')
    (hbc : b ≠ c) (hbd : b ≠ d') (hcd : c ≠ d')
    (hF : sineLogF θ a b c d' = 0) :
    sineLogF θ b a c d' = 0 := by
  let emb : Fin 4 → Fin N := ![a, b, c, d']
  have hemb_inj : Function.Injective emb := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [emb] at hij ⊢ <;>
      first | exact hab hij | exact hac hij | exact had hij | exact hbc hij |
        exact hbd hij | exact hcd hij | exact hab hij.symm | exact hac hij.symm |
        exact had hij.symm | exact hbc hij.symm | exact hbd hij.symm | exact hcd hij.symm
  let θ4 : AngleData 4 := fun t => angleAt θ (emb t.1.1) (emb t.1.2.1) (emb t.1.2.2)
  have hθ4_at : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
      angleAt θ4 i j k = angleAt θ (emb i) (emb j) (emb k) := by
    intro i j k hij hik hjk
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · rw [angleAt_eq_of_lt _ hij hik hlt]
    · rw [angleAt_eq_of_gt _ hij hik hgt]; dsimp only [θ4]; exact angleAt_symm θ (emb i) (emb k) (emb j)
  have hθ4_valid : IsValidAngleData θ4 := fun t =>
    ⟨hθ.pos (hemb_inj.ne t.2.1) (hemb_inj.ne t.2.2.1) (hemb_inj.ne (ne_of_lt t.2.2.2)),
     hθ.lt_pi (hemb_inj.ne t.2.1) (hemb_inj.ne t.2.2.1) (hemb_inj.ne (ne_of_lt t.2.2.2))⟩
  have hT4 : SatisfiesT θ4 := by
    intro i j k hij hik hjk
    rw [hθ4_at i j k hij hik hjk, hθ4_at j i k hij.symm hjk hik, hθ4_at k i j hik.symm hjk.symm hij]
    exact hT (emb i) (emb j) (emb k) (hemb_inj.ne hij) (hemb_inj.ne hik) (hemb_inj.ne hjk)
  let χ4 : Fin 4 → Fin 4 → Fin 4 → ℝ := fun i j k => χ (emb i) (emb j) (emb k)
  have hχ4 : IsAltSign χ4 :=
    ⟨fun i j k h1 h2 h3 => hχ.1 _ _ _ (hemb_inj.ne h1) (hemb_inj.ne h2) (hemb_inj.ne h3),
     fun i j k h1 h2 h3 => hχ.2.1 _ _ _ (hemb_inj.ne h1) (hemb_inj.ne h2) (hemb_inj.ne h3),
     fun i j k h1 h2 h3 => hχ.2.2 _ _ _ (hemb_inj.ne h1) (hemb_inj.ne h2) (hemb_inj.ne h3)⟩
  let α4 : Fin 4 → Fin 4 → Real.Angle := fun i j => α (emb i) (emb j)
  have hα4_diff : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
      α4 i k - α4 i j = ((χ4 i j k * angleAt θ4 i j k : ℝ) : Real.Angle) := by
    intro i j k hij hik hjk
    rw [hθ4_at i j k hij hik hjk]
    exact hα_diff (emb i) (emb j) (emb k) (hemb_inj.ne hij) (hemb_inj.ne hik) (hemb_inj.ne hjk)
  have hα4_opp : ∀ i j : Fin 4, i ≠ j → α4 j i = α4 i j + (Real.pi : Real.Angle) :=
    fun i j hij => hα_opp (emb i) (emb j) (hemb_inj.ne hij)
  let ρ : Fin 4 → ℝ := ![0, 0, sineLogY θ a b c, sineLogY θ a b c + sineLogY θ a c d']
  have hρ : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → i ≠ j → ρ j - ρ i = sineLogY θ4 0 i j := by
    intro i j hi0 hj0 hij
    have hy4 : sineLogY θ4 0 i j = sineLogY θ a (emb i) (emb j) := by
      unfold sineLogY
      rw [hθ4_at i 0 j hi0 hij hj0.symm, hθ4_at j 0 i hj0 hij.symm hi0.symm]
      rfl
    rw [hy4]
    fin_cases i <;> fin_cases j
    · exact absurd rfl hi0
    · exact absurd rfl hi0
    · exact absurd rfl hi0
    · exact absurd rfl hi0
    · exact absurd rfl hj0
    · exact absurd rfl hij
    · dsimp [ρ, emb]; ring
    · dsimp [ρ, emb]; unfold sineLogF at hF; rw [sineLogY_antisymm θ a d' b]; linarith
    · exact absurd rfl hj0
    · dsimp [ρ, emb]; rw [sineLogY_antisymm θ a b c]; ring
    · exact absurd rfl hij
    · dsimp [ρ, emb]; ring
    · exact absurd rfl hj0
    · dsimp [ρ, emb]; unfold sineLogF at hF; linarith
    · dsimp [ρ, emb]; rw [sineLogY_antisymm θ a c d']; ring
    · exact absurd rfl hij
  obtain ⟨p4, hp4, _⟩ := reconstruct_from_aligned_angles hχ4 hθ4_valid hT4 hα4_diff hα4_opp ρ hρ
  have hpass := realizedTable_sineLogF_eq_zero hp4.1 (a := (1 : Fin 4)) (b := 0) (c := 2) (d' := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [hp4.2] at hpass
  have heq : sineLogF θ4 1 0 2 3 = sineLogF θ b a c d' := by
    unfold sineLogF sineLogY
    rw [hθ4_at 0 1 2 (by decide) (by decide) (by decide),
        hθ4_at 2 1 0 (by decide) (by decide) (by decide),
        hθ4_at 2 1 3 (by decide) (by decide) (by decide),
        hθ4_at 3 1 2 (by decide) (by decide) (by decide),
        hθ4_at 3 1 0 (by decide) (by decide) (by decide),
        hθ4_at 0 1 3 (by decide) (by decide) (by decide)]
    rfl
  rwa [← heq]

/-- Any two valid orderings of the same four-set yield equivalent zero tests under `(S) + (T_r)`. -/
lemma sineLogF_eq_zero_perm_of_aligned {N : ℕ} {χ : Fin N → Fin N → Fin N → ℝ}
    {θ : AngleData N} {α : Fin N → Fin N → Real.Angle}
    (hχ : IsAltSign χ) (hθ : IsValidAngleData θ) (hT : SatisfiesT θ)
    (hα_diff : ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k →
      α i k - α i j = ((χ i j k * angleAt θ i j k : ℝ) : Real.Angle))
    (hα_opp : ∀ i j : Fin N, i ≠ j → α j i = α i j + (Real.pi : Real.Angle))
    {a b c d' a' b' c' d'' : Fin N}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d') (hbc : b ≠ c) (hbd : b ≠ d') (hcd : c ≠ d')
    (ha'b' : a' ≠ b') (ha'c' : a' ≠ c') (ha'd' : a' ≠ d'')
    (hb'c' : b' ≠ c') (hb'd' : b' ≠ d'') (hc'd' : c' ≠ d'')
    (hset : ({a', b', c', d''} : Finset (Fin N)) = {a, b, c, d'})
    (hF : sineLogF θ a b c d' = 0) :
    sineLogF θ a' b' c' d'' = 0 := by
  -- First, any cyclic permutation or swap of non-hub vertices keeps sineLogF = 0
  have hnonhub : ∀ x y z w y' z' w' : Fin N,
      x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
      y' ≠ z' → y' ≠ w' → z' ≠ w' →
      ({y', z', w'} : Finset (Fin N)) = {y, z, w} →
      sineLogF θ x y z w = 0 → sineLogF θ x y' z' w' = 0 := by
    intro x y z w y' z' w' _ _ _ _ _ _ hyz' hyw' hzw' hs h0
    have hy' : y' ∈ ({y, z, w} : Finset (Fin N)) := hs ▸ (by simp)
    have hz' : z' ∈ ({y, z, w} : Finset (Fin N)) := hs ▸ (by simp)
    have hw' : w' ∈ ({y, z, w} : Finset (Fin N)) := hs ▸ (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy' hz' hw'
    rcases hy' with rfl | rfl | rfl <;> rcases hz' with rfl | rfl | rfl <;>
      rcases hw' with rfl | rfl | rfl <;>
      try (first | exact absurd rfl hyz' | exact absurd rfl hyw' | exact absurd rfl hzw')
    · exact h0
    · rw [sineLogF_cycle_rot, sineLogF_cycle_swap, h0, neg_zero]
    · rw [sineLogF_cycle_swap, h0, neg_zero]
    · rw [sineLogF_cycle_rot, h0]
    · rw [← sineLogF_cycle_rot, h0]
    · rw [← sineLogF_cycle_rot, sineLogF_cycle_swap, h0, neg_zero]
  have ha'_mem : a' ∈ ({a, b, c, d'} : Finset (Fin N)) := hset ▸ (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha'_mem
  have hrem : ∀ (x y z w : Fin N),
      ({a', b', c', d''} : Finset (Fin N)) = {x, y, z, w} → a' = x →
      x ≠ y → x ≠ z → x ≠ w →
      ({b', c', d''} : Finset (Fin N)) = {y, z, w} := by
    intro x y z w hs hax hxy hxz hxw
    subst hax
    have he := congrArg (fun s : Finset (Fin N) => s.erase a') hs
    simp only [Finset.erase_insert_eq_erase] at he
    rw [Finset.erase_eq_of_notMem (by simp [ha'b', ha'c', ha'd']),
        Finset.erase_eq_of_notMem (by simp [hxy, hxz, hxw])] at he
    exact he
  rcases ha'_mem with rfl | rfl | rfl | rfl
  · exact hnonhub a' b c d' b' c' d'' hab hac had hbc hbd hcd hb'c' hb'd' hc'd'
      (hrem a' b c d' hset rfl hab hac had) hF
  · have hFb := hub_equiv_of_aligned_angles hχ hθ hT hα_diff hα_opp hab hac had hbc hbd hcd hF
    have hset' : ({a', b', c', d''} : Finset (Fin N)) = {a', a, c, d'} := by
      rw [hset]; ext u; simp [or_left_comm]
    exact hnonhub a' a c d' b' c' d'' hab.symm hbc hbd hac had hcd hb'c' hb'd' hc'd'
      (hrem a' a c d' hset' rfl hab.symm hbc hbd) hFb
  · have hFrot : sineLogF θ a a' d' b = 0 := by rw [sineLogF_cycle_rot]; exact hF
    have hFc := hub_equiv_of_aligned_angles hχ hθ hT hα_diff hα_opp hac had hab hcd hbc.symm hbd.symm hFrot
    have hset' : ({a', b', c', d''} : Finset (Fin N)) = {a', a, d', b} := by
      rw [hset]; ext u; simp [or_comm, or_left_comm]
    exact hnonhub a' a d' b b' c' d'' hac.symm hcd hbc.symm had hab hbd.symm hb'c' hb'd' hc'd'
      (hrem a' a d' b hset' rfl hac.symm hcd hbc.symm) hFc
  · have hFrot : sineLogF θ a a' b c = 0 := by rw [sineLogF_cycle_rot, sineLogF_cycle_rot]; exact hF
    have hFd := hub_equiv_of_aligned_angles hχ hθ hT hα_diff hα_opp had hab hac hbd.symm hcd.symm hbc hFrot
    have hset' : ({a', b', c', d''} : Finset (Fin N)) = {a', a, b, c} := by
      rw [hset]; ext u; simp [or_comm, or_left_comm]
    exact hnonhub a' a b c b' c' d'' had.symm hbd.symm hcd.symm hab hac hbc hb'c' hb'd' hc'd'
      (hrem a' a b c hset' rfl had.symm hbd.symm hcd.symm) hFd

/-! ### Cycle Space of `K_W`, Duality, and Star Basis -/

/-- Coboundary (potential-difference) linear map `φ ↦ (φ j - φ i)` on `K_W`. -/
def coboundaryW {N : ℕ} (o : Fin N) :
    ({i : Fin N // i ≠ o} → ℝ) →ₗ[ℝ] (WEdge o → ℝ) where
  toFun φ e := φ ⟨e.1.2, e.2.2.1⟩ - φ ⟨e.1.1, e.2.1⟩
  map_add' φ ψ := by funext e; simp [Pi.add_apply]; ring
  map_smul' c φ := by funext e; simp [Pi.smul_apply]; ring

/-- Transpose identity: `⟨f, coboundaryW o φ⟩ = ⟨incMapW o f, φ⟩`. -/
lemma inner_coboundaryW_eq_incMapW {N : ℕ} (o : Fin N)
    (f : WEdge o → ℝ) (φ : {i : Fin N // i ≠ o} → ℝ) :
    ∑ e : WEdge o, f e * coboundaryW o φ e =
      ∑ v : {i : Fin N // i ≠ o}, incMapW o f v * φ v := by
  simp only [incMapW, coboundaryW, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  have hsplit : ∑ v : {i : Fin N // i ≠ o},
      (if e.1.2 = v.1 then (1 : ℝ) else if e.1.1 = v.1 then -1 else 0) * f e * φ v =
      f e * (φ ⟨e.1.2, e.2.2.1⟩ - φ ⟨e.1.1, e.2.1⟩) := by
    have hne : (⟨e.1.2, e.2.2.1⟩ : {i : Fin N // i ≠ o}) ≠ ⟨e.1.1, e.2.1⟩ := by
      intro h; exact ne_of_lt e.2.2.2 (congrArg Subtype.val h).symm
    have hterm : ∀ v : {i : Fin N // i ≠ o},
        (if e.1.2 = v.1 then (1 : ℝ) else if e.1.1 = v.1 then -1 else 0) * f e * φ v =
        (if v = ⟨e.1.2, e.2.2.1⟩ then f e * φ v else 0) +
        (if v = ⟨e.1.1, e.2.1⟩ then -(f e * φ v) else 0) := by
      intro v
      by_cases h2 : v = ⟨e.1.2, e.2.2.1⟩
      · subst h2; simp [ne_of_lt e.2.2.2, (ne_of_lt e.2.2.2).symm]
      · by_cases h1 : v = ⟨e.1.1, e.2.1⟩
        · subst h1; simp [ne_of_lt e.2.2.2, (ne_of_lt e.2.2.2).symm]
        · have h2' : e.1.2 ≠ v.1 := fun h => h2 (Subtype.ext h.symm)
          have h1' : e.1.1 ≠ v.1 := fun h => h1 (Subtype.ext h.symm)
          simp [h2, h1, h2', h1']
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  exact hsplit.symm

/-- Finite-dimensional orthogonal complement lemma: in `ι → ℝ`, `y` lies in `range T` iff
`y` is orthogonal to every `f ∈ ker Tᵀ`. -/
lemma mem_range_coboundaryW_iff {N : ℕ} (o : Fin N) (y : WEdge o → ℝ) :
    y ∈ LinearMap.range (coboundaryW o) ↔
      ∀ c ∈ cycleSpaceW o, ∑ e : WEdge o, c e * y e = 0 := by
  constructor
  · rintro ⟨φ, rfl⟩ c hc
    rw [inner_coboundaryW_eq_incMapW]
    have h0 : incMapW o c = 0 := hc
    rw [h0]; simp
  · intro horth
    -- Define orthogonal complement of range(coboundaryW o) and compare finranks
    let R := LinearMap.range (coboundaryW o)
    let innerLin : (WEdge o → ℝ) →ₗ[ℝ] Module.Dual ℝ (WEdge o → ℝ) :=
      { toFun := fun f =>
          { toFun := fun g => ∑ e : WEdge o, f e * g e
            map_add' := fun g₁ g₂ => by simp [mul_add, Finset.sum_add_distrib]
            map_smul' := fun a g => by simp [Finset.mul_sum, mul_left_comm] }
        map_add' := fun f₁ f₂ => by ext g; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun a f => by ext g; simp [Finset.mul_sum, mul_assoc] }
    have hker_inner : LinearMap.ker innerLin = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro f hf
      have hff : ∑ e : WEdge o, f e * f e = 0 := by
        have h := congrArg (fun l : Module.Dual ℝ (WEdge o → ℝ) => l f) hf
        exact h
      funext e
      have hsq : f e * f e = 0 := by
        have hle : f e * f e ≤ ∑ e' : WEdge o, f e' * f e' :=
          Finset.single_le_sum (fun e' _ => mul_self_nonneg (f e')) (Finset.mem_univ e)
        linarith [mul_self_nonneg (f e)]
      exact mul_self_eq_zero.mp hsq
    -- If y ∉ R, extend a basis of R with y to construct a linear functional l vanishing on R with l y = 1
    by_contra hyR
    obtain ⟨l, hly, hlR⟩ := Submodule.exists_le_ker_of_notMem hyR
    -- By surjectivity of innerLin (injective endomorphism between equal finrank spaces), l = innerLin c
    have hsurj : Function.Surjective innerLin := by
      have hinj : Function.Injective innerLin := LinearMap.ker_eq_bot.mp hker_inner
      exact LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (Subspace.dual_finrank_eq.symm) |>.mp hinj
    obtain ⟨c, hc⟩ := hsurj l
    have hc_cyc : c ∈ cycleSpaceW o := by
      change incMapW o c = 0
      funext v
      let ev : {i : Fin N // i ≠ o} → ℝ := fun w => if w = v then 1 else 0
      have hmem : coboundaryW o ev ∈ R := ⟨ev, rfl⟩
      have h0 : l (coboundaryW o ev) = 0 := hlR hmem
      rw [← hc] at h0
      change ∑ e : WEdge o, c e * coboundaryW o ev e = 0 at h0
      rw [inner_coboundaryW_eq_incMapW] at h0
      simp only [ev, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h0
      exact h0
    have hy0 := horth c hc_cyc
    have hly' : ∑ e : WEdge o, c e * y e ≠ 0 := by
      change innerLin c y ≠ 0
      rw [hc]; exact hly
    exact hly' hy0

lemma triBoundaryW_mem_cycleSpaceW {N : ℕ} (o : Fin N) (t : WTri o) :
    triBoundaryW o t ∈ cycleSpaceW o := by
  change incMapW o (triBoundaryW o t) = 0
  funext v
  simp only [incMapW, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  let e12 : WEdge o := ⟨(t.1.1, t.1.2.1), t.2.1, t.2.2.1, t.2.2.2.2.1⟩
  let e23 : WEdge o := ⟨(t.1.2.1, t.1.2.2), t.2.2.1, t.2.2.2.1, t.2.2.2.2.2⟩
  let e13 : WEdge o := ⟨(t.1.1, t.1.2.2), t.2.1, t.2.2.2.1, lt_trans t.2.2.2.2.1 t.2.2.2.2.2⟩
  have h12_23 : e12 ≠ e23 := fun h => ne_of_lt t.2.2.2.2.1 (congrArg (fun x => x.1.1) h)
  have h12_13 : e12 ≠ e13 := fun h => ne_of_lt t.2.2.2.2.2 (congrArg (fun x => x.1.2) h)
  have h23_13 : e23 ≠ e13 := fun h => ne_of_lt t.2.2.2.2.1 (congrArg (fun x => x.1.1) h).symm
  have hsum : ∀ f : WEdge o → ℝ, (∀ e, e ≠ e12 → e ≠ e23 → e ≠ e13 → f e = 0) →
      ∑ e : WEdge o, f e = f e12 + f e23 + f e13 := by
    intro f hf
    rw [← Finset.sum_subset (Finset.subset_univ ({e12, e23, e13} : Finset (WEdge o)))]
    · rw [Finset.sum_insert (by simp [h12_23, h12_13]),
          Finset.sum_insert (by simp [h23_13]), Finset.sum_singleton]; ring
    · intro e _ hne
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hne
      exact hf e hne.1 hne.2.1 hne.2.2
  rw [hsum]
  · simp only [triBoundaryW, e12, e23, e13]
    have ht12 : (t.1.1, t.1.2.1) ≠ (t.1.2.1, t.1.2.2) := fun h => ne_of_lt t.2.2.2.2.1 (Prod.mk.inj h).1
    have ht13 : (t.1.1, t.1.2.1) ≠ (t.1.1, t.1.2.2) := fun h => ne_of_lt t.2.2.2.2.2 (Prod.mk.inj h).2
    have ht23 : (t.1.2.1, t.1.2.2) ≠ (t.1.1, t.1.2.2) := fun h => ne_of_lt t.2.2.2.2.1 (Prod.mk.inj h).1.symm
    simp only [if_true, if_neg ht23, if_neg ht12.symm, if_neg ht13.symm, if_neg ht23.symm]
    by_cases hv1 : v.1 = t.1.1
    · rw [hv1]; simp [ne_of_lt t.2.2.2.2.1, (ne_of_lt t.2.2.2.2.1).symm,
        ne_of_lt t.2.2.2.2.2, (ne_of_lt t.2.2.2.2.2).symm,
        ne_of_lt (lt_trans t.2.2.2.2.1 t.2.2.2.2.2),
        (ne_of_lt (lt_trans t.2.2.2.2.1 t.2.2.2.2.2)).symm]
    · by_cases hv2 : v.1 = t.1.2.1
      · rw [hv2]; simp [ne_of_lt t.2.2.2.2.1, (ne_of_lt t.2.2.2.2.1).symm,
          ne_of_lt t.2.2.2.2.2, (ne_of_lt t.2.2.2.2.2).symm,
          ne_of_lt (lt_trans t.2.2.2.2.1 t.2.2.2.2.2),
          (ne_of_lt (lt_trans t.2.2.2.2.1 t.2.2.2.2.2)).symm]
      · by_cases hv3 : v.1 = t.1.2.2
        · rw [hv3]; simp [ne_of_lt t.2.2.2.2.1, (ne_of_lt t.2.2.2.2.1).symm,
            ne_of_lt t.2.2.2.2.2, (ne_of_lt t.2.2.2.2.2).symm,
            ne_of_lt (lt_trans t.2.2.2.2.1 t.2.2.2.2.2),
            (ne_of_lt (lt_trans t.2.2.2.2.1 t.2.2.2.2.2)).symm]
        · simp [Ne.symm hv1, Ne.symm hv2, Ne.symm hv3]
  · intro e h1 h2 h3
    have hne1 : e.1 ≠ (t.1.1, t.1.2.1) := fun h => h1 (Subtype.ext h)
    have hne2 : e.1 ≠ (t.1.2.1, t.1.2.2) := fun h => h2 (Subtype.ext h)
    have hne3 : e.1 ≠ (t.1.1, t.1.2.2) := fun h => h3 (Subtype.ext h)
    simp [triBoundaryW, hne1, hne2, hne3]

/-- Helper: pairing `triBoundaryW o t` with `y^o` equals `sineLogF θ o t₁ t₂ t₃`. -/
lemma inner_triBoundaryW_sineLogY {N : ℕ} (θ : AngleData N) (o : Fin N) (t : WTri o) :
    ∑ e : WEdge o, triBoundaryW o t e * sineLogY θ o e.1.1 e.1.2 =
      sineLogF θ o t.1.1 t.1.2.1 t.1.2.2 := by
  let e12 : WEdge o := ⟨(t.1.1, t.1.2.1), t.2.1, t.2.2.1, t.2.2.2.2.1⟩
  let e23 : WEdge o := ⟨(t.1.2.1, t.1.2.2), t.2.2.1, t.2.2.2.1, t.2.2.2.2.2⟩
  let e13 : WEdge o := ⟨(t.1.1, t.1.2.2), t.2.1, t.2.2.2.1, lt_trans t.2.2.2.2.1 t.2.2.2.2.2⟩
  have h12_23 : e12 ≠ e23 := fun h => ne_of_lt t.2.2.2.2.1 (congrArg (fun x => x.1.1) h)
  have h12_13 : e12 ≠ e13 := fun h => ne_of_lt t.2.2.2.2.2 (congrArg (fun x => x.1.2) h)
  have h23_13 : e23 ≠ e13 := fun h => ne_of_lt t.2.2.2.2.1 (congrArg (fun x => x.1.1) h).symm
  rw [← Finset.sum_subset (Finset.subset_univ ({e12, e23, e13} : Finset (WEdge o)))]
  · rw [Finset.sum_insert (by simp [h12_23, h12_13]),
        Finset.sum_insert (by simp [h23_13]), Finset.sum_singleton]
    have ht12 : (t.1.1, t.1.2.1) ≠ (t.1.2.1, t.1.2.2) := fun h => ne_of_lt t.2.2.2.2.1 (Prod.mk.inj h).1
    have ht13 : (t.1.1, t.1.2.1) ≠ (t.1.1, t.1.2.2) := fun h => ne_of_lt t.2.2.2.2.2 (Prod.mk.inj h).2
    have ht23 : (t.1.2.1, t.1.2.2) ≠ (t.1.1, t.1.2.2) := fun h => ne_of_lt t.2.2.2.2.1 (Prod.mk.inj h).1.symm
    simp only [triBoundaryW, e12, e23, e13, if_true, if_neg ht12.symm, if_neg ht13.symm, if_neg ht23.symm]
    unfold sineLogF
    rw [sineLogY_antisymm θ o t.1.1 t.1.2.2]
    ring
  · intro e _ hne
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hne
    have hne1 : e.1 ≠ (t.1.1, t.1.2.1) := fun h => hne.1 (Subtype.ext h)
    have hne2 : e.1 ≠ (t.1.2.1, t.1.2.2) := fun h => hne.2.1 (Subtype.ext h)
    have hne3 : e.1 ≠ (t.1.1, t.1.2.2) := fun h => hne.2.2 (Subtype.ext h)
    simp [triBoundaryW, hne1, hne2, hne3]

/-- Star triples through `s ∈ W` form a basis of `cycleSpaceW o` of exact size `(N - 2).choose 2`. -/
lemma star_triples_basis_cycleSpaceW {N : ℕ} (hN : 3 ≤ N) (o s : Fin N) (hso : s ≠ o) :
    let Jstar : Finset (WTri o) :=
      Finset.univ.filter (fun t => t.1.1 = s ∨ t.1.2.1 = s ∨ t.1.2.2 = s)
    Jstar.card = (N - 2).choose 2 ∧
    LinearIndependent ℝ (fun t : Jstar => triBoundaryW o t.1) ∧
    Submodule.span ℝ (triBoundaryW o '' (Jstar : Set (WTri o))) = cycleSpaceW o ∧
    Module.finrank ℝ (cycleSpaceW o) = (N - 2).choose 2 := by
  intro Jstar
  -- Bijection between Jstar and edges in W \ {s} (i.e. pairs i < j with i, j ∉ {o, s})
  let W2 := {e : Fin N × Fin N // e.1 ≠ o ∧ e.2 ≠ o ∧ e.1 ≠ s ∧ e.2 ≠ s ∧ e.1 < e.2}
  let mkTri : W2 → Jstar := fun ⟨⟨i, j⟩, hio, hjo, his, hjs, hij⟩ =>
    if h1 : s < i then
      ⟨⟨(s, i, j), hso, hio, hjo, h1, hij⟩, by simp [Jstar]⟩
    else if h2 : s < j then
      ⟨⟨(i, s, j), hio, hso, hjo, lt_of_le_of_ne (not_lt.mp h1) his, h2⟩, by simp [Jstar]⟩
    else
      ⟨⟨(i, j, s), hio, hjo, hso, hij, lt_of_le_of_ne (not_lt.mp h2) hjs⟩, by simp [Jstar]⟩
  let offEdge : Jstar → W2 := fun ⟨t, ht⟩ =>
    have hm : t.1.1 = s ∨ t.1.2.1 = s ∨ t.1.2.2 = s := (Finset.mem_filter.mp ht).2
    if h1 : t.1.1 = s then
      ⟨(t.1.2.1, t.1.2.2), t.2.2.1, t.2.2.2.1,
        (h1 ▸ ne_of_lt t.2.2.2.2.1).symm,
        (h1 ▸ ne_of_lt (lt_trans t.2.2.2.2.1 t.2.2.2.2.2)).symm, t.2.2.2.2.2⟩
    else if h2 : t.1.2.1 = s then
      ⟨(t.1.1, t.1.2.2), t.2.1, t.2.2.2.1, h1,
        (h2 ▸ ne_of_lt t.2.2.2.2.2).symm, lt_trans t.2.2.2.2.1 t.2.2.2.2.2⟩
    else
      have h3 : t.1.2.2 = s := by tauto
      ⟨(t.1.1, t.1.2.1), t.2.1, t.2.2.1, h1, h2, t.2.2.2.2.1⟩
  have hbij_lr : Function.LeftInverse offEdge mkTri := by
    intro ⟨⟨i, j⟩, hio, hjo, his, hjs, hij⟩
    dsimp only [mkTri]
    split_ifs with h1 h2
    · simp [offEdge]
    · simp [offEdge, his]
    · simp [offEdge, his, hjs]
  have hbij_rl : Function.RightInverse offEdge mkTri := by
    intro ⟨⟨⟨a, b, c⟩, ha, hb, hc, hab, hbc⟩, ht⟩
    have hm : a = s ∨ b = s ∨ c = s := (Finset.mem_filter.mp ht).2
    dsimp only [offEdge]
    split_ifs with h1 h2
    · subst h1; simp [mkTri, hab]
    · subst h2; simp [mkTri, not_lt_of_gt hab, hbc]
    · have h3 : c = s := by tauto
      subst h3; simp [mkTri, not_lt_of_gt (lt_trans hab hbc), not_lt_of_gt hbc]
  have hcardW2 : Fintype.card W2 = (N - 2).choose 2 := by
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
          invFun := fun ⟨x, hx⟩ =>
            let h := Finset.mem_erase.mp hx
            ⟨x, (Finset.mem_erase.mp h.2).1, h.1⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    let iso := (Fintype.orderIsoFinOfCardEq V2 hcardV2).symm
    rw [← card_strict_pairs (N - 2)]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun e => ⟨(iso ⟨e.1.1, e.2.1, e.2.2.2.1⟩, iso ⟨e.1.2, e.2.2.1, e.2.2.2.2.1⟩),
          iso.strictMono e.2.2.2.2.2⟩
        invFun := fun p =>
          ⟨((iso.symm p.1.1).1, (iso.symm p.1.2).1),
            (iso.symm p.1.1).2.1, (iso.symm p.1.2).2.1,
            (iso.symm p.1.1).2.2, (iso.symm p.1.2).2.2, iso.symm.strictMono p.2⟩
        left_inv := fun ⟨⟨_, _⟩, _, _, _, _, _⟩ => by simp
        right_inv := fun ⟨⟨_, _⟩, _⟩ => by simp }
  have hcardJ : Jstar.card = (N - 2).choose 2 := by
    rw [← Fintype.card_coe, Fintype.card_congr ⟨offEdge, mkTri, hbij_rl, hbij_lr⟩, hcardW2]
  -- Off-edge sign property: triBoundaryW o t evaluated at offEdge t' is ±1 if t = t' else 0!
  have hoff_eval : ∀ (t t' : Jstar),
      let e' : WEdge o := ⟨(offEdge t').1, (offEdge t').2.1, (offEdge t').2.2.1, (offEdge t').2.2.2.2.2⟩
      triBoundaryW o t.1 e' =
        if t = t' then (if t.1.1.2.1 = s then -1 else 1) else 0 := by
    intro t t' e'
    have he'_nos : e'.1.1 ≠ s ∧ e'.1.2 ≠ s := ⟨(offEdge t').2.2.2.1, (offEdge t').2.2.2.2.1⟩
    by_cases heq : t = t'
    · subst heq
      rw [if_pos rfl]
      have hm : t.1.1.1 = s ∨ t.1.1.2.1 = s ∨ t.1.1.2.2 = s := (Finset.mem_filter.mp t.2).2
      dsimp only [e']
      by_cases h1 : t.1.1.1 = s
      · have hns : t.1.1.2.1 ≠ s := (h1 ▸ ne_of_lt t.1.2.2.2.2.1).symm
        have heq1 : (offEdge t).1 = (t.1.1.2.1, t.1.1.2.2) := by simp [offEdge, h1]
        have hne1 : (t.1.1.2.1, t.1.1.2.2) ≠ (t.1.1.1, t.1.1.2.1) :=
          fun h => ne_of_lt t.1.2.2.2.2.1 (Prod.mk.inj h).1.symm
        unfold triBoundaryW
        rw [heq1, if_neg hne1, if_pos rfl, if_neg hns]
      · by_cases h2 : t.1.1.2.1 = s
        · have heq2 : (offEdge t).1 = (t.1.1.1, t.1.1.2.2) := by simp [offEdge, h1, h2]
          have hne1 : (t.1.1.1, t.1.1.2.2) ≠ (t.1.1.1, t.1.1.2.1) :=
            fun h => ne_of_lt t.1.2.2.2.2.2 (Prod.mk.inj h).2.symm
          have hne2 : (t.1.1.1, t.1.1.2.2) ≠ (t.1.1.2.1, t.1.1.2.2) :=
            fun h => ne_of_lt t.1.2.2.2.2.1 (Prod.mk.inj h).1
          unfold triBoundaryW
          rw [heq2, if_neg hne1, if_neg hne2, if_pos rfl, if_pos h2]
        · have heq3 : (offEdge t).1 = (t.1.1.1, t.1.1.2.1) := by simp [offEdge, h1, h2]
          unfold triBoundaryW
          rw [heq3, if_pos rfl, if_neg h2]
    · rw [if_neg heq]
      -- If triBoundaryW o t.1 e' ≠ 0, then e'.1 is one of the 3 edges of t.1; since neither endpoint
      -- of e' is s and t.1 contains s, e'.1 MUST equal (offEdge t).1, so offEdge t = offEdge t', contradicting heq!
      by_contra hnz
      unfold triBoundaryW at hnz
      have hpair : e'.1 = (t.1.1.1, t.1.1.2.1) ∨ e'.1 = (t.1.1.2.1, t.1.1.2.2) ∨ e'.1 = (t.1.1.1, t.1.1.2.2) := by
        split_ifs at hnz with c1 c2 c3
        · exact Or.inl c1
        · exact Or.inr (Or.inl c2)
        · exact Or.inr (Or.inr c3)
        · exact absurd rfl hnz
      have hoff_eq : offEdge t = offEdge t' := by
        apply Subtype.ext
        have hm : t.1.1.1 = s ∨ t.1.1.2.1 = s ∨ t.1.1.2.2 = s := (Finset.mem_filter.mp t.2).2
        rcases hpair with hp | hp | hp
        · have hns1 : t.1.1.1 ≠ s := fun h => he'_nos.1 (by rw [hp]; exact h)
          have hns2 : t.1.1.2.1 ≠ s := fun h => he'_nos.2 (by rw [hp]; exact h)
          have h3 : t.1.1.2.2 = s := by tauto
          simp only [offEdge, dif_neg hns1, dif_neg hns2]
          exact hp.symm
        · have hns2 : t.1.1.2.1 ≠ s := fun h => he'_nos.1 (by rw [hp]; exact h)
          have hns3 : t.1.1.2.2 ≠ s := fun h => he'_nos.2 (by rw [hp]; exact h)
          have h1 : t.1.1.1 = s := by tauto
          simp only [offEdge, dif_pos h1]
          exact hp.symm
        · have hns1 : t.1.1.1 ≠ s := fun h => he'_nos.1 (by rw [hp]; exact h)
          have hns3 : t.1.1.2.2 ≠ s := fun h => he'_nos.2 (by rw [hp]; exact h)
          have h2 : t.1.1.2.1 = s := by tauto
          simp only [offEdge, dif_neg hns1, dif_pos h2]
          exact hp.symm
      exact heq (by rw [← hbij_rl t, ← hbij_rl t', hoff_eq])
  have hli : LinearIndependent ℝ (fun t : Jstar => triBoundaryW o t.1) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg t'
    set e' : WEdge o := ⟨(offEdge t').1, (offEdge t').2.1, (offEdge t').2.2.1, (offEdge t').2.2.2.2.2⟩
    have hev : ∑ t : Jstar, g t * triBoundaryW o t.1 e' = 0 := by
      have h0 := congrFun hg e'
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h0
    have hterm : ∀ t : Jstar, g t * triBoundaryW o t.1 e' =
        if t = t' then g t * (if t.1.1.2.1 = s then -1 else 1) else 0 := by
      intro t
      rw [hoff_eval t t']; split_ifs <;> ring
    simp_rw [hterm] at hev
    rw [Finset.sum_ite_eq'] at hev
    simp only [Finset.mem_univ, ↓reduceIte] at hev
    split_ifs at hev <;> linarith
  have hspan : Submodule.span ℝ (triBoundaryW o '' (Jstar : Set (WTri o))) = cycleSpaceW o := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨t, _, rfl⟩
      exact triBoundaryW_mem_cycleSpaceW o t
    · intro c hc
      -- Subtract off the Jstar combination matching c on every non-s edge
      let coeff : Jstar → ℝ := fun t =>
        let e : WEdge o := ⟨(offEdge t).1, (offEdge t).2.1, (offEdge t).2.2.1, (offEdge t).2.2.2.2.2⟩
        (if t.1.1.2.1 = s then -1 else 1) * c e
      let c_star : WEdge o → ℝ := ∑ t : Jstar, coeff t • triBoundaryW o t.1
      have hc_star_mem : c_star ∈ Submodule.span ℝ (triBoundaryW o '' (Jstar : Set (WTri o))) := by
        apply Submodule.sum_mem
        intro t _
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t.1, t.2, rfl⟩)
      have hdiff_cyc : c - c_star ∈ cycleSpaceW o :=
        Submodule.sub_mem _ hc (by
          have hle : Submodule.span ℝ (triBoundaryW o '' (Jstar : Set (WTri o))) ≤ cycleSpaceW o := by
            rw [Submodule.span_le]; rintro _ ⟨t, _, rfl⟩; exact triBoundaryW_mem_cycleSpaceW o t
          exact hle hc_star_mem)
      -- c - c_star vanishes on every edge NOT incident to s
      have hzero_nos : ∀ e : WEdge o, e.1.1 ≠ s → e.1.2 ≠ s → (c - c_star) e = 0 := by
        intro e h1 h2
        let w : W2 := ⟨e.1, e.2.1, e.2.2.1, h1, h2, e.2.2.2⟩
        let t' : Jstar := mkTri w
        have he_eq : (⟨(offEdge t').1, (offEdge t').2.1, (offEdge t').2.2.1, (offEdge t').2.2.2.2.2⟩ : WEdge o) = e := by
          apply Subtype.ext
          change (offEdge (mkTri w)).1 = e.1
          rw [hbij_lr w]
        simp only [Pi.sub_apply, c_star, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [← he_eq]
        simp_rw [hoff_eval _ t', mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        dsimp only [coeff]
        split_ifs <;> ring
      -- Now for every edge incident to s, (incMapW o (c - c_star)) v = 0 at the non-s endpoint v forces 0!
      have hdiff_zero : c - c_star = 0 := by
        funext e
        by_cases h1 : e.1.1 = s
        · have h2 : e.1.2 ≠ s := fun h => ne_of_lt e.2.2.2 (h1.trans h.symm)
          have hinc : incMapW o (c - c_star) ⟨e.1.2, e.2.2.1⟩ = 0 := congrFun hdiff_cyc _
          simp only [incMapW, LinearMap.coe_mk, AddHom.coe_mk] at hinc
          have hsingle : ∀ e' : WEdge o, e' ≠ e →
              (if e'.1.2 = e.1.2 then (1 : ℝ) else if e'.1.1 = e.1.2 then -1 else 0) * (c - c_star) e' = 0 := by
            intro e' he'
            by_cases ha : e'.1.2 = e.1.2
            · have hb : e'.1.1 ≠ s := fun hs => he' (Subtype.ext (Prod.ext (hs.trans h1.symm) ha))
              have hc' : e'.1.2 ≠ s := ha ▸ h2
              rw [hzero_nos e' hb hc', mul_zero]
            · by_cases hb : e'.1.1 = e.1.2
              · have hc1 : e'.1.1 ≠ s := hb ▸ h2
                have hc2' : e'.1.2 ≠ s := ne_of_gt (lt_trans (h1 ▸ e.2.2.2) (hb ▸ e'.2.2.2))
                rw [hzero_nos e' hc1 hc2', mul_zero]
              · simp [ha, hb]
          rw [Finset.sum_eq_single e (fun e' _ he' => hsingle e' he') (by simp)] at hinc
          simp only [if_true, one_mul] at hinc
          exact hinc
        · by_cases h2 : e.1.2 = s
          · have hinc : incMapW o (c - c_star) ⟨e.1.1, e.2.1⟩ = 0 := congrFun hdiff_cyc _
            simp only [incMapW, LinearMap.coe_mk, AddHom.coe_mk] at hinc
            have hsingle : ∀ e' : WEdge o, e' ≠ e →
                (if e'.1.2 = e.1.1 then (1 : ℝ) else if e'.1.1 = e.1.1 then -1 else 0) * (c - c_star) e' = 0 := by
              intro e' he'
              by_cases ha : e'.1.2 = e.1.1
              · have hc1 : e'.1.1 ≠ s := ne_of_lt (lt_trans e'.2.2.2 (ha ▸ (h2 ▸ e.2.2.2)))
                have hc2 : e'.1.2 ≠ s := ha ▸ h1
                rw [hzero_nos e' hc1 hc2, mul_zero]
              · by_cases hb : e'.1.1 = e.1.1
                · have hc2 : e'.1.2 ≠ s := fun hs => he' (Subtype.ext (Prod.ext hb (hs.trans h2.symm)))
                  rw [hzero_nos e' (hb ▸ h1) hc2, mul_zero]
                · simp [ha, hb]
            rw [Finset.sum_eq_single e (fun e' _ he' => hsingle e' he') (by simp)] at hinc
            simp only [if_neg (ne_of_lt e.2.2.2).symm, if_true, neg_one_mul, neg_eq_zero] at hinc
            exact hinc
          · exact hzero_nos e h1 h2
      have hceq : c = c_star := sub_eq_zero.mp hdiff_zero
      rw [hceq]; exact hc_star_mem
  have hdim : Module.finrank ℝ (cycleSpaceW o) = (N - 2).choose 2 := by
    rw [← hspan]
    have himg : triBoundaryW o '' (Jstar : Set (WTri o)) = Set.range (fun t : Jstar => triBoundaryW o t.1) := by
      ext x; simp
    rw [himg, finrank_span_eq_card hli, Fintype.card_coe, hcardJ]
  exact ⟨hcardJ, hli, hspan, hdim⟩

/-! ### Edge-Argument Perturbation (Equation 8) and Local Sharpness for Theorem 1(2) -/

/-- Applying edge-argument changes `q : EdgeIdx N → ℝ` along chirotope `χ`:
`θ'(i, j, k) = θ(i, j, k) + χ(i, j, k) * (q_{ik} - q_{ij})`. -/
def edgeArgChange {N : ℕ} (χ : Fin N → Fin N → Fin N → ℝ) (q : EdgeIdx N → ℝ) : AngleData N :=
  fun t =>
    let i := t.1.1
    let j := t.1.2.1
    let k := t.1.2.2
    let qik : ℝ := if h : i < k then q ⟨(i, k), h⟩
                   else q ⟨(k, i), lt_of_le_of_ne (not_lt.mp h) t.2.2.1.symm⟩
    let qij : ℝ := if h : i < j then q ⟨(i, j), h⟩
                   else q ⟨(j, i), lt_of_le_of_ne (not_lt.mp h) t.2.1.symm⟩
    χ i j k * (qik - qij)

lemma edgeArgChange_angleAt {N : ℕ} {χ : Fin N → Fin N → Fin N → ℝ} (hχ : IsAltSign χ)
    (q : EdgeIdx N → ℝ) {i j k : Fin N} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let qval (a b : Fin N) (hab : a ≠ b) : ℝ :=
      if h : a < b then q ⟨(a, b), h⟩ else q ⟨(b, a), lt_of_le_of_ne (not_lt.mp h) hab.symm⟩
    angleAt (edgeArgChange χ q) i j k = χ i j k * (qval i k hik - qval i j hij) := by
  intro qval
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · rw [angleAt_eq_of_lt _ hij hik hlt]; rfl
  · rw [angleAt_eq_of_gt _ hij hik hgt]
    dsimp only [edgeArgChange]
    rw [hχ.2.1 i j k hij hik hjk]
    ring

lemma edgeArgChange_mem_LinearHomSpace {N : ℕ} {χ : Fin N → Fin N → Fin N → ℝ}
    (hχ : IsAltSign χ) (r : Fin N) (q : EdgeIdx N → ℝ) :
    edgeArgChange χ q ∈ LinearHomSpace χ r := by
  let qval (a b : Fin N) (hab : a ≠ b) : ℝ :=
    if h : a < b then q ⟨(a, b), h⟩ else q ⟨(b, a), lt_of_le_of_ne (not_lt.mp h) hab.symm⟩
  have hqsymm : ∀ a b : Fin N, (hab : a ≠ b) → qval a b hab = qval b a hab.symm := by
    intro a b hab
    dsimp only [qval]
    rcases lt_or_gt_of_ne hab with h | h
    · rw [dif_pos h, dif_neg (not_lt_of_gt h)]
    · rw [dif_neg (not_lt_of_gt h), dif_pos h]
  have hχsq : ∀ a b c : Fin N, a ≠ b → a ≠ c → b ≠ c → χ a b c * χ a b c = 1 := by
    intro a b c h1 h2 h3; rcases hχ.1 a b c h1 h2 h3 with h | h <;> rw [h] <;> norm_num
  constructor
  · intro i j k l hij hik hil hjk hkl
    have hjl := lt_trans hjk hkl
    rw [edgeArgChange_angleAt hχ q hij hik (ne_of_lt hjk),
        edgeArgChange_angleAt hχ q hik hil (ne_of_lt hkl),
        edgeArgChange_angleAt hχ q hil hij (ne_of_lt hjl).symm]
    have h1 := hχsq i j k hij hik (ne_of_lt hjk)
    have h2 := hχsq i k l hik hil (ne_of_lt hkl)
    have h3 := hχsq i l j hil hij (ne_of_lt hjl).symm
    linear_combination (qval i k hik - qval i j hij) * h1 +
      (qval i l hil - qval i k hik) * h2 + (qval i j hij - qval i l hil) * h3
  · intro j k hjr hkr hjk
    rw [edgeArgChange_angleAt hχ q hjr.symm hkr.symm hjk,
        edgeArgChange_angleAt hχ q hjr hjk hkr.symm,
        edgeArgChange_angleAt hχ q hkr hjk.symm hjr.symm]
    have hc1 : χ j r k = -χ r j k := altSign_swap_first_two hχ hjr.symm hkr.symm hjk
    have hc2' : χ k r j = χ r j k := altSign_cyclic2 hχ hjr.symm hkr.symm hjk
    change χ r j k * (qval r k hkr.symm - qval r j hjr.symm) +
        χ j r k * (qval j k hjk - qval j r hjr) +
        χ k r j * (qval k j hjk.symm - qval k r hkr) = 0
    rw [hc1, hc2', hqsymm j r hjr, hqsymm k r hkr, hqsymm k j hjk.symm]
    ring

/-! ### Main Theorems `C1` and `C2` -/

/-- **C1 (Theorem 1, part 1):** Let `N ≥ 3`. For every reference `p_ref` with no three collinear
points, every root `r`, every choice `ord` of one ordering per four-set, and every table `θ` with
all angles in `(0, π)`, the linear system `(S) + (T_r)` and the sine-law equation `(5)` on every
four-set hold iff `θ` has a planar realization with the chirotope of `p_ref`. Any two realizations
of one table are similar (reflections allowed). For any alternating `±1` sign assignment `χ`,
realizable or not, a table with all angles in `(0, π)` that satisfies the same equations has a
realization with signs `χ`. A table with all angles in `(0, π)` is realizable iff some alternating
`χ`, root and choice of orderings pass. -/
theorem theorem1_part1_reference_conjecture {N : ℕ} (hN : 3 ≤ N) :
    (∀ (p_ref : Fin N → ℝ × ℝ), NoThreeCollinear p_ref →
      ∀ (r : Fin N) (ord : QuadIdx N → Fin N × Fin N × Fin N × Fin N),
        IsValidQuadOrdering ord →
        ∀ (θ : AngleData N), IsValidAngleData θ →
          ((SatisfiesLinear (chirotope p_ref) r θ ∧
              ∀ q : QuadIdx N,
                let t := ord q
                sineRatioProd θ t.1 t.2.1 t.2.2.1 t.2.2.2 = 0) ↔
            ∃ p : Fin N → ℝ × ℝ, Realizes p θ ∧ chirotope p = chirotope p_ref)) ∧
    (∀ (θ : AngleData N) (p q : Fin N → ℝ × ℝ),
      Realizes p θ → Realizes q θ → SimilarConfigs p q) ∧
    (∀ (χ : Fin N → Fin N → Fin N → ℝ), IsAltSign χ →
      ∀ (r : Fin N) (ord : QuadIdx N → Fin N × Fin N × Fin N × Fin N),
        IsValidQuadOrdering ord →
        ∀ (θ : AngleData N), IsValidAngleData θ →
          SatisfiesLinear χ r θ →
          (∀ q : QuadIdx N,
            let t := ord q
            sineRatioProd θ t.1 t.2.1 t.2.2.1 t.2.2.2 = 0) →
          ∃ p : Fin N → ℝ × ℝ, Realizes p θ ∧
            ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k → chirotope p i j k = χ i j k) ∧
    (∀ (θ : AngleData N), IsValidAngleData θ →
      (IsRealizable θ ↔
        ∃ (χ : Fin N → Fin N → Fin N → ℝ) (r : Fin N)
          (ord : QuadIdx N → Fin N × Fin N × Fin N × Fin N),
          IsAltSign χ ∧ IsValidQuadOrdering ord ∧
          SatisfiesLinear χ r θ ∧
          ∀ q : QuadIdx N,
            let t := ord q
            sineRatioProd θ t.1 t.2.1 t.2.2.1 t.2.2.2 = 0)) := by
  -- Helper proving sufficiency for ANY alternating sign χ
  have hsuff : ∀ (χ : Fin N → Fin N → Fin N → ℝ), IsAltSign χ →
      ∀ (r : Fin N) (ord : QuadIdx N → Fin N × Fin N × Fin N × Fin N),
        IsValidQuadOrdering ord →
        ∀ (θ : AngleData N), IsValidAngleData θ →
          SatisfiesLinear χ r θ →
          (∀ q : QuadIdx N,
            let t := ord q
            sineRatioProd θ t.1 t.2.1 t.2.2.1 t.2.2.2 = 0) →
          ∃ p : Fin N → ℝ × ℝ, Realizes p θ ∧
            ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k → chirotope p i j k = χ i j k := by
    intro χ hχ r ord hord θ hθ hlin hsine
    obtain ⟨⟨α, hα_diff, hα_opp⟩, hT⟩ := aligned_angles_of_linear hN hχ hθ hlin
    let o : Fin N := ⟨0, by omega⟩
    let s : Fin N := ⟨1, by omega⟩
    have hso : s ≠ o := by intro h; simp [o, s, Fin.ext_iff] at h
    -- Check that sineLogF θ o t1 t2 t3 = 0 for every WTri o
    have hF_all : ∀ t : WTri o, sineLogF θ o t.1.1 t.1.2.1 t.1.2.2 = 0 := by
      intro t
      -- Sort {o, t1, t2, t3} into a QuadIdx N
      let S : Finset (Fin N) := {o, t.1.1, t.1.2.1, t.1.2.2}
      have hcardS : S.card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [t.2.1.symm, t.2.2.1.symm, t.2.2.2.1.symm]),
            Finset.card_insert_of_notMem (by simp [ne_of_lt t.2.2.2.2.1, ne_of_lt (lt_trans t.2.2.2.2.1 t.2.2.2.2.2)]),
            Finset.card_pair (ne_of_lt t.2.2.2.2.2)]
      let e := S.orderEmbOfFin hcardS
      let q : QuadIdx N := ⟨(e 0, e 1, e 2, e 3),
        e.strictMono (by decide), e.strictMono (by decide), e.strictMono (by decide)⟩
      have hqset : ({q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2} : Finset (Fin N)) = S := by
        ext x
        simp only [q, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl | rfl) <;> exact Finset.orderEmbOfFin_mem S hcardS _
        · intro hx
          have hmem : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hx
          obtain ⟨k, hk⟩ := hmem
          fin_cases k <;> simp [hk.symm]
      obtain ⟨h1, h2, h3, h4, h5, h6, hqs⟩ := hord q
      have hrat0 := hsine q
      have hF0 : sineLogF θ (ord q).1 (ord q).2.1 (ord q).2.2.1 (ord q).2.2.2 = 0 :=
        (sineLogF_eq_zero_iff_sineRatioProd hθ h1 h2 h3 h4 h5 h6).mpr hrat0
      exact sineLogF_eq_zero_perm_of_aligned hχ hθ hT hα_diff hα_opp
        h1 h2 h3 h4 h5 h6
        t.2.1.symm t.2.2.1.symm t.2.2.2.1.symm
        (ne_of_lt t.2.2.2.2.1) (ne_of_lt (lt_trans t.2.2.2.2.1 t.2.2.2.2.2)) (ne_of_lt t.2.2.2.2.2)
        (by rw [hqs, hqset]) hF0
    -- Define log-radii ρ via star through s: ρ s = 0, ρ i = sineLogY θ o s i for i ≠ o, s
    let yvec : WEdge o → ℝ := fun e => sineLogY θ o e.1.1 e.1.2
    obtain ⟨_, _, hspan, _⟩ := star_triples_basis_cycleSpaceW hN o s hso
    have hy_mem : yvec ∈ LinearMap.range (coboundaryW o) := by
      rw [mem_range_coboundaryW_iff]
      intro c hc
      rw [← hspan] at hc
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hc
      · rintro _ ⟨t, _, rfl⟩
        rw [inner_triBoundaryW_sineLogY]
        exact hF_all t
      · simp
      · intro x y _ _ hx hy
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hx, hy, add_zero]
      · intro a x _ hx
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hx, mul_zero]
    obtain ⟨φ, hφ⟩ := hy_mem
    let ρ : Fin N → ℝ := fun i => if h : i = o then 0 else φ ⟨i, h⟩
    have hρ : ∀ i j : Fin N, i ≠ o → j ≠ o → i ≠ j → ρ j - ρ i = sineLogY θ o i j := by
      intro i j hio hjo hij
      simp only [ρ, dif_neg hio, dif_neg hjo]
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact congrFun hφ ⟨(i, j), hio, hjo, hlt⟩
      · have h := congrFun hφ ⟨(j, i), hjo, hio, hgt⟩
        change φ ⟨i, hio⟩ - φ ⟨j, hjo⟩ = sineLogY θ o j i at h
        rw [sineLogY_antisymm θ o i j] at h
        linarith
    exact reconstruct_from_aligned_angles hχ hθ hT hα_diff hα_opp ρ hρ
  refine ⟨?_, ?_, hsuff, ?_⟩
  · -- Part 1a: reference branch iff
    intro p_ref hp_ref r ord hord θ hθ
    constructor
    · rintro ⟨hlin, hsine⟩
      obtain ⟨p, hp, hchi⟩ := hsuff (chirotope p_ref) (chirotope_isAltSign hp_ref) r ord hord θ hθ hlin hsine
      exact ⟨p, hp, chirotope_eq_of_eq_distinct hchi⟩
    · rintro ⟨p, ⟨hnc, htab⟩, hchi⟩
      subst htab
      rw [← hchi]
      refine ⟨⟨realizedTable_satisfiesS hnc, realizedTable_satisfiesTr hnc r⟩, ?_⟩
      intro q
      obtain ⟨h1, h2, h3, h4, h5, h6, _⟩ := hord q
      exact (sineLogF_eq_zero_iff_sineRatioProd (realizedTable_valid hnc) h1 h2 h3 h4 h5 h6).mp
        (realizedTable_sineLogF_eq_zero hnc h1 h2 h3 h4 h5 h6)
  · -- Part 1b: uniqueness up to similarity
    intro θ p q hp hq
    exact realizes_unique_similar hN hp hq
  · -- Part 1d: unrestricted realizability iff ∃ passing branch
    intro θ hθ
    constructor
    · rintro ⟨p, hnc, htab⟩
      let r : Fin N := ⟨0, by omega⟩
      let ord : QuadIdx N → Fin N × Fin N × Fin N × Fin N := fun q => q.1
      have hord : IsValidQuadOrdering ord := by
        intro q
        exact ⟨ne_of_lt q.2.1, ne_of_lt (lt_trans q.2.1 q.2.2.1),
          ne_of_lt (lt_trans (lt_trans q.2.1 q.2.2.1) q.2.2.2),
          ne_of_lt q.2.2.1, ne_of_lt (lt_trans q.2.2.1 q.2.2.2), ne_of_lt q.2.2.2, rfl⟩
      refine ⟨chirotope p, r, ord, chirotope_isAltSign hnc, hord, ?_, ?_⟩
      · subst htab; exact ⟨realizedTable_satisfiesS hnc, realizedTable_satisfiesTr hnc r⟩
      · intro q; subst htab
        obtain ⟨h1, h2, h3, h4, h5, h6, _⟩ := hord q
        exact (sineLogF_eq_zero_iff_sineRatioProd (realizedTable_valid hnc) h1 h2 h3 h4 h5 h6).mp
          (realizedTable_sineLogF_eq_zero hnc h1 h2 h3 h4 h5 h6)
    · rintro ⟨χ, r, ord, hχ, hord, hlin, hsine⟩
      obtain ⟨p, hp, _⟩ := hsuff χ hχ r ord hord θ hθ hlin hsine
      exact ⟨p, hp⟩

/-- **C2 (Theorem 1, part 2):** Let `N ≥ 3`. For alternating signs `χ`, any root `r` and any table
with angles in `(0, π)`, `(S) + (T_r)` implies `(T)` and makes all hub tests on four distinct points
equivalent as zero tests. For the signs of a reference with no three collinear points, any pivot
`o`, any set `J` of triples in `W = V \ {o}` and one hub on each `{o} ∪ t`, the tests on `J` suffice
for every such table on the branch iff the oriented boundaries of `J` span the cycle space of `K_W`.
A spanning `J` has at least `C(N - 2, 2)` triples, and the triples through any fixed `s ≠ o` span
with exactly that many. If `J` does not span, then arbitrarily close to every realizable table on
the branch there are non-realizable tables on the branch, with angles in `(0, π)`, passing the tests
on `J`. -/
theorem theorem1_part2_pivot_cycle_span {N : ℕ} (hN : 3 ≤ N) :
    (∀ (χ : Fin N → Fin N → Fin N → ℝ), IsAltSign χ →
      ∀ (r : Fin N) (θ : AngleData N), IsValidAngleData θ → SatisfiesLinear χ r θ →
        SatisfiesT θ ∧
        ∀ (a b c d' : Fin N),
          a ≠ b → a ≠ c → a ≠ d' → b ≠ c → b ≠ d' → c ≠ d' →
          (sineLogF θ a b c d' = 0 ↔ sineLogF θ b a c d' = 0) ∧
          (sineLogF θ a b c d' = 0 ↔ sineLogF θ a c b d' = 0)) ∧
    (∀ (p_ref : Fin N → ℝ × ℝ), NoThreeCollinear p_ref →
      ∀ (r o : Fin N) (J : Finset (WTri o))
        (hubChoice : WTri o → Fin N × Fin N × Fin N × Fin N),
        (∀ t : WTri o,
          let hc := hubChoice t
          hc.1 ≠ hc.2.1 ∧ hc.1 ≠ hc.2.2.1 ∧ hc.1 ≠ hc.2.2.2 ∧
          hc.2.1 ≠ hc.2.2.1 ∧ hc.2.1 ≠ hc.2.2.2 ∧ hc.2.2.1 ≠ hc.2.2.2 ∧
          ({hc.1, hc.2.1, hc.2.2.1, hc.2.2.2} : Finset (Fin N)) = {o, t.1.1, t.1.2.1, t.1.2.2}) →
        ((∀ θ : AngleData N, IsValidAngleData θ → SatisfiesLinear (chirotope p_ref) r θ →
            (∀ t ∈ J, let hc := hubChoice t; sineLogF θ hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 = 0) →
            IsRealizable θ) ↔
          Submodule.span ℝ (triBoundaryW o '' (J : Set (WTri o))) = cycleSpaceW o) ∧
        (Submodule.span ℝ (triBoundaryW o '' (J : Set (WTri o))) = cycleSpaceW o →
          (N - 2).choose 2 ≤ J.card) ∧
        (Submodule.span ℝ (triBoundaryW o '' (J : Set (WTri o))) ≠ cycleSpaceW o →
          ∀ (p₀ : Fin N → ℝ × ℝ), NoThreeCollinear p₀ → chirotope p₀ = chirotope p_ref →
            ∀ ε : ℝ, 0 < ε →
              ∃ θ : AngleData N,
                IsValidAngleData θ ∧ SatisfiesLinear (chirotope p_ref) r θ ∧
                (∀ t ∈ J, let hc := hubChoice t; sineLogF θ hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 = 0) ∧
                (∀ idx : AngleTriple N, |θ idx - realizedTable p₀ idx| < ε) ∧
                ¬ IsRealizable θ)) ∧
    (∀ (o s : Fin N), s ≠ o →
      let Jstar : Finset (WTri o) :=
        Finset.univ.filter (fun t => t.1.1 = s ∨ t.1.2.1 = s ∨ t.1.2.2 = s)
      Jstar.card = (N - 2).choose 2 ∧
      Submodule.span ℝ (triBoundaryW o '' (Jstar : Set (WTri o))) = cycleSpaceW o) := by
  -- Prove the local sharpness perturbation lemma first (used for both necessity and part 2d!)
  have hperturb : ∀ (p_ref : Fin N → ℝ × ℝ), NoThreeCollinear p_ref →
      ∀ (r o : Fin N) (J : Finset (WTri o))
        (hubChoice : WTri o → Fin N × Fin N × Fin N × Fin N),
        (∀ t : WTri o,
          let hc := hubChoice t
          hc.1 ≠ hc.2.1 ∧ hc.1 ≠ hc.2.2.1 ∧ hc.1 ≠ hc.2.2.2 ∧
          hc.2.1 ≠ hc.2.2.1 ∧ hc.2.1 ≠ hc.2.2.2 ∧ hc.2.2.1 ≠ hc.2.2.2 ∧
          ({hc.1, hc.2.1, hc.2.2.1, hc.2.2.2} : Finset (Fin N)) = {o, t.1.1, t.1.2.1, t.1.2.2}) →
        Submodule.span ℝ (triBoundaryW o '' (J : Set (WTri o))) ≠ cycleSpaceW o →
        ∀ (p₀ : Fin N → ℝ × ℝ), NoThreeCollinear p₀ → chirotope p₀ = chirotope p_ref →
          ∀ ε : ℝ, 0 < ε →
            ∃ θ : AngleData N,
              IsValidAngleData θ ∧ SatisfiesLinear (chirotope p_ref) r θ ∧
              (∀ t ∈ J, let hc := hubChoice t; sineLogF θ hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 = 0) ∧
              (∀ idx : AngleTriple N, |θ idx - realizedTable p₀ idx| < ε) ∧
              ¬ IsRealizable θ := by
    intro p_ref hp_ref r o J hubChoice hhc hne p₀ hp₀ hchi₀ ε hε
    let SJ := Submodule.span ℝ (triBoundaryW o '' (J : Set (WTri o)))
    have hSJ_le : SJ ≤ cycleSpaceW o := by
      rw [Submodule.span_le]; rintro _ ⟨t, _, rfl⟩; exact triBoundaryW_mem_cycleSpaceW o t
    have hlt : SJ < cycleSpaceW o := lt_of_le_of_ne hSJ_le hne
    obtain ⟨c0, hc0_cyc, hc0_notSJ⟩ := SetLike.exists_of_lt hlt
    obtain ⟨l, hlc0, hlSJ⟩ := Submodule.exists_le_ker_of_notMem hc0_notSJ
    -- Represent l as inner product with w : WEdge o → ℝ
    let w : WEdge o → ℝ := fun e => l (fun e' => if e' = e then 1 else 0)
    have hl_eq : ∀ f : WEdge o → ℝ, l f = ∑ e : WEdge o, f e * w e := by
      intro f
      have hf : f = ∑ e : WEdge o, f e • (fun e' => if e' = e then (1 : ℝ) else 0) := by
        funext e'
        simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      conv_lhs => rw [hf, map_sum]
      apply Finset.sum_congr rfl
      intro e _; rw [map_smul, smul_eq_mul]
    have hw_J : ∀ t ∈ J, ∑ e : WEdge o, triBoundaryW o t e * w e = 0 := by
      intro t ht
      rw [← hl_eq]
      exact hlSJ (Submodule.subset_span ⟨t, ht, rfl⟩)
    have hw_c0 : ∑ e : WEdge o, c0 e * w e ≠ 0 := by
      rw [← hl_eq]; exact hlc0
    set θ₀ := realizedTable p₀
    have hθ₀_valid := realizedTable_valid hp₀
    have hT₀ := realizedTable_satisfiesT hp₀
    have hχ := chirotope_isAltSign hp_ref
    -- Define smooth family of edge-argument perturbations q_τ supported ONLY on WEdge o
    let q_tau : ℝ → EdgeIdx N → ℝ := fun τ e =>
      if h : e.1.1 ≠ o ∧ e.1.2 ≠ o then
        let ew : WEdge o := ⟨e.1, h.1, h.2, e.2⟩
        let A := angleAt θ₀ o e.1.1 e.1.2
        let y0 := sineLogY θ₀ o e.1.1 e.1.2
        let B0 := angleAt θ₀ e.1.1 o e.1.2
        chirotope p_ref e.1.1 o e.1.2 * (invStarAngle A (y0 + τ * w ew) - B0)
      else 0
    have hq_cont : ∀ e : EdgeIdx N, Continuous (fun τ : ℝ => q_tau τ e) := by
      intro e
      dsimp only [q_tau]
      split_ifs with h
      · exact continuous_const.mul
          (((contDiff_invStarAngle.continuous).comp
            (continuous_const.add (continuous_id.mul continuous_const))).sub continuous_const)
      · exact continuous_const
    have hq_zero : ∀ e : EdgeIdx N, q_tau 0 e = 0 := by
      intro e
      dsimp only [q_tau]
      split_ifs with h
      · simp only [zero_mul, add_zero]
        have hA := hθ₀_valid.pos h.1.symm h.2.symm (ne_of_lt e.2)
        have hB := hθ₀_valid.pos h.1 (ne_of_lt e.2) h.2.symm
        have hC := hθ₀_valid.pos h.2 (ne_of_lt e.2).symm h.1.symm
        have hsum := hT₀ o e.1.1 e.1.2 h.1.symm h.2.symm (ne_of_lt e.2)
        have hCeq : angleAt θ₀ e.1.2 o e.1.1 = Real.pi - angleAt θ₀ o e.1.1 e.1.2 - angleAt θ₀ e.1.1 o e.1.2 := by
          linarith
        have hy : sineLogY θ₀ o e.1.1 e.1.2 =
            Real.log (Real.sin (angleAt θ₀ e.1.1 o e.1.2)) -
              Real.log (Real.sin (Real.pi - angleAt θ₀ o e.1.1 e.1.2 - angleAt θ₀ e.1.1 o e.1.2)) := by
          unfold sineLogY; rw [hCeq]
        rw [hy, invStarAngle_log_sin_ratio hA hB (by linarith), sub_self, mul_zero]
      · rfl
    -- Choose margin m > 0 so that |q_tau τ e| < m/2 implies validity AND |θ_τ - θ₀| < ε
    have hne_tri : (Finset.univ : Finset (AngleTriple N)).Nonempty :=
      ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩), by simp [Fin.ext_iff], by simp [Fin.ext_iff],
        by simp [Fin.lt_def]⟩, Finset.mem_univ _⟩
    let m : ℝ := min ε (Finset.univ.inf' hne_tri (fun idx : AngleTriple N => min (θ₀ idx) (Real.pi - θ₀ idx)))
    have hm_pos : 0 < m := by
      apply lt_min hε
      rw [Finset.lt_inf'_iff]
      intro idx _
      exact lt_min (hθ₀_valid idx).1 (by linarith [(hθ₀_valid idx).2])
    -- Pick τ > 0 small enough that |q_tau τ e| < m / 2 for every e : EdgeIdx N
    have htau_exists : ∃ τ : ℝ, 0 < τ ∧ ∀ e : EdgeIdx N, |q_tau τ e| < m / 2 := by
      have hopen : ∀ e : EdgeIdx N, ∃ δ > 0, ∀ τ : ℝ, |τ| < δ → |q_tau τ e| < m / 2 := by
        intro e
        have hc := (hq_cont e).continuousAt (x := (0 : ℝ))
        rw [Metric.continuousAt_iff] at hc
        obtain ⟨δ, hδ, hmap⟩ := hc (m / 2) (by linarith)
        refine ⟨δ, hδ, fun τ hτ => ?_⟩
        have h := hmap (by simpa [Real.dist_eq] using hτ)
        simpa [Real.dist_eq, hq_zero e] using h
      choose δf hδpos hδspec using hopen
      by_cases hneE : (Finset.univ : Finset (EdgeIdx N)).Nonempty
      · set δmin := Finset.univ.inf' hneE δf
        have hδmin_pos : 0 < δmin := (Finset.lt_inf'_iff hneE).mpr (fun e _ => hδpos e)
        refine ⟨δmin / 2, by linarith, fun e => hδspec e (δmin / 2) ?_⟩
        rw [abs_of_pos (by linarith)]
        have hle : δmin ≤ δf e := Finset.inf'_le δf (Finset.mem_univ e)
        linarith
      · exact ⟨1, one_pos, fun e => absurd (Finset.mem_univ e) (Finset.not_nonempty_iff_eq_empty.mp hneE ▸ Finset.notMem_empty e)⟩
    obtain ⟨τ, hτ_pos, hτ_bound⟩ := htau_exists
    let θ : AngleData N := θ₀ + edgeArgChange (chirotope p_ref) (q_tau τ)
    have hdiff_lt : ∀ idx : AngleTriple N, |θ idx - θ₀ idx| < m := by
      intro idx
      have hsub : θ idx - θ₀ idx = edgeArgChange (chirotope p_ref) (q_tau τ) idx := by
        simp [θ]
      rw [hsub]
      dsimp only [edgeArgChange]
      have habs_χ : |chirotope p_ref idx.1.1 idx.1.2.1 idx.1.2.2| = 1 := by
        rcases hχ.1 idx.1.1 idx.1.2.1 idx.1.2.2 idx.2.1 idx.2.2.1 (ne_of_lt idx.2.2.2) with h1 | h1 <;>
          rw [h1] <;> norm_num
      rw [abs_mul, habs_χ, one_mul]
      have h1 : |if h : idx.1.1 < idx.1.2.2 then q_tau τ ⟨(idx.1.1, idx.1.2.2), h⟩
          else q_tau τ ⟨(idx.1.2.2, idx.1.1), lt_of_le_of_ne (not_lt.mp h) idx.2.2.1.symm⟩| < m / 2 := by
        split_ifs <;> exact hτ_bound _
      have h2 : |if h : idx.1.1 < idx.1.2.1 then q_tau τ ⟨(idx.1.1, idx.1.2.1), h⟩
          else q_tau τ ⟨(idx.1.2.1, idx.1.1), lt_of_le_of_ne (not_lt.mp h) idx.2.1.symm⟩| < m / 2 := by
        split_ifs <;> exact hτ_bound _
      linarith [abs_sub (if h : idx.1.1 < idx.1.2.2 then q_tau τ ⟨(idx.1.1, idx.1.2.2), h⟩
          else q_tau τ ⟨(idx.1.2.2, idx.1.1), lt_of_le_of_ne (not_lt.mp h) idx.2.2.1.symm⟩)
        (if h : idx.1.1 < idx.1.2.1 then q_tau τ ⟨(idx.1.1, idx.1.2.1), h⟩
          else q_tau τ ⟨(idx.1.2.1, idx.1.1), lt_of_le_of_ne (not_lt.mp h) idx.2.1.symm⟩)]
    have hθ_valid : IsValidAngleData θ := by
      intro idx
      have hd := hdiff_lt idx
      have hm1 : m ≤ min (θ₀ idx) (Real.pi - θ₀ idx) :=
        le_trans (min_le_right _ _) (Finset.inf'_le _ (Finset.mem_univ idx))
      have hm_lo : m ≤ θ₀ idx := le_trans hm1 (min_le_left _ _)
      have hm_hi : m ≤ Real.pi - θ₀ idx := le_trans hm1 (min_le_right _ _)
      rw [abs_lt] at hd
      constructor <;> linarith
    have hθ_close : ∀ idx : AngleTriple N, |θ idx - θ₀ idx| < ε := fun idx =>
      lt_of_lt_of_le (hdiff_lt idx) (min_le_left _ _)
    have hθ_lin : SatisfiesLinear (chirotope p_ref) r θ := by
      have h0_lin : SatisfiesLinear (chirotope p_ref) r θ₀ := by
        rw [← hchi₀]; exact ⟨realizedTable_satisfiesS hp₀, realizedTable_satisfiesTr hp₀ r⟩
      have hmem := edgeArgChange_mem_LinearHomSpace hχ r (q_tau τ)
      constructor
      · intro i j k l hij hik hil hjk hkl
        have h1 := h0_lin.1 i j k l hij hik hil hjk hkl
        have h2 := hmem.1 i j k l hij hik hil hjk hkl
        dsimp only at h1 ⊢
        simp only [θ, angleAt_add]
        linarith
      · intro j k hjr hkr hjk
        have h1 := h0_lin.2 j k hjr hkr hjk
        have h2 := hmem.2 j k hjr hkr hjk
        simp only [θ, angleAt_add]
        linarith
    -- Compute sineLogY θ o e.1.1 e.1.2 = sineLogY θ₀ o e.1.1 e.1.2 + τ * w e
    have hy_eq : ∀ e : WEdge o, sineLogY θ o e.1.1 e.1.2 = sineLogY θ₀ o e.1.1 e.1.2 + τ * w e := by
      intro e
      have h1 := e.2.1; have h2 := e.2.2.1; have hlt := e.2.2.2
      have hne := ne_of_lt hlt
      -- Angles in triangle (o, e.1.1, e.1.2)
      have ho_ang : angleAt θ o e.1.1 e.1.2 = angleAt θ₀ o e.1.1 e.1.2 := by
        simp only [θ, angleAt_add]
        rw [edgeArgChange_angleAt hχ (q_tau τ) h1.symm h2.symm hne]
        dsimp only
        have hq1 : (if h : o < e.1.2 then q_tau τ ⟨(o, e.1.2), h⟩
            else q_tau τ ⟨(e.1.2, o), lt_of_le_of_ne (not_lt.mp h) h2⟩) = 0 := by
          split_ifs <;> simp [q_tau]
        have hq2 : (if h : o < e.1.1 then q_tau τ ⟨(o, e.1.1), h⟩
            else q_tau τ ⟨(e.1.1, o), lt_of_le_of_ne (not_lt.mp h) h1⟩) = 0 := by
          split_ifs <;> simp [q_tau]
        rw [hq1, hq2]; ring
      have hB_ang : angleAt θ e.1.1 o e.1.2 =
          invStarAngle (angleAt θ₀ o e.1.1 e.1.2) (sineLogY θ₀ o e.1.1 e.1.2 + τ * w e) := by
        simp only [θ, angleAt_add]
        rw [edgeArgChange_angleAt hχ (q_tau τ) h1 hne h2.symm]
        dsimp only
        have hqo : (if h : e.1.1 < o then q_tau τ ⟨(e.1.1, o), h⟩
            else q_tau τ ⟨(o, e.1.1), lt_of_le_of_ne (not_lt.mp h) h1.symm⟩) = 0 := by
          split_ifs <;> simp [q_tau]
        have hqe : (if h : e.1.1 < e.1.2 then q_tau τ ⟨(e.1.1, e.1.2), h⟩
            else q_tau τ ⟨(e.1.2, e.1.1), lt_of_le_of_ne (not_lt.mp h) hne.symm⟩) =
            chirotope p_ref e.1.1 o e.1.2 *
              (invStarAngle (angleAt θ₀ o e.1.1 e.1.2) (sineLogY θ₀ o e.1.1 e.1.2 + τ * w e) -
                angleAt θ₀ e.1.1 o e.1.2) := by
          rw [dif_pos hlt]
          simp [q_tau, h1, h2]
        rw [hqo, hqe, sub_zero]
        have hsq : chirotope p_ref e.1.1 o e.1.2 * chirotope p_ref e.1.1 o e.1.2 = 1 := by
          rcases hχ.1 e.1.1 o e.1.2 h1 hne h2.symm with hc | hc <;> rw [hc] <;> norm_num
        linear_combination (invStarAngle (angleAt θ₀ o e.1.1 e.1.2) (sineLogY θ₀ o e.1.1 e.1.2 + τ * w e) -
          angleAt θ₀ e.1.1 o e.1.2) * hsq
      obtain ⟨_, hTθ⟩ := aligned_angles_of_linear hN hχ hθ_valid hθ_lin
      have hC_ang : angleAt θ e.1.2 o e.1.1 =
          Real.pi - angleAt θ₀ o e.1.1 e.1.2 - angleAt θ e.1.1 o e.1.2 := by
        have ht := hTθ o e.1.1 e.1.2 h1.symm h2.symm hne
        linarith [ho_ang]
      unfold sineLogY
      rw [hC_ang, hB_ang]
      exact log_sin_ratio_invStarAngle
        (hθ₀_valid.pos h1.symm h2.symm hne) (hθ₀_valid.lt_pi h1.symm h2.symm hne) _
    obtain ⟨⟨α, hα_diff, hα_opp⟩, hTθ⟩ := aligned_angles_of_linear hN hχ hθ_valid hθ_lin
    have hpassJ : ∀ t ∈ J, let (a, b, c, d') := hubChoice t; sineLogF θ a b c d' = 0 := by
      intro t ht
      have hFo : sineLogF θ o t.1.1 t.1.2.1 t.1.2.2 = 0 := by
        rw [← inner_triBoundaryW_sineLogY]
        simp_rw [hy_eq, mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm _ τ, mul_assoc,
          ← Finset.mul_sum]
        rw [inner_triBoundaryW_sineLogY,
            realizedTable_sineLogF_eq_zero hp₀ t.2.1.symm t.2.2.1.symm t.2.2.2.1.symm
              (ne_of_lt t.2.2.2.2.1) (ne_of_lt (lt_trans t.2.2.2.2.1 t.2.2.2.2.2)) (ne_of_lt t.2.2.2.2.2),
            hw_J t ht]
        ring
      obtain ⟨h1, h2, h3, h4, h5, h6, hqs⟩ := hhc t
      exact sineLogF_eq_zero_perm_of_aligned hχ hθ_valid hTθ hα_diff hα_opp
        t.2.1.symm t.2.2.1.symm t.2.2.2.1.symm
        (ne_of_lt t.2.2.2.2.1) (ne_of_lt (lt_trans t.2.2.2.2.1 t.2.2.2.2.2)) (ne_of_lt t.2.2.2.2.2)
        h1 h2 h3 h4 h5 h6 hqs hFo
    have hnot_real : ¬ IsRealizable θ := by
      rintro ⟨p, hnc, htab⟩
      -- If p realizes θ, then y(θ) ∈ range (coboundaryW o), so ⟨c0, y(θ)⟩ = 0!
      have hy_cob : (fun e : WEdge o => sineLogY θ o e.1.1 e.1.2) ∈ LinearMap.range (coboundaryW o) := by
        refine ⟨fun v => Real.log (norm2 (sub2 (p v.1) (p o))), ?_⟩
        funext e
        have h1 := e.2.1; have h2 := e.2.2.1; have hne := ne_of_lt e.2.2.2
        have hlaw := planar_law_of_sines (hnc e.1.1 e.1.2 o hne h1 h2)
        rw [realizedAngle_symm p e.1.1 e.1.2 o, realizedAngle_symm p e.1.2 e.1.1 o] at hlaw
        have hval := realizedTable_valid hnc
        have hs1 := hval.sin_pos h1 hne h2.symm
        have hs2 := hval.sin_pos h2 hne.symm h1.symm
        rw [angleAt_realizedTable p h1 hne h2.symm] at hs1
        rw [angleAt_realizedTable p h2 hne.symm h1.symm] at hs2
        have hn1 := norm2_pos_of_ne_zero (ne_zero_of_det2_ne_zero_left (hnc o e.1.1 e.1.2 h1.symm h2.symm hne))
        have hn2 := norm2_pos_of_ne_zero (ne_zero_of_det2_ne_zero_right (hnc o e.1.1 e.1.2 h1.symm h2.symm hne))
        have hmul : norm2 (sub2 (p e.1.2) (p o)) * Real.sin (realizedAngle p e.1.2 o e.1.1) =
            norm2 (sub2 (p e.1.1) (p o)) * Real.sin (realizedAngle p e.1.1 o e.1.2) := by
          rwa [div_eq_div_iff (ne_of_gt hs1) (ne_of_gt hs2)] at hlaw
        have hlog := congrArg Real.log hmul
        rw [Real.log_mul (ne_of_gt hn2) (ne_of_gt hs2),
            Real.log_mul (ne_of_gt hn1) (ne_of_gt hs1)] at hlog
        change Real.log (norm2 (sub2 (p e.1.2) (p o))) - Real.log (norm2 (sub2 (p e.1.1) (p o))) =
          sineLogY θ o e.1.1 e.1.2
        rw [← htab]; unfold sineLogY
        rw [angleAt_realizedTable p h1 hne h2.symm, angleAt_realizedTable p h2 hne.symm h1.symm]
        linarith
      have horth := (mem_range_coboundaryW_iff o _).mp hy_cob c0 hc0_cyc
      -- Also y(θ₀) ∈ range (coboundaryW o), so ⟨c0, y(θ₀)⟩ = 0!
      have hy0_cob : (fun e : WEdge o => sineLogY θ₀ o e.1.1 e.1.2) ∈ LinearMap.range (coboundaryW o) := by
        refine ⟨fun v => Real.log (norm2 (sub2 (p₀ v.1) (p₀ o))), ?_⟩
        funext e
        have h1 := e.2.1; have h2 := e.2.2.1; have hne := ne_of_lt e.2.2.2
        have hlaw := planar_law_of_sines (hp₀ e.1.1 e.1.2 o hne h1 h2)
        rw [realizedAngle_symm p₀ e.1.1 e.1.2 o, realizedAngle_symm p₀ e.1.2 e.1.1 o] at hlaw
        have hs1 := hθ₀_valid.sin_pos h1 hne h2.symm
        have hs2 := hθ₀_valid.sin_pos h2 hne.symm h1.symm
        rw [angleAt_realizedTable p₀ h1 hne h2.symm] at hs1
        rw [angleAt_realizedTable p₀ h2 hne.symm h1.symm] at hs2
        have hn1 := norm2_pos_of_ne_zero (ne_zero_of_det2_ne_zero_left (hp₀ o e.1.1 e.1.2 h1.symm h2.symm hne))
        have hn2 := norm2_pos_of_ne_zero (ne_zero_of_det2_ne_zero_right (hp₀ o e.1.1 e.1.2 h1.symm h2.symm hne))
        have hmul : norm2 (sub2 (p₀ e.1.2) (p₀ o)) * Real.sin (realizedAngle p₀ e.1.2 o e.1.1) =
            norm2 (sub2 (p₀ e.1.1) (p₀ o)) * Real.sin (realizedAngle p₀ e.1.1 o e.1.2) := by
          rwa [div_eq_div_iff (ne_of_gt hs1) (ne_of_gt hs2)] at hlaw
        have hlog := congrArg Real.log hmul
        rw [Real.log_mul (ne_of_gt hn2) (ne_of_gt hs2),
            Real.log_mul (ne_of_gt hn1) (ne_of_gt hs1)] at hlog
        change Real.log (norm2 (sub2 (p₀ e.1.2) (p₀ o))) - Real.log (norm2 (sub2 (p₀ e.1.1) (p₀ o))) =
          sineLogY θ₀ o e.1.1 e.1.2
        unfold sineLogY θ₀
        rw [angleAt_realizedTable p₀ h1 hne h2.symm, angleAt_realizedTable p₀ h2 hne.symm h1.symm]
        linarith
      have horth0 := (mem_range_coboundaryW_iff o _).mp hy0_cob c0 hc0_cyc
      simp_rw [hy_eq, mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm _ τ, mul_assoc,
        ← Finset.mul_sum] at horth
      rw [horth0, zero_add] at horth
      exact hw_c0 ((mul_eq_zero.mp horth).resolve_left (ne_of_gt hτ_pos))
    exact ⟨θ, hθ_valid, hθ_lin, hpassJ, hθ_close, hnot_real⟩
  refine ⟨?_, ?_, ?_⟩
  · -- Part 2a: linear implies (T) and hub equivalence
    intro χ hχ r θ hθ hlin
    obtain ⟨⟨α, hα_diff, hα_opp⟩, hT⟩ := aligned_angles_of_linear hN hχ hθ hlin
    refine ⟨hT, ?_⟩
    intro a b c d' hab hac had hbc hbd hcd
    constructor
    · constructor
      · exact hub_equiv_of_aligned_angles hχ hθ hT hα_diff hα_opp hab hac had hbc hbd hcd
      · intro hF
        exact hub_equiv_of_aligned_angles hχ hθ hT hα_diff hα_opp hab.symm hbc hbd hac had hcd hF
    · constructor
      · intro hF; rw [sineLogF_cycle_swap, hF, neg_zero]
      · intro hF; rw [sineLogF_cycle_swap] at hF; linarith
  · -- Part 2b, 2c, 2d
    intro p_ref hp_ref r o J hubChoice hhc
    have hχ := chirotope_isAltSign hp_ref
    have hs_exists : ∃ s : Fin N, s ≠ o := by
      by_cases h0 : o = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by rw [h0]; simp [Fin.ext_iff]⟩
      · exact ⟨⟨0, by omega⟩, fun h => h0 h.symm⟩
    obtain ⟨s0, hs0⟩ := hs_exists
    obtain ⟨_, _, _, hdim_cyc⟩ := star_triples_basis_cycleSpaceW hN o s0 hs0
    refine ⟨?_, ?_, hperturb p_ref hp_ref r o J hubChoice hhc⟩
    · constructor
      · intro hreal_all
        by_contra hne
        obtain ⟨θ, hθv, hθl, hθJ, _, hnot⟩ :=
          hperturb p_ref hp_ref r o J hubChoice hhc hne p_ref hp_ref rfl 1 one_pos
        exact hnot (hreal_all θ hθv hθl hθJ)
      · intro hspan θ hθ hlin hJ
        obtain ⟨⟨α, hα_diff, hα_opp⟩, hT⟩ := aligned_angles_of_linear hN hχ hθ hlin
        have hy_mem : (fun e : WEdge o => sineLogY θ o e.1.1 e.1.2) ∈ LinearMap.range (coboundaryW o) := by
          rw [mem_range_coboundaryW_iff]
          intro c hc
          rw [← hspan] at hc
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hc
          · rintro _ ⟨t, ht, rfl⟩
            rw [inner_triBoundaryW_sineLogY]
            obtain ⟨h1, h2, h3, h4, h5, h6, hqs⟩ := hhc t
            exact sineLogF_eq_zero_perm_of_aligned hχ hθ hT hα_diff hα_opp
              h1 h2 h3 h4 h5 h6
              t.2.1.symm t.2.2.1.symm t.2.2.2.1.symm
              (ne_of_lt t.2.2.2.2.1) (ne_of_lt (lt_trans t.2.2.2.2.1 t.2.2.2.2.2)) (ne_of_lt t.2.2.2.2.2)
              hqs.symm (hJ t ht)
          · simp
          · intro x y _ _ hx hy
            simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hx, hy, add_zero]
          · intro a x _ hx
            simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hx, mul_zero]
        obtain ⟨φ, hφ⟩ := hy_mem
        let ρ : Fin N → ℝ := fun i => if h : i = o then 0 else φ ⟨i, h⟩
        have hρ : ∀ i j : Fin N, i ≠ o → j ≠ o → i ≠ j → ρ j - ρ i = sineLogY θ o i j := by
          intro i j hio hjo hij
          simp only [ρ, dif_neg hio, dif_neg hjo]
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · exact congrFun hφ ⟨(i, j), hio, hjo, hlt⟩
          · have h := congrFun hφ ⟨(j, i), hjo, hio, hgt⟩
            change φ ⟨i, hio⟩ - φ ⟨j, hjo⟩ = sineLogY θ o j i at h
            rw [sineLogY_antisymm θ o i j] at h
            linarith
        obtain ⟨p, hp, _⟩ := reconstruct_from_aligned_angles hχ hθ hT hα_diff hα_opp ρ hρ
        exact ⟨p, hp⟩
    · intro hspan
      rw [← hdim_cyc, ← hspan]
      have himg : triBoundaryW o '' (J : Set (WTri o)) = Set.range (fun t : J => triBoundaryW o t.1) := by
        ext x; simp
      rw [himg]
      calc Module.finrank ℝ (Submodule.span ℝ (Set.range (fun t : J => triBoundaryW o t.1)))
          ≤ (Set.range (fun t : J => triBoundaryW o t.1)).toFinset.card := finrank_span_le_card _
        _ ≤ Fintype.card J := by rw [Set.toFinset_range]; exact Finset.card_image_le
        _ = J.card := Fintype.card_coe J
  · -- Part 2e: star triples attain minimum
    intro o s hso
    obtain ⟨hc, _, hs, _⟩ := star_triples_basis_cycleSpaceW hN o s hso
    exact ⟨hc, hs⟩

end PlanarAngleRealizability

