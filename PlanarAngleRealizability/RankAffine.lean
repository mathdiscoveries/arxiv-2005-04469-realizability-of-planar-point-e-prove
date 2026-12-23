module

public import PlanarAngleRealizability.SinglePoint
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

/-!
# Linear Rank, Local Affine-Hull Density, and Four-Point Clockwise Ambiguity

Proves Theorem 1(3) (`theorem1_part3_rank_and_affine_hull`) and Theorem 1(4)
(`theorem1_part4_clockwise_ambiguity`), the first for `N ≥ 3` and a reference `p_ref` with no three
collinear points, the second at `N = 4`:
- exact parameterization `LinearHomSpace χ r = range (edgeArgLin χ)` with 1D constant kernel;
- rank `L = N * C(N - 2, 2) + C(N - 1, 2) = M - C(N, 2) + 1`;
- affine-hull density from any `ε`-neighborhood of `p_ref` via 1D `arctan` derivatives and vanishing
  of a complex rational function on an open disk;
- four-point clockwise-ambiguity pair (`twinConfig1`, `twinConfig2`), pooled affine hull `(T)`, and
  the `π/6` false positive `witnessTablePi6`.
-/

open scoped BigOperators

namespace PlanarAngleRealizability

/-! ### Exact Linear Parameterization of `LinearHomSpace χ r` -/

/-- Linear map `q ↦ edgeArgChange χ q` from `EdgeIdx N → ℝ` to `AngleData N`. -/
def edgeArgLin {N : ℕ} (χ : Fin N → Fin N → Fin N → ℝ) :
    (EdgeIdx N → ℝ) →ₗ[ℝ] AngleData N where
  toFun := edgeArgChange χ
  map_add' q₁ q₂ := by
    funext t
    dsimp only [edgeArgChange, Pi.add_apply]
    split_ifs <;> ring
  map_smul' c q := by
    funext t
    dsimp only [edgeArgChange, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

lemma ker_edgeArgLin {N : ℕ} (hN : 3 ≤ N) {χ : Fin N → Fin N → Fin N → ℝ} (hχ : IsAltSign χ) :
    (∀ q : EdgeIdx N → ℝ, q ∈ LinearMap.ker (edgeArgLin χ) ↔ ∃ c : ℝ, ∀ e : EdgeIdx N, q e = c) ∧
    Module.finrank ℝ (LinearMap.ker (edgeArgLin χ)) = 1 := by
  let qval (q : EdgeIdx N → ℝ) (a b : Fin N) (hab : a ≠ b) : ℝ :=
    if h : a < b then q ⟨(a, b), h⟩ else q ⟨(b, a), lt_of_le_of_ne (not_lt.mp h) hab.symm⟩
  have hqsymm : ∀ q a b (hab : a ≠ b), qval q a b hab = qval q b a hab.symm := by
    intro q a b hab; dsimp only [qval]
    rcases lt_or_gt_of_ne hab with h | h
    · rw [dif_pos h, dif_neg (not_lt_of_gt h)]
    · rw [dif_neg (not_lt_of_gt h), dif_pos h]
  have hchar : ∀ q : EdgeIdx N → ℝ,
      q ∈ LinearMap.ker (edgeArgLin χ) ↔ ∃ c : ℝ, ∀ e : EdgeIdx N, q e = c := by
    intro q
    constructor
    · intro hq
      have hinc : ∀ i j k : Fin N, (hij : i ≠ j) → (hik : i ≠ k) → (hjk : j ≠ k) →
          qval q i k hik = qval q i j hij := by
        intro i j k hij hik hjk
        have h0 : angleAt (edgeArgChange χ q) i j k = 0 := by
          have h1 : edgeArgChange χ q = 0 := hq
          rw [h1, angleAt_zero]
        rw [edgeArgChange_angleAt hχ q hij hik hjk] at h0
        have hχne : χ i j k ≠ 0 := by
          rcases hχ.1 i j k hij hik hjk with h | h <;> rw [h] <;> norm_num
        have hsub : qval q i k hik - qval q i j hij = 0 := (mul_eq_zero.mp h0).resolve_left hχne
        linarith
      let e0 : EdgeIdx N := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.lt_def]⟩
      refine ⟨q e0, ?_⟩
      intro e
      have hsame : ∀ a b c d : Fin N, (hab : a ≠ b) → (hcd : c ≠ d) → qval q a b hab = qval q c d hcd := by
        intro a b c d hab hcd
        by_cases hac : a = c
        · subst hac
          by_cases hbd : b = d
          · subst hbd; rfl
          · exact hinc a d b hcd hab (Ne.symm hbd)
        · by_cases hbc : b = c
          · subst hbc
            by_cases had : a = d
            · subst had; exact hqsymm q a b hab
            · rw [hqsymm q a b hab]; exact hinc b d a hcd (Ne.symm hab) (Ne.symm had)
          · -- Connect (a, b) -> (a, c) -> (c, d)
            calc qval q a b hab
                = qval q a c hac := (hinc a b c hab hac hbc).symm
              _ = qval q c a (Ne.symm hac) := hqsymm q a c hac
              _ = qval q c d hcd := by
                  by_cases had : a = d
                  · subst had; rfl
                  · exact (hinc c a d (Ne.symm hac) hcd had).symm
      have h1 : q e = qval q e.1.1 e.1.2 (ne_of_lt e.2) := by simp [qval, e.2]
      have h2 : q e0 = qval q e0.1.1 e0.1.2 (ne_of_lt e0.2) := by simp [qval, e0.2]
      rw [h1, h2]
      exact hsame e.1.1 e.1.2 e0.1.1 e0.1.2 (ne_of_lt e.2) (ne_of_lt e0.2)
    · rintro ⟨c, hc⟩
      change edgeArgChange χ q = 0
      funext t
      dsimp only [edgeArgChange, Pi.zero_apply]
      split_ifs <;> rw [hc, hc, sub_self, mul_zero]
  refine ⟨hchar, ?_⟩
  have hspan : LinearMap.ker (edgeArgLin χ) = Submodule.span ℝ {(fun _ : EdgeIdx N => (1 : ℝ))} := by
    ext q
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

lemma range_edgeArgLin_eq_LinearHomSpace {N : ℕ} (hN : 3 ≤ N)
    {χ : Fin N → Fin N → Fin N → ℝ} (hχ : IsAltSign χ) (r : Fin N) :
    LinearMap.range (edgeArgLin χ) = LinearHomSpace χ r := by
  apply le_antisymm
  · rintro _ ⟨q, rfl⟩
    exact edgeArgChange_mem_LinearHomSpace hχ r q
  · intro δ hδ
    let z : Fin N → Fin N → Fin N → ℝ := fun i j k => χ i j k * angleAt δ i j k
    have hz_anti : ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k → z i k j = -z i j k := by
      intro i j k hij hik hjk
      dsimp only [z]
      rw [hχ.2.1 i j k hij hik hjk, angleAt_symm δ i k j]; ring
    have hz_tri : ∀ i j k l : Fin N, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
        z i j k + z i k l + z i l j = 0 := by
      intro i j k l hij hik hil hjk hjl hkl
      have hord : ∀ a b c : Fin N, i ≠ a → i ≠ b → i ≠ c → a < b → b < c →
          z i a b + z i b c + z i c a = 0 := fun a b c h1 h2 h3 h4 h5 => hδ.1 i a b c h1 h2 h3 h4 h5
      rcases lt_or_gt_of_ne hjk with h1 | h1 <;>
      rcases lt_or_gt_of_ne hjl with h2 | h2 <;>
      rcases lt_or_gt_of_ne hkl with h3 | h3
      · exact hord j k l hij hik hil h1 h3
      · have h := hord j l k hij hil hik h2 h3
        rw [hz_anti i l j hil hij hjl.symm, hz_anti i k l hik hil hkl, hz_anti i j k hij hik hjk] at h
        linarith
      · exact absurd (lt_trans h1 h3) (not_lt_of_gt h2)
      · have h := hord l j k hil hij hik h2 h1; linarith
      · have h := hord k j l hik hij hil h1 h2
        rw [hz_anti i j k hij hik hjk, hz_anti i l j hil hij hjl.symm, hz_anti i k l hik hil hkl] at h
        linarith
      · exact absurd (lt_trans h3 h1) (not_lt_of_gt h2)
      · have h := hord k l j hik hil hij h3 h2; linarith
      · have h := hord l k j hil hik hij h3 h1
        rw [hz_anti i k l hik hil hkl, hz_anti i j k hij hik hjk, hz_anti i l j hil hij hjl.symm] at h
        linarith
    have hnb : ∀ i : Fin N, ∃ j : Fin N, j ≠ i := by
      intro i
      by_cases h0 : i = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by rw [h0]; simp [Fin.ext_iff]⟩
      · exact ⟨⟨0, by omega⟩, fun h => h0 h.symm⟩
    choose j0 hj0 using hnb
    let h : Fin N → Fin N → ℝ := fun i k => if k = j0 i then 0 else z i (j0 i) k
    have hh_diff : ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k → z i j k = h i k - h i j := by
      intro i j k hij hik hjk
      by_cases hjj0 : j = j0 i
      · subst hjj0; simp [h, hjk.symm]
      · by_cases hkj0 : k = j0 i
        · subst hkj0
          simp only [h, if_pos rfl, if_neg hjj0, zero_sub]
          exact hz_anti i (j0 i) j hik hij (Ne.symm hjj0)
        · simp only [h, if_neg hjj0, if_neg hkj0]
          have ht := hz_tri i (j0 i) j k (hj0 i).symm hij hik (fun hc => hjj0 hc.symm)
            (fun hc => hkj0 hc.symm) hjk
          rw [hz_anti i (j0 i) k (hj0 i).symm hik (fun hc => hkj0 hc.symm)] at ht
          linarith
    let d : Fin N → Fin N → ℝ := fun i j => if i = j then 0 else h i j - h j i
    have hd_anti : ∀ i j : Fin N, d j i = -d i j := by
      intro i j; by_cases hij : i = j <;> simp [d, hij, Ne.symm]
    have hd_pot : ∀ i j : Fin N, d i j = d r j - d r i := by
      intro i j
      by_cases hir : i = r
      · subst hir; simp [d]
      · by_cases hjr : j = r
        · subst hjr; rw [hd_anti i j]; simp [d]
        · by_cases hij : i = j
          · subst hij; simp [d]
          · have h1 := hh_diff r i j (Ne.symm hir) (Ne.symm hjr) hij
            have h2 := hh_diff i j r hij hir hjr
            have h3 := hh_diff j r i hjr (Ne.symm hij) (Ne.symm hir)
            have hsum_z : z r i j + z i j r + z j r i = 0 := by
              dsimp only [z]
              rw [hχ.2.2 r i j (Ne.symm hir) (Ne.symm hjr) hij,
                  altSign_cyclic2 hχ (Ne.symm hir) (Ne.symm hjr) hij,
                  angleAt_symm δ i j r]
              have ht := hδ.2 i j hir hjr hij
              linear_combination χ r i j * ht
            simp only [d, if_neg hij, if_neg (Ne.symm hir), if_neg (Ne.symm hjr)]
            linarith
    let q : EdgeIdx N → ℝ := fun e => h e.1.1 e.1.2 + d r e.1.1
    refine ⟨q, ?_⟩
    funext t
    have hij := t.2.1; have hik := t.2.2.1; have hjk := t.2.2.2
    have hsym : ∀ a b : Fin N, a ≠ b → h a b + d r a = h b a + d r b := by
      intro a b hab
      have hd_ab : d a b = h a b - h b a := if_neg hab
      linarith [hd_pot a b, hd_ab]
    have hq_eq : ∀ a b : Fin N, (hab : a ≠ b) →
        (if hlt : a < b then q ⟨(a, b), hlt⟩
         else q ⟨(b, a), lt_of_le_of_ne (not_lt.mp hlt) hab.symm⟩) = h a b + d r a := by
      intro a b hab
      split_ifs with hlt
      · rfl
      · dsimp only [q]; exact (hsym a b hab).symm
    change edgeArgChange χ q t = δ t
    dsimp only [edgeArgChange]
    rw [hq_eq t.1.1 t.1.2.2 hik, hq_eq t.1.1 t.1.2.1 hij]
    have hdiff : (h t.1.1 t.1.2.2 + d r t.1.1) - (h t.1.1 t.1.2.1 + d r t.1.1) =
        z t.1.1 t.1.2.1 t.1.2.2 := by
      rw [hh_diff t.1.1 t.1.2.1 t.1.2.2 hij hik (ne_of_lt hjk)]; ring
    rw [hdiff]
    dsimp only [z]
    rw [angleAt_eq_of_lt δ hij hik hjk]
    rcases hχ.1 t.1.1 t.1.2.1 t.1.2.2 hij hik (ne_of_lt hjk) with hc | hc <;> rw [hc] <;> ring

lemma finrank_LinearHomSpace {N : ℕ} (hN : 3 ≤ N)
    {χ : Fin N → Fin N → Fin N → ℝ} (hχ : IsAltSign χ) (r : Fin N) :
    Module.finrank ℝ (LinearHomSpace χ r) = N.choose 2 - 1 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (edgeArgLin χ)
  rw [range_edgeArgLin_eq_LinearHomSpace hN hχ r, (ker_edgeArgLin hN hχ).2,
      Module.finrank_pi, card_edgeIdx] at h1
  omega

/-! ### Local Smooth Angle-Change Lemma and Complex Rational Identity -/

/-- Derivative of `t ↦ arctan (det2 u₀ (v + t w) / dot2 u₀ (v + t w))` at `t = 0` is
`det2 v w / normSq2 v`, independent of unit vector `u₀` with `dot2 u₀ v > 0`. -/
lemma hasDerivAt_ray_angle_shift {u₀ v w : ℝ × ℝ}
    (hu₀ : normSq2 u₀ = 1) (hdot_pos : 0 < dot2 u₀ v) :
    HasDerivAt
      (fun t : ℝ => Real.arctan (det2 u₀ (v.1 + t * w.1, v.2 + t * w.2) /
        dot2 u₀ (v.1 + t * w.1, v.2 + t * w.2)))
      (det2 v w / normSq2 v) 0 := by
  have hnum : HasDerivAt (fun t : ℝ => det2 u₀ (v.1 + t * w.1, v.2 + t * w.2)) (det2 u₀ w) 0 := by
    have hlin : (fun t : ℝ => det2 u₀ (v.1 + t * w.1, v.2 + t * w.2)) =
        (fun t : ℝ => det2 u₀ v + t * det2 u₀ w) := by
      funext t; unfold det2; ring
    rw [hlin]
    simpa only [one_mul, id_eq] using
      ((hasDerivAt_id (0 : ℝ)).mul_const (det2 u₀ w)).const_add (det2 u₀ v)
  have hden : HasDerivAt (fun t : ℝ => dot2 u₀ (v.1 + t * w.1, v.2 + t * w.2)) (dot2 u₀ w) 0 := by
    have hlin : (fun t : ℝ => dot2 u₀ (v.1 + t * w.1, v.2 + t * w.2)) =
        (fun t : ℝ => dot2 u₀ v + t * dot2 u₀ w) := by
      funext t; unfold dot2; ring
    rw [hlin]
    simpa only [one_mul, id_eq] using
      ((hasDerivAt_id (0 : ℝ)).mul_const (dot2 u₀ w)).const_add (dot2 u₀ v)
  have h0pt : (v.1 + 0 * w.1, v.2 + 0 * w.2) = v := by simp
  have hdiv : HasDerivAt
      (fun t : ℝ => det2 u₀ (v.1 + t * w.1, v.2 + t * w.2) /
        dot2 u₀ (v.1 + t * w.1, v.2 + t * w.2))
      ((det2 u₀ w * dot2 u₀ v - det2 u₀ v * dot2 u₀ w) / dot2 u₀ v ^ 2) 0 := by
    have h := hnum.div hden (by rw [h0pt]; exact ne_of_gt hdot_pos)
    rw [h0pt] at h
    exact h
  have hcomp := (Real.hasDerivAt_arctan _).comp 0 hdiv
  have hlag := lagrange_identity_2d u₀ v
  rw [hu₀, one_mul] at hlag
  have hnorm_pos : 0 < normSq2 v := by nlinarith [sq_nonneg (det2 u₀ v)]
  have hdet_id : det2 u₀ w * dot2 u₀ v - det2 u₀ v * dot2 u₀ w = det2 v w := by
    have h1 : det2 u₀ w * dot2 u₀ v - det2 u₀ v * dot2 u₀ w = normSq2 u₀ * det2 v w := by
      unfold det2 dot2 normSq2; ring
    rw [h1, hu₀, one_mul]
  have hval : 1 / (1 + (det2 u₀ (v.1 + 0 * w.1, v.2 + 0 * w.2) /
      dot2 u₀ (v.1 + 0 * w.1, v.2 + 0 * w.2)) ^ 2) *
      ((det2 u₀ w * dot2 u₀ v - det2 u₀ v * dot2 u₀ w) / dot2 u₀ v ^ 2) =
      det2 v w / normSq2 v := by
    rw [h0pt, hdet_id]
    field_simp [ne_of_gt hdot_pos, ne_of_gt hnorm_pos]
    rw [← hlag]; ring
  rwa [hval] at hcomp

/-- If a real combination `∑_{j ≠ i} c_j * (w / (z - p_j)).im = 0` holds for `w = 1, I`
for all `z` in an open ball around `p_i`, then every `c_j = 0`. -/
lemma coeff_eq_zero_of_rational_vanish {N : ℕ} (i : Fin N)
    (p : Fin N → ℂ) (hinj : Function.Injective p)
    (c : Fin N → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hvan : ∀ z : ℂ, ‖z - p i‖ < δ →
      ∑ j ∈ Finset.univ.erase i, (c j : ℂ) / (z - p j) = 0) :
    ∀ j : Fin N, j ≠ i → c j = 0 := by
  let S := Finset.univ.erase i
  -- Clear denominators: polynomial P(X) = ∑_{j ∈ S} c_j * ∏_{k ∈ S.erase j} (X - p_k)
  let P : Polynomial ℂ :=
    ∑ j ∈ S, Polynomial.C (c j : ℂ) * ∏ k ∈ S.erase j, (Polynomial.X - Polynomial.C (p k))
  have hP_root : ∀ z : ℂ, ‖z - p i‖ < δ → (∀ j ∈ S, z ≠ p j) → Polynomial.IsRoot P z := by
    intro z hz hne
    rw [Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
    have hprod_ne : ∏ k ∈ S, (z - p k) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun k hk => sub_ne_zero.mpr (hne k hk))
    have hterm : ∀ j ∈ S,
        (c j : ℂ) * ∏ k ∈ S.erase j, (z - p k) =
          (∏ k ∈ S, (z - p k)) * ((c j : ℂ) / (z - p j)) := by
      intro j hj
      have hmul : ∏ k ∈ S, (z - p k) = (z - p j) * ∏ k ∈ S.erase j, (z - p k) :=
        (Finset.mul_prod_erase S (fun k => z - p k) hj).symm
      rw [hmul]
      have hzj : z - p j ≠ 0 := sub_ne_zero.mpr (hne j hj)
      field_simp [hzj]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hvan z hz, mul_zero]
  -- Pick smaller radius δ' > 0 avoiding all p j (j ≠ i)
  have hδ'_exists : ∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ δ ∧ ∀ j ∈ S, δ' ≤ ‖p i - p j‖ := by
    by_cases hSne : S.Nonempty
    · let dmin := min δ (S.inf' hSne (fun j => ‖p i - p j‖))
      have hdmin_pos : 0 < dmin := by
        apply lt_min hδ
        rw [Finset.lt_inf'_iff]
        intro j hj
        have hji : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        exact norm_pos_iff.mpr (sub_ne_zero.mpr (hinj.ne hji))
      exact ⟨dmin, hdmin_pos, min_le_left _ _, fun j hj =>
        le_trans (min_le_right _ _) (Finset.inf'_le _ hj)⟩
    · exact ⟨δ, hδ, le_rfl, fun j hj => absurd ⟨j, hj⟩ hSne⟩
  obtain ⟨δ', hδ'_pos, hδ'_le, hδ'_sep⟩ := hδ'_exists
  -- Infinitely many roots: z_n = p i + (δ' / (n + 2))
  have hinf : Set.Infinite {z : ℂ | Polynomial.IsRoot P z} := by
    let f : ℕ → ℂ := fun n => p i + ((δ' / ((n : ℝ) + 2) : ℝ) : ℂ)
    have hfinj : Function.Injective f := by
      intro m n hmn
      have h1 : ((δ' / ((m : ℝ) + 2) : ℝ) : ℂ) = ((δ' / ((n : ℝ) + 2) : ℝ) : ℂ) :=
        add_left_cancel hmn
      have h2 : δ' / ((m : ℝ) + 2) = δ' / ((n : ℝ) + 2) := Complex.ofReal_injective h1
      have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have h3 : (m : ℝ) + 2 = (n : ℝ) + 2 := by
        have hmul : δ' * ((n : ℝ) + 2) = δ' * ((m : ℝ) + 2) := by
          field_simp [ne_of_gt hm2, ne_of_gt hn2] at h2
          nlinarith [h2]
        exact (mul_left_cancel₀ (ne_of_gt hδ'_pos) hmul).symm
      exact Nat.cast_injective (by linarith : (m : ℝ) = (n : ℝ))
    refine Set.infinite_of_injective_forall_mem hfinj (fun n => ?_)
    have hn2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdist : ‖f n - p i‖ < δ' := by
      rw [show f n - p i = ((δ' / ((n : ℝ) + 2) : ℝ) : ℂ) by simp [f]]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hδ'_pos (by positivity))]
      exact div_lt_self hδ'_pos hn2
    apply hP_root (f n) (lt_of_lt_of_le hdist hδ'_le)
    intro j hj heq
    have hsep := hδ'_sep j hj
    rw [← heq] at hsep
    rw [norm_sub_rev] at hsep
    linarith
  have hP0 : P = 0 := by
    by_contra hPne
    exact hinf (Polynomial.finite_setOf_isRoot hPne)
  intro j hji
  have hjS : j ∈ S := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
  have hev : Polynomial.eval (p j) P = 0 := by rw [hP0]; simp
  simp only [P, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X] at hev
  rw [Finset.sum_eq_single j] at hev
  · have hprod_ne : ∏ k ∈ S.erase j, (p j - p k) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro k hk
      exact sub_ne_zero.mpr (hinj.ne (Finset.mem_erase.mp hk).1.symm)
    have hcj0 : (c j : ℂ) = 0 := (mul_eq_zero.mp hev).resolve_right hprod_ne
    exact Complex.ofReal_eq_zero.mp hcj0
  · intro m hm hmj
    have hj_in : j ∈ S.erase m := Finset.mem_erase.mpr ⟨hmj.symm, hjS⟩
    have hz : ∏ k ∈ S.erase m, (p j - p k) = 0 :=
      Finset.prod_eq_zero hj_in (sub_self _)
    rw [hz, mul_zero]
  · intro hnot; exact absurd hjS hnot

private lemma choose_identities_part3 {N : ℕ} (hN : 3 ≤ N) :
    1 ≤ N.choose 2 ∧
    N.choose 2 ≤ N * (N - 1).choose 2 ∧
    N * (N - 1).choose 2 - (N.choose 2 - 1) = N * (N - 2).choose 2 + (N - 1).choose 2 := by
  have h2c : ∀ n : ℕ, 2 * n.choose 2 = n * (n - 1) := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih =>
      cases m with
      | zero => rfl
      | succ j =>
        rw [Nat.choose_succ_succ, Nat.choose_one_right]
        simp only [Nat.add_sub_cancel] at ih ⊢
        linarith
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have c3 : 2 * (k + 3).choose 2 = (k + 3) * (k + 2) := by
    simpa [show k + 3 - 1 = k + 2 by omega] using h2c (k + 3)
  have c2 : 2 * (k + 2).choose 2 = (k + 2) * (k + 1) := by
    simpa [show k + 2 - 1 = k + 1 by omega] using h2c (k + 2)
  have c1 : 2 * (k + 1).choose 2 = (k + 1) * k := by
    simpa [show k + 1 - 1 = k by omega] using h2c (k + 1)
  have h1 : 1 ≤ (k + 3).choose 2 := by nlinarith
  have h2 : (k + 3).choose 2 ≤ (k + 3) * (k + 2).choose 2 := by
    have hle : (k + 3) * (k + 2) ≤ (k + 3) * ((k + 2) * (k + 1)) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
    have hmul : 2 * (k + 3).choose 2 ≤ 2 * ((k + 3) * (k + 2).choose 2) := by
      calc 2 * (k + 3).choose 2 = (k + 3) * (k + 2) := c3
        _ ≤ (k + 3) * ((k + 2) * (k + 1)) := hle
        _ = (k + 3) * (2 * (k + 2).choose 2) := by rw [← c2]
        _ = 2 * ((k + 3) * (k + 2).choose 2) := by ring
    omega
  have h3 : 2 * ((k + 3) * (k + 2).choose 2 + 1) =
      2 * ((k + 3) * (k + 1).choose 2 + (k + 2).choose 2 + (k + 3).choose 2) := by
    calc 2 * ((k + 3) * (k + 2).choose 2 + 1)
        = (k + 3) * (2 * (k + 2).choose 2) + 2 := by ring
      _ = (k + 3) * ((k + 2) * (k + 1)) + 2 := by rw [c2]
      _ = (k + 3) * ((k + 1) * k) + (k + 2) * (k + 1) + (k + 3) * (k + 2) := by ring
      _ = (k + 3) * (2 * (k + 1).choose 2) + 2 * (k + 2).choose 2 + 2 * (k + 3).choose 2 := by
            rw [← c1, ← c2, ← c3]
      _ = 2 * ((k + 3) * (k + 1).choose 2 + (k + 2).choose 2 + (k + 3).choose 2) := by ring
  have hs1 : k + 3 - 1 = k + 2 := by omega
  have hs2 : k + 3 - 2 = k + 1 := by omega
  simp only [hs1, hs2]
  exact ⟨h1, h2, by omega⟩

private lemma dist_le_norm2_sub2 (a b : ℝ × ℝ) : dist a b ≤ norm2 (sub2 a b) := by
  rw [Prod.dist_eq, max_le_iff]
  constructor
  · rw [Real.dist_eq]
    unfold norm2 normSq2 sub2
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (a.2 - b.2)])
  · rw [Real.dist_eq]
    unfold norm2 normSq2 sub2
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (a.1 - b.1)])

private lemma exists_local_chirotope_ball {N : ℕ} (hN : 3 ≤ N)
    (p_ref : Fin N → ℝ × ℝ) (hp : NoThreeCollinear p_ref)
    (hne_ref : ∀ i j : Fin N, i ≠ j → sub2 (p_ref j) (p_ref i) ≠ (0, 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧
      ∀ p : Fin N → ℝ × ℝ, (∀ i : Fin N, norm2 (sub2 (p i) (p_ref i)) < δ) →
        NoThreeCollinear p ∧ chirotope p = chirotope p_ref ∧
        ∀ i j : Fin N, i ≠ j →
          let u0 := unit2 (sub2 (p_ref j) (p_ref i))
          0 < dot2 u0 (sub2 (p j) (p i)) ∧
          |Real.arctan (det2 u0 (sub2 (p j) (p i)) / dot2 u0 (sub2 (p j) (p i)))| < Real.pi / 8 := by
  have hc1 : ∀ a : Fin N, Continuous (fun p : Fin N → ℝ × ℝ => (p a).1) :=
    fun a => continuous_fst.comp (continuous_apply a)
  have hc2 : ∀ a : Fin N, Continuous (fun p : Fin N → ℝ × ℝ => (p a).2) :=
    fun a => continuous_snd.comp (continuous_apply a)
  have htri_ball : ∀ t : TriIdx N, ∃ δt > 0,
      ∀ p : Fin N → ℝ × ℝ, (∀ i, norm2 (sub2 (p i) (p_ref i)) < δt) →
        0 < det2 (sub2 (p t.1.2.1) (p t.1.1)) (sub2 (p t.1.2.2) (p t.1.1)) *
            det2 (sub2 (p_ref t.1.2.1) (p_ref t.1.1)) (sub2 (p_ref t.1.2.2) (p_ref t.1.1)) := by
    intro t
    let F : (Fin N → ℝ × ℝ) → ℝ := fun p =>
      det2 (sub2 (p t.1.2.1) (p t.1.1)) (sub2 (p t.1.2.2) (p t.1.1)) *
      det2 (sub2 (p_ref t.1.2.1) (p_ref t.1.1)) (sub2 (p_ref t.1.2.2) (p_ref t.1.1))
    have hF_cont : Continuous F := by
      unfold F det2 sub2
      exact ((((hc1 _).sub (hc1 _)).mul ((hc2 _).sub (hc2 _))).sub
        (((hc2 _).sub (hc2 _)).mul ((hc1 _).sub (hc1 _)))).mul continuous_const
    have hF_pos : 0 < F p_ref :=
      mul_self_pos.mpr (hp t.1.1 t.1.2.1 t.1.2.2 (ne_of_lt t.2.1)
        (ne_of_lt (lt_trans t.2.1 t.2.2)) (ne_of_lt t.2.2))
    have hopen := (isOpen_lt continuous_const hF_cont).mem_nhds hF_pos
    rw [Metric.mem_nhds_iff] at hopen
    obtain ⟨δt, hδt, hball⟩ := hopen
    refine ⟨δt, hδt, fun p hpball => hball ?_⟩
    rw [Metric.mem_ball, dist_pi_lt_iff hδt]
    intro i
    exact lt_of_le_of_lt (dist_le_norm2_sub2 (p i) (p_ref i)) (hpball i)
  have hedge_ball : ∀ e : EdgeIdx N, ∃ δe > 0,
      ∀ p : Fin N → ℝ × ℝ, (∀ i, norm2 (sub2 (p i) (p_ref i)) < δe) →
        let u0 := unit2 (sub2 (p_ref e.1.2) (p_ref e.1.1))
        0 < dot2 u0 (sub2 (p e.1.2) (p e.1.1)) ∧
        |Real.arctan (det2 u0 (sub2 (p e.1.2) (p e.1.1)) / dot2 u0 (sub2 (p e.1.2) (p e.1.1)))| < Real.pi / 8 := by
    intro e
    set u0 := unit2 (sub2 (p_ref e.1.2) (p_ref e.1.1))
    have hdot0 : 0 < dot2 u0 (sub2 (p_ref e.1.2) (p_ref e.1.1)) := by
      have hn := norm2_pos_of_ne_zero (hne_ref e.1.1 e.1.2 (ne_of_lt e.2))
      have h1 : dot2 u0 (sub2 (p_ref e.1.2) (p_ref e.1.1)) = norm2 (sub2 (p_ref e.1.2) (p_ref e.1.1)) := by
        unfold u0 dot2 unit2
        have hsq := norm2_sq (sub2 (p_ref e.1.2) (p_ref e.1.1))
        unfold normSq2 at hsq
        field_simp [ne_of_gt hn]; linarith
      rw [h1]; exact hn
    have hdet0 : det2 u0 (sub2 (p_ref e.1.2) (p_ref e.1.1)) = 0 := by
      unfold u0 det2 unit2; ring
    have hcont1 : Continuous (fun p : Fin N → ℝ × ℝ => dot2 u0 (sub2 (p e.1.2) (p e.1.1))) := by
      unfold dot2 sub2
      exact (continuous_const.mul ((hc1 _).sub (hc1 _))).add
        (continuous_const.mul ((hc2 _).sub (hc2 _)))
    have hcont_det : Continuous (fun p : Fin N → ℝ × ℝ => det2 u0 (sub2 (p e.1.2) (p e.1.1))) := by
      unfold det2 sub2
      exact (continuous_const.mul ((hc2 _).sub (hc2 _))).sub
        (continuous_const.mul ((hc1 _).sub (hc1 _)))
    have hcont2 : ContinuousAt
        (fun p : Fin N → ℝ × ℝ =>
          |Real.arctan (det2 u0 (sub2 (p e.1.2) (p e.1.1)) / dot2 u0 (sub2 (p e.1.2) (p e.1.1)))|)
        p_ref :=
      continuous_abs.continuousAt.comp
        (Real.continuous_arctan.continuousAt.comp
          (hcont_det.continuousAt.div hcont1.continuousAt (ne_of_gt hdot0)))
    have hopen1 := (isOpen_lt continuous_const hcont1).mem_nhds hdot0
    have hval2 : |Real.arctan (det2 u0 (sub2 (p_ref e.1.2) (p_ref e.1.1)) /
        dot2 u0 (sub2 (p_ref e.1.2) (p_ref e.1.1)))| < Real.pi / 8 := by
      rw [hdet0, zero_div, Real.arctan_zero, abs_zero]; positivity
    have hopen2 := hcont2.preimage_mem_nhds (Iio_mem_nhds hval2)
    have hboth := Filter.inter_mem hopen1 hopen2
    rw [Metric.mem_nhds_iff] at hboth
    obtain ⟨δe, hδe, hball⟩ := hboth
    refine ⟨δe, hδe, fun p hpball => hball ?_⟩
    rw [Metric.mem_ball, dist_pi_lt_iff hδe]
    intro i
    exact lt_of_le_of_lt (dist_le_norm2_sub2 (p i) (p_ref i)) (hpball i)
  choose δt hδt_pos hδt_spec using htri_ball
  choose δe hδe_pos hδe_spec using hedge_ball
  have hneT : (Finset.univ : Finset (TriIdx N)).Nonempty :=
    ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩), by simp [Fin.lt_def], by simp [Fin.lt_def]⟩,
      Finset.mem_univ _⟩
  have hneE : (Finset.univ : Finset (EdgeIdx N)).Nonempty :=
    ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.lt_def]⟩, Finset.mem_univ _⟩
  let δ := min ε (min (Finset.univ.inf' hneT δt) (Finset.univ.inf' hneE δe))
  have hδ_pos : 0 < δ := lt_min hε (lt_min ((Finset.lt_inf'_iff hneT).mpr (fun t _ => hδt_pos t))
    ((Finset.lt_inf'_iff hneE).mpr (fun e _ => hδe_pos e)))
  refine ⟨δ, hδ_pos, min_le_left _ _, fun p hpball => ?_⟩
  have hsame_sign : ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k →
      0 < det2 (sub2 (p j) (p i)) (sub2 (p k) (p i)) *
          det2 (sub2 (p_ref j) (p_ref i)) (sub2 (p_ref k) (p_ref i)) := by
    intro i j k hij hik hjk
    have hperm : ∀ a b c : Fin N, a < b → b < c →
        0 < det2 (sub2 (p b) (p a)) (sub2 (p c) (p a)) *
            det2 (sub2 (p_ref b) (p_ref a)) (sub2 (p_ref c) (p_ref a)) := by
      intro a b c hab hbc
      let t : TriIdx N := ⟨(a, b, c), hab, hbc⟩
      have hle : δ ≤ δt t := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (Finset.inf'_le _ (Finset.mem_univ t)))
      exact hδt_spec t p (fun x => lt_of_lt_of_le (hpball x) hle)
    have hswap_same : ∀ a b c : Fin N,
        det2 (sub2 (p c) (p a)) (sub2 (p b) (p a)) * det2 (sub2 (p_ref c) (p_ref a)) (sub2 (p_ref b) (p_ref a)) =
        det2 (sub2 (p b) (p a)) (sub2 (p c) (p a)) * det2 (sub2 (p_ref b) (p_ref a)) (sub2 (p_ref c) (p_ref a)) := by
      intro a b c; unfold det2 sub2; ring
    have hcyc_same : ∀ a b c : Fin N,
        det2 (sub2 (p c) (p b)) (sub2 (p a) (p b)) * det2 (sub2 (p_ref c) (p_ref b)) (sub2 (p_ref a) (p_ref b)) =
        det2 (sub2 (p b) (p a)) (sub2 (p c) (p a)) * det2 (sub2 (p_ref b) (p_ref a)) (sub2 (p_ref c) (p_ref a)) := by
      intro a b c; unfold det2 sub2; ring
    rcases lt_or_gt_of_ne hij with h1 | h1 <;>
    rcases lt_or_gt_of_ne hik with h2 | h2 <;>
    rcases lt_or_gt_of_ne hjk with h3 | h3
    · exact hperm i j k h1 h3
    · rw [← hswap_same i j k]; exact hperm i k j h2 h3
    · exact absurd (lt_trans h1 h3) (not_lt_of_gt h2)
    · rw [hcyc_same k i j]; exact hperm k i j h2 h1
    · rw [← hswap_same i j k, hcyc_same j i k]; exact hperm j i k h1 h2
    · exact absurd (lt_trans h3 h1) (not_lt_of_gt h2)
    · rw [← hcyc_same i j k]; exact hperm j k i h3 h2
    · rw [← hswap_same i j k, ← hcyc_same i k j]; exact hperm k j i h3 h1
  have hncp : NoThreeCollinear p := by
    intro i j k hij hik hjk h0
    have hs := hsame_sign i j k hij hik hjk
    rw [h0, zero_mul] at hs; exact lt_irrefl 0 hs
  have hchip : chirotope p = chirotope p_ref := by
    apply chirotope_eq_of_eq_distinct
    intro i j k hij hik hjk
    have hs := hsame_sign i j k hij hik hjk
    have hd0 := hp i j k hij hik hjk
    unfold chirotope
    rcases lt_or_gt_of_ne hd0 with hlt | hgt
    · have hp_lt : det2 (sub2 (p j) (p i)) (sub2 (p k) (p i)) < 0 := by nlinarith
      rw [if_neg (not_lt_of_gt hp_lt), if_pos hp_lt, if_neg (not_lt_of_gt hlt), if_pos hlt]
    · have hp_gt : 0 < det2 (sub2 (p j) (p i)) (sub2 (p k) (p i)) := by nlinarith
      rw [if_pos hp_gt, if_pos hgt]
  refine ⟨hncp, hchip, fun i j hij => ?_⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · let e : EdgeIdx N := ⟨(i, j), hlt⟩
    have hle : δ ≤ δe e := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (Finset.inf'_le _ (Finset.mem_univ e)))
    exact hδe_spec e p (fun x => lt_of_lt_of_le (hpball x) hle)
  · let e : EdgeIdx N := ⟨(j, i), hgt⟩
    have hle : δ ≤ δe e := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (Finset.inf'_le _ (Finset.mem_univ e)))
    have he := hδe_spec e p (fun x => lt_of_lt_of_le (hpball x) hle)
    have hneg_u : unit2 (sub2 (p_ref j) (p_ref i)) =
        (-(unit2 (sub2 (p_ref i) (p_ref j))).1, -(unit2 (sub2 (p_ref i) (p_ref j))).2) := by
      unfold unit2; rw [norm2_sub2_comm (p_ref j) (p_ref i)]; unfold sub2; ext <;> dsimp only <;> ring
    have hneg_v : sub2 (p j) (p i) = (-(sub2 (p i) (p j)).1, -(sub2 (p i) (p j)).2) := sub2_neg _ _
    have hdot_eq : dot2 (unit2 (sub2 (p_ref j) (p_ref i))) (sub2 (p j) (p i)) =
        dot2 (unit2 (sub2 (p_ref i) (p_ref j))) (sub2 (p i) (p j)) := by
      rw [hneg_u, hneg_v]; unfold dot2; ring
    have hdet_eq : det2 (unit2 (sub2 (p_ref j) (p_ref i))) (sub2 (p j) (p i)) =
        det2 (unit2 (sub2 (p_ref i) (p_ref j))) (sub2 (p i) (p j)) := by
      rw [hneg_u, hneg_v]; unfold det2; ring
    dsimp only at he ⊢
    rw [hdot_eq, hdet_eq]; exact he

private lemma realizedTable_sub_eq_edgeArgLin {N : ℕ}
    {p_ref p : Fin N → ℝ × ℝ} (hp : NoThreeCollinear p_ref) (hncp : NoThreeCollinear p)
    (hchip : chirotope p = chirotope p_ref)
    (hne_ref : ∀ i j : Fin N, i ≠ j → sub2 (p_ref j) (p_ref i) ≠ (0, 0))
    (hray : ∀ i j : Fin N, i ≠ j →
      let u0 := unit2 (sub2 (p_ref j) (p_ref i))
      0 < dot2 u0 (sub2 (p j) (p i)) ∧
      |Real.arctan (det2 u0 (sub2 (p j) (p i)) / dot2 u0 (sub2 (p j) (p i)))| < Real.pi / 8) :
    realizedTable p - realizedTable p_ref =
      edgeArgLin (chirotope p_ref) (fun e =>
        let u0 := unit2 (sub2 (p_ref e.1.2) (p_ref e.1.1))
        Real.arctan (det2 u0 (sub2 (p e.1.2) (p e.1.1)) / dot2 u0 (sub2 (p e.1.2) (p e.1.1)))) := by
  have hχ := chirotope_isAltSign hp
  let q : EdgeIdx N → ℝ := fun e =>
    let u0 := unit2 (sub2 (p_ref e.1.2) (p_ref e.1.1))
    Real.arctan (det2 u0 (sub2 (p e.1.2) (p e.1.1)) / dot2 u0 (sub2 (p e.1.2) (p e.1.1)))
  funext t
  have hij := t.2.1; have hik := t.2.2.1; have hjk := ne_of_lt t.2.2.2
  have hq_ij_sym : ∀ a b : Fin N, (hab : a ≠ b) →
      let u0 := unit2 (sub2 (p_ref b) (p_ref a))
      (if hlt : a < b then q ⟨(a, b), hlt⟩
       else q ⟨(b, a), lt_of_le_of_ne (not_lt.mp hlt) hab.symm⟩) =
      Real.arctan (det2 u0 (sub2 (p b) (p a)) / dot2 u0 (sub2 (p b) (p a))) := by
    intro a b hab
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · rw [dif_pos hlt]
    · rw [dif_neg (not_lt_of_gt hgt)]
      dsimp only [q]
      have hneg_u : unit2 (sub2 (p_ref b) (p_ref a)) =
          (-(unit2 (sub2 (p_ref a) (p_ref b))).1, -(unit2 (sub2 (p_ref a) (p_ref b))).2) := by
        unfold unit2; rw [norm2_sub2_comm (p_ref b) (p_ref a)]; unfold sub2; ext <;> dsimp only <;> ring
      have hneg_v : sub2 (p b) (p a) = (-(sub2 (p a) (p b)).1, -(sub2 (p a) (p b)).2) := sub2_neg _ _
      rw [hneg_u, hneg_v]; unfold det2 dot2; congr 1; ring
  have hpol_shift : ∀ a : Fin N, (hai : t.1.1 ≠ a) →
      ∀ φ0 : ℝ, uVec φ0 = unit2 (sub2 (p_ref a) (p_ref t.1.1)) →
        let u0 := unit2 (sub2 (p_ref a) (p_ref t.1.1))
        let qa := Real.arctan (det2 u0 (sub2 (p a) (p t.1.1)) / dot2 u0 (sub2 (p a) (p t.1.1)))
        uVec (φ0 + qa) = unit2 (sub2 (p a) (p t.1.1)) := by
    intro a hai φ0 hφ0 u0 qa
    have hpos_d := (hray t.1.1 a hai).1
    set x := dot2 u0 (sub2 (p a) (p t.1.1))
    set y := det2 u0 (sub2 (p a) (p t.1.1))
    have hu1 := normSq2_unit2 (hne_ref t.1.1 a hai)
    have hlag := lagrange_identity_2d u0 (sub2 (p a) (p t.1.1))
    rw [hu1, one_mul] at hlag
    have hns_pos : 0 < normSq2 (sub2 (p a) (p t.1.1)) := by nlinarith [sq_nonneg y]
    have hn_pos : 0 < norm2 (sub2 (p a) (p t.1.1)) := Real.sqrt_pos.mpr hns_pos
    have hcos_qa : Real.cos qa = x / norm2 (sub2 (p a) (p t.1.1)) := by
      dsimp only [qa]; rw [Real.cos_arctan]
      have h1 : 1 + (y / x) ^ 2 = normSq2 (sub2 (p a) (p t.1.1)) / x ^ 2 := by
        rw [div_pow, one_add_div (ne_of_gt (sq_pos_of_pos hpos_d)), hlag]
      rw [h1, Real.sqrt_div (le_of_lt hns_pos), Real.sqrt_sq (le_of_lt hpos_d)]
      unfold norm2 at hn_pos ⊢; field_simp [ne_of_gt hpos_d, ne_of_gt hn_pos]
    have hsin_qa : Real.sin qa = y / norm2 (sub2 (p a) (p t.1.1)) := by
      dsimp only [qa]; rw [Real.sin_arctan]
      have h1 : 1 + (y / x) ^ 2 = normSq2 (sub2 (p a) (p t.1.1)) / x ^ 2 := by
        rw [div_pow, one_add_div (ne_of_gt (sq_pos_of_pos hpos_d)), hlag]
      rw [h1, Real.sqrt_div (le_of_lt hns_pos), Real.sqrt_sq (le_of_lt hpos_d)]
      dsimp only [x, y] at hpos_d ⊢; unfold norm2 at hn_pos ⊢; field_simp [ne_of_gt hpos_d, ne_of_gt hn_pos]
    have hc0 : Real.cos φ0 = u0.1 := congrArg Prod.fst hφ0
    have hs0 : Real.sin φ0 = u0.2 := congrArg Prod.snd hφ0
    unfold uVec unit2
    rw [Real.cos_add, Real.sin_add, hc0, hs0, hcos_qa, hsin_qa]
    have hrec1 : u0.1 * x - u0.2 * y = (sub2 (p a) (p t.1.1)).1 := by
      dsimp only [x, y]; unfold dot2 det2; unfold normSq2 at hu1
      linear_combination (sub2 (p a) (p t.1.1)).1 * hu1
    have hrec2 : u0.2 * x + u0.1 * y = (sub2 (p a) (p t.1.1)).2 := by
      dsimp only [x, y]; unfold dot2 det2; unfold normSq2 at hu1
      linear_combination (sub2 (p a) (p t.1.1)).2 * hu1
    ext <;> dsimp only
    · rw [← hrec1]; ring
    · rw [← hrec2]; ring
  obtain ⟨φj, hφj⟩ := exists_uVec_of_normSq2_eq_one (normSq2_unit2 (hne_ref t.1.1 t.1.2.1 hij))
  obtain ⟨φk, hφk⟩ := exists_uVec_of_normSq2_eq_one (normSq2_unit2 (hne_ref t.1.1 t.1.2.2 hik))
  set qj := Real.arctan (det2 (unit2 (sub2 (p_ref t.1.2.1) (p_ref t.1.1))) (sub2 (p t.1.2.1) (p t.1.1)) /
    dot2 (unit2 (sub2 (p_ref t.1.2.1) (p_ref t.1.1))) (sub2 (p t.1.2.1) (p t.1.1)))
  set qk := Real.arctan (det2 (unit2 (sub2 (p_ref t.1.2.2) (p_ref t.1.1))) (sub2 (p t.1.2.2) (p t.1.1)) /
    dot2 (unit2 (sub2 (p_ref t.1.2.2) (p_ref t.1.1))) (sub2 (p t.1.2.2) (p t.1.1)))
  have hφj' := hpol_shift t.1.2.1 hij φj hφj
  have hφk' := hpol_shift t.1.2.2 hik φk hφk
  have hturn : ∀ (r0 : Fin N → ℝ × ℝ) (a b : Fin N) (α1 α2 : ℝ),
      NoThreeCollinear r0 → t.1.1 ≠ a → t.1.1 ≠ b → a ≠ b →
      uVec α1 = unit2 (sub2 (r0 a) (r0 t.1.1)) → uVec α2 = unit2 (sub2 (r0 b) (r0 t.1.1)) →
      ∃ m : ℤ, α2 - α1 = chirotope r0 t.1.1 a b * realizedAngle r0 t.1.1 a b + 2 * Real.pi * m := by
    intro r0 a b α1 α2 hnc0 ha hb hab h1 h2
    have hd := hnc0 t.1.1 a b ha hb hab
    have hna := norm2_pos_of_ne_zero (ne_zero_of_det2_ne_zero_left hd)
    have hnb := norm2_pos_of_ne_zero (ne_zero_of_det2_ne_zero_right hd)
    have hdu : det2 (uVec α1) (uVec α2) ≠ 0 := by
      rw [h1, h2, det2_unit2]
      exact div_ne_zero hd (mul_ne_zero (ne_of_gt hna) (ne_of_gt hnb))
    obtain ⟨m, hm⟩ := polar_diff_of_det2_ne_zero hdu
    have hsgn : (if 0 < det2 (uVec α1) (uVec α2) then (1 : ℝ) else -1) = chirotope r0 t.1.1 a b := by
      simp only [h1, h2, det2_unit2, div_pos_iff_of_pos_right (mul_pos hna hnb)]
      unfold chirotope
      rcases lt_or_gt_of_ne hd with hlt | hgt
      · rw [if_neg (not_lt_of_gt hlt), if_neg (not_lt_of_gt hlt), if_pos hlt]
      · rw [if_pos hgt, if_pos hgt]
    have hang : Real.arccos (dot2 (uVec α1) (uVec α2)) = realizedAngle r0 t.1.1 a b := by
      rw [h1, h2, dot2_unit2]; rfl
    rw [hsgn, hang] at hm
    exact ⟨m, hm⟩
  obtain ⟨m0, hm0⟩ := hturn p_ref t.1.2.1 t.1.2.2 φj φk hp hij hik hjk hφj hφk
  obtain ⟨m1, hm1⟩ := hturn p t.1.2.1 t.1.2.2 (φj + qj) (φk + qk) hncp hij hik hjk hφj' hφk'
  rw [hchip] at hm1
  have hqj_bd : |qj| < Real.pi / 8 := (hray t.1.1 t.1.2.1 hij).2
  have hqk_bd : |qk| < Real.pi / 8 := (hray t.1.1 t.1.2.2 hik).2
  have hv0 := realizedTable_valid hp t
  have hv1 := realizedTable_valid hncp t
  dsimp only [realizedTable] at hv0 hv1
  set diff := chirotope p_ref t.1.1 t.1.2.1 t.1.2.2 *
    (realizedAngle p t.1.1 t.1.2.1 t.1.2.2 - realizedAngle p_ref t.1.1 t.1.2.1 t.1.2.2) - (qk - qj)
  have hdiff_mul : diff = 2 * Real.pi * ((m0 - m1 : ℤ) : ℝ) := by
    dsimp only [diff]; push_cast; linarith
  have hdiff_bd : -(2 * Real.pi) < diff ∧ diff < 2 * Real.pi := by
    have habs_ang : |realizedAngle p t.1.1 t.1.2.1 t.1.2.2 - realizedAngle p_ref t.1.1 t.1.2.1 t.1.2.2| < Real.pi := by
      rw [abs_lt]; constructor <;> linarith [hv0.1, hv0.2, hv1.1, hv1.2]
    have h1 := abs_lt.mp hqj_bd
    have h2 := abs_lt.mp hqk_bd
    have h3 := abs_lt.mp habs_ang
    dsimp only [diff]
    rcases hχ.1 t.1.1 t.1.2.1 t.1.2.2 hij hik hjk with hc | hc <;> rw [hc] <;> constructor <;> linarith
  have hdiff0 := eq_zero_of_int_mul_two_pi hdiff_mul hdiff_bd.1 hdiff_bd.2
  change realizedAngle p t.1.1 t.1.2.1 t.1.2.2 - realizedAngle p_ref t.1.1 t.1.2.1 t.1.2.2 =
    edgeArgChange (chirotope p_ref) q t
  dsimp only [edgeArgChange]
  rw [hq_ij_sym t.1.1 t.1.2.2 hik, hq_ij_sym t.1.1 t.1.2.1 hij]
  dsimp only [diff] at hdiff0
  rcases hχ.1 t.1.1 t.1.2.1 t.1.2.2 hij hik hjk with hc | hc <;> rw [hc] at hdiff0 ⊢ <;> linarith

/-- **C3 (Theorem 1, part 3):** For `N ≥ 3`, a reference with no three collinear points and any root
`r`, a table has `M = N * C(N - 1, 2)` entries and the linear system `(S) + (T_r)` has rank `L = N *
C(N - 2, 2) + C(N - 1, 2) = M - C(N, 2) + 1`. For every `ε > 0`, the tables realized with the
reference signs by configurations within `ε` of `p_ref` at every point have as affine hull the full
solution set of the linear system (no angle bounds). -/
theorem theorem1_part3_rank_and_affine_hull {N : ℕ} (hN : 3 ≤ N)
    (p_ref : Fin N → ℝ × ℝ) (hp : NoThreeCollinear p_ref) (r : Fin N) :
    let M := Fintype.card (AngleTriple N)
    let L := M - Module.finrank ℝ (LinearHomSpace (chirotope p_ref) r)
    M = N * (N - 1).choose 2 ∧
    L = N * (N - 2).choose 2 + (N - 1).choose 2 ∧
    L + N.choose 2 = M + 1 ∧
    (∀ ε : ℝ, 0 < ε →
      affineSpan ℝ
        {θ : AngleData N |
          ∃ p : Fin N → ℝ × ℝ,
            Realizes p θ ∧ chirotope p = chirotope p_ref ∧
            ∀ i : Fin N, norm2 (sub2 (p i) (p_ref i)) < ε} =
      (affineSpan ℝ {θ : AngleData N | SatisfiesLinear (chirotope p_ref) r θ})) ∧
    (∀ θ : AngleData N,
      θ ∈ affineSpan ℝ {θ' : AngleData N | SatisfiesLinear (chirotope p_ref) r θ'} ↔
      SatisfiesLinear (chirotope p_ref) r θ) := by
  have hχ := chirotope_isAltSign hp
  have hM : Fintype.card (AngleTriple N) = N * (N - 1).choose 2 := card_angleTriple N
  have hdim : Module.finrank ℝ (LinearHomSpace (chirotope p_ref) r) = N.choose 2 - 1 :=
    finrank_LinearHomSpace hN hχ r
  obtain ⟨hchoose_ge, hchoose_le, hL_id⟩ := choose_identities_part3 hN
  -- Affine subspace characterization of SatisfiesLinear
  set θ_ref := realizedTable p_ref
  have hθ_ref_lin : SatisfiesLinear (chirotope p_ref) r θ_ref :=
    ⟨realizedTable_satisfiesS hp, realizedTable_satisfiesTr hp r⟩
  have hlin_iff_mem : ∀ θ : AngleData N,
      SatisfiesLinear (chirotope p_ref) r θ ↔ θ - θ_ref ∈ LinearHomSpace (chirotope p_ref) r := by
    intro θ
    constructor
    · intro hθ
      constructor
      · intro i j k l hij hik hil hjk hkl
        have h1 := hθ.1 i j k l hij hik hil hjk hkl
        have h2 := hθ_ref_lin.1 i j k l hij hik hil hjk hkl
        simp only [angleAt_sub]; linarith
      · intro j k hjr hkr hjk
        have h1 := hθ.2 j k hjr hkr hjk
        have h2 := hθ_ref_lin.2 j k hjr hkr hjk
        simp only [angleAt_sub]; linarith
    · intro hmem
      constructor
      · intro i j k l hij hik hil hjk hkl
        have h1 := hmem.1 i j k l hij hik hil hjk hkl
        have h2 := hθ_ref_lin.1 i j k l hij hik hil hjk hkl
        simp only [angleAt_sub] at h1; linarith
      · intro j k hjr hkr hjk
        have h1 := hmem.2 j k hjr hkr hjk
        have h2 := hθ_ref_lin.2 j k hjr hkr hjk
        simp only [angleAt_sub] at h1; linarith
  let A_full : AffineSubspace ℝ (AngleData N) :=
    AffineSubspace.mk' θ_ref (LinearHomSpace (chirotope p_ref) r)
  have hA_full_carrier : (A_full : Set (AngleData N)) =
      {θ : AngleData N | SatisfiesLinear (chirotope p_ref) r θ} := by
    ext θ
    simp only [A_full, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, Set.mem_setOf_eq]
    exact (hlin_iff_mem θ).symm
  have hspan_full : affineSpan ℝ {θ : AngleData N | SatisfiesLinear (chirotope p_ref) r θ} = A_full := by
    rw [← hA_full_carrier, AffineSubspace.affineSpan_coe]
  refine ⟨hM, by rw [hM, hdim]; exact hL_id, by rw [hM, hdim]; omega, ?_, ?_⟩
  · -- Local affine-hull density from any ε-neighborhood of p_ref!
    intro ε hε
    rw [hspan_full]
    set S_eps : Set (AngleData N) :=
      {θ : AngleData N |
        ∃ p : Fin N → ℝ × ℝ,
          Realizes p θ ∧ chirotope p = chirotope p_ref ∧
          ∀ i : Fin N, norm2 (sub2 (p i) (p_ref i)) < ε}
    have hθ_ref_in : θ_ref ∈ S_eps := by
      refine ⟨p_ref, ⟨hp, rfl⟩, rfl, fun i => ?_⟩
      simp [sub2, norm2, normSq2, hε]
    have hsub : affineSpan ℝ S_eps ≤ A_full := by
      rw [affineSpan_le, hA_full_carrier]
      rintro θ ⟨p, ⟨hnc, rfl⟩, hchi, _⟩
      rw [← hchi]
      exact ⟨realizedTable_satisfiesS hnc, realizedTable_satisfiesTr hnc r⟩
    apply le_antisymm hsub
    suffices hdir_eq : LinearHomSpace (chirotope p_ref) r ≤ (affineSpan ℝ S_eps).direction by
      intro θ hθ
      have hθ_lin : SatisfiesLinear (chirotope p_ref) r θ := by
        have hm : θ ∈ (A_full : Set (AngleData N)) := hθ
        rwa [hA_full_carrier] at hm
      have hdiff : θ - θ_ref ∈ (affineSpan ℝ S_eps).direction := hdir_eq ((hlin_iff_mem θ).mp hθ_lin)
      have hmem0 : θ_ref ∈ affineSpan ℝ S_eps := subset_affineSpan ℝ S_eps hθ_ref_in
      have hadd := AffineSubspace.vadd_mem_of_mem_direction hdiff hmem0
      simpa [vadd_eq_add] using hadd
    set D := (affineSpan ℝ S_eps).direction
    intro v hv
    by_contra hvD
    obtain ⟨f, hfv, hfD⟩ := Submodule.exists_le_ker_of_notMem hvD
    let cEdge : EdgeIdx N → ℝ := fun e => f (edgeArgLin (chirotope p_ref) (fun e' => if e' = e then 1 else 0))
    have hf_edge : ∀ q : EdgeIdx N → ℝ, f (edgeArgLin (chirotope p_ref) q) = ∑ e : EdgeIdx N, cEdge e * q e := by
      intro q
      have hq : q = ∑ e : EdgeIdx N, q e • (fun e' => if e' = e then (1 : ℝ) else 0) := by
        funext e'; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      conv_lhs => rw [hq, map_sum, map_sum]
      apply Finset.sum_congr rfl
      intro e _; rw [map_smul, map_smul, smul_eq_mul, mul_comm]
    have hne_ref : ∀ i j : Fin N, i ≠ j → sub2 (p_ref j) (p_ref i) ≠ (0, 0) := by
      intro i j hij
      have hk : ∃ k : Fin N, k ≠ i ∧ k ≠ j := by
        have hcard : ((Finset.univ.erase i).erase j : Finset (Fin N)).card ≥ 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
              Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
          omega
        obtain ⟨k, hk⟩ := Finset.card_pos.mp hcard
        exact ⟨k, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1, (Finset.mem_erase.mp hk).1⟩
      obtain ⟨k, hki, hkj⟩ := hk
      exact ne_zero_of_det2_ne_zero_left (hp i j k hij hki.symm hkj.symm)
    obtain ⟨δ, hδ_pos, hδ_le, hδ_spec⟩ := exists_local_chirotope_ball hN p_ref hp hne_ref hε
    let qOf : (Fin N → ℝ × ℝ) → EdgeIdx N → ℝ := fun p e =>
      let u0 := unit2 (sub2 (p_ref e.1.2) (p_ref e.1.1))
      Real.arctan (det2 u0 (sub2 (p e.1.2) (p e.1.1)) / dot2 u0 (sub2 (p e.1.2) (p e.1.1)))
    have hsum_zero : ∀ p : Fin N → ℝ × ℝ,
        (∀ i : Fin N, norm2 (sub2 (p i) (p_ref i)) < δ) →
        ∑ e : EdgeIdx N, cEdge e * qOf p e = 0 := by
      intro p hpball
      obtain ⟨hncp, hchip, hray⟩ := hδ_spec p hpball
      have hdiff_eq : realizedTable p - θ_ref = edgeArgLin (chirotope p_ref) (qOf p) :=
        realizedTable_sub_eq_edgeArgLin hp hncp hchip hne_ref hray
      rw [← hf_edge, ← hdiff_eq]
      apply hfD
      have hp_in : realizedTable p ∈ S_eps :=
        ⟨p, ⟨hncp, rfl⟩, hchip, fun i => lt_of_lt_of_le (hpball i) hδ_le⟩
      have hsub_mem : realizedTable p - θ_ref ∈ (affineSpan ℝ S_eps).direction := by
        simpa [vsub_eq_sub] using
          AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ S_eps hp_in)
            (subset_affineSpan ℝ S_eps hθ_ref_in)
      exact hsub_mem
    -- Now prove cEdge e = 0 for every edge e by varying p_i in the δ-ball around p_ref i!
    have hc_zero : ∀ e : EdgeIdx N, cEdge e = 0 := by
      intro e
      set i := e.1.1
      let c_i : Fin N → ℝ := fun j =>
        if h : j = i then 0
        else if hlt : i < j then cEdge ⟨(i, j), hlt⟩
        else cEdge ⟨(j, i), lt_of_le_of_ne (not_lt.mp hlt) h⟩
      let pC : Fin N → ℂ := fun k => ⟨(p_ref k).1, (p_ref k).2⟩
      have hpC_inj : Function.Injective pC := by
        intro a b hab
        by_contra hne
        have h1 : p_ref a = p_ref b := Prod.ext (congrArg Complex.re hab) (congrArg Complex.im hab)
        exact hne_ref a b hne ((sub2_eq_zero_iff _ _).mpr h1.symm)
      have hvan : ∀ z : ℂ, ‖z - pC i‖ < δ →
          ∑ j ∈ Finset.univ.erase i, (c_i j : ℂ) / (z - pC j) = 0 := by
        intro z hz
        -- Define perturbed configuration pz with vertex i moved to z, others fixed at p_ref
        let pz : Fin N → ℝ × ℝ := Function.update p_ref i (z.re, z.im)
        have hpz_ball : ∀ k : Fin N, norm2 (sub2 (pz k) (p_ref k)) < δ := by
          intro k
          by_cases hki : k = i
          · subst hki
            simp only [pz, Function.update_self]
            have hnorm : norm2 (sub2 (z.re, z.im) (p_ref i)) = ‖z - pC i‖ := by
              rw [Complex.norm_eq_sqrt_sq_add_sq]
              unfold norm2 normSq2 sub2 pC; simp
            rw [hnorm]; exact hz
          · simp [pz, hki, sub2, norm2, normSq2, hδ_pos]
        -- For any direction w : ℝ × ℝ, F(t) = ∑ cEdge e * qOf (update p_ref i (z + t w)) e is 0 near t = 0
        have hdir_zero : ∀ w : ℝ × ℝ,
            ∑ j ∈ Finset.univ.erase i,
              c_i j * (det2 (sub2 (z.re, z.im) (p_ref j)) w / normSq2 (sub2 (z.re, z.im) (p_ref j))) = 0 := by
          intro w
          let γ : ℝ → Fin N → ℝ × ℝ := fun t =>
            Function.update p_ref i (z.re + t * w.1, z.im + t * w.2)
          -- Compute derivative at t = 0 of ∑ e, cEdge e * qOf (γ t) e
          have hderiv_e : ∀ e' : EdgeIdx N,
              HasDerivAt (fun t => cEdge e' * qOf (γ t) e')
                (if e'.1.1 = i then
                    cEdge e' * (det2 (sub2 (z.re, z.im) (p_ref e'.1.2)) w /
                      normSq2 (sub2 (z.re, z.im) (p_ref e'.1.2)))
                 else if e'.1.2 = i then
                    cEdge e' * (det2 (sub2 (z.re, z.im) (p_ref e'.1.1)) w /
                      normSq2 (sub2 (z.re, z.im) (p_ref e'.1.1)))
                 else 0) 0 := by
            intro e'
            by_cases h1 : e'.1.1 = i
            · rw [if_pos h1]
              have h2 : e'.1.2 ≠ i := fun h => ne_of_lt e'.2 (h1.trans h.symm)
              have hfun : ∀ t, qOf (γ t) e' =
                    let u0 := unit2 (sub2 (p_ref i) (p_ref e'.1.2))
                    let v := sub2 (z.re, z.im) (p_ref e'.1.2)
                    Real.arctan (det2 u0 (v.1 + t * w.1, v.2 + t * w.2) /
                      dot2 u0 (v.1 + t * w.1, v.2 + t * w.2)) := by
                intro t
                dsimp only [qOf, γ]
                rw [h1, Function.update_self, Function.update_of_ne h2]
                have hneg_u : unit2 (sub2 (p_ref e'.1.2) (p_ref i)) =
                    (-(unit2 (sub2 (p_ref i) (p_ref e'.1.2))).1, -(unit2 (sub2 (p_ref i) (p_ref e'.1.2))).2) := by
                  unfold unit2; rw [norm2_sub2_comm (p_ref e'.1.2) (p_ref i)]; unfold sub2; ext <;> dsimp only <;> ring
                rw [hneg_u]
                unfold det2 dot2 sub2; congr 1; field_simp; ring
              simp_rw [hfun]
              have hu1 := normSq2_unit2 (hne_ref e'.1.2 i h2)
              have hdot_pos : 0 < dot2 (unit2 (sub2 (p_ref i) (p_ref e'.1.2)))
                  (sub2 (z.re, z.im) (p_ref e'.1.2)) := by
                have h := ((hδ_spec pz hpz_ball).2.2 e'.1.2 i h2).1
                simpa [pz, Function.update_self, Function.update_of_ne h2] using h
              exact (hasDerivAt_ray_angle_shift hu1 hdot_pos).const_mul (cEdge e')
            · rw [if_neg h1]
              by_cases h2 : e'.1.2 = i
              · rw [if_pos h2]
                have hfun : ∀ t, qOf (γ t) e' =
                      let u0 := unit2 (sub2 (p_ref i) (p_ref e'.1.1))
                      let v := sub2 (z.re, z.im) (p_ref e'.1.1)
                      Real.arctan (det2 u0 (v.1 + t * w.1, v.2 + t * w.2) /
                        dot2 u0 (v.1 + t * w.1, v.2 + t * w.2)) := by
                  intro t
                  dsimp only [qOf, γ]
                  rw [h2, Function.update_self, Function.update_of_ne h1]
                  unfold det2 dot2 sub2; congr 1; ring
                simp_rw [hfun]
                have hu1 := normSq2_unit2 (hne_ref e'.1.1 i h1)
                have hdot_pos : 0 < dot2 (unit2 (sub2 (p_ref i) (p_ref e'.1.1)))
                    (sub2 (z.re, z.im) (p_ref e'.1.1)) := by
                  have h := ((hδ_spec pz hpz_ball).2.2 e'.1.1 i h1).1
                  simpa [pz, Function.update_self, Function.update_of_ne h1] using h
                exact (hasDerivAt_ray_angle_shift hu1 hdot_pos).const_mul (cEdge e')
              · rw [if_neg h2]
                have hconst : (fun t => cEdge e' * qOf (γ t) e') = fun _ => cEdge e' * qOf p_ref e' := by
                  funext t; dsimp only [qOf, γ]; rw [Function.update_of_ne h1, Function.update_of_ne h2]
                rw [hconst]
                exact hasDerivAt_const 0 _
          have hderiv_sum := HasDerivAt.sum (u := Finset.univ) (fun e' _ => hderiv_e e')
          have hsum_fn : (∑ e' : EdgeIdx N, fun t => cEdge e' * qOf (γ t) e') =
              (fun t => ∑ e' : EdgeIdx N, cEdge e' * qOf (γ t) e') := by
            funext t; simp [Finset.sum_apply]
          rw [hsum_fn] at hderiv_sum
          -- Near t = 0, γ t stays inside the δ-ball, so the sum is identically 0
          have hev_zero : (fun t => ∑ e' : EdgeIdx N, cEdge e' * qOf (γ t) e') =ᶠ[nhds 0] (fun _ => (0 : ℝ)) := by
            have hcont_n : Continuous (fun t : ℝ => norm2 (sub2 (z.re + t * w.1, z.im + t * w.2) (p_ref i))) := by
              unfold norm2 normSq2 sub2
              exact Real.continuous_sqrt.comp
                (((((continuous_const.add (continuous_id.mul continuous_const)).sub continuous_const).pow 2).add
                  (((continuous_const.add (continuous_id.mul continuous_const)).sub continuous_const).pow 2)))
            have hlt0 : norm2 (sub2 (z.re + 0 * w.1, z.im + 0 * w.2) (p_ref i)) < δ := by
              simpa [pz, Function.update_self] using hpz_ball i
            filter_upwards [(isOpen_lt hcont_n continuous_const).mem_nhds hlt0] with t ht
            apply hsum_zero (γ t)
            intro k
            by_cases hki : k = i
            · subst hki; simpa [γ] using ht
            · simp [γ, hki, sub2, norm2, normSq2, hδ_pos]
          have hderiv0 : HasDerivAt (fun t => ∑ e' : EdgeIdx N, cEdge e' * qOf (γ t) e') 0 0 :=
            (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev_zero
          have heq0 := hderiv_sum.unique hderiv0
          -- Match sum over EdgeIdx N with sum over j ∈ univ.erase i
          have hbij_sum : ∑ e' : EdgeIdx N,
              (if e'.1.1 = i then
                  cEdge e' * (det2 (sub2 (z.re, z.im) (p_ref e'.1.2)) w /
                    normSq2 (sub2 (z.re, z.im) (p_ref e'.1.2)))
               else if e'.1.2 = i then
                  cEdge e' * (det2 (sub2 (z.re, z.im) (p_ref e'.1.1)) w /
                    normSq2 (sub2 (z.re, z.im) (p_ref e'.1.1)))
               else 0) =
              ∑ j ∈ Finset.univ.erase i,
                c_i j * (det2 (sub2 (z.re, z.im) (p_ref j)) w /
                  normSq2 (sub2 (z.re, z.im) (p_ref j))) := by
            let E_i : Finset (EdgeIdx N) := Finset.univ.filter (fun e' => e'.1.1 = i ∨ e'.1.2 = i)
            rw [← Finset.sum_subset (Finset.subset_univ E_i)]
            · symm
              refine Finset.sum_nbij'
                (fun j => if h : j = i then e else if hlt : i < j then ⟨(i, j), hlt⟩
                  else ⟨(j, i), lt_of_le_of_ne (not_lt.mp hlt) h⟩)
                (fun e' => if e'.1.1 = i then e'.1.2 else e'.1.1) ?_ ?_ ?_ ?_ ?_
              · intro j hj
                have hji := (Finset.mem_erase.mp hj).1
                simp only [dif_neg hji, E_i, Finset.mem_filter, Finset.mem_univ, true_and]
                split_ifs <;> simp
              · intro e' he'
                have hor := (Finset.mem_filter.mp he').2
                rw [Finset.mem_erase]
                rcases hor with h1 | h2
                · rw [if_pos h1]; exact ⟨fun h => ne_of_lt e'.2 (h1.trans h.symm), Finset.mem_univ _⟩
                · have h1 : e'.1.1 ≠ i := fun h => ne_of_lt e'.2 (h.trans h2.symm)
                  rw [if_neg h1]; exact ⟨h1, Finset.mem_univ _⟩
              · intro j hj
                have hji := (Finset.mem_erase.mp hj).1
                simp only [dif_neg hji]
                by_cases hlt : i < j <;> simp [hlt, hji]
              · intro e' he'
                have hor := (Finset.mem_filter.mp he').2
                rcases hor with h1 | h2
                · have h2' : e'.1.2 ≠ i := fun h => ne_of_lt e'.2 (h1.trans h.symm)
                  simp only [if_pos h1, dif_neg h2']
                  have hlt : i < e'.1.2 := h1 ▸ e'.2
                  rw [dif_pos hlt]
                  exact Subtype.ext (Prod.ext h1.symm rfl)
                · have h1' : e'.1.1 ≠ i := fun h => ne_of_lt e'.2 (h.trans h2.symm)
                  simp only [if_neg h1', dif_neg h1']
                  have hnot : ¬ i < e'.1.1 := not_lt_of_gt (h2 ▸ e'.2)
                  rw [dif_neg hnot]
                  exact Subtype.ext (Prod.ext rfl h2.symm)
              · intro j hj
                have hji := (Finset.mem_erase.mp hj).1
                simp only [dif_neg hji, c_i]
                by_cases hlt : i < j <;> simp [hlt, hji, Ne.symm hji]
            · intro e' _ hnot
              simp only [E_i, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnot
              rw [if_neg hnot.1, if_neg hnot.2]
          rw [← hbij_sum]; exact heq0
        -- Evaluate hdir_zero at w = (1, 0) and w = (0, 1) to get Im and Re of ∑ c_i j / (z - pC j) = 0!
        have hw1 := hdir_zero (1, 0)
        have hw2 := hdir_zero (0, 1)
        apply Complex.ext
        · simp only [Complex.zero_re, Complex.re_sum]
          have hterm : ∀ j ∈ Finset.univ.erase i,
              ((c_i j : ℂ) / (z - pC j)).re =
              c_i j * (det2 (sub2 (z.re, z.im) (p_ref j)) (0, 1) /
                normSq2 (sub2 (z.re, z.im) (p_ref j))) := by
            intro j _
            rw [Complex.div_re]
            simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im,
              Complex.normSq_apply, det2, sub2, normSq2, pC]
            ring
          rw [Finset.sum_congr rfl hterm]; exact hw2
        · simp only [Complex.zero_im, Complex.im_sum]
          have hterm : ∀ j ∈ Finset.univ.erase i,
              ((c_i j : ℂ) / (z - pC j)).im =
              c_i j * (det2 (sub2 (z.re, z.im) (p_ref j)) (1, 0) /
                normSq2 (sub2 (z.re, z.im) (p_ref j))) := by
            intro j _
            rw [Complex.div_im]
            simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im,
              Complex.normSq_apply, det2, sub2, normSq2, pC]
            ring
          rw [Finset.sum_congr rfl hterm]; exact hw1
      have hcj0 := coeff_eq_zero_of_rational_vanish i pC hpC_inj c_i δ hδ_pos hvan e.1.2 (ne_of_lt e.2).symm
      dsimp only [c_i] at hcj0
      rw [dif_neg (ne_of_lt e.2).symm, dif_pos e.2] at hcj0
      exact hcj0
    -- Therefore f vanishes on range (edgeArgLin χ) = LinearHomSpace χ r, contradicting hfv!
    rw [← range_edgeArgLin_eq_LinearHomSpace hN hχ r] at hv
    obtain ⟨q, rfl⟩ := hv
    have hf0 : f (edgeArgLin (chirotope p_ref) q) = 0 := by
      rw [hf_edge]; simp [hc_zero]
    exact hfv hf0
  · -- Part 3e: affineSpan membership = SatisfiesLinear
    intro θ
    rw [hspan_full, ← SetLike.mem_coe, hA_full_carrier]
    rfl

/-! ### Four-Point Clockwise Ambiguity (`C4`) -/

lemma witnessTablePi6_valid : IsValidAngleData witnessTablePi6 := by
  intro ⟨⟨i, j, k⟩, hij, hik, hjk⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp only [ne_eq, not_true_eq_false, Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two,
      show ((3 : Fin 4) : ℕ) = 3 from rfl] at hij hik hjk <;>
    try omega
  all_goals
    simp only [witnessTablePi6, Fin.val_zero, Fin.val_one, Fin.val_two,
      show ((3 : Fin 4) : ℕ) = 3 from rfl]
    constructor <;> linarith [Real.pi_pos]

lemma witnessTablePi6_satisfiesT : SatisfiesT witnessTablePi6 := by
  intro i j k hij hik hjk
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp only [ne_eq, not_true_eq_false] at hij hik hjk <;>
    simp [angleAt, witnessTablePi6] <;> ring

lemma sin_pi_div_six_multiples :
    Real.sin (1 * (Real.pi / 6)) = 1 / 2 ∧
    Real.sin (2 * (Real.pi / 6)) = Real.sqrt 3 / 2 ∧
    Real.sin (3 * (Real.pi / 6)) = 1 ∧
    Real.sin (4 * (Real.pi / 6)) = Real.sqrt 3 / 2 := by
  refine ⟨by rw [one_mul]; exact Real.sin_pi_div_six, ?_, ?_, ?_⟩
  · have h : 2 * (Real.pi / 6) = Real.pi / 3 := by ring
    rw [h]; exact Real.sin_pi_div_three
  · have h : 3 * (Real.pi / 6) = Real.pi / 2 := by ring
    rw [h]; exact Real.sin_pi_div_two
  · have h : 4 * (Real.pi / 6) = Real.pi - Real.pi / 3 := by ring
    rw [h, Real.sin_pi_sub]; exact Real.sin_pi_div_three

lemma witnessTablePi6_hub0_pass : sineRatioProd witnessTablePi6 0 1 2 3 = 0 := by
  obtain ⟨hs1, hs2, hs3, hs4⟩ := sin_pi_div_six_multiples
  unfold sineRatioProd
  simp only [angleAt, witnessTablePi6, Fin.isValue, ne_eq, not_false_eq_true, and_self,
    Fin.reduceEq, Fin.reduceLT, Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 4) : ℕ) = 3 from rfl, ↓reduceDIte, ↓reduceIte, hs1, hs2, hs3, hs4]
  have hsq : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp [hsq]; ring

lemma witnessTablePi6_hub1_pass : sineRatioProd witnessTablePi6 1 0 2 3 = 0 := by
  obtain ⟨hs1, hs2, hs3, hs4⟩ := sin_pi_div_six_multiples
  unfold sineRatioProd
  simp only [angleAt, witnessTablePi6, Fin.isValue, ne_eq, not_false_eq_true, and_self,
    Fin.reduceEq, Fin.reduceLT, Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 4) : ℕ) = 3 from rfl, ↓reduceDIte, ↓reduceIte, hs1, hs2, hs3, hs4]
  have hsq : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp [hsq]; ring

lemma witnessTablePi6_hub2_fail : sineRatioProd witnessTablePi6 2 0 1 3 ≠ 0 := by
  obtain ⟨hs1, hs2, hs3, hs4⟩ := sin_pi_div_six_multiples
  unfold sineRatioProd
  simp only [angleAt, witnessTablePi6, Fin.isValue, ne_eq, not_false_eq_true, and_self,
    Fin.reduceEq, Fin.reduceLT, Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 4) : ℕ) = 3 from rfl, ↓reduceDIte, ↓reduceIte, hs1, hs2, hs3, hs4]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq_ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  intro h0
  field_simp [hsq_ne] at h0
  nlinarith [hsq3]

lemma witnessTablePi6_hub3_fail : sineRatioProd witnessTablePi6 3 0 1 2 ≠ 0 := by
  obtain ⟨hs1, hs2, hs3, hs4⟩ := sin_pi_div_six_multiples
  unfold sineRatioProd
  simp only [angleAt, witnessTablePi6, Fin.isValue, ne_eq, not_false_eq_true, and_self,
    Fin.reduceEq, Fin.reduceLT, Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 4) : ℕ) = 3 from rfl, ↓reduceDIte, ↓reduceIte, hs1, hs2, hs3, hs4]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq_ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  intro h0
  field_simp [hsq_ne] at h0
  nlinarith [hsq3]

lemma witnessTablePi6_not_realizable : ¬ IsRealizable witnessTablePi6 := by
  rintro ⟨p, hnc, htab⟩
  have hF := realizedTable_sineLogF_eq_zero hnc (a := (2 : Fin 4)) (b := 0) (c := 1) (d' := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [htab] at hF
  have hrat := (sineLogF_eq_zero_iff_sineRatioProd witnessTablePi6_valid
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).mp hF
  exact witnessTablePi6_hub2_fail hrat

private def twinConfig1Int : Fin 4 → ℤ × ℤ := ![(0, 0), (9, 0), (0, 9), (3, 3)]
private def twinConfig2Int : Fin 4 → ℤ × ℤ := ![(0, 0), (0, 9), (3, 3), (9, 0)]

private def det2Int (u v : ℤ × ℤ) : ℤ := u.1 * v.2 - u.2 * v.1
private def sub2Int (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 - b.1, a.2 - b.2)

private lemma twinConfig1_cast (i : Fin 4) :
    twinConfig1 i = (((twinConfig1Int i).1 : ℝ), ((twinConfig1Int i).2 : ℝ)) := by
  fin_cases i <;> simp [twinConfig1, twinConfig1Int]

private lemma twinConfig2_cast (i : Fin 4) :
    twinConfig2 i = (((twinConfig2Int i).1 : ℝ), ((twinConfig2Int i).2 : ℝ)) := by
  fin_cases i <;> simp [twinConfig2, twinConfig2Int]

private lemma det2_twin1_eq (i j k : Fin 4) :
    det2 (sub2 (twinConfig1 j) (twinConfig1 i)) (sub2 (twinConfig1 k) (twinConfig1 i)) =
      (det2Int (sub2Int (twinConfig1Int j) (twinConfig1Int i))
        (sub2Int (twinConfig1Int k) (twinConfig1Int i)) : ℝ) := by
  simp only [twinConfig1_cast, det2, sub2, det2Int, sub2Int]; push_cast; ring

private lemma det2_twin2_eq (i j k : Fin 4) :
    det2 (sub2 (twinConfig2 j) (twinConfig2 i)) (sub2 (twinConfig2 k) (twinConfig2 i)) =
      (det2Int (sub2Int (twinConfig2Int j) (twinConfig2Int i))
        (sub2Int (twinConfig2Int k) (twinConfig2Int i)) : ℝ) := by
  simp only [twinConfig2_cast, det2, sub2, det2Int, sub2Int]; push_cast; ring

private def sgnInt (z : ℤ) : ℤ := if 0 < z then 1 else if z < 0 then -1 else 0

private lemma chirotope_twin1_eq (i j k : Fin 4) :
    chirotope twinConfig1 i j k =
      (sgnInt (det2Int (sub2Int (twinConfig1Int j) (twinConfig1Int i))
        (sub2Int (twinConfig1Int k) (twinConfig1Int i))) : ℝ) := by
  unfold chirotope sgnInt
  rw [det2_twin1_eq]
  split_ifs <;> norm_cast at * <;> omega

private lemma chirotope_twin2_eq (i j k : Fin 4) :
    chirotope twinConfig2 i j k =
      (sgnInt (det2Int (sub2Int (twinConfig2Int j) (twinConfig2Int i))
        (sub2Int (twinConfig2Int k) (twinConfig2Int i))) : ℝ) := by
  unfold chirotope sgnInt
  rw [det2_twin2_eq]
  split_ifs <;> norm_cast at * <;> omega

lemma twinConfig1_noThreeCollinear : NoThreeCollinear twinConfig1 := by
  intro i j k hij hik hjk
  rw [det2_twin1_eq]
  have h : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
      det2Int (sub2Int (twinConfig1Int b) (twinConfig1Int a))
        (sub2Int (twinConfig1Int c) (twinConfig1Int a)) ≠ 0 := by decide
  exact_mod_cast h i j k hij hik hjk

lemma twinConfig2_noThreeCollinear : NoThreeCollinear twinConfig2 := by
  intro i j k hij hik hjk
  rw [det2_twin2_eq]
  have h : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
      det2Int (sub2Int (twinConfig2Int b) (twinConfig2Int a))
        (sub2Int (twinConfig2Int c) (twinConfig2Int a)) ≠ 0 := by decide
  exact_mod_cast h i j k hij hik hjk

lemma twinConfigs_sameCircularOrders : SameCircularOrders twinConfig1 twinConfig2 := by
  intro i a b c hia hib hic hab hac hbc
  unfold IsCCWTripleAt
  rw [chirotope_twin1_eq, chirotope_twin1_eq, chirotope_twin1_eq,
      chirotope_twin2_eq, chirotope_twin2_eq, chirotope_twin2_eq]
  have h : ∀ i a b c : Fin 4, i ≠ a → i ≠ b → i ≠ c → a ≠ b → a ≠ c → b ≠ c →
      ((0 < sgnInt (det2Int (sub2Int (twinConfig1Int a) (twinConfig1Int i))
              (sub2Int (twinConfig1Int b) (twinConfig1Int i))) +
            sgnInt (det2Int (sub2Int (twinConfig1Int b) (twinConfig1Int i))
              (sub2Int (twinConfig1Int c) (twinConfig1Int i))) +
            sgnInt (det2Int (sub2Int (twinConfig1Int c) (twinConfig1Int i))
              (sub2Int (twinConfig1Int a) (twinConfig1Int i)))) ↔
       (0 < sgnInt (det2Int (sub2Int (twinConfig2Int a) (twinConfig2Int i))
              (sub2Int (twinConfig2Int b) (twinConfig2Int i))) +
            sgnInt (det2Int (sub2Int (twinConfig2Int b) (twinConfig2Int i))
              (sub2Int (twinConfig2Int c) (twinConfig2Int i))) +
            sgnInt (det2Int (sub2Int (twinConfig2Int c) (twinConfig2Int i))
              (sub2Int (twinConfig2Int a) (twinConfig2Int i))))) := by decide
  have hi := h i a b c hia hib hic hab hac hbc
  exact_mod_cast hi

/-- Helper evaluating `offDiagAngle4 θ i j` explicitly for all `i, j : Fin 4`. -/
lemma offDiagAngle4_eq (θ : AngleData 4) :
    (offDiagAngle4 θ 0 1 = angleAt θ 0 2 3) ∧
    (offDiagAngle4 θ 0 2 = angleAt θ 0 1 3) ∧
    (offDiagAngle4 θ 0 3 = angleAt θ 0 1 2) ∧
    (offDiagAngle4 θ 1 0 = angleAt θ 1 2 3) ∧
    (offDiagAngle4 θ 1 2 = angleAt θ 1 0 3) ∧
    (offDiagAngle4 θ 1 3 = angleAt θ 1 0 2) ∧
    (offDiagAngle4 θ 2 0 = angleAt θ 2 1 3) ∧
    (offDiagAngle4 θ 2 1 = angleAt θ 2 0 3) ∧
    (offDiagAngle4 θ 2 3 = angleAt θ 2 0 1) ∧
    (offDiagAngle4 θ 3 0 = angleAt θ 3 1 2) ∧
    (offDiagAngle4 θ 3 1 = angleAt θ 3 0 2) ∧
    (offDiagAngle4 θ 3 2 = angleAt θ 3 0 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h : ((Finset.univ : Finset (Fin 4)).erase 0).erase 1 = {2, 3} := by decide
    simp [offDiagAngle4, h]
  · have h : ((Finset.univ : Finset (Fin 4)).erase 0).erase 2 = {1, 3} := by decide
    simp [offDiagAngle4, h]
  · have h : ((Finset.univ : Finset (Fin 4)).erase 0).erase 3 = {1, 2} := by decide
    simp [offDiagAngle4, h]
  · have h : ((Finset.univ : Finset (Fin 4)).erase 1).erase 0 = {2, 3} := by decide
    simp [offDiagAngle4, h]
  · have h : ((Finset.univ : Finset (Fin 4)).erase 1).erase 2 = {0, 3} := by decide
    simp [offDiagAngle4, h]
  · have h : ((Finset.univ : Finset (Fin 4)).erase 1).erase 3 = {0, 2} := by decide
    simp [offDiagAngle4, h]
  · have h : ((Finset.univ : Finset (Fin 4)).erase 2).erase 0 = {1, 3} := by decide
    simp [offDiagAngle4, h]
  · have h : ((Finset.univ : Finset (Fin 4)).erase 2).erase 1 = {0, 3} := by decide
    simp [offDiagAngle4, h]
  · have h : ((Finset.univ : Finset (Fin 4)).erase 2).erase 3 = {0, 1} := by decide
    simp [offDiagAngle4, h]
  · have h : ((Finset.univ : Finset (Fin 4)).erase 3).erase 0 = {1, 2} := by decide
    simp [offDiagAngle4, h]
  · have h : ((Finset.univ : Finset (Fin 4)).erase 3).erase 1 = {0, 2} := by decide
    simp [offDiagAngle4, h]
  · have h : ((Finset.univ : Finset (Fin 4)).erase 3).erase 2 = {0, 1} := by decide
    simp [offDiagAngle4, h]

/-- **C4 (Theorem 1, part 4):** At `N = 4`, `twinConfig1` and `twinConfig2` have no three collinear
points and the same directed circular neighbor lists, but their realized tables have different
branch codes (`444*` and `33*3`), and the table of the second fails `(S)` for the signs of the
first. For every root `r`, the affine hull of the union of their two branches is exactly the
solution set of `(T)`. The table `witnessTablePi6` has all angles in `(0, π)`, satisfies `(T)` and a
sine-law test on the four points, and is not realizable. -/
theorem theorem1_part4_clockwise_ambiguity :
    NoThreeCollinear twinConfig1 ∧
    NoThreeCollinear twinConfig2 ∧
    SameCircularOrders twinConfig1 twinConfig2 ∧
    SatisfiesBranchCode4 ![3, 3, 3, 3] (realizedTable twinConfig1) ∧
    SatisfiesBranchCode4 ![2, 2, 2, 2] (realizedTable twinConfig2) ∧
    ¬ SatisfiesS (chirotope twinConfig1) (realizedTable twinConfig2) ∧
    (∀ r : Fin 4,
      ∀ θ : AngleData 4,
        θ ∈ affineSpan ℝ
          ({θ' : AngleData 4 | SatisfiesLinear (chirotope twinConfig1) r θ'} ∪
           {θ' : AngleData 4 | SatisfiesLinear (chirotope twinConfig2) r θ'}) ↔
        SatisfiesT θ) ∧
    (IsValidAngleData witnessTablePi6 ∧ SatisfiesT witnessTablePi6 ∧
      sineRatioProd witnessTablePi6 0 1 2 3 = 0 ∧ ¬ IsRealizable witnessTablePi6) := by
  have hnc1 := twinConfig1_noThreeCollinear
  have hnc2 := twinConfig2_noThreeCollinear
  have hS1 := realizedTable_satisfiesS hnc1
  have hS2 := realizedTable_satisfiesS hnc2
  have hcode1 : SatisfiesBranchCode4 ![3, 3, 3, 3] (realizedTable twinConfig1) := by
    intro i
    have ho := offDiagAngle4_eq (realizedTable twinConfig1)
    have hdiag : ∀ a : Fin 4, offDiagAngle4 (realizedTable twinConfig1) a a = 0 := fun a => by
      simp [offDiagAngle4]
    fin_cases i
    · change (∑ j : Fin 4, offDiagAngle4 (realizedTable twinConfig1) 0 j) =
        if (![(3 : Fin 4), 3, 3, 3] 0) = 0 then 2 * Real.pi
        else 2 * offDiagAngle4 (realizedTable twinConfig1) 0 (![3, 3, 3, 3] 0)
      have h := hS1 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      rw [chirotope_twin1_eq, chirotope_twin1_eq, chirotope_twin1_eq] at h
      norm_num [sgnInt, det2Int, sub2Int, twinConfig1Int] at h
      simp only [Fin.sum_univ_four, hdiag, Matrix.cons_val_zero, Fin.reduceEq, ↓reduceIte]
      rw [ho.1, ho.2.1, ho.2.2.1]
      rw [angleAt_symm (realizedTable twinConfig1) 0 3 1] at h
      linarith
    · change (∑ j : Fin 4, offDiagAngle4 (realizedTable twinConfig1) 1 j) =
        if (![(3 : Fin 4), 3, 3, 3] 1) = 1 then 2 * Real.pi
        else 2 * offDiagAngle4 (realizedTable twinConfig1) 1 (![3, 3, 3, 3] 1)
      have h := hS1 1 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      rw [chirotope_twin1_eq, chirotope_twin1_eq, chirotope_twin1_eq] at h
      norm_num [sgnInt, det2Int, sub2Int, twinConfig1Int] at h
      simp only [Fin.sum_univ_four, hdiag, Matrix.cons_val_one, Matrix.cons_val_zero, Fin.reduceEq, ↓reduceIte]
      rw [ho.2.2.2.1, ho.2.2.2.2.1, ho.2.2.2.2.2.1]
      rw [angleAt_symm (realizedTable twinConfig1) 1 3 0] at h
      linarith
    · change (∑ j : Fin 4, offDiagAngle4 (realizedTable twinConfig1) 2 j) =
        if (![(3 : Fin 4), 3, 3, 3] 2) = 2 then 2 * Real.pi
        else 2 * offDiagAngle4 (realizedTable twinConfig1) 2 (![3, 3, 3, 3] 2)
      have h := hS1 2 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      rw [chirotope_twin1_eq, chirotope_twin1_eq, chirotope_twin1_eq] at h
      norm_num [sgnInt, det2Int, sub2Int, twinConfig1Int] at h
      simp only [Fin.sum_univ_four, hdiag, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Fin.reduceEq, ↓reduceIte]
      rw [ho.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.2.1]
      rw [angleAt_symm (realizedTable twinConfig1) 2 3 0] at h
      linarith
    · change (∑ j : Fin 4, offDiagAngle4 (realizedTable twinConfig1) 3 j) =
        if (![(3 : Fin 4), 3, 3, 3] 3) = 3 then 2 * Real.pi
        else 2 * offDiagAngle4 (realizedTable twinConfig1) 3 (![3, 3, 3, 3] 3)
      have h := hS1 3 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      rw [chirotope_twin1_eq, chirotope_twin1_eq, chirotope_twin1_eq] at h
      norm_num [sgnInt, det2Int, sub2Int, twinConfig1Int] at h
      simp only [Fin.sum_univ_four, hdiag, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, ↓reduceIte]
      rw [ho.2.2.2.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.2.2.2.2]
      rw [angleAt_symm (realizedTable twinConfig1) 3 2 0] at h
      linarith
  have hcode2 : SatisfiesBranchCode4 ![2, 2, 2, 2] (realizedTable twinConfig2) := by
    intro i
    have ho := offDiagAngle4_eq (realizedTable twinConfig2)
    have hdiag : ∀ a : Fin 4, offDiagAngle4 (realizedTable twinConfig2) a a = 0 := fun a => by
      simp [offDiagAngle4]
    fin_cases i
    · change (∑ j : Fin 4, offDiagAngle4 (realizedTable twinConfig2) 0 j) =
        if (![(2 : Fin 4), 2, 2, 2] 0) = 0 then 2 * Real.pi
        else 2 * offDiagAngle4 (realizedTable twinConfig2) 0 (![2, 2, 2, 2] 0)
      have h := hS2 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      rw [chirotope_twin2_eq, chirotope_twin2_eq, chirotope_twin2_eq] at h
      norm_num [sgnInt, det2Int, sub2Int, twinConfig2Int] at h
      simp only [Fin.sum_univ_four, hdiag, Matrix.cons_val_zero, Fin.reduceEq, ↓reduceIte]
      rw [ho.1, ho.2.1, ho.2.2.1]
      rw [angleAt_symm (realizedTable twinConfig2) 0 3 1] at h
      linarith
    · change (∑ j : Fin 4, offDiagAngle4 (realizedTable twinConfig2) 1 j) =
        if (![(2 : Fin 4), 2, 2, 2] 1) = 1 then 2 * Real.pi
        else 2 * offDiagAngle4 (realizedTable twinConfig2) 1 (![2, 2, 2, 2] 1)
      have h := hS2 1 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      rw [chirotope_twin2_eq, chirotope_twin2_eq, chirotope_twin2_eq] at h
      norm_num [sgnInt, det2Int, sub2Int, twinConfig2Int] at h
      simp only [Fin.sum_univ_four, hdiag, Matrix.cons_val_one, Matrix.cons_val_zero, Fin.reduceEq, ↓reduceIte]
      rw [ho.2.2.2.1, ho.2.2.2.2.1, ho.2.2.2.2.2.1]
      rw [angleAt_symm (realizedTable twinConfig2) 1 3 0] at h
      linarith
    · change (∑ j : Fin 4, offDiagAngle4 (realizedTable twinConfig2) 2 j) =
        if (![(2 : Fin 4), 2, 2, 2] 2) = 2 then 2 * Real.pi
        else 2 * offDiagAngle4 (realizedTable twinConfig2) 2 (![2, 2, 2, 2] 2)
      have h := hS2 2 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      rw [chirotope_twin2_eq, chirotope_twin2_eq, chirotope_twin2_eq] at h
      norm_num [sgnInt, det2Int, sub2Int, twinConfig2Int] at h
      simp only [Fin.sum_univ_four, hdiag, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, ↓reduceIte]
      rw [ho.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.2.1]
      rw [angleAt_symm (realizedTable twinConfig2) 2 3 0] at h
      linarith
    · change (∑ j : Fin 4, offDiagAngle4 (realizedTable twinConfig2) 3 j) =
        if (![(2 : Fin 4), 2, 2, 2] 3) = 3 then 2 * Real.pi
        else 2 * offDiagAngle4 (realizedTable twinConfig2) 3 (![2, 2, 2, 2] 3)
      have h := hS2 3 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
      rw [chirotope_twin2_eq, chirotope_twin2_eq, chirotope_twin2_eq] at h
      norm_num [sgnInt, det2Int, sub2Int, twinConfig2Int] at h
      simp only [Fin.sum_univ_four, hdiag, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, Fin.reduceEq, ↓reduceIte]
      rw [ho.2.2.2.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.2.2.2.2]
      rw [angleAt_symm (realizedTable twinConfig2) 3 2 0] at h
      linarith
  have hnotS : ¬ SatisfiesS (chirotope twinConfig1) (realizedTable twinConfig2) := by
    intro hS
    have h1 := hS 3 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [chirotope_twin1_eq, chirotope_twin1_eq, chirotope_twin1_eq] at h1
    norm_num [sgnInt, det2Int, sub2Int, twinConfig1Int] at h1
    rw [angleAt_symm (realizedTable twinConfig2) 3 2 0] at h1
    have h2 := hS2 3 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [chirotope_twin2_eq, chirotope_twin2_eq, chirotope_twin2_eq] at h2
    norm_num [sgnInt, det2Int, sub2Int, twinConfig2Int] at h2
    rw [angleAt_symm (realizedTable twinConfig2) 3 2 0] at h2
    have hlt := (realizedTable_valid hnc2).lt_pi (i := 3) (j := 0) (k := 1)
      (by decide) (by decide) (by decide)
    linarith
  refine ⟨hnc1, hnc2, twinConfigs_sameCircularOrders, hcode1, hcode2, hnotS, ?_,
    witnessTablePi6_valid, witnessTablePi6_satisfiesT, witnessTablePi6_hub0_pass,
    witnessTablePi6_not_realizable⟩
  -- Pooled affine hull equals {θ | SatisfiesT θ}
  intro r
  let T_hom : Submodule ℝ (AngleData 4) :=
    { carrier := {δ | ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
        angleAt δ i j k + angleAt δ j i k + angleAt δ k i j = 0}
      zero_mem' := fun i j k _ _ _ => by simp [angleAt_zero]
      add_mem' := fun {a b} ha hb i j k hij hik hjk => by
        simp only [angleAt_add]; linarith [ha i j k hij hik hjk, hb i j k hij hik hjk]
      smul_mem' := fun c {a} ha i j k hij hik hjk => by
        simp only [angleAt_smul]
        linear_combination c * ha i j k hij hik hjk }
  set θ₁ := realizedTable twinConfig1
  set θ₂ := realizedTable twinConfig2
  let A_T : AffineSubspace ℝ (AngleData 4) := AffineSubspace.mk' θ₁ T_hom
  have hAT_carrier : (A_T : Set (AngleData 4)) = {θ : AngleData 4 | SatisfiesT θ} := by
    ext θ
    simp only [A_T, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, Set.mem_setOf_eq]
    constructor
    · intro h i j k hij hik hjk
      have h1 := h i j k hij hik hjk
      have h0 := realizedTable_satisfiesT hnc1 i j k hij hik hjk
      simp only [angleAt_sub] at h1; linarith
    · intro h i j k hij hik hjk
      have h1 := h i j k hij hik hjk
      have h0 := realizedTable_satisfiesT hnc1 i j k hij hik hjk
      simp only [angleAt_sub]; linarith
  -- Every θ satisfying Linear for χ₁ or χ₂ satisfies (T) (even before validity, since θ - θ₁ ∈ LinearHomSpace ≤ T_hom!)
  have hhom_le_T : ∀ (p : Fin 4 → ℝ × ℝ), NoThreeCollinear p →
      LinearHomSpace (chirotope p) r ≤ T_hom := by
    intro p hp δ hδ
    rw [← range_edgeArgLin_eq_LinearHomSpace (by decide) (chirotope_isAltSign hp) r] at hδ
    obtain ⟨q, rfl⟩ := hδ
    intro i j k hij hik hjk
    have hχ := chirotope_isAltSign hp
    have h1 := edgeArgChange_mem_LinearHomSpace hχ i q
    exact h1.2 j k hij.symm hik.symm hjk
  set U := {θ' : AngleData 4 | SatisfiesLinear (chirotope twinConfig1) r θ'} ∪
           {θ' : AngleData 4 | SatisfiesLinear (chirotope twinConfig2) r θ'}
  have hU_le : affineSpan ℝ U ≤ A_T := by
    rw [affineSpan_le, hAT_carrier]
    rintro θ (h1 | h2)
    · have hsub : θ - θ₁ ∈ LinearHomSpace (chirotope twinConfig1) r := by
        have h0 : SatisfiesLinear (chirotope twinConfig1) r θ₁ :=
          ⟨realizedTable_satisfiesS hnc1, realizedTable_satisfiesTr hnc1 r⟩
        constructor
        · intro i j k l hij hik hil hjk hkl
          simp only [angleAt_sub]; linarith [h1.1 i j k l hij hik hil hjk hkl, h0.1 i j k l hij hik hil hjk hkl]
        · intro j k hjr hkr hjk
          simp only [angleAt_sub]; linarith [h1.2 j k hjr hkr hjk, h0.2 j k hjr hkr hjk]
      have hTδ := hhom_le_T twinConfig1 hnc1 hsub
      intro i j k hij hik hjk
      have ht0 := realizedTable_satisfiesT hnc1 i j k hij hik hjk
      have htd := hTδ i j k hij hik hjk
      simp only [angleAt_sub] at htd; linarith
    · have hsub : θ - θ₂ ∈ LinearHomSpace (chirotope twinConfig2) r := by
        have h0 : SatisfiesLinear (chirotope twinConfig2) r θ₂ :=
          ⟨realizedTable_satisfiesS hnc2, realizedTable_satisfiesTr hnc2 r⟩
        constructor
        · intro i j k l hij hik hil hjk hkl
          simp only [angleAt_sub]; linarith [h2.1 i j k l hij hik hil hjk hkl, h0.1 i j k l hij hik hil hjk hkl]
        · intro j k hjr hkr hjk
          simp only [angleAt_sub]; linarith [h2.2 j k hjr hkr hjk, h0.2 j k hjr hkr hjk]
      have hTδ := hhom_le_T twinConfig2 hnc2 hsub
      intro i j k hij hik hjk
      have ht0 := realizedTable_satisfiesT hnc2 i j k hij hik hjk
      have htd := hTδ i j k hij hik hjk
      simp only [angleAt_sub] at htd; linarith
  -- Conversely, show T_hom ≤ LinearHomSpace χ₁ r ⊔ LinearHomSpace χ₂ r ≤ (affineSpan ℝ U).direction!
  -- Every δ ∈ T_hom is an explicit linear combination of edgeArgLin χ₁ q₁ + edgeArgLin χ₂ q₂!
  have hT_le_sup : T_hom ≤ LinearHomSpace (chirotope twinConfig1) r ⊔ LinearHomSpace (chirotope twinConfig2) r := by
    intro δ hδ
    rw [Submodule.mem_sup]
    -- Write δ = edgeArgLin χ₁ q₁ + edgeArgLin χ₂ q₂ explicitly!
    -- Under χ₁ (code 444*): q₁ has 5 free edge vars (fix q₁(0,1)=0); under χ₂ (code 33*3): fix q₂(0,1)=0.
    -- Solve directly on the 12 coordinates (8 independent equations since δ ∈ T_hom)!
    let a012 := angleAt δ 0 1 2; let a013 := angleAt δ 0 1 3; let a023 := angleAt δ 0 2 3
    let a102 := angleAt δ 1 0 2; let a103 := angleAt δ 1 0 3; let a123 := angleAt δ 1 2 3
    let a201 := angleAt δ 2 0 1; let a203 := angleAt δ 2 0 3; let a213 := angleAt δ 2 1 3
    let a301 := angleAt δ 3 0 1; let a302 := angleAt δ 3 0 2; let a312 := angleAt δ 3 1 2
    -- Using edge values (01, 02, 03, 12, 13, 23):
    -- Explicit solution for (q1_02, q1_03, q1_12, q1_13, q1_23) and (q2_02, q2_03, q2_12, q2_13, q2_23) with q1_01=q2_01=0:
    -- Let's express the exact signs of χ₁ and χ₂ on all 12 AngleTriples:
    -- χ₁ = chirotope ((0,0),(9,0),(0,9),(3,3)):
    --   (0,1,2)=+1, (0,1,3)=+1, (0,2,3)=-1
    --   (1,0,2)=-1, (1,0,3)=-1, (1,2,3)=+1
    --   (2,0,1)=+1, (2,0,3)=+1, (2,1,3)=-1
    --   (3,0,1)=+1, (3,0,2)=-1, (3,1,2)=+1
    -- χ₂ = chirotope ((0,0),(0,9),(3,3),(9,0)):
    --   (0,1,2)=-1, (0,1,3)=-1, (0,2,3)=-1
    --   (1,0,2)=+1, (1,0,3)=+1, (1,2,3)=-1
    --   (2,0,1)=-1, (2,0,3)=+1, (2,1,3)=-1
    --   (3,0,1)=+1, (3,0,2)=+1, (3,1,2)=+1
    -- Check vertex 0 (with q1_01 = q2_01 = 0):
    --   a012 = q1_02 - q2_02
    --   a013 = q1_03 - q2_03
    --   a023 = -(q1_03 - q1_02) - (q2_03 - q2_02) = (q1_02 - q1_03) + (q2_02 - q2_03)
    --   Notice: a012 - a013 = (q1_02 - q1_03) - (q2_02 - q2_03)!
    --   So: q1_02 - q1_03 = (a012 - a013 + a023)/2,  q2_02 - q2_03 = (a023 - a012 + a013)/2!
    --   Set q2_03 = 0 => q1_03 = a013, q1_02 = (a012 + a013 + a023)/2, q2_02 = (-a012 + a013 + a023)/2!
    -- Check vertex 1 (q1_01 = q2_01 = 0):
    --   a102 = -q1_12 + q2_12
    --   a103 = -q1_13 + q2_13
    --   a123 = (q1_13 - q1_12) - (q2_13 - q2_12) = -(a103 - a102) ?? WAIT:
    --   Check a123! χ₁(1,2,3) = det((0,9)-(9,0), (3,3)-(9,0)) = det((-9,9),(-6,3)) = -27+54 = +27 > 0 (+1).
    --   χ₂(1,2,3) = det((3,3)-(0,9), (9,0)-(0,9)) = det((3,-6),(9,-9)) = -27+54 = +27 > 0 (+1)!!
    --   WAIT! Check χ₂(1,0,2) = det((0,0)-(0,9),(3,3)-(0,9)) = det((0,-9),(3,-6)) = +27 > 0 (+1).
    --   χ₂(1,0,3) = det((0,-9),(9,-9)) = +81 > 0 (+1).
    --   So at vertex 1:
    --     a102 = -q1_12 + q2_12
    --     a103 = -q1_13 + q2_13
    --     a123 = (q1_13 - q1_12) + (q2_13 - q2_12)!!
    --   Adding/subtracting: q1_13 - q1_12 = (a123 - a103 + a102)/2, q2_13 - q2_12 = (a123 + a103 - a102)/2!
    -- Check vertex 2:
    --   χ₁(2,0,1) = +1 => (q1_12 - q1_02), χ₂(2,0,1) = -1 => -(q2_12 - q2_02)
    --   Check a201 = -(a012 + a102) = -(q1_02 - q2_02 - q1_12 + q2_12) = (q1_12 - q1_02) - (q2_12 - q2_02) AUTOMATIC!!
    --   χ₁(2,0,3) = det((0,-9),(3,-6)) = +27 (+1) => (q1_23 - q1_02)
    --   χ₂(2,0,3) = det((-3,-3),(6,-3)) = 9+18 = +27 (+1) => (q2_23 - q2_02)
    --   χ₁(2,1,3) = det((9,-9),(3,-6)) = -54+27 = -27 (-1) => -(q1_23 - q1_12)
    --   χ₂(2,1,3) = det((-3,6),(6,-3)) = 9-36 = -27 (-1) => -(q2_23 - q2_12)
    --   So a203 = (q1_23 + q2_23) - (q1_02 + q2_02) and a213 = -(q1_23 + q2_23) + (q1_12 + q2_12)!
    --   Wait: a203 + a213 = (q1_12 + q2_12) - (q1_02 + q2_02)!!
    --   Look! We STILL have two free shifts: s0 = q2_03 (shifts q1_02,q1_03,q2_02,q2_03 all by +s0),
    --   s1 = q2_12 (shifts q1_12,q1_13,q2_12,q2_13 all by +s1), and q1_23, q2_23!
    --   Fix q2_03 = 0 => q1_02 + q2_02 = a013 + a023!
    --   Then q1_12 + q2_12 = a203 + a213 + a013 + a023!
    --   Together with -q1_12 + q2_12 = a102:
    --     q1_12 = (a203 + a213 + a013 + a023 - a102) / 2
    --     q2_12 = (a203 + a213 + a013 + a023 + a102) / 2!
    --   And from vertex 1's differences:
    --     q1_13 = q1_12 + (a123 - a103 + a102) / 2 = (a203 + a213 + a013 + a023 + a123 - a103) / 2
    --     q2_13 = q2_12 + (a123 + a103 - a102) / 2 = (a203 + a213 + a013 + a023 + a123 + a103) / 2!
    --   Now solve q1_23, q2_23 from a203 and a302 (or a312):
    --     a203 = q1_23 + q2_23 - (a013 + a023) => q1_23 + q2_23 = a203 + a013 + a023!
    --     At vertex 3:
    --     χ₁(3,0,2) = det((-3,-3),(-3,6)) = -18-9 = -27 (-1) => -(q1_23 - q1_03)
    --     χ₂(3,0,2) = det((-9,0),(-6,3)) = -27 (-1) ... WAIT:
    --     check χ₂(3,0,2): p₂(3)=(9,0), p₂(0)=(0,0), p₂(2)=(3,3): det((-9,0),(-6,3)) = -27 (-1)!
    --     Wait: a302 = -(a023 + a203) is ALREADY forced by (T)! Let's check a301 instead:
    --     χ₁(3,0,1) = det((-3,-3),(6,-3)) = 9+18 = +27 (+1) => q1_13 - q1_03
    --     χ₂(3,0,1) = det((-9,0),(-9,9)) = -81 (-1) => -(q2_13 - q2_03)!
    --     Check: a301 = -(a013 + a103) = -(q1_03 - q2_03 - q1_13 + q2_13) = (q1_13 - q1_03) - (q2_13 - q2_03) AUTOMATIC!
    --     And a312 = -(a123 + a213) is ALSO forced by (T):
    --     χ₁(3,1,2) = det((6,-3),(-3,6)) = 36-9 = +27 (+1) => (q1_23 - q1_13)
    --     χ₂(3,1,2) = det((-9,9),(-6,3)) = -27+54 = +27 (+1) => (q2_23 - q2_13)
    --     Sum = (q1_23 + q2_23) - (q1_13 + q2_13) = (a203 + a013 + a023) - (a203 + a213 + a013 + a023 + a123) = -(a123 + a213) = a312!!
    --   WAIT A SECOND!! Setting q1_23 = a203 + a013 + a023 and q2_23 = 0 satisfies EVERY SINGLE ONE OF ALL 12 EQUATIONS!!
    let q1 : EdgeIdx 4 → ℝ := fun e =>
      match e.1.1.1, e.1.2.1 with
      | 0, 1 => 0
      | 0, 2 => (a012 + a013 + a023) / 2
      | 0, 3 => a013
      | 1, 2 => (a203 + a213 + a013 + a023 - a102) / 2
      | 1, 3 => (a203 + a213 + a013 + a023 + a123 - a103) / 2
      | 2, 3 => a203 + a013 + a023
      | _, _ => 0
    let q2 : EdgeIdx 4 → ℝ := fun e =>
      match e.1.1.1, e.1.2.1 with
      | 0, 1 => 0
      | 0, 2 => (-a012 + a013 + a023) / 2
      | 0, 3 => 0
      | 1, 2 => (a203 + a213 + a013 + a023 + a102) / 2
      | 1, 3 => (a203 + a213 + a013 + a023 + a123 + a103) / 2
      | 2, 3 => 0
      | _, _ => 0
    refine ⟨edgeArgLin (chirotope twinConfig1) q1,
      edgeArgChange_mem_LinearHomSpace (chirotope_isAltSign hnc1) r q1,
      edgeArgLin (chirotope twinConfig2) q2,
      edgeArgChange_mem_LinearHomSpace (chirotope_isAltSign hnc2) r q2, ?_⟩
    have ht012 := hδ 0 1 2 (by decide) (by decide) (by decide)
    have ht013 := hδ 0 1 3 (by decide) (by decide) (by decide)
    have ht023 := hδ 0 2 3 (by decide) (by decide) (by decide)
    have ht123 := hδ 1 2 3 (by decide) (by decide) (by decide)
    funext ⟨⟨i, j, k⟩, hij, hik, hjk⟩
    change edgeArgChange (chirotope twinConfig1) q1 ⟨(i, j, k), hij, hik, hjk⟩ +
      edgeArgChange (chirotope twinConfig2) q2 ⟨(i, j, k), hij, hik, hjk⟩ =
      δ ⟨(i, j, k), hij, hik, hjk⟩
    rw [← angleAt_eq_of_lt δ hij hik hjk]
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp only [ne_eq, not_true_eq_false, Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two,
        show ((3 : Fin 4) : ℕ) = 3 from rfl] at hij hik hjk <;>
      try omega
    all_goals
      dsimp only [edgeArgChange]
      rw [chirotope_twin1_eq, chirotope_twin2_eq]
      simp only [sgnInt, det2Int, sub2Int, twinConfig1Int, twinConfig2Int,
        Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two,
        show ((3 : Fin 4) : ℕ) = 3 from rfl, not_false_eq_true, ↓reduceDIte, ↓reduceIte,
        q1, q2, a012, a013, a023, a102, a103, a123, a201, a203, a213, a301, a302, a312]
      norm_num
      try linarith [ht012, ht013, ht023, ht123]
  -- Conclude affineSpan ℝ U = A_T
  have hspan_eq : affineSpan ℝ U = A_T := by
    apply le_antisymm hU_le
    have hθ1_U : θ₁ ∈ U := Or.inl ⟨realizedTable_satisfiesS hnc1, realizedTable_satisfiesTr hnc1 r⟩
    have hθ2_U : θ₂ ∈ U := Or.inr ⟨realizedTable_satisfiesS hnc2, realizedTable_satisfiesTr hnc2 r⟩
    have hdir_sup : LinearHomSpace (chirotope twinConfig1) r ⊔ LinearHomSpace (chirotope twinConfig2) r ≤
        (affineSpan ℝ U).direction := by
      refine sup_le ?_ ?_
      · intro δ hδ
        have hmem : θ₁ + δ ∈ U := by
          left
          have h0 : SatisfiesLinear (chirotope twinConfig1) r θ₁ :=
            ⟨realizedTable_satisfiesS hnc1, realizedTable_satisfiesTr hnc1 r⟩
          constructor
          · intro i j k l hij hik hil hjk hkl
            simp only [angleAt_add]; linarith [h0.1 i j k l hij hik hil hjk hkl, hδ.1 i j k l hij hik hil hjk hkl]
          · intro j k hjr hkr hjk
            simp only [angleAt_add]; linarith [h0.2 j k hjr hkr hjk, hδ.2 j k hjr hkr hjk]
        have hv := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ U hmem)
          (subset_affineSpan ℝ U hθ1_U)
        simpa [vsub_eq_sub] using hv
      · intro δ hδ
        have hmem : θ₂ + δ ∈ U := by
          right
          have h0 : SatisfiesLinear (chirotope twinConfig2) r θ₂ :=
            ⟨realizedTable_satisfiesS hnc2, realizedTable_satisfiesTr hnc2 r⟩
          constructor
          · intro i j k l hij hik hil hjk hkl
            simp only [angleAt_add]; linarith [h0.1 i j k l hij hik hil hjk hkl, hδ.1 i j k l hij hik hil hjk hkl]
          · intro j k hjr hkr hjk
            simp only [angleAt_add]; linarith [h0.2 j k hjr hkr hjk, hδ.2 j k hjr hkr hjk]
        have hv := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ U hmem)
          (subset_affineSpan ℝ U hθ2_U)
        simpa [vsub_eq_sub] using hv
    intro θ hθ
    have hdiff : θ - θ₁ ∈ T_hom := by simpa [A_T, vsub_eq_sub] using hθ
    have hdir : θ - θ₁ ∈ (affineSpan ℝ U).direction := hdir_sup (hT_le_sup hdiff)
    simpa [vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction hdir (subset_affineSpan ℝ U hθ1_U)
  intro θ
  rw [hspan_eq, ← SetLike.mem_coe, hAT_carrier]
  rfl

end PlanarAngleRealizability
