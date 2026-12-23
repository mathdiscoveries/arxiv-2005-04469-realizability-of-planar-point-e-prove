module

public import PlanarAngleRealizability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-!
# Definition Sanity Tests and Hypothesis-Satisfiability Witnesses (`PlanarAngleRealizability`)

Tests public definitions in `PlanarAngleRealizability.Defs` (affirmative and negative checks),
provides 10 concrete instantiation checks (`inst_C1`–`inst_C10`), and supplies the 7 canonical
kernel-checked hypothesis-satisfiability witnesses (`hyp_*`) for the outer-binder-carrying
compared theorems in `Challenge.lean`.
-/

namespace PlanarAngleRealizability.Sanity

open PlanarAngleRealizability

/-! ### Auxiliary 3-Point Equilateral/Right Triangle Configuration -/

def tri3 : Fin 3 → ℝ × ℝ := ![(0, 0), (1, 0), (0, 1)]

private lemma tri3_noThreeCollinear : NoThreeCollinear tri3 := by
  intro i j k hij hik hjk
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp only [ne_eq, not_true_eq_false] at hij hik hjk <;>
    norm_num [tri3, det2, sub2]

def col3 : Fin 3 → ℝ × ℝ := ![(0, 0), (1, 0), (2, 0)]

private lemma col3_not_noThreeCollinear : ¬ NoThreeCollinear col3 := by
  intro h
  have h0 := h 0 1 2 (by decide) (by decide) (by decide)
  norm_num [col3, det2, sub2] at h0

/-! ### 1. Basic Planar Vector Operations (`sub2`, `dot2`, `det2`, `normSq2`, `norm2`) -/

theorem test_sub2_pos : sub2 (3, 5) (1, 2) = (2, 3) := by norm_num [sub2]
theorem test_sub2_neg : sub2 (3, 5) (1, 2) ≠ (1, 1) := by norm_num [sub2]
theorem test_dot2_pos : dot2 (2, 3) (4, -1) = 5 := by norm_num [dot2]
theorem test_dot2_orth : dot2 (1, 0) (0, 1) = 0 := by norm_num [dot2]
theorem test_det2_pos : det2 (1, 0) (0, 1) = 1 := by norm_num [det2]
theorem test_det2_neg : det2 (0, 1) (1, 0) = -1 := by norm_num [det2]
theorem test_normSq2_pos : normSq2 (3, 4) = 25 := by norm_num [normSq2]
theorem test_normSq2_zero : normSq2 (0, 0) = 0 := by norm_num [normSq2]
theorem test_norm2_pos : norm2 (3, 4) = 5 := by
  unfold norm2 normSq2
  rw [show ((3 : ℝ), (4 : ℝ)).1 ^ 2 + ((3 : ℝ), (4 : ℝ)).2 ^ 2 = 5 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
theorem test_norm2_neg : norm2 (1, 0) ≠ 2 := by
  unfold norm2 normSq2; norm_num

/-! ### 2. Configurations, Angles, Similarities, and Realizability -/

theorem test_NoThreeCollinear_pos : NoThreeCollinear tri3 := tri3_noThreeCollinear
theorem test_NoThreeCollinear_neg : ¬ NoThreeCollinear col3 := col3_not_noThreeCollinear

theorem test_realizedAngle_pos : realizedAngle tri3 0 1 2 = Real.pi / 2 := by
  unfold realizedAngle tri3 sub2 dot2 norm2 normSq2
  norm_num

theorem test_realizedAngle_neg : realizedAngle tri3 0 1 2 ≠ 0 := by
  unfold realizedAngle tri3 sub2 dot2 norm2 normSq2
  norm_num

theorem test_SimilarConfigs_pos : SimilarConfigs tri3 tri3 :=
  ⟨(0, 0), 1, LinearMap.id, zero_lt_one, fun _ _ => rfl, fun i => by ext <;> simp⟩

theorem test_SimilarConfigs_neg : ¬ SimilarConfigs twinConfig1 twinConfig2 := by
  rintro ⟨t, lam, Q, hlam, hQdot, hmap⟩
  -- `twinConfig1` has `‖p1 - p0‖ = 9, ‖p2 - p0‖ = 9`, whereas `twinConfig2` has `‖q1 - q0‖ = 9, ‖q2 - q0‖ = √18`!
  have hsub : ∀ i j : Fin 4, sub2 (twinConfig2 i) (twinConfig2 j) =
      (lam * (Q (sub2 (twinConfig1 i) (twinConfig1 j))).1,
       lam * (Q (sub2 (twinConfig1 i) (twinConfig1 j))).2) := by
    intro i j
    have h1 := hmap i; have h2 := hmap j
    have hlin : sub2 (twinConfig1 i) (twinConfig1 j) = twinConfig1 i - twinConfig1 j := rfl
    rw [hlin, map_sub]
    ext <;> simp only [sub2, h1, h2, Prod.fst_sub, Prod.snd_sub] <;> ring
  have hnsq : ∀ i j : Fin 4, normSq2 (sub2 (twinConfig2 i) (twinConfig2 j)) =
      lam ^ 2 * normSq2 (sub2 (twinConfig1 i) (twinConfig1 j)) := by
    intro i j
    rw [hsub i j]
    have : normSq2 (lam * (Q (sub2 (twinConfig1 i) (twinConfig1 j))).1,
        lam * (Q (sub2 (twinConfig1 i) (twinConfig1 j))).2) =
        lam ^ 2 * dot2 (Q (sub2 (twinConfig1 i) (twinConfig1 j)))
          (Q (sub2 (twinConfig1 i) (twinConfig1 j))) := by
      unfold normSq2 dot2; ring
    rw [this, hQdot]; unfold dot2 normSq2; ring
  have h01 := hnsq 1 0
  have h02 := hnsq 2 0
  norm_num [twinConfig1, twinConfig2, normSq2, sub2] at h01 h02
  rcases h01 with rfl | rfl <;> norm_num at h02

theorem test_card_AngleTriple_3 : Fintype.card (AngleTriple 3) = 3 := by rw [card_angleTriple]; decide
theorem test_card_AngleTriple_4 : Fintype.card (AngleTriple 4) = 12 := by rw [card_angleTriple]; decide

theorem test_angleAt_pos : angleAt (realizedTable tri3) 0 1 2 = Real.pi / 2 := by
  rw [angleAt_realizedTable tri3 (by decide) (by decide) (by decide)]
  unfold realizedAngle tri3 sub2 dot2 norm2 normSq2; norm_num

theorem test_angleAt_diag : angleAt (realizedTable tri3) 0 0 1 = 0 := angleAt_self_left _ _ _

theorem test_IsValidAngleData_pos : IsValidAngleData (realizedTable tri3) := realizedTable_valid tri3_noThreeCollinear
theorem test_IsValidAngleData_neg : ¬ IsValidAngleData (0 : AngleData 3) := by
  intro h
  have h0 := (h ⟨(0, 1, 2), by decide, by decide, by decide⟩).1
  simp at h0

theorem test_Realizes_pos : Realizes tri3 (realizedTable tri3) := ⟨tri3_noThreeCollinear, rfl⟩
theorem test_Realizes_neg : ¬ Realizes col3 (realizedTable tri3) := fun h => col3_not_noThreeCollinear h.1

theorem test_IsRealizable_pos : IsRealizable (realizedTable tri3) := ⟨tri3, tri3_noThreeCollinear, rfl⟩
theorem test_IsRealizable_neg : ¬ IsRealizable witnessTablePi6 := witnessTablePi6_not_realizable

theorem test_RealizableInDim_pos : RealizableInDim 2 (realizedTable tri3) := by
  refine ⟨fun i m => if m = 0 then (tri3 i).1 else (tri3 i).2, ?_⟩
  intro i j k hij hik hjk
  have hdet := tri3_noThreeCollinear i j k hij hik hjk
  have hdot : (∑ m : Fin 2, ((if m = 0 then (tri3 j).1 else (tri3 j).2) -
        (if m = 0 then (tri3 i).1 else (tri3 i).2)) *
        ((if m = 0 then (tri3 k).1 else (tri3 k).2) -
        (if m = 0 then (tri3 i).1 else (tri3 i).2))) =
      dot2 (sub2 (tri3 j) (tri3 i)) (sub2 (tri3 k) (tri3 i)) := by
    simp [Fin.sum_univ_two, dot2, sub2]
  have hnj : (∑ m : Fin 2, ((if m = 0 then (tri3 j).1 else (tri3 j).2) -
        (if m = 0 then (tri3 i).1 else (tri3 i).2)) ^ 2) =
      normSq2 (sub2 (tri3 j) (tri3 i)) := by
    simp [Fin.sum_univ_two, normSq2, sub2]
  have hnk : (∑ m : Fin 2, ((if m = 0 then (tri3 k).1 else (tri3 k).2) -
        (if m = 0 then (tri3 i).1 else (tri3 i).2)) ^ 2) =
      normSq2 (sub2 (tri3 k) (tri3 i)) := by
    simp [Fin.sum_univ_two, normSq2, sub2]
  dsimp only
  rw [hdot, hnj, hnk]
  refine ⟨?_, ?_⟩
  · have hlag := lagrange_identity_2d (sub2 (tri3 j) (tri3 i)) (sub2 (tri3 k) (tri3 i))
    have hpos : 0 < det2 (sub2 (tri3 j) (tri3 i)) (sub2 (tri3 k) (tri3 i)) ^ 2 := sq_pos_of_ne_zero hdet
    linarith
  · rw [angleAt_realizedTable tri3 hij hik hjk]; rfl

theorem test_RealizableInDim_neg : ¬ RealizableInDim 2 witnessTablePi6 := by
  intro hreal
  obtain ⟨x, hx⟩ := realizableInDim_implies_length_consistent witnessTablePi6_valid hreal
  have hF : sineLogF witnessTablePi6 2 0 1 3 = 0 := by
    have h0 := inner_hubRow_lengthDiffMap (quad0123, (2 : Fin 4)) x
    rw [hx, inner_hubRow_logSineDiffVec] at h0
    simpa [hubTuple, quad0123] using h0
  exact witnessTablePi6_hub2_fail
    ((sineLogF_eq_zero_iff_sineRatioProd witnessTablePi6_valid
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).mp hF)

/-! ### 3. Chirotope, Linear Systems `(S)`, `(T)`, `(T_r)`, and Sine-Law Tests -/

theorem test_chirotope_pos : chirotope tri3 0 1 2 = 1 := by norm_num [chirotope, tri3, det2, sub2]
theorem test_chirotope_neg : chirotope tri3 0 2 1 = -1 := by norm_num [chirotope, tri3, det2, sub2]
theorem test_IsAltSign_pos : IsAltSign (chirotope tri3) := chirotope_isAltSign tri3_noThreeCollinear
theorem test_IsAltSign_neg : ¬ IsAltSign (fun _ _ _ : Fin 3 => (0 : ℝ)) := by
  intro h
  rcases h.1 0 1 2 (by decide) (by decide) (by decide) with h1 | h1 <;> norm_num at h1

theorem test_SatisfiesS_pos : SatisfiesS (chirotope squareConfig) (realizedTable squareConfig) :=
  realizedTable_satisfiesS squareConfig_noThreeCollinear
theorem test_SatisfiesS_neg : ¬ SatisfiesS (chirotope twinConfig1) (realizedTable twinConfig2) :=
  theorem1_part4_clockwise_ambiguity.2.2.2.2.2.1

theorem test_SatisfiesT_pos : SatisfiesT (realizedTable tri3) := realizedTable_satisfiesT tri3_noThreeCollinear
theorem test_SatisfiesT_neg : ¬ SatisfiesT (0 : AngleData 3) := by
  intro h
  have h0 := h 0 1 2 (by decide) (by decide) (by decide)
  simp [angleAt_zero] at h0
  linarith [Real.pi_pos]

theorem test_SatisfiesTr_pos : SatisfiesTr (0 : Fin 3) (realizedTable tri3) :=
  realizedTable_satisfiesTr tri3_noThreeCollinear 0
theorem test_SatisfiesTr_neg : ¬ SatisfiesTr (0 : Fin 3) (0 : AngleData 3) := by
  intro h
  have h0 := h 1 2 (by decide) (by decide) (by decide)
  simp [angleAt_zero] at h0
  linarith [Real.pi_pos]

theorem test_SatisfiesLinear_pos : SatisfiesLinear (chirotope squareConfig) 0 (realizedTable squareConfig) :=
  ⟨realizedTable_satisfiesS squareConfig_noThreeCollinear,
   realizedTable_satisfiesTr squareConfig_noThreeCollinear 0⟩
theorem test_SatisfiesLinear_neg : ¬ SatisfiesLinear (chirotope squareConfig) 0 witnessTablePi6 :=
  witnessTablePi6_fails_all_ref squareConfig squareConfig_noThreeCollinear 0

theorem test_LinearHomSpace_pos : (0 : AngleData 4) ∈ LinearHomSpace (chirotope squareConfig) 0 :=
  Submodule.zero_mem _
theorem test_LinearHomSpace_neg : (fun _ => (1 : ℝ)) ∉ LinearHomSpace (chirotope tri3) 0 := by
  intro h
  have h2 := h.2 1 2 (by decide) (by decide) (by decide)
  simp [angleAt] at h2
  norm_num at h2

theorem test_sineRatioProd_pos : sineRatioProd witnessTablePi6 0 1 2 3 = 0 := witnessTablePi6_hub0_pass
theorem test_sineRatioProd_neg : sineRatioProd witnessTablePi6 2 0 1 3 ≠ 0 := witnessTablePi6_hub2_fail

theorem test_sineLogY_pos : sineLogY witnessTablePi6 0 1 2 = Real.log (Real.sqrt 3 / 2) - Real.log 1 := by
  unfold sineLogY
  simp only [angleAt, witnessTablePi6, Fin.isValue, ne_eq, not_false_eq_true,
    Fin.reduceEq, Fin.reduceLT, and_self, ↓reduceDIte, Fin.val_zero, Fin.val_one, Fin.val_two]
  rw [sin_pi_div_six_multiples.2.1, sin_pi_div_six_multiples.2.2.1]

theorem test_sineLogF_pos : sineLogF witnessTablePi6 0 1 2 3 = 0 :=
  (witnessTablePi6_hubs quad0123).1
theorem test_sineLogF_neg : sineLogF witnessTablePi6 2 0 1 3 ≠ 0 :=
  (witnessTablePi6_hubs quad0123).2.2.1

/-! ### 4. Length-Consistency Matrix `B`, Hub Rows, Cycle Space, and Fixed-Fan Charts -/

theorem test_card_EdgeIdx_4 : Fintype.card (EdgeIdx 4) = 6 := by rw [card_edgeIdx]; decide
theorem test_card_TriIdx_4 : Fintype.card (TriIdx 4) = 4 := by rw [card_triIdx]; decide
theorem test_card_QuadIdx_4 : Fintype.card (QuadIdx 4) = 1 := by rw [card_strict_quads]; decide
theorem test_card_TriCoord_4 : Fintype.card (TriCoord 4) = 8 := by
  rw [Fintype.card_prod, card_triIdx, Fintype.card_fin]; decide

theorem test_ker_lengthDiffMap_pos : (fun _ => (5 : ℝ)) ∈ LinearMap.ker (lengthDiffMap 4) := by
  rw [(theorem2_rank_criterion_and_local_sharpness (N := 4) (by decide)).1]
  exact ⟨5, fun _ => rfl⟩

theorem test_ker_lengthDiffMap_neg : (fun e : EdgeIdx 3 => if e.1 = (0, 1) then (1 : ℝ) else 0) ∉ LinearMap.ker (lengthDiffMap 3) := by
  rw [(theorem2_rank_criterion_and_local_sharpness (N := 3) (by decide)).1]
  rintro ⟨c, hc⟩
  have h1 := hc ⟨(0, 1), by decide⟩
  have h2 := hc ⟨(0, 2), by decide⟩
  norm_num at h1 h2; linarith

theorem test_logSineDiffVec_range_pos : ∃ x, lengthDiffMap 4 x = logSineDiffVec (realizedTable squareConfig) :=
  ((theorem2_rank_criterion_and_local_sharpness (N := 4) (by decide)).2.2.2.2.1 0
    (realizedTable squareConfig)
    ⟨realizedTable_valid squareConfig_noThreeCollinear,
     realizedTable_satisfiesT squareConfig_noThreeCollinear,
     hasFan_of_branchCode4 (realizedTable_valid squareConfig_noThreeCollinear)
       squareConfig_branchCode 0⟩).mp ⟨squareConfig, squareConfig_noThreeCollinear, rfl⟩

theorem test_logSineDiffVec_range_neg : ¬ ∃ x, lengthDiffMap 4 x = logSineDiffVec witnessTablePi6 := by
  rintro ⟨x, hx⟩
  have h0 := inner_hubRow_lengthDiffMap (quad0123, (2 : Fin 4)) x
  rw [hx, inner_hubRow_logSineDiffVec] at h0
  exact (witnessTablePi6_hubs quad0123).2.2.1 h0

theorem test_hubTuple_0 : hubTuple (quad0123, (0 : Fin 4)) = (0, 1, 2, 3) := rfl
theorem test_hubTuple_1 : hubTuple (quad0123, (1 : Fin 4)) = (1, 0, 2, 3) := rfl
theorem test_yCoeff_0 : yCoeff (0 : Fin 4) 1 2 (⟨(0, 1, 2), by decide⟩, 0) = 0 := by unfold yCoeff; norm_num
theorem test_yCoeff_1 : yCoeff (0 : Fin 4) 1 2 (⟨(0, 1, 2), by decide⟩, 1) = 1 := by unfold yCoeff; norm_num
theorem test_hubRow_0 : hubRow (quad0123, (0 : Fin 4)) (⟨(0, 1, 2), by decide⟩, 1) = 1 := by
  unfold hubRow hubTuple quad0123 yCoeff; norm_num

theorem test_testRank_empty : testRank (∅ : Finset (HubSpec 4)) = 0 := by simp [testRank]
theorem test_testRank_basis : testRank (explicitBasisHubs (0 : Fin 4) 1) = 3 := by
  have hspec := explicitBasisHubs_spec (N := 4) (by decide) 0 1 (by decide)
  unfold testRank
  rw [hspec.2.2.1, hspec.2.2.2.2]; decide

theorem test_PassesHubSpec_pos : PassesHubSpec witnessTablePi6 (quad0123, 0) := (witnessTablePi6_hubs quad0123).1
theorem test_PassesHubSpec_neg : ¬ PassesHubSpec witnessTablePi6 (quad0123, 2) := (witnessTablePi6_hubs quad0123).2.2.1

theorem test_explicitBasisHubs_card : (explicitBasisHubs (0 : Fin 4) 1).card = 3 := by decide
theorem test_IsValidQuadOrdering_pos : IsValidQuadOrdering (fun q : QuadIdx 4 => hubTuple (q, 0)) := by
  intro q; rw [quadIdx4_eq q]; refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
theorem test_IsValidQuadOrdering_neg : ¬ IsValidQuadOrdering (fun _ : QuadIdx 4 => ((0 : Fin 4), 0, 1, 2)) := by
  intro h; exact (h quad0123).1 rfl

theorem test_card_WEdge_4 : Fintype.card (WEdge (0 : Fin 4)) = 3 := by rw [card_wEdge]; decide
theorem test_card_WTri_4 : Fintype.card (WTri (0 : Fin 4)) = 1 := by rw [card_wTri]; decide
theorem test_cycleSpaceW_pos : triBoundaryW (0 : Fin 4) ⟨(1, 2, 3), by decide⟩ ∈ cycleSpaceW (0 : Fin 4) :=
  triBoundaryW_mem_cycleSpaceW 0 _
theorem test_cycleSpaceW_neg : (fun _ : WEdge (0 : Fin 4) => (1 : ℝ)) ∉ cycleSpaceW (0 : Fin 4) := by
  intro h
  rw [cycleSpaceW, LinearMap.mem_ker] at h
  have hv := congrFun h ⟨1, by decide⟩
  dsimp only [incMapW, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hv
  have hsum : ∑ e : WEdge (0 : Fin 4),
      (if e.1.2 = (1 : Fin 4) then (1 : ℝ) else if e.1.1 = 1 then -1 else 0) * 1 = -2 := by
    have h3 : (Finset.univ : Finset (WEdge (0 : Fin 4))) =
        {⟨(1, 2), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(2, 3), by decide⟩} := by decide
    rw [h3]; norm_num
  rw [hsum] at hv; norm_num at hv

theorem test_HasFan_pos : HasFan witnessTablePi6 0 := witnessTablePi6_allFans 0
theorem test_HasFan_neg : ¬ HasFan (fun _ : AngleTriple 4 => Real.pi / 4) 0 := by
  rintro ⟨u, hun, hdot⟩
  have hval : IsValidAngleData (fun _ : AngleTriple 4 => Real.pi / 4) := fun _ =>
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  obtain ⟨ci, hci⟩ := (hasFan_four_iff_exists_code_row hval 0).mp ⟨u, hun, hdot⟩
  fin_cases ci <;> simp [Fin.sum_univ_four, offDiagAngle4, angleAt] at hci <;> linarith [Real.pi_pos]

theorem test_SingleFanAssumptions_pos : SingleFanAssumptions (0 : Fin 4) (realizedTable squareConfig) :=
  ⟨realizedTable_valid squareConfig_noThreeCollinear,
   realizedTable_satisfiesT squareConfig_noThreeCollinear,
   hasFan_of_branchCode4 (realizedTable_valid squareConfig_noThreeCollinear) squareConfig_branchCode 0⟩
theorem test_SingleFanAssumptions_neg : ¬ SingleFanAssumptions (0 : Fin 4) (0 : AngleData 4) := by
  rintro ⟨hval, _, _⟩
  have := (hval ⟨(0, 1, 2), by decide, by decide, by decide⟩).1
  simp at this

theorem test_FixedFanOpenDomain_pos : toFixedFanCoord (0 : Fin 4) (realizedTable squareConfig) ∈
    FixedFanOpenDomain (0 : Fin 4) (realizedTable squareConfig) :=
  (toFixedFanCoord_spec 0 (realizedTable_valid squareConfig_noThreeCollinear)
    (realizedTable_satisfiesT squareConfig_noThreeCollinear)).1
theorem test_FixedFanOpenDomain_neg : (0 : FixedFanCoord (0 : Fin 4) → ℝ) ∉
    FixedFanOpenDomain (0 : Fin 4) (realizedTable squareConfig) := by
  intro h
  have := (h.1 ⟨(1, 2), by decide⟩).1
  simp at this
theorem test_fixedFanTable_inv : fixedFanTable (0 : Fin 4) (realizedTable squareConfig)
    (toFixedFanCoord (0 : Fin 4) (realizedTable squareConfig)) = realizedTable squareConfig :=
  (toFixedFanCoord_spec 0 (realizedTable_valid squareConfig_noThreeCollinear)
    (realizedTable_satisfiesT squareConfig_noThreeCollinear)).2

/-! ### 5. Four-Point Branch Codes, Circular Orders, and Semicircular Middle Comparison -/

theorem test_SatisfiesBranchCode4_pos : SatisfiesBranchCode4 ![2, 0, 3, 1] witnessTablePi6 := witnessTablePi6_branchCode
theorem test_SatisfiesBranchCode4_neg : ¬ SatisfiesBranchCode4 ![2, 3, 0, 1] witnessTablePi6 := by
  intro h
  have heq := branchCode4_unique witnessTablePi6_valid h witnessTablePi6_branchCode
  have h1 := congrFun heq 1
  norm_num at h1

theorem test_IsFeasibleCode4_pos : IsFeasibleCode4 ![2, 3, 0, 1] :=
  (mem_feasibleCodes4_iff _).mp (feasibleCodes4_cards.2.1 (by decide))
theorem test_IsFeasibleCode4_neg : ¬ IsFeasibleCode4 ![0, 0, 1, 1] := by
  rw [← mem_feasibleCodes4_iff]; decide

theorem test_branchCodeRank4_ref : branchCodeRank4 ![2, 3, 0, 1] = 7 := branchCodeRank4_ref (by decide)
theorem test_branchCodeRank4_nonref : branchCodeRank4 ![1, 2, 0, 0] = 8 := branchCodeRank4_nonref (by decide)
theorem test_ReferenceCodes4_pos : (![2, 3, 0, 1] : BranchCode4) ∈ ReferenceCodes4 := by decide
theorem test_ReferenceCodes4_neg : (![2, 0, 3, 1] : BranchCode4) ∉ ReferenceCodes4 := by decide

theorem test_IsCCWTripleAt_pos : IsCCWTripleAt squareConfig 0 1 2 3 := by
  norm_num [IsCCWTripleAt, chirotope, squareConfig, det2, sub2]
theorem test_IsCCWTripleAt_neg : ¬ IsCCWTripleAt squareConfig 0 1 3 2 := by
  norm_num [IsCCWTripleAt, chirotope, squareConfig, det2, sub2]

theorem test_SameCircularOrders_pos : SameCircularOrders twinConfig1 twinConfig2 := twinConfigs_sameCircularOrders
theorem test_SameCircularOrders_neg : ¬ SameCircularOrders squareConfig twinConfig1 := by
  intro h
  have h0 := (h 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  norm_num [IsCCWTripleAt, chirotope, squareConfig, twinConfig1, det2, sub2] at h0

theorem test_IsConvexCycle4_pos : IsConvexCycle4 squareConfig 0 1 2 3 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [squareConfig, det2, sub2]
theorem test_IsConvexCycle4_neg : ¬ IsConvexCycle4 squareConfig 0 2 1 3 := by
  rintro ⟨_, _, _, _, _, _, h1, _, _, _⟩
  norm_num [squareConfig, det2, sub2] at h1

theorem test_IsConvexQuad4_pos : IsConvexQuad4 squareConfig :=
  ⟨0, 1, 2, 3, by refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [squareConfig, det2, sub2]⟩
theorem test_IsConvexQuad4_neg : ¬ IsConvexQuad4 twinConfig1 := by
  rw [isConvexQuad4_iff_chiSign4_sum_zero twinConfig1_noThreeCollinear]
  norm_num [chiSign4, chirotope, twinConfig1, det2, sub2]

theorem test_IsExtremeVertex_pos : IsExtremeVertex squareConfig 0 :=
  ⟨(1, 1), fun y hy => by fin_cases y <;> simp_all [squareConfig, dot2, sub2]⟩
theorem test_IsExtremeVertex_neg : ¬ IsExtremeVertex twinConfig1 3 := by
  rintro ⟨ξ, hξ⟩
  have h0 := hξ 0 (by decide)
  have h1 := hξ 1 (by decide)
  have h2 := hξ 2 (by decide)
  norm_num [twinConfig1, dot2, sub2] at h0 h1 h2
  linarith

theorem test_IsHullSector_pos : IsHullSector squareConfig 0 1 3 := by
  refine ⟨by decide, by decide, by decide, by norm_num [squareConfig, det2, sub2], ?_⟩
  intro y hy0 hy1 hy3
  fin_cases y <;> simp_all [squareConfig, det2, sub2]
theorem test_IsHullSector_neg : ¬ IsHullSector squareConfig 0 3 1 := by
  rintro ⟨_, _, _, h, _⟩
  norm_num [squareConfig, det2, sub2] at h

theorem test_lowerBoundM_pos : lowerBoundM witnessTablePi6 0 1 2 3 = Real.pi / 6 := by
  unfold lowerBoundM
  simp only [angleAt, witnessTablePi6, Fin.isValue, ne_eq, not_false_eq_true,
    Fin.reduceEq, Fin.reduceLT, and_self, ↓reduceDIte, Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 4) : ℕ) = 3 from rfl]
  have : 2 * (Real.pi / 6) - 1 * (Real.pi / 6) = Real.pi / 6 := by ring
  rw [this, abs_of_pos (by linarith [Real.pi_pos])]

theorem test_upperBoundM_pos : upperBoundM witnessTablePi6 0 1 2 3 = 3 * (Real.pi / 6) := by
  unfold upperBoundM
  simp only [angleAt, witnessTablePi6, Fin.isValue, ne_eq, not_false_eq_true,
    Fin.reduceEq, Fin.reduceLT, and_self, ↓reduceDIte, Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 4) : ℕ) = 3 from rfl]
  rw [min_eq_left] <;> linarith [Real.pi_pos]

theorem test_SatisfiesM_pos : SatisfiesM (realizedTable squareConfig) 0 1 2 3 := by
  have h4 : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := fun x => by fin_cases x <;> simp
  have h3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x => by fin_cases x <;> simp
  have hord : IsSemicircleFanOrder (realizedTable squareConfig) 0
      (Equiv.ofBijective (fun i : Fin 3 => ⟨i.succ, Fin.succ_ne_zero i⟩) (by decide)) := by
    refine ⟨fun i => unit2 (sub2 (squareConfig i.1) (squareConfig 0)),
      fun i => normSq2_unit2 (by
        rcases i with ⟨x, hx⟩
        rcases h4 x with rfl | rfl | rfl | rfl
        · exact absurd rfl hx
        · norm_num [squareConfig, sub2]
        · norm_num [squareConfig, sub2]
        · norm_num [squareConfig, sub2]),
      fun i j hij => by
        rw [dot2_unit2, angleAt_realizedTable squareConfig i.2.symm j.2.symm (fun h => hij (Subtype.ext h)),
            cos_realizedAngle (squareConfig_noThreeCollinear 0 i.1 j.1 i.2.symm j.2.symm (fun h => hij (Subtype.ext h)))],
      fun a b hab => by
        dsimp only [Equiv.ofBijective_apply]
        rcases h3 a with rfl | rfl | rfl <;> rcases h3 b with rfl | rfl | rfl <;>
          first
          | exact absurd hab (by decide)
          | (rw [det2_unit2]; apply div_pos
             · norm_num [squareConfig, det2, sub2]
             · apply mul_pos <;> exact norm2_pos_of_ne_zero (by norm_num [squareConfig, sub2]))⟩
  have h1 := ((theorem4_part2_middle_comparison_and_spanning_trees (N := 4) (by decide)).1
    (realizedTable squareConfig) 0 _
    ⟨realizedTable_valid squareConfig_noThreeCollinear,
     realizedTable_satisfiesT squareConfig_noThreeCollinear,
     hasFan_of_branchCode4 (realizedTable_valid squareConfig_noThreeCollinear) squareConfig_branchCode 0⟩
    hord 1 (by decide)).mp ⟨squareConfig, squareConfig_noThreeCollinear, rfl⟩
  exact h1.2 0 1 2 (by decide) (by decide)

theorem test_SatisfiesM_neg : ¬ SatisfiesM witnessTablePi6 0 1 2 3 := by
  rintro ⟨_, _, hM⟩
  unfold upperBoundM at hM
  simp only [angleAt, witnessTablePi6, Fin.isValue, ne_eq, not_false_eq_true,
    Fin.reduceEq, Fin.reduceLT, and_self, ↓reduceDIte, Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 4) : ℕ) = 3 from rfl] at hM
  rw [min_eq_left (by linarith [Real.pi_pos])] at hM
  linarith [Real.pi_pos]

theorem test_IsConnectedCrossGraph_pos : IsConnectedCrossGraph (1 : Fin 3) {(0, 2)} := by
  refine ⟨fun e he => by simp at he; rw [he]; decide, fun x y => ?_⟩
  have h3 : ∀ z : Fin 3, z = 0 ∨ z = 1 ∨ z = 2 := fun z => by fin_cases z <;> simp
  rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
  rcases h3 x with rfl | rfl | rfl <;> rcases h3 y with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hx
    | exact absurd rfl hy
    | exact Relation.ReflTransGen.refl
    | exact Relation.ReflTransGen.single (Or.inl (Finset.mem_singleton.mpr rfl))
    | exact Relation.ReflTransGen.single (Or.inr (Finset.mem_singleton.mpr rfl))

theorem test_IsConnectedCrossGraph_neg : ¬ IsConnectedCrossGraph (1 : Fin 3) ∅ := by
  rintro ⟨_, hconn⟩
  have h := hconn ⟨0, by decide⟩ ⟨2, by decide⟩
  cases h with
  | tail _ hstep => simp at hstep

/-! ### 6. Concrete Instantiation Checks (`C1`–`C10`) -/

/-- Concrete instantiation check for **C1** (`theorem1_part1_reference_conjecture`): instantiated at `N = 4`,
`squareConfig`, `r = 0`, canonical hub ordering, and `realizedTable squareConfig`. -/
theorem inst_C1 :
    ∃ (p : Fin 4 → ℝ × ℝ), Realizes p (realizedTable squareConfig) ∧
      chirotope p = chirotope squareConfig := by
  have h := (theorem1_part1_reference_conjecture (N := 4) (by decide)).1
    squareConfig squareConfig_noThreeCollinear 0
    (fun q => hubTuple (q, 0))
    (fun q => by rw [quadIdx4_eq q]; exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩)
    (realizedTable squareConfig) (realizedTable_valid squareConfig_noThreeCollinear)
  exact h.mp (h.mpr ⟨squareConfig, ⟨squareConfig_noThreeCollinear, rfl⟩, rfl⟩)

/-- Concrete instantiation check for **C2** (`theorem1_part2_pivot_cycle_span`): instantiated at `N = 4`,
`o = 0`, `s = 1`, verifying the star basis `Jstar` spans `cycleSpaceW 0` with card `1`. -/
theorem inst_C2 :
    (Finset.univ.filter (fun t : WTri (0 : Fin 4) =>
      t.1.1 = 1 ∨ t.1.2.1 = 1 ∨ t.1.2.2 = 1)).card = 1 ∧
    Submodule.span ℝ (triBoundaryW (0 : Fin 4) ''
      ((Finset.univ.filter (fun t : WTri (0 : Fin 4) =>
        t.1.1 = 1 ∨ t.1.2.1 = 1 ∨ t.1.2.2 = 1) : Finset (WTri (0 : Fin 4))) : Set (WTri (0 : Fin 4)))) =
      cycleSpaceW (0 : Fin 4) := by
  simpa using (theorem1_part2_pivot_cycle_span (N := 4) (by decide)).2.2 0 1 (by decide)

/-- Concrete instantiation check for **C3** (`theorem1_part3_rank_and_affine_hull`): instantiated at `N = 4`,
`squareConfig`, `r = 0`, verifying `M = 12` and `L = 7`. -/
theorem inst_C3 :
    Fintype.card (AngleTriple 4) = 12 ∧
    Fintype.card (AngleTriple 4) - Module.finrank ℝ (LinearHomSpace (chirotope squareConfig) 0) = 7 := by
  have h := theorem1_part3_rank_and_affine_hull (N := 4) (by decide) squareConfig squareConfig_noThreeCollinear 0
  exact ⟨by simpa using h.1, by simpa using h.2.1⟩

/-- Concrete instantiation check for **C4** (`theorem1_part4_clockwise_ambiguity`): verifies `twinConfig1`
and `twinConfig2` share circular orders while separating `(S)` and producing the `π/6` false positive. -/
theorem inst_C4 :
    SameCircularOrders twinConfig1 twinConfig2 ∧ ¬ IsRealizable witnessTablePi6 :=
  ⟨theorem1_part4_clockwise_ambiguity.2.2.1, theorem1_part4_clockwise_ambiguity.2.2.2.2.2.2.2.2.2.2⟩

/-- Concrete instantiation check for **C5** (`theorem2_rank_criterion_and_local_sharpness`): instantiated at
`N = 4`, `o = 0`, `s = 1`, verifying `R = 3` and explicit basis size `3`. -/
theorem inst_C5 :
    (explicitBasisHubs (0 : Fin 4) 1).card = 3 ∧
    Module.finrank ℝ (LinearMap.ker (lengthDiffMap 4)) = 1 := by
  have h := theorem2_rank_criterion_and_local_sharpness (N := 4) (by decide)
  exact ⟨by rw [(h.2.2.2.1 0 1 (by decide)).1]; decide, h.2.1⟩

/-- Concrete instantiation check for **C6** (`theorem3_uniform_hub_budgets`): instantiated at `N = 4`, `k = 3`,
verifying attainment of rank `3` and existence of a deficient `2`-hub choice. -/
theorem inst_C6 :
    (∃ Q : Finset (HubSpec 4), testRank Q = 3) ∧
    (∃ Q : Finset (HubSpec 4),
      (∀ q : QuadIdx 4, (Q.filter (fun h => h.1 = q)).card = 2) ∧ testRank Q < 3) := by
  have h := theorem3_uniform_hub_budgets (N := 4) (by decide)
  obtain ⟨Q3, _, hQ3⟩ := (h.1 3 (by decide) (by decide)).2
  exact ⟨⟨Q3, by rw [hQ3]; decide⟩, h.2.2.2.2.2⟩

/-- Concrete instantiation check for **C7** (`theorem3_four_point_branches_and_local_radius`): verifies the
existence of the `37`-code feasible set containing `ReferenceCodes4`, the `π/6` witness code `3142`, and
that the realized table of `squareConfig` does not satisfy this non-reference code. -/
theorem inst_C7 :
    (∃ F : Finset BranchCode4, F.card = 37 ∧ ReferenceCodes4 ⊆ F) ∧
    SatisfiesBranchCode4 ![2, 0, 3, 1] witnessTablePi6 ∧
    ¬ SatisfiesBranchCode4 ![2, 0, 3, 1] (realizedTable squareConfig) := by
  obtain ⟨F, hF, hcard, hsub, _, _, hnon⟩ := theorem3_four_point_branches_and_local_radius.2.2.2.1
  have hcode := theorem3_four_point_branches_and_local_radius.2.2.2.2.2.2.2.1
  have hmem : (![2, 0, 3, 1] : BranchCode4) ∈ F :=
    (hF _).mpr ⟨witnessTablePi6, witnessTablePi6_valid, witnessTablePi6_satisfiesT, hcode⟩
  exact ⟨⟨F, hcard, hsub⟩, hcode,
    (hnon _ (Finset.mem_sdiff.mpr ⟨hmem, test_ReferenceCodes4_neg⟩)).2.2
      squareConfig squareConfig_noThreeCollinear⟩

/-- Concrete instantiation check for **C8** (`theorem4_part1_circular_orders`): verifies convexity
on `squareConfig` and `SameCircularOrders twinConfig1 twinConfig2`. -/
theorem inst_C8 :
    IsConvexCycle4 squareConfig 0 1 2 3 ∧
    SameCircularOrders twinConfig1 twinConfig2 :=
  ⟨(theorem4_part1_circular_orders.1 squareConfig squareConfig
      squareConfig_noThreeCollinear squareConfig_noThreeCollinear
      (fun _ _ _ _ _ _ _ _ _ _ => Iff.rfl)).2 0 1 2 3
      ⟨by decide, by decide, by decide, by decide, by decide, by decide,
       by norm_num [squareConfig, det2, sub2], by norm_num [squareConfig, det2, sub2],
       by norm_num [squareConfig, det2, sub2], by norm_num [squareConfig, det2, sub2]⟩,
   theorem4_part1_circular_orders.2.2.2.1.1⟩

/-- Concrete instantiation check for **C9** (`theorem4_part2_middle_comparison_and_spanning_trees`):
instantiated at `N = 4` on `squareConfig`, producing an extreme semicircular vertex and explicit
`N - 3 = 1` spanning tree. -/
theorem inst_C9 :
    (∃ (v : Fin 4) (ord : Fin 3 ≃ {i : Fin 4 // i ≠ v}),
      IsExtremeVertex squareConfig v ∧ IsSemicircleFanOrder (realizedTable squareConfig) v ord) ∧
    (∃ T : Finset (Fin 3 × Fin 3), IsConnectedCrossGraph (1 : Fin 3) T ∧ T.card = 1) := by
  have h := theorem4_part2_middle_comparison_and_spanning_trees (N := 4) (by decide)
  exact ⟨h.2.1 squareConfig squareConfig_noThreeCollinear, h.2.2.2.1 1 (by decide) (by decide)⟩

/-- Concrete instantiation check for **C10** (`single_point_equations_iff_adjacent_sums`):
instantiated at `N = 4` on `squareConfig`. Listings of the rays exist at every vertex, and for all of
them the realized table has the adjacent-angle sums. -/
theorem inst_C10 :
    (∀ i : Fin 4, ∃ ray : ℕ → Fin 4, IsRayCycle squareConfig i ray) ∧
    ∀ ray : Fin 4 → ℕ → Fin 4, (∀ i, IsRayCycle squareConfig i (ray i)) →
      ∀ i, SatisfiesAdjacentSums squareConfig (realizedTable squareConfig) i (ray i) := by
  have h := single_point_equations_iff_adjacent_sums (N := 4) (by decide) squareConfig
    squareConfig_noThreeCollinear
  exact ⟨h.1, fun ray hr => (h.2 ray hr _).mpr
    (realizedTable_satisfiesS squareConfig_noThreeCollinear)⟩

/-! ### 7. Hypothesis-Satisfiability Witnesses (`C1`, `C2`, `C3`, `C5`, `C6`, `C9`, `C10`)

`C4` (`theorem1_part4_clockwise_ambiguity`), `C7` (`theorem3_four_point_branches_and_local_radius`),
and `C8` (`theorem4_part1_circular_orders`) have zero outer hypothesis binders (`witness_coverage`
is `inapplicable`; concrete instantiations are checked by `inst_C4`, `inst_C7`, `inst_C8` above).
The seven theorems below bind the outer hypothesis binders of `C1`, `C2`, `C3`, `C5`, `C6`, `C9`,
`C10`.
-/

/-- Hypothesis-satisfiability witness for **C1** (`theorem1_part1_reference_conjecture`). -/
theorem hyp_theorem1_part1_reference_conjecture :
    ∃ (N : ℕ) (_ : 3 ≤ N), True :=
  ⟨4, by decide, trivial⟩

/-- Hypothesis-satisfiability witness for **C2** (`theorem1_part2_pivot_cycle_span`). -/
theorem hyp_theorem1_part2_pivot_cycle_span :
    ∃ (N : ℕ) (_ : 3 ≤ N), True :=
  ⟨4, by decide, trivial⟩

/-- Hypothesis-satisfiability witness for **C3** (`theorem1_part3_rank_and_affine_hull`). -/
theorem hyp_theorem1_part3_rank_and_affine_hull :
    ∃ (N : ℕ) (_ : 3 ≤ N) (p_ref : Fin N → ℝ × ℝ)
      (_ : NoThreeCollinear p_ref) (_r : Fin N), True :=
  ⟨4, by decide, squareConfig, squareConfig_noThreeCollinear, 0, trivial⟩

/-- Hypothesis-satisfiability witness for **C5** (`theorem2_rank_criterion_and_local_sharpness`). -/
theorem hyp_theorem2_rank_criterion_and_local_sharpness :
    ∃ (N : ℕ) (_ : 3 ≤ N), True :=
  ⟨4, by decide, trivial⟩

/-- Hypothesis-satisfiability witness for **C6** (`theorem3_uniform_hub_budgets`). -/
theorem hyp_theorem3_uniform_hub_budgets :
    ∃ (N : ℕ) (_ : 4 ≤ N), True :=
  ⟨4, by decide, trivial⟩

/-- Hypothesis-satisfiability witness for **C9** (`theorem4_part2_middle_comparison_and_spanning_trees`). -/
theorem hyp_theorem4_part2_middle_comparison_and_spanning_trees :
    ∃ (N : ℕ) (_ : 3 ≤ N), True :=
  ⟨4, by decide, trivial⟩

/-- Hypothesis-satisfiability witness for **C10** (`single_point_equations_iff_adjacent_sums`). -/
theorem hyp_single_point_equations_iff_adjacent_sums :
    ∃ (N : ℕ) (_ : 3 ≤ N) (p_ref : Fin N → ℝ × ℝ)
      (_ : NoThreeCollinear p_ref), True :=
  ⟨4, by decide, squareConfig, squareConfig_noThreeCollinear, trivial⟩

/-! ### 8. Additional Affirmative and Negative Definition Tests -/

theorem test_normSq2_neg : normSq2 (3, 4) ≠ 0 := by norm_num [normSq2]
theorem test_dot2_neg : dot2 (2, 3) (4, -1) ≠ 0 := by norm_num [dot2]
theorem test_det2_ne_zero : det2 (1, 0) (0, 1) ≠ 0 := by norm_num [det2]

theorem test_angleAt_neg : angleAt (realizedTable tri3) 0 1 2 ≠ 0 := by
  rw [test_angleAt_pos]; linarith [Real.pi_pos]

theorem test_incMapW_pos : incMapW (0 : Fin 4) 0 = 0 := map_zero _

theorem test_incMapW_neg : incMapW (0 : Fin 4) (fun _ => 1) ≠ 0 := by
  intro h
  exact test_cycleSpaceW_neg (by rw [cycleSpaceW, LinearMap.mem_ker]; exact h)

theorem test_triBoundaryW_neg :
    triBoundaryW (0 : Fin 4) ⟨(1, 2, 3), by decide⟩ ≠ 0 := by
  intro h
  have h1 := congrFun h ⟨(1, 2), by decide⟩
  norm_num [triBoundaryW] at h1

theorem test_sineLogY_neg : sineLogY witnessTablePi6 0 1 2 ≠ 0 := by
  rw [test_sineLogY_pos, Real.log_one, sub_zero]
  have hsq : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpos : 0 < Real.sqrt 3 / 2 :=
    div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)
  have hlt1 : Real.sqrt 3 / 2 < 1 := (div_lt_one (by norm_num)).mpr hsq
  exact ne_of_lt (Real.log_neg hpos hlt1)

theorem test_offDiagAngle4_pos : offDiagAngle4 (0 : AngleData 4) 0 1 = 0 := by
  simp [offDiagAngle4, angleAt_zero]

theorem test_offDiagAngle4_neg : offDiagAngle4 witnessTablePi6 0 1 ≠ 0 :=
  ne_of_gt (offDiagAngle4_bounds witnessTablePi6_valid (by decide)).1

theorem test_fixedFanTable_neg :
    fixedFanTable (0 : Fin 4) (realizedTable squareConfig)
      (toFixedFanCoord 0 (realizedTable squareConfig)) ≠ 0 := by
  rw [test_fixedFanTable_inv]
  intro h
  have h0 := congrFun h ⟨(0, 1, 2), by decide, by decide, by decide⟩
  have hp := (realizedTable_valid squareConfig_noThreeCollinear
    ⟨(0, 1, 2), by decide, by decide, by decide⟩).1
  simp only [Pi.zero_apply] at h0
  linarith

theorem test_toFixedFanCoord_neg :
    toFixedFanCoord (0 : Fin 4) (realizedTable squareConfig) ≠ 0 := by
  intro h
  exact test_FixedFanOpenDomain_neg (h ▸ test_FixedFanOpenDomain_pos)

theorem test_testRank_neg : testRank (explicitBasisHubs (0 : Fin 4) 1) ≠ 0 := by
  rw [test_testRank_basis]; decide

theorem test_hubRow_neg :
    hubRow (quad0123, (0 : Fin 4)) (⟨(0, 1, 2), by decide⟩, 1) ≠ 0 := by
  rw [test_hubRow_0]; norm_num

theorem test_yCoeff_neg :
    yCoeff (0 : Fin 4) 1 2 (⟨(0, 1, 2), by decide⟩, 1) ≠ 0 := by
  rw [test_yCoeff_1]; norm_num

theorem test_hubTuple_neg :
    hubTuple (quad0123, (0 : Fin 4)) ≠ (1, 0, 2, 3) := by decide

theorem test_explicitBasisHubs_neg :
    explicitBasisHubs (0 : Fin 4) 1 ≠ ∅ := by
  intro h
  have hc := test_explicitBasisHubs_card
  rw [h] at hc
  simp at hc

theorem test_branchCodeRank4_neg : branchCodeRank4 ![2, 3, 0, 1] ≠ 8 := by
  rw [test_branchCodeRank4_ref]; decide

theorem test_BranchCodeHomSpace4_pos :
    (0 : AngleData 4) ∈ BranchCodeHomSpace4 ![2, 3, 0, 1] :=
  Submodule.zero_mem _

theorem test_BranchCodeHomSpace4_neg :
    (fun _ : AngleTriple 4 => (1 : ℝ)) ∉ BranchCodeHomSpace4 ![2, 3, 0, 1] := by
  intro h
  have h2 := h.2 0 1 2 (by decide) (by decide) (by decide)
  simp [angleAt] at h2
  norm_num at h2

theorem test_upperBoundM_neg : upperBoundM witnessTablePi6 0 1 2 3 ≠ 0 := by
  rw [test_upperBoundM_pos]; linarith [Real.pi_pos]

theorem test_lowerBoundM_neg : lowerBoundM witnessTablePi6 0 1 2 3 ≠ 0 := by
  rw [test_lowerBoundM_pos]; linarith [Real.pi_pos]

theorem test_IsSemicircleFanOrder_neg :
    ¬ IsSemicircleFanOrder (0 : AngleData 4) 0
      (Equiv.ofBijective (fun i : Fin 3 => ⟨i.succ, Fin.succ_ne_zero i⟩) (by decide)) := by
  rintro ⟨u, hu, hdot, hdet⟩
  have h01 := hdot ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
  have hd01 := hdet 0 1 (by decide)
  change 0 < det2 (u ⟨1, by decide⟩) (u ⟨2, by decide⟩) at hd01
  rw [angleAt_zero, Real.cos_zero] at h01
  have hlag := lagrange_identity_2d (u ⟨1, by decide⟩) (u ⟨2, by decide⟩)
  rw [h01, hu ⟨1, by decide⟩, hu ⟨2, by decide⟩] at hlag
  nlinarith

/-! ### 9. Adjacent-Angle Sums along the Cyclic Order of the Reference Rays

`squareConfig` at vertex `0` has a gap above `π`; `twinConfig1` at its interior vertex `3` and
`starFive` at its center `4` have none. -/

/-- Periodic listing `a, b, c, a, b, c, …`. -/
def cyc3 (a b c : Fin 4) (t : ℕ) : Fin 4 :=
  if t % 3 = 0 then a else if t % 3 = 1 then b else c

private lemma ccwTurn_lt_pi_of_det {N : ℕ} {p : Fin N → ℝ × ℝ} {i j k : Fin N}
    (h : 0 < det2 (sub2 (p j) (p i)) (sub2 (p k) (p i))) : ccwTurn p i j k < Real.pi := by
  unfold ccwTurn
  rw [if_pos h]
  exact (realizedAngle_pos_and_lt_pi h.ne').2

private lemma pi_lt_ccwTurn_of_det {N : ℕ} {p : Fin N → ℝ × ℝ} {i j k : Fin N}
    (h : det2 (sub2 (p j) (p i)) (sub2 (p k) (p i)) < 0) : Real.pi < ccwTurn p i j k := by
  unfold ccwTurn
  rw [if_neg (not_lt.mpr h.le)]
  linarith [(realizedAngle_pos_and_lt_pi h.ne).2]

private lemma angleAt_const {N : ℕ} (x : ℝ) {i j k : Fin N} (h : i ≠ j ∧ i ≠ k ∧ j ≠ k) :
    angleAt (fun _ => x) i j k = x := by
  unfold angleAt
  rw [dif_pos h]
  split_ifs <;> rfl

private lemma isRayCycle_cyc3 {p : Fin 4 → ℝ × ℝ} (hp : NoThreeCollinear p) {i a b c : Fin 4}
    (hia : i ≠ a) (hib : i ≠ b) (hic : i ≠ c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcov : ∀ j, j ≠ i → j = a ∨ j = b ∨ j = c) (h : IsCCWTripleAt p i a b c) :
    IsRayCycle p i (cyc3 a b c) := by
  have h1 : IsCCWTripleAt p i b c a := by unfold IsCCWTripleAt at h ⊢; linarith
  have h2 : IsCCWTripleAt p i c a b := by unfold IsCCWTripleAt at h ⊢; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    unfold cyc3
    split_ifs
    exacts [hia.symm, hib.symm, hic.symm]
  · intro t
    have ht : (t + (4 - 1)) % 3 = t % 3 := by omega
    unfold cyc3
    rw [ht]
  · intro j hj
    rcases hcov j hj with rfl | rfl | rfl
    · exact ⟨0, by decide, by simp [cyc3]⟩
    · exact ⟨1, by decide, by simp [cyc3]⟩
    · exact ⟨2, by decide, by simp [cyc3]⟩
  · intro s t u hst htu hus
    obtain rfl : t = s + 1 := by omega
    obtain rfl : u = s + 1 + 1 := by omega
    have hs : s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 := by omega
    rcases hs with hs | hs | hs
    · have e1 : (s + 1) % 3 = 1 := by omega
      have e2 : (s + 1 + 1) % 3 = 2 := by omega
      simpa [cyc3, hs, e1, e2] using ccwTurn_lt_of_ccw hp hia hib hic hab hac hbc h
    · have e1 : (s + 1) % 3 = 2 := by omega
      have e2 : (s + 1 + 1) % 3 = 0 := by omega
      simpa [cyc3, hs, e1, e2] using
        ccwTurn_lt_of_ccw hp hib hic hia hbc hab.symm hac.symm h1
    · have e1 : (s + 1) % 3 = 0 := by omega
      have e2 : (s + 1 + 1) % 3 = 1 := by omega
      simpa [cyc3, hs, e1, e2] using
        ccwTurn_lt_of_ccw hp hic hia hib hac.symm hbc.symm hab h2

theorem test_ccwTurn_pos : ccwTurn tri3 0 1 2 = Real.pi / 2 := by
  unfold ccwTurn
  rw [if_pos (by norm_num [tri3, det2, sub2]), test_realizedAngle_pos]

theorem test_ccwTurn_neg : ccwTurn tri3 0 2 1 ≠ Real.pi / 2 := by
  rw [ccwTurn_swap tri3_noThreeCollinear (by decide) (by decide) (by decide), test_ccwTurn_pos]
  intro h
  linarith [Real.pi_pos]

theorem test_IsRayCycle_pos : IsRayCycle squareConfig 0 (cyc3 1 2 3) :=
  isRayCycle_cyc3 squareConfig_noThreeCollinear (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) test_IsCCWTripleAt_pos

theorem test_IsRayCycle_pos_interior : IsRayCycle twinConfig1 3 (cyc3 0 1 2) :=
  isRayCycle_cyc3 twinConfig1_noThreeCollinear (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by norm_num [IsCCWTripleAt, chirotope, twinConfig1, det2, sub2])

theorem test_IsRayCycle_neg : ¬ IsRayCycle squareConfig 0 (cyc3 1 3 2) := by
  intro h
  have h1 := h.2.2.2 0 1 2 (by decide) (by decide) (by decide)
  have h2 := ccwTurn_lt_of_ccw squareConfig_noThreeCollinear (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) test_IsCCWTripleAt_pos
  have h3 : ccwTurn squareConfig 0 1 3 < ccwTurn squareConfig 0 1 2 := by simpa [cyc3] using h1
  exact lt_asymm h2 h3

theorem test_arcSum_pos : arcSum (fun _ : AngleTriple 4 => 1) 0 (cyc3 1 2 3) 0 2 = 2 := by
  have h1 : angleAt (fun _ : AngleTriple 4 => 1) 0 1 2 = 1 := angleAt_const 1 (by decide)
  have h2 : angleAt (fun _ : AngleTriple 4 => 1) 0 2 3 = 1 := angleAt_const 1 (by decide)
  norm_num [arcSum, Finset.sum_range_succ, cyc3, h1, h2]

theorem test_arcSum_neg : arcSum (fun _ : AngleTriple 4 => 1) 0 (cyc3 1 2 3) 0 2 ≠ 3 := by
  rw [test_arcSum_pos]; norm_num

/-- `squareConfig` has a gap above `π` at vertex `0`, from the ray to `3` to the ray to `1`. -/
theorem test_gap_above_pi : Real.pi < ccwTurn squareConfig 0 (cyc3 1 2 3 2) (cyc3 1 2 3 3) := by
  have h : Real.pi < ccwTurn squareConfig 0 3 1 :=
    pi_lt_ccwTurn_of_det (by norm_num [squareConfig, det2, sub2])
  simpa [cyc3] using h

/-- `twinConfig1` has no gap above `π` at its interior vertex `3`. -/
theorem test_no_gap_above_pi :
    ∀ g, ¬ Real.pi < ccwTurn twinConfig1 3 (cyc3 0 1 2 g) (cyc3 0 1 2 (g + 1)) := by
  intro g
  have h01 : ccwTurn twinConfig1 3 0 1 < Real.pi :=
    ccwTurn_lt_pi_of_det (by norm_num [twinConfig1, det2, sub2])
  have h12 : ccwTurn twinConfig1 3 1 2 < Real.pi :=
    ccwTurn_lt_pi_of_det (by norm_num [twinConfig1, det2, sub2])
  have h20 : ccwTurn twinConfig1 3 2 0 < Real.pi :=
    ccwTurn_lt_pi_of_det (by norm_num [twinConfig1, det2, sub2])
  have hg : g % 3 = 0 ∨ g % 3 = 1 ∨ g % 3 = 2 := by omega
  rcases hg with hg | hg | hg
  · have e : (g + 1) % 3 = 1 := by omega
    simpa [cyc3, hg, e] using h01.le
  · have e : (g + 1) % 3 = 2 := by omega
    simpa [cyc3, hg, e] using h12.le
  · have e : (g + 1) % 3 = 0 := by omega
    simpa [cyc3, hg, e] using h20.le

/-- A vertex with a gap above `π`: the realized table has the adjacent sums. -/
theorem test_SatisfiesAdjacentSums_pos :
    SatisfiesAdjacentSums squareConfig (realizedTable squareConfig) 0 (cyc3 1 2 3) :=
  (adjacentSums_iff_signedRows (by decide) squareConfig_noThreeCollinear _
    test_IsRayCycle_pos).mpr (realizedTable_satisfiesS squareConfig_noThreeCollinear 0)

/-- A vertex with no gap above `π`: the realized table has the adjacent sums. -/
theorem test_SatisfiesAdjacentSums_pos_interior :
    SatisfiesAdjacentSums twinConfig1 (realizedTable twinConfig1) 3 (cyc3 0 1 2) :=
  (adjacentSums_iff_signedRows (by decide) twinConfig1_noThreeCollinear _
    test_IsRayCycle_pos_interior).mpr (realizedTable_satisfiesS twinConfig1_noThreeCollinear 3)

/-- With a gap above `π`, a table whose nonconsecutive angle is not the sum of the two
consecutive ones fails. -/
theorem test_SatisfiesAdjacentSums_neg :
    ¬ SatisfiesAdjacentSums squareConfig (fun _ => Real.pi / 4) 0 (cyc3 1 2 3) := by
  intro h
  have h1 := h.1 2 test_gap_above_pi 3 5 (by decide) (by decide) (by decide)
  have h13 : angleAt (fun _ : AngleTriple 4 => Real.pi / 4) 0 1 3 = Real.pi / 4 :=
    angleAt_const _ (by decide)
  have h12 : angleAt (fun _ : AngleTriple 4 => Real.pi / 4) 0 1 2 = Real.pi / 4 :=
    angleAt_const _ (by decide)
  have h23 : angleAt (fun _ : AngleTriple 4 => Real.pi / 4) 0 2 3 = Real.pi / 4 :=
    angleAt_const _ (by decide)
  simp [arcSum, Finset.sum_range_succ, cyc3, h13, h12, h23] at h1

/-- With no gap above `π`, a table whose consecutive angles do not sum to `2π` fails. -/
theorem test_SatisfiesAdjacentSums_neg_interior :
    ¬ SatisfiesAdjacentSums twinConfig1 (fun _ => Real.pi / 4) 3 (cyc3 0 1 2) := by
  intro h
  have h1 := (h.2 test_no_gap_above_pi).1
  have h01 : angleAt (fun _ : AngleTriple 4 => Real.pi / 4) 3 0 1 = Real.pi / 4 :=
    angleAt_const _ (by decide)
  have h12 : angleAt (fun _ : AngleTriple 4 => Real.pi / 4) 3 1 2 = Real.pi / 4 :=
    angleAt_const _ (by decide)
  have h20 : angleAt (fun _ : AngleTriple 4 => Real.pi / 4) 3 2 0 = Real.pi / 4 :=
    angleAt_const _ (by decide)
  simp [arcSum, Finset.sum_range_succ, cyc3, h01, h12, h20] at h1
  linarith [Real.pi_pos]

/-- Four rays from the center `4` with no gap above `π`. -/
def starFive : Fin 5 → ℝ × ℝ := ![(3, 1), (-1, 3), (-3, 0), (2, -3), (0, 0)]

/-- Periodic listing `0, 1, 2, 3, 0, 1, …` of the rays at vertex `4` of `starFive`. -/
def cyc4 (t : ℕ) : Fin 5 :=
  if t % 4 = 0 then 0 else if t % 4 = 1 then 1 else if t % 4 = 2 then 2 else 3

private lemma angleAt_five {j k : Fin 5} (h : (4 : Fin 5) ≠ j ∧ (4 : Fin 5) ≠ k ∧ j ≠ k) :
    angleAt (fun _ : AngleTriple 5 => Real.pi / 2) 4 j k = Real.pi / 2 :=
  angleAt_const _ h

/-- The constant table `π / 2` has total `2π` around the center of `starFive`. -/
theorem test_arcSum_starFive :
    arcSum (fun _ : AngleTriple 5 => Real.pi / 2) 4 cyc4 0 4 = 2 * Real.pi := by
  have h01 := angleAt_five (j := 0) (k := 1) (by decide)
  have h12 := angleAt_five (j := 1) (k := 2) (by decide)
  have h23 := angleAt_five (j := 2) (k := 3) (by decide)
  have h30 := angleAt_five (j := 3) (k := 0) (by decide)
  simp [arcSum, Finset.sum_range_succ, cyc4, h01, h12, h23, h30]
  ring

/-- The total `2π` alone is not enough: with no gap above `π`, the constant table `π / 2`
fails because the nonadjacent pair `0, 2` needs the consecutive sum along its shorter path. -/
theorem test_SatisfiesAdjacentSums_neg_shorter_path :
    ¬ SatisfiesAdjacentSums starFive (fun _ => Real.pi / 2) 4 cyc4 := by
  intro h
  have d01 : ccwTurn starFive 4 0 1 < Real.pi :=
    ccwTurn_lt_pi_of_det (by simp [starFive, det2, sub2]; norm_num)
  have d12 : ccwTurn starFive 4 1 2 < Real.pi :=
    ccwTurn_lt_pi_of_det (by simp [starFive, det2, sub2])
  have d23 : ccwTurn starFive 4 2 3 < Real.pi :=
    ccwTurn_lt_pi_of_det (by simp [starFive, det2, sub2])
  have d30 : ccwTurn starFive 4 3 0 < Real.pi :=
    ccwTurn_lt_pi_of_det (by simp [starFive, det2, sub2]; norm_num)
  have d02 : ccwTurn starFive 4 0 2 < Real.pi :=
    ccwTurn_lt_pi_of_det (by simp [starFive, det2, sub2])
  have d20 : Real.pi < ccwTurn starFive 4 2 0 :=
    pi_lt_ccwTurn_of_det (by simp [starFive, det2, sub2])
  have hgap : ∀ g, ¬ Real.pi < ccwTurn starFive 4 (cyc4 g) (cyc4 (g + 1)) := by
    intro g
    have hg : g % 4 = 0 ∨ g % 4 = 1 ∨ g % 4 = 2 ∨ g % 4 = 3 := by omega
    rcases hg with hg | hg | hg | hg
    · have e : (g + 1) % 4 = 1 := by omega
      simpa [cyc4, hg, e] using d01.le
    · have e : (g + 1) % 4 = 2 := by omega
      simpa [cyc4, hg, e] using d12.le
    · have e : (g + 1) % 4 = 3 := by omega
      simpa [cyc4, hg, e] using d23.le
    · have e : (g + 1) % 4 = 0 := by omega
      simpa [cyc4, hg, e] using d30.le
  have hlt : ccwTurn starFive 4 (cyc4 0) (cyc4 (0 + 2)) <
      ccwTurn starFive 4 (cyc4 (0 + 2)) (cyc4 0) := by
    simpa [cyc4] using d02.trans d20
  have h1 := (h.2 hgap).2 0 2 (by decide) (by decide) hlt
  have h02 := angleAt_five (j := 0) (k := 2) (by decide)
  have h01 := angleAt_five (j := 0) (k := 1) (by decide)
  have h12 := angleAt_five (j := 1) (k := 2) (by decide)
  simp [arcSum, Finset.sum_range_succ, cyc4, h02, h01, h12] at h1
  linarith [Real.pi_pos]

theorem test_SignedRow_pos :
    SignedRow (chirotope squareConfig) (realizedTable squareConfig) 0 1 2 3 :=
  realizedTable_satisfiesS squareConfig_noThreeCollinear 0 1 2 3 (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem test_SignedRow_neg : ¬ SignedRow (fun _ _ _ => 1) (0 : AngleData 4) 0 1 2 3 := by
  simp [SignedRow, angleAt_zero, Real.pi_ne_zero]

theorem test_liftedAngle_pos :
    liftedAngle squareConfig (fun _ => 1 : AngleData 4) 0 1 2 = 1 := by
  unfold liftedAngle
  rw [if_pos (ccwTurn_lt_pi_of_det (by norm_num [squareConfig, det2, sub2]))]
  exact angleAt_const 1 (by decide)

theorem test_liftedAngle_neg :
    liftedAngle squareConfig (fun _ => 1 : AngleData 4) 0 2 1 ≠ 1 := by
  unfold liftedAngle
  rw [if_neg (not_lt.mpr (pi_lt_ccwTurn_of_det (by norm_num [squareConfig, det2, sub2])).le),
    angleAt_const 1 (by decide)]
  intro h
  linarith [Real.two_le_pi]

end PlanarAngleRealizability.Sanity
