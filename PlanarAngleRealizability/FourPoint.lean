module

public import PlanarAngleRealizability.Defs
public import PlanarAngleRealizability.TrigGeom
public import PlanarAngleRealizability.SinglePoint
public import PlanarAngleRealizability.RankAffine
public import PlanarAngleRealizability.SingleFan
public import PlanarAngleRealizability.HubBudgets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Push
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-!
# Four-Point Branch Classification, Local Radius, and All-Fans Sharpness (`C7`)

Proves `theorem3_four_point_branches_and_local_radius` (Theorem 3, parts 2–3):
All of 1–3 concern `N = 4` and tables with angles in `(0, π)`, `(T)` and fans at all four vertices.
1. For every pair of distinct hubs, some non-realizable table passes both.
2. Passing any three distinct hubs suffices for realizability.
3. If `θ₀` is realizable with all angles in `[δ, π - δ]`, a table that differs from it by less than
   `2δ/3` in every entry and passes one hub is realizable.
4. Classification of all `4^4 = 256` branch codes: exactly `37` are feasible, meaning that some
   table with angles in `(0, π)` satisfies the code and `(T)`. The `7` reference codes have rank `7`
   with `(T)` and each is satisfied by the realized table of a configuration with no three collinear
   points. The other `30` have rank `8` with `(T)`, form the `S₄`-orbits of `2311` and `2341`, and
   are satisfied by no such realized table.
5. Explicit `π/6` witness `witnessTablePi6` (angles in `(0, π)`, `(T)`, all four fans, code `3142`;
   passes hubs `0, 1`, fails `2, 3`, and fails `SatisfiesLinear (chirotope p_ref) r` for every
   `p_ref` with no three collinear points and every `r`).
-/

namespace PlanarAngleRealizability

/-! ### Unique `QuadIdx 4` and Four-Point Chirotope Sign Vector -/

/-- The unique strictly increasing quadruple `(0, 1, 2, 3)` in `Fin 4`. -/
def quad0123 : QuadIdx 4 := ⟨(0, 1, 2, 3), by decide⟩

lemma quadIdx4_eq (q : QuadIdx 4) : q = quad0123 := by
  rcases q with ⟨⟨a, b, c, d⟩, h1, h2, h3⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp only [Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two] at h1 h2 h3 <;>
    try omega
  rfl

/-- Oriented alternating triple-sign vector `chiSign4 p : Fin 4 → ℝ` for four planar points:
`t 0 = χ(1,2,3)`, `t 1 = -χ(0,2,3)`, `t 2 = χ(0,1,3)`, `t 3 = -χ(0,1,2)`. -/
noncomputable def chiSign4 (p : Fin 4 → ℝ × ℝ) : Fin 4 → ℝ
  | 0 => chirotope p 1 2 3
  | 1 => -chirotope p 0 2 3
  | 2 => chirotope p 0 1 3
  | 3 => -chirotope p 0 1 2

lemma chiSign4_pm_one {p : Fin 4 → ℝ × ℝ} (hp : NoThreeCollinear p) (i : Fin 4) :
    chiSign4 p i = 1 ∨ chiSign4 p i = -1 := by
  have hχ := chirotope_isAltSign hp
  fin_cases i
  · exact hχ.1 1 2 3 (by decide) (by decide) (by decide)
  · rcases hχ.1 0 2 3 (by decide) (by decide) (by decide) with h | h
    · right; simp [chiSign4, h]
    · left; simp [chiSign4, h]
  · exact hχ.1 0 1 3 (by decide) (by decide) (by decide)
  · rcases hχ.1 0 1 2 (by decide) (by decide) (by decide) with h | h
    · right; simp [chiSign4, h]
    · left; simp [chiSign4, h]

lemma det4_alternating_sum (p : Fin 4 → ℝ × ℝ) :
    det2 (sub2 (p 2) (p 1)) (sub2 (p 3) (p 1)) -
    det2 (sub2 (p 2) (p 0)) (sub2 (p 3) (p 0)) +
    det2 (sub2 (p 1) (p 0)) (sub2 (p 3) (p 0)) -
    det2 (sub2 (p 1) (p 0)) (sub2 (p 2) (p 0)) = 0 := by
  simp only [det2, sub2]
  ring

lemma chiSign4_not_all_eq {p : Fin 4 → ℝ × ℝ} (hp : NoThreeCollinear p) :
    ¬ (chiSign4 p 0 = chiSign4 p 1 ∧ chiSign4 p 1 = chiSign4 p 2 ∧
       chiSign4 p 2 = chiSign4 p 3) := by
  rintro ⟨h01, h12, h23⟩
  have hsum := det4_alternating_sum p
  have hd0 := hp 1 2 3 (by decide) (by decide) (by decide)
  have hd1 := hp 0 2 3 (by decide) (by decide) (by decide)
  have hd2 := hp 0 1 3 (by decide) (by decide) (by decide)
  have hd3 := hp 0 1 2 (by decide) (by decide) (by decide)
  rcases chiSign4_pm_one hp 0 with h0 | h0
  · have h1 : chiSign4 p 1 = 1 := h01.symm.trans h0
    have h2 : chiSign4 p 2 = 1 := h12.symm.trans h1
    have h3 : chiSign4 p 3 = 1 := h23.symm.trans h2
    have g0 : 0 < det2 (sub2 (p 2) (p 1)) (sub2 (p 3) (p 1)) :=
      (chirotope_eq_one_iff hd0).mp h0
    have g1 : det2 (sub2 (p 2) (p 0)) (sub2 (p 3) (p 0)) < 0 :=
      (chirotope_eq_neg_one_iff hd1).mp (by dsimp [chiSign4] at h1; linarith)
    have g2 : 0 < det2 (sub2 (p 1) (p 0)) (sub2 (p 3) (p 0)) :=
      (chirotope_eq_one_iff hd2).mp h2
    have g3 : det2 (sub2 (p 1) (p 0)) (sub2 (p 2) (p 0)) < 0 :=
      (chirotope_eq_neg_one_iff hd3).mp (by dsimp [chiSign4] at h3; linarith)
    linarith
  · have h1 : chiSign4 p 1 = -1 := h01.symm.trans h0
    have h2 : chiSign4 p 2 = -1 := h12.symm.trans h1
    have h3 : chiSign4 p 3 = -1 := h23.symm.trans h2
    have g0 : det2 (sub2 (p 2) (p 1)) (sub2 (p 3) (p 1)) < 0 :=
      (chirotope_eq_neg_one_iff hd0).mp h0
    have g1 : 0 < det2 (sub2 (p 2) (p 0)) (sub2 (p 3) (p 0)) :=
      (chirotope_eq_one_iff hd1).mp (by dsimp [chiSign4] at h1; linarith)
    have g2 : det2 (sub2 (p 1) (p 0)) (sub2 (p 3) (p 0)) < 0 :=
      (chirotope_eq_neg_one_iff hd2).mp h2
    have g3 : 0 < det2 (sub2 (p 1) (p 0)) (sub2 (p 2) (p 0)) :=
      (chirotope_eq_one_iff hd3).mp (by dsimp [chiSign4] at h3; linarith)
    linarith

lemma chirotope_in_chiSign4 {p : Fin 4 → ℝ × ℝ} (hp : NoThreeCollinear p) :
    (chirotope p 0 1 2 = -chiSign4 p 3 ∧ chirotope p 0 2 3 = -chiSign4 p 1 ∧
      chirotope p 0 3 1 = -chiSign4 p 2) ∧
    (chirotope p 1 0 2 = chiSign4 p 3 ∧ chirotope p 1 2 3 = chiSign4 p 0 ∧
      chirotope p 1 3 0 = chiSign4 p 2) ∧
    (chirotope p 2 0 1 = -chiSign4 p 3 ∧ chirotope p 2 1 3 = -chiSign4 p 0 ∧
      chirotope p 2 3 0 = -chiSign4 p 1) ∧
    (chirotope p 3 0 1 = chiSign4 p 2 ∧ chirotope p 3 1 2 = chiSign4 p 0 ∧
      chirotope p 3 2 0 = chiSign4 p 1) := by
  have hχ := chirotope_isAltSign hp
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · simp [chiSign4]
  · simp [chiSign4]
  · rw [hχ.2.1 0 1 3 (by decide) (by decide) (by decide)]; simp [chiSign4]
  · rw [altSign_swap_first_two hχ (by decide) (by decide) (by decide)]; simp [chiSign4]
  · rfl
  · rw [hχ.2.2 0 1 3 (by decide) (by decide) (by decide)]; simp [chiSign4]
  · rw [hχ.2.2 1 2 0 (by decide) (by decide) (by decide),
        hχ.2.2 0 1 2 (by decide) (by decide) (by decide)]; simp [chiSign4]
  · rw [altSign_swap_first_two hχ (by decide) (by decide) (by decide)]; simp [chiSign4]
  · rw [hχ.2.2 0 2 3 (by decide) (by decide) (by decide)]; simp [chiSign4]
  · rw [hχ.2.2 1 3 0 (by decide) (by decide) (by decide),
        hχ.2.2 0 1 3 (by decide) (by decide) (by decide)]; simp [chiSign4]
  · rw [hχ.2.2 2 3 1 (by decide) (by decide) (by decide),
        hχ.2.2 1 2 3 (by decide) (by decide) (by decide)]; simp [chiSign4]
  · rw [hχ.2.1 3 0 2 (by decide) (by decide) (by decide),
        hχ.2.2 2 3 0 (by decide) (by decide) (by decide),
        hχ.2.2 0 2 3 (by decide) (by decide) (by decide)]; simp [chiSign4]

/-- Extract the branch code associated to a four-point noncollinear configuration `p`
directly from its alternating sign vector `chiSign4 p`. -/
noncomputable def branchCodeOf4 (p : Fin 4 → ℝ × ℝ) : BranchCode4 :=
  fun i =>
    let t := chiSign4 p
    if i = 0 then
      if t 1 = t 2 ∧ t 2 = t 3 then 0
      else if t 2 = t 3 then 1
      else if t 1 = t 3 then 2
      else 3
    else if i = 1 then
      if t 0 = t 2 ∧ t 2 = t 3 then 1
      else if t 2 = t 3 then 0
      else if t 0 = t 3 then 2
      else 3
    else if i = 2 then
      if t 0 = t 1 ∧ t 1 = t 3 then 2
      else if t 1 = t 3 then 0
      else if t 0 = t 3 then 1
      else 3
    else
      if t 0 = t 1 ∧ t 1 = t 2 then 3
      else if t 1 = t 2 then 0
      else if t 0 = t 2 then 1
      else 2

lemma branchCodeOf4_mem_ref {p : Fin 4 → ℝ × ℝ} (hp : NoThreeCollinear p) :
    branchCodeOf4 p ∈ ReferenceCodes4 := by
  have hne := chiSign4_not_all_eq hp
  rcases chiSign4_pm_one hp 0 with h0 | h0 <;>
  rcases chiSign4_pm_one hp 1 with h1 | h1 <;>
  rcases chiSign4_pm_one hp 2 with h2 | h2 <;>
  rcases chiSign4_pm_one hp 3 with h3 | h3
  · exfalso; exact hne ⟨by linarith, by linarith, by linarith⟩
  · have hc : branchCodeOf4 p = ![3, 3, 3, 3] := by
      funext i; fin_cases i <;> norm_num [branchCodeOf4, h0, h1, h2, h3]
    rw [hc]; simp [ReferenceCodes4]
  · have hc : branchCodeOf4 p = ![2, 2, 2, 2] := by
      funext i; fin_cases i <;> norm_num [branchCodeOf4, h0, h1, h2, h3]
    rw [hc]; simp [ReferenceCodes4]
  · have hc : branchCodeOf4 p = ![1, 0, 3, 2] := by
      funext i; fin_cases i <;> norm_num [branchCodeOf4, h0, h1, h2, h3]
    rw [hc]; simp [ReferenceCodes4]
  · have hc : branchCodeOf4 p = ![1, 1, 1, 1] := by
      funext i; fin_cases i <;> norm_num [branchCodeOf4, h0, h1, h2, h3]
    rw [hc]; simp [ReferenceCodes4]
  · have hc : branchCodeOf4 p = ![2, 3, 0, 1] := by
      funext i; fin_cases i <;> norm_num [branchCodeOf4, h0, h1, h2, h3]
    rw [hc]; simp [ReferenceCodes4]
  · have hc : branchCodeOf4 p = ![3, 2, 1, 0] := by
      funext i; fin_cases i <;> norm_num [branchCodeOf4, h0, h1, h2, h3]
    rw [hc]; simp [ReferenceCodes4]
  · have hc : branchCodeOf4 p = ![0, 0, 0, 0] := by
      funext i; fin_cases i <;> norm_num [branchCodeOf4, h0, h1, h2, h3]
    rw [hc]; simp [ReferenceCodes4]
  · have hc : branchCodeOf4 p = ![0, 0, 0, 0] := by
      funext i; fin_cases i <;> norm_num [branchCodeOf4, h0, h1, h2, h3]
    rw [hc]; simp [ReferenceCodes4]
  · have hc : branchCodeOf4 p = ![3, 2, 1, 0] := by
      funext i; fin_cases i <;> norm_num [branchCodeOf4, h0, h1, h2, h3]
    rw [hc]; simp [ReferenceCodes4]
  · have hc : branchCodeOf4 p = ![2, 3, 0, 1] := by
      funext i; fin_cases i <;> norm_num [branchCodeOf4, h0, h1, h2, h3]
    rw [hc]; simp [ReferenceCodes4]
  · have hc : branchCodeOf4 p = ![1, 1, 1, 1] := by
      funext i; fin_cases i <;> norm_num [branchCodeOf4, h0, h1, h2, h3]
    rw [hc]; simp [ReferenceCodes4]
  · have hc : branchCodeOf4 p = ![1, 0, 3, 2] := by
      funext i; fin_cases i <;> norm_num [branchCodeOf4, h0, h1, h2, h3]
    rw [hc]; simp [ReferenceCodes4]
  · have hc : branchCodeOf4 p = ![2, 2, 2, 2] := by
      funext i; fin_cases i <;> norm_num [branchCodeOf4, h0, h1, h2, h3]
    rw [hc]; simp [ReferenceCodes4]
  · have hc : branchCodeOf4 p = ![3, 3, 3, 3] := by
      funext i; fin_cases i <;> norm_num [branchCodeOf4, h0, h1, h2, h3]
    rw [hc]; simp [ReferenceCodes4]
  · exfalso; exact hne ⟨by linarith, by linarith, by linarith⟩

private lemma offDiagAngle4_diag (θ : AngleData 4) (i : Fin 4) : offDiagAngle4 θ i i = 0 := by
  simp [offDiagAngle4]

/-- At `N = 4`, `(S)` for `chirotope p` is equivalent to `SatisfiesBranchCode4 (branchCodeOf4 p)`. -/
lemma satisfiesS_iff_branchCodeOf4 {p : Fin 4 → ℝ × ℝ} (hp : NoThreeCollinear p)
    (θ : AngleData 4) :
    SatisfiesS (chirotope p) θ ↔ SatisfiesBranchCode4 (branchCodeOf4 p) θ := by
  have hc := chirotope_in_chiSign4 hp
  have ho := offDiagAngle4_eq θ
  have h1ne : (1 : ℝ) ≠ -1 := by norm_num
  have hm1ne : (-1 : ℝ) ≠ 1 := by norm_num
  have hrow0 :
      (chirotope p 0 1 2 * angleAt θ 0 1 2 + chirotope p 0 2 3 * angleAt θ 0 2 3 +
          chirotope p 0 3 1 * angleAt θ 0 3 1 =
        if chirotope p 0 1 2 = chirotope p 0 2 3 ∧ chirotope p 0 2 3 = chirotope p 0 3 1
        then 2 * Real.pi * chirotope p 0 1 2 else 0) ↔
      ((∑ j : Fin 4, offDiagAngle4 θ 0 j) =
        if branchCodeOf4 p 0 = 0 then 2 * Real.pi
        else 2 * offDiagAngle4 θ 0 (branchCodeOf4 p 0)) := by
    rw [hc.1.1, hc.1.2.1, hc.1.2.2, angleAt_symm θ 0 3 1]
    simp only [Fin.sum_univ_four, offDiagAngle4_diag, zero_add, add_zero]
    rw [ho.1, ho.2.1, ho.2.2.1]
    rcases chiSign4_pm_one hp 1 with h1 | h1 <;>
    rcases chiSign4_pm_one hp 2 with h2 | h2 <;>
    rcases chiSign4_pm_one hp 3 with h3 | h3 <;>
    · simp only [branchCodeOf4, h1, h2, h3, Fin.isValue, ↓reduceIte,
        Fin.reduceEq, eq_self_iff_true, and_self, and_false, false_and, neg_inj,
        h1ne, hm1ne]
      try rw [ho.1]
      try rw [ho.2.1]
      try rw [ho.2.2.1]
      constructor <;> intro h <;> linarith
  have hrow1 :
      (chirotope p 1 0 2 * angleAt θ 1 0 2 + chirotope p 1 2 3 * angleAt θ 1 2 3 +
          chirotope p 1 3 0 * angleAt θ 1 3 0 =
        if chirotope p 1 0 2 = chirotope p 1 2 3 ∧ chirotope p 1 2 3 = chirotope p 1 3 0
        then 2 * Real.pi * chirotope p 1 0 2 else 0) ↔
      ((∑ j : Fin 4, offDiagAngle4 θ 1 j) =
        if branchCodeOf4 p 1 = 1 then 2 * Real.pi
        else 2 * offDiagAngle4 θ 1 (branchCodeOf4 p 1)) := by
    rw [hc.2.1.1, hc.2.1.2.1, hc.2.1.2.2, angleAt_symm θ 1 3 0]
    simp only [Fin.sum_univ_four, offDiagAngle4_diag, zero_add, add_zero]
    rw [ho.2.2.2.1, ho.2.2.2.2.1, ho.2.2.2.2.2.1]
    rcases chiSign4_pm_one hp 0 with h0 | h0 <;>
    rcases chiSign4_pm_one hp 2 with h2 | h2 <;>
    rcases chiSign4_pm_one hp 3 with h3 | h3 <;>
    · simp only [branchCodeOf4, h0, h2, h3, Fin.isValue, ↓reduceIte,
        Fin.reduceEq, eq_self_iff_true, and_self, and_false, false_and,
        h1ne, hm1ne]
      try rw [ho.2.2.2.1]
      try rw [ho.2.2.2.2.1]
      try rw [ho.2.2.2.2.2.1]
      constructor <;> intro h <;> linarith
  have hrow2 :
      (chirotope p 2 0 1 * angleAt θ 2 0 1 + chirotope p 2 1 3 * angleAt θ 2 1 3 +
          chirotope p 2 3 0 * angleAt θ 2 3 0 =
        if chirotope p 2 0 1 = chirotope p 2 1 3 ∧ chirotope p 2 1 3 = chirotope p 2 3 0
        then 2 * Real.pi * chirotope p 2 0 1 else 0) ↔
      ((∑ j : Fin 4, offDiagAngle4 θ 2 j) =
        if branchCodeOf4 p 2 = 2 then 2 * Real.pi
        else 2 * offDiagAngle4 θ 2 (branchCodeOf4 p 2)) := by
    rw [hc.2.2.1.1, hc.2.2.1.2.1, hc.2.2.1.2.2, angleAt_symm θ 2 3 0]
    simp only [Fin.sum_univ_four, offDiagAngle4_diag, zero_add, add_zero]
    rw [ho.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.2.1]
    rcases chiSign4_pm_one hp 0 with h0 | h0 <;>
    rcases chiSign4_pm_one hp 1 with h1 | h1 <;>
    rcases chiSign4_pm_one hp 3 with h3 | h3 <;>
    · simp only [branchCodeOf4, h0, h1, h3, Fin.isValue, ↓reduceIte,
        Fin.reduceEq, eq_self_iff_true, and_self, and_false, false_and, neg_inj,
        h1ne, hm1ne]
      try rw [ho.2.2.2.2.2.2.1]
      try rw [ho.2.2.2.2.2.2.2.1]
      try rw [ho.2.2.2.2.2.2.2.2.1]
      constructor <;> intro h <;> linarith
  have hrow3 :
      (chirotope p 3 0 1 * angleAt θ 3 0 1 + chirotope p 3 1 2 * angleAt θ 3 1 2 +
          chirotope p 3 2 0 * angleAt θ 3 2 0 =
        if chirotope p 3 0 1 = chirotope p 3 1 2 ∧ chirotope p 3 1 2 = chirotope p 3 2 0
        then 2 * Real.pi * chirotope p 3 0 1 else 0) ↔
      ((∑ j : Fin 4, offDiagAngle4 θ 3 j) =
        if branchCodeOf4 p 3 = 3 then 2 * Real.pi
        else 2 * offDiagAngle4 θ 3 (branchCodeOf4 p 3)) := by
    rw [hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2, angleAt_symm θ 3 2 0]
    simp only [Fin.sum_univ_four, offDiagAngle4_diag, zero_add, add_zero]
    rw [ho.2.2.2.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.2.2.2.2]
    rcases chiSign4_pm_one hp 0 with h0 | h0 <;>
    rcases chiSign4_pm_one hp 1 with h1 | h1 <;>
    rcases chiSign4_pm_one hp 2 with h2 | h2 <;>
    · simp only [branchCodeOf4, h0, h1, h2, Fin.isValue, ↓reduceIte,
        Fin.reduceEq, eq_self_iff_true, and_self, and_false, false_and,
        h1ne, hm1ne]
      try rw [ho.2.2.2.2.2.2.2.2.2.1]
      try rw [ho.2.2.2.2.2.2.2.2.2.2.1]
      try rw [ho.2.2.2.2.2.2.2.2.2.2.2]
      constructor <;> intro h <;> linarith
  constructor
  · intro hS i
    fin_cases i
    · exact hrow0.mp (hS 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide))
    · exact hrow1.mp (hS 1 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide))
    · exact hrow2.mp (hS 2 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide))
    · exact hrow3.mp (hS 3 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide))
  · intro hB i j k l hij hik hil hjk hkl
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp only [ne_eq, not_true_eq_false, Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two,
        show ((3 : Fin 4) : ℕ) = 3 from rfl] at hij hik hil hjk hkl <;>
      try omega
    · exact hrow0.mpr (hB 0)
    · exact hrow1.mpr (hB 1)
    · exact hrow2.mpr (hB 2)
    · exact hrow3.mpr (hB 3)

/-! ### Four-Point Fan ↔ Branch-Code Row Equivalence -/

private lemma three_ray_angle_comb {a b c : ℝ}
    (ha0 : 0 < a) (hapi : a < Real.pi)
    (hb0 : 0 < b) (hbpi : b < Real.pi)
    (hc0 : 0 < c) (hcpi : c < Real.pi)
    {s1 s2 s3 : ℝ} (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1) (hs3 : s3 = 1 ∨ s3 = -1)
    (m : ℤ) (hm : s1 * c + s2 * a + s3 * b = 2 * Real.pi * (m : ℝ)) :
    a + b + c = 2 * Real.pi ∨ a + b = c ∨ a + c = b ∨ b + c = a := by
  rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> rcases hs3 with rfl | rfl
  · have hm1 : m = 1 := by
      have h1i : (0 : ℤ) < m := by exact_mod_cast (show (0 : ℝ) < m by nlinarith [Real.pi_pos])
      have h2i : m < 2 := by exact_mod_cast (show (m : ℝ) < 2 by nlinarith [Real.pi_pos])
      omega
    rw [hm1] at hm; simp at hm; exact Or.inl (by linarith)
  · have hm0 : m = 0 := by
      have h1i : (-1 : ℤ) < m := by exact_mod_cast (show (-1 : ℝ) < m by nlinarith [Real.pi_pos])
      have h2i : m < 1 := by exact_mod_cast (show (m : ℝ) < 1 by nlinarith [Real.pi_pos])
      omega
    rw [hm0] at hm; simp at hm; exact Or.inr (Or.inr (Or.inl (by linarith)))
  · have hm0 : m = 0 := by
      have h1i : (-1 : ℤ) < m := by exact_mod_cast (show (-1 : ℝ) < m by nlinarith [Real.pi_pos])
      have h2i : m < 1 := by exact_mod_cast (show (m : ℝ) < 1 by nlinarith [Real.pi_pos])
      omega
    rw [hm0] at hm; simp at hm; exact Or.inr (Or.inr (Or.inr (by linarith)))
  · have hm0 : m = 0 := by
      have h1i : (-1 : ℤ) < m := by exact_mod_cast (show (-1 : ℝ) < m by nlinarith [Real.pi_pos])
      have h2i : m < 1 := by exact_mod_cast (show (m : ℝ) < 1 by nlinarith [Real.pi_pos])
      omega
    rw [hm0] at hm; simp at hm; exact Or.inr (Or.inl (by linarith))
  · have hm0 : m = 0 := by
      have h1i : (-1 : ℤ) < m := by exact_mod_cast (show (-1 : ℝ) < m by nlinarith [Real.pi_pos])
      have h2i : m < 1 := by exact_mod_cast (show (m : ℝ) < 1 by nlinarith [Real.pi_pos])
      omega
    rw [hm0] at hm; simp at hm; exact Or.inr (Or.inl (by linarith))
  · have hm0 : m = 0 := by
      have h1i : (-1 : ℤ) < m := by exact_mod_cast (show (-1 : ℝ) < m by nlinarith [Real.pi_pos])
      have h2i : m < 1 := by exact_mod_cast (show (m : ℝ) < 1 by nlinarith [Real.pi_pos])
      omega
    rw [hm0] at hm; simp at hm; exact Or.inr (Or.inr (Or.inr (by linarith)))
  · have hm0 : m = 0 := by
      have h1i : (-1 : ℤ) < m := by exact_mod_cast (show (-1 : ℝ) < m by nlinarith [Real.pi_pos])
      have h2i : m < 1 := by exact_mod_cast (show (m : ℝ) < 1 by nlinarith [Real.pi_pos])
      omega
    rw [hm0] at hm; simp at hm; exact Or.inr (Or.inr (Or.inl (by linarith)))
  · have hm1 : m = -1 := by
      have h1i : (-2 : ℤ) < m := by exact_mod_cast (show (-2 : ℝ) < m by nlinarith [Real.pi_pos])
      have h2i : m < 0 := by exact_mod_cast (show (m : ℝ) < 0 by nlinarith [Real.pi_pos])
      omega
    rw [hm1] at hm; simp at hm; exact Or.inl (by linarith)

lemma three_ray_fan_iff {a b c : ℝ}
    (ha0 : 0 < a) (hapi : a < Real.pi)
    (hb0 : 0 < b) (hbpi : b < Real.pi)
    (hc0 : 0 < c) (hcpi : c < Real.pi) :
    (∃ u1 u2 u3 : ℝ × ℝ,
      normSq2 u1 = 1 ∧ normSq2 u2 = 1 ∧ normSq2 u3 = 1 ∧
      dot2 u1 u2 = Real.cos c ∧ dot2 u2 u3 = Real.cos a ∧ dot2 u1 u3 = Real.cos b) ↔
    (a + b + c = 2 * Real.pi ∨ a + b = c ∨ a + c = b ∨ b + c = a) := by
  constructor
  · rintro ⟨u1, u2, u3, h1, h2, h3, hc12, ha23, hb13⟩
    obtain ⟨φ1, rfl⟩ := exists_uVec_of_normSq2_eq_one h1
    obtain ⟨φ2, rfl⟩ := exists_uVec_of_normSq2_eq_one h2
    obtain ⟨φ3, rfl⟩ := exists_uVec_of_normSq2_eq_one h3
    rw [dot2_uVec] at hc12 ha23 hb13
    have hcos_lin : ∀ x y : ℝ, Real.cos x = Real.cos y →
        ∃ (s : ℝ) (k : ℤ), (s = 1 ∨ s = -1) ∧ x = 2 * Real.pi * (k : ℝ) + s * y := by
      intro x y hxy
      obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.mp hxy
      · exact ⟨1, -k, Or.inl rfl, by push_cast; linarith⟩
      · exact ⟨-1, k, Or.inr rfl, by push_cast; linarith⟩
    obtain ⟨s1, k1, hs1, h1'⟩ := hcos_lin (φ2 - φ1) c hc12
    obtain ⟨s2, k2, hs2, h2'⟩ := hcos_lin (φ3 - φ2) a ha23
    obtain ⟨s3, k3, hs3, h3'⟩ := hcos_lin (φ3 - φ1) b hb13
    have hneg3 : -s3 = 1 ∨ -s3 = -1 := by rcases hs3 with rfl | rfl <;> [right; left] <;> ring
    exact three_ray_angle_comb ha0 hapi hb0 hbpi hc0 hcpi hs1 hs2 hneg3 (k3 - k1 - k2)
      (by push_cast; linarith)
  · rintro (hsum | hab | hac | hbc)
    · refine ⟨uVec 0, uVec c, uVec (c + a), normSq2_uVec _, normSq2_uVec _, normSq2_uVec _, ?_, ?_, ?_⟩
      · simp [dot2_uVec]
      · rw [dot2_uVec]; ring_nf
      · rw [dot2_uVec]
        have hsub : c + a - 0 = 2 * Real.pi - b := by linarith
        rw [hsub, Real.cos_two_pi_sub]
    · refine ⟨uVec 0, uVec c, uVec b, normSq2_uVec _, normSq2_uVec _, normSq2_uVec _, ?_, ?_, ?_⟩
      · simp [dot2_uVec]
      · rw [dot2_uVec]
        have hsub : b - c = -a := by linarith
        rw [hsub, Real.cos_neg]
      · simp [dot2_uVec]
    · refine ⟨uVec 0, uVec c, uVec b, normSq2_uVec _, normSq2_uVec _, normSq2_uVec _, ?_, ?_, ?_⟩
      · simp [dot2_uVec]
      · rw [dot2_uVec]
        have hsub : b - c = a := by linarith
        rw [hsub]
      · simp [dot2_uVec]
    · refine ⟨uVec b, uVec (b + c), uVec 0, normSq2_uVec _, normSq2_uVec _, normSq2_uVec _, ?_, ?_, ?_⟩
      · rw [dot2_uVec]; ring_nf
      · rw [dot2_uVec]
        have hsub : 0 - (b + c) = -a := by linarith
        rw [hsub, Real.cos_neg]
      · rw [dot2_uVec, zero_sub, Real.cos_neg]

lemma hasFan_four_iff_exists_code_row {θ : AngleData 4} (hθ : IsValidAngleData θ) (i : Fin 4) :
    HasFan θ i ↔
      ∃ ci : Fin 4,
        (∑ j : Fin 4, offDiagAngle4 θ i j) =
          if ci = i then 2 * Real.pi else 2 * offDiagAngle4 θ i ci := by
  have ho := offDiagAngle4_eq θ
  fin_cases i
  · have hiff := three_ray_fan_iff
      (hθ.pos (i := 0) (j := 2) (k := 3) (by decide) (by decide) (by decide))
      (hθ.lt_pi (i := 0) (j := 2) (k := 3) (by decide) (by decide) (by decide))
      (hθ.pos (i := 0) (j := 1) (k := 3) (by decide) (by decide) (by decide))
      (hθ.lt_pi (i := 0) (j := 1) (k := 3) (by decide) (by decide) (by decide))
      (hθ.pos (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide))
      (hθ.lt_pi (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide))
    constructor
    · rintro ⟨u, hun, hdot⟩
      have h3 := hiff.mp ⟨u ⟨1, by decide⟩, u ⟨2, by decide⟩, u ⟨3, by decide⟩,
        hun _, hun _, hun _,
        hdot _ _ (by decide), hdot _ _ (by decide), hdot _ _ (by decide)⟩
      rcases h3 with h | h | h | h
      · exact ⟨0, by change (∑ j : Fin 4, offDiagAngle4 θ 0 j) = 2 * Real.pi; simp only [Fin.sum_univ_four, offDiagAngle4_diag, zero_add, add_zero, ho.1, ho.2.1, ho.2.2.1]; linarith⟩
      · exact ⟨3, by change (∑ j : Fin 4, offDiagAngle4 θ 0 j) = if (3 : Fin 4) = 0 then 2 * Real.pi else 2 * offDiagAngle4 θ 0 3; simp only [Fin.sum_univ_four, offDiagAngle4_diag, Fin.reduceEq, ↓reduceIte, zero_add, add_zero, ho.1, ho.2.1, ho.2.2.1]; linarith⟩
      · exact ⟨2, by change (∑ j : Fin 4, offDiagAngle4 θ 0 j) = if (2 : Fin 4) = 0 then 2 * Real.pi else 2 * offDiagAngle4 θ 0 2; simp only [Fin.sum_univ_four, offDiagAngle4_diag, Fin.reduceEq, ↓reduceIte, zero_add, add_zero, ho.1, ho.2.1, ho.2.2.1]; linarith⟩
      · exact ⟨1, by change (∑ j : Fin 4, offDiagAngle4 θ 0 j) = if (1 : Fin 4) = 0 then 2 * Real.pi else 2 * offDiagAngle4 θ 0 1; simp only [Fin.sum_univ_four, offDiagAngle4_diag, Fin.reduceEq, ↓reduceIte, zero_add, add_zero, ho.1, ho.2.1, ho.2.2.1]; linarith⟩
    · rintro ⟨ci, hci⟩
      change (∑ j : Fin 4, offDiagAngle4 θ 0 j) = (if ci = 0 then 2 * Real.pi else 2 * offDiagAngle4 θ 0 ci) at hci
      have h3 : angleAt θ 0 2 3 + angleAt θ 0 1 3 + angleAt θ 0 1 2 = 2 * Real.pi ∨
          angleAt θ 0 2 3 + angleAt θ 0 1 3 = angleAt θ 0 1 2 ∨
          angleAt θ 0 2 3 + angleAt θ 0 1 2 = angleAt θ 0 1 3 ∨
          angleAt θ 0 1 3 + angleAt θ 0 1 2 = angleAt θ 0 2 3 := by
        simp only [Fin.sum_univ_four, offDiagAngle4_diag, zero_add, add_zero] at hci
        rw [ho.1, ho.2.1, ho.2.2.1] at hci
        fin_cases ci
        · simp at hci; left; linarith
        · change _ = 2 * offDiagAngle4 θ 0 1 at hci; rw [ho.1] at hci; exact Or.inr (Or.inr (Or.inr (by linarith)))
        · change _ = 2 * offDiagAngle4 θ 0 2 at hci; rw [ho.2.1] at hci; exact Or.inr (Or.inr (Or.inl (by linarith)))
        · change _ = 2 * offDiagAngle4 θ 0 3 at hci; rw [ho.2.2.1] at hci; exact Or.inr (Or.inl (by linarith))
      obtain ⟨u1, u2, u3, h1, h2, h3n, hc12, ha23, hb13⟩ := hiff.mpr h3
      refine ⟨fun j => match j.1 with | 1 => u1 | 2 => u2 | _ => u3, ?_, ?_⟩
      · intro ⟨j, hj⟩; fin_cases j <;> simp_all
      · intro ⟨j, hj⟩ ⟨k, hk⟩ hjk
        fin_cases j <;> fin_cases k <;> simp only [Subtype.mk.injEq, ne_eq, not_true_eq_false] at hj hk hjk
        all_goals simp only [Fin.isValue]
        · exact hc12
        · exact hb13
        · rw [dot2_comm, angleAt_symm]; exact hc12
        · exact ha23
        · rw [dot2_comm, angleAt_symm]; exact hb13
        · rw [dot2_comm, angleAt_symm]; exact ha23
  · have hiff := three_ray_fan_iff
      (hθ.pos (i := 1) (j := 2) (k := 3) (by decide) (by decide) (by decide))
      (hθ.lt_pi (i := 1) (j := 2) (k := 3) (by decide) (by decide) (by decide))
      (hθ.pos (i := 1) (j := 0) (k := 3) (by decide) (by decide) (by decide))
      (hθ.lt_pi (i := 1) (j := 0) (k := 3) (by decide) (by decide) (by decide))
      (hθ.pos (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide))
      (hθ.lt_pi (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide))
    constructor
    · rintro ⟨u, hun, hdot⟩
      have h3 := hiff.mp ⟨u ⟨0, by decide⟩, u ⟨2, by decide⟩, u ⟨3, by decide⟩,
        hun _, hun _, hun _,
        hdot _ _ (by decide), hdot _ _ (by decide), hdot _ _ (by decide)⟩
      rcases h3 with h | h | h | h
      · exact ⟨1, by change (∑ j : Fin 4, offDiagAngle4 θ 1 j) = 2 * Real.pi; simp only [Fin.sum_univ_four, offDiagAngle4_diag, zero_add, add_zero, ho.2.2.2.1, ho.2.2.2.2.1, ho.2.2.2.2.2.1]; linarith⟩
      · exact ⟨3, by change (∑ j : Fin 4, offDiagAngle4 θ 1 j) = if (3 : Fin 4) = 1 then 2 * Real.pi else 2 * offDiagAngle4 θ 1 3; simp only [Fin.sum_univ_four, offDiagAngle4_diag, Fin.reduceEq, ↓reduceIte, zero_add, add_zero, ho.2.2.2.1, ho.2.2.2.2.1, ho.2.2.2.2.2.1]; linarith⟩
      · exact ⟨2, by change (∑ j : Fin 4, offDiagAngle4 θ 1 j) = if (2 : Fin 4) = 1 then 2 * Real.pi else 2 * offDiagAngle4 θ 1 2; simp only [Fin.sum_univ_four, offDiagAngle4_diag, Fin.reduceEq, ↓reduceIte, zero_add, add_zero, ho.2.2.2.1, ho.2.2.2.2.1, ho.2.2.2.2.2.1]; linarith⟩
      · exact ⟨0, by change (∑ j : Fin 4, offDiagAngle4 θ 1 j) = if (0 : Fin 4) = 1 then 2 * Real.pi else 2 * offDiagAngle4 θ 1 0; simp only [Fin.sum_univ_four, offDiagAngle4_diag, Fin.reduceEq, ↓reduceIte, zero_add, add_zero, ho.2.2.2.1, ho.2.2.2.2.1, ho.2.2.2.2.2.1]; linarith⟩
    · rintro ⟨ci, hci⟩
      change (∑ j : Fin 4, offDiagAngle4 θ 1 j) = (if ci = 1 then 2 * Real.pi else 2 * offDiagAngle4 θ 1 ci) at hci
      have h3 : angleAt θ 1 2 3 + angleAt θ 1 0 3 + angleAt θ 1 0 2 = 2 * Real.pi ∨
          angleAt θ 1 2 3 + angleAt θ 1 0 3 = angleAt θ 1 0 2 ∨
          angleAt θ 1 2 3 + angleAt θ 1 0 2 = angleAt θ 1 0 3 ∨
          angleAt θ 1 0 3 + angleAt θ 1 0 2 = angleAt θ 1 2 3 := by
        simp only [Fin.sum_univ_four, offDiagAngle4_diag, zero_add, add_zero] at hci
        rw [ho.2.2.2.1, ho.2.2.2.2.1, ho.2.2.2.2.2.1] at hci
        fin_cases ci
        · change _ = 2 * offDiagAngle4 θ 1 0 at hci; rw [ho.2.2.2.1] at hci; exact Or.inr (Or.inr (Or.inr (by linarith)))
        · simp at hci; left; linarith
        · change _ = 2 * offDiagAngle4 θ 1 2 at hci; rw [ho.2.2.2.2.1] at hci; exact Or.inr (Or.inr (Or.inl (by linarith)))
        · change _ = 2 * offDiagAngle4 θ 1 3 at hci; rw [ho.2.2.2.2.2.1] at hci; exact Or.inr (Or.inl (by linarith))
      obtain ⟨u0, u2, u3, h0, h2, h3n, hc02, ha23, hb03⟩ := hiff.mpr h3
      refine ⟨fun j => match j.1 with | 0 => u0 | 2 => u2 | _ => u3, ?_, ?_⟩
      · intro ⟨j, hj⟩; fin_cases j <;> simp_all
      · intro ⟨j, hj⟩ ⟨k, hk⟩ hjk
        fin_cases j <;> fin_cases k <;> simp only [Subtype.mk.injEq, ne_eq, not_true_eq_false] at hj hk hjk
        all_goals simp only [Fin.isValue]
        · exact hc02
        · exact hb03
        · rw [dot2_comm, angleAt_symm]; exact hc02
        · exact ha23
        · rw [dot2_comm, angleAt_symm]; exact hb03
        · rw [dot2_comm, angleAt_symm]; exact ha23
  · have hiff := three_ray_fan_iff
      (hθ.pos (i := 2) (j := 1) (k := 3) (by decide) (by decide) (by decide))
      (hθ.lt_pi (i := 2) (j := 1) (k := 3) (by decide) (by decide) (by decide))
      (hθ.pos (i := 2) (j := 0) (k := 3) (by decide) (by decide) (by decide))
      (hθ.lt_pi (i := 2) (j := 0) (k := 3) (by decide) (by decide) (by decide))
      (hθ.pos (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide))
      (hθ.lt_pi (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide))
    constructor
    · rintro ⟨u, hun, hdot⟩
      have h3 := hiff.mp ⟨u ⟨0, by decide⟩, u ⟨1, by decide⟩, u ⟨3, by decide⟩,
        hun _, hun _, hun _,
        hdot _ _ (by decide), hdot _ _ (by decide), hdot _ _ (by decide)⟩
      rcases h3 with h | h | h | h
      · exact ⟨2, by change (∑ j : Fin 4, offDiagAngle4 θ 2 j) = 2 * Real.pi; simp only [Fin.sum_univ_four, offDiagAngle4_diag, zero_add, add_zero, ho.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.2.1]; linarith⟩
      · exact ⟨3, by change (∑ j : Fin 4, offDiagAngle4 θ 2 j) = if (3 : Fin 4) = 2 then 2 * Real.pi else 2 * offDiagAngle4 θ 2 3; simp only [Fin.sum_univ_four, offDiagAngle4_diag, Fin.reduceEq, ↓reduceIte, zero_add, add_zero, ho.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.2.1]; linarith⟩
      · exact ⟨1, by change (∑ j : Fin 4, offDiagAngle4 θ 2 j) = if (1 : Fin 4) = 2 then 2 * Real.pi else 2 * offDiagAngle4 θ 2 1; simp only [Fin.sum_univ_four, offDiagAngle4_diag, Fin.reduceEq, ↓reduceIte, zero_add, add_zero, ho.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.2.1]; linarith⟩
      · exact ⟨0, by change (∑ j : Fin 4, offDiagAngle4 θ 2 j) = if (0 : Fin 4) = 2 then 2 * Real.pi else 2 * offDiagAngle4 θ 2 0; simp only [Fin.sum_univ_four, offDiagAngle4_diag, Fin.reduceEq, ↓reduceIte, zero_add, add_zero, ho.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.2.1]; linarith⟩
    · rintro ⟨ci, hci⟩
      change (∑ j : Fin 4, offDiagAngle4 θ 2 j) = (if ci = 2 then 2 * Real.pi else 2 * offDiagAngle4 θ 2 ci) at hci
      have h3 : angleAt θ 2 1 3 + angleAt θ 2 0 3 + angleAt θ 2 0 1 = 2 * Real.pi ∨
          angleAt θ 2 1 3 + angleAt θ 2 0 3 = angleAt θ 2 0 1 ∨
          angleAt θ 2 1 3 + angleAt θ 2 0 1 = angleAt θ 2 0 3 ∨
          angleAt θ 2 0 3 + angleAt θ 2 0 1 = angleAt θ 2 1 3 := by
        simp only [Fin.sum_univ_four, offDiagAngle4_diag, zero_add, add_zero] at hci
        rw [ho.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.2.1] at hci
        fin_cases ci
        · change _ = 2 * offDiagAngle4 θ 2 0 at hci; rw [ho.2.2.2.2.2.2.1] at hci; exact Or.inr (Or.inr (Or.inr (by linarith)))
        · change _ = 2 * offDiagAngle4 θ 2 1 at hci; rw [ho.2.2.2.2.2.2.2.1] at hci; exact Or.inr (Or.inr (Or.inl (by linarith)))
        · simp at hci; left; linarith
        · change _ = 2 * offDiagAngle4 θ 2 3 at hci; rw [ho.2.2.2.2.2.2.2.2.1] at hci; exact Or.inr (Or.inl (by linarith))
      obtain ⟨u0, u1, u3, h0, h1, h3n, hc01, ha13, hb03⟩ := hiff.mpr h3
      refine ⟨fun j => match j.1 with | 0 => u0 | 1 => u1 | _ => u3, ?_, ?_⟩
      · intro ⟨j, hj⟩; fin_cases j <;> simp_all
      · intro ⟨j, hj⟩ ⟨k, hk⟩ hjk
        fin_cases j <;> fin_cases k <;> simp only [Subtype.mk.injEq, ne_eq, not_true_eq_false] at hj hk hjk
        all_goals simp only [Fin.isValue]
        · exact hc01
        · exact hb03
        · rw [dot2_comm, angleAt_symm]; exact hc01
        · exact ha13
        · rw [dot2_comm, angleAt_symm]; exact hb03
        · rw [dot2_comm, angleAt_symm]; exact ha13
  · have hiff := three_ray_fan_iff
      (hθ.pos (i := 3) (j := 1) (k := 2) (by decide) (by decide) (by decide))
      (hθ.lt_pi (i := 3) (j := 1) (k := 2) (by decide) (by decide) (by decide))
      (hθ.pos (i := 3) (j := 0) (k := 2) (by decide) (by decide) (by decide))
      (hθ.lt_pi (i := 3) (j := 0) (k := 2) (by decide) (by decide) (by decide))
      (hθ.pos (i := 3) (j := 0) (k := 1) (by decide) (by decide) (by decide))
      (hθ.lt_pi (i := 3) (j := 0) (k := 1) (by decide) (by decide) (by decide))
    constructor
    · rintro ⟨u, hun, hdot⟩
      have h3 := hiff.mp ⟨u ⟨0, by decide⟩, u ⟨1, by decide⟩, u ⟨2, by decide⟩,
        hun _, hun _, hun _,
        hdot _ _ (by decide), hdot _ _ (by decide), hdot _ _ (by decide)⟩
      rcases h3 with h | h | h | h
      · exact ⟨3, by change (∑ j : Fin 4, offDiagAngle4 θ 3 j) = 2 * Real.pi; simp only [Fin.sum_univ_four, offDiagAngle4_diag, zero_add, add_zero, ho.2.2.2.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.2.2.2.2]; linarith⟩
      · exact ⟨2, by change (∑ j : Fin 4, offDiagAngle4 θ 3 j) = if (2 : Fin 4) = 3 then 2 * Real.pi else 2 * offDiagAngle4 θ 3 2; simp only [Fin.sum_univ_four, offDiagAngle4_diag, Fin.reduceEq, ↓reduceIte, zero_add, add_zero, ho.2.2.2.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.2.2.2.2]; linarith⟩
      · exact ⟨1, by change (∑ j : Fin 4, offDiagAngle4 θ 3 j) = if (1 : Fin 4) = 3 then 2 * Real.pi else 2 * offDiagAngle4 θ 3 1; simp only [Fin.sum_univ_four, offDiagAngle4_diag, Fin.reduceEq, ↓reduceIte, zero_add, add_zero, ho.2.2.2.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.2.2.2.2]; linarith⟩
      · exact ⟨0, by change (∑ j : Fin 4, offDiagAngle4 θ 3 j) = if (0 : Fin 4) = 3 then 2 * Real.pi else 2 * offDiagAngle4 θ 3 0; simp only [Fin.sum_univ_four, offDiagAngle4_diag, Fin.reduceEq, ↓reduceIte, zero_add, add_zero, ho.2.2.2.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.2.2.2.2]; linarith⟩
    · rintro ⟨ci, hci⟩
      change (∑ j : Fin 4, offDiagAngle4 θ 3 j) = (if ci = 3 then 2 * Real.pi else 2 * offDiagAngle4 θ 3 ci) at hci
      have h3 : angleAt θ 3 1 2 + angleAt θ 3 0 2 + angleAt θ 3 0 1 = 2 * Real.pi ∨
          angleAt θ 3 1 2 + angleAt θ 3 0 2 = angleAt θ 3 0 1 ∨
          angleAt θ 3 1 2 + angleAt θ 3 0 1 = angleAt θ 3 0 2 ∨
          angleAt θ 3 0 2 + angleAt θ 3 0 1 = angleAt θ 3 1 2 := by
        simp only [Fin.sum_univ_four, offDiagAngle4_diag, zero_add, add_zero] at hci
        rw [ho.2.2.2.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.2.2.2.2] at hci
        fin_cases ci
        · change _ = 2 * offDiagAngle4 θ 3 0 at hci; rw [ho.2.2.2.2.2.2.2.2.2.1] at hci; exact Or.inr (Or.inr (Or.inr (by linarith)))
        · change _ = 2 * offDiagAngle4 θ 3 1 at hci; rw [ho.2.2.2.2.2.2.2.2.2.2.1] at hci; exact Or.inr (Or.inr (Or.inl (by linarith)))
        · change _ = 2 * offDiagAngle4 θ 3 2 at hci; rw [ho.2.2.2.2.2.2.2.2.2.2.2] at hci; exact Or.inr (Or.inl (by linarith))
        · simp at hci; left; linarith
      obtain ⟨u0, u1, u2, h0, h1, h2n, hc01, ha12, hb02⟩ := hiff.mpr h3
      refine ⟨fun j => match j.1 with | 0 => u0 | 1 => u1 | _ => u2, ?_, ?_⟩
      · intro ⟨j, hj⟩; fin_cases j <;> simp_all
      · intro ⟨j, hj⟩ ⟨k, hk⟩ hjk
        fin_cases j <;> fin_cases k <;> simp only [Subtype.mk.injEq, ne_eq, not_true_eq_false] at hj hk hjk
        all_goals simp only [Fin.isValue]
        · exact hc01
        · exact hb02
        · rw [dot2_comm, angleAt_symm]; exact hc01
        · exact ha12
        · rw [dot2_comm, angleAt_symm]; exact hb02
        · rw [dot2_comm, angleAt_symm]; exact ha12

lemma hasFan_of_branchCode4 {θ : AngleData 4} (hθ : IsValidAngleData θ) {c : BranchCode4}
    (hc : SatisfiesBranchCode4 c θ) (i : Fin 4) : HasFan θ i :=
  (hasFan_four_iff_exists_code_row hθ i).mpr ⟨c i, hc i⟩

lemma exists_branchCode4_of_allFans {θ : AngleData 4} (hθ : IsValidAngleData θ)
    (hf : ∀ i : Fin 4, HasFan θ i) : ∃ c : BranchCode4, SatisfiesBranchCode4 c θ := by
  choose c hc using fun i => (hasFan_four_iff_exists_code_row hθ i).mp (hf i)
  exact ⟨c, hc⟩

/-- Evaluate `offDiagAngle4 θ i j` when `{i, j, k, l} = Fin 4`. -/
lemma offDiagAngle4_eq_angleAt (θ : AngleData 4) {i j k l : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    offDiagAngle4 θ i j = angleAt θ i k l := by
  unfold offDiagAngle4
  rw [if_neg hij]
  have hset : (Finset.univ.erase i).erase j = {k, l} := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      have hxi : x ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      have hxj : x ≠ j := (Finset.mem_erase.mp hx).1
      -- Since `i, j, k, l` are 4 distinct elements of `Fin 4`, `x ∈ {k, l}`.
      have h4 : ({i, j, k, l} : Finset (Fin 4)) = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_insert_of_notMem (by simp [hij, hik, hil]),
            Finset.card_insert_of_notMem (by simp [hjk, hjl]),
            Finset.card_insert_of_notMem (by simp [hkl]),
            Finset.card_singleton, Fintype.card_fin]
      have hxmem : x ∈ ({i, j, k, l} : Finset (Fin 4)) := by rw [h4]; exact Finset.mem_univ x
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxmem ⊢
      rcases hxmem with rfl | rfl | rfl | rfl
      · exact absurd rfl hxi
      · exact absurd rfl hxj
      · left; rfl
      · right; rfl
    · rw [Finset.card_pair hkl, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  rw [hset]
  rw [Finset.sum_pair hkl, Finset.sum_pair hkl, Finset.sum_pair hkl]
  rcases lt_or_gt_of_ne hkl with hlt | hgt
  · simp [lt_irrefl, hlt, not_lt.mpr (le_of_lt hlt)]
  · simp [lt_irrefl, hgt, not_lt.mpr (le_of_lt hgt), angleAt_symm]

lemma offDiagAngle4_bounds {θ : AngleData 4} (hθ : IsValidAngleData θ) {i j : Fin 4} (hij : i ≠ j) :
    0 < offDiagAngle4 θ i j ∧ offDiagAngle4 θ i j < Real.pi := by
  have hcard : ((Finset.univ.erase i).erase j).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  obtain ⟨k, l, hkl, hset⟩ := Finset.card_eq_two.mp hcard
  have hk : k ∈ (Finset.univ.erase i).erase j := by rw [hset]; simp
  have hl : l ∈ (Finset.univ.erase i).erase j := by rw [hset]; simp
  have hik : i ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1.symm
  have hil : i ≠ l := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1.symm
  have hjk : j ≠ k := (Finset.mem_erase.mp hk).1.symm
  have hjl : j ≠ l := (Finset.mem_erase.mp hl).1.symm
  rw [offDiagAngle4_eq_angleAt θ hij hik hil hjk hjl hkl]
  exact ⟨hθ.pos hik hil hkl, hθ.lt_pi hik hil hkl⟩

lemma colSum_offDiagAngle4_eq_pi {θ : AngleData 4} (hT : SatisfiesT θ) (j : Fin 4) :
    ∑ i : Fin 4, offDiagAngle4 θ i j = Real.pi := by
  have ho := offDiagAngle4_eq θ
  fin_cases j
  · change (∑ i : Fin 4, offDiagAngle4 θ i 0) = Real.pi
    simp only [Fin.sum_univ_four, offDiagAngle4_diag, zero_add]
    rw [ho.2.2.2.1, ho.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.2.2.1]
    have ht := hT 1 2 3 (by decide) (by decide) (by decide)
    linarith
  · change (∑ i : Fin 4, offDiagAngle4 θ i 1) = Real.pi
    simp only [Fin.sum_univ_four, offDiagAngle4_diag, zero_add, add_zero]
    rw [ho.1, ho.2.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.2.2.2.1]
    have ht := hT 0 2 3 (by decide) (by decide) (by decide)
    linarith
  · change (∑ i : Fin 4, offDiagAngle4 θ i 2) = Real.pi
    simp only [Fin.sum_univ_four, offDiagAngle4_diag, zero_add, add_zero]
    rw [ho.2.1, ho.2.2.2.2.1, ho.2.2.2.2.2.2.2.2.2.2.2]
    have ht := hT 0 1 3 (by decide) (by decide) (by decide)
    linarith
  · change (∑ i : Fin 4, offDiagAngle4 θ i 3) = Real.pi
    simp only [Fin.sum_univ_four, offDiagAngle4_diag, zero_add, add_zero]
    rw [ho.2.2.1, ho.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.2.1]
    have ht := hT 0 1 2 (by decide) (by decide) (by decide)
    linarith

/-- Uniqueness of the branch code for any valid four-point angle table. -/
lemma branchCode4_unique {θ : AngleData 4} (hθ : IsValidAngleData θ) {c₁ c₂ : BranchCode4}
    (h1 : SatisfiesBranchCode4 c₁ θ) (h2 : SatisfiesBranchCode4 c₂ θ) : c₁ = c₂ := by
  funext i
  have hr1 := h1 i
  have hr2 := h2 i
  by_contra hne
  by_cases h1i : c₁ i = i
  · have h2i : c₂ i ≠ i := by intro h; exact hne (h1i.trans h.symm)
    rw [if_pos h1i] at hr1; rw [if_neg h2i] at hr2
    linarith [(offDiagAngle4_bounds hθ (Ne.symm h2i)).2]
  · by_cases h2i : c₂ i = i
    · rw [if_neg h1i] at hr1; rw [if_pos h2i] at hr2
      linarith [(offDiagAngle4_bounds hθ (Ne.symm h1i)).2]
    · rw [if_neg h1i] at hr1; rw [if_neg h2i] at hr2
      have hsum_eq : ∑ j : Fin 4, offDiagAngle4 θ i j =
          offDiagAngle4 θ i (c₁ i) + offDiagAngle4 θ i (c₂ i) +
            ∑ j ∈ ((Finset.univ.erase i).erase (c₁ i)).erase (c₂ i), offDiagAngle4 θ i j := by
        have hi0 : offDiagAngle4 θ i i = 0 := by simp [offDiagAngle4]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hi0, zero_add]
        have h1m : c₁ i ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨h1i, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ h1m]
        have h2m : c₂ i ∈ (Finset.univ.erase i).erase (c₁ i) :=
          Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_erase.mpr ⟨h2i, Finset.mem_univ _⟩⟩
        rw [← Finset.add_sum_erase _ _ h2m]; ring
      have hcard : (((Finset.univ.erase i).erase (c₁ i)).erase (c₂ i)).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_erase.mpr ⟨h2i, Finset.mem_univ _⟩⟩),
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h1i, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hcard
      rw [hk, Finset.sum_singleton] at hsum_eq
      have hki : k ≠ i := by
        have hm : k ∈ ((Finset.univ.erase i).erase (c₁ i)).erase (c₂ i) := by rw [hk]; simp
        exact (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).2).1
      linarith [(offDiagAngle4_bounds hθ (Ne.symm hki)).1]

/-! ### Permutation Action on `AngleData 4` -/

/-- Relabel a four-point angle table by a permutation `σ : Equiv.Perm (Fin 4)`. -/
def permAngleData4 (σ : Equiv.Perm (Fin 4)) (θ : AngleData 4) : AngleData 4 :=
  fun t => angleAt θ (σ t.1.1) (σ t.1.2.1) (σ t.1.2.2)

lemma angleAt_permAngleData4 (σ : Equiv.Perm (Fin 4)) (θ : AngleData 4) (i j k : Fin 4) :
    angleAt (permAngleData4 σ θ) i j k = angleAt θ (σ i) (σ j) (σ k) := by
  by_cases hij : i = j
  · subst hij; simp [angleAt_self_left]
  by_cases hik : i = k
  · subst hik; simp [angleAt_self_right]
  by_cases hjk : j = k
  · subst hjk; simp [angleAt_self_pair]
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · rw [angleAt_eq_of_lt _ hij hik hlt]; rfl
  · rw [angleAt_eq_of_gt _ hij hik hgt, permAngleData4, angleAt_symm]

lemma permAngleData4_symm_cancel (σ : Equiv.Perm (Fin 4)) (θ : AngleData 4) :
    permAngleData4 σ.symm (permAngleData4 σ θ) = θ := by
  funext ⟨⟨i, j, k⟩, hij, hik, hjk⟩
  dsimp only [permAngleData4]
  rw [angleAt_permAngleData4, σ.apply_symm_apply, σ.apply_symm_apply, σ.apply_symm_apply,
      angleAt_eq_of_lt _ hij hik hjk]

lemma permAngleData4_valid (σ : Equiv.Perm (Fin 4)) {θ : AngleData 4} (hθ : IsValidAngleData θ) :
    IsValidAngleData (permAngleData4 σ θ) := by
  intro ⟨⟨i, j, k⟩, hij, hik, hjk⟩
  dsimp only [permAngleData4]
  exact ⟨hθ.pos (σ.injective.ne hij) (σ.injective.ne hik) (σ.injective.ne (ne_of_lt hjk)),
         hθ.lt_pi (σ.injective.ne hij) (σ.injective.ne hik) (σ.injective.ne (ne_of_lt hjk))⟩

lemma permAngleData4_satisfiesT (σ : Equiv.Perm (Fin 4)) {θ : AngleData 4} (hT : SatisfiesT θ) :
    SatisfiesT (permAngleData4 σ θ) := by
  intro i j k hij hik hjk
  simp only [angleAt_permAngleData4]
  exact hT (σ i) (σ j) (σ k) (σ.injective.ne hij) (σ.injective.ne hik) (σ.injective.ne hjk)

lemma permAngleData4_hasFan (σ : Equiv.Perm (Fin 4)) {θ : AngleData 4} (i : Fin 4)
    (hf : HasFan θ (σ i)) : HasFan (permAngleData4 σ θ) i := by
  obtain ⟨u, hun, hdot⟩ := hf
  refine ⟨fun j => u ⟨σ j.1, σ.injective.ne j.2⟩, fun j => hun _, fun j k hjk => ?_⟩
  rw [angleAt_permAngleData4]
  exact hdot _ _ (by intro h; apply hjk; apply Subtype.ext; exact σ.injective (congrArg Subtype.val h))

lemma permAngleData4_realizable_iff (σ : Equiv.Perm (Fin 4)) (θ : AngleData 4) :
    IsRealizable (permAngleData4 σ θ) ↔ IsRealizable θ := by
  have hfwd : ∀ (τ : Equiv.Perm (Fin 4)) (φ : AngleData 4),
      IsRealizable (permAngleData4 τ φ) → IsRealizable φ := by
    rintro τ φ ⟨p, hnc, htab⟩
    refine ⟨p ∘ τ.symm, fun i j k hij hik hjk =>
      hnc (τ.symm i) (τ.symm j) (τ.symm k)
        (τ.symm.injective.ne hij) (τ.symm.injective.ne hik) (τ.symm.injective.ne hjk), ?_⟩
    funext ⟨⟨i, j, k⟩, hij, hik, hjk⟩
    have h1 : realizedTable (p ∘ τ.symm) ⟨(i, j, k), hij, hik, hjk⟩ =
        realizedAngle p (τ.symm i) (τ.symm j) (τ.symm k) := rfl
    rw [h1, ← angleAt_realizedTable p (τ.symm.injective.ne hij) (τ.symm.injective.ne hik)
          (τ.symm.injective.ne (ne_of_lt hjk)),
        htab, angleAt_permAngleData4, τ.apply_symm_apply, τ.apply_symm_apply, τ.apply_symm_apply,
        angleAt_eq_of_lt _ hij hik hjk]
  exact ⟨hfwd σ θ, fun h => hfwd σ.symm (permAngleData4 σ θ) (by rwa [permAngleData4_symm_cancel])⟩

lemma offDiagAngle4_permAngleData4 (σ : Equiv.Perm (Fin 4)) (θ : AngleData 4) (i j : Fin 4) :
    offDiagAngle4 (permAngleData4 σ θ) i j = offDiagAngle4 θ (σ i) (σ j) := by
  by_cases hij : i = j
  · subst hij; simp [offDiagAngle4]
  · have hcard : ((Finset.univ.erase i).erase j).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    obtain ⟨k, l, hkl, hset⟩ := Finset.card_eq_two.mp hcard
    have hk : k ∈ (Finset.univ.erase i).erase j := by rw [hset]; simp
    have hl : l ∈ (Finset.univ.erase i).erase j := by rw [hset]; simp
    have hik : i ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1.symm
    have hil : i ≠ l := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1.symm
    have hjk : j ≠ k := (Finset.mem_erase.mp hk).1.symm
    have hjl : j ≠ l := (Finset.mem_erase.mp hl).1.symm
    rw [offDiagAngle4_eq_angleAt _ hij hik hil hjk hjl hkl,
        angleAt_permAngleData4,
        offDiagAngle4_eq_angleAt _ (σ.injective.ne hij) (σ.injective.ne hik)
          (σ.injective.ne hil) (σ.injective.ne hjk) (σ.injective.ne hjl) (σ.injective.ne hkl)]

lemma satisfiesBranchCode4_permAngleData4 (σ : Equiv.Perm (Fin 4)) (θ : AngleData 4)
    (c c₀ : BranchCode4) (hconj : ∀ i, c i = σ.symm (c₀ (σ i))) :
    SatisfiesBranchCode4 c (permAngleData4 σ θ) ↔ SatisfiesBranchCode4 c₀ θ := by
  constructor
  · intro hc i
    have hi := hc (σ.symm i)
    simp only [offDiagAngle4_permAngleData4, σ.apply_symm_apply] at hi
    rw [Fintype.sum_equiv σ (fun j => offDiagAngle4 θ i (σ j)) (fun j => offDiagAngle4 θ i j)
          (fun _ => rfl)] at hi
    have hci : c (σ.symm i) = σ.symm (c₀ i) := by rw [hconj, σ.apply_symm_apply]
    rw [hci] at hi
    have heq : (σ.symm (c₀ i) = σ.symm i) ↔ (c₀ i = i) := σ.symm.injective.eq_iff
    by_cases h : c₀ i = i
    · rw [if_pos (heq.mpr h)] at hi; rw [if_pos h]; exact hi
    · rw [if_neg (mt heq.mp h), σ.apply_symm_apply] at hi; rw [if_neg h]; exact hi
  · intro hc i
    have hi := hc (σ i)
    simp only [offDiagAngle4_permAngleData4]
    rw [Fintype.sum_equiv σ (fun j => offDiagAngle4 θ (σ i) (σ j)) (fun j => offDiagAngle4 θ (σ i) j)
          (fun _ => rfl)]
    rw [hconj i, σ.apply_symm_apply]
    have heq : (σ.symm (c₀ (σ i)) = i) ↔ (c₀ (σ i) = σ i) := by
      constructor <;> intro h
      · have := congrArg σ h; simpa using this
      · rw [h, σ.symm_apply_apply]
    by_cases h : c₀ (σ i) = σ i
    · rw [if_pos (heq.mpr h)]; rw [if_pos h] at hi; exact hi
    · rw [if_neg (mt heq.mp h)]; rw [if_neg h] at hi; exact hi

lemma sineLogF_eq_zero_of_perm3 {θ : AngleData 4} {v x₁ x₂ x₃ y₁ y₂ y₃ : Fin 4}
    (hxv1 : x₁ ≠ v) (hxv2 : x₂ ≠ v) (hxv3 : x₃ ≠ v) (hx12 : x₁ ≠ x₂) (hx13 : x₁ ≠ x₃) (hx23 : x₂ ≠ x₃)
    (hyv1 : y₁ ≠ v) (hyv2 : y₂ ≠ v) (hyv3 : y₃ ≠ v) (hy12 : y₁ ≠ y₂) (hy13 : y₁ ≠ y₃) (hy23 : y₂ ≠ y₃) :
    sineLogF θ v x₁ x₂ x₃ = 0 ↔ sineLogF θ v y₁ y₂ y₃ = 0 := by
  have hmem : ∀ z : Fin 4, z ≠ v → z = x₁ ∨ z = x₂ ∨ z = x₃ := by
    intro z hzv
    have h4 : ({v, x₁, x₂, x₃} : Finset (Fin 4)) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_insert_of_notMem (by simp [hxv1.symm, hxv2.symm, hxv3.symm]),
          Finset.card_insert_of_notMem (by simp [hx12, hx13]),
          Finset.card_insert_of_notMem (by simp [hx23]),
          Finset.card_singleton, Fintype.card_fin]
    have hz : z ∈ ({v, x₁, x₂, x₃} : Finset (Fin 4)) := by rw [h4]; exact Finset.mem_univ z
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact absurd rfl hzv
    · left; rfl
    · right; left; rfl
    · right; right; rfl
  rcases hmem y₁ hyv1 with hy1 | hy1 | hy1 <;>
  rcases hmem y₂ hyv2 with hy2 | hy2 | hy2 <;>
  rcases hmem y₃ hyv3 with hy3 | hy3 | hy3
  all_goals
    first
    | exact absurd (hy1.trans hy2.symm) hy12
    | exact absurd (hy1.trans hy3.symm) hy13
    | exact absurd (hy2.trans hy3.symm) hy23
    | rw [hy1, hy2, hy3]
  · have h : sineLogF θ v x₁ x₃ x₂ = -sineLogF θ v x₁ x₂ x₃ := by
      unfold sineLogF
      rw [sineLogY_antisymm θ v x₁ x₃, sineLogY_antisymm θ v x₃ x₂, sineLogY_antisymm θ v x₂ x₁]; ring
    rw [h]; simp
  · have h : sineLogF θ v x₂ x₁ x₃ = -sineLogF θ v x₁ x₂ x₃ := by
      unfold sineLogF
      rw [sineLogY_antisymm θ v x₂ x₁, sineLogY_antisymm θ v x₁ x₃, sineLogY_antisymm θ v x₃ x₂]; ring
    rw [h]; simp
  · have h : sineLogF θ v x₂ x₃ x₁ = sineLogF θ v x₁ x₂ x₃ := by unfold sineLogF; ring
    rw [h]
  · have h : sineLogF θ v x₃ x₁ x₂ = sineLogF θ v x₁ x₂ x₃ := by unfold sineLogF; ring
    rw [h]
  · have h : sineLogF θ v x₃ x₂ x₁ = -sineLogF θ v x₁ x₂ x₃ := by
      unfold sineLogF
      rw [sineLogY_antisymm θ v x₃ x₂, sineLogY_antisymm θ v x₂ x₁, sineLogY_antisymm θ v x₁ x₃]; ring
    rw [h]; simp

lemma passesHubSpec_permAngleData4 (σ : Equiv.Perm (Fin 4)) (θ : AngleData 4) (h : Fin 4) :
    PassesHubSpec (permAngleData4 σ θ) (quad0123, h) ↔ PassesHubSpec θ (quad0123, σ h) := by
  unfold PassesHubSpec
  have hd1 := hubTuple_distinct (quad0123, h)
  have hd2 := hubTuple_distinct (quad0123, σ h)
  rcases h1eq : hubTuple (quad0123, h) with ⟨a, b, c, d'⟩
  rcases h2eq : hubTuple (quad0123, σ h) with ⟨a', b', c', d''⟩
  rw [h1eq] at hd1; rw [h2eq] at hd2
  have ha : a = h := by
    fin_cases h <;> simp [hubTuple, quad0123] at h1eq <;> exact h1eq.1.symm
  have ha' : a' = σ h := by
    generalize hsh : σ h = k at h2eq ⊢
    fin_cases k <;> simp [hubTuple, quad0123] at h2eq <;> exact h2eq.1.symm
  subst a; subst a'
  dsimp only at hd1 hd2 ⊢
  have hF : sineLogF (permAngleData4 σ θ) h b c d' = sineLogF θ (σ h) (σ b) (σ c) (σ d') := by
    simp only [sineLogF, sineLogY, angleAt_permAngleData4]
  rw [hF]
  exact sineLogF_eq_zero_of_perm3
    (σ.injective.ne hd1.1.symm) (σ.injective.ne hd1.2.1.symm) (σ.injective.ne hd1.2.2.1.symm)
    (σ.injective.ne hd1.2.2.2.1) (σ.injective.ne hd1.2.2.2.2.1) (σ.injective.ne hd1.2.2.2.2.2.1)
    hd2.1.symm hd2.2.1.symm hd2.2.2.1.symm
    hd2.2.2.2.1 hd2.2.2.2.2.1 hd2.2.2.2.2.2.1

/-- Construct a permutation of `Fin 4` sending `h₁ ↦ 0` and `h₂ ↦ 1`. -/
def permTo01 (h₁ h₂ : Fin 4) : Equiv.Perm (Fin 4) :=
  let σ₁ := Equiv.swap h₁ (0 : Fin 4)
  let σ₂ := Equiv.swap (σ₁ h₂) (1 : Fin 4)
  σ₁.trans σ₂

lemma permTo01_spec {h₁ h₂ : Fin 4} (hne : h₁ ≠ h₂) :
    permTo01 h₁ h₂ h₁ = 0 ∧ permTo01 h₁ h₂ h₂ = 1 := by
  unfold permTo01
  dsimp only [Equiv.trans_apply]
  have h10 : Equiv.swap h₁ (0 : Fin 4) h₁ = 0 := Equiv.swap_apply_left _ _
  have h2ne0 : Equiv.swap h₁ (0 : Fin 4) h₂ ≠ 0 := by
    intro h
    exact hne.symm ((Equiv.swap h₁ (0 : Fin 4)).injective (h.trans h10.symm))
  constructor
  · rw [h10, Equiv.swap_apply_of_ne_of_ne h2ne0.symm (by decide)]
  · exact Equiv.swap_apply_left _ _

/-! ### Explicit Witnesses (`witnessTablePi6`, `witness2311`, `squareConfig`) -/

lemma witnessTablePi6_branchCode : SatisfiesBranchCode4 ![2, 0, 3, 1] witnessTablePi6 := by
  have ho := offDiagAngle4_eq witnessTablePi6
  have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  intro i
  fin_cases i
  · change (∑ j : Fin 4, offDiagAngle4 witnessTablePi6 0 j) =
      if (2 : Fin 4) = 0 then 2 * Real.pi else 2 * offDiagAngle4 witnessTablePi6 0 2
    simp only [Fin.sum_univ_four, offDiagAngle4_diag, Fin.reduceEq, ↓reduceIte, zero_add, add_zero]
    rw [ho.1, ho.2.1, ho.2.2.1]
    simp only [angleAt, witnessTablePi6, Fin.isValue, ne_eq, not_false_eq_true,
      Fin.reduceEq, Fin.reduceLT, Fin.val_zero, Fin.val_one, Fin.val_two, hv3, and_self, ↓reduceDIte]
    ring
  · change (∑ j : Fin 4, offDiagAngle4 witnessTablePi6 1 j) =
      if (0 : Fin 4) = 1 then 2 * Real.pi else 2 * offDiagAngle4 witnessTablePi6 1 0
    simp only [Fin.sum_univ_four, offDiagAngle4_diag, Fin.reduceEq, ↓reduceIte, zero_add, add_zero]
    rw [ho.2.2.2.1, ho.2.2.2.2.1, ho.2.2.2.2.2.1]
    simp only [angleAt, witnessTablePi6, Fin.isValue, ne_eq, not_false_eq_true,
      Fin.reduceEq, Fin.reduceLT, Fin.val_zero, Fin.val_one, Fin.val_two, hv3, and_self, ↓reduceDIte]
    ring
  · change (∑ j : Fin 4, offDiagAngle4 witnessTablePi6 2 j) =
      if (3 : Fin 4) = 2 then 2 * Real.pi else 2 * offDiagAngle4 witnessTablePi6 2 3
    simp only [Fin.sum_univ_four, offDiagAngle4_diag, Fin.reduceEq, ↓reduceIte, zero_add, add_zero]
    rw [ho.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.2.1]
    simp only [angleAt, witnessTablePi6, Fin.isValue, ne_eq, not_false_eq_true,
      Fin.reduceEq, Fin.reduceLT, Fin.val_zero, Fin.val_one, Fin.val_two, hv3, and_self, ↓reduceDIte]
    ring
  · change (∑ j : Fin 4, offDiagAngle4 witnessTablePi6 3 j) =
      if (1 : Fin 4) = 3 then 2 * Real.pi else 2 * offDiagAngle4 witnessTablePi6 3 1
    simp only [Fin.sum_univ_four, offDiagAngle4_diag, Fin.reduceEq, ↓reduceIte, zero_add, add_zero]
    rw [ho.2.2.2.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.2.2.2.2]
    simp only [angleAt, witnessTablePi6, Fin.isValue, ne_eq, not_false_eq_true,
      Fin.reduceEq, Fin.reduceLT, Fin.val_zero, Fin.val_one, Fin.val_two, hv3, and_self, ↓reduceDIte]
    ring

lemma witnessTablePi6_allFans (i : Fin 4) : HasFan witnessTablePi6 i :=
  hasFan_of_branchCode4 witnessTablePi6_valid witnessTablePi6_branchCode i

lemma witnessTablePi6_hubs (q : QuadIdx 4) :
    PassesHubSpec witnessTablePi6 (q, 0) ∧
    PassesHubSpec witnessTablePi6 (q, 1) ∧
    ¬ PassesHubSpec witnessTablePi6 (q, 2) ∧
    ¬ PassesHubSpec witnessTablePi6 (q, 3) := by
  rw [quadIdx4_eq q]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold PassesHubSpec
    change sineLogF witnessTablePi6 0 1 2 3 = 0
    exact (sineLogF_eq_zero_iff_sineRatioProd witnessTablePi6_valid
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).mpr
      witnessTablePi6_hub0_pass
  · unfold PassesHubSpec
    change sineLogF witnessTablePi6 1 0 2 3 = 0
    exact (sineLogF_eq_zero_iff_sineRatioProd witnessTablePi6_valid
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).mpr
      witnessTablePi6_hub1_pass
  · unfold PassesHubSpec
    change sineLogF witnessTablePi6 2 0 1 3 ≠ 0
    rw [ne_eq, sineLogF_eq_zero_iff_sineRatioProd witnessTablePi6_valid
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact witnessTablePi6_hub2_fail
  · unfold PassesHubSpec
    change sineLogF witnessTablePi6 3 0 1 2 ≠ 0
    rw [ne_eq, sineLogF_eq_zero_iff_sineRatioProd witnessTablePi6_valid
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact witnessTablePi6_hub3_fail

lemma witnessTablePi6_fails_all_ref (p_ref : Fin 4 → ℝ × ℝ) (hp : NoThreeCollinear p_ref)
    (r : Fin 4) : ¬ SatisfiesLinear (chirotope p_ref) r witnessTablePi6 := by
  intro hlin
  have hcode : SatisfiesBranchCode4 (branchCodeOf4 p_ref) witnessTablePi6 :=
    (satisfiesS_iff_branchCodeOf4 hp witnessTablePi6).mp hlin.1
  have heq : branchCodeOf4 p_ref = ![2, 0, 3, 1] :=
    branchCode4_unique witnessTablePi6_valid hcode witnessTablePi6_branchCode
  have hmem : (![2, 0, 3, 1] : BranchCode4) ∈ ReferenceCodes4 := by
    rw [← heq]; exact branchCodeOf4_mem_ref hp
  have hnot : (![2, 0, 3, 1] : BranchCode4) ∉ ReferenceCodes4 := by decide
  exact hnot hmem

/-- Explicit `π/6` feasible witness for the non-realizable branch code `2311` (`![1, 2, 0, 0]`). -/
noncomputable def witnessTable2311 : AngleData 4 :=
  fun t =>
    let unit := Real.pi / 6
    match t.1.1.1, t.1.2.1.1, t.1.2.2.1 with
    | 0, 1, 2 => 2 * unit
    | 0, 1, 3 => 2 * unit
    | 0, 2, 3 => 4 * unit
    | 1, 0, 2 => 2 * unit
    | 1, 0, 3 => 3 * unit
    | 1, 2, 3 => 1 * unit
    | 2, 0, 1 => 2 * unit
    | 2, 0, 3 => 1 * unit
    | 2, 1, 3 => 3 * unit
    | 3, 0, 1 => 1 * unit
    | 3, 0, 2 => 1 * unit
    | 3, 1, 2 => 2 * unit
    | _, _, _ => 0

lemma witnessTable2311_feasible :
    IsValidAngleData witnessTable2311 ∧ SatisfiesT witnessTable2311 ∧
    SatisfiesBranchCode4 ![1, 2, 0, 0] witnessTable2311 := by
  have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨⟨i, j, k⟩, hij, hik, hjk⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp only [ne_eq, not_true_eq_false, Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two,
        hv3] at hij hik hjk <;>
      try omega
    all_goals simp only [witnessTable2311]; constructor <;> linarith [Real.pi_pos]
  · intro i j k hij hik hjk
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp only [ne_eq, not_true_eq_false] at hij hik hjk <;>
      simp [angleAt, witnessTable2311] <;> ring
  · have ho := offDiagAngle4_eq witnessTable2311
    intro i
    fin_cases i
    · change (∑ j : Fin 4, offDiagAngle4 witnessTable2311 0 j) =
        if (1 : Fin 4) = 0 then 2 * Real.pi else 2 * offDiagAngle4 witnessTable2311 0 1
      simp only [Fin.sum_univ_four, offDiagAngle4_diag, Fin.reduceEq, ↓reduceIte, zero_add, add_zero]
      rw [ho.1, ho.2.1, ho.2.2.1]
      simp only [angleAt, witnessTable2311, Fin.isValue, ne_eq, not_false_eq_true,
        Fin.reduceEq, Fin.reduceLT, Fin.val_zero, Fin.val_one, Fin.val_two, hv3, and_self, ↓reduceDIte]; ring
    · change (∑ j : Fin 4, offDiagAngle4 witnessTable2311 1 j) =
        if (2 : Fin 4) = 1 then 2 * Real.pi else 2 * offDiagAngle4 witnessTable2311 1 2
      simp only [Fin.sum_univ_four, offDiagAngle4_diag, Fin.reduceEq, ↓reduceIte, zero_add, add_zero]
      rw [ho.2.2.2.1, ho.2.2.2.2.1, ho.2.2.2.2.2.1]
      simp only [angleAt, witnessTable2311, Fin.isValue, ne_eq, not_false_eq_true,
        Fin.reduceEq, Fin.reduceLT, Fin.val_zero, Fin.val_one, Fin.val_two, hv3, and_self, ↓reduceDIte]; ring
    · change (∑ j : Fin 4, offDiagAngle4 witnessTable2311 2 j) =
        if (0 : Fin 4) = 2 then 2 * Real.pi else 2 * offDiagAngle4 witnessTable2311 2 0
      simp only [Fin.sum_univ_four, offDiagAngle4_diag, Fin.reduceEq, ↓reduceIte, zero_add, add_zero]
      rw [ho.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.2.1]
      simp only [angleAt, witnessTable2311, Fin.isValue, ne_eq, not_false_eq_true,
        Fin.reduceEq, Fin.reduceLT, Fin.val_zero, Fin.val_one, Fin.val_two, hv3, and_self, ↓reduceDIte]; ring
    · change (∑ j : Fin 4, offDiagAngle4 witnessTable2311 3 j) =
        if (0 : Fin 4) = 3 then 2 * Real.pi else 2 * offDiagAngle4 witnessTable2311 3 0
      simp only [Fin.sum_univ_four, offDiagAngle4_diag, Fin.reduceEq, ↓reduceIte, zero_add, add_zero]
      rw [ho.2.2.2.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.2.2.2.2]
      simp only [angleAt, witnessTable2311, Fin.isValue, ne_eq, not_false_eq_true,
        Fin.reduceEq, Fin.reduceLT, Fin.val_zero, Fin.val_one, Fin.val_two, hv3, and_self, ↓reduceDIte]; ring

/-- Unit square `((0,0), (1,0), (1,1), (0,1))` realizing the convex branch code `![2, 3, 0, 1]`. -/
def squareConfig : Fin 4 → ℝ × ℝ := ![(0, 0), (1, 0), (1, 1), (0, 1)]

lemma squareConfig_noThreeCollinear : NoThreeCollinear squareConfig := by
  intro i j k hij hik hjk
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp only [ne_eq, not_true_eq_false] at hij hik hjk <;>
    norm_num [squareConfig, det2, sub2]

lemma squareConfig_branchCode : SatisfiesBranchCode4 ![2, 3, 0, 1] (realizedTable squareConfig) := by
  have hcode : branchCodeOf4 squareConfig = ![2, 3, 0, 1] := by
    funext i
    fin_cases i <;> norm_num [branchCodeOf4, chiSign4, chirotope, squareConfig, det2, sub2]
  rw [← hcode, ← satisfiesS_iff_branchCodeOf4 squareConfig_noThreeCollinear]
  exact realizedTable_satisfiesS squareConfig_noThreeCollinear

lemma refCode_realizable (c : BranchCode4) (hc : c ∈ ReferenceCodes4) :
    ∃ p : Fin 4 → ℝ × ℝ, NoThreeCollinear p ∧ SatisfiesBranchCode4 c (realizedTable p) := by
  have hperm_real : ∀ (p₀ : Fin 4 → ℝ × ℝ) (hp₀ : NoThreeCollinear p₀) (c₀ : BranchCode4),
      SatisfiesBranchCode4 c₀ (realizedTable p₀) →
      ∀ (σ : Equiv.Perm (Fin 4)), (∀ i, c i = σ.symm (c₀ (σ i))) →
      ∃ p : Fin 4 → ℝ × ℝ, NoThreeCollinear p ∧ SatisfiesBranchCode4 c (realizedTable p) := by
    intro p₀ hp₀ c₀ hc₀ σ hconj
    refine ⟨p₀ ∘ σ, fun i j k hij hik hjk =>
      hp₀ (σ i) (σ j) (σ k) (σ.injective.ne hij) (σ.injective.ne hik) (σ.injective.ne hjk), ?_⟩
    have htab : realizedTable (p₀ ∘ σ) = permAngleData4 σ (realizedTable p₀) := by
      funext ⟨⟨i, j, k⟩, hij, hik, hjk⟩
      change realizedAngle p₀ (σ i) (σ j) (σ k) =
        angleAt (realizedTable p₀) (σ i) (σ j) (σ k)
      exact (angleAt_realizedTable p₀ (σ.injective.ne hij) (σ.injective.ne hik)
        (σ.injective.ne (ne_of_lt hjk))).symm
    rw [htab]
    exact (satisfiesBranchCode4_permAngleData4 σ (realizedTable p₀) c c₀ hconj).mpr hc₀
  have htwin : SatisfiesBranchCode4 ![3, 3, 3, 3] (realizedTable twinConfig1) :=
    theorem1_part4_clockwise_ambiguity.2.2.2.1
  simp only [ReferenceCodes4, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hperm_real squareConfig squareConfig_noThreeCollinear ![2, 3, 0, 1] squareConfig_branchCode
      (Equiv.swap 1 2) (by decide)
  · exact ⟨squareConfig, squareConfig_noThreeCollinear, squareConfig_branchCode⟩
  · exact hperm_real squareConfig squareConfig_noThreeCollinear ![2, 3, 0, 1] squareConfig_branchCode
      (Equiv.swap 2 3) (by decide)
  · exact hperm_real twinConfig1 twinConfig1_noThreeCollinear ![3, 3, 3, 3] htwin
      (Equiv.swap 0 3) (by decide)
  · exact hperm_real twinConfig1 twinConfig1_noThreeCollinear ![3, 3, 3, 3] htwin
      (Equiv.swap 1 3) (by decide)
  · exact hperm_real twinConfig1 twinConfig1_noThreeCollinear ![3, 3, 3, 3] htwin
      (Equiv.swap 2 3) (by decide)
  · exact ⟨twinConfig1, twinConfig1_noThreeCollinear, htwin⟩

/-! ### Exact `37 = 7 + 30` Classification and Rank Formula (`7` vs `8`) -/

/-- The 37 feasible four-point branch codes: the 7 reference codes plus the 30 codes with
no fixed points and no 2-cycles. -/
def FeasibleCodes4 : Finset BranchCode4 :=
  Finset.univ.filter (fun c => c ∈ ReferenceCodes4 ∨ ∀ i : Fin 4, c i ≠ i ∧ c (c i) ≠ i)

lemma feasibleCodes4_cards :
    FeasibleCodes4.card = 37 ∧ ReferenceCodes4 ⊆ FeasibleCodes4 ∧ ReferenceCodes4.card = 7 := by
  refine ⟨by decide, ?_, by decide⟩
  intro c hc
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ c, Or.inl hc⟩

/-- Every code in `FeasibleCodes4 \ ReferenceCodes4` is `S₄`-conjugate to `2311` (`![1, 2, 0, 0]`)
or `2341` (`![1, 2, 3, 0]`). -/
lemma nonref_code_orbit {c : BranchCode4} (hno12 : ∀ i : Fin 4, c i ≠ i ∧ c (c i) ≠ i) :
    ∃ σ : Equiv.Perm (Fin 4),
      (∀ i, c (σ i) = σ (![1, 2, 0, 0] i)) ∨ (∀ i, c (σ i) = σ (![1, 2, 3, 0] i)) := by
  -- Helper building a permutation of `Fin 4` from 4 pairwise distinct elements.
  have mkPerm : ∀ (x0 x1 x2 x3 : Fin 4),
      x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 →
      ∃ σ : Equiv.Perm (Fin 4), σ 0 = x0 ∧ σ 1 = x1 ∧ σ 2 = x2 ∧ σ 3 = x3 := by
    intro x0 x1 x2 x3 h01 h02 h03 h12 h13 h23
    let f : Fin 4 → Fin 4 := ![x0, x1, x2, x3]
    have hinj : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hij ⊢ <;>
        first | rfl | exact absurd hij h01 | exact absurd hij h02 | exact absurd hij h03 |
          exact absurd hij h12 | exact absurd hij h13 | exact absurd hij h23 |
          exact absurd hij.symm h01 | exact absurd hij.symm h02 | exact absurd hij.symm h03 |
          exact absurd hij.symm h12 | exact absurd hij.symm h13 | exact absurd hij.symm h23
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), rfl, rfl, rfl, rfl⟩
  set a : Fin 4 := 0
  set b : Fin 4 := c a
  set d : Fin 4 := c b
  have hab : a ≠ b := (hno12 a).1.symm
  have hbd : b ≠ d := (hno12 b).1.symm
  have had : a ≠ d := (hno12 a).2.symm
  -- Find the unique fourth element `e ∉ {a, b, d}`.
  have hcard : (((Finset.univ.erase a).erase b).erase d).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hbd.symm, Finset.mem_erase.mpr ⟨had.symm, Finset.mem_univ _⟩⟩),
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp hcard
  have he_mem : e ∈ ((Finset.univ.erase a).erase b).erase d := by rw [he]; simp
  have hed : e ≠ d := (Finset.mem_erase.mp he_mem).1
  have heb : e ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp he_mem).2).1
  have hea : e ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp he_mem).2).2).1
  have hall : ∀ x : Fin 4, x = a ∨ x = b ∨ x = d ∨ x = e := by
    intro x
    by_contra h
    push_neg at h
    have hx : x ∈ ((Finset.univ.erase a).erase b).erase d :=
      Finset.mem_erase.mpr ⟨h.2.2.1, Finset.mem_erase.mpr ⟨h.2.1, Finset.mem_erase.mpr ⟨h.1, Finset.mem_univ _⟩⟩⟩
    rw [he, Finset.mem_singleton] at hx
    exact h.2.2.2 hx
  have hcd_ne_d : c d ≠ d := (hno12 d).1
  have hcd_ne_b : c d ≠ b := (hno12 b).2
  have hce_ne_e : c e ≠ e := (hno12 e).1
  rcases hall (c d) with hcd | hcd | hcd | hcd
  · -- 3-cycle `a → b → d → a` with tail `e → c e ∈ {a, b, d}`
    rcases hall (c e) with hce | hce | hce | hce
    · obtain ⟨σ, h0, h1, h2, h3⟩ := mkPerm a b d e hab had hea.symm hbd heb.symm hed.symm
      exact ⟨σ, Or.inl (fun i => by dsimp only [a] at h0; fin_cases i <;> simp [h0, h1, h2, h3, a, b, d, hcd, hce])⟩
    · obtain ⟨σ, h0, h1, h2, h3⟩ := mkPerm b d a e hbd hab.symm heb.symm had.symm hed.symm hea.symm
      exact ⟨σ, Or.inl (fun i => by dsimp only [a] at h0; fin_cases i <;> simp [h0, h1, h2, h3, a, b, d, hcd, hce])⟩
    · obtain ⟨σ, h0, h1, h2, h3⟩ := mkPerm d a b e had.symm hbd.symm hed.symm hab hea.symm heb.symm
      exact ⟨σ, Or.inl (fun i => by dsimp only [a] at h0; fin_cases i <;> simp [h0, h1, h2, h3, a, b, d, hcd, hce])⟩
    · exact absurd hce hce_ne_e
  · exact absurd hcd hcd_ne_b
  · exact absurd hcd hcd_ne_d
  · -- `c d = e`, so `c e ≠ d` (else 2-cycle `d ↔ e`)
    have hce_ne_d : c e ≠ d := by rw [← hcd]; exact (hno12 d).2
    rcases hall (c e) with hce | hce | hce | hce
    · -- 4-cycle `a → b → d → e → a`
      obtain ⟨σ, h0, h1, h2, h3⟩ := mkPerm a b d e hab had hea.symm hbd heb.symm hed.symm
      exact ⟨σ, Or.inr (fun i => by dsimp only [a] at h0; fin_cases i <;> simp [h0, h1, h2, h3, a, b, d, hcd, hce])⟩
    · -- 3-cycle `b → d → e → b` with tail `a → b`
      obtain ⟨σ, h0, h1, h2, h3⟩ := mkPerm b d e a hbd heb.symm hab.symm hed.symm had.symm hea
      exact ⟨σ, Or.inl (fun i => by dsimp only [a] at h0; fin_cases i <;> simp [h0, h1, h2, h3, a, b, d, hcd, hce])⟩
    · exact absurd hce hce_ne_d
    · exact absurd hce hce_ne_e

lemma mem_feasibleCodes4_iff (c : BranchCode4) :
    c ∈ FeasibleCodes4 ↔ IsFeasibleCode4 c := by
  constructor
  · intro hc
    simp only [FeasibleCodes4, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    rcases hc with href | hno12
    · obtain ⟨p, hnc, hbc⟩ := refCode_realizable c href
      exact ⟨realizedTable p, realizedTable_valid hnc, realizedTable_satisfiesT hnc, hbc⟩
    · obtain ⟨σ, h2311 | h2341⟩ := nonref_code_orbit hno12
      · refine ⟨permAngleData4 σ.symm witnessTable2311,
          permAngleData4_valid σ.symm witnessTable2311_feasible.1,
          permAngleData4_satisfiesT σ.symm witnessTable2311_feasible.2.1, ?_⟩
        rw [satisfiesBranchCode4_permAngleData4 σ.symm witnessTable2311 c ![1, 2, 0, 0]]
        · exact witnessTable2311_feasible.2.2
        · intro i; simpa using h2311 (σ.symm i)
      · -- First conjugate `witnessTablePi6` (code `![2, 0, 3, 1]`) to `![1, 2, 3, 0]` via `τ = ![0, 2, 3, 1]`.
        let τ : Equiv.Perm (Fin 4) :=
          Equiv.ofBijective (![0, 2, 3, 1] : Fin 4 → Fin 4) (by decide)
        have hτ : ∀ i : Fin 4, (![1, 2, 3, 0] : BranchCode4) i = τ.symm (![2, 0, 3, 1] (τ i)) := by
          intro i
          apply τ.injective
          rw [τ.apply_symm_apply]
          fin_cases i <;> rfl
        have h2341_w : SatisfiesBranchCode4 ![1, 2, 3, 0] (permAngleData4 τ witnessTablePi6) :=
          (satisfiesBranchCode4_permAngleData4 τ witnessTablePi6 ![1, 2, 3, 0] ![2, 0, 3, 1] hτ).mpr
            witnessTablePi6_branchCode
        refine ⟨permAngleData4 σ.symm (permAngleData4 τ witnessTablePi6),
          permAngleData4_valid σ.symm (permAngleData4_valid τ witnessTablePi6_valid),
          permAngleData4_satisfiesT σ.symm (permAngleData4_satisfiesT τ witnessTablePi6_satisfiesT), ?_⟩
        rw [satisfiesBranchCode4_permAngleData4 σ.symm (permAngleData4 τ witnessTablePi6) c ![1, 2, 3, 0]]
        · exact h2341_w
        · intro i; simpa using h2341 (σ.symm i)
  · rintro ⟨θ, hθ, hT, hbc⟩
    simp only [FeasibleCodes4, Finset.mem_filter, Finset.mem_univ, true_and]
    -- Helper: for any `i ≠ j`, `∑ k, offDiagAngle4 θ i k ≥ 2 * offDiagAngle4 θ i j`,
    -- with strict inequality unless `c i = j`.
    have hrow_ge : ∀ i j : Fin 4, j ≠ i →
        2 * offDiagAngle4 θ i j ≤ ∑ k : Fin 4, offDiagAngle4 θ i k ∧
        (2 * offDiagAngle4 θ i j = ∑ k : Fin 4, offDiagAngle4 θ i k → c i = j) := by
      intro i j hji
      have hri := hbc i
      by_cases hci : c i = i
      · rw [if_pos hci] at hri
        have hlt := (offDiagAngle4_bounds hθ hji.symm).2
        exact ⟨by linarith, fun heq => by linarith⟩
      · rw [if_neg hci] at hri
        by_cases hcj : c i = j
        · exact ⟨by rw [hcj] at hri; linarith, fun _ => hcj⟩
        · -- `c i`, `j`, `i` are 3 distinct vertices; let `k` be the 4th.
          have hsum_split : ∑ x : Fin 4, offDiagAngle4 θ i x =
              offDiagAngle4 θ i (c i) + offDiagAngle4 θ i j +
                ∑ x ∈ ((Finset.univ.erase i).erase (c i)).erase j, offDiagAngle4 θ i x := by
            have hi0 : offDiagAngle4 θ i i = 0 := by simp [offDiagAngle4]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hi0, zero_add]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hci, Finset.mem_univ _⟩)]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hcj, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩⟩)]
            ring
          have hcard : (((Finset.univ.erase i).erase (c i)).erase j).card = 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hcj, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩⟩),
                Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hci, Finset.mem_univ _⟩),
                Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
          obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hcard
          rw [hk, Finset.sum_singleton] at hsum_split
          have hki : k ≠ i := by
            have hm : k ∈ ((Finset.univ.erase i).erase (c i)).erase j := by rw [hk]; simp
            exact (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).2).1
          have hkp := (offDiagAngle4_bounds hθ hki.symm).1
          exact ⟨by linarith, fun heq => by linarith⟩
    -- Total sum of all off-diagonal entries is `4π`.
    have htotal : ∑ i : Fin 4, ∑ j : Fin 4, offDiagAngle4 θ i j = 4 * Real.pi := by
      rw [Finset.sum_comm]
      simp_rw [colSum_offDiagAngle4_eq_pi hT]
      simp [Finset.sum_const, Fintype.card_fin]
    by_cases hstar : ∃ h : Fin 4, c h = h
    · left
      obtain ⟨h, hch⟩ := hstar
      have hsh : ∑ j : Fin 4, offDiagAngle4 θ h j = 2 * Real.pi := by
        have := hbc h; rwa [if_pos hch] at this
      have hrest_sum : ∑ i ∈ Finset.univ.erase h, ∑ j : Fin 4, offDiagAngle4 θ i j = 2 * Real.pi := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ h)] at htotal
        linarith
      have hcol_h : ∑ i ∈ Finset.univ.erase h, (2 * offDiagAngle4 θ i h) = 2 * Real.pi := by
        rw [← Finset.mul_sum]
        have hch0 := colSum_offDiagAngle4_eq_pi hT h
        have hhh : offDiagAngle4 θ h h = 0 := by simp [offDiagAngle4]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ h), hhh, zero_add] at hch0
        linarith
      have heq_all : ∀ i ∈ Finset.univ.erase h,
          2 * offDiagAngle4 θ i h = ∑ j : Fin 4, offDiagAngle4 θ i j := by
        have hdiff : ∑ i ∈ Finset.univ.erase h,
            ((∑ j : Fin 4, offDiagAngle4 θ i j) - 2 * offDiagAngle4 θ i h) = 0 := by
          rw [Finset.sum_sub_distrib, hrest_sum, hcol_h, sub_self]
        intro i hi
        have hnn : ∀ x ∈ Finset.univ.erase h,
            0 ≤ (∑ j : Fin 4, offDiagAngle4 θ x j) - 2 * offDiagAngle4 θ x h := by
          intro x hx
          have := (hrow_ge x h (Finset.mem_erase.mp hx).1.symm).1
          linarith
        have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff i hi
        linarith
      have hc_const : c = fun _ => h := by
        funext i
        by_cases hih : i = h
        · subst hih; exact hch
        · exact (hrow_ge i h (Ne.symm hih)).2 (heq_all i (Finset.mem_erase.mpr ⟨hih, Finset.mem_univ _⟩))
      rw [hc_const]
      fin_cases h <;> decide
    · push_neg at hstar
      by_cases h2cyc : ∃ a : Fin 4, c (c a) = a
      · left
        obtain ⟨a, ha2⟩ := h2cyc
        set b := c a
        have hab : a ≠ b := (hstar a).symm
        have hcb : c b = a := ha2
        have hcard : ((Finset.univ.erase a).erase b).card = 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩),
              Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
        obtain ⟨u, v, huv, hset⟩ := Finset.card_eq_two.mp hcard
        have hu : u ∈ (Finset.univ.erase a).erase b := by rw [hset]; simp
        have hv : v ∈ (Finset.univ.erase a).erase b := by rw [hset]; simp
        have hua : u ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
        have hva : v ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
        have hub : u ≠ b := (Finset.mem_erase.mp hu).1
        have hvb : v ≠ b := (Finset.mem_erase.mp hv).1
        -- Expand row sums and column sums on `{a, b, u, v}`.
        have h4sum : ∀ f : Fin 4 → ℝ, ∑ x : Fin 4, f x = f a + f b + f u + f v := by
          intro f
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩),
              hset, Finset.sum_pair huv]
          ring
        have hcol_a := colSum_offDiagAngle4_eq_pi hT a
        have hcol_b := colSum_offDiagAngle4_eq_pi hT b
        have hcol_u := colSum_offDiagAngle4_eq_pi hT u
        have hcol_v := colSum_offDiagAngle4_eq_pi hT v
        rw [h4sum] at hcol_a hcol_b hcol_u hcol_v
        have hrow_a := hbc a
        have hrow_b := hbc b
        rw [if_neg (hstar a), h4sum] at hrow_a
        rw [if_neg (hstar b), hcb, h4sum] at hrow_b
        have hdiag : ∀ x, offDiagAngle4 θ x x = 0 := fun x => by simp [offDiagAngle4]
        simp only [hdiag] at hcol_a hcol_b hcol_u hcol_v hrow_a hrow_b
        have hge_u := (hrow_ge u v huv.symm).1
        have hge_v := (hrow_ge v u huv).1
        rw [h4sum, hdiag] at hge_u hge_v
        have heq_u : 2 * offDiagAngle4 θ u v = ∑ k : Fin 4, offDiagAngle4 θ u k := by
          rw [h4sum, hdiag]; linarith
        have heq_v : 2 * offDiagAngle4 θ v u = ∑ k : Fin 4, offDiagAngle4 θ v k := by
          rw [h4sum, hdiag]; linarith
        have hcu : c u = v := (hrow_ge u v huv.symm).2 heq_u
        have hcv : c v = u := (hrow_ge v u huv).2 heq_v
        have hinv : ∀ i : Fin 4, c i ≠ i ∧ c (c i) = i := by
          intro i
          have hmem : i = a ∨ i = b ∨ i = u ∨ i = v := by
            by_contra h
            push_neg at h
            have hi : i ∈ (Finset.univ.erase a).erase b :=
              Finset.mem_erase.mpr ⟨h.2.1, Finset.mem_erase.mpr ⟨h.1, Finset.mem_univ _⟩⟩
            rw [hset, Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl
            · exact h.2.2.1 rfl
            · exact h.2.2.2 rfl
          rcases hmem with hi | hi | hi | hi <;> rw [hi]
          · exact ⟨hstar a, ha2⟩
          · exact ⟨hstar b, by rw [hcb]⟩
          · exact ⟨hstar u, by rw [hcu, hcv]⟩
          · exact ⟨hstar v, by rw [hcv, hcu]⟩
        -- Every fixed-point-free involution on `Fin 4` is in `ReferenceCodes4`.
        have hinv_ref : ∀ f : BranchCode4, (∀ i, f i ≠ i ∧ f (f i) = i) → f ∈ ReferenceCodes4 := by
          intro f hf
          have h01 := (hf 0).1; have h02 := (hf 0).2
          have h11 := (hf 1).1; have h12 := (hf 1).2
          have h21 := (hf 2).1; have h22 := (hf 2).2
          have h31 := (hf 3).1; have h32 := (hf 3).2
          have hcases4 : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
            intro x; fin_cases x <;> simp
          have h0_cases : f 0 = 1 ∨ f 0 = 2 ∨ f 0 = 3 := by
            rcases hcases4 (f 0) with hx0 | hx0 | hx0 | hx0
            · exact absurd hx0 h01
            · exact Or.inl hx0
            · exact Or.inr (Or.inl hx0)
            · exact Or.inr (Or.inr hx0)
          rcases h0_cases with h0 | h0 | h0
          · have hf1 : f 1 = 0 := by rw [← h0]; exact h02
            have hf2 : f 2 = 3 := by
              rcases hcases4 (f 2) with hx2 | hx2 | hx2 | hx2
              · exfalso; rw [hx2, h0] at h22; exact (by decide : (1 : Fin 4) ≠ 2) h22
              · exfalso; rw [hx2, hf1] at h22; exact (by decide : (0 : Fin 4) ≠ 2) h22
              · exact absurd hx2 h21
              · exact hx2
            have hf3 : f 3 = 2 := by rw [← hf2]; exact h22
            have hfeq : f = ![1, 0, 3, 2] := by funext i; fin_cases i <;> simp [h0, hf1, hf2, hf3]
            rw [hfeq]; simp [ReferenceCodes4]
          · have hf2 : f 2 = 0 := by rw [← h0]; exact h02
            have hf1 : f 1 = 3 := by
              rcases hcases4 (f 1) with hx1 | hx1 | hx1 | hx1
              · exfalso; rw [hx1, h0] at h12; exact (by decide : (2 : Fin 4) ≠ 1) h12
              · exact absurd hx1 h11
              · exfalso; rw [hx1, hf2] at h12; exact (by decide : (0 : Fin 4) ≠ 1) h12
              · exact hx1
            have hf3 : f 3 = 1 := by rw [← hf1]; exact h12
            have hfeq : f = ![2, 3, 0, 1] := by funext i; fin_cases i <;> simp [h0, hf1, hf2, hf3]
            rw [hfeq]; simp [ReferenceCodes4]
          · have hf3 : f 3 = 0 := by rw [← h0]; exact h02
            have hf1 : f 1 = 2 := by
              rcases hcases4 (f 1) with hx1 | hx1 | hx1 | hx1
              · exfalso; rw [hx1, h0] at h12; exact (by decide : (3 : Fin 4) ≠ 1) h12
              · exact absurd hx1 h11
              · exact hx1
              · exfalso; rw [hx1, hf3] at h12; exact (by decide : (0 : Fin 4) ≠ 1) h12
            have hf2 : f 2 = 1 := by rw [← hf1]; exact h12
            have hfeq : f = ![3, 2, 1, 0] := by funext i; fin_cases i <;> simp [h0, hf1, hf2, hf3]
            rw [hfeq]; simp [ReferenceCodes4]
        exact hinv_ref c hinv
      · right
        push_neg at h2cyc
        exact fun i => ⟨hstar i, h2cyc i⟩

/-! ### Exact Linear Rank of Four-Point Branch Codes (`7` vs `8`) -/

/-- The unique missing vertex `j ∉ {t.1.1, t.1.2.1, t.1.2.2}` for `t : AngleTriple 4`. -/
def missingVertex4 (t : AngleTriple 4) : Fin 4 :=
  if t.1.1 ≠ 0 ∧ t.1.2.1 ≠ 0 ∧ t.1.2.2 ≠ 0 then 0
  else if t.1.1 ≠ 1 ∧ t.1.2.1 ≠ 1 ∧ t.1.2.2 ≠ 1 then 1
  else if t.1.1 ≠ 2 ∧ t.1.2.1 ≠ 2 ∧ t.1.2.2 ≠ 2 then 2
  else 3

lemma missingVertex4_ne (t : AngleTriple 4) :
    missingVertex4 t ≠ t.1.1 ∧ missingVertex4 t ≠ t.1.2.1 ∧ missingVertex4 t ≠ t.1.2.2 := by
  rcases t with ⟨⟨i, j, k⟩, hij, hik, hjk⟩
  have h1 : missingVertex4 ⟨(i, j, k), hij, hik, hjk⟩ ≠ i ∧
      missingVertex4 ⟨(i, j, k), hij, hik, hjk⟩ ≠ j ∧
      missingVertex4 ⟨(i, j, k), hij, hik, hjk⟩ ≠ k := by
    unfold missingVertex4
    dsimp only
    by_cases h0 : i ≠ 0 ∧ j ≠ 0 ∧ k ≠ 0
    · rw [if_pos h0]; exact ⟨h0.1.symm, h0.2.1.symm, h0.2.2.symm⟩
    · rw [if_neg h0]
      by_cases h1' : i ≠ 1 ∧ j ≠ 1 ∧ k ≠ 1
      · rw [if_pos h1']; exact ⟨h1'.1.symm, h1'.2.1.symm, h1'.2.2.symm⟩
      · rw [if_neg h1']
        by_cases h2 : i ≠ 2 ∧ j ≠ 2 ∧ k ≠ 2
        · rw [if_pos h2]; exact ⟨h2.1.symm, h2.2.1.symm, h2.2.2.symm⟩
        · rw [if_neg h2]
          have h0m : (0 : Fin 4) ∈ ({i, j, k} : Finset (Fin 4)) := by
            simp only [Finset.mem_insert, Finset.mem_singleton]; push Not at h0; tauto
          have h1m : (1 : Fin 4) ∈ ({i, j, k} : Finset (Fin 4)) := by
            simp only [Finset.mem_insert, Finset.mem_singleton]; push Not at h1'; tauto
          have h2m : (2 : Fin 4) ∈ ({i, j, k} : Finset (Fin 4)) := by
            simp only [Finset.mem_insert, Finset.mem_singleton]; push Not at h2; tauto
          have hsub : ({0, 1, 2} : Finset (Fin 4)) ⊆ {i, j, k} := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          have hc1 : ({0, 1, 2} : Finset (Fin 4)).card = 3 := by decide
          have hc2 : ({i, j, k} : Finset (Fin 4)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hij, hik]), Finset.card_pair (ne_of_lt hjk)]
          have heq : ({0, 1, 2} : Finset (Fin 4)) = {i, j, k} := Finset.eq_of_subset_of_card_le hsub (by omega)
          have h3n : (3 : Fin 4) ∉ ({i, j, k} : Finset (Fin 4)) := by rw [← heq]; decide
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h3n
          exact ⟨h3n.1, h3n.2.1, h3n.2.2⟩
  exact h1

/-- Bijection between `AngleTriple 4` and off-diagonal pairs `{(i, j) : Fin 4 × Fin 4 // i ≠ j}`. -/
def angleTripleToOffDiag4 (t : AngleTriple 4) : {p : Fin 4 × Fin 4 // p.1 ≠ p.2} :=
  ⟨(t.1.1, missingVertex4 t), (missingVertex4_ne t).1.symm⟩

lemma offDiagAngle4_eq_missing (δ : AngleData 4) (t : AngleTriple 4) :
    offDiagAngle4 δ t.1.1 (missingVertex4 t) = δ t := by
  have ho := offDiagAngle4_eq δ
  rcases t with ⟨⟨i, j, k⟩, hij, hik, hjk⟩
  have h1 : offDiagAngle4 δ i (missingVertex4 ⟨(i, j, k), hij, hik, hjk⟩) = angleAt δ i j k := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp only [ne_eq, not_true_eq_false, Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two,
        show ((3 : Fin 4) : ℕ) = 3 from rfl] at hij hik hjk <;>
      try omega
    all_goals dsimp only [missingVertex4]
    · exact ho.2.2.1
    · exact ho.2.1
    · exact ho.1
    · exact ho.2.2.2.2.2.1
    · exact ho.2.2.2.2.1
    · exact ho.2.2.2.1
    · exact ho.2.2.2.2.2.2.2.2.1
    · exact ho.2.2.2.2.2.2.2.1
    · exact ho.2.2.2.2.2.2.1
    · exact ho.2.2.2.2.2.2.2.2.2.2.2
    · exact ho.2.2.2.2.2.2.2.2.2.2.1
    · exact ho.2.2.2.2.2.2.2.2.2.1
  rw [h1, angleAt_eq_of_lt _ hij hik hjk]

/-- Sign entry `e_c(i, j) = -1` if `c i = j ≠ i`, else `+1`. -/
def branchSign4 (c : BranchCode4) (i j : Fin 4) : ℝ :=
  if c i = j ∧ c i ≠ i then -1 else 1

/-- Linear map of the 4 branch-code row equations and 4 column `(T)` equations. -/
def branchLinMap4 (c : BranchCode4) : AngleData 4 →ₗ[ℝ] (Fin 4 ⊕ Fin 4 → ℝ) where
  toFun δ := fun s =>
    match s with
    | Sum.inl i => (∑ j : Fin 4, offDiagAngle4 δ i j) -
        if c i = i then 0 else 2 * offDiagAngle4 δ i (c i)
    | Sum.inr j => ∑ i : Fin 4, offDiagAngle4 δ i j
  map_add' a b := by
    funext s
    have ho : ∀ i j, offDiagAngle4 (a + b) i j = offDiagAngle4 a i j + offDiagAngle4 b i j := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp [offDiagAngle4]
      · have hcard : ((Finset.univ.erase i).erase j).card = 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ _⟩),
              Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        obtain ⟨k, l, hkl, hset⟩ := Finset.card_eq_two.mp hcard
        have hk : k ∈ (Finset.univ.erase i).erase j := by rw [hset]; simp
        have hl : l ∈ (Finset.univ.erase i).erase j := by rw [hset]; simp
        have hik : i ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1.symm
        have hil : i ≠ l := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1.symm
        have hjk : j ≠ k := (Finset.mem_erase.mp hk).1.symm
        have hjl : j ≠ l := (Finset.mem_erase.mp hl).1.symm
        rw [offDiagAngle4_eq_angleAt (a + b) hij hik hil hjk hjl hkl,
            offDiagAngle4_eq_angleAt a hij hik hil hjk hjl hkl,
            offDiagAngle4_eq_angleAt b hij hik hil hjk hjl hkl, angleAt_add]
    cases s with
    | inl i => simp only [Pi.add_apply, ho, Finset.sum_add_distrib]; split_ifs <;> ring
    | inr j => simp only [Pi.add_apply, ho, Finset.sum_add_distrib]
  map_smul' r a := by
    funext s
    have ho : ∀ i j, offDiagAngle4 (r • a) i j = r * offDiagAngle4 a i j := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp [offDiagAngle4]
      · have hcard : ((Finset.univ.erase i).erase j).card = 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ _⟩),
              Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        obtain ⟨k, l, hkl, hset⟩ := Finset.card_eq_two.mp hcard
        have hk : k ∈ (Finset.univ.erase i).erase j := by rw [hset]; simp
        have hl : l ∈ (Finset.univ.erase i).erase j := by rw [hset]; simp
        have hik : i ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1.symm
        have hil : i ≠ l := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1.symm
        have hjk : j ≠ k := (Finset.mem_erase.mp hk).1.symm
        have hjl : j ≠ l := (Finset.mem_erase.mp hl).1.symm
        rw [offDiagAngle4_eq_angleAt (r • a) hij hik hil hjk hjl hkl,
            offDiagAngle4_eq_angleAt a hij hik hil hjk hjl hkl, angleAt_smul]
    cases s with
    | inl i => simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ho, ← Finset.mul_sum]
               split_ifs <;> ring
    | inr j => simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ho, ← Finset.mul_sum]

/-- Transpose of `branchLinMap4 c`. -/
def branchDualMap4 (c : BranchCode4) : (Fin 4 ⊕ Fin 4 → ℝ) →ₗ[ℝ] AngleData 4 where
  toFun v := fun t => v (Sum.inl t.1.1) * branchSign4 c t.1.1 (missingVertex4 t) +
      v (Sum.inr (missingVertex4 t))
  map_add' a b := by funext t; simp [add_mul]; ring
  map_smul' r a := by funext t; simp [mul_add, mul_assoc]

lemma ker_branchLinMap4 (c : BranchCode4) :
    LinearMap.ker (branchLinMap4 c) = BranchCodeHomSpace4 c := by
  ext δ
  simp only [LinearMap.mem_ker, BranchCodeHomSpace4, Submodule.mem_mk, AddSubmonoid.mem_mk,
    AddSubsemigroup.mem_mk, Set.mem_setOf_eq, funext_iff, Pi.zero_apply]
  constructor
  · intro h
    constructor
    · intro i
      have hi := h (Sum.inl i)
      dsimp only [branchLinMap4, LinearMap.coe_mk, AddHom.coe_mk] at hi
      linarith
    · intro i j k hij hik hjk
      have ho := offDiagAngle4_eq δ
      have hcol : ∀ m : Fin 4, ∑ x : Fin 4, offDiagAngle4 δ x m = 0 := fun m => h (Sum.inr m)
      have h0 := hcol 0; have h1 := hcol 1; have h2 := hcol 2; have h3 := hcol 3
      simp only [Fin.sum_univ_four, offDiagAngle4_diag, zero_add, add_zero] at h0 h1 h2 h3
      rw [ho.2.2.2.1, ho.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.2.2.1] at h0
      rw [ho.1, ho.2.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.2.2.2.1] at h1
      rw [ho.2.1, ho.2.2.2.2.1, ho.2.2.2.2.2.2.2.2.2.2.2] at h2
      rw [ho.2.2.1, ho.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.2.1] at h3
      have hsym : ∀ x y z : Fin 4, angleAt δ x y z = angleAt δ x z y := fun x y z => angleAt_symm δ x y z
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp only [ne_eq, not_true_eq_false] at hij hik hjk <;>
        simp only [Fin.mk_zero, Fin.mk_one, show (⟨2, by decide⟩ : Fin 4) = 2 from rfl,
          show (⟨3, by decide⟩ : Fin 4) = 3 from rfl] <;>
        linarith [h0, h1, h2, h3,
          hsym 0 1 2, hsym 0 1 3, hsym 0 2 3,
          hsym 1 0 2, hsym 1 0 3, hsym 1 2 3,
          hsym 2 0 1, hsym 2 0 3, hsym 2 1 3,
          hsym 3 0 1, hsym 3 0 2, hsym 3 1 2]
  · rintro ⟨hrow, hcol⟩ s
    cases s with
    | inl i =>
      dsimp only [branchLinMap4, LinearMap.coe_mk, AddHom.coe_mk]
      linarith [hrow i]
    | inr m =>
      dsimp only [branchLinMap4, LinearMap.coe_mk, AddHom.coe_mk]
      have ho := offDiagAngle4_eq δ
      fin_cases m
      · change (∑ i : Fin 4, offDiagAngle4 δ i 0) = 0
        simp only [Fin.sum_univ_four, offDiagAngle4_diag, zero_add]
        rw [ho.2.2.2.1, ho.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.2.2.1]
        linarith [hcol 1 2 3 (by decide) (by decide) (by decide)]
      · change (∑ i : Fin 4, offDiagAngle4 δ i 1) = 0
        simp only [Fin.sum_univ_four, offDiagAngle4_diag, add_zero]
        rw [ho.1, ho.2.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.2.2.2.1]
        linarith [hcol 0 2 3 (by decide) (by decide) (by decide)]
      · change (∑ i : Fin 4, offDiagAngle4 δ i 2) = 0
        simp only [Fin.sum_univ_four, offDiagAngle4_diag, add_zero]
        rw [ho.2.1, ho.2.2.2.2.1, ho.2.2.2.2.2.2.2.2.2.2.2]
        linarith [hcol 0 1 3 (by decide) (by decide) (by decide)]
      · change (∑ i : Fin 4, offDiagAngle4 δ i 3) = 0
        simp only [Fin.sum_univ_four, offDiagAngle4_diag, add_zero]
        rw [ho.2.2.1, ho.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.2.1]
        linarith [hcol 0 1 2 (by decide) (by decide) (by decide)]

lemma inner_branchLinMap4_eq_dual (c : BranchCode4) (δ : AngleData 4) (v : Fin 4 ⊕ Fin 4 → ℝ) :
    ∑ s : Fin 4 ⊕ Fin 4, v s * branchLinMap4 c δ s =
      ∑ t : AngleTriple 4, δ t * branchDualMap4 c v t := by
  have hbij : Function.Bijective angleTripleToOffDiag4 := by
    refine (Fintype.bijective_iff_injective_and_card angleTripleToOffDiag4).mpr ⟨?_, ?_⟩
    · intro t1 t2 h
      have hpair : (t1.1.1, missingVertex4 t1) = (t2.1.1, missingVertex4 t2) := congrArg Subtype.val h
      have hi : t1.1.1 = t2.1.1 := (Prod.mk.inj hpair).1
      have hm : missingVertex4 t1 = missingVertex4 t2 := (Prod.mk.inj hpair).2
      have hset_of : ∀ t : AngleTriple 4,
          ({t.1.2.1, t.1.2.2} : Finset (Fin 4)) = (Finset.univ.erase t.1.1).erase (missingVertex4 t) := by
        intro t
        have hne := missingVertex4_ne t
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_erase.mpr ⟨hne.2.1.symm, Finset.mem_erase.mpr ⟨t.2.1.symm, Finset.mem_univ _⟩⟩
          · exact Finset.mem_erase.mpr ⟨hne.2.2.symm, Finset.mem_erase.mpr ⟨t.2.2.1.symm, Finset.mem_univ _⟩⟩
        · rw [Finset.card_pair (ne_of_lt t.2.2.2),
              Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.1, Finset.mem_univ _⟩),
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      have hjk_set : ({t1.1.2.1, t1.1.2.2} : Finset (Fin 4)) = {t2.1.2.1, t2.1.2.2} := by
        rw [hset_of t1, hset_of t2, hi, hm]
      have h1m : t1.1.2.1 ∈ ({t2.1.2.1, t2.1.2.2} : Finset (Fin 4)) := by rw [← hjk_set]; simp
      have h2m : t1.1.2.2 ∈ ({t2.1.2.1, t2.1.2.2} : Finset (Fin 4)) := by rw [← hjk_set]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1m h2m
      have hj : t1.1.2.1 = t2.1.2.1 ∧ t1.1.2.2 = t2.1.2.2 := by
        rcases h1m with h1 | h1 <;> rcases h2m with h2 | h2
        · exfalso; exact ne_of_lt t1.2.2.2 (h1.trans h2.symm)
        · exact ⟨h1, h2⟩
        · exfalso; exact absurd (lt_trans (h1 ▸ h2 ▸ t1.2.2.2) t2.2.2.2) (lt_irrefl _)
        · exfalso; exact ne_of_lt t1.2.2.2 (h1.trans h2.symm)
      exact Subtype.ext (Prod.ext hi (Prod.ext hj.1 hj.2))
    · rw [card_angleTriple]; decide
  let e := Equiv.ofBijective angleTripleToOffDiag4 hbij
  have hrhs : ∑ t : AngleTriple 4, δ t * branchDualMap4 c v t =
      ∑ p : {p : Fin 4 × Fin 4 // p.1 ≠ p.2},
        offDiagAngle4 δ p.1.1 p.1.2 * (v (Sum.inl p.1.1) * branchSign4 c p.1.1 p.1.2 + v (Sum.inr p.1.2)) := by
    refine Fintype.sum_equiv e _ _ (fun t => ?_)
    have h1 : (e t).1 = (t.1.1, missingVertex4 t) := rfl
    dsimp only [branchDualMap4, LinearMap.coe_mk, AddHom.coe_mk]
    rw [h1, offDiagAngle4_eq_missing]
  rw [hrhs, Fintype.sum_sum_type]
  -- Expand off-diagonal sum into double sum over `Fin 4 × Fin 4` (diagonal terms vanish since `offDiagAngle4 δ i i = 0`).
  have hdouble :
      ∑ p : {p : Fin 4 × Fin 4 // p.1 ≠ p.2},
        offDiagAngle4 δ p.1.1 p.1.2 * (v (Sum.inl p.1.1) * branchSign4 c p.1.1 p.1.2 + v (Sum.inr p.1.2)) =
      ∑ i : Fin 4, ∑ j : Fin 4,
        offDiagAngle4 δ i j * (v (Sum.inl i) * branchSign4 c i j + v (Sum.inr j)) := by
    have hsub_eq :
        ∑ p : {p : Fin 4 × Fin 4 // p.1 ≠ p.2},
          offDiagAngle4 δ p.1.1 p.1.2 * (v (Sum.inl p.1.1) * branchSign4 c p.1.1 p.1.2 + v (Sum.inr p.1.2)) =
        ∑ p ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 ≠ p.2),
          offDiagAngle4 δ p.1 p.2 * (v (Sum.inl p.1) * branchSign4 c p.1 p.2 + v (Sum.inr p.2)) := by
      refine (Fintype.sum_equiv
        ({ toFun := fun p => ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩⟩
           invFun := fun p => ⟨p.1, (Finset.mem_filter.mp p.2).2⟩
           left_inv := fun _ => rfl
           right_inv := fun _ => rfl } :
          {p : Fin 4 × Fin 4 // p.1 ≠ p.2} ≃
            ↥(Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 ≠ p.2)))
        (fun p => offDiagAngle4 δ p.1.1 p.1.2 * (v (Sum.inl p.1.1) * branchSign4 c p.1.1 p.1.2 + v (Sum.inr p.1.2)))
        (fun p => offDiagAngle4 δ p.1.1 p.1.2 * (v (Sum.inl p.1.1) * branchSign4 c p.1.1 p.1.2 + v (Sum.inr p.1.2)))
        (fun _ => rfl)).trans
        (Finset.sum_coe_sort (Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 ≠ p.2))
          (fun p => offDiagAngle4 δ p.1 p.2 * (v (Sum.inl p.1) * branchSign4 c p.1 p.2 + v (Sum.inr p.2))))
    rw [hsub_eq, Finset.sum_filter, ← Fintype.sum_prod_type']
    apply Finset.sum_congr rfl
    intro ⟨i, j⟩ _
    by_cases hij : i = j
    · subst hij; simp [offDiagAngle4]
    · simp [hij]
  rw [hdouble]
  simp_rw [mul_add, Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl; intro i _
    dsimp only [branchLinMap4, LinearMap.coe_mk, AddHom.coe_mk]
    have hsplit : ∑ j : Fin 4, offDiagAngle4 δ i j * (v (Sum.inl i) * branchSign4 c i j) =
        v (Sum.inl i) * ∑ j : Fin 4, offDiagAngle4 δ i j * branchSign4 c i j := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    rw [hsplit]
    by_cases hci : c i = i
    · rw [if_pos hci, sub_zero]
      congr 1; apply Finset.sum_congr rfl; intro j _
      simp [branchSign4, hci]
    · rw [if_neg hci]
      have hterm : ∑ j : Fin 4, offDiagAngle4 δ i j * branchSign4 c i j =
          (∑ j : Fin 4, offDiagAngle4 δ i j) - 2 * offDiagAngle4 δ i (c i) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (c i)),
            ← Finset.add_sum_erase _ (fun j => offDiagAngle4 δ i j) (Finset.mem_univ (c i))]
        have h1 : branchSign4 c i (c i) = -1 := by simp [branchSign4, hci]
        rw [h1]
        have hrest : ∑ j ∈ Finset.univ.erase (c i), offDiagAngle4 δ i j * branchSign4 c i j =
            ∑ j ∈ Finset.univ.erase (c i), offDiagAngle4 δ i j := by
          apply Finset.sum_congr rfl; intro j hj
          have hjne : c i ≠ j := (Finset.mem_erase.mp hj).1.symm
          simp [branchSign4, hjne]
        rw [hrest]; ring
      rw [hterm]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    dsimp only [branchLinMap4, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; ring

lemma branchCodeRank4_eq_eight_sub_ker (c : BranchCode4) :
    branchCodeRank4 c = 8 - Module.finrank ℝ (LinearMap.ker (branchDualMap4 c)) := by
  unfold branchCodeRank4
  rw [← ker_branchLinMap4 c]
  have h1 := LinearMap.finrank_range_add_finrank_ker (branchLinMap4 c)
  have hcard12 : Module.finrank ℝ (AngleData 4) = 12 := by
    rw [Module.finrank_fintype_fun_eq_card, card_angleTriple]; decide
  rw [hcard12] at h1
  have hrank_eq : Module.finrank ℝ (LinearMap.range (branchLinMap4 c)) =
      Module.finrank ℝ (LinearMap.range (branchDualMap4 c)) := by
    -- Standard finite-dimensional transpose rank equality via annihilator / orthogonal complement!
    let orthRange : Submodule ℝ (Fin 4 ⊕ Fin 4 → ℝ) := LinearMap.ker (branchDualMap4 c)
    have hdir : LinearMap.range (branchLinMap4 c) ⊓ orthRange = ⊥ := by
      rw [eq_bot_iff]
      rintro y ⟨⟨δ, rfl⟩, hy⟩
      rw [Submodule.mem_bot]
      have h0 : ∑ s : Fin 4 ⊕ Fin 4, branchLinMap4 c δ s * branchLinMap4 c δ s = 0 := by
        rw [inner_branchLinMap4_eq_dual]
        dsimp only [orthRange] at hy
        rw [SetLike.mem_coe, LinearMap.mem_ker] at hy
        rw [hy]; simp
      have hsq : ∀ s, 0 ≤ branchLinMap4 c δ s * branchLinMap4 c δ s := fun s => mul_self_nonneg _
      funext s
      have hs := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => hsq s)).mp h0 s (Finset.mem_univ s)
      exact mul_self_eq_zero.mp hs
    have hsup : LinearMap.range (branchLinMap4 c) ⊔ orthRange = ⊤ := by
      by_contra hne
      exact hne (by
        have hle1 : Module.finrank ℝ (LinearMap.range (branchLinMap4 c)) +
            Module.finrank ℝ (LinearMap.ker (branchDualMap4 c)) ≤ 8 := by
          have := Submodule.finrank_sup_add_finrank_inf_eq
            (LinearMap.range (branchLinMap4 c)) (LinearMap.ker (branchDualMap4 c))
          rw [hdir, finrank_bot, add_zero] at this
          have htop : Module.finrank ℝ ↥(LinearMap.range (branchLinMap4 c) ⊔
              LinearMap.ker (branchDualMap4 c)) ≤ Module.finrank ℝ (Fin 4 ⊕ Fin 4 → ℝ) :=
            Submodule.finrank_le _
          have hcard8 : Module.finrank ℝ (Fin 4 ⊕ Fin 4 → ℝ) = 8 := by
            rw [Module.finrank_fintype_fun_eq_card]; decide
          omega
        have hdir2 : LinearMap.range (branchDualMap4 c) ⊓ LinearMap.ker (branchLinMap4 c) = ⊥ := by
          rw [eq_bot_iff]
          rintro δ ⟨⟨v, rfl⟩, hδ⟩
          rw [Submodule.mem_bot]
          have h0 : ∑ t : AngleTriple 4, branchDualMap4 c v t * branchDualMap4 c v t = 0 := by
            rw [← inner_branchLinMap4_eq_dual]
            rw [SetLike.mem_coe, LinearMap.mem_ker] at hδ
            rw [hδ]; simp
          funext t
          have ht := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => mul_self_nonneg _)).mp
            h0 t (Finset.mem_univ t)
          exact mul_self_eq_zero.mp ht
        have hle2 : Module.finrank ℝ (LinearMap.range (branchDualMap4 c)) +
            Module.finrank ℝ (LinearMap.ker (branchLinMap4 c)) ≤ 12 := by
          have := Submodule.finrank_sup_add_finrank_inf_eq
            (LinearMap.range (branchDualMap4 c)) (LinearMap.ker (branchLinMap4 c))
          rw [hdir2, finrank_bot, add_zero] at this
          have htop : Module.finrank ℝ ↥(LinearMap.range (branchDualMap4 c) ⊔
              LinearMap.ker (branchLinMap4 c)) ≤ Module.finrank ℝ (AngleData 4) :=
            Submodule.finrank_le _
          omega
        have h2 := LinearMap.finrank_range_add_finrank_ker (branchDualMap4 c)
        have hcard8 : Module.finrank ℝ (Fin 4 ⊕ Fin 4 → ℝ) = 8 := by
          rw [Module.finrank_fintype_fun_eq_card]; decide
        rw [hcard8] at h2
        have htop_eq : Module.finrank ℝ ↥(LinearMap.range (branchLinMap4 c) ⊔ orthRange) =
            Module.finrank ℝ (Fin 4 ⊕ Fin 4 → ℝ) := by
          have := Submodule.finrank_sup_add_finrank_inf_eq
            (LinearMap.range (branchLinMap4 c)) orthRange
          rw [hdir, finrank_bot, add_zero] at this
          dsimp only [orthRange] at this ⊢
          omega
        exact Submodule.eq_top_of_finrank_eq htop_eq)
    have h2 := LinearMap.finrank_range_add_finrank_ker (branchDualMap4 c)
    have hcard8 : Module.finrank ℝ (Fin 4 ⊕ Fin 4 → ℝ) = 8 := by
      rw [Module.finrank_fintype_fun_eq_card]; decide
    rw [hcard8] at h2
    have h3 := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range (branchLinMap4 c)) orthRange
    rw [hsup, hdir, finrank_bot, add_zero, finrank_top, hcard8] at h3
    dsimp only [orthRange] at h3
    omega
  have h2 := LinearMap.finrank_range_add_finrank_ker (branchDualMap4 c)
  have hcard8 : Module.finrank ℝ (Fin 4 ⊕ Fin 4 → ℝ) = 8 := by
    rw [Module.finrank_fintype_fun_eq_card]; decide
  rw [hcard8] at h2
  omega

lemma mem_ker_branchDualMap4_iff (c : BranchCode4) (v : Fin 4 ⊕ Fin 4 → ℝ) :
    v ∈ LinearMap.ker (branchDualMap4 c) ↔
      ∀ i j : Fin 4, i ≠ j → v (Sum.inl i) * branchSign4 c i j + v (Sum.inr j) = 0 := by
  rw [LinearMap.mem_ker, funext_iff]
  constructor
  · intro h i j hij
    have hcard : ((Finset.univ.erase i).erase j).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    obtain ⟨k, l, hkl, hset⟩ := Finset.card_eq_two.mp hcard
    have hk : k ∈ (Finset.univ.erase i).erase j := by rw [hset]; simp
    have hl : l ∈ (Finset.univ.erase i).erase j := by rw [hset]; simp
    have hik : i ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1.symm
    have hil : i ≠ l := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1.symm
    have hjk : j ≠ k := (Finset.mem_erase.mp hk).1.symm
    have hjl : j ≠ l := (Finset.mem_erase.mp hl).1.symm
    let a := min k l
    let b := max k l
    have hab : a < b := lt_of_le_of_ne (min_le_max) (by
      rcases lt_or_gt_of_ne hkl with hlt | hgt
      · simp [a, b, min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt), hkl]
      · simp [a, b, min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt), hkl.symm])
    have hia : i ≠ a := by dsimp only [a]; rcases min_choice k l with h1 | h1 <;> rw [h1] <;> assumption
    have hib : i ≠ b := by dsimp only [b]; rcases max_choice k l with h1 | h1 <;> rw [h1] <;> assumption
    let t : AngleTriple 4 := ⟨(i, a, b), hia, hib, hab⟩
    have hmiss : missingVertex4 t = j := by
      have hja : j ≠ a := by dsimp only [a]; rcases min_choice k l with h1 | h1 <;> rw [h1] <;> assumption
      have hjb : j ≠ b := by dsimp only [b]; rcases max_choice k l with h1 | h1 <;> rw [h1] <;> assumption
      have hm_ne : missingVertex4 t ≠ i ∧ missingVertex4 t ≠ a ∧ missingVertex4 t ≠ b :=
        missingVertex4_ne t
      have h4 : ({i, a, b, j} : Finset (Fin 4)) = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_insert_of_notMem (by simp [hia, hib, hij]),
            Finset.card_insert_of_notMem (by simp [ne_of_lt hab, hja.symm]),
            Finset.card_insert_of_notMem (by simp [hjb.symm]),
            Finset.card_singleton, Fintype.card_fin]
      have hmem : missingVertex4 t ∈ ({i, a, b, j} : Finset (Fin 4)) := by
        rw [h4]; exact Finset.mem_univ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h1 | h1 | h1 | h1
      · exact absurd h1 hm_ne.1
      · exact absurd h1 hm_ne.2.1
      · exact absurd h1 hm_ne.2.2
      · exact h1
    have ht := h t
    dsimp only [branchDualMap4, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at ht
    rwa [hmiss] at ht
  · intro h t
    dsimp only [branchDualMap4, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    have hne : t.1.1 ≠ missingVertex4 t := (angleTripleToOffDiag4 t).2
    exact h t.1.1 (missingVertex4 t) hne

lemma finrank_ker_branchDualMap4_le_one (c : BranchCode4) :
    Module.finrank ℝ (LinearMap.ker (branchDualMap4 c)) ≤ 1 := by
  let eval0 : LinearMap.ker (branchDualMap4 c) →ₗ[ℝ] ℝ :=
    { toFun := fun v => v.1 (Sum.inl 0)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective eval0 := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro ⟨v, hv⟩ h0
    rw [LinearMap.mem_ker] at h0
    rw [Submodule.mem_bot]
    apply Subtype.ext
    rw [mem_ker_branchDualMap4_iff] at hv
    have h0' : v (Sum.inl 0) = 0 := h0
    have hmu_ne0 : ∀ j : Fin 4, j ≠ 0 → v (Sum.inr j) = 0 := by
      intro j hj0
      have := hv 0 j hj0.symm
      rw [h0', zero_mul, zero_add] at this
      exact this
    have hlam_all : ∀ i : Fin 4, v (Sum.inl i) = 0 := by
      intro i
      by_cases hi0 : i = 0
      · subst hi0; exact h0'
      · -- Pick `j ∉ {0, i}` (exists since `4 ≥ 3`).
        have hex : ∃ j : Fin 4, j ≠ 0 ∧ j ≠ i := by
          fin_cases i
          · exact absurd rfl hi0
          · exact ⟨2, by decide, by decide⟩
          · exact ⟨1, by decide, by decide⟩
          · exact ⟨1, by decide, by decide⟩
        obtain ⟨j, hj0, hji⟩ := hex
        have h1 := hv i j hji.symm
        rw [hmu_ne0 j hj0, add_zero] at h1
        have hs : branchSign4 c i j ≠ 0 := by unfold branchSign4; split_ifs <;> norm_num
        exact (mul_eq_zero.mp h1).resolve_right hs
    have hmu0 : v (Sum.inr 0) = 0 := by
      have := hv 1 0 (by decide)
      rw [hlam_all 1, zero_mul, zero_add] at this
      exact this
    funext s
    cases s with
    | inl i => exact hlam_all i
    | inr j =>
      by_cases hj0 : j = 0
      · subst hj0; exact hmu0
      · exact hmu_ne0 j hj0
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  simpa using hle

lemma branchCodeRank4_ref {c : BranchCode4} (hc : c ∈ ReferenceCodes4) :
    branchCodeRank4 c = 7 := by
  rw [branchCodeRank4_eq_eight_sub_ker]
  have hle := finrank_ker_branchDualMap4_le_one c
  have hpos : 0 < Module.finrank ℝ (LinearMap.ker (branchDualMap4 c)) := by
    suffices hne : ∃ v : Fin 4 ⊕ Fin 4 → ℝ, v ∈ LinearMap.ker (branchDualMap4 c) ∧ v ≠ 0 by
      obtain ⟨v, hv, hvn⟩ := hne
      rw [Module.finrank_pos_iff]
      exact ⟨⟨⟨v, hv⟩, 0, by intro h; exact hvn (congrArg Subtype.val h)⟩⟩
    simp only [ReferenceCodes4, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨fun s => match s with
        | Sum.inl i => if i = 0 ∨ i = 1 then 1 else -1
        | Sum.inr j => if j = 0 ∨ j = 1 then 1 else -1, ?_, ?_⟩
      · rw [mem_ker_branchDualMap4_iff]
        intro i j hij; fin_cases i <;> fin_cases j <;>
          simp only [ne_eq, not_true_eq_false] at hij <;> norm_num [branchSign4]
      · intro h; have := congrFun h (Sum.inl 0); norm_num at this
    · refine ⟨fun s => match s with
        | Sum.inl i => if i = 0 ∨ i = 2 then 1 else -1
        | Sum.inr j => if j = 0 ∨ j = 2 then 1 else -1, ?_, ?_⟩
      · rw [mem_ker_branchDualMap4_iff]
        intro i j hij; fin_cases i <;> fin_cases j <;>
          simp only [ne_eq, not_true_eq_false] at hij <;> norm_num [branchSign4]
      · intro h; have := congrFun h (Sum.inl 0); norm_num at this
    · refine ⟨fun s => match s with
        | Sum.inl i => if i = 0 ∨ i = 3 then 1 else -1
        | Sum.inr j => if j = 0 ∨ j = 3 then 1 else -1, ?_, ?_⟩
      · rw [mem_ker_branchDualMap4_iff]
        intro i j hij; fin_cases i <;> fin_cases j <;>
          simp only [ne_eq, not_true_eq_false] at hij <;> norm_num [branchSign4]
      · intro h; have := congrFun h (Sum.inl 0); norm_num at this
    · refine ⟨fun s => match s with
        | Sum.inl _ => 1
        | Sum.inr j => if j = 0 then 1 else -1, ?_, ?_⟩
      · rw [mem_ker_branchDualMap4_iff]
        intro i j hij; fin_cases i <;> fin_cases j <;>
          simp only [ne_eq, not_true_eq_false] at hij <;> norm_num [branchSign4]
      · intro h; have := congrFun h (Sum.inl 0); norm_num at this
    · refine ⟨fun s => match s with
        | Sum.inl _ => 1
        | Sum.inr j => if j = 1 then 1 else -1, ?_, ?_⟩
      · rw [mem_ker_branchDualMap4_iff]
        intro i j hij; fin_cases i <;> fin_cases j <;>
          simp only [ne_eq, not_true_eq_false] at hij <;> norm_num [branchSign4]
      · intro h; have := congrFun h (Sum.inl 0); norm_num at this
    · refine ⟨fun s => match s with
        | Sum.inl _ => 1
        | Sum.inr j => if j = 2 then 1 else -1, ?_, ?_⟩
      · rw [mem_ker_branchDualMap4_iff]
        intro i j hij; fin_cases i <;> fin_cases j <;>
          simp only [ne_eq, not_true_eq_false] at hij <;> norm_num [branchSign4]
      · intro h; have := congrFun h (Sum.inl 0); norm_num at this
    · refine ⟨fun s => match s with
        | Sum.inl _ => 1
        | Sum.inr j => if j = 3 then 1 else -1, ?_, ?_⟩
      · rw [mem_ker_branchDualMap4_iff]
        intro i j hij; fin_cases i <;> fin_cases j <;>
          simp only [ne_eq, not_true_eq_false] at hij <;> norm_num [branchSign4]
      · intro h; have := congrFun h (Sum.inl 0); norm_num at this
  omega

lemma branchCodeRank4_nonref {c : BranchCode4} (hno12 : ∀ i : Fin 4, c i ≠ i ∧ c (c i) ≠ i) :
    branchCodeRank4 c = 8 := by
  rw [branchCodeRank4_eq_eight_sub_ker]
  have hbot : LinearMap.ker (branchDualMap4 c) = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_bot]
    rw [mem_ker_branchDualMap4_iff] at hv
    -- Show `v (Sum.inl 0) = 0` using `a = 0, b = c 0, d = c b, x ∉ {a, b, d}`!
    set a : Fin 4 := 0
    set b : Fin 4 := c a
    set d : Fin 4 := c b
    have hab : a ≠ b := (hno12 a).1.symm
    have hbd : b ≠ d := (hno12 b).1.symm
    have had : a ≠ d := (hno12 a).2.symm
    have hcard : (((Finset.univ.erase a).erase b).erase d).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hbd.symm, Finset.mem_erase.mpr ⟨had.symm, Finset.mem_univ _⟩⟩),
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
    have hx_mem : x ∈ ((Finset.univ.erase a).erase b).erase d := by rw [hx]; simp
    have hxd : x ≠ d := (Finset.mem_erase.mp hx_mem).1
    have hxb : x ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hx_mem).2).1
    have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx_mem).2).2).1
    have h_ad := hv a d had
    have h_ax := hv a x hxa.symm
    have h_bd := hv b d hbd
    have h_bx := hv b x hxb.symm
    have hs_ad : branchSign4 c a d = 1 := by simp [branchSign4, b, hbd]
    have hs_ax : branchSign4 c a x = 1 := by simp [branchSign4, b, hxb.symm]
    have hs_bd : branchSign4 c b d = -1 := by simp [branchSign4, d, (hno12 b).1]
    have hs_bx : branchSign4 c b x = 1 := by simp [branchSign4, d, hxd.symm]
    rw [hs_ad] at h_ad; rw [hs_ax] at h_ax; rw [hs_bd] at h_bd; rw [hs_bx] at h_bx
    have h0 : v (Sum.inl 0) = 0 := by dsimp only [a] at h_ad h_ax; linarith
    -- Same propagation as in `finrank_ker_branchDualMap4_le_one` forces `v = 0`.
    have hmu_ne0 : ∀ j : Fin 4, j ≠ 0 → v (Sum.inr j) = 0 := by
      intro j hj0
      have := hv 0 j hj0.symm
      rw [h0, zero_mul, zero_add] at this
      exact this
    have hlam_all : ∀ i : Fin 4, v (Sum.inl i) = 0 := by
      intro i
      by_cases hi0 : i = 0
      · subst hi0; exact h0
      · have hex : ∃ j : Fin 4, j ≠ 0 ∧ j ≠ i := by
          fin_cases i
          · exact absurd rfl hi0
          · exact ⟨2, by decide, by decide⟩
          · exact ⟨1, by decide, by decide⟩
          · exact ⟨1, by decide, by decide⟩
        obtain ⟨j, hj0, hji⟩ := hex
        have h1 := hv i j hji.symm
        rw [hmu_ne0 j hj0, add_zero] at h1
        have hs : branchSign4 c i j ≠ 0 := by unfold branchSign4; split_ifs <;> norm_num
        exact (mul_eq_zero.mp h1).resolve_right hs
    have hmu0 : v (Sum.inr 0) = 0 := by
      have := hv 1 0 (by decide)
      rw [hlam_all 1, zero_mul, zero_add] at this
      exact this
    funext s
    cases s with
    | inl i => exact hlam_all i
    | inr j =>
      by_cases hj0 : j = 0
      · subst hj0; exact hmu0
      · exact hmu_ne0 j hj0
  rw [hbot, finrank_bot]

/-! ### Main Theorem `C7` (`theorem3_four_point_branches_and_local_radius`) -/

/-- **C7 (Theorem 3, parts 2–3):** At `N = 4`, among tables with angles in `(0, π)`, `(T)` and fans
at all four vertices: for any two distinct hubs some non-realizable table passes both, and passing
any three hubs forces realizability. If `θ₀` is realizable with all angles in `[δ, π - δ]`, then any
such table that differs from `θ₀` by less than `2δ/3` in every entry and passes one hub is
realizable. Exactly `37` of the `4^4` branch codes have a table with angles in `(0, π)` satisfying
`(T)`. The `7` reference codes have rank `7` with `(T)`, and each is satisfied by the realized table
of a configuration with no three collinear points. The other `30` have rank `8` with `(T)`, are
relabelings of `2311` or `2341`, and are satisfied by no such realized table. `witnessTablePi6` has
angles in `(0, π)`, `(T)`, all four fans and code `3142`, passes hubs `0, 1`, fails hubs `2, 3`, and
fails the linear system of every reference with no three collinear points at every root. -/
theorem theorem3_four_point_branches_and_local_radius :
    (∀ h₁ h₂ : Fin 4, h₁ ≠ h₂ →
      ∃ θ : AngleData 4,
        IsValidAngleData θ ∧ SatisfiesT θ ∧ (∀ i : Fin 4, HasFan θ i) ∧
        (∀ q : QuadIdx 4, PassesHubSpec θ (q, h₁) ∧ PassesHubSpec θ (q, h₂)) ∧
        ¬ IsRealizable θ) ∧
    (∀ (θ : AngleData 4) (S : Finset (Fin 4)),
      IsValidAngleData θ → SatisfiesT θ → (∀ i : Fin 4, HasFan θ i) →
      3 ≤ S.card → (∀ h ∈ S, ∀ q : QuadIdx 4, PassesHubSpec θ (q, h)) →
      IsRealizable θ) ∧
    (∀ (p₀ : Fin 4 → ℝ × ℝ), NoThreeCollinear p₀ →
      let θ₀ := realizedTable p₀
      ∀ δ : ℝ, (∀ idx : AngleTriple 4, δ ≤ θ₀ idx ∧ δ ≤ Real.pi - θ₀ idx) →
      ∀ (θ : AngleData 4) (h : Fin 4),
        IsValidAngleData θ → SatisfiesT θ → (∀ i : Fin 4, HasFan θ i) →
        (∀ idx : AngleTriple 4, |θ idx - θ₀ idx| < 2 * δ / 3) →
        (∀ q : QuadIdx 4, PassesHubSpec θ (q, h)) →
        IsRealizable θ) ∧
    (∃ F : Finset BranchCode4,
      (∀ c : BranchCode4, c ∈ F ↔ IsFeasibleCode4 c) ∧
      F.card = 37 ∧
      ReferenceCodes4 ⊆ F ∧
      ReferenceCodes4.card = 7 ∧
      (∀ c ∈ ReferenceCodes4,
        branchCodeRank4 c = 7 ∧
        ∃ p : Fin 4 → ℝ × ℝ, NoThreeCollinear p ∧ SatisfiesBranchCode4 c (realizedTable p)) ∧
      (∀ c ∈ F \ ReferenceCodes4,
        branchCodeRank4 c = 8 ∧
        (∃ σ : Equiv.Perm (Fin 4),
          (∀ i, c (σ i) = σ (![1, 2, 0, 0] i)) ∨
          (∀ i, c (σ i) = σ (![1, 2, 3, 0] i))) ∧
        ∀ p : Fin 4 → ℝ × ℝ, NoThreeCollinear p → ¬ SatisfiesBranchCode4 c (realizedTable p))) ∧
    (IsValidAngleData witnessTablePi6 ∧
      SatisfiesT witnessTablePi6 ∧
      (∀ i : Fin 4, HasFan witnessTablePi6 i) ∧
      SatisfiesBranchCode4 ![2, 0, 3, 1] witnessTablePi6 ∧
      (∀ q : QuadIdx 4,
        PassesHubSpec witnessTablePi6 (q, 0) ∧
        PassesHubSpec witnessTablePi6 (q, 1) ∧
        ¬ PassesHubSpec witnessTablePi6 (q, 2) ∧
        ¬ PassesHubSpec witnessTablePi6 (q, 3)) ∧
      (∀ (p_ref : Fin 4 → ℝ × ℝ), NoThreeCollinear p_ref →
        ∀ r : Fin 4, ¬ SatisfiesLinear (chirotope p_ref) r witnessTablePi6)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Every distinct pair of hubs admits an all-fans false positive.
    intro h₁ h₂ hne
    let σ := permTo01 h₁ h₂
    have ⟨hσ1, hσ2⟩ := permTo01_spec hne
    refine ⟨permAngleData4 σ witnessTablePi6,
      permAngleData4_valid σ witnessTablePi6_valid,
      permAngleData4_satisfiesT σ witnessTablePi6_satisfiesT,
      fun i => permAngleData4_hasFan σ i (witnessTablePi6_allFans (σ i)),
      fun q => ?_,
      fun hreal => witnessTablePi6_not_realizable ((permAngleData4_realizable_iff σ _).mp hreal)⟩
    rw [quadIdx4_eq q]
    exact ⟨(passesHubSpec_permAngleData4 σ witnessTablePi6 h₁).mpr
              (by rw [hσ1]; exact (witnessTablePi6_hubs quad0123).1),
           (passesHubSpec_permAngleData4 σ witnessTablePi6 h₂).mpr
              (by rw [hσ2]; exact (witnessTablePi6_hubs quad0123).2.1)⟩
  · -- Part 2: Any 3 distinct hubs at `N = 4` suffice for realizability.
    intro θ S hθ hT hfans hScard hpass
    let Q : Finset (HubSpec 4) := S.image (fun h => (quad0123, h))
    have hQcard : ∀ q : QuadIdx 4, 3 ≤ (Q.filter (fun h => h.1 = q)).card := by
      intro q
      rw [quadIdx4_eq q]
      have hfilt : Q.filter (fun h => h.1 = quad0123) = Q := by
        apply Finset.filter_true_of_mem
        intro h hh
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hh
        rfl
      rw [hfilt, Finset.card_image_of_injective _ (fun a b hab => (Prod.mk.inj hab).2)]
      exact hScard
    have hrank : testRank Q = 2 * (4 : ℕ).choose 3 + 1 - (4 : ℕ).choose 2 :=
      (theorem3_uniform_hub_budgets (N := 4) (by decide)).2.2.2.2.1 Q hQcard
    have hthm2 := (theorem2_rank_criterion_and_local_sharpness (N := 4) (by decide)).2.2.2.2.2.1 0 Q
    refine (hthm2.mpr hrank) θ ⟨hθ, hT, hfans 0⟩ ?_
    intro h hh
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hh
    exact hpass x hx quad0123
  · -- Part 3: Quantitative local radius `2δ/3`.
    intro p₀ hp₀ θ₀ δ hδ θ h hθ hT hfans hclose hpass
    have hθ₀_valid : IsValidAngleData θ₀ := realizedTable_valid hp₀
    set c₀ := branchCodeOf4 p₀
    have hc₀ : SatisfiesBranchCode4 c₀ θ₀ :=
      (satisfiesS_iff_branchCodeOf4 hp₀ θ₀).mp (realizedTable_satisfiesS hp₀)
    obtain ⟨c, hc⟩ := exists_branchCode4_of_allFans hθ hfans
    -- Prove `c = c₀` via the residual lower bound `|res4 θ₀ i (c i)| ≥ 2δ`.
    have hc_eq : c = c₀ := by
      funext i
      by_contra hne
      -- Every off-diagonal entry at `i` satisfies `δ ≤ x⁰ ≤ π - δ` and `|x - x⁰| < 2δ/3`.
      have hclose_off : ∀ j : Fin 4, j ≠ i →
          |offDiagAngle4 θ i j - offDiagAngle4 θ₀ i j| < 2 * δ / 3 := by
        intro j hji
        have hcard : ((Finset.univ.erase i).erase j).card = 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩),
              Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        obtain ⟨k, l, hkl, hset⟩ := Finset.card_eq_two.mp hcard
        have hk : k ∈ (Finset.univ.erase i).erase j := by rw [hset]; simp
        have hl : l ∈ (Finset.univ.erase i).erase j := by rw [hset]; simp
        have hik : i ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1.symm
        have hil : i ≠ l := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1.symm
        have hjk : j ≠ k := (Finset.mem_erase.mp hk).1.symm
        have hjl : j ≠ l := (Finset.mem_erase.mp hl).1.symm
        rw [offDiagAngle4_eq_angleAt θ hji.symm hik hil hjk hjl hkl,
            offDiagAngle4_eq_angleAt θ₀ hji.symm hik hil hjk hjl hkl]
        rcases lt_or_gt_of_ne hkl with hlt | hgt
        · rw [angleAt_eq_of_lt _ hik hil hlt, angleAt_eq_of_lt _ hik hil hlt]
          exact hclose ⟨(i, k, l), hik, hil, hlt⟩
        · rw [angleAt_eq_of_gt _ hik hil hgt, angleAt_eq_of_gt _ hik hil hgt]
          exact hclose ⟨(i, l, k), hil, hik, hgt⟩
      have hδ_off : ∀ j : Fin 4, j ≠ i →
          δ ≤ offDiagAngle4 θ₀ i j ∧ δ ≤ Real.pi - offDiagAngle4 θ₀ i j := by
        intro j hji
        have hcard : ((Finset.univ.erase i).erase j).card = 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩),
              Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        obtain ⟨k, l, hkl, hset⟩ := Finset.card_eq_two.mp hcard
        have hk : k ∈ (Finset.univ.erase i).erase j := by rw [hset]; simp
        have hl : l ∈ (Finset.univ.erase i).erase j := by rw [hset]; simp
        have hik : i ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1.symm
        have hil : i ≠ l := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1.symm
        have hjk : j ≠ k := (Finset.mem_erase.mp hk).1.symm
        have hjl : j ≠ l := (Finset.mem_erase.mp hl).1.symm
        rw [offDiagAngle4_eq_angleAt θ₀ hji.symm hik hil hjk hjl hkl]
        rcases lt_or_gt_of_ne hkl with hlt | hgt
        · rw [angleAt_eq_of_lt _ hik hil hlt]; exact hδ ⟨(i, k, l), hik, hil, hlt⟩
        · rw [angleAt_eq_of_gt _ hik hil hgt]; exact hδ ⟨(i, l, k), hil, hik, hgt⟩
      -- Residual `R(φ) = (∑ j, x_{ij}) - (if c i = i then 2π else 2 x_{i, c i})` vanishes at `θ`,
      -- differs from `R(θ₀)` by `< 2δ`, yet `|R(θ₀)| ≥ 2δ`.
      let R : AngleData 4 → ℝ := fun φ =>
        (∑ j : Fin 4, offDiagAngle4 φ i j) -
          if c i = i then 2 * Real.pi else 2 * offDiagAngle4 φ i (c i)
      have hRθ : R θ = 0 := by dsimp only [R]; linarith [hc i]
      have hRdiff : |R θ - R θ₀| < 2 * δ := by
        have hrewrite : R θ - R θ₀ =
            ∑ j ∈ Finset.univ.erase i,
              branchSign4 c i j * (offDiagAngle4 θ i j - offDiagAngle4 θ₀ i j) := by
          have hi0 : offDiagAngle4 θ i i = 0 ∧ offDiagAngle4 θ₀ i i = 0 := by
            simp [offDiagAngle4]
          dsimp only [R]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hi0.1, zero_add,
              ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hi0.2, zero_add]
          by_cases hci : c i = i
          · rw [if_pos hci, if_pos hci]
            have h1s : ∀ j ∈ Finset.univ.erase i, branchSign4 c i j = 1 := fun j _ => by
              simp [branchSign4, hci]
            symm
            rw [Finset.sum_congr rfl (fun j hj => by rw [h1s j hj, one_mul]),
                Finset.sum_sub_distrib]; ring
          · rw [if_neg hci, if_neg hci]
            have hmem : c i ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hci, Finset.mem_univ _⟩
            rw [← Finset.add_sum_erase _ (fun j => offDiagAngle4 θ i j) hmem,
                ← Finset.add_sum_erase _ (fun j => offDiagAngle4 θ₀ i j) hmem,
                ← Finset.add_sum_erase _ (fun j => branchSign4 c i j * (offDiagAngle4 θ i j - offDiagAngle4 θ₀ i j)) hmem]
            have h1 : branchSign4 c i (c i) = -1 := by simp [branchSign4, hci]
            rw [h1]
            have hrest : ∀ j ∈ (Finset.univ.erase i).erase (c i), branchSign4 c i j = 1 := by
              intro j hj
              simp [branchSign4, (Finset.mem_erase.mp hj).1.symm]
            have hr_eq : ∑ j ∈ (Finset.univ.erase i).erase (c i),
                branchSign4 c i j * (offDiagAngle4 θ i j - offDiagAngle4 θ₀ i j) =
                (∑ j ∈ (Finset.univ.erase i).erase (c i), offDiagAngle4 θ i j) -
                  ∑ j ∈ (Finset.univ.erase i).erase (c i), offDiagAngle4 θ₀ i j := by
              rw [Finset.sum_congr rfl (fun j hj => by rw [hrest j hj, one_mul]),
                  Finset.sum_sub_distrib]
            rw [hr_eq]; ring
        rw [hrewrite]
        calc |∑ j ∈ Finset.univ.erase i, branchSign4 c i j * (offDiagAngle4 θ i j - offDiagAngle4 θ₀ i j)|
            ≤ ∑ j ∈ Finset.univ.erase i, |branchSign4 c i j * (offDiagAngle4 θ i j - offDiagAngle4 θ₀ i j)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j ∈ Finset.univ.erase i, |offDiagAngle4 θ i j - offDiagAngle4 θ₀ i j| := by
              apply Finset.sum_congr rfl; intro j _
              rw [abs_mul]
              have : |branchSign4 c i j| = 1 := by unfold branchSign4; split_ifs <;> norm_num
              rw [this, one_mul]
          _ < ∑ _j ∈ Finset.univ.erase i, (2 * δ / 3) := by
              apply Finset.sum_lt_sum_of_nonempty
              · have : (Finset.univ.erase i).card = 3 := by
                  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
                exact Finset.card_pos.mp (by omega)
              · intro j hj; exact hclose_off j (Finset.mem_erase.mp hj).1
          _ = 2 * δ := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
                  Finset.card_univ, Fintype.card_fin]
              norm_num; ring
      have hR0_ge : 2 * δ ≤ |R θ₀| := by
        have hc0i := hc₀ i
        dsimp only [R]
        by_cases h0i : c₀ i = i
        · have hci : c i ≠ i := by intro h; exact hne (h.trans h0i.symm)
          rw [if_pos h0i] at hc0i
          rw [if_neg hci, hc0i]
          have hbd := (hδ_off (c i) hci).2
          rw [abs_of_nonneg (by linarith [(offDiagAngle4_bounds hθ₀_valid hci.symm).2])]
          linarith
        · rw [if_neg h0i] at hc0i
          by_cases hci : c i = i
          · rw [if_pos hci, hc0i]
            have hbd := (hδ_off (c₀ i) h0i).2
            rw [abs_of_nonpos (by linarith [(offDiagAngle4_bounds hθ₀_valid (Ne.symm h0i)).2])]
            linarith
          · rw [if_neg hci, hc0i]
            have hsum_split : ∑ j : Fin 4, offDiagAngle4 θ₀ i j =
                offDiagAngle4 θ₀ i (c₀ i) + offDiagAngle4 θ₀ i (c i) +
                  ∑ j ∈ ((Finset.univ.erase i).erase (c₀ i)).erase (c i), offDiagAngle4 θ₀ i j := by
              have hi0 : offDiagAngle4 θ₀ i i = 0 := by simp [offDiagAngle4]
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hi0, zero_add]
              rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h0i, Finset.mem_univ _⟩)]
              rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_erase.mpr ⟨hci, Finset.mem_univ _⟩⟩)]
              ring
            have hcard : (((Finset.univ.erase i).erase (c₀ i)).erase (c i)).card = 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, Finset.mem_erase.mpr ⟨hci, Finset.mem_univ _⟩⟩),
                  Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h0i, Finset.mem_univ _⟩),
                  Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
            obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hcard
            rw [hk, Finset.sum_singleton] at hsum_split
            have hki : k ≠ i := by
              have hm : k ∈ ((Finset.univ.erase i).erase (c₀ i)).erase (c i) := by rw [hk]; simp
              exact (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).2).1
            have hdiff_eq : 2 * offDiagAngle4 θ₀ i (c₀ i) - 2 * offDiagAngle4 θ₀ i (c i) =
                2 * offDiagAngle4 θ₀ i k := by linarith
            rw [hdiff_eq, abs_of_nonneg (by linarith [(offDiagAngle4_bounds hθ₀_valid hki.symm).1])]
            linarith [(hδ_off k hki).1]
      rw [hRθ, zero_sub, abs_neg] at hRdiff
      linarith
    -- Now `θ` satisfies `SatisfiesS (chirotope p₀) θ`, `(T_0)`, and one hub test on `quad0123`.
    have hS : SatisfiesS (chirotope p₀) θ :=
      (satisfiesS_iff_branchCodeOf4 hp₀ θ).mpr (by rwa [hc_eq] at hc)
    have hTr : SatisfiesTr 0 θ := fun j k hj0 hk0 hjk => hT 0 j k hj0.symm hk0.symm hjk
    have hthm1 := (theorem1_part1_reference_conjecture (N := 4) (by decide)).1 p₀ hp₀ 0
      (fun q => hubTuple (q, h))
      (fun q => by
        rw [quadIdx4_eq q]
        have hd := hubTuple_distinct (quad0123, h)
        rcases hq : hubTuple (quad0123, h) with ⟨a, b, c', d'⟩
        rw [hq] at hd
        dsimp only; rw [hq]
        refine ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2.1, ?_⟩
        fin_cases h <;> simp [hubTuple, quad0123] at hq <;>
          rcases hq with ⟨rfl, rfl, rfl, rfl⟩ <;> decide)
      θ hθ
    have hpass_rat : ∀ q : QuadIdx 4,
        let (a, b, c', d') := hubTuple (q, h)
        sineRatioProd θ a b c' d' = 0 := by
      intro q
      have hp := hpass q
      have hd := hubTuple_distinct (q, h)
      unfold PassesHubSpec at hp
      rcases hq : hubTuple (q, h) with ⟨a, b, c', d'⟩
      rw [hq] at hp hd
      dsimp only at hp hd ⊢
      exact (sineLogF_eq_zero_iff_sineRatioProd hθ hd.1 hd.2.1 hd.2.2.1
        hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2.1).mp hp
    obtain ⟨p, ⟨hnc, htab⟩, _⟩ := hthm1.mp ⟨⟨hS, hTr⟩, hpass_rat⟩
    exact ⟨p, hnc, htab⟩
  · -- Part 4: Exact `37 = 7 + 30` branch-code classification.
    refine ⟨FeasibleCodes4, mem_feasibleCodes4_iff, feasibleCodes4_cards.1,
      feasibleCodes4_cards.2.1, feasibleCodes4_cards.2.2, ?_, ?_⟩
    · intro c hc
      exact ⟨branchCodeRank4_ref hc, refCode_realizable c hc⟩
    · intro c hc
      rw [Finset.mem_sdiff] at hc
      have hno12 : ∀ i : Fin 4, c i ≠ i ∧ c (c i) ≠ i := by
        have hm := (Finset.mem_filter.mp hc.1).2
        exact hm.resolve_left hc.2
      refine ⟨branchCodeRank4_nonref hno12, nonref_code_orbit hno12, fun p hp h => hc.2 ?_⟩
      -- a realized table has only one branch code, and that code is a reference code
      rw [branchCode4_unique (realizedTable_valid hp) h
        ((satisfiesS_iff_branchCodeOf4 hp _).mp (realizedTable_satisfiesS hp))]
      exact branchCodeOf4_mem_ref hp
  · -- Part 5: Explicit `π/6` witness `witnessTablePi6`.
    exact ⟨witnessTablePi6_valid, witnessTablePi6_satisfiesT, witnessTablePi6_allFans,
      witnessTablePi6_branchCode, witnessTablePi6_hubs, witnessTablePi6_fails_all_ref⟩

end PlanarAngleRealizability
