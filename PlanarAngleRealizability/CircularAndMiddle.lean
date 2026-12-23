module

public import PlanarAngleRealizability.Defs
public import PlanarAngleRealizability.TrigGeom
public import PlanarAngleRealizability.SinglePoint
public import PlanarAngleRealizability.RankAffine
public import PlanarAngleRealizability.SingleFan
public import PlanarAngleRealizability.HubBudgets
public import PlanarAngleRealizability.FourPoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-!
# Directed Circular Orders, Semicircular Middle Comparison, and Bipartite Spanning Trees (`C8`, `C9`)

Configurations below have no three collinear points, and tables have all angles in `(0, π)`. Proves:
- **C8 (`theorem4_part1_circular_orders`):** Four-point circular orders separate convex quads
  from interior-point triangles and fix the counterclockwise hull cycle. For `N ≥ 4`, a hull sector
  at `v` from `u` to `w` and a fourth extreme vertex fix the entire chirotope from the circular
  orders. For unit rays with the table's angles, short-arc additivity characterizes the rays inside
  the short arc between two others. Same-lists and independent-fans counterexamples at `N = 4`.
- **C9 (`theorem4_part2_middle_comparison_and_spanning_trees`), `N ≥ 3`:** Under `(T)` and a fan at
  `v` ordered in an open semicircle, realizability is equivalent to the hub tests `F(v; s, i, j)`
  (`s ≠ v` fixed) and `(M)`. Every configuration has an extreme vertex with such a fan. When all
  vertices have fans, the `(N - 2).choose 2` hub tests at `v` and `(N - 3)^2` middle comparisons on
  bipartite spanning trees suffice, and such trees exist.
-/

namespace PlanarAngleRealizability

/-! ### Four-Point Circular Orders and Convexity (`C8`, part 1) -/

/-- Exact evaluation of `IsCCWTripleAt p` on the four increasing neighbor triples via `chiSign4 p`. -/
lemma isCCWTripleAt_four_iff {p : Fin 4 → ℝ × ℝ} (hp : NoThreeCollinear p) :
    (IsCCWTripleAt p 0 1 2 3 ↔ chiSign4 p 1 + chiSign4 p 2 + chiSign4 p 3 < 0) ∧
    (IsCCWTripleAt p 1 0 2 3 ↔ 0 < chiSign4 p 0 + chiSign4 p 2 + chiSign4 p 3) ∧
    (IsCCWTripleAt p 2 0 1 3 ↔ chiSign4 p 0 + chiSign4 p 1 + chiSign4 p 3 < 0) ∧
    (IsCCWTripleAt p 3 0 1 2 ↔ 0 < chiSign4 p 0 + chiSign4 p 1 + chiSign4 p 2) := by
  have hc := chirotope_in_chiSign4 hp
  unfold IsCCWTripleAt
  rw [hc.1.1, hc.1.2.1, hc.1.2.2, hc.2.1.1, hc.2.1.2.1, hc.2.1.2.2,
      hc.2.2.1.1, hc.2.2.1.2.1, hc.2.2.1.2.2, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2]
  exact ⟨⟨by intro h; linarith, by intro h; linarith⟩,
         ⟨by intro h; linarith, by intro h; linarith⟩,
         ⟨by intro h; linarith, by intro h; linarith⟩,
         ⟨by intro h; linarith, by intro h; linarith⟩⟩

/-- Evaluate `chirotope p a b c` for distinct `a, b, c : Fin 4` in terms of `chiSign4 p`. -/
lemma chirotope_four_eq_sign_chiSign4 {p : Fin 4 → ℝ × ℝ} (hp : NoThreeCollinear p)
    (a b c : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ q : Fin 4 → ℝ × ℝ, NoThreeCollinear q →
        chiSign4 q = chiSign4 p → chirotope q a b c = chirotope p a b c := by
  refine ⟨1, Or.inl rfl, fun q hq heq => ?_⟩
  have hχp := chirotope_isAltSign hp
  have hχq := chirotope_isAltSign hq
  -- Express any triple `(a, b, c)` via the four ordered triples `(1,2,3), (0,2,3), (0,1,3), (0,1,2)`.
  have h0 : chirotope q 1 2 3 = chirotope p 1 2 3 := congrFun heq 0
  have h1 : chirotope q 0 2 3 = chirotope p 0 2 3 := by
    have := congrFun heq 1; dsimp [chiSign4] at this; linarith
  have h2 : chirotope q 0 1 3 = chirotope p 0 1 3 := congrFun heq 2
  have h3 : chirotope q 0 1 2 = chirotope p 0 1 2 := by
    have := congrFun heq 3; dsimp [chiSign4] at this; linarith
  have hswap : ∀ {x y z : Fin 4}, x ≠ y → x ≠ z → y ≠ z →
      chirotope q x y z = chirotope p x y z →
      chirotope q x z y = chirotope p x z y := by
    intro x y z hxy hxz hyz h
    rw [hχq.2.1 x y z hxy hxz hyz, hχp.2.1 x y z hxy hxz hyz, h]
  have hcyc : ∀ {x y z : Fin 4}, x ≠ y → x ≠ z → y ≠ z →
      chirotope q x y z = chirotope p x y z →
      chirotope q y z x = chirotope p y z x := by
    intro x y z hxy hxz hyz h
    rw [hχq.2.2 x y z hxy hxz hyz, hχp.2.2 x y z hxy hxz hyz, h]
  have h_all : ∀ x y z : Fin 4, x ≠ y → x ≠ z → y ≠ z →
      chirotope q x y z = chirotope p x y z →
      (chirotope q x y z = chirotope p x y z ∧
       chirotope q x z y = chirotope p x z y ∧
       chirotope q y z x = chirotope p y z x ∧
       chirotope q y x z = chirotope p y x z ∧
       chirotope q z x y = chirotope p z x y ∧
       chirotope q z y x = chirotope p z y x) := by
    intro x y z hxy hxz hyz h
    have h1' := hswap hxy hxz hyz h
    have h2' := hcyc hxy hxz hyz h
    have h3' := hswap hyz hxy.symm hxz.symm h2'
    have h4' := hcyc hyz hxy.symm hxz.symm h2'
    have h5' := hswap hxz.symm hyz.symm hxy h4'
    exact ⟨h, h1', h2', h3', h4', h5'⟩
  have A0 := h_all 1 2 3 (by decide) (by decide) (by decide) h0
  have A1 := h_all 0 2 3 (by decide) (by decide) (by decide) h1
  have A2 := h_all 0 1 3 (by decide) (by decide) (by decide) h2
  have A3 := h_all 0 1 2 (by decide) (by decide) (by decide) h3
  have h4 : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := fun x => by fin_cases x <;> simp
  rcases h4 a with rfl | rfl | rfl | rfl <;>
  rcases h4 b with rfl | rfl | rfl | rfl <;>
  rcases h4 c with rfl | rfl | rfl | rfl <;>
  first
  | exact absurd rfl hab
  | exact absurd rfl hac
  | exact absurd rfl hbc
  | exact A0.1 | exact A0.2.1 | exact A0.2.2.1 | exact A0.2.2.2.1 | exact A0.2.2.2.2.1 | exact A0.2.2.2.2.2
  | exact A1.1 | exact A1.2.1 | exact A1.2.2.1 | exact A1.2.2.2.1 | exact A1.2.2.2.2.1 | exact A1.2.2.2.2.2
  | exact A2.1 | exact A2.2.1 | exact A2.2.2.1 | exact A2.2.2.2.1 | exact A2.2.2.2.2.1 | exact A2.2.2.2.2.2
  | exact A3.1 | exact A3.2.1 | exact A3.2.2.1 | exact A3.2.2.2.1 | exact A3.2.2.2.2.1 | exact A3.2.2.2.2.2

/-- Helper: `chirotope p` on any 4-point convex cycle satisfies `chiSign4 p 0 + ... + chiSign4 p 3 = 0`. -/
lemma isConvexQuad4_iff_chiSign4_sum_zero {p : Fin 4 → ℝ × ℝ} (hp : NoThreeCollinear p) :
    IsConvexQuad4 p ↔ chiSign4 p 0 + chiSign4 p 1 + chiSign4 p 2 + chiSign4 p 3 = 0 := by
  have hχ := chirotope_isAltSign hp
  constructor
  · rintro ⟨a, b, c, d', hab, hac, had, hbc, hbd, hcd, h1, h2, h3, h4⟩
    -- Express the 4 determinants as `chirotope = 1`.
    have c1 : chirotope p a b c = 1 := (chirotope_eq_one_iff (hp a b c hab hac hbc)).mpr h1
    have c2 : chirotope p b c d' = 1 := (chirotope_eq_one_iff (hp b c d' hbc hbd hcd)).mpr h2
    have c3 : chirotope p c d' a = 1 := (chirotope_eq_one_iff (hp c d' a hcd hac.symm had.symm)).mpr h3
    have c4 : chirotope p d' a b = 1 := (chirotope_eq_one_iff (hp d' a b had.symm hbd.symm hab)).mpr h4
    -- Notice: for ANY `i`, `c1..c4` says `chiSign4 p` has two `+1`s and two `-1`s.
    -- Prove by checking `branchCodeOf4 p`: in a convex cycle, `a, c` are opposite and `b, d'` are opposite,
    -- OR directly: `det2(b-a, c-a) > 0` and `det2(d'-c, a-c) > 0` and `det2(c-b, d'-b) > 0` and `det2(a-d', b-d') > 0`
    -- imply `a` and `c` lie on opposite sides of line `bd'`, while `b` and `d'` lie on opposite sides of line `ac`!
    -- Even simpler: let `s (x y z) := chirotope p x y z`; compute `chiSign4 p` on the 24 distinct `(a,b,c,d')`!
    -- Wait: by cyclic symmetry of `IsConvexCycle4`, WLOG `a = 0`!
    have hrot : ∀ (w x y z : Fin 4), IsConvexCycle4 p w x y z → IsConvexCycle4 p x y z w := by
      rintro w x y z ⟨hwx, hwy, hwz, hxy, hxz, hyz, g1, g2, g3, g4⟩
      exact ⟨hxy, hxz, hwx.symm, hyz, hwy.symm, hwz.symm, g2, g3, g4, g1⟩
    have hcyc0 : ∃ x y z : Fin 4, IsConvexCycle4 p 0 x y z := by
      have horig : IsConvexCycle4 p a b c d' :=
        ⟨hab, hac, had, hbc, hbd, hcd, h1, h2, h3, h4⟩
      have h4set : ({a, b, c, d'} : Finset (Fin 4)) = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
            Finset.card_insert_of_notMem (by simp [hbc, hbd]),
            Finset.card_insert_of_notMem (by simp [hcd]),
            Finset.card_singleton, Fintype.card_fin]
      have h0 : (0 : Fin 4) ∈ ({a, b, c, d'} : Finset (Fin 4)) := by rw [h4set]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h0
      rcases h0 with rfl | rfl | rfl | rfl
      · exact ⟨b, c, d', horig⟩
      · exact ⟨c, d', a, hrot _ _ _ _ horig⟩
      · exact ⟨d', a, b, hrot _ _ _ _ (hrot _ _ _ _ horig)⟩
      · exact ⟨a, b, c, hrot _ _ _ _ (hrot _ _ _ _ (hrot _ _ _ _ horig))⟩
    obtain ⟨x, y, z, h0x, h0y, h0z, hxy, hxz, hyz, g1, g2, g3, g4⟩ := hcyc0
    have e1 : chirotope p 0 x y = 1 := (chirotope_eq_one_iff (hp 0 x y h0x h0y hxy)).mpr g1
    have e2 : chirotope p x y z = 1 := (chirotope_eq_one_iff (hp x y z hxy hxz hyz)).mpr g2
    have e3 : chirotope p y z 0 = 1 := (chirotope_eq_one_iff (hp y z 0 hyz h0y.symm h0z.symm)).mpr g3
    have e4 : chirotope p z 0 x = 1 := (chirotope_eq_one_iff (hp z 0 x h0z.symm hxz.symm h0x)).mpr g4
    have hc := chirotope_in_chiSign4 hp
    -- Only 6 permutations of `(1, 2, 3)` for `(x, y, z)`!
    have h4 : ∀ w : Fin 4, w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := fun w => by fin_cases w <;> simp
    rcases h4 x with rfl | rfl | rfl | rfl <;>
    rcases h4 y with rfl | rfl | rfl | rfl <;>
    rcases h4 z with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl h0x | exact absurd rfl h0y | exact absurd rfl h0z
    | exact absurd rfl hxy | exact absurd rfl hxz | exact absurd rfl hyz | skip
    · -- (0, 1, 2, 3)
      rw [hc.1.1] at e1; rw [hc.2.1.2.1] at e2; rw [hc.2.2.1.2.2] at e3; rw [hc.2.2.2.1] at e4
      linarith
    · -- (0, 1, 3, 2): e1=χ(0,1,3)=t2, e2=χ(1,3,2)=-t0, e3=χ(3,2,0)=t1, e4=χ(2,0,1)=-t3
      have k1 : chirotope p 0 1 3 = chiSign4 p 2 := rfl
      have k2 : chirotope p 1 3 2 = -chiSign4 p 0 := by
        rw [hχ.2.1 1 2 3 (by decide) (by decide) (by decide)]; rfl
      rw [k1] at e1; rw [k2] at e2; rw [hc.2.2.2.2.2] at e3; rw [hc.2.2.1.1] at e4; linarith
    · -- (0, 2, 1, 3): e1=χ(0,2,1)=t3, e2=χ(2,1,3)=-t0, e3=χ(1,3,0)=t2, e4=χ(3,0,2)=-t1
      have k1 : chirotope p 0 2 1 = chiSign4 p 3 := by
        rw [hχ.2.1 0 1 2 (by decide) (by decide) (by decide), hc.1.1]; ring
      have k4 : chirotope p 3 0 2 = -chiSign4 p 1 := by
        rw [hχ.2.1 3 2 0 (by decide) (by decide) (by decide), hc.2.2.2.2.2]
      rw [k1] at e1; rw [hc.2.2.1.2.1] at e2; rw [hc.2.1.2.2] at e3; rw [k4] at e4; linarith
    · -- (0, 2, 3, 1): e1=χ(0,2,3)=-t1, e2=χ(2,3,1)=t0, e3=χ(3,1,0)=-t2, e4=χ(1,0,2)=t3
      have k2 : chirotope p 2 3 1 = chiSign4 p 0 := by
        rw [hχ.2.2 1 2 3 (by decide) (by decide) (by decide)]; rfl
      have k3 : chirotope p 3 1 0 = -chiSign4 p 2 := by
        rw [hχ.2.1 3 0 1 (by decide) (by decide) (by decide), hc.2.2.2.1]
      rw [hc.1.2.1] at e1; rw [k2] at e2; rw [k3] at e3; rw [hc.2.1.1] at e4; linarith
    · -- (0, 3, 1, 2): e1=χ(0,3,1)=-t2, e2=χ(3,1,2)=t0, e3=χ(1,2,0)=-t3, e4=χ(2,0,3)=t1
      have k3 : chirotope p 1 2 0 = -chiSign4 p 3 := by
        rw [hχ.2.1 1 0 2 (by decide) (by decide) (by decide), hc.2.1.1]
      have k4 : chirotope p 2 0 3 = chiSign4 p 1 := by
        rw [hχ.2.1 2 3 0 (by decide) (by decide) (by decide), hc.2.2.1.2.2]; ring
      rw [hc.1.2.2] at e1; rw [hc.2.2.2.2.1] at e2; rw [k3] at e3; rw [k4] at e4; linarith
    · -- (0, 3, 2, 1): e1=χ(0,3,2)=t1, e2=χ(3,2,1)=-t0, e3=χ(2,1,0)=t3, e4=χ(1,0,3)=-t2
      have k1 : chirotope p 0 3 2 = chiSign4 p 1 := by
        rw [hχ.2.1 0 2 3 (by decide) (by decide) (by decide), hc.1.2.1]; ring
      have k2 : chirotope p 3 2 1 = -chiSign4 p 0 := by
        rw [hχ.2.1 3 1 2 (by decide) (by decide) (by decide), hc.2.2.2.2.1]
      have k3 : chirotope p 2 1 0 = chiSign4 p 3 := by
        rw [hχ.2.1 2 0 1 (by decide) (by decide) (by decide), hc.2.2.1.1]; ring
      have k4 : chirotope p 1 0 3 = -chiSign4 p 2 := by
        rw [hχ.2.1 1 3 0 (by decide) (by decide) (by decide), hc.2.1.2.2]
      rw [k1] at e1; rw [k2] at e2; rw [k3] at e3; rw [k4] at e4; linarith
  · intro hsum
    have hc := chirotope_in_chiSign4 hp
    have hpos_of_chi : ∀ {x y z : Fin 4}, x ≠ y → x ≠ z → y ≠ z →
        chirotope p x y z = 1 → 0 < det2 (sub2 (p y) (p x)) (sub2 (p z) (p x)) :=
      fun hxy hxz hyz h => (chirotope_eq_one_iff (hp _ _ _ hxy hxz hyz)).mp h
    rcases chiSign4_pm_one hp 0 with h0 | h0 <;>
    rcases chiSign4_pm_one hp 1 with h1 | h1 <;>
    rcases chiSign4_pm_one hp 2 with h2 | h2 <;>
    rcases chiSign4_pm_one hp 3 with h3 | h3 <;>
    try linarith
    · -- (+, +, -, -): cycle (0, 3, 1, 2)
      refine ⟨0, 3, 1, 2, by decide, by decide, by decide, by decide, by decide, by decide,
        hpos_of_chi (by decide) (by decide) (by decide) (by rw [hc.1.2.2]; linarith),
        hpos_of_chi (by decide) (by decide) (by decide) (by rw [hc.2.2.2.2.1]; linarith),
        hpos_of_chi (by decide) (by decide) (by decide) (by rw [hχ.2.1 1 0 2 (by decide) (by decide) (by decide), hc.2.1.1]; linarith),
        hpos_of_chi (by decide) (by decide) (by decide) (by rw [hχ.2.1 2 3 0 (by decide) (by decide) (by decide), hc.2.2.1.2.2]; linarith)⟩
    · -- (+, -, +, -): cycle (0, 1, 2, 3)!
      refine ⟨0, 1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide,
        hpos_of_chi (by decide) (by decide) (by decide) (by rw [hc.1.1]; linarith),
        hpos_of_chi (by decide) (by decide) (by decide) (by rw [hc.2.1.2.1]; linarith),
        hpos_of_chi (by decide) (by decide) (by decide) (by rw [hc.2.2.1.2.2]; linarith),
        hpos_of_chi (by decide) (by decide) (by decide) (by rw [hc.2.2.2.1]; linarith)⟩
    · -- (+, -, -, +): cycle (0, 2, 3, 1)!
      refine ⟨0, 2, 3, 1, by decide, by decide, by decide, by decide, by decide, by decide,
        hpos_of_chi (by decide) (by decide) (by decide) (by rw [hc.1.2.1]; linarith),
        hpos_of_chi (by decide) (by decide) (by decide) (by rw [hχ.2.2 1 2 3 (by decide) (by decide) (by decide)]; exact h0),
        hpos_of_chi (by decide) (by decide) (by decide) (by rw [hχ.2.1 3 0 1 (by decide) (by decide) (by decide), hc.2.2.2.1]; linarith),
        hpos_of_chi (by decide) (by decide) (by decide) (by rw [hc.2.1.1]; linarith)⟩
    · -- (-, +, +, -): cycle (0, 1, 3, 2)!
      refine ⟨0, 1, 3, 2, by decide, by decide, by decide, by decide, by decide, by decide,
        hpos_of_chi (by decide) (by decide) (by decide) (by change chiSign4 p 2 = 1; exact h2),
        hpos_of_chi (by decide) (by decide) (by decide) (by rw [hχ.2.1 1 2 3 (by decide) (by decide) (by decide)]; change -chiSign4 p 0 = 1; linarith),
        hpos_of_chi (by decide) (by decide) (by decide) (by rw [hc.2.2.2.2.2]; linarith),
        hpos_of_chi (by decide) (by decide) (by decide) (by rw [hc.2.2.1.1]; linarith)⟩
    · -- (-, +, -, +): cycle (0, 3, 2, 1)!
      refine ⟨0, 3, 2, 1, by decide, by decide, by decide, by decide, by decide, by decide,
        hpos_of_chi (by decide) (by decide) (by decide) (by rw [hχ.2.1 0 2 3 (by decide) (by decide) (by decide), hc.1.2.1]; linarith),
        hpos_of_chi (by decide) (by decide) (by decide) (by rw [hχ.2.1 3 1 2 (by decide) (by decide) (by decide), hc.2.2.2.2.1]; linarith),
        hpos_of_chi (by decide) (by decide) (by decide) (by rw [hχ.2.1 2 0 1 (by decide) (by decide) (by decide), hc.2.2.1.1]; linarith),
        hpos_of_chi (by decide) (by decide) (by decide) (by rw [hχ.2.1 1 3 0 (by decide) (by decide) (by decide), hc.2.1.2.2]; linarith)⟩
    · -- (-, -, +, +): cycle (0, 2, 1, 3)!
      refine ⟨0, 2, 1, 3, by decide, by decide, by decide, by decide, by decide, by decide,
        hpos_of_chi (by decide) (by decide) (by decide) (by rw [hχ.2.1 0 1 2 (by decide) (by decide) (by decide), hc.1.1]; linarith),
        hpos_of_chi (by decide) (by decide) (by decide) (by rw [hc.2.2.1.2.1]; linarith),
        hpos_of_chi (by decide) (by decide) (by decide) (by rw [hc.2.1.2.2]; linarith),
        hpos_of_chi (by decide) (by decide) (by decide) (by rw [hχ.2.1 3 2 0 (by decide) (by decide) (by decide), hc.2.2.2.2.2]; linarith)⟩

lemma four_point_circular_orders_determine_convex {p q : Fin 4 → ℝ × ℝ}
    (hp : NoThreeCollinear p) (hq : NoThreeCollinear q) (hsame : SameCircularOrders p q) :
    (IsConvexQuad4 p ↔ IsConvexQuad4 q) ∧
    (∀ a b c d' : Fin 4, IsConvexCycle4 p a b c d' → IsConvexCycle4 q a b c d') := by
  have hp_ccw := isCCWTripleAt_four_iff hp
  have hq_ccw := isCCWTripleAt_four_iff hq
  have h0 : chiSign4 p 1 + chiSign4 p 2 + chiSign4 p 3 < 0 ↔
      chiSign4 q 1 + chiSign4 q 2 + chiSign4 q 3 < 0 :=
    hp_ccw.1.symm.trans ((hsame 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hq_ccw.1)
  have h1 : 0 < chiSign4 p 0 + chiSign4 p 2 + chiSign4 p 3 ↔
      0 < chiSign4 q 0 + chiSign4 q 2 + chiSign4 q 3 :=
    hp_ccw.2.1.symm.trans ((hsame 1 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hq_ccw.2.1)
  have h2 : chiSign4 p 0 + chiSign4 p 1 + chiSign4 p 3 < 0 ↔
      chiSign4 q 0 + chiSign4 q 1 + chiSign4 q 3 < 0 :=
    hp_ccw.2.2.1.symm.trans ((hsame 2 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hq_ccw.2.2.1)
  have h3 : 0 < chiSign4 p 0 + chiSign4 p 1 + chiSign4 p 2 ↔
      0 < chiSign4 q 0 + chiSign4 q 1 + chiSign4 q 2 :=
    hp_ccw.2.2.2.symm.trans ((hsame 3 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hq_ccw.2.2.2)
  -- Characterize `sum = 0` directly from the 4 circular-order predicates for a single configuration!
  have hsum_char : ∀ (r : Fin 4 → ℝ × ℝ), NoThreeCollinear r →
      (chiSign4 r 0 + chiSign4 r 1 + chiSign4 r 2 + chiSign4 r 3 = 0 ↔
        ¬ ((¬ (chiSign4 r 1 + chiSign4 r 2 + chiSign4 r 3 < 0)) ∧
           (0 < chiSign4 r 0 + chiSign4 r 2 + chiSign4 r 3) ∧
           (¬ (chiSign4 r 0 + chiSign4 r 1 + chiSign4 r 3 < 0)) ∧
           (0 < chiSign4 r 0 + chiSign4 r 1 + chiSign4 r 2)) ∧
        ¬ ((chiSign4 r 1 + chiSign4 r 2 + chiSign4 r 3 < 0) ∧
           (¬ (0 < chiSign4 r 0 + chiSign4 r 2 + chiSign4 r 3)) ∧
           (chiSign4 r 0 + chiSign4 r 1 + chiSign4 r 3 < 0) ∧
           (¬ (0 < chiSign4 r 0 + chiSign4 r 1 + chiSign4 r 2)))) := by
    intro r hr
    have hne := chiSign4_not_all_eq hr
    rcases chiSign4_pm_one hr 0 with r0 | r0 <;>
    rcases chiSign4_pm_one hr 1 with r1 | r1 <;>
    rcases chiSign4_pm_one hr 2 with r2 | r2 <;>
    rcases chiSign4_pm_one hr 3 with r3 | r3 <;>
    simp only [r0, r1, r2, r3] at hne ⊢ <;>
    first | (exfalso; exact hne ⟨trivial, trivial, trivial⟩) | norm_num
  have hconv_iff : IsConvexQuad4 p ↔ IsConvexQuad4 q := by
    rw [isConvexQuad4_iff_chiSign4_sum_zero hp, isConvexQuad4_iff_chiSign4_sum_zero hq,
        hsum_char p hp, hsum_char q hq, h0, h1, h2, h3]
  refine ⟨hconv_iff, ?_⟩
  intro a b c d' hcyc
  have hp_sum : chiSign4 p 0 + chiSign4 p 1 + chiSign4 p 2 + chiSign4 p 3 = 0 :=
    (isConvexQuad4_iff_chiSign4_sum_zero hp).mp ⟨a, b, c, d', hcyc⟩
  have hq_sum : chiSign4 q 0 + chiSign4 q 1 + chiSign4 q 2 + chiSign4 q 3 = 0 :=
    (isConvexQuad4_iff_chiSign4_sum_zero hq).mp (hconv_iff.mp ⟨a, b, c, d', hcyc⟩)
  -- When `t₀ + t₁ + t₂ + t₃ = 0`, `t_i` is read off directly from the 4 circular signs!
  have ht_eq : chiSign4 q = chiSign4 p := by
    have hsign0 : 0 < chiSign4 p 0 ↔ 0 < chiSign4 q 0 := by
      have hp0 : chiSign4 p 1 + chiSign4 p 2 + chiSign4 p 3 = -chiSign4 p 0 := by linarith
      have hq0 : chiSign4 q 1 + chiSign4 q 2 + chiSign4 q 3 = -chiSign4 q 0 := by linarith
      rw [hp0, hq0] at h0
      constructor
      · intro hx; linarith [h0.mp (by linarith)]
      · intro hx; linarith [h0.mpr (by linarith)]
    have hsign1 : 0 < chiSign4 p 1 ↔ 0 < chiSign4 q 1 := by
      have hp1 : chiSign4 p 0 + chiSign4 p 2 + chiSign4 p 3 = -chiSign4 p 1 := by linarith
      have hq1 : chiSign4 q 0 + chiSign4 q 2 + chiSign4 q 3 = -chiSign4 q 1 := by linarith
      rw [hp1, hq1] at h1
      constructor <;> intro hx
      · by_contra hle; have hqn : chiSign4 q 1 = -1 := by rcases chiSign4_pm_one hq 1 with h | h <;> linarith
        have := h1.mpr (by linarith); linarith
      · by_contra hle; have hpn : chiSign4 p 1 = -1 := by rcases chiSign4_pm_one hp 1 with h | h <;> linarith
        have := h1.mp (by linarith); linarith
    have hsign2 : 0 < chiSign4 p 2 ↔ 0 < chiSign4 q 2 := by
      have hp2 : chiSign4 p 0 + chiSign4 p 1 + chiSign4 p 3 = -chiSign4 p 2 := by linarith
      have hq2 : chiSign4 q 0 + chiSign4 q 1 + chiSign4 q 3 = -chiSign4 q 2 := by linarith
      rw [hp2, hq2] at h2
      constructor
      · intro hx; linarith [h2.mp (by linarith)]
      · intro hx; linarith [h2.mpr (by linarith)]
    have hsign3 : 0 < chiSign4 p 3 ↔ 0 < chiSign4 q 3 := by
      have hp3 : chiSign4 p 0 + chiSign4 p 1 + chiSign4 p 2 = -chiSign4 p 3 := by linarith
      have hq3 : chiSign4 q 0 + chiSign4 q 1 + chiSign4 q 2 = -chiSign4 q 3 := by linarith
      rw [hp3, hq3] at h3
      constructor <;> intro hx
      · by_contra hle; have hqn : chiSign4 q 3 = -1 := by rcases chiSign4_pm_one hq 3 with h | h <;> linarith
        have := h3.mpr (by linarith); linarith
      · by_contra hle; have hpn : chiSign4 p 3 = -1 := by rcases chiSign4_pm_one hp 3 with h | h <;> linarith
        have := h3.mp (by linarith); linarith
    funext i
    fin_cases i
    · rcases chiSign4_pm_one hp 0 with h | h <;> rcases chiSign4_pm_one hq 0 with g | g <;>
        simp [h, g] at hsign0 ⊢ <;> norm_num at hsign0
    · rcases chiSign4_pm_one hp 1 with h | h <;> rcases chiSign4_pm_one hq 1 with g | g <;>
        simp [h, g] at hsign1 ⊢ <;> norm_num at hsign1
    · rcases chiSign4_pm_one hp 2 with h | h <;> rcases chiSign4_pm_one hq 2 with g | g <;>
        simp [h, g] at hsign2 ⊢ <;> norm_num at hsign2
    · rcases chiSign4_pm_one hp 3 with h | h <;> rcases chiSign4_pm_one hq 3 with g | g <;>
        simp [h, g] at hsign3 ⊢ <;> norm_num at hsign3
  rcases hcyc with ⟨hab, hac, had, hbc, hbd, hcd, g1, g2, g3, g4⟩
  have hchi_eq : ∀ x y z : Fin 4, x ≠ y → x ≠ z → y ≠ z → chirotope q x y z = chirotope p x y z := by
    intro x y z hxy hxz hyz
    obtain ⟨_, _, h⟩ := chirotope_four_eq_sign_chiSign4 hp x y z hxy hxz hyz
    exact h q hq ht_eq
  refine ⟨hab, hac, had, hbc, hbd, hcd, ?_, ?_, ?_, ?_⟩
  · exact (chirotope_eq_one_iff (hq a b c hab hac hbc)).mp
      ((hchi_eq a b c hab hac hbc).trans ((chirotope_eq_one_iff (hp a b c hab hac hbc)).mpr g1))
  · exact (chirotope_eq_one_iff (hq b c d' hbc hbd hcd)).mp
      ((hchi_eq b c d' hbc hbd hcd).trans ((chirotope_eq_one_iff (hp b c d' hbc hbd hcd)).mpr g2))
  · exact (chirotope_eq_one_iff (hq c d' a hcd hac.symm had.symm)).mp
      ((hchi_eq c d' a hcd hac.symm had.symm).trans ((chirotope_eq_one_iff (hp c d' a hcd hac.symm had.symm)).mpr g3))
  · exact (chirotope_eq_one_iff (hq d' a b had.symm hbd.symm hab)).mp
      ((hchi_eq d' a b had.symm hbd.symm hab).trans ((chirotope_eq_one_iff (hp d' a b had.symm hbd.symm hab)).mpr g4))

/-! ### Extreme-Vertex Sector Propagation and Unsigned Short-Arc Additivity (`C8`, parts 2–5) -/

lemma extreme_sector_propagation {N : ℕ} (_hN : 4 ≤ N)
    {p q : Fin N → ℝ × ℝ} (hp : NoThreeCollinear p) (hq : NoThreeCollinear q)
    (hsame : SameCircularOrders p q)
    {v u w x : Fin N} (hsec : IsHullSector p v u w) (hext : IsExtremeVertex p x)
    (hxv : x ≠ v) (hxu : x ≠ u) (hxw : x ≠ w) :
    IsHullSector q v u w ∧ chirotope q = chirotope p := by
  rcases hsec with ⟨huv, hwv, huw, hdet_uw, hinside⟩
  obtain ⟨hdet_ux, hdet_xw⟩ := hinside x hxv hxu hxw
  -- Step 1: `(v, u, x, w)` forms a CCW convex cycle in `p`.
  let f : Fin 4 → Fin N := ![v, u, x, w]
  have hf_inj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hij ⊢ <;>
      first | rfl | exact absurd hij huv.symm | exact absurd hij hxv.symm | exact absurd hij hwv.symm |
        exact absurd hij huv | exact absurd hij hxu.symm | exact absurd hij huw |
        exact absurd hij hxv | exact absurd hij hxu | exact absurd hij hxw |
        exact absurd hij hwv | exact absurd hij huw.symm | exact absurd hij hxw.symm
  have hpf_nc : NoThreeCollinear (p ∘ f) := fun i j k hij hik hjk =>
    hp (f i) (f j) (f k) (hf_inj.ne hij) (hf_inj.ne hik) (hf_inj.ne hjk)
  have hqf_nc : NoThreeCollinear (q ∘ f) := fun i j k hij hik hjk =>
    hq (f i) (f j) (f k) (hf_inj.ne hij) (hf_inj.ne hik) (hf_inj.ne hjk)
  have hdet_xuw : 0 < det2 (sub2 (p x) (p u)) (sub2 (p w) (p u)) := by
    -- Express `p x - p v = α (p u - p v) + β (p w - p v)` via Cramer's rule!
    let D := det2 (sub2 (p u) (p v)) (sub2 (p w) (p v))
    let α := det2 (sub2 (p x) (p v)) (sub2 (p w) (p v)) / D
    let β := det2 (sub2 (p u) (p v)) (sub2 (p x) (p v)) / D
    have hD_pos : 0 < D := hdet_uw
    have hD_ne : D ≠ 0 := ne_of_gt hD_pos
    have hα_pos : 0 < α := div_pos hdet_xw hD_pos
    have hβ_pos : 0 < β := div_pos hdet_ux hD_pos
    have hcomb1 : (p x).1 - (p v).1 = α * ((p u).1 - (p v).1) + β * ((p w).1 - (p v).1) := by
      dsimp only [α, β]; field_simp [hD_ne]; dsimp only [D, det2, sub2]; ring
    have hcomb2 : (p x).2 - (p v).2 = α * ((p u).2 - (p v).2) + β * ((p w).2 - (p v).2) := by
      dsimp only [α, β]; field_simp [hD_ne]; dsimp only [D, det2, sub2]; ring
    have hdet_rel : det2 (sub2 (p x) (p u)) (sub2 (p w) (p u)) = (α + β - 1) * D := by
      dsimp only [α, β]; field_simp [hD_ne]; dsimp only [D, det2, sub2]; ring
    have hne : det2 (sub2 (p x) (p u)) (sub2 (p w) (p u)) ≠ 0 :=
      hp u x w hxu.symm huw hxw
    by_contra hle
    push_neg at hle
    have hlt : det2 (sub2 (p x) (p u)) (sub2 (p w) (p u)) < 0 := lt_of_le_of_ne hle hne
    have hsum_lt : α + β < 1 := by nlinarith [hdet_rel, hD_pos]
    obtain ⟨ξ, hξ⟩ := hext
    have hv_pos : 0 < dot2 ξ (sub2 (p v) (p x)) := hξ v hxv.symm
    have hu_pos : 0 < dot2 ξ (sub2 (p u) (p x)) := hξ u hxu.symm
    have hw_pos : 0 < dot2 ξ (sub2 (p w) (p x)) := hξ w hxw.symm
    have hzero : (1 - α - β) * dot2 ξ (sub2 (p v) (p x)) +
        α * dot2 ξ (sub2 (p u) (p x)) + β * dot2 ξ (sub2 (p w) (p x)) = 0 := by
      unfold dot2 sub2
      linear_combination -ξ.1 * hcomb1 - ξ.2 * hcomb2
    have hpos_sum : 0 < (1 - α - β) * dot2 ξ (sub2 (p v) (p x)) +
        α * dot2 ξ (sub2 (p u) (p x)) + β * dot2 ξ (sub2 (p w) (p x)) := by
      nlinarith
    linarith
  have hcyc_p : IsConvexCycle4 (p ∘ f) 0 1 2 3 := by
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
    · exact hdet_ux
    · exact hdet_xuw
    · have : det2 (sub2 (p w) (p x)) (sub2 (p v) (p x)) =
          det2 (sub2 (p x) (p v)) (sub2 (p w) (p v)) := by unfold det2 sub2; ring
      exact this ▸ hdet_xw
    · have : det2 (sub2 (p v) (p w)) (sub2 (p u) (p w)) =
          det2 (sub2 (p u) (p v)) (sub2 (p w) (p v)) := by unfold det2 sub2; ring
      exact this ▸ hdet_uw
  have hsame_f : SameCircularOrders (p ∘ f) (q ∘ f) := by
    intro i a b c hia hib hic hab hac hbc
    exact hsame (f i) (f a) (f b) (f c)
      (hf_inj.ne hia) (hf_inj.ne hib) (hf_inj.ne hic)
      (hf_inj.ne hab) (hf_inj.ne hac) (hf_inj.ne hbc)
  have hcyc_q : IsConvexCycle4 (q ∘ f) 0 1 2 3 :=
    (four_point_circular_orders_determine_convex hpf_nc hqf_nc hsame_f).2 0 1 2 3 hcyc_p
  have hq_uw : 0 < det2 (sub2 (q u) (q v)) (sub2 (q w) (q v)) := by
    have : det2 (sub2 (q u) (q v)) (sub2 (q w) (q v)) =
        det2 (sub2 ((q ∘ f) 0) ((q ∘ f) 3)) (sub2 ((q ∘ f) 1) ((q ∘ f) 3)) := by
      simp [f, det2, sub2]; ring
    rw [this]; exact hcyc_q.2.2.2.2.2.2.2.2.2
  -- Step 2: `IsHullSector q v u w`.
  have hsec_q : IsHullSector q v u w := by
    refine ⟨huv, hwv, huw, hq_uw, fun y hyv hyu hyw => ?_⟩
    have hp_uyw := hinside y hyv hyu hyw
    have hp_ccw : IsCCWTripleAt p v u y w := by
      unfold IsCCWTripleAt
      have h1 : chirotope p v u y = 1 := (chirotope_eq_one_iff (hp v u y huv.symm hyv.symm hyu.symm)).mpr hp_uyw.1
      have h2 : chirotope p v y w = 1 := (chirotope_eq_one_iff (hp v y w hyv.symm hwv.symm hyw)).mpr hp_uyw.2
      have h3 : chirotope p v w u = -1 := by
        rw [(chirotope_isAltSign hp).2.1 v u w huv.symm hwv.symm huw,
            (chirotope_eq_one_iff (hp v u w huv.symm hwv.symm huw)).mpr hdet_uw]
      linarith
    have hq_ccw : IsCCWTripleAt q v u y w :=
      (hsame v u y w huv.symm hyv.symm hwv.symm hyu.symm huw hyw).mp hp_ccw
    unfold IsCCWTripleAt at hq_ccw
    have hq_wu : chirotope q v w u = -1 := by
      rw [(chirotope_isAltSign hq).2.1 v u w huv.symm hwv.symm huw,
          (chirotope_eq_one_iff (hq v u w huv.symm hwv.symm huw)).mpr hq_uw]
    have hχq := chirotope_isAltSign hq
    rcases hχq.1 v u y huv.symm hyv.symm hyu.symm with h1 | h1 <;>
    rcases hχq.1 v y w hyv.symm hwv.symm hyw with h2 | h2
    · exact ⟨(chirotope_eq_one_iff (hq v u y huv.symm hyv.symm hyu.symm)).mp h1,
             (chirotope_eq_one_iff (hq v y w hyv.symm hwv.symm hyw)).mp h2⟩
    · linarith
    · linarith
    · linarith
  -- Step 3: All triples containing `v` have equal chirotope in `p` and `q`.
  have hchi_v : ∀ a b : Fin N, a ≠ v → b ≠ v → a ≠ b → chirotope q v a b = chirotope p v a b := by
    intro a b hav hbv hab
    have hχp := chirotope_isAltSign hp
    have hχq := chirotope_isAltSign hq
    by_cases hau : a = u
    · subst a
      by_cases hbw : b = w
      · subst b
        rw [(chirotope_eq_one_iff (hp v u w huv.symm hwv.symm huw)).mpr hdet_uw,
            (chirotope_eq_one_iff (hq v u w huv.symm hwv.symm huw)).mpr hq_uw]
      · rw [(chirotope_eq_one_iff (hp v u b huv.symm hbv.symm hab)).mpr (hinside b hbv hab.symm hbw).1,
            (chirotope_eq_one_iff (hq v u b huv.symm hbv.symm hab)).mpr (hsec_q.2.2.2.2 b hbv hab.symm hbw).1]
    · by_cases hbu : b = u
      · subst b
        rw [hχp.2.1 v u a huv.symm hav.symm hab.symm, hχq.2.1 v u a huv.symm hav.symm hab.symm]
        by_cases haw : a = w
        · subst a
          rw [(chirotope_eq_one_iff (hp v u w huv.symm hwv.symm huw)).mpr hdet_uw,
              (chirotope_eq_one_iff (hq v u w huv.symm hwv.symm huw)).mpr hq_uw]
        · rw [(chirotope_eq_one_iff (hp v u a huv.symm hav.symm (Ne.symm hau))).mpr (hinside a hav hau haw).1,
              (chirotope_eq_one_iff (hq v u a huv.symm hav.symm (Ne.symm hau))).mpr (hsec_q.2.2.2.2 a hav hau haw).1]
      · -- Neither `a` nor `b` is `u`: `det(u-v, a-v) > 0` and `det(u-v, b-v) > 0` in both `p` and `q`!
        have hp_ua : chirotope p v u a = 1 := by
          by_cases haw : a = w
          · subst a; exact (chirotope_eq_one_iff (hp v u w huv.symm hwv.symm huw)).mpr hdet_uw
          · exact (chirotope_eq_one_iff (hp v u a huv.symm hav.symm (Ne.symm hau))).mpr (hinside a hav hau haw).1
        have hq_ua : chirotope q v u a = 1 := by
          by_cases haw : a = w
          · subst a; exact (chirotope_eq_one_iff (hq v u w huv.symm hwv.symm huw)).mpr hq_uw
          · exact (chirotope_eq_one_iff (hq v u a huv.symm hav.symm (Ne.symm hau))).mpr (hsec_q.2.2.2.2 a hav hau haw).1
        have hp_bu : chirotope p v b u = -1 := by
          rw [hχp.2.1 v u b huv.symm hbv.symm (Ne.symm hbu)]
          by_cases hbw : b = w
          · subst b; rw [(chirotope_eq_one_iff (hp v u w huv.symm hwv.symm huw)).mpr hdet_uw]
          · rw [(chirotope_eq_one_iff (hp v u b huv.symm hbv.symm (Ne.symm hbu))).mpr (hinside b hbv hbu hbw).1]
        have hq_bu : chirotope q v b u = -1 := by
          rw [hχq.2.1 v u b huv.symm hbv.symm (Ne.symm hbu)]
          by_cases hbw : b = w
          · subst b; rw [(chirotope_eq_one_iff (hq v u w huv.symm hwv.symm huw)).mpr hq_uw]
          · rw [(chirotope_eq_one_iff (hq v u b huv.symm hbv.symm (Ne.symm hbu))).mpr (hsec_q.2.2.2.2 b hbv hbu hbw).1]
        have hiff := hsame v u a b huv.symm hav.symm hbv.symm (Ne.symm hau) (Ne.symm hbu) hab
        unfold IsCCWTripleAt at hiff
        rw [hp_ua, hp_bu, hq_ua, hq_bu] at hiff
        rcases hχp.1 v a b hav.symm hbv.symm hab with hp1 | hp1 <;>
        rcases hχq.1 v a b hav.symm hbv.symm hab with hq1 | hq1 <;>
        simp [hp1, hq1] at hiff ⊢ <;> norm_num at hiff
  -- Step 4: Every triple `(a, b, c)` off `v` also has equal chirotope.
  have hchi_off_ordered : ∀ a b c : Fin N, a ≠ v → b ≠ v → c ≠ v → a ≠ b → a ≠ c → b ≠ c →
      chirotope p v a b = 1 → chirotope p v a c = 1 →
      chirotope q a b c = chirotope p a b c := by
    intro a b c hav hbv hcv hab hac hbc hpab hpac
    have hχp := chirotope_isAltSign hp
    have hχq := chirotope_isAltSign hq
    have hqab : chirotope q v a b = 1 := (hchi_v a b hav hbv hab).trans hpab
    have hqac : chirotope q v a c = 1 := (hchi_v a c hav hcv hac).trans hpac
    have hp1 : chirotope p a v b = -1 := by
      rw [altSign_swap_first_two hχp hav.symm hbv.symm hab, hpab]
    have hq1 : chirotope q a v b = -1 := by
      rw [altSign_swap_first_two hχq hav.symm hbv.symm hab, hqab]
    have hp2 : chirotope p a c v = 1 := by
      rw [hχp.2.2 v a c hav.symm hcv.symm hac, hpac]
    have hq2 : chirotope q a c v = 1 := by
      rw [hχq.2.2 v a c hav.symm hcv.symm hac, hqac]
    have hiff := hsame a v b c hav hab hac hbv.symm hcv.symm hbc
    unfold IsCCWTripleAt at hiff
    rw [hp1, hp2, hq1, hq2] at hiff
    rcases hχp.1 a b c hab hac hbc with hp3 | hp3 <;>
    rcases hχq.1 a b c hab hac hbc with hq3 | hq3 <;>
    simp [hp3, hq3] at hiff ⊢ <;> norm_num at hiff
  -- Any 3 rays in the open sector `(u, w)` have a unique ray `a` with `det(a-v, b-v) > 0` and `det(a-v, c-v) > 0`.
  have hsector_trans : ∀ a b c : Fin N, a ≠ v → b ≠ v → c ≠ v → a ≠ b → a ≠ c → b ≠ c →
      chirotope p v a b = 1 → chirotope p v b c = 1 → chirotope p v a c = 1 := by
    intro a b c hav hbv hcv hab hac hbc hpab hpbc
    -- Coordinates of every ray `y ≠ v` in basis `(p u - p v, p w - p v)`: `α_y ≥ 0, β_y ≥ 0`, not both `0`!
    let U := sub2 (p u) (p v)
    let W := sub2 (p w) (p v)
    let D := det2 U W
    have hD : 0 < D := hdet_uw
    have hD_ne : D ≠ 0 := ne_of_gt hD
    let coords : Fin N → ℝ × ℝ := fun y =>
      (det2 (sub2 (p y) (p v)) W / D, det2 U (sub2 (p y) (p v)) / D)
    have hnn : ∀ y : Fin N, y ≠ v →
        0 ≤ (coords y).1 ∧ 0 ≤ (coords y).2 ∧ 0 < (coords y).1 + (coords y).2 := by
      intro y hyv
      by_cases hyu : y = u
      · subst y
        have h1 : (coords u).1 = 1 := by dsimp only [coords]; change D / D = 1; exact div_self hD_ne
        have h2 : (coords u).2 = 0 := by dsimp only [coords]; change det2 U U / D = 0; rw [det2_self, zero_div]
        exact ⟨by linarith, by linarith, by linarith⟩
      · by_cases hyw : y = w
        · subst y
          have h1 : (coords w).1 = 0 := by dsimp only [coords]; change det2 W W / D = 0; rw [det2_self, zero_div]
          have h2 : (coords w).2 = 1 := by dsimp only [coords]; change D / D = 1; exact div_self hD_ne
          exact ⟨by linarith, by linarith, by linarith⟩
        · obtain ⟨h1, h2⟩ := hinside y hyv hyu hyw
          have hc1 : 0 < (coords y).1 := div_pos h2 hD
          have hc2 : 0 < (coords y).2 := div_pos h1 hD
          exact ⟨le_of_lt hc1, le_of_lt hc2, by linarith⟩
    have hdet_coords : ∀ y z : Fin N,
        det2 (sub2 (p y) (p v)) (sub2 (p z) (p v)) =
          D * ((coords y).1 * (coords z).2 - (coords y).2 * (coords z).1) := by
      intro y z
      dsimp only [coords]
      field_simp [hD_ne]
      dsimp only [D, U, W, det2, sub2]; ring
    have ha := hnn a hav; have hb := hnn b hbv; have hc := hnn c hcv
    have dab : 0 < (coords a).1 * (coords b).2 - (coords a).2 * (coords b).1 := by
      have := (chirotope_eq_one_iff (hp v a b hav.symm hbv.symm hab)).mp hpab
      rw [hdet_coords] at this; nlinarith
    have dbc : 0 < (coords b).1 * (coords c).2 - (coords b).2 * (coords c).1 := by
      have := (chirotope_eq_one_iff (hp v b c hbv.symm hcv.symm hbc)).mp hpbc
      rw [hdet_coords] at this; nlinarith
    have dac : 0 < (coords a).1 * (coords c).2 - (coords a).2 * (coords c).1 := by
      have hid : ((coords b).1 + (coords b).2) *
            ((coords a).1 * (coords c).2 - (coords a).2 * (coords c).1) =
          ((coords a).1 * (coords b).2 - (coords a).2 * (coords b).1) * ((coords c).1 + (coords c).2) +
          ((coords b).1 * (coords c).2 - (coords b).2 * (coords c).1) * ((coords a).1 + (coords a).2) := by
        ring
      have hpos : 0 < ((coords b).1 + (coords b).2) *
          ((coords a).1 * (coords c).2 - (coords a).2 * (coords c).1) := by
        rw [hid]; nlinarith [ha.2.2, hc.2.2]
      nlinarith [hb.2.2]
    exact (chirotope_eq_one_iff (hp v a c hav.symm hcv.symm hac)).mpr (by rw [hdet_coords]; nlinarith)
  refine ⟨hsec_q, chirotope_eq_of_eq_distinct (fun a b c hab hac hbc => ?_)⟩
  have hχp := chirotope_isAltSign hp
  have hχq := chirotope_isAltSign hq
  by_cases hav : a = v
  · subst a; exact hchi_v b c hab.symm hac.symm hbc
  by_cases hbv : b = v
  · subst b
    rw [altSign_swap_first_two hχq (Ne.symm hav) hbc hac,
        altSign_swap_first_two hχp (Ne.symm hav) hbc hac,
        hchi_v a c hav hbc.symm hac]
  by_cases hcv : c = v
  · subst c
    rw [hχq.2.2 v a b (Ne.symm hav) (Ne.symm hbv) hab,
        hχp.2.2 v a b (Ne.symm hav) (Ne.symm hbv) hab,
        hchi_v a b hav hbv hab]
  -- All three `a, b, c` are `≠ v`: find the minimum ray in the open sector `(u, w)`!
  rcases hχp.1 v a b (Ne.symm hav) (Ne.symm hbv) hab with hab1 | hab1 <;>
  rcases hχp.1 v b c (Ne.symm hbv) (Ne.symm hcv) hbc with hbc1 | hbc1 <;>
  rcases hχp.1 v a c (Ne.symm hav) (Ne.symm hcv) hac with hac1 | hac1
  · exact hchi_off_ordered a b c hav hbv hcv hab hac hbc hab1 hac1
  · exfalso; have := hsector_trans a b c hav hbv hcv hab hac hbc hab1 hbc1; linarith
  · exact hchi_off_ordered a b c hav hbv hcv hab hac hbc hab1 hac1
  · -- `c < a < b`: use cyclic shift `(c, a, b)`!
    have hca : chirotope p v c a = 1 := by rw [hχp.2.1 v a c (Ne.symm hav) (Ne.symm hcv) hac, hac1]; ring
    have hcb : chirotope p v c b = 1 := by rw [hχp.2.1 v b c (Ne.symm hbv) (Ne.symm hcv) hbc, hbc1]; ring
    rw [hχq.2.2 c a b hac.symm hbc.symm hab, hχp.2.2 c a b hac.symm hbc.symm hab,
        hchi_off_ordered c a b hcv hav hbv hac.symm hbc.symm hab hca hcb]
  · -- `b < a < c`: swap `(b, a, c)`!
    have hba : chirotope p v b a = 1 := by rw [hχp.2.1 v a b (Ne.symm hav) (Ne.symm hbv) hab, hab1]; ring
    rw [altSign_swap_first_two hχq hab.symm hbc hac,
        altSign_swap_first_two hχp hab.symm hbc hac,
        hchi_off_ordered b a c hbv hav hcv hab.symm hbc hac hba hbc1]
  · -- `b < c < a`: cyclic shift `(b, c, a)`!
    have hba : chirotope p v b a = 1 := by rw [hχp.2.1 v a b (Ne.symm hav) (Ne.symm hbv) hab, hab1]; ring
    rw [← hχq.2.2 a b c hab hac hbc, ← hχp.2.2 a b c hab hac hbc,
        hchi_off_ordered b c a hbv hcv hav hbc hab.symm hac.symm hbc1 hba]
  · exfalso
    have hba : chirotope p v b a = 1 := by rw [hχp.2.1 v a b (Ne.symm hav) (Ne.symm hbv) hab, hab1]; ring
    have hcb : chirotope p v c b = 1 := by rw [hχp.2.1 v b c (Ne.symm hbv) (Ne.symm hcv) hbc, hbc1]; ring
    have hca := hsector_trans c b a hcv hbv hav hbc.symm hac.symm hab.symm hcb hba
    rw [hχp.2.1 v a c (Ne.symm hav) (Ne.symm hcv) hac, hac1] at hca; linarith
  · -- `c < b < a`: cyclic shift `(c, a, b)`!
    have hcb : chirotope p v c b = 1 := by rw [hχp.2.1 v b c (Ne.symm hbv) (Ne.symm hcv) hbc, hbc1]; ring
    have hca : chirotope p v c a = 1 := by rw [hχp.2.1 v a c (Ne.symm hav) (Ne.symm hcv) hac, hac1]; ring
    rw [hχq.2.2 c a b hac.symm hbc.symm hab, hχp.2.2 c a b hac.symm hbc.symm hab,
        hchi_off_ordered c a b hcv hav hbv hac.symm hbc.symm hab hca hcb]

lemma unsigned_short_arc_iff {N : ℕ} {θ : AngleData N} (hθ : IsValidAngleData θ)
    {v u w x : Fin N} (huv : u ≠ v) (hwv : w ≠ v) (hxv : x ≠ v)
    (huw : u ≠ w) (hux : u ≠ x) (hwx : w ≠ x)
    {ray : {i : Fin N // i ≠ v} → ℝ × ℝ}
    (hnorm : ∀ i, normSq2 (ray i) = 1)
    (hdot : ∀ i j, i ≠ j → dot2 (ray i) (ray j) = Real.cos (angleAt θ v i.1 j.1))
    (hdet_uw : 0 < det2 (ray ⟨u, huv⟩) (ray ⟨w, hwv⟩)) :
    (0 < det2 (ray ⟨u, huv⟩) (ray ⟨x, hxv⟩) ∧ 0 < det2 (ray ⟨x, hxv⟩) (ray ⟨w, hwv⟩)) ↔
      angleAt θ v u x + angleAt θ v x w = angleAt θ v u w := by
  obtain ⟨α, hα⟩ := exists_uVec_of_normSq2_eq_one (hnorm ⟨u, huv⟩)
  obtain ⟨β, hβ⟩ := exists_uVec_of_normSq2_eq_one (hnorm ⟨w, hwv⟩)
  obtain ⟨γ, hγ⟩ := exists_uVec_of_normSq2_eq_one (hnorm ⟨x, hxv⟩)
  set A_uw := angleAt θ v u w
  set A_ux := angleAt θ v u x
  set A_xw := angleAt θ v x w
  have hAuw0 : 0 < A_uw := hθ.pos huv.symm hwv.symm huw
  have hAuwpi : A_uw < Real.pi := hθ.lt_pi huv.symm hwv.symm huw
  have hAux0 : 0 < A_ux := hθ.pos huv.symm hxv.symm hux
  have hAuxpi : A_ux < Real.pi := hθ.lt_pi huv.symm hxv.symm hux
  have hAxw0 : 0 < A_xw := hθ.pos hxv.symm hwv.symm hwx.symm
  have hAxwpi : A_xw < Real.pi := hθ.lt_pi hxv.symm hwv.symm hwx.symm
  have hduw : dot2 (uVec α) (uVec β) = Real.cos A_uw := by
    rw [hα, hβ]; exact hdot ⟨u, huv⟩ ⟨w, hwv⟩ (by intro h; exact huw (congrArg Subtype.val h))
  have hdux : dot2 (uVec α) (uVec γ) = Real.cos A_ux := by
    rw [hα, hγ]; exact hdot ⟨u, huv⟩ ⟨x, hxv⟩ (by intro h; exact hux (congrArg Subtype.val h))
  have hdxw : dot2 (uVec γ) (uVec β) = Real.cos A_xw := by
    rw [hγ, hβ]; exact hdot ⟨x, hxv⟩ ⟨w, hwv⟩ (by intro h; exact hwx.symm (congrArg Subtype.val h))
  -- Identify `uVec β = uVec (α + A_uw)` using `det2 > 0` and `dot2 = cos A_uw`!
  have hβ_eq : uVec β = uVec (α + A_uw) := by
    rw [dot2_uVec] at hduw
    obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.mp hduw
    · rw [uVec_eq_iff]; exact ⟨k, by linear_combination hk⟩
    · exfalso
      have hsin : det2 (uVec α) (uVec β) = -Real.sin A_uw := by
        rw [det2_uVec]
        have hsub : β - α = -A_uw + (k : ℤ) * (2 * Real.pi) := by linear_combination hk
        rw [hsub, Real.sin_add_int_mul_two_pi, Real.sin_neg]
      rw [hα, hβ] at hsin
      have hspos := Real.sin_pos_of_pos_of_lt_pi hAuw0 hAuwpi
      linarith
  constructor
  · rintro ⟨h1, h2⟩
    have hγ_eq : uVec γ = uVec (α + A_ux) := by
      rw [dot2_uVec] at hdux
      obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.mp hdux
      · rw [uVec_eq_iff]; exact ⟨k, by linear_combination hk⟩
      · exfalso
        have hsin : det2 (uVec α) (uVec γ) = -Real.sin A_ux := by
          rw [det2_uVec]
          have hsub : γ - α = -A_ux + (k : ℤ) * (2 * Real.pi) := by linear_combination hk
          rw [hsub, Real.sin_add_int_mul_two_pi, Real.sin_neg]
        rw [hα, hγ] at hsin
        linarith [Real.sin_pos_of_pos_of_lt_pi hAux0 hAuxpi]
    have hβ_eq2 : uVec β = uVec (α + A_ux + A_xw) := by
      rw [hγ_eq, dot2_uVec] at hdxw
      obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.mp hdxw
      · rw [uVec_eq_iff]; exact ⟨k, by linear_combination hk⟩
      · exfalso
        have hsin : det2 (uVec (α + A_ux)) (uVec β) = -Real.sin A_xw := by
          rw [det2_uVec]
          have hsub : β - (α + A_ux) = -A_xw + (k : ℤ) * (2 * Real.pi) := by linear_combination hk
          rw [hsub, Real.sin_add_int_mul_two_pi, Real.sin_neg]
        rw [← hγ_eq, hγ, hβ] at hsin
        linarith [Real.sin_pos_of_pos_of_lt_pi hAxw0 hAxwpi]
    have heq : uVec (α + A_uw) = uVec (α + A_ux + A_xw) := hβ_eq.symm.trans hβ_eq2
    obtain ⟨k, hk⟩ := (uVec_eq_iff _ _).mp heq
    have hk0 : k = 0 := by
      have h1i : (-1 : ℤ) < k := by exact_mod_cast (show (-1 : ℝ) < k by nlinarith [Real.pi_pos])
      have h2i : k < (1 : ℤ) := by exact_mod_cast (show (k : ℝ) < 1 by nlinarith [Real.pi_pos])
      omega
    subst hk0; simp at hk; linarith
  · intro hsum
    -- Show `uVec γ = uVec (α + A_ux)` (the negative branch fails `cos A_xw`).
    have hγ_eq : uVec γ = uVec (α + A_ux) := by
      rw [dot2_uVec] at hdux
      obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.mp hdux
      · rw [uVec_eq_iff]; exact ⟨k, by linear_combination hk⟩
      · exfalso
        have hγ_neg : uVec γ = uVec (α - A_ux) := by
          rw [uVec_eq_iff]; exact ⟨-k, by push_cast; linear_combination -hk⟩
        rw [hγ_neg, hβ_eq, dot2_uVec] at hdxw
        have hsub : (α + A_uw) - (α - A_ux) = A_uw + A_ux := by ring
        rw [hsub] at hdxw
        obtain ⟨m, hm | hm⟩ := Real.cos_eq_cos_iff.mp hdxw
        · -- `A_uw + A_ux = 2πm + A_xw`, i.e., `2 A_ux = 2πm`, impossible for `0 < A_ux < π`!
          have hm0 : m = 0 := by
            have h1i : (-1 : ℤ) < m := by exact_mod_cast (show (-1 : ℝ) < m by nlinarith [Real.pi_pos])
            have h2i : m < (1 : ℤ) := by exact_mod_cast (show (m : ℝ) < 1 by nlinarith [Real.pi_pos])
            omega
          subst hm0; simp at hm; linarith
        · -- `A_uw + A_ux = 2πm - A_xw`, i.e., `2 A_uw = 2πm`, impossible for `0 < A_uw < π`!
          have hm1 : m = 1 := by
            have h1i : (0 : ℤ) < m := by exact_mod_cast (show (0 : ℝ) < m by nlinarith [Real.pi_pos])
            have h2i : m < (2 : ℤ) := by exact_mod_cast (show (m : ℝ) < 2 by nlinarith [Real.pi_pos])
            omega
          subst hm1; simp at hm; linarith
    rw [← hα, ← hβ, ← hγ, hγ_eq, hβ_eq, det2_uVec, det2_uVec]
    have h1 : α + A_ux - α = A_ux := by ring
    have h2 : α + A_uw - (α + A_ux) = A_xw := by linarith
    rw [h1, h2]
    exact ⟨Real.sin_pos_of_pos_of_lt_pi hAux0 hAuxpi, Real.sin_pos_of_pos_of_lt_pi hAxw0 hAxwpi⟩

/-- **C8 (Theorem 4, parts 1–2):** (1) If two four-point configurations with no three collinear
points have the same directed circular neighbor lists, then both or neither are convex
quadrilaterals, with the same counterclockwise hull cycles. (2) Let `N ≥ 4` and let `p`, `q` be
`N`-point configurations with no three collinear points and the same lists. If at `v` all other rays
of `p` lie strictly inside the short counterclockwise sector from `u` to `w`, and some `x ∉ {v, u,
w}` is extreme in `p`, then the same holds for the sector in `q`, and all triple signs of `p` and
`q` agree. (3) For a table with angles in `(0, π)`, unit rays at `v` with these angles, and distinct
`u, w, x` with `w` less than `π` counterclockwise from `u`, the ray to `x` lies strictly between
those to `u` and `w` iff `θ_v(u, x) + θ_v(x, w) = θ_v(u, w)`. (4) `twinConfig1` and `twinConfig2`
have the same lists but different triple signs. (5) Some four-point table with angles in `(0, π)`
satisfies `(T)`, passes hubs `0, 1` and has fans at all vertices with the circular lists of a convex
quadrilateral, yet fails the short-arc equation at vertex `1`. -/
theorem theorem4_part1_circular_orders :
    (∀ p q : Fin 4 → ℝ × ℝ, NoThreeCollinear p → NoThreeCollinear q →
      SameCircularOrders p q →
      (IsConvexQuad4 p ↔ IsConvexQuad4 q) ∧
      (∀ a b c d' : Fin 4, IsConvexCycle4 p a b c d' → IsConvexCycle4 q a b c d')) ∧
    (∀ {N : ℕ}, 4 ≤ N →
      ∀ (p q : Fin N → ℝ × ℝ), NoThreeCollinear p → NoThreeCollinear q →
        SameCircularOrders p q →
        ∀ v u w x : Fin N,
          IsHullSector p v u w → IsExtremeVertex p x →
          x ≠ v → x ≠ u → x ≠ w →
          IsHullSector q v u w ∧ chirotope q = chirotope p) ∧
    (∀ {N : ℕ} (θ : AngleData N), IsValidAngleData θ →
      ∀ (v u w x : Fin N) (huv : u ≠ v) (hwv : w ≠ v) (hxv : x ≠ v),
        u ≠ w → u ≠ x → w ≠ x →
        ∀ (ray : {i : Fin N // i ≠ v} → ℝ × ℝ),
          (∀ i, normSq2 (ray i) = 1) →
          (∀ i j, i ≠ j → dot2 (ray i) (ray j) = Real.cos (angleAt θ v i.1 j.1)) →
          0 < det2 (ray ⟨u, huv⟩) (ray ⟨w, hwv⟩) →
          ((0 < det2 (ray ⟨u, huv⟩) (ray ⟨x, hxv⟩) ∧
              0 < det2 (ray ⟨x, hxv⟩) (ray ⟨w, hwv⟩)) ↔
            angleAt θ v u x + angleAt θ v x w = angleAt θ v u w)) ∧
    (SameCircularOrders twinConfig1 twinConfig2 ∧
      ¬ (∀ i j k : Fin 4, chirotope twinConfig1 i j k = chirotope twinConfig2 i j k)) ∧
    (∃ (θ : AngleData 4) (rays : (i : Fin 4) → {j : Fin 4 // j ≠ i} → ℝ × ℝ),
      IsValidAngleData θ ∧ SatisfiesT θ ∧
      (∀ i j, normSq2 (rays i j) = 1) ∧
      (∀ i j k, j ≠ k → dot2 (rays i j) (rays i k) = Real.cos (angleAt θ i j.1 k.1)) ∧
      (∀ q : QuadIdx 4, PassesHubSpec θ (q, 0) ∧ PassesHubSpec θ (q, 1)) ∧
      (∃ p_conv : Fin 4 → ℝ × ℝ, IsConvexCycle4 p_conv 0 1 2 3 ∧
        (∀ i a b c : Fin 4,
          (ha : a ≠ i) → (hb : b ≠ i) → (hc : c ≠ i) → a ≠ b → a ≠ c → b ≠ c →
          let s := (if 0 < det2 (rays i ⟨a, ha⟩) (rays i ⟨b, hb⟩) then (1 : ℝ) else -1) +
                   (if 0 < det2 (rays i ⟨b, hb⟩) (rays i ⟨c, hc⟩) then 1 else -1) +
                   (if 0 < det2 (rays i ⟨c, hc⟩) (rays i ⟨a, ha⟩) then 1 else -1)
          (0 < s ↔ IsCCWTripleAt p_conv i a b c))) ∧
      angleAt θ 1 0 3 + angleAt θ 1 3 2 ≠ angleAt θ 1 0 2) := by
  refine ⟨fun p q hp hq hs => four_point_circular_orders_determine_convex hp hq hs,
    fun hN p q hp hq hs v u w x hsec hext hxv hxu hxw =>
      extreme_sector_propagation hN hp hq hs hsec hext hxv hxu hxw,
    fun θ hθ v u w x huv hwv hxv huw hux hwx ray hn hd hdet =>
      unsigned_short_arc_iff hθ huv hwv hxv huw hux hwx hn hd hdet,
    ⟨twinConfigs_sameCircularOrders, ?_⟩, ?_⟩
  · intro hall
    have h012 := hall 0 1 2
    norm_num [chirotope, twinConfig1, twinConfig2, det2, sub2] at h012
  · -- Part 5: `witnessTablePi6` with each independent fan oriented to match `squareConfig` (`0-1-2-3`)!
    -- Helper: reflect a fan across the x-axis if needed so its sign on the canonical triple is positive!
    have hex_ray : ∀ i : Fin 4,
        ∃ u : {j : Fin 4 // j ≠ i} → ℝ × ℝ,
          (∀ j, normSq2 (u j) = 1) ∧
          (∀ j k, j ≠ k → dot2 (u j) (u k) = Real.cos (angleAt witnessTablePi6 i j.1 k.1)) ∧
          (∀ a b c : Fin 4, (ha : a ≠ i) → (hb : b ≠ i) → (hc : c ≠ i) →
            a ≠ b → a ≠ c → b ≠ c →
            ((0 < (if 0 < det2 (u ⟨a, ha⟩) (u ⟨b, hb⟩) then (1 : ℝ) else -1) +
                  (if 0 < det2 (u ⟨b, hb⟩) (u ⟨c, hc⟩) then 1 else -1) +
                  (if 0 < det2 (u ⟨c, hc⟩) (u ⟨a, ha⟩) then 1 else -1)) ↔
             IsCCWTripleAt squareConfig i a b c)) := by
      intro i
      obtain ⟨u0, hun0, hdot0⟩ := witnessTablePi6_allFans i
      let refl : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, -p.2)
      -- First prove `det2 (u0 x) (u0 y) ≠ 0` for all `x ≠ y`.
      have hdet_ne : ∀ (u : {j : Fin 4 // j ≠ i} → ℝ × ℝ),
          (∀ j, normSq2 (u j) = 1) →
          (∀ j k, j ≠ k → dot2 (u j) (u k) = Real.cos (angleAt witnessTablePi6 i j.1 k.1)) →
          ∀ j k, j ≠ k → det2 (u j) (u k) ≠ 0 := by
        intro u hun hdot j k hjk
        have hlag := lagrange_identity_2d (u j) (u k)
        rw [hun j, hun k, hdot j k hjk] at hlag
        have hsin := witnessTablePi6_valid.sin_pos j.2.symm k.2.symm (fun h => hjk (Subtype.ext h))
        have hsq : det2 (u j) (u k) ^ 2 = Real.sin (angleAt witnessTablePi6 i j.1 k.1) ^ 2 := by
          linarith [Real.sin_sq_add_cos_sq (angleAt witnessTablePi6 i j.1 k.1)]
        intro h0; rw [h0] at hsq; nlinarith
      -- Pick a canonical ordered triple `(a₀, b₀, c₀)` for vertex `i` with `IsCCWTripleAt squareConfig i a₀ b₀ c₀` = True.
      have hsq_ccw : ∀ (a b c : Fin 4), a ≠ i → b ≠ i → c ≠ i → a ≠ b → a ≠ c → b ≠ c →
          a < b → b < c → IsCCWTripleAt squareConfig i a b c := by
        intro a b c ha hb hc hab hac hbc hlt1 hlt2
        have h4 : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := fun x => by fin_cases x <;> simp
        rcases h4 i with rfl | rfl | rfl | rfl <;>
        rcases h4 a with rfl | rfl | rfl | rfl <;>
        rcases h4 b with rfl | rfl | rfl | rfl <;>
        rcases h4 c with rfl | rfl | rfl | rfl <;>
        first
        | exact absurd rfl ha | exact absurd rfl hb | exact absurd rfl hc
        | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hbc
        | exact absurd hlt1 (by decide) | exact absurd hlt2 (by decide)
        | norm_num [IsCCWTripleAt, chirotope, squareConfig, det2, sub2]
      -- Canonical `(a₀, b₀, c₀)` in increasing order for each `i`.
      let canon : Fin 4 → Fin 4 × Fin 4 × Fin 4
        | 0 => (1, 2, 3)
        | 1 => (0, 2, 3)
        | 2 => (0, 1, 3)
        | 3 => (0, 1, 2)
      have hcanon_prop : (canon i).1 ≠ i ∧ (canon i).2.1 ≠ i ∧ (canon i).2.2 ≠ i ∧
          (canon i).1 < (canon i).2.1 ∧ (canon i).2.1 < (canon i).2.2 := by
        fin_cases i <;> decide
      set a₀ := (canon i).1
      set b₀ := (canon i).2.1
      set c₀ := (canon i).2.2
      have ha₀ : a₀ ≠ i := hcanon_prop.1
      have hb₀ : b₀ ≠ i := hcanon_prop.2.1
      have hc₀ : c₀ ≠ i := hcanon_prop.2.2.1
      have hab₀ : a₀ < b₀ := hcanon_prop.2.2.2.1
      have hbc₀ : b₀ < c₀ := hcanon_prop.2.2.2.2
      have hac₀ : a₀ < c₀ := lt_trans hab₀ hbc₀
      let s0 : ℝ :=
        (if 0 < det2 (u0 ⟨a₀, ha₀⟩) (u0 ⟨b₀, hb₀⟩) then (1 : ℝ) else -1) +
        (if 0 < det2 (u0 ⟨b₀, hb₀⟩) (u0 ⟨c₀, hc₀⟩) then 1 else -1) +
        (if 0 < det2 (u0 ⟨c₀, hc₀⟩) (u0 ⟨a₀, ha₀⟩) then 1 else -1)
      let u : {j : Fin 4 // j ≠ i} → ℝ × ℝ := if 0 < s0 then u0 else fun j => refl (u0 j)
      have hun : ∀ j, normSq2 (u j) = 1 := by
        intro j; dsimp only [u]; split_ifs
        · exact hun0 j
        · simp [refl, normSq2]; exact hun0 j
      have hdot : ∀ j k, j ≠ k → dot2 (u j) (u k) = Real.cos (angleAt witnessTablePi6 i j.1 k.1) := by
        intro j k hjk; dsimp only [u]; split_ifs
        · exact hdot0 j k hjk
        · have : dot2 (refl (u0 j)) (refl (u0 k)) = dot2 (u0 j) (u0 k) := by
            unfold dot2 refl; ring
          rw [this]; exact hdot0 j k hjk
      have hs_pos_canon :
          0 < (if 0 < det2 (u ⟨a₀, ha₀⟩) (u ⟨b₀, hb₀⟩) then (1 : ℝ) else -1) +
              (if 0 < det2 (u ⟨b₀, hb₀⟩) (u ⟨c₀, hc₀⟩) then 1 else -1) +
              (if 0 < det2 (u ⟨c₀, hc₀⟩) (u ⟨a₀, ha₀⟩) then 1 else -1) := by
        have hd1 := hdet_ne u0 hun0 hdot0 ⟨a₀, ha₀⟩ ⟨b₀, hb₀⟩ (fun h => ne_of_lt hab₀ (congrArg Subtype.val h))
        have hd2 := hdet_ne u0 hun0 hdot0 ⟨b₀, hb₀⟩ ⟨c₀, hc₀⟩ (fun h => ne_of_lt hbc₀ (congrArg Subtype.val h))
        have hd3 := hdet_ne u0 hun0 hdot0 ⟨c₀, hc₀⟩ ⟨a₀, ha₀⟩ (fun h => (ne_of_lt hac₀).symm (congrArg Subtype.val h))
        dsimp only [u]
        by_cases hs : 0 < s0
        · simp only [hs, ↓reduceIte]; exact hs
        · simp only [hs, ↓reduceIte]
          have hrefl_det : ∀ x y : ℝ × ℝ, det2 (refl x) (refl y) = -det2 x y := fun x y => by
            unfold det2 refl; ring
          have hflip : ∀ z : ℝ, z ≠ 0 →
              (if 0 < -z then (1 : ℝ) else -1) = -(if 0 < z then (1 : ℝ) else -1) := by
            intro z hz
            rcases lt_or_gt_of_ne hz with hlt | hgt
            · rw [if_pos (by linarith), if_neg (by linarith)]; norm_num
            · rw [if_neg (by linarith), if_pos hgt]
          simp only [hrefl_det, hflip _ hd1, hflip _ hd2, hflip _ hd3]
          -- Since `s0 ∈ {-3, -1, 1, 3}` and `¬ (0 < s0)`, `s0 < 0`!
          have hs0_ne : s0 ≠ 0 := by
            dsimp only [s0]; split_ifs <;> norm_num
          have hs0_neg : s0 < 0 := lt_of_le_of_ne (not_lt.mp hs) hs0_ne
          dsimp only [s0] at hs0_neg; linarith
      refine ⟨u, hun, hdot, ?_⟩
      -- Every triple `(a, b, c)` of `Fin 4 \ {i}` is a permutation of `(a₀, b₀, c₀)`!
      have hsign_swap : ∀ (x y : {j : Fin 4 // j ≠ i}), x ≠ y →
          (if 0 < det2 (u y) (u x) then (1 : ℝ) else -1) =
            -(if 0 < det2 (u x) (u y) then (1 : ℝ) else -1) := by
        intro x y hxy
        have hd := hdet_ne u hun hdot x y hxy
        rw [det2_anticomm]
        rcases lt_or_gt_of_ne hd with hlt | hgt
        · rw [if_pos (by linarith), if_neg (by linarith)]; norm_num
        · rw [if_neg (by linarith), if_pos hgt]
      have hsq_swap : ∀ a b c : Fin 4, a ≠ i → b ≠ i → c ≠ i → a ≠ b → a ≠ c → b ≠ c →
          (IsCCWTripleAt squareConfig i b a c ↔ ¬ IsCCWTripleAt squareConfig i a b c) := by
        intro a b c ha hb hc hab hac hbc
        have hχ := chirotope_isAltSign squareConfig_noThreeCollinear
        unfold IsCCWTripleAt
        rw [hχ.2.1 i a b ha.symm hb.symm hab,
            hχ.2.1 i c a hc.symm ha.symm hac.symm,
            hχ.2.1 i b c hb.symm hc.symm hbc]
        rcases hχ.1 i a b ha.symm hb.symm hab with h1 | h1 <;>
        rcases hχ.1 i b c hb.symm hc.symm hbc with h2 | h2 <;>
        rcases hχ.1 i c a hc.symm ha.symm hac.symm with h3 | h3 <;>
        simp [h1, h2, h3] <;> norm_num
      have hsq_rot : ∀ a b c : Fin 4, IsCCWTripleAt squareConfig i b c a ↔ IsCCWTripleAt squareConfig i a b c := by
        intro a b c; unfold IsCCWTripleAt; constructor <;> intro h <;> linarith
      have hmem3 : ∀ z : Fin 4, z ≠ i → z = a₀ ∨ z = b₀ ∨ z = c₀ := by
        intro z hzi; dsimp only [a₀, b₀, c₀]
        have h4 : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := fun x => by fin_cases x <;> simp
        rcases h4 i with rfl | rfl | rfl | rfl <;> rcases h4 z with rfl | rfl | rfl | rfl <;>
          first | exact absurd rfl hzi | (dsimp only [canon]; decide)
      intro a b c ha hb hc hab hac hbc
      have hcan_sq : IsCCWTripleAt squareConfig i a₀ b₀ c₀ :=
        hsq_ccw a₀ b₀ c₀ ha₀ hb₀ hc₀ (ne_of_lt hab₀) (ne_of_lt hac₀) (ne_of_lt hbc₀) hab₀ hbc₀
      have hswap_ab := hsign_swap ⟨a₀, ha₀⟩ ⟨b₀, hb₀⟩ (fun h => ne_of_lt hab₀ (congrArg Subtype.val h))
      have hswap_bc := hsign_swap ⟨b₀, hb₀⟩ ⟨c₀, hc₀⟩ (fun h => ne_of_lt hbc₀ (congrArg Subtype.val h))
      have hswap_ca := hsign_swap ⟨c₀, hc₀⟩ ⟨a₀, ha₀⟩ (fun h => (ne_of_lt hac₀).symm (congrArg Subtype.val h))
      have hodd_bac : ¬ IsCCWTripleAt squareConfig i b₀ a₀ c₀ :=
        mt (hsq_swap a₀ b₀ c₀ ha₀ hb₀ hc₀ (ne_of_lt hab₀) (ne_of_lt hac₀) (ne_of_lt hbc₀)).mp (not_not.mpr hcan_sq)
      have hodd_acb : ¬ IsCCWTripleAt squareConfig i a₀ c₀ b₀ := mt (hsq_rot b₀ a₀ c₀).mp hodd_bac
      have hodd_cba : ¬ IsCCWTripleAt squareConfig i c₀ b₀ a₀ := mt (hsq_rot a₀ c₀ b₀).mp hodd_acb
      rcases hmem3 a ha with rfl | rfl | rfl <;>
      rcases hmem3 b hb with hbm | hbm | hbm <;>
      rcases hmem3 c hc with hcm | hcm | hcm <;>
      subst_vars <;>
      first | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hbc | skip
      · exact iff_of_true hs_pos_canon hcan_sq
      · exact iff_of_false (by linarith [hs_pos_canon, hswap_ab, hswap_bc, hswap_ca]) hodd_acb
      · exact iff_of_false (by linarith [hs_pos_canon, hswap_ab, hswap_bc, hswap_ca]) hodd_bac
      · exact iff_of_true (by linarith) ((hsq_rot a₀ b₀ c₀).mpr hcan_sq)
      · exact iff_of_true (by linarith) ((hsq_rot b₀ c₀ a₀).mpr ((hsq_rot a₀ b₀ c₀).mpr hcan_sq))
      · exact iff_of_false (by linarith [hs_pos_canon, hswap_ab, hswap_bc, hswap_ca]) hodd_cba
    choose rays hrays using hex_ray
    refine ⟨witnessTablePi6, rays, witnessTablePi6_valid, witnessTablePi6_satisfiesT,
      fun i j => (hrays i).1 j, fun i j k hjk => (hrays i).2.1 j k hjk,
      fun q => ⟨(witnessTablePi6_hubs q).1, (witnessTablePi6_hubs q).2.1⟩,
      ⟨squareConfig, ?_, fun i a b c ha hb hc hab hac hbc => (hrays i).2.2 a b c ha hb hc hab hac hbc⟩,
      ?_⟩
    · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩ <;>
        norm_num [squareConfig, det2, sub2]
    · simp only [angleAt, witnessTablePi6, Fin.isValue, ne_eq, not_false_eq_true,
        Fin.reduceEq, Fin.reduceLT, and_self, ↓reduceDIte, Fin.val_zero, Fin.val_one, Fin.val_two,
        show ((3 : Fin 4) : ℕ) = 3 from rfl]
      intro h; linarith [Real.pi_pos]

/-! ### Semicircular Middle Comparison and Bipartite Spanning Trees (`C9`) -/

lemma lowerBoundM_lt_upperBoundM {P Q : ℝ}
    (hP0 : 0 < P) (hPpi : P < Real.pi) (hQ0 : 0 < Q) (hQpi : Q < Real.pi) :
    |P - Q| < min (P + Q) (2 * Real.pi - P - Q) := by
  rw [lt_min_iff]
  constructor
  · rcases le_total P Q with h | h
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  · rcases le_total P Q with h | h
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith

/-- Exact angle between two unit vectors `u_j, u_k` relative to a reference unit vector `u_v`
at angles `P, Q ∈ (0, π)`: equals `|P - Q|` when on the same side of `u_v`, and
`min(P + Q, 2π - P - Q)` when on opposite sides of `u_v`. -/
lemma arccos_dot_of_ref_ray {uv uj uk : ℝ × ℝ} {P Q : ℝ}
    (huv : normSq2 uv = 1) (huj : normSq2 uj = 1) (huk : normSq2 uk = 1)
    (hP0 : 0 < P) (hPpi : P < Real.pi) (hQ0 : 0 < Q) (hQpi : Q < Real.pi)
    (hdj : dot2 uv uj = Real.cos P) (hdk : dot2 uv uk = Real.cos Q) :
    (0 < det2 uv uj * det2 uv uk → Real.arccos (dot2 uj uk) = |P - Q|) ∧
    (det2 uv uj * det2 uv uk < 0 →
      Real.arccos (dot2 uj uk) = min (P + Q) (2 * Real.pi - P - Q)) := by
  obtain ⟨α, rfl⟩ := exists_uVec_of_normSq2_eq_one huv
  obtain ⟨β, rfl⟩ := exists_uVec_of_normSq2_eq_one huj
  obtain ⟨γ, rfl⟩ := exists_uVec_of_normSq2_eq_one huk
  rw [dot2_uVec] at hdj hdk
  have hsP : 0 < Real.sin P := Real.sin_pos_of_pos_of_lt_pi hP0 hPpi
  have hsQ : 0 < Real.sin Q := Real.sin_pos_of_pos_of_lt_pi hQ0 hQpi
  have hβ_cases : (uVec β = uVec (α + P) ∧ det2 (uVec α) (uVec β) = Real.sin P) ∨
      (uVec β = uVec (α - P) ∧ det2 (uVec α) (uVec β) = -Real.sin P) := by
    obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.mp hdj
    · left
      have heq : uVec β = uVec (α + P) := (uVec_eq_iff _ _).mpr ⟨k, by linear_combination hk⟩
      refine ⟨heq, ?_⟩
      rw [heq, det2_uVec]; ring_nf
    · right
      have heq : uVec β = uVec (α - P) :=
        (uVec_eq_iff _ _).mpr ⟨-k, by push_cast; linear_combination -hk⟩
      refine ⟨heq, ?_⟩
      rw [heq, det2_uVec]; have : α - P - α = -P := by ring
      rw [this, Real.sin_neg]
  have hγ_cases : (uVec γ = uVec (α + Q) ∧ det2 (uVec α) (uVec γ) = Real.sin Q) ∨
      (uVec γ = uVec (α - Q) ∧ det2 (uVec α) (uVec γ) = -Real.sin Q) := by
    obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.mp hdk
    · left
      have heq : uVec γ = uVec (α + Q) := (uVec_eq_iff _ _).mpr ⟨k, by linear_combination hk⟩
      refine ⟨heq, ?_⟩
      rw [heq, det2_uVec]; ring_nf
    · right
      have heq : uVec γ = uVec (α - Q) :=
        (uVec_eq_iff _ _).mpr ⟨-k, by push_cast; linear_combination -hk⟩
      refine ⟨heq, ?_⟩
      rw [heq, det2_uVec]; have : α - Q - α = -Q := by ring
      rw [this, Real.sin_neg]
  have hcos_abs : Real.arccos (Real.cos (P - Q)) = |P - Q| := by
    rw [← Real.cos_abs (P - Q)]
    exact Real.arccos_cos (abs_nonneg _) (by rw [abs_le]; constructor <;> linarith)
  have hcos_sum : Real.arccos (Real.cos (P + Q)) = min (P + Q) (2 * Real.pi - P - Q) := by
    rcases le_total (P + Q) Real.pi with hle | hge
    · rw [min_eq_left (by linarith)]
      exact Real.arccos_cos (by linarith) hle
    · rw [min_eq_right (by linarith)]
      have h1 : Real.cos (P + Q) = Real.cos (2 * Real.pi - P - Q) := by
        have : 2 * Real.pi - P - Q = 2 * Real.pi - (P + Q) := by ring
        rw [this, Real.cos_two_pi_sub]
      rw [h1]
      exact Real.arccos_cos (by linarith) (by linarith)
  constructor
  · intro hpos
    rcases hβ_cases with ⟨hβe, hβd⟩ | ⟨hβe, hβd⟩ <;>
    rcases hγ_cases with ⟨hγe, hγd⟩ | ⟨hγe, hγd⟩
    · rw [hβe, hγe, dot2_uVec]
      have : α + Q - (α + P) = -(P - Q) := by ring
      rw [this, Real.cos_neg]; exact hcos_abs
    · rw [hβd, hγd] at hpos; nlinarith
    · rw [hβd, hγd] at hpos; nlinarith
    · rw [hβe, hγe, dot2_uVec]
      have : α - Q - (α - P) = P - Q := by ring
      rw [this]; exact hcos_abs
  · intro hneg
    rcases hβ_cases with ⟨hβe, hβd⟩ | ⟨hβe, hβd⟩ <;>
    rcases hγ_cases with ⟨hγe, hγd⟩ | ⟨hγe, hγd⟩
    · rw [hβd, hγd] at hneg; nlinarith
    · rw [hβe, hγe, dot2_uVec]
      have : α - Q - (α + P) = -(P + Q) := by ring
      rw [this, Real.cos_neg]; exact hcos_sum
    · rw [hβe, hγe, dot2_uVec]
      have : α + Q - (α - P) = P + Q := by ring
      rw [this]; exact hcos_sum
    · rw [hβd, hγd] at hneg; nlinarith

/-- For any three pairwise distinct points `A, B, C ∈ ℝ²` (collinear or not), the three
unsigned angles `arccos(dot2(unit2, unit2))` sum to `π`. -/
lemma three_distinct_angles_sum_pi {A B C : ℝ × ℝ} (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) :
    Real.arccos (dot2 (unit2 (sub2 B A)) (unit2 (sub2 C A))) +
    Real.arccos (dot2 (unit2 (sub2 A B)) (unit2 (sub2 C B))) +
    Real.arccos (dot2 (unit2 (sub2 A C)) (unit2 (sub2 B C))) = Real.pi := by
  by_cases hdet : det2 (sub2 B A) (sub2 C A) ≠ 0
  · let p : Fin 3 → ℝ × ℝ := ![A, B, C]
    have hnc : NoThreeCollinear p := by
      intro i j k hij hik hjk
      have h3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x => by fin_cases x <;> simp
      rcases h3 i with rfl | rfl | rfl <;>
      rcases h3 j with rfl | rfl | rfl <;>
      rcases h3 k with rfl | rfl | rfl <;>
      first | exact absurd rfl hij | exact absurd rfl hik | exact absurd rfl hjk | skip
      · exact hdet
      · change det2 (sub2 C A) (sub2 B A) ≠ 0
        rw [det2_anticomm]; exact neg_ne_zero.mpr hdet
      · change det2 (sub2 A B) (sub2 C B) ≠ 0
        have : det2 (sub2 A B) (sub2 C B) = -det2 (sub2 B A) (sub2 C A) := by unfold det2 sub2; ring
        rw [this]; exact neg_ne_zero.mpr hdet
      · change det2 (sub2 C B) (sub2 A B) ≠ 0
        have : det2 (sub2 C B) (sub2 A B) = det2 (sub2 B A) (sub2 C A) := by unfold det2 sub2; ring
        rw [this]; exact hdet
      · change det2 (sub2 A C) (sub2 B C) ≠ 0
        have : det2 (sub2 A C) (sub2 B C) = det2 (sub2 B A) (sub2 C A) := by unfold det2 sub2; ring
        rw [this]; exact hdet
      · change det2 (sub2 B C) (sub2 A C) ≠ 0
        have : det2 (sub2 B C) (sub2 A C) = -det2 (sub2 B A) (sub2 C A) := by unfold det2 sub2; ring
        rw [this]; exact neg_ne_zero.mpr hdet
    have hT := realizedTable_satisfiesT hnc 0 1 2 (by decide) (by decide) (by decide)
    rw [angleAt_realizedTable p (by decide) (by decide) (by decide),
        angleAt_realizedTable p (by decide) (by decide) (by decide),
        angleAt_realizedTable p (by decide) (by decide) (by decide)] at hT
    simpa only [realizedAngle, p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, dot2_unit2] using hT
  · push_neg at hdet
    -- Collinear case: `B - A`, `C - A`, `C - B` are parallel nonzero vectors!
    have hBA_ne : sub2 B A ≠ (0, 0) := mt (sub2_eq_zero_iff B A).mp hAB.symm
    have hCA_ne : sub2 C A ≠ (0, 0) := mt (sub2_eq_zero_iff C A).mp hAC.symm
    have hCB_ne : sub2 C B ≠ (0, 0) := mt (sub2_eq_zero_iff C B).mp hBC.symm
    let u := unit2 (sub2 B A)
    have hu : normSq2 u = 1 := normSq2_unit2 hBA_ne
    let t := norm2 (sub2 B A)
    have ht : 0 < t := norm2_pos_of_ne_zero hBA_ne
    have hBA_eq : sub2 B A = (t * u.1, t * u.2) := by
      have ht_ne : norm2 (sub2 B A) ≠ 0 := ne_of_gt ht
      ext <;> dsimp only [t, u, unit2] <;> field_simp [ht_ne]
    let s := dot2 (sub2 C A) u
    have hCA_eq : sub2 C A = (s * u.1, s * u.2) := by
      have hdu : det2 (sub2 C A) u = 0 := by
        dsimp only [u, unit2, det2]
        have : (sub2 C A).1 * ((sub2 B A).2 / norm2 (sub2 B A)) -
            (sub2 C A).2 * ((sub2 B A).1 / norm2 (sub2 B A)) =
            -det2 (sub2 B A) (sub2 C A) / norm2 (sub2 B A) := by unfold det2; ring
        rw [this, hdet, neg_zero, zero_div]
      ext
      · dsimp only [s, dot2]; unfold normSq2 at hu; unfold det2 at hdu
        linear_combination -(sub2 C A).1 * hu + u.2 * hdu
      · dsimp only [s, dot2]; unfold normSq2 at hu; unfold det2 at hdu
        linear_combination -(sub2 C A).2 * hu - u.1 * hdu
    have hs_ne0 : s ≠ 0 := by
      intro h0; apply hCA_ne; rw [hCA_eq, h0]; simp
    have hs_net : s ≠ t := by
      intro hst; apply hCB_ne
      have : sub2 C B = (sub2 C A - sub2 B A) := by ext <;> simp [sub2]
      rw [this, hCA_eq, hBA_eq, hst]; simp; rfl
    have hunit_scale : ∀ c : ℝ, c ≠ 0 →
        unit2 (c * u.1, c * u.2) = if 0 < c then u else (-u.1, -u.2) := by
      intro c hc
      have hnorm : norm2 (c * u.1, c * u.2) = |c| := by
        unfold norm2 normSq2
        have : (c * u.1) ^ 2 + (c * u.2) ^ 2 = c ^ 2 * (u.1 ^ 2 + u.2 ^ 2) := by ring
        rw [this, show u.1 ^ 2 + u.2 ^ 2 = 1 from hu, mul_one, Real.sqrt_sq_eq_abs]
      split_ifs with hpos
      · ext <;> simp only [unit2, hnorm, abs_of_pos hpos] <;> field_simp [ne_of_gt hpos]
      · have hneg : c < 0 := lt_of_le_of_ne (not_lt.mp hpos) hc
        ext <;> simp only [unit2, hnorm, abs_of_neg hneg] <;> field_simp [ne_of_lt hneg]
    have hAB_eq : sub2 A B = ((-t) * u.1, (-t) * u.2) := by
      have : sub2 A B = (-(sub2 B A).1, -(sub2 B A).2) := sub2_neg A B
      rw [this, hBA_eq]; ext <;> ring
    have hCB_eq : sub2 C B = ((s - t) * u.1, (s - t) * u.2) := by
      have : sub2 C B = ((sub2 C A).1 - (sub2 B A).1, (sub2 C A).2 - (sub2 B A).2) := by
        ext <;> simp [sub2]
      rw [this, hCA_eq, hBA_eq]; ext <;> ring
    have hAC_eq : sub2 A C = ((-s) * u.1, (-s) * u.2) := by
      have : sub2 A C = (-(sub2 C A).1, -(sub2 C A).2) := sub2_neg A C
      rw [this, hCA_eq]; ext <;> ring
    have hBC_eq : sub2 B C = ((t - s) * u.1, (t - s) * u.2) := by
      have : sub2 B C = (-(sub2 C B).1, -(sub2 C B).2) := sub2_neg B C
      rw [this, hCB_eq]; ext <;> ring
    have hdot_same : dot2 u u = 1 := by unfold dot2; unfold normSq2 at hu; linarith
    have hdot_opp : dot2 u (-u.1, -u.2) = -1 := by unfold dot2; unfold normSq2 at hu; linarith
    have hdot_opp' : dot2 (-u.1, -u.2) u = -1 := by rw [dot2_comm]; exact hdot_opp
    have hdot_neg : dot2 (-u.1, -u.2) (-u.1, -u.2) = 1 := by unfold dot2; unfold normSq2 at hu; linarith
    rw [hBA_eq, hCA_eq, hAB_eq, hCB_eq, hAC_eq, hBC_eq,
        hunit_scale t (ne_of_gt ht), hunit_scale s hs_ne0,
        hunit_scale (-t) (by linarith), hunit_scale (s - t) (sub_ne_zero.mpr hs_net),
        hunit_scale (-s) (neg_ne_zero.mpr hs_ne0), hunit_scale (t - s) (sub_ne_zero.mpr hs_net.symm)]
    rcases lt_or_gt_of_ne hs_ne0 with hs0 | hs0
    · simp only [ht, not_lt.mpr (le_of_lt hs0), show ¬ (0 < -t) by linarith,
        show ¬ (0 < s - t) by linarith, show 0 < -s by linarith, show 0 < t - s by linarith,
        ↓reduceIte, hdot_opp, hdot_neg, hdot_same, Real.arccos_neg_one, Real.arccos_one]
      ring
    · rcases lt_or_gt_of_ne hs_net with hst | hts
      · simp only [ht, hs0, show ¬ (0 < -t) by linarith, show ¬ (0 < s - t) by linarith,
          show ¬ (0 < -s) by linarith, show 0 < t - s by linarith,
          ↓reduceIte, hdot_same, hdot_neg, hdot_opp', Real.arccos_one, Real.arccos_neg_one]
        ring
      · simp only [ht, hs0, show ¬ (0 < -t) by linarith, show 0 < s - t by linarith,
          show ¬ (0 < -s) by linarith, show ¬ (0 < t - s) by linarith,
          ↓reduceIte, hdot_same, hdot_opp', hdot_neg, Real.arccos_one, Real.arccos_neg_one]
        ring

/-- Star reconstruction from pivot `v`, a unit fan `u` at `v`, and the `(N - 2).choose 2`
pivot-star sine tests `F(v; s, i, j) = 0`. -/
lemma star_reconstruct_from_pivot {N : ℕ} {θ : AngleData N} {v s : Fin N} (hsv : s ≠ v)
    (hθ : IsValidAngleData θ) (hT : SatisfiesT θ)
    {u : {i : Fin N // i ≠ v} → ℝ × ℝ}
    (hun : ∀ i, normSq2 (u i) = 1)
    (hdot : ∀ i j, i ≠ j → dot2 (u i) (u j) = Real.cos (angleAt θ v i.1 j.1))
    (hstar : ∀ i j : Fin N, i ≠ v → j ≠ v → i ≠ s → j ≠ s → i < j →
      sineLogF θ v s i j = 0) :
    ∃ (q : Fin N → ℝ × ℝ) (r : {i : Fin N // i ≠ v} → ℝ),
      q v = (0, 0) ∧
      (∀ i : {i : Fin N // i ≠ v}, 0 < r i ∧ q i.1 = (r i * (u i).1, r i * (u i).2)) ∧
      (∀ i j : Fin N, i ≠ v → j ≠ v → i ≠ j →
        det2 (sub2 (q i) (q v)) (sub2 (q j) (q v)) ≠ 0 ∧
        realizedAngle q v i j = angleAt θ v i j ∧
        realizedAngle q i v j = angleAt θ i v j ∧
        realizedAngle q j v i = angleAt θ j v i) := by
  let logR : {i : Fin N // i ≠ v} → ℝ := fun i =>
    if i.1 = s then 0 else sineLogY θ v s i.1
  let r : {i : Fin N // i ≠ v} → ℝ := fun i => Real.exp (logR i)
  let q : Fin N → ℝ × ℝ := fun i =>
    if hi : i = v then (0, 0) else (r ⟨i, hi⟩ * (u ⟨i, hi⟩).1, r ⟨i, hi⟩ * (u ⟨i, hi⟩).2)
  have hlog_diff : ∀ (i j : {x : Fin N // x ≠ v}), i ≠ j →
      logR j - logR i = sineLogY θ v i.1 j.1 := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    have hij' : i ≠ j := fun h => hij (Subtype.ext h)
    dsimp only [logR]
    by_cases his : i = s
    · subst i
      rw [if_pos rfl, if_neg hij'.symm, sub_zero]
    · by_cases hjs : j = s
      · subst j
        rw [if_pos rfl, if_neg his, zero_sub, sineLogY_antisymm]; ring
      · rw [if_neg hjs, if_neg his]
        rcases lt_or_gt_of_ne hij' with hlt | hgt
        · have hF := hstar i j hi hj his hjs hlt
          unfold sineLogF at hF
          rw [sineLogY_antisymm θ v s j] at hF
          linarith
        · have hF := hstar j i hj hi hjs his hgt
          unfold sineLogF at hF
          rw [sineLogY_antisymm θ v s i, sineLogY_antisymm θ v i j] at hF
          linarith
  refine ⟨q, r, dif_pos rfl, fun i => ⟨Real.exp_pos _, dif_neg i.2⟩, ?_⟩
  intro i j hiv hjv hij
  have hdiff := hlog_diff ⟨i, hiv⟩ ⟨j, hjv⟩ (fun h => hij (congrArg Subtype.val h))
  have hrat : r ⟨i, hiv⟩ * Real.sin (angleAt θ i v j) = r ⟨j, hjv⟩ * Real.sin (angleAt θ j v i) := by
    have hsi := hθ.sin_pos hiv hij hjv.symm
    have hsj := hθ.sin_pos hjv hij.symm hiv.symm
    have hexp := congrArg Real.exp hdiff
    dsimp only [r]
    rw [Real.exp_sub, sineLogY, Real.exp_sub, Real.exp_log hsi, Real.exp_log hsj] at hexp
    have hpos_i : Real.exp (logR ⟨i, hiv⟩) ≠ 0 := ne_of_gt (Real.exp_pos _)
    have h1 := (div_eq_div_iff hpos_i (ne_of_gt hsj)).mp hexp
    linarith
  have hsum : angleAt θ v i j + angleAt θ i v j + angleAt θ j v i = Real.pi := hT v i j hiv.symm hjv.symm hij
  have hsas := sas_triangle_angles
    (hθ.pos hiv.symm hjv.symm hij) (hθ.pos hiv hij hjv.symm) (hθ.pos hjv hij.symm hiv.symm) hsum
    (hun ⟨i, hiv⟩) (hun ⟨j, hjv⟩)
    (hdot ⟨i, hiv⟩ ⟨j, hjv⟩ (fun h => hij (congrArg Subtype.val h)))
    (Real.exp_pos _) (Real.exp_pos _) hrat
  have hqv : q v = (0, 0) := dif_pos rfl
  have hqi : q i = (r ⟨i, hiv⟩ * (u ⟨i, hiv⟩).1, r ⟨i, hiv⟩ * (u ⟨i, hiv⟩).2) := dif_neg hiv
  have hqj : q j = (r ⟨j, hjv⟩ * (u ⟨j, hjv⟩).1, r ⟨j, hjv⟩ * (u ⟨j, hjv⟩).2) := dif_neg hjv
  have hsub_i : sub2 (q i) (q v) = (r ⟨i, hiv⟩ * (u ⟨i, hiv⟩).1, r ⟨i, hiv⟩ * (u ⟨i, hiv⟩).2) := by
    rw [hqi, hqv]; ext <;> simp [sub2]
  have hsub_j : sub2 (q j) (q v) = (r ⟨j, hjv⟩ * (u ⟨j, hjv⟩).1, r ⟨j, hjv⟩ * (u ⟨j, hjv⟩).2) := by
    rw [hqj, hqv]; ext <;> simp [sub2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hsub_i, hsub_j]; exact hsas.1
  · unfold realizedAngle
    rw [hsub_i, hsub_j]
    have hn1 : norm2 (r ⟨i, hiv⟩ * (u ⟨i, hiv⟩).1, r ⟨i, hiv⟩ * (u ⟨i, hiv⟩).2) = r ⟨i, hiv⟩ := by
      unfold norm2 normSq2
      have : (r ⟨i, hiv⟩ * (u ⟨i, hiv⟩).1) ^ 2 + (r ⟨i, hiv⟩ * (u ⟨i, hiv⟩).2) ^ 2 =
          r ⟨i, hiv⟩ ^ 2 * normSq2 (u ⟨i, hiv⟩) := by unfold normSq2; ring
      rw [this, hun ⟨i, hiv⟩, mul_one, Real.sqrt_sq (le_of_lt (Real.exp_pos _))]
    have hn2 : norm2 (r ⟨j, hjv⟩ * (u ⟨j, hjv⟩).1, r ⟨j, hjv⟩ * (u ⟨j, hjv⟩).2) = r ⟨j, hjv⟩ := by
      unfold norm2 normSq2
      have : (r ⟨j, hjv⟩ * (u ⟨j, hjv⟩).1) ^ 2 + (r ⟨j, hjv⟩ * (u ⟨j, hjv⟩).2) ^ 2 =
          r ⟨j, hjv⟩ ^ 2 * normSq2 (u ⟨j, hjv⟩) := by unfold normSq2; ring
      rw [this, hun ⟨j, hjv⟩, mul_one, Real.sqrt_sq (le_of_lt (Real.exp_pos _))]
    have hd : dot2 (r ⟨i, hiv⟩ * (u ⟨i, hiv⟩).1, r ⟨i, hiv⟩ * (u ⟨i, hiv⟩).2)
        (r ⟨j, hjv⟩ * (u ⟨j, hjv⟩).1, r ⟨j, hjv⟩ * (u ⟨j, hjv⟩).2) =
        r ⟨i, hiv⟩ * r ⟨j, hjv⟩ * dot2 (u ⟨i, hiv⟩) (u ⟨j, hjv⟩) := by unfold dot2; ring
    rw [hn1, hn2, hd, hdot ⟨i, hiv⟩ ⟨j, hjv⟩ (fun h => hij (congrArg Subtype.val h))]
    have hdiv : r ⟨i, hiv⟩ * r ⟨j, hjv⟩ * Real.cos (angleAt θ v i j) / (r ⟨i, hiv⟩ * r ⟨j, hjv⟩) =
        Real.cos (angleAt θ v i j) := by
      dsimp only [r]
      field_simp [ne_of_gt (Real.exp_pos (logR ⟨i, hiv⟩)), ne_of_gt (Real.exp_pos (logR ⟨j, hjv⟩))]
    rw [hdiv]
    exact Real.arccos_cos (le_of_lt (hθ.pos hiv.symm hjv.symm hij))
      (le_of_lt (hθ.lt_pi hiv.symm hjv.symm hij))
  · unfold realizedAngle
    rw [hqv, hqi, hqj, hsas.2.2.1]
    exact Real.arccos_cos (le_of_lt (hθ.pos hiv hij hjv.symm)) (le_of_lt (hθ.lt_pi hiv hij hjv.symm))
  · unfold realizedAngle
    rw [hqv, hqi, hqj, hsas.2.2.2]
    exact Real.arccos_cos (le_of_lt (hθ.pos hjv hij.symm hiv.symm)) (le_of_lt (hθ.lt_pi hjv hij.symm hiv.symm))

private lemma theorem4_part2_semicircle_M {N : ℕ} (hN : 3 ≤ N)
    (θ : AngleData N) (v : Fin N) (ord : Fin (N - 1) ≃ {i : Fin N // i ≠ v})
    (hSFA : SingleFanAssumptions v θ) (hSFO : IsSemicircleFanOrder θ v ord)
    (s : Fin N) (hsv : s ≠ v) :
    IsRealizable θ ↔
      (∀ i j : Fin N, i ≠ v → j ≠ v → i ≠ s → j ≠ s → i < j →
        sineLogF θ v s i j = 0) ∧
      (∀ a b c : Fin (N - 1), a < b → b < c →
        SatisfiesM θ v (ord a).1 (ord b).1 (ord c).1) := by
  rcases hSFA with ⟨hθ, hT, _⟩
  rcases hSFO with ⟨u, hun, hdot, hsemi⟩
  -- Helper: for any star configuration `q` with `q v = (0,0)` and `q i = r i • u i` (`r i > 0`)
  -- realizing all angles involving `v`, compute the three constructed angles of `(ord a, ord b, ord c)`!
  have hstar_angles :
      ∀ (q : Fin N → ℝ × ℝ) (r : {i : Fin N // i ≠ v} → ℝ),
        q v = (0, 0) →
        (∀ i, 0 < r i ∧ q i.1 = (r i * (u i).1, r i * (u i).2)) →
        (∀ i j : Fin N, i ≠ v → j ≠ v → i ≠ j →
          realizedAngle q i v j = angleAt θ i v j) →
        ∀ (a b c : Fin (N - 1)), a < b → b < c →
          let ia := (ord a).1; let ib := (ord b).1; let ic := (ord c).1
          q ia ≠ q ib ∧ q ia ≠ q ic ∧ q ib ≠ q ic ∧
          Real.arccos (dot2 (unit2 (sub2 (q ib) (q ia))) (unit2 (sub2 (q ic) (q ia)))) =
            lowerBoundM θ v ia ib ic ∧
          Real.arccos (dot2 (unit2 (sub2 (q ia) (q ic))) (unit2 (sub2 (q ib) (q ic)))) =
            lowerBoundM θ v ic ia ib ∧
          Real.arccos (dot2 (unit2 (sub2 (q ia) (q ib))) (unit2 (sub2 (q ic) (q ib)))) =
            upperBoundM θ v ib ia ic := by
    intro q r hqv hqr hqang a b c hab hbc
    set ia := (ord a).1; set ib := (ord b).1; set ic := (ord c).1
    have hac : a < c := lt_trans hab hbc
    have hiav : ia ≠ v := (ord a).2
    have hibv : ib ≠ v := (ord b).2
    have hicv : ic ≠ v := (ord c).2
    have hiab : ia ≠ ib := fun h => ne_of_lt hab (ord.injective (Subtype.ext h))
    have hiac : ia ≠ ic := fun h => ne_of_lt hac (ord.injective (Subtype.ext h))
    have hibc : ib ≠ ic := fun h => ne_of_lt hbc (ord.injective (Subtype.ext h))
    have hdet_ab : 0 < det2 (q ia) (q ib) := by
      rw [(hqr (ord a)).2, (hqr (ord b)).2]
      have : det2 (r (ord a) * (u (ord a)).1, r (ord a) * (u (ord a)).2)
          (r (ord b) * (u (ord b)).1, r (ord b) * (u (ord b)).2) =
          r (ord a) * r (ord b) * det2 (u (ord a)) (u (ord b)) := by unfold det2; ring
      rw [this]; exact mul_pos (mul_pos (hqr _).1 (hqr _).1) (hsemi a b hab)
    have hdet_ac : 0 < det2 (q ia) (q ic) := by
      rw [(hqr (ord a)).2, (hqr (ord c)).2]
      have : det2 (r (ord a) * (u (ord a)).1, r (ord a) * (u (ord a)).2)
          (r (ord c) * (u (ord c)).1, r (ord c) * (u (ord c)).2) =
          r (ord a) * r (ord c) * det2 (u (ord a)) (u (ord c)) := by unfold det2; ring
      rw [this]; exact mul_pos (mul_pos (hqr _).1 (hqr _).1) (hsemi a c hac)
    have hdet_bc : 0 < det2 (q ib) (q ic) := by
      rw [(hqr (ord b)).2, (hqr (ord c)).2]
      have : det2 (r (ord b) * (u (ord b)).1, r (ord b) * (u (ord b)).2)
          (r (ord c) * (u (ord c)).1, r (ord c) * (u (ord c)).2) =
          r (ord b) * r (ord c) * det2 (u (ord b)) (u (ord c)) := by unfold det2; ring
      rw [this]; exact mul_pos (mul_pos (hqr _).1 (hqr _).1) (hsemi b c hbc)
    have hqab : q ia ≠ q ib := fun h => by rw [h, det2_self] at hdet_ab; exact lt_irrefl 0 hdet_ab
    have hqac : q ia ≠ q ic := fun h => by rw [h, det2_self] at hdet_ac; exact lt_irrefl 0 hdet_ac
    have hqbc : q ib ≠ q ic := fun h => by rw [h, det2_self] at hdet_bc; exact lt_irrefl 0 hdet_bc
    have hqav : q ia ≠ q v := fun h => by rw [h, hqv] at hdet_ab; simp [det2] at hdet_ab
    have hqbv : q ib ≠ q v := fun h => by rw [h, hqv] at hdet_bc; simp [det2] at hdet_bc
    have hqcv : q ic ≠ q v := fun h => by rw [h, hqv] at hdet_ac; simp [det2] at hdet_ac
    have hdot_v : ∀ (i j : Fin N), i ≠ v → j ≠ v → i ≠ j → q i ≠ q v → q j ≠ q i →
        dot2 (unit2 (sub2 (q v) (q i))) (unit2 (sub2 (q j) (q i))) =
          Real.cos (angleAt θ i v j) := by
      intro i j hiv hjv hij hqiv hqji
      have h1 := hqang i j hiv hjv hij
      unfold realizedAngle at h1
      rw [← dot2_unit2] at h1
      rw [← h1, Real.cos_arccos]
      · have hlag := lagrange_identity_2d (unit2 (sub2 (q v) (q i))) (unit2 (sub2 (q j) (q i)))
        rw [normSq2_unit2 (mt (sub2_eq_zero_iff _ _).mp hqiv.symm),
            normSq2_unit2 (mt (sub2_eq_zero_iff _ _).mp hqji)] at hlag
        nlinarith [sq_nonneg (det2 (unit2 (sub2 (q v) (q i))) (unit2 (sub2 (q j) (q i))))]
      · have hlag := lagrange_identity_2d (unit2 (sub2 (q v) (q i))) (unit2 (sub2 (q j) (q i)))
        rw [normSq2_unit2 (mt (sub2_eq_zero_iff _ _).mp hqiv.symm),
            normSq2_unit2 (mt (sub2_eq_zero_iff _ _).mp hqji)] at hlag
        nlinarith [sq_nonneg (det2 (unit2 (sub2 (q v) (q i))) (unit2 (sub2 (q j) (q i))))]
    have hdet_v_sign : ∀ (i j : Fin N), q i ≠ q v → q j ≠ q i →
        det2 (unit2 (sub2 (q v) (q i))) (unit2 (sub2 (q j) (q i))) =
          -det2 (q i) (q j) / (norm2 (sub2 (q v) (q i)) * norm2 (sub2 (q j) (q i))) := by
      intro i j _ _
      rw [det2_unit2, hqv]
      congr 1; unfold det2 sub2; ring
    refine ⟨hqab, hqac, hqbc, ?_, ?_, ?_⟩
    · -- At `ia`: both `ib` and `ic` have negative `det2` with `q v - q ia` ⇒ same side ⇒ `lowerBoundM`!
      have hres := arccos_dot_of_ref_ray
        (normSq2_unit2 (mt (sub2_eq_zero_iff _ _).mp hqav.symm))
        (normSq2_unit2 (mt (sub2_eq_zero_iff _ _).mp hqab.symm))
        (normSq2_unit2 (mt (sub2_eq_zero_iff _ _).mp hqac.symm))
        (hθ.pos hiav hiab hibv.symm) (hθ.lt_pi hiav hiab hibv.symm)
        (hθ.pos hiav hiac hicv.symm) (hθ.lt_pi hiav hiac hicv.symm)
        (hdot_v ia ib hiav hibv hiab hqav hqab.symm)
        (hdot_v ia ic hiav hicv hiac hqav hqac.symm)
      refine hres.1 ?_
      rw [hdet_v_sign ia ib hqav hqab.symm, hdet_v_sign ia ic hqav hqac.symm]
      have hn1 : 0 < norm2 (sub2 (q v) (q ia)) * norm2 (sub2 (q ib) (q ia)) :=
        mul_pos (norm2_pos_of_ne_zero (mt (sub2_eq_zero_iff _ _).mp hqav.symm))
                (norm2_pos_of_ne_zero (mt (sub2_eq_zero_iff _ _).mp hqab.symm))
      have hn2 : 0 < norm2 (sub2 (q v) (q ia)) * norm2 (sub2 (q ic) (q ia)) :=
        mul_pos (norm2_pos_of_ne_zero (mt (sub2_eq_zero_iff _ _).mp hqav.symm))
                (norm2_pos_of_ne_zero (mt (sub2_eq_zero_iff _ _).mp hqac.symm))
      exact mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos (by linarith) hn1)
                                  (div_neg_of_neg_of_pos (by linarith) hn2)
    · -- At `ic`: both `ia` and `ib` have positive `det2` with `q v - q ic` ⇒ same side ⇒ `lowerBoundM`!
      have hres := arccos_dot_of_ref_ray
        (normSq2_unit2 (mt (sub2_eq_zero_iff _ _).mp hqcv.symm))
        (normSq2_unit2 (mt (sub2_eq_zero_iff _ _).mp hqac))
        (normSq2_unit2 (mt (sub2_eq_zero_iff _ _).mp hqbc))
        (hθ.pos hicv hiac.symm hiav.symm) (hθ.lt_pi hicv hiac.symm hiav.symm)
        (hθ.pos hicv hibc.symm hibv.symm) (hθ.lt_pi hicv hibc.symm hibv.symm)
        (hdot_v ic ia hicv hiav hiac.symm hqcv hqac)
        (hdot_v ic ib hicv hibv hibc.symm hqcv hqbc)
      refine hres.1 ?_
      rw [hdet_v_sign ic ia hqcv hqac, hdet_v_sign ic ib hqcv hqbc,
          det2_anticomm (q ic) (q ia), det2_anticomm (q ic) (q ib), neg_neg, neg_neg]
      have hn1 : 0 < norm2 (sub2 (q v) (q ic)) * norm2 (sub2 (q ia) (q ic)) :=
        mul_pos (norm2_pos_of_ne_zero (mt (sub2_eq_zero_iff _ _).mp hqcv.symm))
                (norm2_pos_of_ne_zero (mt (sub2_eq_zero_iff _ _).mp hqac))
      have hn2 : 0 < norm2 (sub2 (q v) (q ic)) * norm2 (sub2 (q ib) (q ic)) :=
        mul_pos (norm2_pos_of_ne_zero (mt (sub2_eq_zero_iff _ _).mp hqcv.symm))
                (norm2_pos_of_ne_zero (mt (sub2_eq_zero_iff _ _).mp hqbc))
      exact mul_pos (div_pos hdet_ac hn1) (div_pos hdet_bc hn2)
    · -- At `ib`: `ia` has positive `det2` and `ic` has negative `det2` ⇒ opposite sides ⇒ `upperBoundM`!
      have hres := arccos_dot_of_ref_ray
        (normSq2_unit2 (mt (sub2_eq_zero_iff _ _).mp hqbv.symm))
        (normSq2_unit2 (mt (sub2_eq_zero_iff _ _).mp hqab))
        (normSq2_unit2 (mt (sub2_eq_zero_iff _ _).mp hqbc.symm))
        (hθ.pos hibv hiab.symm hiav.symm) (hθ.lt_pi hibv hiab.symm hiav.symm)
        (hθ.pos hibv hibc hicv.symm) (hθ.lt_pi hibv hibc hicv.symm)
        (hdot_v ib ia hibv hiav hiab.symm hqbv hqab)
        (hdot_v ib ic hibv hicv hibc hqbv hqbc.symm)
      refine hres.2 ?_
      rw [hdet_v_sign ib ia hqbv hqab, hdet_v_sign ib ic hqbv hqbc.symm,
          det2_anticomm (q ib) (q ia), neg_neg]
      have hn1 : 0 < norm2 (sub2 (q v) (q ib)) * norm2 (sub2 (q ia) (q ib)) :=
        mul_pos (norm2_pos_of_ne_zero (mt (sub2_eq_zero_iff _ _).mp hqbv.symm))
                (norm2_pos_of_ne_zero (mt (sub2_eq_zero_iff _ _).mp hqab))
      have hn2 : 0 < norm2 (sub2 (q v) (q ib)) * norm2 (sub2 (q ic) (q ib)) :=
        mul_pos (norm2_pos_of_ne_zero (mt (sub2_eq_zero_iff _ _).mp hqbv.symm))
                (norm2_pos_of_ne_zero (mt (sub2_eq_zero_iff _ _).mp hqbc.symm))
      exact mul_neg_of_pos_of_neg (div_pos hdet_ab hn1) (div_neg_of_neg_of_pos (by linarith) hn2)
  have hdn : ∀ x : ℝ × ℝ, dot2 x x = normSq2 x := fun x => by unfold dot2 normSq2; ring
  constructor
  · rintro ⟨p, hpnc, hptab⟩
    have hstar : ∀ i j : Fin N, i ≠ v → j ≠ v → i ≠ s → j ≠ s → i < j →
        sineLogF θ v s i j = 0 := by
      intro i j hiv hjv his hjs hij
      rw [← hptab]
      exact realizedTable_sineLogF_eq_zero hpnc hsv.symm hiv.symm hjv.symm his.symm hjs.symm (ne_of_lt hij)
    refine ⟨hstar, ?_⟩
    let up : {i : Fin N // i ≠ v} → ℝ × ℝ := fun i => unit2 (sub2 (p i.1) (p v))
    have hne_p : ∀ i : {i : Fin N // i ≠ v}, sub2 (p i.1) (p v) ≠ (0, 0) := by
      intro i
      have h3 : ∃ k : Fin N, k ≠ v ∧ k ≠ i.1 := by
        have hcard : 1 ≤ ((Finset.univ.erase v).erase i.1).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩),
              Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
          omega
        obtain ⟨k, hk⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hcard)
        exact ⟨k, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1, (Finset.mem_erase.mp hk).1⟩
      obtain ⟨k, hkv, hki⟩ := h3
      exact ne_zero_of_det2_ne_zero_left (hpnc v i.1 k i.2.symm hkv.symm hki.symm)
    have hdot_eq : ∀ i j : {i : Fin N // i ≠ v}, dot2 (up i) (up j) = dot2 (u i) (u j) := by
      intro i j
      by_cases hij : i = j
      · subst i
        rw [hdn, hdn, normSq2_unit2 (hne_p j), hun j]
      · rw [hdot i j hij, dot2_unit2, ← cos_realizedAngle (hpnc v i.1 j.1 i.2.symm j.2.symm (fun h => hij (Subtype.ext h))),
            ← angleAt_realizedTable p i.2.symm j.2.symm (fun h => hij (Subtype.ext h)), hptab]
    have hi01 : 0 < N - 1 ∧ 1 < N - 1 := by omega
    let i₀ := ord ⟨0, hi01.1⟩
    let i₁ := ord ⟨1, hi01.2⟩
    have hdet_p : det2 (up i₀) (up i₁) ≠ 0 := by
      rw [det2_unit2]
      have hd := hpnc v i₀.1 i₁.1 i₀.2.symm i₁.2.symm (fun h => by
        have := ord.injective (Subtype.ext h); simp at this)
      exact div_ne_zero hd (mul_ne_zero (ne_of_gt (norm2_pos_of_ne_zero (hne_p i₀)))
        (ne_of_gt (norm2_pos_of_ne_zero (hne_p i₁))))
    obtain ⟨Q, hQdot, hQu⟩ := fan_rigidity (i₀ := i₀) (i₁ := i₁) hdet_p hdot_eq
    let q : Fin N → ℝ × ℝ := fun i => Q (sub2 (p i) (p v))
    let r : {i : Fin N // i ≠ v} → ℝ := fun i => norm2 (sub2 (p i.1) (p v))
    have hqv : q v = (0, 0) := by
      have : sub2 (p v) (p v) = (0, 0) := by simp [sub2]
      change Q (sub2 (p v) (p v)) = (0, 0); rw [this]; exact map_zero Q
    have hqr : ∀ i : {i : Fin N // i ≠ v}, 0 < r i ∧ q i.1 = (r i * (u i).1, r i * (u i).2) := by
      intro i
      refine ⟨norm2_pos_of_ne_zero (hne_p i), ?_⟩
      have hlin : sub2 (p i.1) (p v) = r i • up i := by
        ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, r, up, unit2] <;>
          field_simp [ne_of_gt (norm2_pos_of_ne_zero (hne_p i))]
      change Q (sub2 (p i.1) (p v)) = _
      rw [hlin, map_smul, hQu i]; rfl
    have hq_realAngle : ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k →
        realizedAngle q i j k = angleAt θ i j k := by
      intro i j k hij hik hjk
      have hsub : ∀ x y : Fin N, sub2 (q x) (q y) = Q (sub2 (p x) (p y)) := by
        intro x y
        have h1 : sub2 (q x) (q y) = q x - q y := rfl
        have h2 : sub2 (p x) (p y) = sub2 (p x) (p v) - sub2 (p y) (p v) := by
          ext <;> simp [sub2]
        rw [h1, h2, map_sub]
      have hnormQ : ∀ w : ℝ × ℝ, norm2 (Q w) = norm2 w := fun w => by
        unfold norm2; congr 1; rw [← hdn, ← hdn]; exact hQdot w w
      unfold realizedAngle
      rw [hsub j i, hsub k i, hQdot, hnormQ, hnormQ]
      exact (angleAt_realizedTable p hij hik hjk).symm.trans (by rw [hptab])
    intro a b c hab hbc
    obtain ⟨hqab, hqac, hqbc, hLa, hLc, hUb⟩ := hstar_angles q r hqv hqr
      (fun i j hiv hjv hij => hq_realAngle i v j hiv hij hjv.symm) a b c hab hbc
    set ia := (ord a).1; set ib := (ord b).1; set ic := (ord c).1
    have hac : a < c := lt_trans hab hbc
    have hiab : ia ≠ ib := fun h => ne_of_lt hab (ord.injective (Subtype.ext h))
    have hiac : ia ≠ ic := fun h => ne_of_lt hac (ord.injective (Subtype.ext h))
    have hibc : ib ≠ ic := fun h => ne_of_lt hbc (ord.injective (Subtype.ext h))
    have ha_eq : angleAt θ ia ib ic = lowerBoundM θ v ia ib ic := by
      rw [← hq_realAngle ia ib ic hiab hiac hibc, realizedAngle, ← dot2_unit2]; exact hLa
    have hc_eq : angleAt θ ic ia ib = lowerBoundM θ v ic ia ib := by
      rw [← hq_realAngle ic ia ib hiac.symm hibc.symm hiab, realizedAngle, ← dot2_unit2]; exact hLc
    have hb_eq : angleAt θ ib ia ic = upperBoundM θ v ib ia ic := by
      rw [← hq_realAngle ib ia ic hiab.symm hibc hiac, realizedAngle, ← dot2_unit2]; exact hUb
    exact ⟨le_of_eq ha_eq.symm, le_of_eq hc_eq.symm, le_of_eq hb_eq.symm⟩
  · rintro ⟨hstar, hM⟩
    obtain ⟨q, r, hqv, hqr, hq_star⟩ := star_reconstruct_from_pivot hsv hθ hT hun hdot hstar
    have hoff_tri : ∀ a b c : Fin (N - 1), a < b → b < c →
        let ia := (ord a).1; let ib := (ord b).1; let ic := (ord c).1
        det2 (sub2 (q ib) (q ia)) (sub2 (q ic) (q ia)) ≠ 0 ∧
        realizedAngle q ia ib ic = angleAt θ ia ib ic ∧
        realizedAngle q ib ia ic = angleAt θ ib ia ic ∧
        realizedAngle q ic ia ib = angleAt θ ic ia ib := by
      intro a b c hab hbc
      set ia := (ord a).1; set ib := (ord b).1; set ic := (ord c).1
      have hac : a < c := lt_trans hab hbc
      have hiab : ia ≠ ib := fun h => ne_of_lt hab (ord.injective (Subtype.ext h))
      have hiac : ia ≠ ic := fun h => ne_of_lt hac (ord.injective (Subtype.ext h))
      have hibc : ib ≠ ic := fun h => ne_of_lt hbc (ord.injective (Subtype.ext h))
      obtain ⟨hqab, hqac, hqbc, hLa, hLc, hUb⟩ := hstar_angles q r hqv hqr
        (fun i j hiv hjv hij => (hq_star i j hiv hjv hij).2.2.1) a b c hab hbc
      have hsum_q := three_distinct_angles_sum_pi hqab hqac hqbc
      rw [hLa, hUb, hLc] at hsum_q
      have hsum_θ := hT ia ib ic hiab hiac hibc
      obtain ⟨hMa, hMc, hMb⟩ := hM a b c hab hbc
      have heq_a : lowerBoundM θ v ia ib ic = angleAt θ ia ib ic := by linarith
      have heq_b : upperBoundM θ v ib ia ic = angleAt θ ib ia ic := by linarith
      have heq_c : lowerBoundM θ v ic ia ib = angleAt θ ic ia ib := by linarith
      have hra : realizedAngle q ia ib ic = angleAt θ ia ib ic := by
        rw [realizedAngle, ← dot2_unit2, hLa, heq_a]
      have hrb : realizedAngle q ib ia ic = angleAt θ ib ia ic := by
        rw [realizedAngle, ← dot2_unit2, hUb, heq_b]
      have hrc : realizedAngle q ic ia ib = angleAt θ ic ia ib := by
        rw [realizedAngle, ← dot2_unit2, hLc, heq_c]
      have hdet_ne : det2 (sub2 (q ib) (q ia)) (sub2 (q ic) (q ia)) ≠ 0 := by
        intro h0
        have hcos : dot2 (unit2 (sub2 (q ib) (q ia))) (unit2 (sub2 (q ic) (q ia))) =
            Real.cos (angleAt θ ia ib ic) := by
          rw [← hra, realizedAngle, ← dot2_unit2, Real.cos_arccos]
          · have hlag := lagrange_identity_2d (unit2 (sub2 (q ib) (q ia))) (unit2 (sub2 (q ic) (q ia)))
            rw [normSq2_unit2 (mt (sub2_eq_zero_iff _ _).mp hqab.symm),
                normSq2_unit2 (mt (sub2_eq_zero_iff _ _).mp hqac.symm)] at hlag
            nlinarith [sq_nonneg (det2 (unit2 (sub2 (q ib) (q ia))) (unit2 (sub2 (q ic) (q ia))))]
          · have hlag := lagrange_identity_2d (unit2 (sub2 (q ib) (q ia))) (unit2 (sub2 (q ic) (q ia)))
            rw [normSq2_unit2 (mt (sub2_eq_zero_iff _ _).mp hqab.symm),
                normSq2_unit2 (mt (sub2_eq_zero_iff _ _).mp hqac.symm)] at hlag
            nlinarith [sq_nonneg (det2 (unit2 (sub2 (q ib) (q ia))) (unit2 (sub2 (q ic) (q ia))))]
        have hlag := lagrange_identity_2d (unit2 (sub2 (q ib) (q ia))) (unit2 (sub2 (q ic) (q ia)))
        rw [normSq2_unit2 (mt (sub2_eq_zero_iff _ _).mp hqab.symm),
            normSq2_unit2 (mt (sub2_eq_zero_iff _ _).mp hqac.symm),
            det2_unit2, h0, zero_div, hcos] at hlag
        have hsin := hθ.sin_pos hiab hiac hibc
        nlinarith [Real.sin_sq_add_cos_sq (angleAt θ ia ib ic)]
      exact ⟨hdet_ne, hra, hrb, hrc⟩
    refine ⟨q, ?_, ?_⟩
    · intro i j k hij hik hjk
      by_cases hiv : i = v
      · subst i; exact (hq_star j k hij.symm hik.symm hjk).1
      by_cases hjv : j = v
      · subst j
        have := (hq_star i k hiv hjk.symm hik).1
        have hrel : det2 (sub2 (q v) (q i)) (sub2 (q k) (q i)) =
            -det2 (sub2 (q i) (q v)) (sub2 (q k) (q v)) := by unfold det2 sub2; ring
        rw [hrel]; exact neg_ne_zero.mpr this
      by_cases hkv : k = v
      · subst k
        have := (hq_star i j hiv hjv hij).1
        have hrel : det2 (sub2 (q j) (q i)) (sub2 (q v) (q i)) =
            det2 (sub2 (q i) (q v)) (sub2 (q j) (q v)) := by unfold det2 sub2; ring
        rw [hrel]; exact this
      let a := ord.symm ⟨i, hiv⟩; let b := ord.symm ⟨j, hjv⟩; let c := ord.symm ⟨k, hkv⟩
      have hab : a ≠ b := fun h => hij (congrArg Subtype.val (ord.symm.injective h))
      have hac : a ≠ c := fun h => hik (congrArg Subtype.val (ord.symm.injective h))
      have hbc : b ≠ c := fun h => hjk (congrArg Subtype.val (ord.symm.injective h))
      have hdet_perm : ∀ x y z : Fin (N - 1), x < y → y < z →
          det2 (sub2 (q (ord y).1) (q (ord x).1)) (sub2 (q (ord z).1) (q (ord x).1)) ≠ 0 :=
        fun x y z hxy hyz => (hoff_tri x y z hxy hyz).1
      have hi_eq : (ord a).1 = i := congrArg Subtype.val (ord.apply_symm_apply ⟨i, hiv⟩)
      have hj_eq : (ord b).1 = j := congrArg Subtype.val (ord.apply_symm_apply ⟨j, hjv⟩)
      have hk_eq : (ord c).1 = k := congrArg Subtype.val (ord.apply_symm_apply ⟨k, hkv⟩)
      rw [← hi_eq, ← hj_eq, ← hk_eq]
      rcases lt_or_gt_of_ne hab with h1 | h1 <;>
      rcases lt_or_gt_of_ne hbc with h2 | h2 <;>
      rcases lt_or_gt_of_ne hac with h3 | h3
      · exact hdet_perm a b c h1 h2
      · exfalso; exact lt_asymm (lt_trans h1 h2) h3
      · have h4 := hdet_perm a c b h3 h2
        rw [det2_anticomm]; exact neg_ne_zero.mpr h4
      · have h4 := hdet_perm c a b h3 h1
        have hrel : det2 (sub2 (q (ord b).1) (q (ord a).1)) (sub2 (q (ord c).1) (q (ord a).1)) =
            det2 (sub2 (q (ord a).1) (q (ord c).1)) (sub2 (q (ord b).1) (q (ord c).1)) := by
          unfold det2 sub2; ring
        rw [hrel]; exact h4
      · have h4 := hdet_perm b a c h1 h3
        have hrel : det2 (sub2 (q (ord b).1) (q (ord a).1)) (sub2 (q (ord c).1) (q (ord a).1)) =
            -det2 (sub2 (q (ord a).1) (q (ord b).1)) (sub2 (q (ord c).1) (q (ord b).1)) := by
          unfold det2 sub2; ring
        rw [hrel]; exact neg_ne_zero.mpr h4
      · have h4 := hdet_perm b c a h2 h3
        have hrel : det2 (sub2 (q (ord b).1) (q (ord a).1)) (sub2 (q (ord c).1) (q (ord a).1)) =
            det2 (sub2 (q (ord c).1) (q (ord b).1)) (sub2 (q (ord a).1) (q (ord b).1)) := by
          unfold det2 sub2; ring
        rw [hrel]; exact h4
      · exfalso; exact lt_asymm (lt_trans h2 h1) h3
      · have h4 := hdet_perm c b a h2 h1
        have hrel : det2 (sub2 (q (ord b).1) (q (ord a).1)) (sub2 (q (ord c).1) (q (ord a).1)) =
            -det2 (sub2 (q (ord b).1) (q (ord c).1)) (sub2 (q (ord a).1) (q (ord c).1)) := by
          unfold det2 sub2; ring
        rw [hrel]; exact neg_ne_zero.mpr h4
    · funext ⟨⟨i, j, k⟩, hij, hik, hjk⟩
      change realizedAngle q i j k = θ ⟨(i, j, k), hij, hik, hjk⟩
      rw [← angleAt_eq_of_lt θ hij hik hjk]
      by_cases hiv : i = v
      · subst i; exact (hq_star j k hij.symm hik.symm (ne_of_lt hjk)).2.1
      by_cases hjv : j = v
      · subst j; exact (hq_star i k hiv (ne_of_lt hjk).symm hik).2.2.1
      by_cases hkv : k = v
      · subst k
        rw [realizedAngle_symm, angleAt_symm θ i j v]
        exact (hq_star i j hiv hjv hij).2.2.1
      let a := ord.symm ⟨i, hiv⟩; let b := ord.symm ⟨j, hjv⟩; let c := ord.symm ⟨k, hkv⟩
      have hab : a ≠ b := fun h => hij (congrArg Subtype.val (ord.symm.injective h))
      have hac : a ≠ c := fun h => hik (congrArg Subtype.val (ord.symm.injective h))
      have hbc : b ≠ c := fun h => (ne_of_lt hjk) (congrArg Subtype.val (ord.symm.injective h))
      have hi_eq : (ord a).1 = i := congrArg Subtype.val (ord.apply_symm_apply ⟨i, hiv⟩)
      have hj_eq : (ord b).1 = j := congrArg Subtype.val (ord.apply_symm_apply ⟨j, hjv⟩)
      have hk_eq : (ord c).1 = k := congrArg Subtype.val (ord.apply_symm_apply ⟨k, hkv⟩)
      rw [← hi_eq, ← hj_eq, ← hk_eq]
      rcases lt_or_gt_of_ne hab with h1 | h1 <;>
      rcases lt_or_gt_of_ne hbc with h2 | h2 <;>
      rcases lt_or_gt_of_ne hac with h3 | h3
      · exact (hoff_tri a b c h1 h2).2.1
      · exfalso; exact lt_asymm (lt_trans h1 h2) h3
      · rw [realizedAngle_symm, angleAt_symm]; exact (hoff_tri a c b h3 h2).2.1
      · rw [realizedAngle_symm, angleAt_symm]; exact (hoff_tri c a b h3 h1).2.2.1
      · exact (hoff_tri b a c h1 h3).2.2.1
      · exact (hoff_tri b c a h2 h3).2.2.2
      · exfalso; exact lt_asymm (lt_trans h2 h1) h3
      · rw [realizedAngle_symm, angleAt_symm]; exact (hoff_tri c b a h2 h1).2.2.2

private lemma theorem4_part2_exists_extreme {N : ℕ} (hN : 3 ≤ N)
    (p : Fin N → ℝ × ℝ) (hp : NoThreeCollinear p) :
    ∃ (v : Fin N) (ord : Fin (N - 1) ≃ {i : Fin N // i ≠ v}),
      IsExtremeVertex p v ∧ IsSemicircleFanOrder (realizedTable p) v ord := by
  have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  obtain ⟨v0, _, hv0_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin N)) (fun i => (p i).1) hne
  let Smin := Finset.univ.filter (fun i : Fin N => (p i).1 = (p v0).1)
  have hSmin_ne : Smin.Nonempty := ⟨v0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  obtain ⟨v, hv_mem, hv_min⟩ := Finset.exists_min_image Smin (fun i => (p i).2) hSmin_ne
  have hv_x : (p v).1 = (p v0).1 := (Finset.mem_filter.mp hv_mem).2
  have hlex : ∀ y : Fin N, y ≠ v →
      (p v).1 < (p y).1 ∨ ((p v).1 = (p y).1 ∧ (p v).2 < (p y).2) := by
    intro y hyv
    have hge : (p v).1 ≤ (p y).1 := hv_x.symm ▸ hv0_min y (Finset.mem_univ y)
    rcases lt_or_eq_of_le hge with hlt | heq
    · exact Or.inl hlt
    · right
      have hym : y ∈ Smin := Finset.mem_filter.mpr ⟨Finset.mem_univ y, heq.symm.trans hv_x⟩
      have hy_le := hv_min y hym
      have hpy_ne : p y ≠ p v := by
        intro hEq
        have h3 : ∃ k : Fin N, k ≠ v ∧ k ≠ y := by
          have hcard : 1 ≤ ((Finset.univ.erase v).erase y).card := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hyv, Finset.mem_univ _⟩),
                Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
            omega
          obtain ⟨k, hk⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hcard)
          exact ⟨k, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1, (Finset.mem_erase.mp hk).1⟩
        obtain ⟨k, hkv, hky⟩ := h3
        have hdet := hp v y k hyv.symm hkv.symm hky.symm
        rw [hEq] at hdet; simp [det2, sub2] at hdet
      refine ⟨heq, lt_of_le_of_ne hy_le ?_⟩
      intro heqy; apply hpy_ne; ext; exact heq.symm; exact heqy.symm
  let Spos := Finset.univ.filter (fun y : Fin N => (p v).1 < (p y).1)
  let m : ℝ := if hS : Spos.Nonempty then Spos.inf' hS (fun y => (p y).1 - (p v).1) else 1
  have hm_pos : 0 < m := by
    dsimp only [m]; split_ifs with hS
    · rw [Finset.lt_inf'_iff]; intro y hy
      linarith [(Finset.mem_filter.mp hy).2]
    · norm_num
  let M : ℝ := 1 + ∑ y : Fin N, |(p y).2 - (p v).2|
  have hM_ge : 1 ≤ M := by
    have : 0 ≤ ∑ y : Fin N, |(p y).2 - (p v).2| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    linarith
  have hM_bd : ∀ y : Fin N, |(p y).2 - (p v).2| ≤ M := by
    intro y
    have hle : |(p y).2 - (p v).2| ≤ ∑ z : Fin N, |(p z).2 - (p v).2| :=
      Finset.single_le_sum (f := fun z : Fin N => |(p z).2 - (p v).2|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ y)
    linarith
  let ε : ℝ := m / (2 * M)
  have hε_pos : 0 < ε := div_pos hm_pos (by linarith)
  let ξ : ℝ × ℝ := (1, ε)
  have hξ_sep : ∀ y : Fin N, y ≠ v → 0 < dot2 ξ (sub2 (p y) (p v)) := by
    intro y hyv
    dsimp only [ξ, dot2, sub2]
    rcases hlex y hyv with hgt | ⟨heq, hy2⟩
    · have hym : y ∈ Spos := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hgt⟩
      have hm_le : m ≤ (p y).1 - (p v).1 := by
        dsimp only [m]; rw [dif_pos ⟨y, hym⟩]
        exact Finset.inf'_le _ hym
      have habs : ε * ((p y).2 - (p v).2) ≥ - (m / 2) := by
        have h1 : |ε * ((p y).2 - (p v).2)| ≤ ε * M := by
          rw [abs_mul, abs_of_pos hε_pos]
          exact mul_le_mul_of_nonneg_left (hM_bd y) (le_of_lt hε_pos)
        have h2 : ε * M = m / 2 := by dsimp only [ε]; field_simp [show M ≠ 0 by linarith]
        linarith [(abs_le.mp h1).1]
      linarith
    · rw [heq, sub_self, mul_zero, zero_add]
      exact mul_pos hε_pos (by linarith)
  have hξ_ne : ξ ≠ (0, 0) := by intro h; have := congrArg Prod.fst h; norm_num [ξ] at this
  let ξ₀ := unit2 ξ
  let η₀ : ℝ × ℝ := (-ξ₀.2, ξ₀.1)
  have hξ₀_norm : normSq2 ξ₀ = 1 := normSq2_unit2 hξ_ne
  have hξ₀_sep : ∀ y : Fin N, y ≠ v → 0 < dot2 ξ₀ (sub2 (p y) (p v)) := by
    intro y hyv
    have h1 : dot2 ξ₀ (sub2 (p y) (p v)) = dot2 ξ (sub2 (p y) (p v)) / norm2 ξ := by
      unfold ξ₀ unit2 dot2; ring
    rw [h1]; exact div_pos (hξ_sep y hyv) (norm2_pos_of_ne_zero hξ_ne)
  let slope : {y : Fin N // y ≠ v} → ℝ := fun y =>
    dot2 η₀ (sub2 (p y.1) (p v)) / dot2 ξ₀ (sub2 (p y.1) (p v))
  have hdet_slope : ∀ a b : {y : Fin N // y ≠ v},
      det2 (sub2 (p a.1) (p v)) (sub2 (p b.1) (p v)) =
        dot2 ξ₀ (sub2 (p a.1) (p v)) * dot2 ξ₀ (sub2 (p b.1) (p v)) * (slope b - slope a) := by
    intro a b
    dsimp only [slope]
    have ha_ne : dot2 ξ₀ (sub2 (p a.1) (p v)) ≠ 0 := ne_of_gt (hξ₀_sep a.1 a.2)
    have hb_ne : dot2 ξ₀ (sub2 (p b.1) (p v)) ≠ 0 := ne_of_gt (hξ₀_sep b.1 b.2)
    field_simp [ha_ne, hb_ne]
    unfold det2 dot2 η₀
    unfold normSq2 at hξ₀_norm
    linear_combination -((sub2 (p a.1) (p v)).1 * (sub2 (p b.1) (p v)).2 -
      (sub2 (p a.1) (p v)).2 * (sub2 (p b.1) (p v)).1) * hξ₀_norm
  have hslope_inj : Function.Injective slope := by
    intro a b hab
    by_contra hne
    have hd := hp v a.1 b.1 a.2.symm b.2.symm (fun h => hne (Subtype.ext h))
    rw [hdet_slope a b, hab, sub_self, mul_zero] at hd
    exact hd rfl
  -- Sort `{y : Fin N // y ≠ v}` by increasing `slope` via `Finset.orderIsoOfFin`.
  let S_sl : Finset ℝ := Finset.univ.image slope
  have hS_card : S_sl.card = N - 1 := by
    rw [Finset.card_image_of_injective _ hslope_inj, Finset.card_univ,
        Fintype.card_congr (neEquivFinPred v).toEquiv, Fintype.card_fin]
  let e_sl : Fin (N - 1) ≃o S_sl := S_sl.orderIsoOfFin hS_card
  have hmem_inv : ∀ r : S_sl, ∃ y : {y : Fin N // y ≠ v}, slope y = r.1 := fun r => by
    obtain ⟨y, _, hy⟩ := Finset.mem_image.mp r.2; exact ⟨y, hy⟩
  let ord : Fin (N - 1) ≃ {y : Fin N // y ≠ v} :=
    { toFun := fun k => (hmem_inv (e_sl k)).choose
      invFun := fun y => e_sl.symm ⟨slope y, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      left_inv := fun k => by
        apply e_sl.injective; ext; dsimp only; rw [e_sl.apply_symm_apply]
        exact (hmem_inv (e_sl k)).choose_spec
      right_inv := fun y => by
        apply hslope_inj
        have h1 := (hmem_inv (e_sl (e_sl.symm ⟨slope y, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩))).choose_spec
        simpa using h1 }
  have hord_mono : StrictMono (slope ∘ ord) := by
    intro a b hab
    change slope (hmem_inv (e_sl a)).choose < slope (hmem_inv (e_sl b)).choose
    rw [(hmem_inv (e_sl a)).choose_spec, (hmem_inv (e_sl b)).choose_spec]
    exact e_sl.strictMono hab
  refine ⟨v, ord, ⟨ξ, hξ_sep⟩, ?_⟩
  let u : {i : Fin N // i ≠ v} → ℝ × ℝ := fun i => unit2 (sub2 (p i.1) (p v))
  have hne_p : ∀ i : {i : Fin N // i ≠ v}, sub2 (p i.1) (p v) ≠ (0, 0) := by
    intro i h0
    have := hξ_sep i.1 i.2
    rw [h0] at this; simp [dot2] at this
  refine ⟨u, fun i => normSq2_unit2 (hne_p i), fun i j hij => ?_, fun a b hab => ?_⟩
  · rw [dot2_unit2,
        angleAt_realizedTable p i.2.symm j.2.symm (fun h => hij (Subtype.ext h)),
        cos_realizedAngle (hp v i.1 j.1 i.2.symm j.2.symm (fun h => hij (Subtype.ext h)))]
  · rw [det2_unit2, hdet_slope (ord a) (ord b)]
    exact div_pos
      (mul_pos (mul_pos (hξ₀_sep (ord a).1 (ord a).2) (hξ₀_sep (ord b).1 (ord b).2))
        (sub_pos.mpr (hord_mono hab)))
      (mul_pos (norm2_pos_of_ne_zero (hne_p (ord a))) (norm2_pos_of_ne_zero (hne_p (ord b))))

private lemma theorem4_part2_spanning_trees {N : ℕ} (hN : 3 ≤ N)
    (θ : AngleData N) (v : Fin N) (ord : Fin (N - 1) ≃ {i : Fin N // i ≠ v})
    (hθ : IsValidAngleData θ) (hT : SatisfiesT θ) (hfans : ∀ i : Fin N, HasFan θ i)
    (hsemi : IsSemicircleFanOrder θ v ord)
    (s : Fin N) (hsv : s ≠ v)
    (trees : Fin (N - 1) → Finset (Fin (N - 1) × Fin (N - 1)))
    (hconn : ∀ b : Fin (N - 1), 0 < b.1 → b.1 + 1 < N - 1 → IsConnectedCrossGraph b (trees b))
    (hstar : ∀ i j : Fin N, i ≠ v → j ≠ v → i ≠ s → j ≠ s → i < j → sineLogF θ v s i j = 0)
    (htreeM : ∀ b : Fin (N - 1), 0 < b.1 → b.1 + 1 < N - 1 →
      ∀ e ∈ trees b,
        upperBoundM θ v (ord b).1 (ord e.1).1 (ord e.2).1 ≤
          angleAt θ (ord b).1 (ord e.1).1 (ord e.2).1) :
    IsRealizable θ := by
  refine (theorem4_part2_semicircle_M hN θ v ord
    ⟨hθ, hT, ⟨hsemi.choose, hsemi.choose_spec.1, hsemi.choose_spec.2.1⟩⟩
    hsemi s hsv).mpr ⟨hstar, ?_⟩
  have hfan_dich : ∀ (i j k : Fin N) (hiv : i ≠ v) (hjv : j ≠ v) (hkv : k ≠ v)
      (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
      (ui : {x : Fin N // x ≠ i} → ℝ × ℝ),
      (∀ x, normSq2 (ui x) = 1) →
      (∀ x y, x ≠ y → dot2 (ui x) (ui y) = Real.cos (angleAt θ i x.1 y.1)) →
      (0 < det2 (ui ⟨v, hiv.symm⟩) (ui ⟨j, hij.symm⟩) *
           det2 (ui ⟨v, hiv.symm⟩) (ui ⟨k, hik.symm⟩) →
         angleAt θ i j k = lowerBoundM θ v i j k) ∧
      (det2 (ui ⟨v, hiv.symm⟩) (ui ⟨j, hij.symm⟩) *
           det2 (ui ⟨v, hiv.symm⟩) (ui ⟨k, hik.symm⟩) < 0 →
         angleAt θ i j k = upperBoundM θ v i j k) := by
    intro i j k hiv hjv hkv hij hik hjk ui hun hdot
    have hres := arccos_dot_of_ref_ray (hun ⟨v, hiv.symm⟩) (hun ⟨j, hij.symm⟩) (hun ⟨k, hik.symm⟩)
      (hθ.pos hiv hij hjv.symm) (hθ.lt_pi hiv hij hjv.symm)
      (hθ.pos hiv hik hkv.symm) (hθ.lt_pi hiv hik hkv.symm)
      (hdot ⟨v, hiv.symm⟩ ⟨j, hij.symm⟩ (fun h => hjv (congrArg Subtype.val h).symm))
      (hdot ⟨v, hiv.symm⟩ ⟨k, hik.symm⟩ (fun h => hkv (congrArg Subtype.val h).symm))
    have harc : Real.arccos (dot2 (ui ⟨j, hij.symm⟩) (ui ⟨k, hik.symm⟩)) = angleAt θ i j k := by
      rw [hdot ⟨j, hij.symm⟩ ⟨k, hik.symm⟩ (fun h => hjk (congrArg Subtype.val h)),
          Real.arccos_cos (le_of_lt (hθ.pos hij hik hjk)) (le_of_lt (hθ.lt_pi hij hik hjk))]
    rw [harc] at hres
    exact hres
  have hfan_det_ne : ∀ (i j : Fin N) (hiv : i ≠ v) (hjv : j ≠ v) (hij : i ≠ j)
      (ui : {x : Fin N // x ≠ i} → ℝ × ℝ),
      (∀ x, normSq2 (ui x) = 1) →
      (∀ x y, x ≠ y → dot2 (ui x) (ui y) = Real.cos (angleAt θ i x.1 y.1)) →
      det2 (ui ⟨v, hiv.symm⟩) (ui ⟨j, hij.symm⟩) ≠ 0 := by
    intro i j hiv hjv hij ui hun hdot h0
    have hlag := lagrange_identity_2d (ui ⟨v, hiv.symm⟩) (ui ⟨j, hij.symm⟩)
    rw [hun _, hun _, h0, hdot ⟨v, hiv.symm⟩ ⟨j, hij.symm⟩ (fun h => hjv (congrArg Subtype.val h).symm)] at hlag
    have hsin := hθ.sin_pos hiv hij hjv.symm
    nlinarith [Real.sin_sq_add_cos_sq (angleAt θ i v j)]
  have hge_L : ∀ (i j k : Fin N), i ≠ v → j ≠ v → k ≠ v → i ≠ j → i ≠ k → j ≠ k →
      lowerBoundM θ v i j k ≤ angleAt θ i j k := by
    intro i j k hiv hjv hkv hij hik hjk
    obtain ⟨ui, hun, hdot⟩ := hfans i
    have hd1 := hfan_det_ne i j hiv hjv hij ui hun hdot
    have hd2 := hfan_det_ne i k hiv hkv hik ui hun hdot
    have hlt := lowerBoundM_lt_upperBoundM
      (hθ.pos hiv hij hjv.symm) (hθ.lt_pi hiv hij hjv.symm)
      (hθ.pos hiv hik hkv.symm) (hθ.lt_pi hiv hik hkv.symm)
    have hdich := hfan_dich i j k hiv hjv hkv hij hik hjk ui hun hdot
    rcases lt_or_gt_of_ne (mul_ne_zero hd1 hd2) with hneg | hpos
    · rw [hdich.2 hneg]; exact le_of_lt hlt
    · rw [hdich.1 hpos]
  intro a b c hab hbc
  have hac : a < c := lt_trans hab hbc
  have hiav : (ord a).1 ≠ v := (ord a).2
  have hibv : (ord b).1 ≠ v := (ord b).2
  have hicv : (ord c).1 ≠ v := (ord c).2
  have hiab : (ord a).1 ≠ (ord b).1 := fun h => ne_of_lt hab (ord.injective (Subtype.ext h))
  have hiac : (ord a).1 ≠ (ord c).1 := fun h => ne_of_lt hac (ord.injective (Subtype.ext h))
  have hibc : (ord b).1 ≠ (ord c).1 := fun h => ne_of_lt hbc (ord.injective (Subtype.ext h))
  refine ⟨hge_L _ _ _ hiav hibv hicv hiab hiac hibc,
          hge_L _ _ _ hicv hiav hibv hiac.symm hibc.symm hiab, ?_⟩
  have hb0 : 0 < b.1 := by have := a.2; have : a.1 < b.1 := hab; omega
  have hb1 : b.1 + 1 < N - 1 := by have := c.2; have : b.1 < c.1 := hbc; omega
  obtain ⟨ub, hub_n, hub_d⟩ := hfans (ord b).1
  let col : {z : Fin (N - 1) // z ≠ b} → Bool := fun z =>
    decide (0 < det2 (ub ⟨v, hibv.symm⟩) (ub ⟨(ord z.1).1, fun h => z.2 (ord.injective (Subtype.ext h))⟩))
  let side : {z : Fin (N - 1) // z ≠ b} → Bool := fun z => decide (z.1 < b)
  have hstep : ∀ x y : {z : Fin (N - 1) // z ≠ b},
      ((x.1, y.1) ∈ trees b ∨ (y.1, x.1) ∈ trees b) →
      (col x == side x) = (col y == side y) := by
    have hedge : ∀ (x y : {z : Fin (N - 1) // z ≠ b}), (x.1, y.1) ∈ trees b →
        (col x == side x) = (col y == side y) := by
      intro x y hxy_mem
      have ⟨hxb, hby⟩ := (hconn b hb0 hb1).1 (x.1, y.1) hxy_mem
      have hxy_ne : (ord x.1).1 ≠ (ord y.1).1 :=
        fun h => ne_of_lt (lt_trans hxb hby) (ord.injective (Subtype.ext h))
      have hbx : (ord b).1 ≠ (ord x.1).1 := fun h => x.2 (ord.injective (Subtype.ext h.symm))
      have hby' : (ord b).1 ≠ (ord y.1).1 := fun h => y.2 (ord.injective (Subtype.ext h.symm))
      have hUle := htreeM b hb0 hb1 (x.1, y.1) hxy_mem
      have hdx := hfan_det_ne (ord b).1 (ord x.1).1 hibv (ord x.1).2 hbx ub hub_n hub_d
      have hdy := hfan_det_ne (ord b).1 (ord y.1).1 hibv (ord y.1).2 hby' ub hub_n hub_d
      have hlt := lowerBoundM_lt_upperBoundM
        (hθ.pos hibv hbx (ord x.1).2.symm) (hθ.lt_pi hibv hbx (ord x.1).2.symm)
        (hθ.pos hibv hby' (ord y.1).2.symm) (hθ.lt_pi hibv hby' (ord y.1).2.symm)
      have hdich := hfan_dich (ord b).1 (ord x.1).1 (ord y.1).1
        hibv (ord x.1).2 (ord y.1).2 hbx hby' hxy_ne ub hub_n hub_d
      have hprod_neg : det2 (ub ⟨v, hibv.symm⟩) (ub ⟨(ord x.1).1, hbx.symm⟩) *
          det2 (ub ⟨v, hibv.symm⟩) (ub ⟨(ord y.1).1, hby'.symm⟩) < 0 := by
        rcases lt_or_gt_of_ne (mul_ne_zero hdx hdy) with hneg | hpos
        · exact hneg
        · exfalso
          dsimp only at hUle
          rw [hdich.1 hpos] at hUle
          unfold upperBoundM lowerBoundM at hUle
          linarith
      have hsx : side x = true := by dsimp only [side]; exact decide_eq_true hxb
      have hsy : side y = false := by dsimp only [side]; exact decide_eq_false (not_lt.mpr (le_of_lt hby))
      have hcol_ne : col x ≠ col y := by
        dsimp only [col]
        rcases lt_or_gt_of_ne hdx with hx_neg | hx_pos
        · have hy_pos : 0 < det2 (ub ⟨v, hibv.symm⟩) (ub ⟨(ord y.1).1, hby'.symm⟩) := by nlinarith
          rw [decide_eq_false (not_lt.mpr (le_of_lt hx_neg)), decide_eq_true hy_pos]; decide
        · have hy_neg : det2 (ub ⟨v, hibv.symm⟩) (ub ⟨(ord y.1).1, hby'.symm⟩) < 0 := by nlinarith
          rw [decide_eq_true hx_pos, decide_eq_false (not_lt.mpr (le_of_lt hy_neg))]; decide
      rw [hsx, hsy]
      cases hcx : col x <;> cases hcy : col y
      · exact absurd (hcx.trans hcy.symm) hcol_ne
      · rfl
      · rfl
      · exact absurd (hcx.trans hcy.symm) hcol_ne
    intro x y h
    rcases h with h1 | h2
    · exact hedge x y h1
    · exact (hedge y x h2).symm
  have hpath := (hconn b hb0 hb1).2 ⟨a, ne_of_lt hab⟩ ⟨c, (ne_of_lt hbc).symm⟩
  have hinv_gen : ∀ u w : {z : Fin (N - 1) // z ≠ b},
      Relation.ReflTransGen (fun x y => (x.1, y.1) ∈ trees b ∨ (y.1, x.1) ∈ trees b) u w →
      (col u == side u) = (col w == side w) := by
    intro u w hp
    induction hp with
    | refl => rfl
    | tail _ hstep_e ih => exact ih.trans (hstep _ _ hstep_e)
  have hinv := hinv_gen ⟨a, ne_of_lt hab⟩ ⟨c, (ne_of_lt hbc).symm⟩ hpath
  have hsa : side ⟨a, ne_of_lt hab⟩ = true := by dsimp only [side]; exact decide_eq_true hab
  have hsc : side ⟨c, (ne_of_lt hbc).symm⟩ = false := by
    dsimp only [side]; exact decide_eq_false (not_lt.mpr (le_of_lt hbc))
  rw [hsa, hsc] at hinv
  have hcol_ne : col ⟨a, ne_of_lt hab⟩ ≠ col ⟨c, (ne_of_lt hbc).symm⟩ := by
    intro hEq; rw [hEq] at hinv
    cases col ⟨c, (ne_of_lt hbc).symm⟩ <;> simp at hinv
  have hda := hfan_det_ne (ord b).1 (ord a).1 hibv hiav hiab.symm ub hub_n hub_d
  have hdc := hfan_det_ne (ord b).1 (ord c).1 hibv hicv hibc ub hub_n hub_d
  have hprod_neg : det2 (ub ⟨v, hibv.symm⟩) (ub ⟨(ord a).1, hiab⟩) *
      det2 (ub ⟨v, hibv.symm⟩) (ub ⟨(ord c).1, hibc.symm⟩) < 0 := by
    dsimp only [col] at hcol_ne
    rcases lt_or_gt_of_ne hda with ha_neg | ha_pos <;>
    rcases lt_or_gt_of_ne hdc with hc_neg | hc_pos
    · exfalso; apply hcol_ne
      rw [decide_eq_false (not_lt.mpr (le_of_lt ha_neg)), decide_eq_false (not_lt.mpr (le_of_lt hc_neg))]
    · exact mul_neg_of_neg_of_pos ha_neg hc_pos
    · exact mul_neg_of_pos_of_neg ha_pos hc_neg
    · exfalso; apply hcol_ne
      rw [decide_eq_true ha_pos, decide_eq_true hc_pos]
  have hdich := hfan_dich (ord b).1 (ord a).1 (ord c).1 hibv hiav hicv hiab.symm hibc hiac ub hub_n hub_d
  rw [hdich.2 hprod_neg]

private lemma theorem4_part2_double_star {N : ℕ} (hN : 3 ≤ N)
    (b : Fin (N - 1)) (hb0 : 0 < b.1) (hb1 : b.1 + 1 < N - 1) :
    ∃ T : Finset (Fin (N - 1) × Fin (N - 1)),
      IsConnectedCrossGraph b T ∧ T.card = N - 3 := by
  let zeroF : Fin (N - 1) := ⟨0, by omega⟩
  let lastF : Fin (N - 1) := ⟨N - 2, by omega⟩
  have h0b : zeroF < b := hb0
  have hblast : b < lastF := by change b.1 < N - 2; omega
  let E1 : Finset (Fin (N - 1) × Fin (N - 1)) :=
    (Finset.univ.filter (fun y : Fin (N - 1) => b < y)).image (fun y => (zeroF, y))
  let E2 : Finset (Fin (N - 1) × Fin (N - 1)) :=
    (Finset.univ.filter (fun x : Fin (N - 1) => zeroF < x ∧ x < b)).image (fun x => (x, lastF))
  let T := E1 ∪ E2
  have hdisj : Disjoint E1 E2 := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp he1
    obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp he2
    have h0x : zeroF = x := (Prod.mk.inj heq).1.symm
    have hlt := (Finset.mem_filter.mp hx).2.1
    rw [h0x] at hlt; exact lt_irrefl _ hlt
  refine ⟨T, ⟨?_, ?_⟩, ?_⟩
  · intro e he
    rcases Finset.mem_union.mp he with h1 | h2
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h1
      exact ⟨h0b, (Finset.mem_filter.mp hy).2⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h2
      exact ⟨(Finset.mem_filter.mp hx).2.2, hblast⟩
  · let R := fun u v : {z : Fin (N - 1) // z ≠ b} => (u.1, v.1) ∈ T ∨ (v.1, u.1) ∈ T
    have hR_symm : Symmetric R := fun _ _ h => h.symm
    have hto0 : ∀ z : {z : Fin (N - 1) // z ≠ b},
        Relation.ReflTransGen R z ⟨zeroF, ne_of_lt h0b⟩ := by
      intro ⟨z, hzb⟩
      by_cases hz0 : z = zeroF
      · subst z; exact Relation.ReflTransGen.refl
      · rcases lt_or_gt_of_ne hzb with hzlt | hzgt
        · have hz_gt0 : zeroF < z :=
            Fin.lt_def.mpr (by change (0 : ℕ) < z.1; have : z.1 ≠ 0 := fun h => hz0 (Fin.ext h); omega)
          have h1 : R ⟨z, hzb⟩ ⟨lastF, (ne_of_lt hblast).symm⟩ := Or.inl <| Finset.mem_union_right _ <|
            Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_gt0, hzlt⟩, rfl⟩
          have h2 : R ⟨lastF, (ne_of_lt hblast).symm⟩ ⟨zeroF, ne_of_lt h0b⟩ := Or.inr <|
            Finset.mem_union_left _ <|
            Finset.mem_image.mpr ⟨lastF, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hblast⟩, rfl⟩
          exact (Relation.ReflTransGen.single h1).trans (Relation.ReflTransGen.single h2)
        · have h1 : R ⟨z, hzb⟩ ⟨zeroF, ne_of_lt h0b⟩ := Or.inr <| Finset.mem_union_left _ <|
            Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzgt⟩, rfl⟩
          exact Relation.ReflTransGen.single h1
    have hrev : ∀ u w : {z : Fin (N - 1) // z ≠ b},
        Relation.ReflTransGen R u w → Relation.ReflTransGen R w u := by
      intro u w h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih => exact (Relation.ReflTransGen.single (hR_symm hstep)).trans ih
    intro x y
    exact (hto0 x).trans (hrev y _ (hto0 y))
  · rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun a c h => (Prod.mk.inj h).2),
        Finset.card_image_of_injective _ (fun a c h => (Prod.mk.inj h).1)]
    have hcard1 : (Finset.univ.filter (fun y : Fin (N - 1) => b < y)).card = (N - 1) - (b.1 + 1) := by
      let e : Fin ((N - 1) - (b.1 + 1)) ≃ {y : Fin (N - 1) // b < y} :=
        { toFun := fun i => ⟨⟨b.1 + 1 + i.1, by omega⟩, by change b.1 < b.1 + 1 + i.1; omega⟩
          invFun := fun y => ⟨y.1.1 - (b.1 + 1), by have := y.1.2; have : b.1 < y.1.1 := y.2; omega⟩
          left_inv := fun i => Fin.ext (Nat.add_sub_cancel_left (b.1 + 1) i.1)
          right_inv := fun y => by
            ext; dsimp; have : b.1 < y.1.1 := y.2; omega }
      have := Fintype.card_congr e
      rw [Fintype.card_fin, Fintype.card_subtype] at this
      exact this.symm
    have hcard2 : (Finset.univ.filter (fun x : Fin (N - 1) => zeroF < x ∧ x < b)).card = b.1 - 1 := by
      let e : Fin (b.1 - 1) ≃ {x : Fin (N - 1) // zeroF < x ∧ x < b} :=
        { toFun := fun i => ⟨⟨i.1 + 1, by have := b.2; omega⟩,
            ⟨by change 0 < i.1 + 1; omega, by change i.1 + 1 < b.1; omega⟩⟩
          invFun := fun x => ⟨x.1.1 - 1, by have h1 : 0 < x.1.1 := x.2.1; have h2 : x.1.1 < b.1 := x.2.2; omega⟩
          left_inv := fun i => Fin.ext (Nat.add_sub_cancel i.1 1)
          right_inv := fun x => by ext; dsimp; have h1 : 0 < x.1.1 := x.2.1; omega }
      have := Fintype.card_congr e
      rw [Fintype.card_fin, Fintype.card_subtype] at this
      exact this.symm
    rw [hcard1, hcard2]; omega

/-- **C9 (Theorem 4, part 3):** Let `N ≥ 3`. If `θ` has angles in `(0, π)`, `(T)` and a fan at `v`
lying in an open semicircle in the order `ord`, then for every `s ≠ v` it is realizable iff the hub
tests `F(v; s, i, j)` vanish and `(M)` holds for every ordered triple. Every configuration with no
three collinear points has an extreme vertex whose fan has such an order. If `θ` also has fans at
all vertices, then the tests `F(v; s, i, j)` for one `s ≠ v`, together with the middle comparison
`U_b ≤ A_b` on the edges of a connected graph joining earlier to later positions at each interior
position `b`, suffice for realizability. At each `b` such a graph with `N - 3` edges exists, giving
`(N - 3)^2` comparisons in all. -/
theorem theorem4_part2_middle_comparison_and_spanning_trees {N : ℕ} (hN : 3 ≤ N) :
    (∀ (θ : AngleData N) (v : Fin N) (ord : Fin (N - 1) ≃ {i : Fin N // i ≠ v}),
      SingleFanAssumptions v θ → IsSemicircleFanOrder θ v ord →
      ∀ s : Fin N, s ≠ v →
        (IsRealizable θ ↔
          (∀ i j : Fin N, i ≠ v → j ≠ v → i ≠ s → j ≠ s → i < j →
            sineLogF θ v s i j = 0) ∧
          (∀ a b c : Fin (N - 1), a < b → b < c →
            SatisfiesM θ v (ord a).1 (ord b).1 (ord c).1))) ∧
    (∀ (p : Fin N → ℝ × ℝ), NoThreeCollinear p →
      ∃ (v : Fin N) (ord : Fin (N - 1) ≃ {i : Fin N // i ≠ v}),
        IsExtremeVertex p v ∧ IsSemicircleFanOrder (realizedTable p) v ord) ∧
    (∀ (θ : AngleData N) (v : Fin N) (ord : Fin (N - 1) ≃ {i : Fin N // i ≠ v}),
      IsValidAngleData θ → SatisfiesT θ → (∀ i : Fin N, HasFan θ i) →
      IsSemicircleFanOrder θ v ord →
      ∀ (s : Fin N), s ≠ v →
      ∀ (trees : Fin (N - 1) → Finset (Fin (N - 1) × Fin (N - 1))),
        (∀ b : Fin (N - 1), 0 < b.1 → b.1 + 1 < N - 1 →
          IsConnectedCrossGraph b (trees b)) →
        (∀ i j : Fin N, i ≠ v → j ≠ v → i ≠ s → j ≠ s → i < j →
          sineLogF θ v s i j = 0) →
        (∀ b : Fin (N - 1), 0 < b.1 → b.1 + 1 < N - 1 →
          ∀ e ∈ trees b,
            upperBoundM θ v (ord b).1 (ord e.1).1 (ord e.2).1 ≤
              angleAt θ (ord b).1 (ord e.1).1 (ord e.2).1) →
        IsRealizable θ) ∧
    (∀ b : Fin (N - 1), 0 < b.1 → b.1 + 1 < N - 1 →
      ∃ T : Finset (Fin (N - 1) × Fin (N - 1)),
        IsConnectedCrossGraph b T ∧ T.card = N - 3) ∧
    ((Finset.univ.filter (fun b : Fin (N - 1) => 0 < b.1 ∧ b.1 + 1 < N - 1)).card * (N - 3) =
      (N - 3) ^ 2) := by
  refine ⟨theorem4_part2_semicircle_M hN,
    theorem4_part2_exists_extreme hN,
    theorem4_part2_spanning_trees hN,
    theorem4_part2_double_star hN, ?_⟩
  have hcard : (Finset.univ.filter (fun b : Fin (N - 1) => 0 < b.1 ∧ b.1 + 1 < N - 1)).card = N - 3 := by
    let e : Fin (N - 3) ≃ {b : Fin (N - 1) // 0 < b.1 ∧ b.1 + 1 < N - 1} :=
      { toFun := fun i => ⟨⟨i.1 + 1, by have := i.2; omega⟩,
          ⟨by change 0 < i.1 + 1; omega, by change i.1 + 1 + 1 < N - 1; have := i.2; omega⟩⟩
        invFun := fun b => ⟨b.1.1 - 1, by have := b.2.1; have := b.2.2; omega⟩
        left_inv := fun i => Fin.ext (Nat.add_sub_cancel i.1 1)
        right_inv := fun b => by ext; dsimp; have := b.2.1; omega }
    have := Fintype.card_congr e
    rw [Fintype.card_fin, Fintype.card_subtype] at this
    exact this.symm
  rw [hcard, sq]

end PlanarAngleRealizability
