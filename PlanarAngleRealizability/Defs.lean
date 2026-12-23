module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# Public Definitions for Planar Angle Realizability

Core mathematical definitions shared verbatim between `Challenge.lean` and
`PlanarAngleRealizability`. Covers planar point configurations in general position,
undirected inner-angle tables, chirotopes, linear systems `(S)`, `(T)`, `(T_r)`,
sine-law tests `(5)` / `(F)`, length-consistency matrix `B`, single-fan smooth
domains, uniform hub budgets, four-point branch codes, circular neighbor lists,
semicircular middle comparisons `(M)`, and adjacent-angle sums along the cyclic order
of the reference rays.
-/

open scoped BigOperators

namespace PlanarAngleRealizability

/-- Difference of two planar vectors in `ℝ × ℝ`. -/
def sub2 (a b : ℝ × ℝ) : ℝ × ℝ :=
  (a.1 - b.1, a.2 - b.2)

/-- Euclidean inner product in `ℝ²`. -/
def dot2 (u v : ℝ × ℝ) : ℝ :=
  u.1 * v.1 + u.2 * v.2

/-- Oriented 2D determinant (signed area of parallelogram) in `ℝ²`. -/
def det2 (u v : ℝ × ℝ) : ℝ :=
  u.1 * v.2 - u.2 * v.1

/-- Squared Euclidean norm in `ℝ²`. -/
def normSq2 (u : ℝ × ℝ) : ℝ :=
  u.1 ^ 2 + u.2 ^ 2

/-- Euclidean norm in `ℝ²`. -/
noncomputable def norm2 (u : ℝ × ℝ) : ℝ :=
  Real.sqrt (normSq2 u)

/-- General position: no three distinct points of `p` are collinear (for `N ≥ 3`
this also implies all points are distinct). -/
def NoThreeCollinear {N : ℕ} (p : Fin N → ℝ × ℝ) : Prop :=
  ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k →
    det2 (sub2 (p j) (p i)) (sub2 (p k) (p i)) ≠ 0

/-- Undirected inner angle in `[0, π]` at vertex `i` between rays to `j` and `k`. -/
noncomputable def realizedAngle {N : ℕ} (p : Fin N → ℝ × ℝ) (i j k : Fin N) : ℝ :=
  Real.arccos
    (dot2 (sub2 (p j) (p i)) (sub2 (p k) (p i)) /
      (norm2 (sub2 (p j) (p i)) * norm2 (sub2 (p k) (p i))))

/-- Similarity of planar configurations: translation, positive scaling, and
an orthogonal linear map (including both rotations and reflections). -/
def SimilarConfigs {N : ℕ} (p q : Fin N → ℝ × ℝ) : Prop :=
  ∃ (t : ℝ × ℝ) (lam : ℝ) (Q : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)),
    0 < lam ∧
    (∀ u v : ℝ × ℝ, dot2 (Q u) (Q v) = dot2 u v) ∧
    ∀ i : Fin N, q i = (t.1 + lam * (Q (p i)).1, t.2 + lam * (Q (p i)).2)

/-- Canonical index set of all `M = N * C(N - 1, 2)` undirected labeled inner angles. -/
abbrev AngleTriple (N : ℕ) :=
  {t : Fin N × Fin N × Fin N // t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 < t.2.2}

/-- A complete table of `M = N * C(N - 1, 2)` labeled inner angles. -/
abbrev AngleData (N : ℕ) := AngleTriple N → ℝ

/-- Symmetric lookup of angle `θ_i(j, k)` from an `AngleData N` table (`0` if non-distinct). -/
def angleAt {N : ℕ} (θ : AngleData N) (i j k : Fin N) : ℝ :=
  if h : i ≠ j ∧ i ≠ k ∧ j ≠ k then
    if hlt : j < k then
      θ ⟨(i, j, k), h.1, h.2.1, hlt⟩
    else
      θ ⟨(i, k, j), h.2.1, h.1, lt_of_le_of_ne (not_lt.mp hlt) h.2.2.symm⟩
  else
    0

/-- Strict open-interval validity `0 < θ_i(j, k) < π` on every labeled angle. -/
def IsValidAngleData {N : ℕ} (θ : AngleData N) : Prop :=
  ∀ t : AngleTriple N, 0 < θ t ∧ θ t < Real.pi

/-- Complete inner-angle table realized by a planar point configuration `p`. -/
noncomputable def realizedTable {N : ℕ} (p : Fin N → ℝ × ℝ) : AngleData N :=
  fun t => realizedAngle p t.1.1 t.1.2.1 t.1.2.2

/-- Planar realization of an angle table `θ` by a noncollinear point configuration `p`. -/
def Realizes {N : ℕ} (p : Fin N → ℝ × ℝ) (θ : AngleData N) : Prop :=
  NoThreeCollinear p ∧ realizedTable p = θ

/-- Unrestricted planar realizability of an angle table `θ`. -/
def IsRealizable {N : ℕ} (θ : AngleData N) : Prop :=
  ∃ p : Fin N → ℝ × ℝ, Realizes p θ

/-- Euclidean realizability of an angle table `θ` in `ℝ^d` (no three collinear). -/
def RealizableInDim {N : ℕ} (d : ℕ) (θ : AngleData N) : Prop :=
  ∃ p : Fin N → (Fin d → ℝ),
    ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k →
      let dot := ∑ m : Fin d, (p j m - p i m) * (p k m - p i m)
      let nj := ∑ m : Fin d, (p j m - p i m) ^ 2
      let nk := ∑ m : Fin d, (p k m - p i m) ^ 2
      dot ^ 2 < nj * nk ∧
      Real.arccos (dot / (Real.sqrt nj * Real.sqrt nk)) = angleAt θ i j k

/-- Chirotope (triple orientation sign `±1`) of a planar configuration `p`. -/
noncomputable def chirotope {N : ℕ} (p : Fin N → ℝ × ℝ) (i j k : Fin N) : ℝ :=
  if 0 < det2 (sub2 (p j) (p i)) (sub2 (p k) (p i)) then 1
  else if det2 (sub2 (p j) (p i)) (sub2 (p k) (p i)) < 0 then -1
  else 0

/-- Alternating `±1` sign assignment on ordered triples of distinct labels. -/
def IsAltSign {N : ℕ} (χ : Fin N → Fin N → Fin N → ℝ) : Prop :=
  (∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k → χ i j k = 1 ∨ χ i j k = -1) ∧
  (∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k → χ i k j = -χ i j k) ∧
  (∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k → χ j k i = χ i j k)

/-- Single-point linear equations `(S)` at every vertex for triple signs `χ`. -/
def SatisfiesS {N : ℕ} (χ : Fin N → Fin N → Fin N → ℝ) (θ : AngleData N) : Prop :=
  ∀ i j k l : Fin N, i ≠ j → i ≠ k → i ≠ l → j < k → k < l →
    let cjk := χ i j k
    let ckl := χ i k l
    let clj := χ i l j
    cjk * angleAt θ i j k + ckl * angleAt θ i k l + clj * angleAt θ i l j =
      if cjk = ckl ∧ ckl = clj then 2 * Real.pi * cjk else 0

/-- All triangle angle-sum equations `(T)`. -/
def SatisfiesT {N : ℕ} (θ : AngleData N) : Prop :=
  ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k →
    angleAt θ i j k + angleAt θ j i k + angleAt θ k i j = Real.pi

/-- Rooted triangle angle-sum equations `(T_r)` on triangles containing `r`. -/
def SatisfiesTr {N : ℕ} (r : Fin N) (θ : AngleData N) : Prop :=
  ∀ j k : Fin N, j ≠ r → k ≠ r → j ≠ k →
    angleAt θ r j k + angleAt θ j r k + angleAt θ k r j = Real.pi

/-- Combined reference linear system `A_χ θ = b_χ`: `(S)` at every vertex and `(T_r)`. -/
def SatisfiesLinear {N : ℕ} (χ : Fin N → Fin N → Fin N → ℝ) (r : Fin N)
    (θ : AngleData N) : Prop :=
  SatisfiesS χ θ ∧ SatisfiesTr r θ

/-- Homogeneous solution subspace of `A_χ δ = 0` inside `AngleData N`. -/
def LinearHomSpace {N : ℕ} (χ : Fin N → Fin N → Fin N → ℝ) (r : Fin N) :
    Submodule ℝ (AngleData N) where
  carrier :=
    {δ : AngleData N |
      (∀ i j k l : Fin N, i ≠ j → i ≠ k → i ≠ l → j < k → k < l →
        χ i j k * angleAt δ i j k + χ i k l * angleAt δ i k l +
          χ i l j * angleAt δ i l j = 0) ∧
      (∀ j k : Fin N, j ≠ r → k ≠ r → j ≠ k →
        angleAt δ r j k + angleAt δ j r k + angleAt δ k r j = 0)}
  zero_mem' :=
    let az (i j k : Fin N) : angleAt (0 : AngleData N) i j k = 0 :=
      dite (i ≠ j ∧ i ≠ k ∧ j ≠ k)
        (fun h => (dif_pos h).trans (dite (j < k) (fun hjk => dif_pos hjk) (fun hjk => dif_neg hjk)))
        (fun h => dif_neg h)
    ⟨fun i j k l _ _ _ _ _ =>
      ((congrArg₂ (· + ·) (congrArg₂ (· + ·) ((congrArg (χ i j k * ·) (az i j k)).trans (mul_zero _))
        ((congrArg (χ i k l * ·) (az i k l)).trans (mul_zero _)))
        ((congrArg (χ i l j * ·) (az i l j)).trans (mul_zero _))).trans
        (congrArg (· + (0 : ℝ)) (zero_add (0 : ℝ)))).trans (zero_add (0 : ℝ)),
     fun j k _ _ _ =>
      ((congrArg₂ (· + ·) (congrArg₂ (· + ·) (az r j k) (az j r k)) (az k r j)).trans
        (congrArg (· + (0 : ℝ)) (zero_add (0 : ℝ)))).trans (zero_add (0 : ℝ))⟩
  add_mem' := fun {a b} ha hb =>
    let aa (i j k : Fin N) : angleAt (a + b) i j k = angleAt a i j k + angleAt b i j k :=
      dite (i ≠ j ∧ i ≠ k ∧ j ≠ k)
        (fun h => dite (j < k)
          (fun hjk => (show angleAt (a + b) i j k = (a + b) ⟨(i, j, k), h.1, h.2.1, hjk⟩ from (dif_pos h).trans (dif_pos hjk)).trans
            (congrArg₂ (· + ·) (show angleAt a i j k = _ from (dif_pos h).trans (dif_pos hjk)).symm
              (show angleAt b i j k = _ from (dif_pos h).trans (dif_pos hjk)).symm))
          (fun hjk => (show angleAt (a + b) i j k = (a + b) ⟨(i, k, j), h.2.1, h.1, lt_of_le_of_ne (not_lt.mp hjk) h.2.2.symm⟩ from (dif_pos h).trans (dif_neg hjk)).trans
            (congrArg₂ (· + ·) (show angleAt a i j k = _ from (dif_pos h).trans (dif_neg hjk)).symm
              (show angleAt b i j k = _ from (dif_pos h).trans (dif_neg hjk)).symm)))
        (fun h => (dif_neg h).trans ((zero_add (0 : ℝ)).symm.trans (congrArg₂ (· + ·) (show angleAt a i j k = 0 from dif_neg h).symm (show angleAt b i j k = 0 from dif_neg h).symm)))
    ⟨fun i j k l hij hik hil hjk hkl =>
      (((((congrArg₂ (· + ·) (congrArg₂ (· + ·) ((congrArg (χ i j k * ·) (aa i j k)).trans (mul_add _ _ _))
        ((congrArg (χ i k l * ·) (aa i k l)).trans (mul_add _ _ _)))
        ((congrArg (χ i l j * ·) (aa i l j)).trans (mul_add _ _ _))).trans
        (congrArg (· + _) (add_add_add_comm _ _ _ _))).trans (add_add_add_comm _ _ _ _)).trans
        (congrArg₂ (· + ·) (ha.1 i j k l hij hik hil hjk hkl) (hb.1 i j k l hij hik hil hjk hkl))).trans (zero_add (0 : ℝ))),
     fun j k hjr hkr hjk =>
      (((((congrArg₂ (· + ·) (congrArg₂ (· + ·) (aa r j k) (aa j r k)) (aa k r j)).trans
        (congrArg (· + _) (add_add_add_comm _ _ _ _))).trans (add_add_add_comm _ _ _ _)).trans
        (congrArg₂ (· + ·) (ha.2 j k hjr hkr hjk) (hb.2 j k hjr hkr hjk))).trans (zero_add (0 : ℝ)))⟩
  smul_mem' := fun c {a} ha =>
    let as (i j k : Fin N) : angleAt (c • a) i j k = c * angleAt a i j k :=
      dite (i ≠ j ∧ i ≠ k ∧ j ≠ k)
        (fun h => (dif_pos h).trans ((dite (j < k)
          (fun hjk => (dif_pos hjk).trans (congrArg (c * ·) (dif_pos hjk).symm))
          (fun hjk => (dif_neg hjk).trans (congrArg (c * ·) (dif_neg hjk).symm))).trans
          (congrArg (c * ·) (show angleAt a i j k = _ from dif_pos h).symm)))
        (fun h => (dif_neg h).trans ((mul_zero c).symm.trans (congrArg (c * ·) (show angleAt a i j k = 0 from dif_neg h).symm)))
    ⟨fun i j k l hij hik hil hjk hkl =>
      ((((congrArg₂ (· + ·) (congrArg₂ (· + ·) ((congrArg (χ i j k * ·) (as i j k)).trans (mul_left_comm _ _ _))
        ((congrArg (χ i k l * ·) (as i k l)).trans (mul_left_comm _ _ _)))
        ((congrArg (χ i l j * ·) (as i l j)).trans (mul_left_comm _ _ _))).trans
        (congrArg (· + _) (mul_add c _ _).symm)).trans (mul_add c _ _).symm).trans
        ((congrArg (c * ·) (ha.1 i j k l hij hik hil hjk hkl)).trans (mul_zero c))),
     fun j k hjr hkr hjk =>
      ((((congrArg₂ (· + ·) (congrArg₂ (· + ·) (as r j k) (as j r k)) (as k r j)).trans
        (congrArg (· + _) (mul_add c _ _).symm)).trans (mul_add c _ _).symm).trans
        ((congrArg (c * ·) (ha.2 j k hjr hkr hjk)).trans (mul_zero c)))⟩

/-- Non-linear sine-law test expression `(5)` for ordered four-tuple `(a, b, c, d')`. -/
noncomputable def sineRatioProd {N : ℕ} (θ : AngleData N) (a b c d' : Fin N) : ℝ :=
  (Real.sin (angleAt θ b a c) / Real.sin (angleAt θ b a d')) *
  (Real.sin (angleAt θ c a d') / Real.sin (angleAt θ c a b)) *
  (Real.sin (angleAt θ d' a b) / Real.sin (angleAt θ d' a c)) - 1

/-- Log sine ratio `y^a_{bc} = log sin θ_b(a, c) - log sin θ_c(a, b)`. -/
noncomputable def sineLogY {N : ℕ} (θ : AngleData N) (a b c : Fin N) : ℝ :=
  Real.log (Real.sin (angleAt θ b a c)) - Real.log (Real.sin (angleAt θ c a b))

/-- Logarithmic sine-law test `(F)`: `F(a; b, c, d') = y^a_{bc} + y^a_{cd'} + y^a_{d'b}`. -/
noncomputable def sineLogF {N : ℕ} (θ : AngleData N) (a b c d' : Fin N) : ℝ :=
  sineLogY θ a b c + sineLogY θ a c d' + sineLogY θ a d' b

/-- Canonical unordered edges `E = C(V, 2)`. -/
abbrev EdgeIdx (N : ℕ) := {e : Fin N × Fin N // e.1 < e.2}

/-- Canonical unordered triangles `T = C(V, 3)`. -/
abbrev TriIdx (N : ℕ) :=
  {t : Fin N × Fin N × Fin N // t.1 < t.2.1 ∧ t.2.1 < t.2.2}

/-- Canonical unordered four-sets `C(V, 4)`. -/
abbrev QuadIdx (N : ℕ) :=
  {q : Fin N × Fin N × Fin N × Fin N //
    q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2}

/-- Two non-base edge coordinates per triangle (`2 * |T|` total coordinates of `d`).
For `t = (i, j, k)` with `i < j < k`, the base edge is `(i, j)`;
`0` indexes edge `(j, k)` (opposite `i`) and `1` indexes edge `(i, k)` (opposite `j`). -/
abbrev TriCoord (N : ℕ) := TriIdx N × Fin 2

/-- Length-consistency linear operator `B : ℝ^E → ℝ^{2|T|}` defined by `(Bx)_{t,e} = x_e - x_{e_t}`. -/
def lengthDiffMap (N : ℕ) : (EdgeIdx N → ℝ) →ₗ[ℝ] (TriCoord N → ℝ) where
  toFun x c :=
    let i := c.1.1.1
    let j := c.1.1.2.1
    let k := c.1.1.2.2
    let base : EdgeIdx N := ⟨(i, j), c.1.2.1⟩
    if c.2 = 0 then
      x ⟨(j, k), c.1.2.2⟩ - x base
    else
      x ⟨(i, k), lt_trans c.1.2.1 c.1.2.2⟩ - x base
  map_add' x y := funext fun c => dite (c.2 = 0)
    (fun h => (if_pos h).trans ((add_sub_add_comm _ _ _ _).trans (congrArg₂ (· + ·) (if_pos h).symm (if_pos h).symm)))
    (fun h => (if_neg h).trans ((add_sub_add_comm _ _ _ _).trans (congrArg₂ (· + ·) (if_neg h).symm (if_neg h).symm)))
  map_smul' a x := funext fun c => dite (c.2 = 0)
    (fun h => (if_pos h).trans ((mul_sub a _ _).symm.trans (congrArg (a * ·) (if_pos h).symm)))
    (fun h => (if_neg h).trans ((mul_sub a _ _).symm.trans (congrArg (a * ·) (if_neg h).symm)))

/-- Log-sine difference vector `d(θ) ∈ ℝ^{2|T|}` with base edge `(i, j)` on triangle `(i, j, k)`. -/
noncomputable def logSineDiffVec {N : ℕ} (θ : AngleData N) : TriCoord N → ℝ :=
  fun c =>
    let i := c.1.1.1
    let j := c.1.1.2.1
    let k := c.1.1.2.2
    if c.2 = 0 then
      Real.log (Real.sin (angleAt θ i j k)) - Real.log (Real.sin (angleAt θ k i j))
    else
      Real.log (Real.sin (angleAt θ j i k)) - Real.log (Real.sin (angleAt θ k i j))

/-- A hub choice on an unordered four-set `q`: `h.2 : Fin 4` selects which sorted
vertex of `q` acts as hub `a`, with the other three ordered increasingly `(b, c, d')`. -/
abbrev HubSpec (N : ℕ) := QuadIdx N × Fin 4

/-- Ordered four-tuple `(a, b, c, d')` extracted from a `HubSpec`. -/
def hubTuple {N : ℕ} (h : HubSpec N) : Fin N × Fin N × Fin N × Fin N :=
  let v0 := h.1.1.1
  let v1 := h.1.1.2.1
  let v2 := h.1.1.2.2.1
  let v3 := h.1.1.2.2.2
  match h.2 with
  | ⟨0, _⟩ => (v0, v1, v2, v3)
  | ⟨1, _⟩ => (v1, v0, v2, v3)
  | ⟨2, _⟩ => (v2, v0, v1, v3)
  | ⟨3, _⟩ => (v3, v0, v1, v2)

/-- Coefficient of coordinate `c` in `y^a_{bc} = d_{abc,ac} - d_{abc,ab}` (expressed in
the base-edge coordinates `TriCoord N`). -/
def yCoeff {N : ℕ} (a b c : Fin N) (coord : TriCoord N) : ℝ :=
  let i := coord.1.1.1
  let j := coord.1.1.2.1
  let k := coord.1.1.2.2
  if (a = i ∨ a = j ∨ a = k) ∧ (b = i ∨ b = j ∨ b = k) ∧ (c = i ∨ c = j ∨ c = k) ∧
     a ≠ b ∧ a ≠ c ∧ b ≠ c then
    let pos_b : ℝ :=
      if coord.2 = 0 then (if b = i then 1 else 0) else (if b = j then 1 else 0)
    let pos_c : ℝ :=
      if coord.2 = 0 then (if c = i then 1 else 0) else (if c = j then 1 else 0)
    pos_b - pos_c
  else
    0

/-- Coefficient row in `ℝ^{2|T|}` for the logarithmic sine-law test `(F)` of `h : HubSpec N`. -/
def hubRow {N : ℕ} (h : HubSpec N) : TriCoord N → ℝ :=
  let t := hubTuple h
  fun coord =>
    yCoeff t.1 t.2.1 t.2.2.1 coord +
    yCoeff t.1 t.2.2.1 t.2.2.2 coord +
    yCoeff t.1 t.2.2.2 t.2.1 coord

/-- Real rank `r(Q)` of the hub-test rows `Q` in `ℝ^{2|T|}`. -/
noncomputable def testRank {N : ℕ} (Q : Finset (HubSpec N)) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ (hubRow '' (Q : Set (HubSpec N))))

/-- Whether angle table `θ` passes the hub test `h : HubSpec N`. -/
def PassesHubSpec {N : ℕ} (θ : AngleData N) (h : HubSpec N) : Prop :=
  let t := hubTuple h
  sineLogF θ t.1 t.2.1 t.2.2.1 t.2.2.2 = 0

/-- Explicit basis of `ker Bᵀ` in Theorem 2 for pivot `o` and star vertex `s ≠ o`:
first group `F(o; s, i, j)` for `i < j` in `W \ {s}`, plus second group
`F(i; o, j, k)` and `F(j; o, i, k)` for `i < j < k` in `W`. -/
def explicitBasisHubs {N : ℕ} (o s : Fin N) : Finset (HubSpec N) :=
  Finset.univ.filter fun h =>
    let t := hubTuple h
    let a := t.1
    let b := t.2.1
    let c := t.2.2.1
    let d' := t.2.2.2
    (a = o ∧ (b = s ∨ c = s ∨ d' = s)) ∨
    (a ≠ o ∧ (b = o ∨ c = o ∨ d' = o) ∧
      ((b ≠ o ∧ a < b) ∨ (c ≠ o ∧ a < c) ∨ (d' ≠ o ∧ a < d')))

/-- An ordering choice on each four-set: maps every `q : QuadIdx N` to a 4-tuple
whose components are a permutation of the four vertices of `q`. -/
def IsValidQuadOrdering {N : ℕ}
    (ord : QuadIdx N → Fin N × Fin N × Fin N × Fin N) : Prop :=
  ∀ q : QuadIdx N,
    let t := ord q
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
    t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 ∧
    ({t.1, t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin N)) = {q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2}

/-- Edges of the complete graph on `W = V \ {o}`. -/
abbrev WEdge {N : ℕ} (o : Fin N) :=
  {e : Fin N × Fin N // e.1 ≠ o ∧ e.2 ≠ o ∧ e.1 < e.2}

/-- Triangles of the complete graph on `W = V \ {o}`. -/
abbrev WTri {N : ℕ} (o : Fin N) :=
  {t : Fin N × Fin N × Fin N //
    t.1 ≠ o ∧ t.2.1 ≠ o ∧ t.2.2 ≠ o ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2}

/-- Oriented vertex-edge incidence map on `K_W` (`W = V \ {o}`). -/
def incMapW {N : ℕ} (o : Fin N) :
    (WEdge o → ℝ) →ₗ[ℝ] ({i : Fin N // i ≠ o} → ℝ) where
  toFun f v :=
    ∑ e : WEdge o,
      (if e.1.2 = v.1 then (1 : ℝ) else if e.1.1 = v.1 then -1 else 0) * f e
  map_add' f g :=
    funext fun v =>
      (Finset.sum_congr rfl fun e _ =>
        mul_add (if e.1.2 = v.1 then (1 : ℝ) else if e.1.1 = v.1 then -1 else 0) (f e) (g e)).trans
        Finset.sum_add_distrib
  map_smul' c f :=
    funext fun v =>
      (Finset.sum_congr rfl fun e _ =>
        mul_left_comm (if e.1.2 = v.1 then (1 : ℝ) else if e.1.1 = v.1 then -1 else 0) c (f e)).trans
        (Finset.mul_sum Finset.univ
          (fun e : WEdge o =>
            (if e.1.2 = v.1 then (1 : ℝ) else if e.1.1 = v.1 then -1 else 0) * f e) c).symm

/-- Real cycle space of `K_W` (kernel of its oriented vertex-edge incidence matrix). -/
def cycleSpaceW {N : ℕ} (o : Fin N) : Submodule ℝ (WEdge o → ℝ) :=
  LinearMap.ker (incMapW o)

/-- Oriented boundary vector of a triangle `t = (i, j, k)` (`i < j < k`) in `K_W`. -/
def triBoundaryW {N : ℕ} (o : Fin N) (t : WTri o) : WEdge o → ℝ :=
  fun e =>
    if e.1 = (t.1.1, t.1.2.1) then 1
    else if e.1 = (t.1.2.1, t.1.2.2) then 1
    else if e.1 = (t.1.1, t.1.2.2) then -1
    else 0

/-- Existence of a planar unit-vector fan at vertex `i` realizing all angles at `i`. -/
def HasFan {N : ℕ} (θ : AngleData N) (i : Fin N) : Prop :=
  ∃ u : {j : Fin N // j ≠ i} → ℝ × ℝ,
    (∀ j, normSq2 (u j) = 1) ∧
    (∀ j k, j ≠ k → dot2 (u j) (u k) = Real.cos (angleAt θ i j.1 k.1))

/-- Single-fan assumptions at pivot `o`: all triangle sums `(T)` plus a fan at `o`. -/
def SingleFanAssumptions {N : ℕ} (o : Fin N) (θ : AngleData N) : Prop :=
  IsValidAngleData θ ∧ SatisfiesT θ ∧ HasFan θ o

/-- Free triangle-angle coordinates when the entire fan at `o` and `(T)` are fixed:
one base angle `θ_i(o, j)` per edge `(i, j) ∈ WEdge o`, and two angles `(θ_i(j, k), θ_j(i, k))`
per triangle `(i, j, k) ∈ WTri o`. -/
abbrev FixedFanCoord {N : ℕ} (o : Fin N) := WEdge o ⊕ (WTri o × Fin 2)

/-- Open product of triangle angle domains for a fixed fan table `θ₀` at `o`. -/
def FixedFanOpenDomain {N : ℕ} (o : Fin N) (θ₀ : AngleData N) :
    Set (FixedFanCoord o → ℝ) :=
  {u |
    (∀ e : WEdge o, 0 < u (Sum.inl e) ∧ u (Sum.inl e) < Real.pi - angleAt θ₀ o e.1.1 e.1.2) ∧
    (∀ t : WTri o,
      0 < u (Sum.inr (t, 0)) ∧ 0 < u (Sum.inr (t, 1)) ∧
      u (Sum.inr (t, 0)) + u (Sum.inr (t, 1)) < Real.pi)}

/-- Reconstruct the full `AngleData N` table from fixed fan angles `θ₀` at `o` and
free coordinates `u : FixedFanCoord o → ℝ` subject to `(T)`. -/
noncomputable def fixedFanTable {N : ℕ} (o : Fin N) (θ₀ : AngleData N)
    (u : FixedFanCoord o → ℝ) : AngleData N :=
  fun t =>
    let a := t.1.1
    let b := t.1.2.1
    let c := t.1.2.2
    if ha : a = o then
      θ₀ t
    else if hb : b = o then
      have hco : c ≠ o := fun h => ne_of_lt t.2.2.2 (hb.trans h.symm)
      if hlt : a < c then
        u (Sum.inl ⟨(a, c), ha, hco, hlt⟩)
      else
        Real.pi - angleAt θ₀ o c a -
          u (Sum.inl ⟨(c, a), hco, ha, lt_of_le_of_ne (not_lt.mp hlt) t.2.2.1.symm⟩)
    else if hc : c = o then
      if hlt : a < b then
        u (Sum.inl ⟨(a, b), ha, hb, hlt⟩)
      else
        Real.pi - angleAt θ₀ o b a -
          u (Sum.inl ⟨(b, a), hb, ha, lt_of_le_of_ne (not_lt.mp hlt) t.2.1.symm⟩)
    else
      if h1 : a < b then
        u (Sum.inr (⟨(a, b, c), ha, hb, hc, h1, t.2.2.2⟩, 0))
      else if h2 : a < c then
        u (Sum.inr (⟨(b, a, c), hb, ha, hc, lt_of_le_of_ne (not_lt.mp h1) t.2.1.symm, h2⟩, 1))
      else
        Real.pi -
          u (Sum.inr (⟨(b, c, a), hb, hc, ha, t.2.2.2,
            lt_of_le_of_ne (not_lt.mp h2) t.2.2.1.symm⟩, 0)) -
          u (Sum.inr (⟨(b, c, a), hb, hc, ha, t.2.2.2,
            lt_of_le_of_ne (not_lt.mp h2) t.2.2.1.symm⟩, 1))

/-- Extract the free fixed-fan coordinates from an existing angle table `θ`. -/
def toFixedFanCoord {N : ℕ} (o : Fin N) (θ : AngleData N) : FixedFanCoord o → ℝ
  | Sum.inl e => angleAt θ e.1.1 o e.1.2
  | Sum.inr (t, 0) => angleAt θ t.1.1 t.1.2.1 t.1.2.2
  | Sum.inr (t, 1) => angleAt θ t.1.2.1 t.1.1 t.1.2.2

/-- Four-point branch code `Fin 4 → Fin 4`: `code i = i` denotes `*` (`s_i = 2π`),
and `code i = j ≠ i` denotes middle ray `j` (`s_i = 2 x_{ij}`). -/
abbrev BranchCode4 := Fin 4 → Fin 4

/-- Off-diagonal entry `x_{ij} = θ_i(k, l)` at `N = 4` for `{i, j, k, l} = Fin 4` (`0` if `i = j`). -/
def offDiagAngle4 (θ : AngleData 4) (i j : Fin 4) : ℝ :=
  if i = j then 0
  else
    let others := (Finset.univ.erase i).erase j
    ∑ k ∈ others, ∑ l ∈ others, if k < l then angleAt θ i k l else 0

/-- Local four-point branch equations for `code : BranchCode4`. -/
def SatisfiesBranchCode4 (code : BranchCode4) (θ : AngleData 4) : Prop :=
  ∀ i : Fin 4,
    (∑ j : Fin 4, offDiagAngle4 θ i j) =
      if code i = i then 2 * Real.pi else 2 * offDiagAngle4 θ i (code i)

/-- Whether a four-point branch code admits valid angles in `(0, π)` satisfying `(T)`. -/
def IsFeasibleCode4 (code : BranchCode4) : Prop :=
  ∃ θ : AngleData 4, IsValidAngleData θ ∧ SatisfiesT θ ∧ SatisfiesBranchCode4 code θ

/-- Homogeneous linear subspace for a four-point branch code together with all four equations `(T)`. -/
def BranchCodeHomSpace4 (code : BranchCode4) : Submodule ℝ (AngleData 4) where
  carrier :=
    {δ : AngleData 4 |
      (∀ i : Fin 4,
        (∑ j : Fin 4, offDiagAngle4 δ i j) =
          if code i = i then 0 else 2 * offDiagAngle4 δ i (code i)) ∧
      (∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
        angleAt δ i j k + angleAt δ j i k + angleAt δ k i j = 0)}
  zero_mem' :=
    let az (i j k : Fin 4) : angleAt (0 : AngleData 4) i j k = 0 :=
      dite (i ≠ j ∧ i ≠ k ∧ j ≠ k)
        (fun h => (dif_pos h).trans (dite (j < k) (fun hjk => dif_pos hjk) (fun hjk => dif_neg hjk)))
        (fun h => dif_neg h)
    let oz (i j : Fin 4) : offDiagAngle4 (0 : AngleData 4) i j = 0 :=
      dite (i = j) (fun h => if_pos h) (fun h => (if_neg h).trans
        (Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ =>
          dite (k < l) (fun hkl => (if_pos hkl).trans (az i k l)) (fun hkl => if_neg hkl)))
    ⟨fun i => (Finset.sum_eq_zero fun j _ => oz i j).trans (dite (code i = i) (fun h => (if_pos h).symm)
        (fun h => ((congrArg (2 * ·) (oz i (code i))).trans (mul_zero (2 : ℝ))).symm.trans (if_neg h).symm)),
     fun i j k _ _ _ => ((congrArg₂ (· + ·) (congrArg₂ (· + ·) (az i j k) (az j i k)) (az k i j)).trans
       (congrArg (· + (0 : ℝ)) (zero_add (0 : ℝ)))).trans (zero_add (0 : ℝ))⟩
  add_mem' := fun {a b} ha hb =>
    let aa (i j k : Fin 4) : angleAt (a + b) i j k = angleAt a i j k + angleAt b i j k :=
      dite (i ≠ j ∧ i ≠ k ∧ j ≠ k)
        (fun h => dite (j < k)
          (fun hjk => (show angleAt (a + b) i j k = (a + b) ⟨(i, j, k), h.1, h.2.1, hjk⟩ from (dif_pos h).trans (dif_pos hjk)).trans
            (congrArg₂ (· + ·) (show angleAt a i j k = _ from (dif_pos h).trans (dif_pos hjk)).symm
              (show angleAt b i j k = _ from (dif_pos h).trans (dif_pos hjk)).symm))
          (fun hjk => (show angleAt (a + b) i j k = (a + b) ⟨(i, k, j), h.2.1, h.1, lt_of_le_of_ne (not_lt.mp hjk) h.2.2.symm⟩ from (dif_pos h).trans (dif_neg hjk)).trans
            (congrArg₂ (· + ·) (show angleAt a i j k = _ from (dif_pos h).trans (dif_neg hjk)).symm
              (show angleAt b i j k = _ from (dif_pos h).trans (dif_neg hjk)).symm)))
        (fun h => (dif_neg h).trans ((zero_add (0 : ℝ)).symm.trans (congrArg₂ (· + ·) (show angleAt a i j k = 0 from dif_neg h).symm (show angleAt b i j k = 0 from dif_neg h).symm)))
    let oa (i j : Fin 4) : offDiagAngle4 (a + b) i j = offDiagAngle4 a i j + offDiagAngle4 b i j :=
      dite (i = j)
        (fun h => (if_pos h).trans ((zero_add (0 : ℝ)).symm.trans (congrArg₂ (· + ·) (if_pos h).symm (if_pos h).symm)))
        (fun h => (if_neg h).trans (((Finset.sum_congr rfl fun k _ => (Finset.sum_congr rfl fun l _ =>
          dite (k < l) (fun hkl => (if_pos hkl).trans ((aa i k l).trans (congrArg₂ (· + ·) (if_pos hkl).symm (if_pos hkl).symm)))
            (fun hkl => (if_neg hkl).trans ((zero_add (0 : ℝ)).symm.trans (congrArg₂ (· + ·) (if_neg hkl).symm (if_neg hkl).symm)))).trans
          Finset.sum_add_distrib).trans Finset.sum_add_distrib).trans (congrArg₂ (· + ·) (if_neg h).symm (if_neg h).symm)))
    ⟨fun i => ((Finset.sum_congr rfl fun j _ => oa i j).trans Finset.sum_add_distrib).trans
        ((congrArg₂ (· + ·) (ha.1 i) (hb.1 i)).trans (dite (code i = i)
          (fun h => (congrArg₂ (· + ·) (if_pos h) (if_pos h)).trans ((zero_add (0 : ℝ)).trans (if_pos h).symm))
          (fun h => (congrArg₂ (· + ·) (if_neg h) (if_neg h)).trans
            (((mul_add (2 : ℝ) _ _).symm.trans (congrArg (2 * ·) (oa i (code i)).symm)).trans (if_neg h).symm)))),
     fun i j k hij hik hjk => (((((congrArg₂ (· + ·) (congrArg₂ (· + ·) (aa i j k) (aa j i k)) (aa k i j)).trans
       (congrArg (· + _) (add_add_add_comm _ _ _ _))).trans (add_add_add_comm _ _ _ _)).trans
       (congrArg₂ (· + ·) (ha.2 i j k hij hik hjk) (hb.2 i j k hij hik hjk))).trans (zero_add (0 : ℝ)))⟩
  smul_mem' := fun c {a} ha =>
    let as (i j k : Fin 4) : angleAt (c • a) i j k = c * angleAt a i j k :=
      dite (i ≠ j ∧ i ≠ k ∧ j ≠ k)
        (fun h => (dif_pos h).trans ((dite (j < k)
          (fun hjk => (dif_pos hjk).trans (congrArg (c * ·) (dif_pos hjk).symm))
          (fun hjk => (dif_neg hjk).trans (congrArg (c * ·) (dif_neg hjk).symm))).trans (congrArg (c * ·) (show angleAt a i j k = _ from dif_pos h).symm)))
        (fun h => (dif_neg h).trans ((mul_zero c).symm.trans (congrArg (c * ·) (show angleAt a i j k = 0 from dif_neg h).symm)))
    let os (i j : Fin 4) : offDiagAngle4 (c • a) i j = c * offDiagAngle4 a i j :=
      dite (i = j) (fun h => (if_pos h).trans ((mul_zero c).symm.trans (congrArg (c * ·) (if_pos h).symm)))
        (fun h => (if_neg h).trans (((Finset.sum_congr rfl fun k _ => (Finset.sum_congr rfl fun l _ =>
          dite (k < l) (fun hkl => (if_pos hkl).trans ((as i k l).trans (congrArg (c * ·) (if_pos hkl).symm)))
            (fun hkl => (if_neg hkl).trans ((mul_zero c).symm.trans (congrArg (c * ·) (if_neg hkl).symm)))).trans
          (Finset.mul_sum _ _ c).symm).trans (Finset.mul_sum _ _ c).symm).trans (congrArg (c * ·) (if_neg h).symm)))
    ⟨fun i => ((Finset.sum_congr rfl fun j _ => os i j).trans (Finset.mul_sum _ _ c).symm).trans
        ((congrArg (c * ·) (ha.1 i)).trans (dite (code i = i)
          (fun h => (congrArg (c * ·) (if_pos h)).trans ((mul_zero c).trans (if_pos h).symm))
          (fun h => (congrArg (c * ·) (if_neg h)).trans
            (((mul_left_comm c (2 : ℝ) _).trans (congrArg (2 * ·) (os i (code i)).symm)).trans (if_neg h).symm)))),
     fun i j k hij hik hjk => ((((congrArg₂ (· + ·) (congrArg₂ (· + ·) (as i j k) (as j i k)) (as k i j)).trans
       (congrArg (· + _) (mul_add c _ _).symm)).trans (mul_add c _ _).symm).trans
       ((congrArg (c * ·) (ha.2 i j k hij hik hjk)).trans (mul_zero c)))⟩

/-- Real rank of the four-point branch code equations together with all four equations `(T)`. -/
noncomputable def branchCodeRank4 (code : BranchCode4) : ℕ :=
  12 - Module.finrank ℝ (BranchCodeHomSpace4 code)

/-- The seven realizable four-point reference branch codes (`2143, 3412, 4321, *111, 2*22, 33*3, 444*`
in 0-based `Fin 4` indexing). -/
def ReferenceCodes4 : Finset BranchCode4 :=
  { ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0],
    ![0, 0, 0, 0], ![1, 1, 1, 1], ![2, 2, 2, 2], ![3, 3, 3, 3] }

/-- Explicit `π/6` witness table from Theorem 3: rows `(1,2,1), (2,1,3), (3,1,2), (3,4,1)`
in units of `π/6` (code `3142` in 1-based indexing, `![2, 0, 3, 1]` in 0-based). -/
noncomputable def witnessTablePi6 : AngleData 4 :=
  fun t =>
    let unit := Real.pi / 6
    match t.1.1.1, t.1.2.1.1, t.1.2.2.1 with
    | 0, 1, 2 => 1 * unit
    | 0, 1, 3 => 2 * unit
    | 0, 2, 3 => 1 * unit
    | 1, 0, 2 => 2 * unit
    | 1, 0, 3 => 1 * unit
    | 1, 2, 3 => 3 * unit
    | 2, 0, 1 => 3 * unit
    | 2, 0, 3 => 1 * unit
    | 2, 1, 3 => 2 * unit
    | 3, 0, 1 => 3 * unit
    | 3, 0, 2 => 4 * unit
    | 3, 1, 2 => 1 * unit
    | _, _, _ => 0

/-- First four-point configuration of Theorem 1(4): `((0,0), (9,0), (0,9), (3,3))`. -/
def twinConfig1 : Fin 4 → ℝ × ℝ :=
  ![(0, 0), (9, 0), (0, 9), (3, 3)]

/-- Second four-point configuration of Theorem 1(4): `((0,0), (0,9), (3,3), (9,0))`. -/
def twinConfig2 : Fin 4 → ℝ × ℝ :=
  ![(0, 0), (0, 9), (3, 3), (9, 0)]

/-- Directed circular orientation at vertex `i` for distinct neighbors `a, b, c`:
true iff rays `(a, b, c)` appear in counterclockwise cyclic order around `p i`. -/
def IsCCWTripleAt {N : ℕ} (p : Fin N → ℝ × ℝ) (i a b c : Fin N) : Prop :=
  0 < chirotope p i a b + chirotope p i b c + chirotope p i c a

/-- Two configurations have identical directed circular neighbor lists at every vertex. -/
def SameCircularOrders {N : ℕ} (p q : Fin N → ℝ × ℝ) : Prop :=
  ∀ i a b c : Fin N, i ≠ a → i ≠ b → i ≠ c → a ≠ b → a ≠ c → b ≠ c →
    (IsCCWTripleAt p i a b c ↔ IsCCWTripleAt q i a b c)

/-- Four points in convex position with CCW cyclic hull order `(a, b, c, d')`. -/
def IsConvexCycle4 (p : Fin 4 → ℝ × ℝ) (a b c d' : Fin 4) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d' ∧ b ≠ c ∧ b ≠ d' ∧ c ≠ d' ∧
  0 < det2 (sub2 (p b) (p a)) (sub2 (p c) (p a)) ∧
  0 < det2 (sub2 (p c) (p b)) (sub2 (p d') (p b)) ∧
  0 < det2 (sub2 (p d') (p c)) (sub2 (p a) (p c)) ∧
  0 < det2 (sub2 (p a) (p d')) (sub2 (p b) (p d'))

/-- Four points form a convex quadrilateral (some CCW hull cycle exists). -/
def IsConvexQuad4 (p : Fin 4 → ℝ × ℝ) : Prop :=
  ∃ a b c d' : Fin 4, IsConvexCycle4 p a b c d'

/-- Vertex `v` is strictly separated by a line from all other points of `p` (extreme vertex). -/
def IsExtremeVertex {N : ℕ} (p : Fin N → ℝ × ℝ) (v : Fin N) : Prop :=
  ∃ ξ : ℝ × ℝ, ∀ y : Fin N, y ≠ v → 0 < dot2 ξ (sub2 (p y) (p v))

/-- Extreme vertex `v` has successive CCW bounding hull neighbors `u, w`:
the CCW sector from `u` to `w` at `v` is strictly less than `π` and strictly
contains every other ray. -/
def IsHullSector {N : ℕ} (p : Fin N → ℝ × ℝ) (v u w : Fin N) : Prop :=
  u ≠ v ∧ w ≠ v ∧ u ≠ w ∧
  0 < det2 (sub2 (p u) (p v)) (sub2 (p w) (p v)) ∧
  ∀ y : Fin N, y ≠ v → y ≠ u → y ≠ w →
    0 < det2 (sub2 (p u) (p v)) (sub2 (p y) (p v)) ∧
    0 < det2 (sub2 (p y) (p v)) (sub2 (p w) (p v))

/-- Semicircular fan order at `v`: a unit-vector fan realizing all angles at `v`
whose rays lie strictly in an open semicircle in strictly increasing CCW order `ord`. -/
def IsSemicircleFanOrder {N : ℕ} (θ : AngleData N) (v : Fin N)
    (ord : Fin (N - 1) ≃ {i : Fin N // i ≠ v}) : Prop :=
  ∃ u : {i : Fin N // i ≠ v} → ℝ × ℝ,
    (∀ i, normSq2 (u i) = 1) ∧
    (∀ i j, i ≠ j → dot2 (u i) (u j) = Real.cos (angleAt θ v i.1 j.1)) ∧
    (∀ a b : Fin (N - 1), a < b → 0 < det2 (u (ord a)) (u (ord b)))

/-- Lower comparison bound `L_i = |θ_i(v, j) - θ_i(v, k)|` of Theorem 4. -/
def lowerBoundM {N : ℕ} (θ : AngleData N) (v i j k : Fin N) : ℝ :=
  |angleAt θ i v j - angleAt θ i v k|

/-- Upper comparison bound `U_i = min(P_i + Q_i, 2π - P_i - Q_i)` of Theorem 4. -/
noncomputable def upperBoundM {N : ℕ} (θ : AngleData N) (v i j k : Fin N) : ℝ :=
  min (angleAt θ i v j + angleAt θ i v k)
      (2 * Real.pi - angleAt θ i v j - angleAt θ i v k)

/-- Middle comparison triple inequalities `(M)` for ordered triple `(a, b, c)` relative to `v`. -/
def SatisfiesM {N : ℕ} (θ : AngleData N) (v a b c : Fin N) : Prop :=
  lowerBoundM θ v a b c ≤ angleAt θ a b c ∧
  lowerBoundM θ v c a b ≤ angleAt θ c a b ∧
  upperBoundM θ v b a c ≤ angleAt θ b a c

/-- Undirected connectivity of a cross-edge set `E_b` across earlier (`< b`) and later (`> b`)
positions on the vertex set `{x : Fin (N - 1) // x ≠ b}`. -/
def IsConnectedCrossGraph {M : ℕ} (b : Fin M)
    (E : Finset (Fin M × Fin M)) : Prop :=
  (∀ e ∈ E, e.1 < b ∧ b < e.2) ∧
  ∀ x y : {z : Fin M // z ≠ b},
    Relation.ReflTransGen
      (fun u v : {z : Fin M // z ≠ b} => (u.1, v.1) ∈ E ∨ (v.1, u.1) ∈ E) x y

/-- Counterclockwise turn at vertex `i` from the reference ray to `j` to the reference ray
to `k`. For three noncollinear points it lies in `(0, 2π)` and is never `π`. -/
noncomputable def ccwTurn {N : ℕ} (p : Fin N → ℝ × ℝ) (i j k : Fin N) : ℝ :=
  if 0 < det2 (sub2 (p j) (p i)) (sub2 (p k) (p i)) then realizedAngle p i j k
  else 2 * Real.pi - realizedAngle p i j k

/-- `ray 0, ray 1, …` lists the `N - 1` reference rays at `i` in counterclockwise cyclic order,
repeating with period `N - 1`: every neighbor of `i` is listed, and within one period the
turn from any listed ray strictly increases along the list. -/
def IsRayCycle {N : ℕ} (p : Fin N → ℝ × ℝ) (i : Fin N) (ray : ℕ → Fin N) : Prop :=
  (∀ t, ray t ≠ i) ∧ (∀ t, ray (t + (N - 1)) = ray t) ∧
  (∀ j, j ≠ i → ∃ t, t < N - 1 ∧ ray t = j) ∧
  ∀ s t u, s < t → t < u → u < s + (N - 1) →
    ccwTurn p i (ray s) (ray t) < ccwTurn p i (ray s) (ray u)

/-- Sum of the `n` consecutive table angles at `i` from position `s` to `s + n` of `ray`. -/
def arcSum {N : ℕ} (θ : AngleData N) (i : Fin N) (ray : ℕ → Fin N) (s n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, angleAt θ i (ray (s + k)) (ray (s + k + 1))

/-- Adjacent-angle sums at `i` for a listing `ray` of the reference rays. If the gap after
position `g` exceeds `π`, cut there: in the linear order `g + 1, …, g + (N - 1)` each
nonconsecutive pair has the sum of the consecutive angles between its rays. If no gap exceeds
`π`, the consecutive angles sum to `2π`, and each cyclically nonadjacent pair has the
consecutive sum along its shorter reference path. -/
def SatisfiesAdjacentSums {N : ℕ} (p : Fin N → ℝ × ℝ) (θ : AngleData N) (i : Fin N)
    (ray : ℕ → Fin N) : Prop :=
  (∀ g, Real.pi < ccwTurn p i (ray g) (ray (g + 1)) →
    ∀ s t, g < s → s + 1 < t → t ≤ g + (N - 1) →
      angleAt θ i (ray s) (ray t) = arcSum θ i ray s (t - s)) ∧
  ((∀ g, ¬ Real.pi < ccwTurn p i (ray g) (ray (g + 1))) →
    arcSum θ i ray 0 (N - 1) = 2 * Real.pi ∧
    ∀ s n, 2 ≤ n → n + 2 ≤ N - 1 →
      ccwTurn p i (ray s) (ray (s + n)) < ccwTurn p i (ray (s + n)) (ray s) →
      angleAt θ i (ray s) (ray (s + n)) = arcSum θ i ray s n)

end PlanarAngleRealizability
