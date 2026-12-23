module

public import PlanarAngleRealizability.SingleFan
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Data.Fintype.Perm

@[expose] public section

/-!
# Uniform Hub Budgets on Four-Sets (Theorem 3, Part 1)

Proves `theorem3_uniform_hub_budgets` (`C6`) for `N ≥ 4`:
- linear matroid / Rado selection lemma (`rado_linear_selection`),
- `S_N` permutation symmetry on `TriCoord N` and `HubSpec N` giving `R * |J| ≤ C(N, 4) * dim D_J`,
- exact maximum rank `min R (k * C(N, 4))` for collections with at most `k` hubs on each four-set,
  `k ∈ {1, 2, 3, 4}`,
- exact cutoffs `3` (`N = 4, 5`), `2` (`6 ≤ N ≤ 9`), `1` (`N ≥ 10`),
- full rank `R` of every collection with at least 3 hubs on each four-set, via `hubRow (q, 0) -
  hubRow (q, 1) + hubRow (q, 2) - hubRow (q, 3) = 0`,
- a collection with exactly 2 hubs on each four-set and rank below `R`, for every `N ≥ 4`.
-/

open scoped BigOperators

namespace PlanarAngleRealizability

/-! ### Linear Matroid / Rado Selection Lemma -/

/-- Rado linear selection lemma: given `n` finite sets `L i` in a finite-dimensional real vector space `V`,
if for every subset `I ⊆ Fin n` we have `|I| ≤ finrank (span (⋃ i ∈ I, L i))`, then there exists
a linearly independent system of distinct representatives `f : Fin n → V` with `f i ∈ L i`. -/
lemma rado_linear_selection :
    ∀ (n : ℕ) {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      (L : Fin n → Finset V),
      (∀ I : Finset (Fin n),
        I.card ≤ Module.finrank ℝ (Submodule.span ℝ (⋃ i ∈ I, (L i : Set V)))) →
      ∃ f : Fin n → V, (∀ i : Fin n, f i ∈ L i) ∧ LinearIndependent ℝ f := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ _ L hcond
    classical
    by_cases hn0 : n = 0
    · subst hn0
      exact ⟨Fin.elim0, fun i => Fin.elim0 i, linearIndependent_empty_type⟩
    by_cases hn1 : n = 1
    · subst hn1
      have h1 := hcond Finset.univ
      rw [Finset.card_univ, Fintype.card_fin] at h1
      have hne_bot : Submodule.span ℝ (⋃ i ∈ (Finset.univ : Finset (Fin 1)), (L i : Set V)) ≠ ⊥ := by
        intro hbot; rw [hbot, finrank_bot] at h1; omega
      have hex : ∃ v ∈ L 0, v ≠ 0 := by
        by_contra hall
        push_neg at hall
        apply hne_bot
        rw [Submodule.span_eq_bot]
        intro v hv
        simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Finset.mem_coe] at hv
        obtain ⟨i, hi⟩ := hv
        fin_cases i
        exact hall v hi
      obtain ⟨v, hvL, hv0⟩ := hex
      refine ⟨fun _ => v, fun i => by fin_cases i; exact hvL, ?_⟩
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      fin_cases i
      simp only [Fin.sum_univ_one] at hg
      exact (smul_eq_zero.mp hg).resolve_right hv0
    -- Case n ≥ 2: check if there is a tight nonempty proper subset I
    have hn2 : 2 ≤ n := by omega
    let spanOf : Finset (Fin n) → Submodule ℝ V :=
      fun I => Submodule.span ℝ (⋃ i ∈ I, (L i : Set V))
    by_cases htight : ∃ I : Finset (Fin n), I.Nonempty ∧ I ≠ Finset.univ ∧
        Module.finrank ℝ (spanOf I) = I.card
    · -- Case A: tight nonempty proper subset I
      obtain ⟨I, hIne, hIproper, hIdim⟩ := htight
      let k := I.card
      let m := Iᶜ.card
      have hkm : k + m = n := by
        dsimp only [k, m]
        have := Finset.card_add_card_compl I
        rwa [Fintype.card_fin] at this
      have hk_pos : 0 < k := Finset.card_pos.mpr hIne
      have hk_lt : k < n := by
        have h1 : I.card < (Finset.univ : Finset (Fin n)).card :=
          Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hIproper)
        rw [Finset.card_univ, Fintype.card_fin] at h1
        exact h1
      have hm_pos : 0 < m := by omega
      have hm_lt : m < n := by omega
      let eI : Fin k ≃ (I : Finset (Fin n)) := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
      let eIc : Fin m ≃ (Iᶜ : Finset (Fin n)) := (Fintype.equivFinOfCardEq (Fintype.card_coe Iᶜ)).symm
      -- Apply IH to I in V
      have hcondI : ∀ J : Finset (Fin k),
          J.card ≤ Module.finrank ℝ (Submodule.span ℝ (⋃ j ∈ J, (L (eI j).1 : Set V))) := by
        intro J
        let J' : Finset (Fin n) := J.image (fun j => (eI j).1)
        have hcardJ : J'.card = J.card :=
          Finset.card_image_of_injective J (fun a b h => eI.injective (Subtype.ext h))
        have hunion : (⋃ j ∈ J, (L (eI j).1 : Set V)) = ⋃ i ∈ J', (L i : Set V) := by
          ext v; simp [J']
        rw [← hcardJ, hunion]
        exact hcond J'
      obtain ⟨fI, hfI_mem, hfI_li⟩ := ih k hk_lt (fun j => L (eI j).1) hcondI
      -- Span of fI equals spanOf I (same finrank k and ≤ spanOf I)
      have hfI_span : Submodule.span ℝ (Set.range fI) = spanOf I := by
        apply Submodule.eq_of_le_of_finrank_eq
        · rw [Submodule.span_le]
          rintro _ ⟨j, rfl⟩
          apply Submodule.subset_span
          simp only [Set.mem_iUnion, Finset.mem_coe]
          exact ⟨(eI j).1, (eI j).2, hfI_mem j⟩
        · rw [finrank_span_eq_card hfI_li, Fintype.card_fin, hIdim]
      -- Quotient by W := spanOf I and apply IH to Iᶜ in V ⧸ W
      set W := spanOf I
      let π : V →ₗ[ℝ] (V ⧸ W) := W.mkQ
      have hcondIc : ∀ J : Finset (Fin m),
          J.card ≤ Module.finrank ℝ (Submodule.span ℝ (⋃ j ∈ J, ((L (eIc j).1).image π : Set (V ⧸ W)))) := by
        intro J
        let J' : Finset (Fin n) := J.image (fun j => (eIc j).1)
        have hcardJ : J'.card = J.card :=
          Finset.card_image_of_injective J (fun a b h => eIc.injective (Subtype.ext h))
        have hdisj : Disjoint J' I := by
          rw [Finset.disjoint_left]
          intro x hx
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
          exact (Finset.mem_compl.mp (eIc j).2)
        have hcard_union : (J' ∪ I).card = J.card + k := by
          rw [Finset.card_union_of_disjoint hdisj, hcardJ]
        have hspan_img : Submodule.span ℝ (⋃ j ∈ J, ((L (eIc j).1).image π : Set (V ⧸ W))) =
            (spanOf (J' ∪ I)).map π := by
          have hun : (⋃ j ∈ J, ((L (eIc j).1).image π : Set (V ⧸ W))) =
              π '' (⋃ i ∈ J', (L i : Set V)) := by
            ext y
            simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_image, Set.mem_image, J']
            constructor
            · rintro ⟨j, hj, x, hx, rfl⟩
              exact ⟨x, ⟨(eIc j).1, ⟨j, hj, rfl⟩, hx⟩, rfl⟩
            · rintro ⟨x, ⟨_, ⟨j, hj, rfl⟩, hx⟩, rfl⟩
              exact ⟨j, hj, x, hx, rfl⟩
          rw [hun, ← Submodule.map_span]
          have hsup : spanOf (J' ∪ I) = spanOf J' ⊔ W := by
            dsimp only [spanOf, W]
            rw [← Submodule.span_union]
            congr 1; ext v; simp [Finset.mem_union, or_and_right, exists_or]
          rw [hsup, Submodule.map_sup]
          have hW0 : W.map π = ⊥ := by
            rw [eq_bot_iff]
            rintro _ ⟨v, hv, rfl⟩
            exact (Submodule.Quotient.mk_eq_zero W).mpr hv
          rw [hW0, sup_bot_eq]
        rw [hspan_img]
        have hrn := LinearMap.finrank_range_add_finrank_ker (π.domRestrict (spanOf (J' ∪ I)))
        have hrange_eq : LinearMap.range (π.domRestrict (spanOf (J' ∪ I))) = (spanOf (J' ∪ I)).map π := by
          ext y; simp [Submodule.mem_map]
        have hker_le : Module.finrank ℝ (LinearMap.ker (π.domRestrict (spanOf (J' ∪ I)))) ≤ Module.finrank ℝ W := by
          let toW : LinearMap.ker (π.domRestrict (spanOf (J' ∪ I))) →ₗ[ℝ] W :=
            { toFun := fun x => ⟨x.1.1, by
                have h0 : π x.1.1 = 0 := x.2
                exact (Submodule.Quotient.mk_eq_zero W).mp h0⟩
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          have htoW_inj : Function.Injective toW := fun a b h =>
            Subtype.ext (Subtype.ext (congrArg (fun z : W => z.1) h))
          exact LinearMap.finrank_le_finrank_of_injective htoW_inj
        rw [hrange_eq] at hrn
        have htot := hcond (J' ∪ I)
        rw [hcard_union] at htot
        dsimp only [spanOf, k] at hrn htot hIdim hker_le ⊢
        omega
      obtain ⟨gQ, hgQ_mem, hgQ_li⟩ := ih m hm_lt (fun j => (L (eIc j).1).image π) hcondIc
      have hg_lift : ∀ j : Fin m, ∃ v ∈ L (eIc j).1, π v = gQ j := fun j =>
        Finset.mem_image.mp (hgQ_mem j)
      choose fIc hfIc_mem hfIc_pi using hg_lift
      -- Glue fI and fIc into f : Fin n → V
      let f : Fin n → V := fun i =>
        if h : i ∈ I then fI (eI.symm ⟨i, h⟩) else fIc (eIc.symm ⟨i, Finset.mem_compl.mpr h⟩)
      refine ⟨f, ?_, ?_⟩
      · intro i; dsimp only [f]
        split_ifs with h
        · have h1 := hfI_mem (eI.symm ⟨i, h⟩); simpa using h1
        · have h1 := hfIc_mem (eIc.symm ⟨i, Finset.mem_compl.mpr h⟩); simpa using h1
      · rw [Fintype.linearIndependent_iff]
        intro c hc
        -- Apply π to hc: terms in I vanish (since fI ∈ W = ker π), leaving ∑_{Iᶜ} c_i gQ = 0!
        have hpi0 : ∑ j : Fin m, c (eIc j).1 • gQ j = 0 := by
          have h1 := congrArg π hc
          rw [map_zero, map_sum] at h1
          have hsplit : ∑ i : Fin n, π (c i • f i) =
              ∑ i ∈ I, π (c i • f i) + ∑ i ∈ Iᶜ, π (c i • f i) :=
            (Finset.sum_add_sum_compl I (fun i => π (c i • f i))).symm
          rw [hsplit] at h1
          have hI0 : ∑ i ∈ I, π (c i • f i) = 0 := by
            apply Finset.sum_eq_zero; intro i hi
            rw [map_smul]
            have hf_in : f i ∈ W := by
              simp only [f, dif_pos hi]
              rw [← hfI_span]; exact Submodule.subset_span ⟨_, rfl⟩
            change c i • W.mkQ (f i) = 0
            rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr hf_in, smul_zero]
          rw [hI0, zero_add] at h1
          have hIc_eq : ∑ i ∈ Iᶜ, π (c i • f i) = ∑ j : Fin m, c (eIc j).1 • gQ j := by
            rw [← Finset.sum_coe_sort Iᶜ]
            refine Fintype.sum_equiv eIc.symm _ _ fun x => ?_
            have hnot : x.1 ∉ I := Finset.mem_compl.mp x.2
            simp only [f, dif_neg hnot, map_smul]
            have heq : (eIc (eIc.symm x)).1 = x.1 := by simp
            rw [heq, hfIc_pi (eIc.symm x)]
          rwa [hIc_eq] at h1
        have hcIc : ∀ j : Fin m, c (eIc j).1 = 0 := Fintype.linearIndependent_iff.mp hgQ_li _ hpi0
        have hcI : ∀ j : Fin k, c (eI j).1 = 0 := by
          apply Fintype.linearIndependent_iff.mp hfI_li
          have hsplit : ∑ i : Fin n, c i • f i =
              ∑ i ∈ I, c i • f i + ∑ i ∈ Iᶜ, c i • f i :=
            (Finset.sum_add_sum_compl I (fun i => c i • f i)).symm
          rw [hsplit] at hc
          have hIc0 : ∑ i ∈ Iᶜ, c i • f i = 0 := by
            apply Finset.sum_eq_zero; intro i hi
            have hc0 := hcIc (eIc.symm ⟨i, hi⟩)
            have heq : (eIc (eIc.symm ⟨i, hi⟩)).1 = i := by simp
            rw [heq] at hc0; rw [hc0, zero_smul]
          rw [hIc0, add_zero] at hc
          have hI_eq : ∑ i ∈ I, c i • f i = ∑ j : Fin k, c (eI j).1 • fI j := by
            rw [← Finset.sum_coe_sort I]
            refine Fintype.sum_equiv eI.symm _ _ fun x => ?_
            simp only [f, dif_pos x.2]
            have heq : (eI (eI.symm x)).1 = x.1 := by simp
            rw [heq]
          rwa [hI_eq] at hc
        intro i
        by_cases hi : i ∈ I
        · have := hcI (eI.symm ⟨i, hi⟩); simpa using this
        · have := hcIc (eIc.symm ⟨i, Finset.mem_compl.mpr hi⟩); simpa using this
    · -- Case B: every nonempty proper subset I has strict inequality I.card + 1 ≤ finrank (spanOf I)!
      push_neg at htight
      have hstrict : ∀ I : Finset (Fin n), I.Nonempty → I ≠ Finset.univ →
          I.card + 1 ≤ Module.finrank ℝ (spanOf I) := by
        intro I hIne hIprop
        have hge := hcond I
        have hne := htight I hIne hIprop
        dsimp only [spanOf] at hne ⊢
        omega
      let i0 : Fin n := ⟨0, by omega⟩
      have h1 := hcond {i0}
      rw [Finset.card_singleton] at h1
      have hne_bot : spanOf {i0} ≠ ⊥ := by
        intro hbot; dsimp only [spanOf] at hbot; rw [hbot, finrank_bot] at h1; omega
      have hex : ∃ v₀ ∈ L i0, v₀ ≠ 0 := by
        by_contra hall; push_neg at hall
        apply hne_bot; rw [Submodule.span_eq_bot]
        intro v hv; simp only [Set.mem_iUnion, Finset.mem_singleton, Finset.mem_coe] at hv
        obtain ⟨i, rfl, hvi⟩ := hv; exact hall v hvi
      obtain ⟨v₀, hv₀L, hv₀ne⟩ := hex
      set W : Submodule ℝ V := Submodule.span ℝ {v₀}
      have hWdim : Module.finrank ℝ W = 1 := finrank_span_singleton hv₀ne
      let π : V →ₗ[ℝ] (V ⧸ W) := W.mkQ
      let rest : Finset (Fin n) := Finset.univ.erase i0
      have hrest_card : rest.card = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
      let eR : Fin (n - 1) ≃ rest := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hrest_card])).symm
      have hcondR : ∀ J : Finset (Fin (n - 1)),
          J.card ≤ Module.finrank ℝ (Submodule.span ℝ (⋃ j ∈ J, ((L (eR j).1).image π : Set (V ⧸ W)))) := by
        intro J
        by_cases hJe : J = ∅
        · subst hJe; simp
        have hJne : J.Nonempty := Finset.nonempty_iff_ne_empty.mpr hJe
        let J' : Finset (Fin n) := J.image (fun j => (eR j).1)
        have hcardJ : J'.card = J.card :=
          Finset.card_image_of_injective J (fun a b h => eR.injective (Subtype.ext h))
        have hJ'ne : J'.Nonempty := hJne.image _
        have hJ'prop : J' ≠ Finset.univ := by
          intro hu
          have hi0_mem : i0 ∈ J' := hu.symm ▸ Finset.mem_univ i0
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hi0_mem
          exact (Finset.mem_erase.mp (eR j).2).1 hj
        have hstr := hstrict J' hJ'ne hJ'prop
        have hun : (⋃ j ∈ J, ((L (eR j).1).image π : Set (V ⧸ W))) =
            π '' (⋃ i ∈ J', (L i : Set V)) := by
          ext y
          simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_image, Set.mem_image, J']
          constructor
          · rintro ⟨j, hj, x, hx, rfl⟩
            exact ⟨x, ⟨(eR j).1, ⟨j, hj, rfl⟩, hx⟩, rfl⟩
          · rintro ⟨x, ⟨_, ⟨j, hj, rfl⟩, hx⟩, rfl⟩
            exact ⟨j, hj, x, hx, rfl⟩
        rw [hun, ← Submodule.map_span]
        have hrn := LinearMap.finrank_range_add_finrank_ker (π.domRestrict (spanOf J'))
        have hrange_eq : LinearMap.range (π.domRestrict (spanOf J')) = (spanOf J').map π := by
          ext y; simp [Submodule.mem_map]
        have hker_le : Module.finrank ℝ (LinearMap.ker (π.domRestrict (spanOf J'))) ≤ 1 := by
          rw [← hWdim]
          let toW : LinearMap.ker (π.domRestrict (spanOf J')) →ₗ[ℝ] W :=
            { toFun := fun x => ⟨x.1.1, (Submodule.Quotient.mk_eq_zero W).mp x.2⟩
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          exact LinearMap.finrank_le_finrank_of_injective (f := toW) (fun a b h =>
            Subtype.ext (Subtype.ext (congrArg (fun z : W => z.1) h)))
        rw [hrange_eq] at hrn
        dsimp only [spanOf] at hrn hstr hker_le ⊢
        omega
      obtain ⟨gQ, hgQ_mem, hgQ_li⟩ := ih (n - 1) (by omega) (fun j => (L (eR j).1).image π) hcondR
      have hg_lift : ∀ j : Fin (n - 1), ∃ v ∈ L (eR j).1, π v = gQ j := fun j =>
        Finset.mem_image.mp (hgQ_mem j)
      choose fR hfR_mem hfR_pi using hg_lift
      let f : Fin n → V := fun i =>
        if h : i = i0 then v₀ else fR (eR.symm ⟨i, Finset.mem_erase.mpr ⟨h, Finset.mem_univ i⟩⟩)
      refine ⟨f, ?_, ?_⟩
      · intro i; dsimp only [f]
        split_ifs with h
        · subst h; exact hv₀L
        · have h1 := hfR_mem (eR.symm ⟨i, Finset.mem_erase.mpr ⟨h, Finset.mem_univ i⟩⟩); simpa using h1
      · rw [Fintype.linearIndependent_iff]
        intro c hc
        have hpi0 : ∑ j : Fin (n - 1), c (eR j).1 • gQ j = 0 := by
          have h1 := congrArg π hc
          rw [map_zero, map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)] at h1
          have hv0_ker : π (c i0 • f i0) = 0 := by
            simp only [f, dif_pos rfl, map_smul]
            have hm : v₀ ∈ W := Submodule.subset_span (Set.mem_singleton v₀)
            change c i0 • W.mkQ v₀ = 0
            rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr hm, smul_zero]
          rw [hv0_ker, zero_add] at h1
          have hR_eq : ∑ i ∈ rest, π (c i • f i) = ∑ j : Fin (n - 1), c (eR j).1 • gQ j := by
            rw [← Finset.sum_coe_sort rest]
            refine Fintype.sum_equiv eR.symm _ _ fun x => ?_
            have hne : x.1 ≠ i0 := (Finset.mem_erase.mp x.2).1
            simp only [f, dif_neg hne, map_smul]
            have heq : (eR (eR.symm x)).1 = x.1 := by simp
            rw [heq, hfR_pi (eR.symm x)]
          rwa [hR_eq] at h1
        have hcR : ∀ j : Fin (n - 1), c (eR j).1 = 0 := Fintype.linearIndependent_iff.mp hgQ_li _ hpi0
        have hc0 : c i0 = 0 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)] at hc
          have hsum0 : ∑ i ∈ rest, c i • f i = 0 := by
            apply Finset.sum_eq_zero; intro i hi
            have hc' := hcR (eR.symm ⟨i, hi⟩)
            have heq : (eR (eR.symm ⟨i, hi⟩)).1 = i := by simp
            rw [heq] at hc'; rw [hc', zero_smul]
          rw [hsum0, add_zero] at hc
          simp only [f, dif_pos rfl] at hc
          exact (smul_eq_zero.mp hc).resolve_right hv₀ne
        intro i
        by_cases hi : i = i0
        · subst hi; exact hc0
        · have := hcR (eR.symm ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩); simpa using this

/-! ### `S_N` Permutation Symmetry on `TriCoord N` and `HubSpec N` -/

/-- Action of a permutation `σ : Equiv.Perm (Fin N)` on `QuadIdx N` (sorting the image 4-set). -/
def permQuad {N : ℕ} (σ : Equiv.Perm (Fin N)) (q : QuadIdx N) : QuadIdx N :=
  let S : Finset (Fin N) := {σ q.1.1, σ q.1.2.1, σ q.1.2.2.1, σ q.1.2.2.2}
  have hcard : S.card = 4 := by
    have h12 : σ q.1.1 ≠ σ q.1.2.1 := σ.injective.ne (ne_of_lt q.2.1)
    have h13 : σ q.1.1 ≠ σ q.1.2.2.1 := σ.injective.ne (ne_of_lt (lt_trans q.2.1 q.2.2.1))
    have h14 : σ q.1.1 ≠ σ q.1.2.2.2 := σ.injective.ne (ne_of_lt (lt_trans (lt_trans q.2.1 q.2.2.1) q.2.2.2))
    have h23 : σ q.1.2.1 ≠ σ q.1.2.2.1 := σ.injective.ne (ne_of_lt q.2.2.1)
    have h24 : σ q.1.2.1 ≠ σ q.1.2.2.2 := σ.injective.ne (ne_of_lt (lt_trans q.2.2.1 q.2.2.2))
    have h34 : σ q.1.2.2.1 ≠ σ q.1.2.2.2 := σ.injective.ne (ne_of_lt q.2.2.2)
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
        Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_pair h34]
  let e := S.orderEmbOfFin hcard
  ⟨(e 0, e 1, e 2, e 3), e.strictMono (by decide), e.strictMono (by decide), e.strictMono (by decide)⟩

/-- Action of `σ : Equiv.Perm (Fin N)` on `HubSpec N` (preserving the hub vertex under `σ`). -/
def permHub {N : ℕ} (σ : Equiv.Perm (Fin N)) (h : HubSpec N) : HubSpec N :=
  let t := hubTuple h
  have hd := hubTuple_distinct h
  mkHubSpec (σ t.1) (σ t.2.1) (σ t.2.2.1) (σ t.2.2.2)
    (σ.injective.ne hd.1) (σ.injective.ne hd.2.1) (σ.injective.ne hd.2.2.1)
    (σ.injective.ne hd.2.2.2.1) (σ.injective.ne hd.2.2.2.2.1) (σ.injective.ne hd.2.2.2.2.2.1)

private lemma quadIdx_eq_of_finset_eq {N : ℕ} {q1 q2 : QuadIdx N}
    (hS : ({q1.1.1, q1.1.2.1, q1.1.2.2.1, q1.1.2.2.2} : Finset (Fin N)) =
      {q2.1.1, q2.1.2.1, q2.1.2.2.1, q2.1.2.2.2}) : q1 = q2 := by
  apply Subtype.ext
  let m1 : Fin 4 → Fin N := ![q1.1.1, q1.1.2.1, q1.1.2.2.1, q1.1.2.2.2]
  let m2 : Fin 4 → Fin N := ![q2.1.1, q2.1.2.1, q2.1.2.2.1, q2.1.2.2.2]
  have hm1 : StrictMono m1 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two,
        show ((3 : Fin 4) : ℕ) = 3 from rfl] at hij <;>
      try omega
    all_goals
      dsimp only [m1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      first | exact q1.2.1 | exact q1.2.2.1 | exact q1.2.2.2 |
        exact lt_trans q1.2.1 q1.2.2.1 | exact lt_trans q1.2.2.1 q1.2.2.2 |
        exact lt_trans (lt_trans q1.2.1 q1.2.2.1) q1.2.2.2
  have hm2 : StrictMono m2 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two,
        show ((3 : Fin 4) : ℕ) = 3 from rfl] at hij <;>
      try omega
    all_goals
      dsimp only [m2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      first | exact q2.2.1 | exact q2.2.2.1 | exact q2.2.2.2 |
        exact lt_trans q2.2.1 q2.2.2.1 | exact lt_trans q2.2.2.1 q2.2.2.2 |
        exact lt_trans (lt_trans q2.2.1 q2.2.2.1) q2.2.2.2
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
    change u ∈ Set.range (![q1.1.1, q1.1.2.1, q1.1.2.2.1, q1.1.2.2.2] : Fin 4 → Fin N) ↔
      u ∈ Set.range (![q2.1.1, q2.1.2.1, q2.1.2.2.1, q2.1.2.2.2] : Fin 4 → Fin N)
    rw [hrange_eq, hrange_eq, hS]
  have heq := (StrictMono.range_inj_of_wellFoundedLT hm1 hm2).mp hr
  exact Prod.ext (congrFun heq 0) (Prod.ext (congrFun heq 1) (Prod.ext (congrFun heq 2) (congrFun heq 3)))

private lemma permQuad_finset {N : ℕ} (σ : Equiv.Perm (Fin N)) (q : QuadIdx N) :
    ({(permQuad σ q).1.1, (permQuad σ q).1.2.1, (permQuad σ q).1.2.2.1,
      (permQuad σ q).1.2.2.2} : Finset (Fin N)) =
      {σ q.1.1, σ q.1.2.1, σ q.1.2.2.1, σ q.1.2.2.2} := by
  dsimp only [permQuad]
  set S : Finset (Fin N) := {σ q.1.1, σ q.1.2.1, σ q.1.2.2.1, σ q.1.2.2.2}
  have hcard : S.card = 4 := by
    have h12 : σ q.1.1 ≠ σ q.1.2.1 := σ.injective.ne (ne_of_lt q.2.1)
    have h13 : σ q.1.1 ≠ σ q.1.2.2.1 := σ.injective.ne (ne_of_lt (lt_trans q.2.1 q.2.2.1))
    have h14 : σ q.1.1 ≠ σ q.1.2.2.2 := σ.injective.ne (ne_of_lt (lt_trans (lt_trans q.2.1 q.2.2.1) q.2.2.2))
    have h23 : σ q.1.2.1 ≠ σ q.1.2.2.1 := σ.injective.ne (ne_of_lt q.2.2.1)
    have h24 : σ q.1.2.1 ≠ σ q.1.2.2.2 := σ.injective.ne (ne_of_lt (lt_trans q.2.2.1 q.2.2.2))
    have h34 : σ q.1.2.2.1 ≠ σ q.1.2.2.2 := σ.injective.ne (ne_of_lt q.2.2.2)
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
        Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_pair h34]
  ext u
  constructor
  · intro hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact Finset.orderEmbOfFin_mem S hcard 0
    · exact Finset.orderEmbOfFin_mem S hcard 1
    · exact Finset.orderEmbOfFin_mem S hcard 2
    · exact Finset.orderEmbOfFin_mem S hcard 3
  · intro hu
    have hr : u ∈ Set.range (S.orderEmbOfFin hcard) := by
      rw [Finset.range_orderEmbOfFin]; exact hu
    obtain ⟨k, hk⟩ := hr
    simp only [Finset.mem_insert, Finset.mem_singleton]
    dsimp only [S] at hk
    fin_cases k <;> simp [hk.symm]

lemma permHub_fst {N : ℕ} (σ : Equiv.Perm (Fin N)) (h : HubSpec N) :
    (permHub σ h).1 = permQuad σ h.1 := by
  have hq4 : ∀ q : QuadIdx N, ∀ x : HubSpec N, x.1 = q →
      ({(hubTuple x).1, (hubTuple x).2.1, (hubTuple x).2.2.1, (hubTuple x).2.2.2} : Finset (Fin N)) =
      {q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2} := by
    intro q ⟨q', idx⟩ hq; subst hq
    fin_cases idx <;> ext u <;> simp only [hubTuple, Finset.mem_insert, Finset.mem_singleton] <;>
      (constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp)
  have hset1 : ({(permHub σ h).1.1.1, (permHub σ h).1.1.2.1, (permHub σ h).1.1.2.2.1,
      (permHub σ h).1.1.2.2.2} : Finset (Fin N)) =
      {σ h.1.1.1, σ h.1.1.2.1, σ h.1.1.2.2.1, σ h.1.1.2.2.2} := by
    rw [← hq4 (permHub σ h).1 (permHub σ h) rfl]
    have hd := hubTuple_distinct h
    have ht := hubTuple_mkHubSpec (σ.injective.ne hd.1) (σ.injective.ne hd.2.1) (σ.injective.ne hd.2.2.1)
      (σ.injective.ne hd.2.2.2.1) (σ.injective.ne hd.2.2.2.2.1) (σ.injective.ne hd.2.2.2.2.2.1)
    have h4 : ({(hubTuple h).1, (hubTuple h).2.1, (hubTuple h).2.2.1, (hubTuple h).2.2.2} : Finset (Fin N)) =
        {h.1.1.1, h.1.1.2.1, h.1.1.2.2.1, h.1.1.2.2.2} := hq4 h.1 h rfl
    have h4' : ({σ (hubTuple h).1, σ (hubTuple h).2.1, σ (hubTuple h).2.2.1, σ (hubTuple h).2.2.2} : Finset (Fin N)) =
        {σ h.1.1.1, σ h.1.1.2.1, σ h.1.1.2.2.1, σ h.1.1.2.2.2} := by
      have := congrArg (Finset.image σ) h4
      simpa [Finset.image_insert, Finset.image_singleton] using this
    rw [← h4']
    have h1 : (hubTuple (permHub σ h)).1 = σ (hubTuple h).1 := ht.1
    have h2 : ({(hubTuple (permHub σ h)).2.1, (hubTuple (permHub σ h)).2.2.1,
        (hubTuple (permHub σ h)).2.2.2} : Finset (Fin N)) =
        {σ (hubTuple h).2.1, σ (hubTuple h).2.2.1, σ (hubTuple h).2.2.2} := ht.2
    ext u
    have hu : u ∈ ({(hubTuple (permHub σ h)).2.1, (hubTuple (permHub σ h)).2.2.1,
        (hubTuple (permHub σ h)).2.2.2} : Finset (Fin N)) ↔
        u ∈ ({σ (hubTuple h).2.1, σ (hubTuple h).2.2.1, σ (hubTuple h).2.2.2} : Finset (Fin N)) := by rw [h2]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
    rw [h1]
    exact or_congr_right hu
  exact quadIdx_eq_of_finset_eq (hset1.trans (permQuad_finset σ h.1).symm)

/-- Linear action of `σ : Perm (Fin N)` on `d : TriCoord N → ℝ` induced by relabeling
vertex-opposite triangle log-sines modulo constants per triangle. -/
def permTriAct {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    (TriCoord N → ℝ) →ₗ[ℝ] (TriCoord N → ℝ) :=
  -- Lift d : TriCoord N → ℝ to s(t, v) (with s(t, t.2.2) = 0), then pull back by σ:
  -- s'(t, v) := s(sortedTri (σ t.1) (σ t.2.1) (σ t.2.2), σ v)
  let liftVal (d : TriCoord N → ℝ) (t : TriIdx N) (v : Fin N) : ℝ :=
    if v = t.1.1 then d (t, 0) else if v = t.1.2.1 then d (t, 1) else 0
  let pullVal (d : TriCoord N → ℝ) (t : TriIdx N) (v : Fin N) : ℝ :=
    let tσ := sortedTri (σ t.1.1) (σ t.1.2.1) (σ t.1.2.2)
      (σ.injective.ne (ne_of_lt t.2.1))
      (σ.injective.ne (ne_of_lt (lt_trans t.2.1 t.2.2)))
      (σ.injective.ne (ne_of_lt t.2.2))
    liftVal d tσ (σ v)
  { toFun := fun d c =>
      if c.2 = 0 then pullVal d c.1 c.1.1.1 - pullVal d c.1 c.1.1.2.2
      else pullVal d c.1 c.1.1.2.1 - pullVal d c.1 c.1.1.2.2
    map_add' := fun d₁ d₂ => by
      have hlift : ∀ (t : TriIdx N) (v : Fin N), liftVal (d₁ + d₂) t v = liftVal d₁ t v + liftVal d₂ t v := by
        intro t v; dsimp only [liftVal]; split_ifs <;> simp
      funext c
      dsimp only [pullVal]
      simp only [Pi.add_apply]
      split_ifs <;> rw [hlift, hlift] <;> ring
    map_smul' := fun a d => by
      have hlift : ∀ (t : TriIdx N) (v : Fin N), liftVal (a • d) t v = a * liftVal d t v := by
        intro t v; dsimp only [liftVal]; split_ifs <;> simp
      funext c
      dsimp only [pullVal]
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      split_ifs <;> rw [hlift, hlift] <;> ring }

private lemma inner_yCoeff_eq {N : ℕ} (y : TriCoord N → ℝ) {u v w : Fin N}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    let t := sortedTri u v w huv huw hvw
    ∑ coord : TriCoord N, yCoeff u v w coord * y coord =
      (if v = t.1.1 then y (t, 0) else if v = t.1.2.1 then y (t, 1) else 0) -
      (if w = t.1.1 then y (t, 0) else if w = t.1.2.1 then y (t, 1) else 0) := by
  intro t
  rw [← Finset.sum_subset (Finset.subset_univ ({(t, (0 : Fin 2)), (t, 1)} : Finset (TriCoord N)))]
  · rw [Finset.sum_pair (by intro h; simp at h)]
    have ht := (sortedTri_iff huv huw hvw t).mpr rfl
    have hcond : (u = t.1.1 ∨ u = t.1.2.1 ∨ u = t.1.2.2) ∧
        (v = t.1.1 ∨ v = t.1.2.1 ∨ v = t.1.2.2) ∧
        (w = t.1.1 ∨ w = t.1.2.1 ∨ w = t.1.2.2) ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w :=
      ⟨ht.1, ht.2.1, ht.2.2, huv, huw, hvw⟩
    unfold yCoeff; dsimp only
    rw [if_pos hcond, if_pos hcond]
    simp only [↓reduceIte, Fin.isValue, Fin.reduceEq]
    have h12 : t.1.1 ≠ t.1.2.1 := ne_of_lt t.2.1
    by_cases hv1 : v = t.1.1
    · have hv2 : v ≠ t.1.2.1 := fun h => h12 (hv1.symm.trans h)
      by_cases hw1 : w = t.1.1
      · exact absurd (hv1.trans hw1.symm) hvw
      · by_cases hw2 : w = t.1.2.1 <;> simp [hv1, hw1, hw2, h12, h12.symm] <;> ring
    · by_cases hw1 : w = t.1.1
      · have hw2 : w ≠ t.1.2.1 := fun h => h12 (hw1.symm.trans h)
        by_cases hv2 : v = t.1.2.1 <;> simp [hv1, hv2, hw1, h12, h12.symm] <;> ring
      · by_cases hv2 : v = t.1.2.1 <;> by_cases hw2 : w = t.1.2.1 <;> simp [hv1, hv2, hw1, hw2, h12, h12.symm] <;> ring
  · intro ⟨t', idx⟩ _ hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    have hne : t' ≠ t := by
      intro heq; subst heq; fin_cases idx
      · exact hnot.1 rfl
      · exact hnot.2 rfl
    have hcond : ¬ ((u = t'.1.1 ∨ u = t'.1.2.1 ∨ u = t'.1.2.2) ∧
        (v = t'.1.1 ∨ v = t'.1.2.1 ∨ v = t'.1.2.2) ∧
        (w = t'.1.1 ∨ w = t'.1.2.1 ∨ w = t'.1.2.2) ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w) := by
      intro hc; exact hne ((sortedTri_iff huv huw hvw t').mp ⟨hc.1, hc.2.1, hc.2.2.1⟩)
    unfold yCoeff; dsimp only; rw [if_neg hcond, zero_mul]

lemma inner_yCoeff_permTriAct {N : ℕ} (σ : Equiv.Perm (Fin N)) (d : TriCoord N → ℝ)
    {a b c : Fin N} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∑ coord : TriCoord N, yCoeff a b c coord * permTriAct σ d coord =
      ∑ coord : TriCoord N, yCoeff (σ a) (σ b) (σ c) coord * d coord := by
  let t0 := sortedTri a b c hab hac hbc
  let tσ := sortedTri (σ a) (σ b) (σ c) (σ.injective.ne hab) (σ.injective.ne hac) (σ.injective.ne hbc)
  have htσ_eq : sortedTri (σ t0.1.1) (σ t0.1.2.1) (σ t0.1.2.2)
      (σ.injective.ne (ne_of_lt t0.2.1))
      (σ.injective.ne (ne_of_lt (lt_trans t0.2.1 t0.2.2)))
      (σ.injective.ne (ne_of_lt t0.2.2)) = tσ := by
    have ht0 := (sortedTri_iff hab hac hbc t0).mpr rfl
    apply (sortedTri_iff (σ.injective.ne hab) (σ.injective.ne hac) (σ.injective.ne hbc) _).mp
    have hst := (sortedTri_iff (σ.injective.ne (ne_of_lt t0.2.1))
      (σ.injective.ne (ne_of_lt (lt_trans t0.2.1 t0.2.2)))
      (σ.injective.ne (ne_of_lt t0.2.2))
      (sortedTri (σ t0.1.1) (σ t0.1.2.1) (σ t0.1.2.2) _ _ _)).mpr rfl
    refine ⟨?_, ?_, ?_⟩
    · rcases ht0.1 with h | h | h <;> rw [h]; exact hst.1; exact hst.2.1; exact hst.2.2
    · rcases ht0.2.1 with h | h | h <;> rw [h]; exact hst.1; exact hst.2.1; exact hst.2.2
    · rcases ht0.2.2 with h | h | h <;> rw [h]; exact hst.1; exact hst.2.1; exact hst.2.2
  rw [inner_yCoeff_eq (permTriAct σ d) hab hac hbc,
      inner_yCoeff_eq d (σ.injective.ne hab) (σ.injective.ne hac) (σ.injective.ne hbc)]
  change (if b = t0.1.1 then permTriAct σ d (t0, 0) else if b = t0.1.2.1 then permTriAct σ d (t0, 1) else 0) -
    (if c = t0.1.1 then permTriAct σ d (t0, 0) else if c = t0.1.2.1 then permTriAct σ d (t0, 1) else 0) =
    (if σ b = tσ.1.1 then d (tσ, 0) else if σ b = tσ.1.2.1 then d (tσ, 1) else 0) -
    (if σ c = tσ.1.1 then d (tσ, 0) else if σ c = tσ.1.2.1 then d (tσ, 1) else 0)
  have ht0 := (sortedTri_iff hab hac hbc t0).mpr rfl
  have h12 : t0.1.1 ≠ t0.1.2.1 := ne_of_lt t0.2.1
  have h13 : t0.1.1 ≠ t0.1.2.2 := ne_of_lt (lt_trans t0.2.1 t0.2.2)
  have h23 : t0.1.2.1 ≠ t0.1.2.2 := ne_of_lt t0.2.2
  simp only [permTriAct, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, Fin.isValue, Fin.reduceEq, htσ_eq]
  rcases ht0.2.1 with hb | hb | hb <;> rcases ht0.2.2 with hc | hc | hc <;>
    simp only [hb, hc, h12, h12.symm, h13, h13.symm, h23, h23.symm, ↓reduceIte] <;> ring

lemma permTriAct_trans_hubRow {N : ℕ} (σ : Equiv.Perm (Fin N)) (h : HubSpec N) :
    ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧
      ∀ d : TriCoord N → ℝ,
        ∑ coord : TriCoord N, hubRow h coord * permTriAct σ d coord =
          sgn * ∑ coord : TriCoord N, hubRow (permHub σ h) coord * d coord := by
  obtain ⟨h1, h2, h3, h4, h5, h6, _, _⟩ := hubTuple_distinct h
  have hht := hubTuple_mkHubSpec (σ.injective.ne h1) (σ.injective.ne h2) (σ.injective.ne h3)
    (σ.injective.ne h4) (σ.injective.ne h5) (σ.injective.ne h6)
  obtain ⟨_, _, _, k12, k13, k23, _, _⟩ := hubTuple_distinct (permHub σ h)
  -- Check permutation sign of non-hub triple
  have hperm_sgn : ∀ (x y z w y' z' w' : Fin N),
      x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
      y' ≠ z' → y' ≠ w' → z' ≠ w' →
      ({y', z', w'} : Finset (Fin N)) = {y, z, w} →
      ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧
        ∀ coord : TriCoord N,
          yCoeff x y z coord + yCoeff x z w coord + yCoeff x w y coord =
            sgn * (yCoeff x y' z' coord + yCoeff x z' w' coord + yCoeff x w' y' coord) := by
    intro x y z w y' z' w' hxy hxz hxw hyz hyw hzw hyz' hyw' hzw' hs
    have hy_anti : ∀ u v : Fin N, ∀ coord : TriCoord N, yCoeff x v u coord = -yCoeff x u v coord := by
      intro u v coord; unfold yCoeff
      by_cases hc : (x = coord.1.1.1 ∨ x = coord.1.1.2.1 ∨ x = coord.1.1.2.2) ∧
          (u = coord.1.1.1 ∨ u = coord.1.1.2.1 ∨ u = coord.1.1.2.2) ∧
          (v = coord.1.1.1 ∨ v = coord.1.1.2.1 ∨ v = coord.1.1.2.2) ∧ x ≠ u ∧ x ≠ v ∧ u ≠ v
      · have hc' : (x = coord.1.1.1 ∨ x = coord.1.1.2.1 ∨ x = coord.1.1.2.2) ∧
            (v = coord.1.1.1 ∨ v = coord.1.1.2.1 ∨ v = coord.1.1.2.2) ∧
            (u = coord.1.1.1 ∨ u = coord.1.1.2.1 ∨ u = coord.1.1.2.2) ∧ x ≠ v ∧ x ≠ u ∧ v ≠ u :=
          ⟨hc.1, hc.2.2.1, hc.2.1, hc.2.2.2.2.1, hc.2.2.2.1, hc.2.2.2.2.2.symm⟩
        rw [if_pos hc', if_pos hc]; ring
      · have hc' : ¬ ((x = coord.1.1.1 ∨ x = coord.1.1.2.1 ∨ x = coord.1.1.2.2) ∧
            (v = coord.1.1.1 ∨ v = coord.1.1.2.1 ∨ v = coord.1.1.2.2) ∧
            (u = coord.1.1.1 ∨ u = coord.1.1.2.1 ∨ u = coord.1.1.2.2) ∧ x ≠ v ∧ x ≠ u ∧ v ≠ u) := by
          intro h'; exact hc ⟨h'.1, h'.2.2.1, h'.2.1, h'.2.2.2.2.1, h'.2.2.2.1, h'.2.2.2.2.2.symm⟩
        rw [if_neg hc', if_neg hc, neg_zero]
    have hy' : y' ∈ ({y, z, w} : Finset (Fin N)) := hs ▸ (by simp)
    have hz' : z' ∈ ({y, z, w} : Finset (Fin N)) := hs ▸ (by simp)
    have hw' : w' ∈ ({y, z, w} : Finset (Fin N)) := hs ▸ (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy' hz' hw'
    rcases hy' with rfl | rfl | rfl <;> rcases hz' with rfl | rfl | rfl <;>
      rcases hw' with rfl | rfl | rfl <;>
      try (first | exact absurd rfl hyz' | exact absurd rfl hyw' | exact absurd rfl hzw')
    · exact ⟨1, Or.inl rfl, fun c => by ring⟩
    · exact ⟨-1, Or.inr rfl, fun c => by rw [hy_anti w' y', hy_anti z' w', hy_anti y' z']; ring⟩
    · exact ⟨-1, Or.inr rfl, fun c => by rw [hy_anti y' z', hy_anti w' y', hy_anti z' w']; ring⟩
    · exact ⟨1, Or.inl rfl, fun c => by ring⟩
    · exact ⟨1, Or.inl rfl, fun c => by ring⟩
    · exact ⟨-1, Or.inr rfl, fun c => by rw [hy_anti z' w', hy_anti y' z', hy_anti w' y']; ring⟩
  obtain ⟨sgn, hsgn, hrow_eq⟩ := hperm_sgn (σ (hubTuple h).1) (σ (hubTuple h).2.1) (σ (hubTuple h).2.2.1)
    (σ (hubTuple h).2.2.2) (hubTuple (permHub σ h)).2.1 (hubTuple (permHub σ h)).2.2.1 (hubTuple (permHub σ h)).2.2.2
    (σ.injective.ne h1) (σ.injective.ne h2) (σ.injective.ne h3)
    (σ.injective.ne h4) (σ.injective.ne h5) (σ.injective.ne h6)
    k12 k13 k23 hht.2
  refine ⟨sgn, hsgn, fun d => ?_⟩
  simp only [hubRow, add_mul, Finset.sum_add_distrib]
  rw [inner_yCoeff_permTriAct σ d h1 h2 h4,
      inner_yCoeff_permTriAct σ d h2 h3 h6,
      inner_yCoeff_permTriAct σ d h3 h1 h5.symm]
  simp_rw [← Finset.sum_add_distrib, ← add_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro coord _
  have h1' : (hubTuple (permHub σ h)).1 = σ (hubTuple h).1 := hht.1
  rw [h1', hrow_eq coord]; ring

/-- Averaging inequality `R * |J| ≤ C(N, 4) * dim D_J` via `S_N` permutation symmetry! -/
lemma dim_span_quads_ge {N : ℕ} (hN : 4 ≤ N) (J : Finset (QuadIdx N)) :
    let R := 2 * N.choose 3 + 1 - N.choose 2
    let D_J := Submodule.span ℝ {v : TriCoord N → ℝ | ∃ q ∈ J, ∃ i : Fin 4, v = hubRow (q, i)}
    R * J.card ≤ N.choose 4 * Module.finrank ℝ D_J := by
  intro R D_J
  let o : Fin N := ⟨0, by omega⟩
  let s : Fin N := ⟨1, by omega⟩
  have hso : s ≠ o := by intro h; simp [o, s, Fin.ext_iff] at h
  let Bset := explicitBasisHubs o s
  obtain ⟨hcardB, hliB, _, _, _⟩ := explicitBasisHubs_spec (by omega) o s hso
  -- For EVERY σ : Perm (Fin N), the vectors {hubRow (permHub σ h) | h ∈ Bset} are linearly independent!
  have hli_perm : ∀ σ : Equiv.Perm (Fin N), LinearIndependent ℝ (fun h : Bset => hubRow (permHub σ h.1)) := by
    intro σ
    -- Pick signs sgn_h from permTriAct_trans_hubRow
    choose sgn hsgn htrans using fun h : Bset => permTriAct_trans_hubRow σ h.1
    rw [Fintype.linearIndependent_iff]
    intro c hc
    -- Pair hc with permTriAct σ⁻¹ d? Even easier: pair ∑ (c h * sgn h) • hubRow h with permTriAct σ d = 0 for all d!
    -- Wait: permTriAct σ is surjective because permTriAct σ (permTriAct σ⁻¹ d) = d?
    -- Check directly: permTriAct σ ∘ permTriAct σ⁻¹ = id!
    have hsurj : Function.Surjective (permTriAct σ) := by
      -- Prove permTriAct is injective on finite-dim space: actually prove left/right inverse directly
      -- by showing ∑ yCoeff a b c * permTriAct σ d = ∑ yCoeff (σ a) (σ b) (σ c) * d!
      -- Wait: if permTriAct σ d = 0, then for every distinct a, b, c, inner_yCoeff_permTriAct says
      -- ∑ yCoeff (σ a) (σ b) (σ c) * d = 0, which gives d(t, 0) = 0 and d(t, 1) = 0 for every t!
      apply LinearMap.injective_iff_surjective.mp
      rw [injective_iff_map_eq_zero]
      intro d hd
      funext ⟨t, idx⟩
      have h0 : ∀ a b c : Fin N, a ≠ b → a ≠ c → b ≠ c →
          ∑ coord : TriCoord N, yCoeff a b c coord * d coord = 0 := by
        intro a b c hab hac hbc
        have h := inner_yCoeff_permTriAct σ d (σ.symm.injective.ne hab) (σ.symm.injective.ne hac) (σ.symm.injective.ne hbc)
        simp only [Equiv.apply_symm_apply] at h
        rw [← h, hd]; simp
      have h12 := ne_of_lt t.2.1; have h23 := ne_of_lt t.2.2; have h13 := ne_of_lt (lt_trans t.2.1 t.2.2)
      fin_cases idx
      · have h := h0 t.1.2.1 t.1.1 t.1.2.2 h12.symm h23 h13
        rw [inner_yCoeff_eq d h12.symm h23 h13] at h
        have hst : sortedTri t.1.2.1 t.1.1 t.1.2.2 h12.symm h23 h13 = t :=
          ((sortedTri_iff h12.symm h23 h13 t).mp ⟨by simp, by simp, by simp⟩).symm
        rw [hst] at h
        simpa [h13.symm, h23.symm] using h
      · have h := h0 t.1.1 t.1.2.1 t.1.2.2 h12 h13 h23
        rw [inner_yCoeff_eq d h12 h13 h23] at h
        have hst : sortedTri t.1.1 t.1.2.1 t.1.2.2 h12 h13 h23 = t :=
          ((sortedTri_iff h12 h13 h23 t).mp ⟨by simp, by simp, by simp⟩).symm
        rw [hst] at h
        simpa [h12.symm, h13.symm, h23.symm] using h
    have hcomb0 : ∑ h : Bset, (c h * sgn h) • hubRow h.1 = 0 := by
      funext coord
      let ecoord : TriCoord N → ℝ := fun c' => if c' = coord then 1 else 0
      obtain ⟨d, hd⟩ := hsurj ecoord
      have hpair : ∑ c' : TriCoord N, (∑ h : Bset, (c h * sgn h) • hubRow h.1) c' * permTriAct σ d c' = 0 := by
        simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
        rw [Finset.sum_comm]
        have hterm : ∀ h : Bset, ∑ c' : TriCoord N, c h * sgn h * hubRow h.1 c' * permTriAct σ d c' =
            c h * ∑ c' : TriCoord N, hubRow (permHub σ h.1) c' * d c' := by
          intro h
          have h1 : ∑ c' : TriCoord N, c h * sgn h * hubRow h.1 c' * permTriAct σ d c' =
              c h * sgn h * ∑ c' : TriCoord N, hubRow h.1 c' * permTriAct σ d c' := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c' _; ring
          rw [h1, htrans h d]
          rcases hsgn h with hs | hs <;> rw [hs] <;> ring
        rw [Finset.sum_congr rfl (fun h _ => hterm h)]
        have hswap : ∑ h : Bset, c h * ∑ c' : TriCoord N, hubRow (permHub σ h.1) c' * d c' =
            ∑ c' : TriCoord N, (∑ h : Bset, c h • hubRow (permHub σ h.1)) c' * d c' := by
          simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro h _
          apply Finset.sum_congr rfl; intro c' _; ring
        rw [hswap, hc]; simp
      rw [hd] at hpair
      simpa [ecoord] using hpair
    have hcs0 := Fintype.linearIndependent_iff.mp hliB _ hcomb0
    intro h
    have := hcs0 h
    rcases hsgn h with hs | hs <;> rw [hs] at this <;> linarith
  -- Step 2: for each σ, the subset of Bset landing in J has size ≤ finrank D_J!
  have hper_sigma : ∀ σ : Equiv.Perm (Fin N),
      (Bset.filter (fun h => permQuad σ h.1 ∈ J)).card ≤ Module.finrank ℝ D_J := by
    intro σ
    let Sσ := Bset.filter (fun h => permQuad σ h.1 ∈ J)
    have hli_sub : LinearIndependent ℝ (fun h : Sσ => hubRow (permHub σ h.1)) := by
      have hcomp : (fun h : Sσ => hubRow (permHub σ h.1)) =
          (fun h : Bset => hubRow (permHub σ h.1)) ∘ (fun h : Sσ => ⟨h.1, (Finset.mem_filter.mp h.2).1⟩) := rfl
      rw [hcomp]
      exact (hli_perm σ).comp _ (fun a b h => Subtype.ext (congrArg (fun x : Bset => x.1) h))
    have hspan_le : Submodule.span ℝ (Set.range (fun h : Sσ => hubRow (permHub σ h.1))) ≤ D_J := by
      rw [Submodule.span_le]
      rintro _ ⟨⟨h, hh⟩, rfl⟩
      apply Submodule.subset_span
      refine ⟨(permHub σ h).1, ?_, (permHub σ h).2, rfl⟩
      rw [permHub_fst]; exact (Finset.mem_filter.mp hh).2
    calc Sσ.card = Fintype.card Sσ := (Fintype.card_coe Sσ).symm
      _ = Module.finrank ℝ (Submodule.span ℝ (Set.range (fun h : Sσ => hubRow (permHub σ h.1)))) :=
          (finrank_span_eq_card hli_sub).symm
      _ ≤ Module.finrank ℝ D_J := Submodule.finrank_mono hspan_le
  -- Step 3: Transitivity of S_N on QuadIdx N: for every fixed q₀, q₁ : QuadIdx N,
  -- |{σ | permQuad σ q₀ = q₁}| is independent of q₁!
  have htrans_card : ∀ q₀ q₁ : QuadIdx N,
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => permQuad σ q₀ = q₁)).card =
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => permQuad σ q₀ = q₀)).card := by
    intro q₀ q₁
    -- Find a single permutation τ mapping {q₀} to {q₁}, hence permQuad τ q₀ = q₁!
    let S0 : Finset (Fin N) := {q₀.1.1, q₀.1.2.1, q₀.1.2.2.1, q₀.1.2.2.2}
    let S1 : Finset (Fin N) := {q₁.1.1, q₁.1.2.1, q₁.1.2.2.1, q₁.1.2.2.2}
    have hc0 : S0.card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [ne_of_lt q₀.2.1, ne_of_lt (lt_trans q₀.2.1 q₀.2.2.1),
            ne_of_lt (lt_trans (lt_trans q₀.2.1 q₀.2.2.1) q₀.2.2.2)]),
          Finset.card_insert_of_notMem (by simp [ne_of_lt q₀.2.2.1, ne_of_lt (lt_trans q₀.2.2.1 q₀.2.2.2)]),
          Finset.card_pair (ne_of_lt q₀.2.2.2)]
    have hc1 : S1.card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [ne_of_lt q₁.2.1, ne_of_lt (lt_trans q₁.2.1 q₁.2.2.1),
            ne_of_lt (lt_trans (lt_trans q₁.2.1 q₁.2.2.1) q₁.2.2.2)]),
          Finset.card_insert_of_notMem (by simp [ne_of_lt q₁.2.2.1, ne_of_lt (lt_trans q₁.2.2.1 q₁.2.2.2)]),
          Finset.card_pair (ne_of_lt q₁.2.2.2)]
    have hcc : S0ᶜ.card = S1ᶜ.card := by
      have h1 := Finset.card_add_card_compl S0
      have h2 := Finset.card_add_card_compl S1
      omega
    let eS : S0 ≃ S1 := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hc0, hc1])
    let eC : (S0ᶜ : Finset (Fin N)) ≃ (S1ᶜ : Finset (Fin N)) :=
      Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcc])
    let τ : Equiv.Perm (Fin N) :=
      { toFun := fun x => if h : x ∈ S0 then (eS ⟨x, h⟩).1 else (eC ⟨x, Finset.mem_compl.mpr h⟩).1
        invFun := fun y => if h : y ∈ S1 then (eS.symm ⟨y, h⟩).1 else (eC.symm ⟨y, Finset.mem_compl.mpr h⟩).1
        left_inv := fun x => by
          by_cases h : x ∈ S0
          · simp only [dif_pos h, dif_pos (eS ⟨x, h⟩).2, Subtype.eta, Equiv.symm_apply_apply]
          · simp only [dif_neg h, dif_neg (Finset.mem_compl.mp (eC ⟨x, Finset.mem_compl.mpr h⟩).2), Subtype.eta, Equiv.symm_apply_apply]
        right_inv := fun y => by
          by_cases h : y ∈ S1
          · simp only [dif_pos h, dif_pos (eS.symm ⟨y, h⟩).2, Subtype.eta, Equiv.apply_symm_apply]
          · simp only [dif_neg h, dif_neg (Finset.mem_compl.mp (eC.symm ⟨y, Finset.mem_compl.mpr h⟩).2), Subtype.eta, Equiv.apply_symm_apply] }
    have hτ_q : ∀ σ : Equiv.Perm (Fin N), permQuad (τ * σ) q₀ = q₁ ↔ permQuad σ q₀ = q₀ := by
      intro σ
      have hPQ_set : ∀ (ρ : Equiv.Perm (Fin N)) (q' : QuadIdx N),
          permQuad ρ q₀ = q' ↔
            ({ρ q₀.1.1, ρ q₀.1.2.1, ρ q₀.1.2.2.1, ρ q₀.1.2.2.2} : Finset (Fin N)) =
              {q'.1.1, q'.1.2.1, q'.1.2.2.1, q'.1.2.2.2} := by
        intro ρ q'
        constructor
        · intro heq; rw [← heq, permQuad_finset]
        · intro hS; exact quadIdx_eq_of_finset_eq ((permQuad_finset ρ q₀).trans hS)
      have hτ_img : S0.image τ = S1 := by
        ext y
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨x, hx, rfl⟩; simp only [τ, Equiv.coe_fn_mk, dif_pos hx]; exact (eS ⟨x, hx⟩).2
        · intro hy; refine ⟨(eS.symm ⟨y, hy⟩).1, (eS.symm ⟨y, hy⟩).2, ?_⟩
          simp only [τ, Equiv.coe_fn_mk, dif_pos (eS.symm ⟨y, hy⟩).2, Subtype.eta, Equiv.apply_symm_apply]
      rw [hPQ_set (τ * σ) q₁, hPQ_set σ q₀]
      have h1 : ({(τ * σ) q₀.1.1, (τ * σ) q₀.1.2.1, (τ * σ) q₀.1.2.2.1, (τ * σ) q₀.1.2.2.2} : Finset (Fin N)) =
          ({σ q₀.1.1, σ q₀.1.2.1, σ q₀.1.2.2.1, σ q₀.1.2.2.2} : Finset (Fin N)).image τ := by
        simp [Finset.image_insert, Finset.image_singleton, Equiv.Perm.coe_mul]
      rw [h1]
      change ({σ q₀.1.1, σ q₀.1.2.1, σ q₀.1.2.2.1, σ q₀.1.2.2.2} : Finset (Fin N)).image τ = S1 ↔
        ({σ q₀.1.1, σ q₀.1.2.1, σ q₀.1.2.2.1, σ q₀.1.2.2.2} : Finset (Fin N)) = S0
      rw [← hτ_img]
      exact ⟨fun h => Finset.image_injective τ.injective h, fun h => congrArg (Finset.image τ) h⟩
    refine Finset.card_bij (fun σ _ => τ⁻¹ * σ) ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      exact (hτ_q (τ⁻¹ * σ)).mp (by simpa [mul_assoc] using hσ)
    · intro σ₁ _ σ₂ _ h; exact mul_left_cancel h
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      refine ⟨τ * σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hτ_q σ).mpr hσ⟩, by simp⟩
  -- For any fixed q₀ : QuadIdx N, N.choose 4 * |{σ | permQuad σ q₀ = q₀}| = |Perm (Fin N)|!
  have hstab_mul : ∀ q₀ : QuadIdx N,
      N.choose 4 * (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => permQuad σ q₀ = q₀)).card =
        Fintype.card (Equiv.Perm (Fin N)) := by
    intro q₀
    have hsum : ∑ q₁ : QuadIdx N,
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => permQuad σ q₀ = q₁)).card =
        Fintype.card (Equiv.Perm (Fin N)) := by
      rw [← Finset.card_univ]
      exact Finset.sum_card_fiberwise_eq_card_filter _ _ _ |>.trans (by simp)
    simp_rw [htrans_card q₀] at hsum
    rw [Finset.sum_const, Finset.card_univ, card_strict_quads, smul_eq_mul] at hsum
    exact hsum
  -- Double sum over (σ, h) ∈ Perm (Fin N) × Bset:
  have hdouble_le : ∑ σ : Equiv.Perm (Fin N), (Bset.filter (fun h => permQuad σ h.1 ∈ J)).card ≤
      Fintype.card (Equiv.Perm (Fin N)) * Module.finrank ℝ D_J := by
    calc ∑ σ : Equiv.Perm (Fin N), (Bset.filter (fun h => permQuad σ h.1 ∈ J)).card
        ≤ ∑ _σ : Equiv.Perm (Fin N), Module.finrank ℝ D_J :=
          Finset.sum_le_sum (fun σ _ => hper_sigma σ)
      _ = Fintype.card (Equiv.Perm (Fin N)) * Module.finrank ℝ D_J := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hdouble_eq : N.choose 4 * ∑ σ : Equiv.Perm (Fin N), (Bset.filter (fun h => permQuad σ h.1 ∈ J)).card =
      Fintype.card (Equiv.Perm (Fin N)) * (R * J.card) := by
    have hswap : ∑ σ : Equiv.Perm (Fin N), (Bset.filter (fun h => permQuad σ h.1 ∈ J)).card =
        ∑ h ∈ Bset, (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => permQuad σ h.1 ∈ J)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    have hterm : ∀ h ∈ Bset,
        N.choose 4 * (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => permQuad σ h.1 ∈ J)).card =
        Fintype.card (Equiv.Perm (Fin N)) * J.card := by
      intro h _
      have hfib : (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => permQuad σ h.1 ∈ J)).card =
          ∑ q₁ ∈ J, (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => permQuad σ h.1 = q₁)).card := by
        symm
        exact Finset.sum_card_fiberwise_eq_card_filter Finset.univ J (fun σ => permQuad σ h.1)
      rw [hfib]
      simp_rw [htrans_card h.1]
      rw [Finset.sum_const, smul_eq_mul]
      calc N.choose 4 * (J.card * (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => permQuad σ h.1 = h.1)).card)
          = (N.choose 4 * (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => permQuad σ h.1 = h.1)).card) * J.card := by ring
        _ = Fintype.card (Equiv.Perm (Fin N)) * J.card := by rw [hstab_mul h.1]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hcardB]
    ring
  have hperm_pos : 0 < Fintype.card (Equiv.Perm (Fin N)) := by
    rw [Fintype.card_perm, Fintype.card_fin]; exact Nat.factorial_pos N
  have hmul_le : Fintype.card (Equiv.Perm (Fin N)) * (R * J.card) ≤
      Fintype.card (Equiv.Perm (Fin N)) * (N.choose 4 * Module.finrank ℝ D_J) := by
    rw [← hdouble_eq]
    calc N.choose 4 * ∑ σ : Equiv.Perm (Fin N), (Bset.filter (fun h => permQuad σ h.1 ∈ J)).card
        ≤ N.choose 4 * (Fintype.card (Equiv.Perm (Fin N)) * Module.finrank ℝ D_J) :=
          Nat.mul_le_mul_left _ hdouble_le
      _ = Fintype.card (Equiv.Perm (Fin N)) * (N.choose 4 * Module.finrank ℝ D_J) := by ring
  exact Nat.le_of_mul_le_mul_left hmul_le hperm_pos

/-! ### Four-Hub Identity on Every Four-Set and Universal 2-Hub Deficiency -/

/-- Exact alternating sum identity on every four-set `q`:
`hubRow (q, 0) - hubRow (q, 1) + hubRow (q, 2) - hubRow (q, 3) = 0`. -/
lemma hubRow_four_sum_zero {N : ℕ} (q : QuadIdx N) :
    hubRow (q, 0) - hubRow (q, 1) + hubRow (q, 2) - hubRow (q, 3) = 0 := by
  rcases q with ⟨⟨v0, v1, v2, v3⟩, h01, h12, h23⟩
  have h02 := lt_trans h01 h12
  have h03 := lt_trans h02 h23
  have h13 := lt_trans h12 h23
  have hy_cyc : ∀ a b c : Fin N, a ≠ b → a ≠ c → b ≠ c → ∀ coord : TriCoord N,
      yCoeff a b c coord + yCoeff b c a coord + yCoeff c a b coord = 0 := by
    intro a b c hab hac hbc coord
    unfold yCoeff; dsimp only
    by_cases h : (a = coord.1.1.1 ∨ a = coord.1.1.2.1 ∨ a = coord.1.1.2.2) ∧
        (b = coord.1.1.1 ∨ b = coord.1.1.2.1 ∨ b = coord.1.1.2.2) ∧
        (c = coord.1.1.1 ∨ c = coord.1.1.2.1 ∨ c = coord.1.1.2.2)
    · have h1 : (a = coord.1.1.1 ∨ a = coord.1.1.2.1 ∨ a = coord.1.1.2.2) ∧
          (b = coord.1.1.1 ∨ b = coord.1.1.2.1 ∨ b = coord.1.1.2.2) ∧
          (c = coord.1.1.1 ∨ c = coord.1.1.2.1 ∨ c = coord.1.1.2.2) ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c :=
        ⟨h.1, h.2.1, h.2.2, hab, hac, hbc⟩
      have h2 : (b = coord.1.1.1 ∨ b = coord.1.1.2.1 ∨ b = coord.1.1.2.2) ∧
          (c = coord.1.1.1 ∨ c = coord.1.1.2.1 ∨ c = coord.1.1.2.2) ∧
          (a = coord.1.1.1 ∨ a = coord.1.1.2.1 ∨ a = coord.1.1.2.2) ∧ b ≠ c ∧ b ≠ a ∧ c ≠ a :=
        ⟨h.2.1, h.2.2, h.1, hbc, hab.symm, hac.symm⟩
      have h3 : (c = coord.1.1.1 ∨ c = coord.1.1.2.1 ∨ c = coord.1.1.2.2) ∧
          (a = coord.1.1.1 ∨ a = coord.1.1.2.1 ∨ a = coord.1.1.2.2) ∧
          (b = coord.1.1.1 ∨ b = coord.1.1.2.1 ∨ b = coord.1.1.2.2) ∧ c ≠ a ∧ c ≠ b ∧ a ≠ b :=
        ⟨h.2.2, h.1, h.2.1, hac.symm, hbc.symm, hab⟩
      rw [if_pos h1, if_pos h2, if_pos h3]
      ring
    · rw [if_neg (fun h' => h ⟨h'.1, h'.2.1, h'.2.2.1⟩),
          if_neg (fun h' => h ⟨h'.2.2.1, h'.1, h'.2.1⟩),
          if_neg (fun h' => h ⟨h'.2.1, h'.2.2.1, h'.1⟩)]
      ring
  have hy_anti : ∀ a b c : Fin N, ∀ coord : TriCoord N, yCoeff a c b coord = -yCoeff a b c coord := by
    intro a b c coord; unfold yCoeff; dsimp only
    by_cases h : (a = coord.1.1.1 ∨ a = coord.1.1.2.1 ∨ a = coord.1.1.2.2) ∧
        (b = coord.1.1.1 ∨ b = coord.1.1.2.1 ∨ b = coord.1.1.2.2) ∧
        (c = coord.1.1.1 ∨ c = coord.1.1.2.1 ∨ c = coord.1.1.2.2) ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c
    · rw [if_pos ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.2.1, h.2.2.2.1, h.2.2.2.2.2.symm⟩, if_pos h]; ring
    · rw [if_neg (by intro h'; exact h ⟨h'.1, h'.2.2.1, h'.2.1, h'.2.2.2.2.1, h'.2.2.2.1, h'.2.2.2.2.2.symm⟩),
          if_neg h, neg_zero]
  funext coord
  simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply, hubRow, hubTuple]
  have hA := hy_cyc v0 v1 v2 (ne_of_lt h01) (ne_of_lt h02) (ne_of_lt h12) coord
  have hB := hy_cyc v0 v1 v3 (ne_of_lt h01) (ne_of_lt h03) (ne_of_lt h13) coord
  have hC := hy_cyc v0 v2 v3 (ne_of_lt h02) (ne_of_lt h03) (ne_of_lt h23) coord
  have hD := hy_cyc v1 v2 v3 (ne_of_lt h12) (ne_of_lt h13) (ne_of_lt h23) coord
  rw [hy_anti v1 v2 v0 coord, hy_anti v0 v1 v3 coord, hy_anti v3 v0 v2 coord, hy_anti v2 v3 v1 coord]
  calc (yCoeff v0 v1 v2 coord + yCoeff v0 v2 v3 coord + -yCoeff v0 v1 v3 coord) -
        (-yCoeff v1 v2 v0 coord + yCoeff v1 v2 v3 coord + yCoeff v1 v3 v0 coord) +
        (yCoeff v2 v0 v1 coord + -yCoeff v2 v3 v1 coord + yCoeff v2 v3 v0 coord) -
        (yCoeff v3 v0 v1 coord + yCoeff v3 v1 v2 coord + -yCoeff v3 v0 v2 coord)
      = (yCoeff v0 v1 v2 coord + yCoeff v1 v2 v0 coord + yCoeff v2 v0 v1 coord) -
        (yCoeff v0 v1 v3 coord + yCoeff v1 v3 v0 coord + yCoeff v3 v0 v1 coord) +
        (yCoeff v0 v2 v3 coord + yCoeff v2 v3 v0 coord + yCoeff v3 v0 v2 coord) -
        (yCoeff v1 v2 v3 coord + yCoeff v2 v3 v1 coord + yCoeff v3 v1 v2 coord) := by ring
    _ = 0 - 0 + 0 - 0 := by rw [hA, hB, hC, hD]
    _ = 0 := by ring

/-! ### Main Theorem `C6` (`theorem3_uniform_hub_budgets`) -/

/-- **C6 (Theorem 3, part 1):** Let `N ≥ 4` and `R = 2 * C(N, 3) - C(N, 2) + 1`. For `1 ≤ k ≤ 4`,
the maximum of `testRank Q` over collections with at most `k` hubs on each four-set is `min(R, k *
C(N, 4))`. The numerical comparisons with `R` make the least `k` reaching rank `R` equal to `3` for
`N = 4, 5`, `2` for `6 ≤ N ≤ 9`, and `1` for `N ≥ 10`. Every collection with at least `3` hubs on
each four-set has rank `R`, and some collection with exactly `2` hubs on each four-set has smaller
rank. -/
theorem theorem3_uniform_hub_budgets {N : ℕ} (hN : 4 ≤ N) :
    let R := 2 * N.choose 3 + 1 - N.choose 2
    (∀ k : ℕ, 1 ≤ k → k ≤ 4 →
      (∀ Q : Finset (HubSpec N),
        (∀ q : QuadIdx N, (Q.filter (fun h => h.1 = q)).card ≤ k) →
        testRank Q ≤ min R (k * N.choose 4)) ∧
      ∃ Q : Finset (HubSpec N),
        (∀ q : QuadIdx N, (Q.filter (fun h => h.1 = q)).card ≤ k) ∧
        testRank Q = min R (k * N.choose 4)) ∧
    ((N = 4 ∨ N = 5) → 2 * N.choose 4 < R ∧ R ≤ 3 * N.choose 4) ∧
    ((6 ≤ N ∧ N ≤ 9) → 1 * N.choose 4 < R ∧ R ≤ 2 * N.choose 4) ∧
    (10 ≤ N → R ≤ 1 * N.choose 4) ∧
    (∀ Q : Finset (HubSpec N),
      (∀ q : QuadIdx N, 3 ≤ (Q.filter (fun h => h.1 = q)).card) →
      testRank Q = R) ∧
    (∃ Q : Finset (HubSpec N),
      (∀ q : QuadIdx N, (Q.filter (fun h => h.1 = q)).card = 2) ∧
      testRank Q < R) := by
  intro R
  let o : Fin N := ⟨0, by omega⟩
  let s : Fin N := ⟨1, by omega⟩
  have hso : s ≠ o := by intro h; simp [o, s, Fin.ext_iff] at h
  obtain ⟨_, _, _, _, hdim_all⟩ := explicitBasisHubs_spec (by omega) o s hso
  have hupper : ∀ (k : ℕ) (Q : Finset (HubSpec N)),
      (∀ q : QuadIdx N, (Q.filter (fun h => h.1 = q)).card ≤ k) →
      testRank Q ≤ min R (k * N.choose 4) := by
    intro k Q hQ
    apply le_min
    · dsimp only [R]; rw [← hdim_all]
      apply Submodule.finrank_mono
      apply Submodule.span_mono
      rintro _ ⟨h, _, rfl⟩; exact ⟨h, rfl⟩
    · have hcardQ : Q.card ≤ k * N.choose 4 := by
        have hfib : ∑ q : QuadIdx N, (Q.filter (fun h => h.1 = q)).card = Q.card :=
          Finset.sum_card_fiberwise_eq_card_filter Q Finset.univ Prod.fst |>.trans (by simp)
        rw [← hfib]
        calc ∑ q : QuadIdx N, (Q.filter (fun h => h.1 = q)).card
            ≤ ∑ _q : QuadIdx N, k := Finset.sum_le_sum (fun q _ => hQ q)
          _ = N.choose 4 * k := by rw [Finset.sum_const, Finset.card_univ, card_strict_quads, smul_eq_mul]
          _ = k * N.choose 4 := mul_comm _ _
      have himg_eq : hubRow '' (Q : Set (HubSpec N)) = Set.range (fun h : Q => hubRow h.1) := by
        ext v; simp
      calc testRank Q
          = Module.finrank ℝ (Submodule.span ℝ (Set.range (fun h : Q => hubRow h.1))) := by
              unfold testRank; rw [himg_eq]
        _ ≤ (Set.range (fun h : Q => hubRow h.1)).toFinset.card := finrank_span_le_card _
        _ ≤ Fintype.card Q := by rw [Set.toFinset_range]; exact Finset.card_image_le
        _ = Q.card := Fintype.card_coe Q
        _ ≤ k * N.choose 4 := hcardQ
  -- Arithmetic cutoffs: 6 * R = (N - 2) * (N - 3) * (2 * N + 1) and 24 * C(N, 4) = N * (N - 1) * (N - 2) * (N - 3)!
  have hR_mul6 : 6 * R = (N - 2) * (N - 3) * (2 * N + 1) := by
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 4 := ⟨N - 4, by omega⟩
    dsimp only [R]
    have hs2 : n + 4 - 2 = n + 2 := by omega
    have hs3 : n + 4 - 3 = n + 1 := by omega
    rw [hs2, hs3]
    have h3 : (n + 4).choose 3 * 6 = (n + 4) * (n + 3) * (n + 2) := by
      have := Nat.descFactorial_eq_factorial_mul_choose (n + 4) 3
      simp [Nat.descFactorial_succ, Nat.factorial] at this
      linarith
    have h2 : (n + 4).choose 2 * 2 = (n + 4) * (n + 3) := by
      have := Nat.choose_two_right (n + 4)
      have hs1 : n + 4 - 1 = n + 3 := by omega
      rw [hs1] at this
      have heven : 2 ∣ (n + 4) * (n + 3) := Nat.even_mul_pred_self (n + 4) |> fun h => by
        rw [hs1] at h; exact even_iff_two_dvd.mp h
      omega
    have hle : (n + 4).choose 2 ≤ 2 * (n + 4).choose 3 := by nlinarith
    have hadd : 6 * (2 * (n + 4).choose 3 + 1 - (n + 4).choose 2) + 6 * (n + 4).choose 2 =
        12 * (n + 4).choose 3 + 6 := by omega
    nlinarith
  have hC4_mul24 : 24 * N.choose 4 = N * (N - 1) * (N - 2) * (N - 3) := by
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 4 := ⟨N - 4, by omega⟩
    have hs1 : n + 4 - 1 = n + 3 := by omega
    have hs2 : n + 4 - 2 = n + 2 := by omega
    have hs3 : n + 4 - 3 = n + 1 := by omega
    rw [hs1, hs2, hs3]
    have := Nat.descFactorial_eq_factorial_mul_choose (n + 4) 4
    simp [Nat.descFactorial_succ, Nat.factorial] at this
    linarith
  have hm_pos : 0 < N.choose 4 := by
    have : 0 < N * (N - 1) * (N - 2) * (N - 3) := by
      obtain ⟨n, rfl⟩ : ∃ n, N = n + 4 := ⟨N - 4, by omega⟩
      have hs1 : n + 4 - 1 = n + 3 := by omega
      have hs2 : n + 4 - 2 = n + 2 := by omega
      have hs3 : n + 4 - 3 = n + 1 := by omega
      rw [hs1, hs2, hs3]
      positivity
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: max rank = min R (k * C(N, 4)) via Rado selection in (TriCoord N → ℝ) × (Fin h → ℝ)
    intro k hk1 hk4
    refine ⟨hupper k, ?_⟩
    let m := N.choose 4
    let h_aux := k * m - R
    let V := (TriCoord N → ℝ) × (Fin h_aux → ℝ)
    let slotEquiv : Fin (k * m) ≃ QuadIdx N × Fin k :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, card_strict_quads, Fintype.card_fin, mul_comm])).symm
    let auxVec : Fin h_aux → V := fun j => (0, fun j' => if j' = j then 1 else 0)
    let realVec : HubSpec N → V := fun hs => (hubRow hs, 0)
    let slotSet : Fin (k * m) → Finset V := fun i =>
      let q := (slotEquiv i).1
      (Finset.univ.image (fun idx : Fin 4 => realVec (q, idx))) ∪
        (Finset.univ.image auxVec)
    have hrado : ∀ I : Finset (Fin (k * m)),
        I.card ≤ Module.finrank ℝ (Submodule.span ℝ (⋃ i ∈ I, (slotSet i : Set V))) := by
      intro I
      by_cases hIe : I = ∅
      · subst hIe; simp
      have hIne : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr hIe
      let J : Finset (QuadIdx N) := I.image (fun i => (slotEquiv i).1)
      have hI_le_kJ : I.card ≤ k * J.card := by
        have hsub : I ⊆ J.biUnion (fun q => Finset.univ.filter (fun i => (slotEquiv i).1 = q)) := by
          intro i hi
          rw [Finset.mem_biUnion]
          exact ⟨(slotEquiv i).1, Finset.mem_image_of_mem _ hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        calc I.card ≤ (J.biUnion (fun q => Finset.univ.filter (fun i => (slotEquiv i).1 = q))).card :=
              Finset.card_le_card hsub
          _ ≤ ∑ q ∈ J, (Finset.univ.filter (fun i : Fin (k * m) => (slotEquiv i).1 = q)).card :=
              Finset.card_biUnion_le
          _ = ∑ _q ∈ J, k := by
              apply Finset.sum_congr rfl; intro q _
              have hcard_f : (Finset.univ.filter (fun i : Fin (k * m) => (slotEquiv i).1 = q)).card = k := by
                have hbij : Fintype.card {i : Fin (k * m) // (slotEquiv i).1 = q} = Fintype.card (Fin k) := by
                  refine Fintype.card_congr ?_
                  exact
                    { toFun := fun ⟨i, _⟩ => (slotEquiv i).2
                      invFun := fun j => ⟨slotEquiv.symm (q, j), by simp⟩
                      left_inv := fun ⟨i, hi⟩ => Subtype.ext (by
                        dsimp only
                        rw [show (q, (slotEquiv i).2) = slotEquiv i from Prod.ext hi.symm rfl]
                        simp)
                      right_inv := fun j => by simp }
                rw [← Fintype.card_coe]
                have heq : Fintype.card (Finset.univ.filter (fun i : Fin (k * m) => (slotEquiv i).1 = q)) =
                    Fintype.card {i : Fin (k * m) // (slotEquiv i).1 = q} := by
                  refine Fintype.card_congr ?_
                  exact
                    { toFun := fun ⟨i, hi⟩ => ⟨i, (Finset.mem_filter.mp hi).2⟩
                      invFun := fun ⟨i, hi⟩ => ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
                      left_inv := fun _ => rfl
                      right_inv := fun _ => rfl }
                rw [heq, hbij, Fintype.card_fin]
              exact hcard_f
          _ = J.card * k := by rw [Finset.sum_const, smul_eq_mul]
          _ = k * J.card := mul_comm _ _
      -- Span of ⋃ i ∈ I, slotSet i equals D_J.prod ⊤ inside (TriCoord N → ℝ) × (Fin h_aux → ℝ)!
      let D_J : Submodule ℝ (TriCoord N → ℝ) :=
        Submodule.span ℝ {v : TriCoord N → ℝ | ∃ q ∈ J, ∃ idx : Fin 4, v = hubRow (q, idx)}
      have hspan_ge : D_J.prod (⊤ : Submodule ℝ (Fin h_aux → ℝ)) ≤
          Submodule.span ℝ (⋃ i ∈ I, (slotSet i : Set V)) := by
        intro ⟨u, w⟩ ⟨hu, _⟩
        have hu_mem : (u, (0 : Fin h_aux → ℝ)) ∈ Submodule.span ℝ (⋃ i ∈ I, (slotSet i : Set V)) := by
          refine Submodule.span_induction (p := fun u _ => (u, (0 : Fin h_aux → ℝ)) ∈ Submodule.span ℝ (⋃ i ∈ I, (slotSet i : Set V)))
            ?_ ?_ ?_ ?_ hu
          · rintro _ ⟨q, hqJ, idx, rfl⟩
            obtain ⟨i, hiI, rfl⟩ := Finset.mem_image.mp hqJ
            apply Submodule.subset_span
            simp only [Set.mem_iUnion, Finset.mem_coe, slotSet, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
            exact ⟨i, hiI, Or.inl ⟨idx, rfl⟩⟩
          · exact Submodule.zero_mem _
          · intro a b _ _ ha hb; simpa using Submodule.add_mem _ ha hb
          · intro c a _ ha; simpa using Submodule.smul_mem _ c ha
        have hw_mem : ((0 : TriCoord N → ℝ), w) ∈ Submodule.span ℝ (⋃ i ∈ I, (slotSet i : Set V)) := by
          obtain ⟨i₀, hi₀⟩ := hIne
          have hw_sum : ((0 : TriCoord N → ℝ), w) = ∑ j : Fin h_aux, w j • auxVec j := by
            have hfst : ∀ j : Fin h_aux, (w j • auxVec j : (TriCoord N → ℝ) × (Fin h_aux → ℝ)).1 = 0 :=
              fun j => by change w j • (0 : TriCoord N → ℝ) = 0; simp
            have hsnd : ∀ j : Fin h_aux, (w j • auxVec j : (TriCoord N → ℝ) × (Fin h_aux → ℝ)).2 =
                fun j' => w j * (if j' = j then 1 else 0) :=
              fun j => by funext j'; change w j * (if j' = j then 1 else 0) = _; rfl
            apply Prod.ext
            · change (0 : TriCoord N → ℝ) = (∑ j : Fin h_aux, (w j • auxVec j : (TriCoord N → ℝ) × (Fin h_aux → ℝ))).1
              rw [Prod.fst_sum]; simp [hfst]
            · funext c
              change w c = (∑ j : Fin h_aux, (w j • auxVec j : (TriCoord N → ℝ) × (Fin h_aux → ℝ))).2 c
              rw [Prod.snd_sum, Finset.sum_apply]
              simp_rw [hsnd]
              simp
          rw [hw_sum]
          apply Submodule.sum_mem; intro j _
          apply Submodule.smul_mem; apply Submodule.subset_span
          simp only [Set.mem_iUnion, Finset.mem_coe, slotSet, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨i₀, hi₀, Or.inr ⟨j, rfl⟩⟩
        have hadd := Submodule.add_mem _ hu_mem hw_mem
        simpa using hadd
      have hfin_ge : Module.finrank ℝ D_J + h_aux ≤
          Module.finrank ℝ (Submodule.span ℝ (⋃ i ∈ I, (slotSet i : Set V))) := by
        let eProd : (D_J.prod (⊤ : Submodule ℝ (Fin h_aux → ℝ))) ≃ₗ[ℝ] D_J × (Fin h_aux → ℝ) :=
          { toFun := fun x => (⟨x.1.1, x.2.1⟩, x.1.2)
            invFun := fun p => ⟨(p.1.1, p.2), p.1.2, trivial⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        have h1 := Submodule.finrank_mono hspan_ge
        rw [eProd.finrank_eq, Module.finrank_prod, Module.finrank_pi, Fintype.card_fin] at h1
        exact h1
      have havg := dim_span_quads_ge hN J
      have hJ_le_m : J.card ≤ m := by
        calc J.card ≤ (Finset.univ : Finset (QuadIdx N)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = m := by rw [Finset.card_univ, card_strict_quads]
      have hmul : m * I.card ≤ m * (Module.finrank ℝ D_J + h_aux) := by
        have h1 : m * I.card ≤ m * (k * J.card) := Nat.mul_le_mul_left m hI_le_kJ
        by_cases hkmR : k * m ≤ R
        · have h2 : m * (k * J.card) ≤ R * J.card := by
            calc m * (k * J.card) = (k * m) * J.card := by ring
              _ ≤ R * J.card := Nat.mul_le_mul_right _ hkmR
          have h3 : R * J.card ≤ m * (Module.finrank ℝ D_J + h_aux) :=
            le_trans havg (Nat.mul_le_mul_left m (Nat.le_add_right _ _))
          exact le_trans h1 (le_trans h2 h3)
        · have h2 : m * (k * J.card) ≤ R * J.card + m * (k * m - R) := by
            have hRlt : R ≤ k * m := le_of_not_ge hkmR
            zify [hRlt, hJ_le_m]
            nlinarith
          have h3 : R * J.card + m * h_aux ≤ m * (Module.finrank ℝ D_J + h_aux) := by
            rw [Nat.mul_add]
            exact Nat.add_le_add_right havg _
          exact le_trans h1 (le_trans h2 h3)
      exact le_trans (Nat.le_of_mul_le_mul_left hmul hm_pos) hfin_ge
    obtain ⟨f, hf_mem, hf_li⟩ := rado_linear_selection (k * m) slotSet hrado
    -- Split f into real indices (f i ∈ image realVec) and auxiliary indices (f i ∈ image auxVec)
    let realIdx : Finset (Fin (k * m)) :=
      Finset.univ.filter (fun i => ∃ idx : Fin 4, f i = realVec ((slotEquiv i).1, idx))
    let auxIdx : Finset (Fin (k * m)) := Finset.univ \ realIdx
    have haux_le : auxIdx.card ≤ h_aux := by
      have hli_aux : LinearIndependent ℝ (fun i : auxIdx => (f i.1).2) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have h0 : ∑ i : auxIdx, c i • f i.1 = 0 := by
          apply Prod.ext
          · change (∑ i : auxIdx, (c i • f i.1 : (TriCoord N → ℝ) × (Fin h_aux → ℝ))).1 = 0
            rw [Prod.fst_sum]
            apply Finset.sum_eq_zero; intro i _
            rw [Prod.smul_fst]
            have hmem := hf_mem i.1
            simp only [slotSet, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hmem
            have hnot_real : ¬ ∃ idx : Fin 4, f i.1 = realVec ((slotEquiv i.1).1, idx) := by
              have hi := (Finset.mem_sdiff.mp i.2).2
              simpa [realIdx] using hi
            rcases hmem with ⟨idx, hidx⟩ | ⟨j, hj⟩
            · exact absurd ⟨idx, hidx.symm⟩ hnot_real
            · rw [← hj]; simp [auxVec]
          · change (∑ i : auxIdx, (c i • f i.1 : (TriCoord N → ℝ) × (Fin h_aux → ℝ))).2 = 0
            rw [Prod.snd_sum]
            have hcongr : ∑ i : auxIdx, (c i • f i.1 : (TriCoord N → ℝ) × (Fin h_aux → ℝ)).2 =
                ∑ i : auxIdx, c i • (f i.1).2 := Finset.sum_congr rfl fun _ _ => rfl
            rw [hcongr]
            exact hc
        have hli_sub := hf_li.comp (fun i : auxIdx => i.1) Subtype.val_injective
        exact Fintype.linearIndependent_iff.mp hli_sub c h0
      calc auxIdx.card = Fintype.card auxIdx := (Fintype.card_coe auxIdx).symm
        _ = Module.finrank ℝ (Submodule.span ℝ (Set.range (fun i : auxIdx => (f i.1).2))) :=
            (finrank_span_eq_card hli_aux).symm
        _ ≤ Module.finrank ℝ (Fin h_aux → ℝ) := Submodule.finrank_le _
        _ = h_aux := by rw [Module.finrank_pi, Fintype.card_fin]
    have hreal_ge : min R (k * m) ≤ realIdx.card := by
      have htot : realIdx.card + auxIdx.card = k * m := by
        have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ realIdx)
        rw [Finset.card_univ, Fintype.card_fin] at this
        change auxIdx.card + realIdx.card = k * m at this
        omega
      dsimp only [h_aux, R] at haux_le ⊢
      omega
    -- Extract the hub choices Q from realIdx
    have hpick : ∀ i : realIdx, ∃ idx : Fin 4, f i.1 = realVec ((slotEquiv i.1).1, idx) :=
      fun i => (Finset.mem_filter.mp i.2).2
    choose idxOf hidxOf using hpick
    let Q : Finset (HubSpec N) := Finset.univ.image (fun i : realIdx => ((slotEquiv i.1).1, idxOf i))
    have hQ_budget : ∀ q : QuadIdx N, (Q.filter (fun h => h.1 = q)).card ≤ k := by
      intro q
      let pre : Finset realIdx := Finset.univ.filter (fun i => (slotEquiv i.1).1 = q)
      have hsub : Q.filter (fun h => h.1 = q) ⊆ pre.image (fun i => ((slotEquiv i.1).1, idxOf i)) := by
        intro h hh
        obtain ⟨hQ, hhq⟩ := Finset.mem_filter.mp hh
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hQ
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhq⟩)
      have hpre_le : pre.card ≤ k := by
        let toK : pre → Fin k := fun ⟨i, _⟩ => (slotEquiv i.1).2
        have htoK_inj : Function.Injective toK := by
          intro ⟨⟨i₁, hi₁⟩, hp₁⟩ ⟨⟨i₂, hi₂⟩, hp₂⟩ heq
          apply Subtype.ext; apply Subtype.ext
          have h1 : (slotEquiv i₁).1 = q := (Finset.mem_filter.mp hp₁).2
          have h2 : (slotEquiv i₂).1 = q := (Finset.mem_filter.mp hp₂).2
          exact slotEquiv.injective (Prod.ext (h1.trans h2.symm) heq)
        calc pre.card = Fintype.card pre := (Fintype.card_coe pre).symm
          _ ≤ Fintype.card (Fin k) := Fintype.card_le_of_injective toK htoK_inj
          _ = k := Fintype.card_fin k
      exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le hpre_le)
    have hQ_rank_ge : realIdx.card ≤ testRank Q := by
      have hli_real : LinearIndependent ℝ (fun i : realIdx => hubRow ((slotEquiv i.1).1, idxOf i)) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have h0 : ∑ i : realIdx, c i • f i.1 = 0 := by
          apply Prod.ext
          · change (∑ i : realIdx, (c i • f i.1 : (TriCoord N → ℝ) × (Fin h_aux → ℝ))).1 = 0
            rw [Prod.fst_sum]
            have h1 : ∀ i : realIdx, (c i • f i.1 : (TriCoord N → ℝ) × (Fin h_aux → ℝ)).1 =
                c i • hubRow ((slotEquiv i.1).1, idxOf i) :=
              fun i => congrArg (c i • ·) (congrArg Prod.fst (hidxOf i))
            rw [Finset.sum_congr rfl fun i _ => h1 i]
            exact hc
          · change (∑ i : realIdx, (c i • f i.1 : (TriCoord N → ℝ) × (Fin h_aux → ℝ))).2 = 0
            rw [Prod.snd_sum]
            apply Finset.sum_eq_zero; intro i _
            rw [Prod.smul_snd, hidxOf i]; simp [realVec]
        exact Fintype.linearIndependent_iff.mp (hf_li.comp (fun i : realIdx => i.1) Subtype.val_injective) c h0
      have hspan_le : Submodule.span ℝ (Set.range (fun i : realIdx => hubRow ((slotEquiv i.1).1, idxOf i))) ≤
          Submodule.span ℝ (hubRow '' (Q : Set (HubSpec N))) := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        apply Submodule.subset_span
        exact ⟨((slotEquiv i.1).1, idxOf i), Finset.mem_image_of_mem _ (Finset.mem_univ i), rfl⟩
      calc realIdx.card = Fintype.card realIdx := (Fintype.card_coe realIdx).symm
        _ = Module.finrank ℝ (Submodule.span ℝ (Set.range (fun i : realIdx => hubRow ((slotEquiv i.1).1, idxOf i)))) :=
            (finrank_span_eq_card hli_real).symm
        _ ≤ testRank Q := Submodule.finrank_mono hspan_le
    refine ⟨Q, hQ_budget, le_antisymm (hupper k Q hQ_budget) (le_trans hreal_ge hQ_rank_ge)⟩
  · -- Cutoffs: N = 4 or 5
    rintro (rfl | rfl) <;> dsimp only [R] <;> decide
  · -- Cutoffs: 6 ≤ N ≤ 9
    rintro ⟨h6, h9⟩
    dsimp only [R]
    interval_cases N <;> decide
  · -- Cutoffs: 10 ≤ N
    intro h10
    have hmul : 24 * R ≤ 24 * (1 * N.choose 4) := by
      have h1 : 24 * R = 4 * ((N - 2) * (N - 3) * (2 * N + 1)) := by omega
      rw [h1, one_mul, hC4_mul24]
      have h2 : 4 * (2 * N + 1) ≤ N * (N - 1) := by
        obtain ⟨n, rfl⟩ : ∃ n, N = n + 10 := ⟨N - 10, by omega⟩
        have hs1 : n + 10 - 1 = n + 9 := by omega
        rw [hs1]
        nlinarith
      calc 4 * ((N - 2) * (N - 3) * (2 * N + 1))
          = (4 * (2 * N + 1)) * ((N - 2) * (N - 3)) := by ring
        _ ≤ (N * (N - 1)) * ((N - 2) * (N - 3)) := Nat.mul_le_mul_right _ h2
        _ = N * (N - 1) * (N - 2) * (N - 3) := by ring
    omega
  · -- Every choice of ≥ 3 hubs per four-set achieves rank R!
    intro Q hQ3
    have hspan_eq : Submodule.span ℝ (hubRow '' (Q : Set (HubSpec N))) =
        Submodule.span ℝ (Set.range (hubRow : HubSpec N → TriCoord N → ℝ)) := by
      apply le_antisymm
      · apply Submodule.span_mono; rintro _ ⟨h, _, rfl⟩; exact ⟨h, rfl⟩
      · rw [Submodule.span_le]
        rintro _ ⟨⟨q, idx⟩, rfl⟩
        by_cases hmem : (q, idx) ∈ Q
        · exact Submodule.subset_span ⟨(q, idx), hmem, rfl⟩
        · -- Since ≥ 3 hubs on q lie in Q and (q, idx) ∉ Q, ALL 3 OTHER hubs on q lie in Q!
          have hother : ∀ j : Fin 4, j ≠ idx → (q, j) ∈ Q := by
            intro j hji
            by_contra hnot
            have hsub : Q.filter (fun h => h.1 = q) ⊆
                ((Finset.univ.erase idx).erase j).image (fun i => (q, i)) := by
              intro ⟨q', i'⟩ hh
              obtain ⟨hQ, hq'⟩ := Finset.mem_filter.mp hh
              dsimp only at hq'; subst hq'
              have hi1 : i' ≠ idx := fun heq => hmem (heq ▸ hQ)
              have hi2 : i' ≠ j := fun heq => hnot (heq ▸ hQ)
              exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hi2, Finset.mem_erase.mpr ⟨hi1, Finset.mem_univ _⟩⟩)
            have hc1 := hQ3 q
            have hc2 : (((Finset.univ.erase idx).erase j).image (fun i => (q, i))).card ≤ 2 := by
              calc (((Finset.univ.erase idx).erase j).image (fun i => (q, i))).card
                  ≤ ((Finset.univ.erase idx).erase j).card := Finset.card_image_le
                _ = 2 := by
                    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩),
                        Finset.card_erase_of_mem (Finset.mem_univ idx), Finset.card_univ, Fintype.card_fin]
            have hc3 := Finset.card_le_card hsub
            omega
          have hid := hubRow_four_sum_zero q
          fin_cases idx
          · change hubRow (q, 0) ∈ Submodule.span ℝ (hubRow '' (Q : Set (HubSpec N)))
            have heq : hubRow (q, 0) = hubRow (q, 1) - hubRow (q, 2) + hubRow (q, 3) := by
              ext c; have := congrFun hid c; simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at this ⊢; linarith
            rw [heq]
            exact Submodule.add_mem _ (Submodule.sub_mem _
              (Submodule.subset_span ⟨(q, 1), hother 1 (by decide), rfl⟩)
              (Submodule.subset_span ⟨(q, 2), hother 2 (by decide), rfl⟩))
              (Submodule.subset_span ⟨(q, 3), hother 3 (by decide), rfl⟩)
          · change hubRow (q, 1) ∈ Submodule.span ℝ (hubRow '' (Q : Set (HubSpec N)))
            have heq : hubRow (q, 1) = hubRow (q, 0) + hubRow (q, 2) - hubRow (q, 3) := by
              ext c; have := congrFun hid c; simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at this ⊢; linarith
            rw [heq]
            exact Submodule.sub_mem _ (Submodule.add_mem _
              (Submodule.subset_span ⟨(q, 0), hother 0 (by decide), rfl⟩)
              (Submodule.subset_span ⟨(q, 2), hother 2 (by decide), rfl⟩))
              (Submodule.subset_span ⟨(q, 3), hother 3 (by decide), rfl⟩)
          · change hubRow (q, 2) ∈ Submodule.span ℝ (hubRow '' (Q : Set (HubSpec N)))
            have heq : hubRow (q, 2) = hubRow (q, 1) + hubRow (q, 3) - hubRow (q, 0) := by
              ext c; have := congrFun hid c; simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at this ⊢; linarith
            rw [heq]
            exact Submodule.sub_mem _ (Submodule.add_mem _
              (Submodule.subset_span ⟨(q, 1), hother 1 (by decide), rfl⟩)
              (Submodule.subset_span ⟨(q, 3), hother 3 (by decide), rfl⟩))
              (Submodule.subset_span ⟨(q, 0), hother 0 (by decide), rfl⟩)
          · change hubRow (q, 3) ∈ Submodule.span ℝ (hubRow '' (Q : Set (HubSpec N)))
            have heq : hubRow (q, 3) = hubRow (q, 0) - hubRow (q, 1) + hubRow (q, 2) := by
              ext c; have := congrFun hid c; simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at this ⊢; linarith
            rw [heq]
            exact Submodule.add_mem _ (Submodule.sub_mem _
              (Submodule.subset_span ⟨(q, 0), hother 0 (by decide), rfl⟩)
              (Submodule.subset_span ⟨(q, 1), hother 1 (by decide), rfl⟩))
              (Submodule.subset_span ⟨(q, 2), hother 2 (by decide), rfl⟩)
    unfold testRank
    rw [hspan_eq, hdim_all]
  · -- Universal deficient 2-hub choice for every N ≥ 4
    let v0 : Fin N := ⟨0, by omega⟩
    let v1 : Fin N := ⟨1, by omega⟩
    let v2 : Fin N := ⟨2, by omega⟩
    let v3 : Fin N := ⟨3, by omega⟩
    let t0 : TriIdx N := ⟨(v0, v1, v2), by simp [v0, v1, Fin.lt_def], by simp [v1, v2, Fin.lt_def]⟩
    let Q : Finset (HubSpec N) :=
      Finset.univ.filter fun h =>
        if h.1.1.1 = v0 ∧ h.1.1.2.1 = v1 ∧ h.1.1.2.2.1 = v2 then h.2 = 0 ∨ h.2 = 3
        else h.2 = 0 ∨ h.2 = 1
    refine ⟨Q, ?_, ?_⟩
    · intro q
      by_cases hq : q.1.1 = v0 ∧ q.1.2.1 = v1 ∧ q.1.2.2.1 = v2
      · have heq : Q.filter (fun h => h.1 = q) = {(q, 0), (q, 3)} := by
          ext ⟨q', i'⟩
          simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨hcond, rfl⟩; simp only [hq, ↓reduceIte] at hcond
            rcases hcond with rfl | rfl <;> simp
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [hq]
        rw [heq, Finset.card_pair (fun h => (by decide : (0 : Fin 4) ≠ 3) (congrArg Prod.snd h))]
      · have heq : Q.filter (fun h => h.1 = q) = {(q, 0), (q, 1)} := by
          ext ⟨q', i'⟩
          simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨hcond, rfl⟩; simp only [hq] at hcond
            rcases hcond with rfl | rfl <;> simp
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [hq]
        rw [heq, Finset.card_pair (fun h => (by decide : (0 : Fin 4) ≠ 1) (congrArg Prod.snd h))]
    · -- Every h ∈ Q vanishes on coordinate (t0, 0), whereas hubRow (⟨(0,1,2,3)⟩, 1) (t0, 0) = 1 ≠ 0!
      have hzero_Q : ∀ h ∈ Q, hubRow h (t0, 0) = 0 := by
        intro ⟨q, idx⟩ hh
        have hcond := (Finset.mem_filter.mp hh).2
        dsimp only at hcond
        by_cases hq : q.1.1 = v0 ∧ q.1.2.1 = v1 ∧ q.1.2.2.1 = v2
        · rw [if_pos hq] at hcond
          rcases hcond with rfl | rfl
          · -- hub = v0: every term yCoeff v0 b c (t0, 0) has b ≠ v0 and c ≠ v0 => pos_b = pos_c = 0!
            obtain ⟨h1, h2, h3, _, _, _, _, _⟩ := hubTuple_distinct (q, 0)
            have ha0 : (hubTuple (q, 0)).1 = v0 := hq.1
            have hy0 : ∀ b c : Fin N, v0 ≠ b → v0 ≠ c → yCoeff v0 b c (t0, 0) = 0 := by
              intro b c hb hc; unfold yCoeff; dsimp only
              have ht1 : t0.1.1 = v0 := rfl
              rw [ht1]
              by_cases hcond : (v0 = v0 ∨ v0 = t0.1.2.1 ∨ v0 = t0.1.2.2) ∧
                  (b = v0 ∨ b = t0.1.2.1 ∨ b = t0.1.2.2) ∧
                  (c = v0 ∨ c = t0.1.2.1 ∨ c = t0.1.2.2) ∧ v0 ≠ b ∧ v0 ≠ c ∧ b ≠ c
              · rw [if_pos hcond]; simp [hb.symm, hc.symm]
              · rw [if_neg hcond]
            unfold hubRow; rw [ha0]
            rw [hy0 _ _ (ha0 ▸ h1) (ha0 ▸ h2), hy0 _ _ (ha0 ▸ h2) (ha0 ▸ h3), hy0 _ _ (ha0 ▸ h3) (ha0 ▸ h1)]
            ring
          · -- hub = q.2.2.2 > v2, so hub ∉ {v0, v1, v2}, hence every yCoeff = 0 on t0!
            have ha_gt : v2 < q.1.2.2.2 := hq.2.2 ▸ q.2.2.2
            have ha_not : q.1.2.2.2 ≠ v0 ∧ q.1.2.2.2 ≠ v1 ∧ q.1.2.2.2 ≠ v2 :=
              ⟨ne_of_gt (lt_trans (by simp [v0, v2, Fin.lt_def]) ha_gt),
               ne_of_gt (lt_trans (by simp [v1, v2, Fin.lt_def]) ha_gt), ne_of_gt ha_gt⟩
            have hy0 : ∀ b c : Fin N, yCoeff q.1.2.2.2 b c (t0, 0) = 0 := by
              intro b c; unfold yCoeff; dsimp only
              rw [if_neg (by simp [t0, ha_not.1, ha_not.2.1, ha_not.2.2])]
            unfold hubRow; dsimp only [hubTuple]
            rw [hy0, hy0, hy0]; ring
        · -- {v0, v1, v2} is NOT a subset of q! (Since v0 < v1 < v2 are the 3 smallest elements of Fin N!)
          have hnot_sub : ¬ (v0 ∈ ({q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2} : Finset (Fin N)) ∧
              v1 ∈ ({q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2} : Finset (Fin N)) ∧
              v2 ∈ ({q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2} : Finset (Fin N))) := by
            rintro ⟨m0, m1, m2⟩
            apply hq
            have h01 := q.2.1; have h12 := q.2.2.1; have h23 := q.2.2.2
            have hq0 : q.1.1 = v0 := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at m0
              rcases m0 with h | h | h | h
              · exact h.symm
              · exfalso; exact absurd (h ▸ h01) (by simp [v0, Fin.lt_def])
              · exfalso; exact absurd (h ▸ lt_trans h01 h12) (by simp [v0, Fin.lt_def])
              · exfalso; exact absurd (h ▸ lt_trans (lt_trans h01 h12) h23) (by simp [v0, Fin.lt_def])
            have hq1 : q.1.2.1 = v1 := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at m1
              rcases m1 with h | h | h | h
              · exfalso; exact absurd (hq0.symm.trans h.symm) (by simp [v0, v1, Fin.ext_iff])
              · exact h.symm
              · exfalso
                have hgt0 : v0 < q.1.2.1 := hq0 ▸ h01
                have hlt1 : q.1.2.1 < v1 := h ▸ h12
                simp [v0, v1, Fin.lt_def] at hgt0 hlt1; omega
              · exfalso
                have hgt0 : v0 < q.1.2.1 := hq0 ▸ h01
                have hlt1 : q.1.2.1 < v1 := h ▸ lt_trans h12 h23
                simp [v0, v1, Fin.lt_def] at hgt0 hlt1; omega
            have hq2 : q.1.2.2.1 = v2 := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at m2
              rcases m2 with h | h | h | h
              · exfalso; exact absurd (hq0.symm.trans h.symm) (by simp [v0, v2, Fin.ext_iff])
              · exfalso; exact absurd (hq1.symm.trans h.symm) (by simp [v1, v2, Fin.ext_iff])
              · exact h.symm
              · exfalso
                have hgt1 : v1 < q.1.2.2.1 := hq1 ▸ h12
                have hlt2 : q.1.2.2.1 < v2 := h ▸ h23
                simp [v1, v2, Fin.lt_def] at hgt1 hlt2; omega
            exact ⟨hq0, hq1, hq2⟩
          have hy0 : ∀ a b c : Fin N,
              a ∈ ({q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2} : Finset (Fin N)) →
              b ∈ ({q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2} : Finset (Fin N)) →
              c ∈ ({q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2} : Finset (Fin N)) →
              yCoeff a b c (t0, 0) = 0 := by
            intro a b c ha hb hc
            unfold yCoeff; dsimp only
            by_cases h : (a = t0.1.1 ∨ a = t0.1.2.1 ∨ a = t0.1.2.2) ∧
                (b = t0.1.1 ∨ b = t0.1.2.1 ∨ b = t0.1.2.2) ∧
                (c = t0.1.1 ∨ c = t0.1.2.1 ∨ c = t0.1.2.2) ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c
            · exfalso
              have hsub : ({a, b, c} : Finset (Fin N)) = {v0, v1, v2} := by
                have h1 : ({a, b, c} : Finset (Fin N)) ⊆ {v0, v1, v2} := by
                  intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
                  rcases hx with rfl | rfl | rfl; exact h.1; exact h.2.1; exact h.2.2.1
                have hcA : ({a, b, c} : Finset (Fin N)).card = 3 := by
                  rw [Finset.card_insert_of_notMem (by simp [h.2.2.2.1, h.2.2.2.2.1]), Finset.card_pair h.2.2.2.2.2]
                have hcB : ({v0, v1, v2} : Finset (Fin N)).card = 3 := by
                  rw [Finset.card_insert_of_notMem (by simp [v0, v1, v2, Fin.ext_iff]),
                      Finset.card_pair (by simp [v1, v2, Fin.ext_iff])]
                exact Finset.eq_of_subset_of_card_le h1 (by omega)
              have hinc : ({v0, v1, v2} : Finset (Fin N)) ⊆ {q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2} := by
                rw [← hsub]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl | rfl <;> assumption
              exact hnot_sub ⟨hinc (by simp), hinc (by simp), hinc (by simp)⟩
            · rw [if_neg h]
          have hmem : ∀ x ∈ ({(hubTuple (q, idx)).1, (hubTuple (q, idx)).2.1,
              (hubTuple (q, idx)).2.2.1, (hubTuple (q, idx)).2.2.2} : Finset (Fin N)),
              x ∈ ({q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2} : Finset (Fin N)) := by
            fin_cases idx <;> intro x hx <;> simp only [hubTuple, Finset.mem_insert, Finset.mem_singleton] at hx ⊢ <;>
              (rcases hx with rfl | rfl | rfl | rfl <;> simp)
          unfold hubRow
          rw [hy0 _ _ _ (hmem _ (by simp)) (hmem _ (by simp)) (hmem _ (by simp)),
              hy0 _ _ _ (hmem _ (by simp)) (hmem _ (by simp)) (hmem _ (by simp)),
              hy0 _ _ _ (hmem _ (by simp)) (hmem _ (by simp)) (hmem _ (by simp))]
          ring
      let q0 : QuadIdx N := ⟨(v0, v1, v2, v3), by simp [v0, v1, Fin.lt_def],
        by simp [v1, v2, Fin.lt_def], by simp [v2, v3, Fin.lt_def]⟩
      have hnz : hubRow (q0, 1) (t0, 0) = 1 := by
        unfold hubRow hubTuple yCoeff
        simp [q0, t0, v0, v1, v2, v3, Fin.ext_iff]
      have hstrict : Submodule.span ℝ (hubRow '' (Q : Set (HubSpec N))) <
          Submodule.span ℝ (Set.range (hubRow : HubSpec N → TriCoord N → ℝ)) := by
        refine lt_of_le_of_ne (Submodule.span_mono (by rintro _ ⟨h, _, rfl⟩; exact ⟨h, rfl⟩)) ?_
        intro heq
        have hmem : hubRow (q0, 1) ∈ Submodule.span ℝ (hubRow '' (Q : Set (HubSpec N))) := by
          rw [heq]; exact Submodule.subset_span ⟨(q0, 1), rfl⟩
        have h0 : hubRow (q0, 1) (t0, 0) = 0 := by
          refine Submodule.span_induction (p := fun v _ => v (t0, 0) = 0) ?_ ?_ ?_ ?_ hmem
          · rintro _ ⟨h, hh, rfl⟩; exact hzero_Q h hh
          · rfl
          · intro a b _ _ ha hb; simp [ha, hb]
          · intro c a _ ha; simp [ha]
        linarith
      dsimp only [R]; rw [← hdim_all]
      exact Submodule.finrank_lt_finrank_of_lt hstrict

end PlanarAngleRealizability
