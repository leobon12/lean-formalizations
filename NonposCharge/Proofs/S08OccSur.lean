import NonposCharge.Proofs.S08OccCut

/-!
# Proposition 8.2 (`prop:occupation`), part 3: the graph `G'` of Step 3
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Occ

variable {d : ℕ}

theorem graphLen_union_le (ξ : ℝ) (a : ℕ) (f : Space d → ℝ) (A B : Set (Space d)) : graphLen ξ a f (A ∪ B) ≤ graphLen ξ a f A + graphLen ξ a f B :=
  lintegral_union_le _ _ _

theorem graphLen_biUnion_le {ι : Type*} (ξ : ℝ) (a : ℕ) (f : Space d → ℝ) (T : Finset ι) (A : ι → Set (Space d)) :
    graphLen ξ a f (⋃ i ∈ T, A i) ≤ ∑ i ∈ T, graphLen ξ a f (A i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [graphLen]
  | insert i T hi ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
    exact (graphLen_union_le ξ a f _ _).trans (add_le_add le_rfl ih)

theorem sum_graphLen_le {ι : Type*} (ξ : ℝ) (a : ℕ) (f : Space d → ℝ) (T : Finset ι) (A : ι → Set (Space d)) (hd : (T : Set ι).PairwiseDisjoint A)
    (hm : ∀ i ∈ T, MeasurableSet (A i)) {B : Set (Space d)} (h : ∀ i ∈ T, A i ⊆ B) : ∑ i ∈ T, graphLen ξ a f (A i) ≤ graphLen ξ a f B := by
  simp only [graphLen]
  rw [← lintegral_biUnion_finset hd hm]
  exact lintegral_mono_set (iUnion₂_subset h)

theorem graphLen_le_eLen (ξ : ℝ) (a : ℕ) (f : Space d → ℝ) {A : Set (Space d)} (hA : MeasurableSet A) {c : ℝ} (hc : 0 ≤ c) (h : ∀ x ∈ A, phiW a x ≤ c) :
    graphLen ξ a f A ≤ ENNReal.ofReal c * eLen ξ f A := by
  rw [eLen, graphLen, graphLen, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' hA fun x hx => ?_
  rw [dens_zero, ← ENNReal.ofReal_mul hc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (h x hx) (Real.exp_pos _).le)

theorem eLen_le_graphLen (ξ : ℝ) (a : ℕ) (f : Space d → ℝ) {A : Set (Space d)} (hA : MeasurableSet A) {c : ℝ} (hc : 0 ≤ c) (h : ∀ x ∈ A, c ≤ phiW a x) :
    ENNReal.ofReal c * eLen ξ f A ≤ graphLen ξ a f A := by
  rw [eLen, graphLen, graphLen, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' hA fun x hx => ?_
  rw [dens_zero, ← ENNReal.ofReal_mul hc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (h x hx) (Real.exp_pos _).le)

theorem isConnected_star {ι : Type*} {G₀ : Set (Space d)} (h₀ : IsConnected G₀) (T : Finset ι) {A : ι → Set (Space d)} (hA : ∀ i ∈ T, IsPreconnected (A i))
    (hi : ∀ i ∈ T, (G₀ ∩ A i).Nonempty) : IsConnected (G₀ ∪ ⋃ i ∈ T, A i) := by
  obtain ⟨x, hx⟩ := h₀.nonempty
  refine ⟨⟨x, Or.inl hx⟩, isPreconnected_of_forall x fun y hy => ?_⟩
  rcases hy with hy | hy
  · exact ⟨G₀, subset_union_left, hx, hy, h₀.isPreconnected⟩
  · obtain ⟨i, hiT, hy⟩ := mem_iUnion₂.1 hy
    exact ⟨G₀ ∪ A i, union_subset_union_right _ (subset_biUnion_of_mem (u := A) hiT), Or.inl hx, Or.inr hy, h₀.isPreconnected.union' (hi i hiT) (hA i hiT)⟩

/-- The components of `G \ C°_{2w}(z)` which leave `C°_{3w}(z)`. -/
theorem exists_components {G : Set (Space d)} (hG : IsPreconnected G) (hGs : SegU G) {z : Space d} {w : ℝ} (hw : 0 < w) (hx : ∃ x ∈ G, supD z x < 2 * w)
    (hy : ∃ y ∈ G, 3 * w ≤ supD z y) :
    ∃ T : Finset (Set (Space d)), T.Nonempty ∧ (T : Set (Set (Space d))).PairwiseDisjoint id ∧ (∀ K ∈ T, SegU K ∧ IsPreconnected K ∧ K ⊆ G \ obox z (2 * w) ∧
      (∃ x ∈ K, supD z x ≤ 2 * w) ∧ ∃ y ∈ K, 3 * w ≤ supD z y) ∧ ∀ y ∈ G, 3 * w ≤ supD z y → ∃ K ∈ T, y ∈ K := by
  classical
  obtain ⟨x₀, hx₀, hx₀'⟩ := hx
  have hR : SegU (G \ obox z (2 * w)) := hGs.diff (HigherDimLFPP.DGZ.convex_obox z _) (HigherDimLFPP.DGZ.isOpen_obox z _)
  have hw2 : 0 < 2 * w := by linarith
  have hout : ∀ y ∈ G, 3 * w ≤ supD z y → y ∈ G \ obox z (2 * w) := fun y hy h => ⟨hy, fun h' => by linarith [(supD_lt_iff hw2).2 h']⟩
  obtain ⟨F, hF⟩ := id hR
  set c : Space d → Set (Space d) := connectedComponentIn (G \ obox z (2 * w)) with hc
  set T := (F.filter fun e => ∃ y ∈ c e.1, 3 * w ≤ supD z y).image fun e => c e.1 with hT
  have hcov : ∀ y ∈ G, 3 * w ≤ supD z y → ∃ K ∈ T, y ∈ K := fun y hy h => by
    have h1 := hout y hy h
    have h2 := h1
    rw [hF] at h2
    obtain ⟨e, he, hye⟩ := mem_iUnion₂.1 h2
    have h3 : y ∈ c e.1 := by
      rw [hc, hF]
      have h4 : e.1 ∈ ⋃ e ∈ F, segment ℝ e.1 e.2 := mem_iUnion₂.2 ⟨e, he, left_mem_segment ℝ _ _⟩
      exact segment_subset_comp he (mem_connectedComponentIn h4) (left_mem_segment ℝ _ _) hye
    exact ⟨c e.1, Finset.mem_image.2 ⟨e, Finset.mem_filter.2 ⟨he, y, h3, h⟩, rfl⟩, h3⟩
  refine ⟨T, ?_, ?_, fun K hK => ?_, hcov⟩
  · obtain ⟨y, hy, hy'⟩ := hy
    obtain ⟨K, hK, -⟩ := hcov y hy hy'
    exact ⟨K, hK⟩
  · intro K hK K' hK' hne
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hK)
    obtain ⟨e', -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hK')
    refine disjoint_left.2 fun x hx hx' => hne ?_
    exact (connectedComponentIn_eq hx).trans (connectedComponentIn_eq hx').symm
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hK
    obtain ⟨-, y, hy, hy'⟩ := Finset.mem_filter.1 he
    refine ⟨segU_comp hR _, isPreconnected_connectedComponentIn, connectedComponentIn_subset _ _, ?_, y, hy, hy'⟩
    have h1 := connectedComponentIn_eq hy
    change ∃ x ∈ connectedComponentIn _ e.1, _
    rw [h1]
    exact comp_meets hG hGs hw2 hx₀ hx₀' (connectedComponentIn_subset _ _ hy)

/-- **Step 3**: the part of `G` in `C°_{2w}(z)` is removed, and the rest is connected in a good annulus. -/
theorem surgery {ξ : ℝ} (a : ℕ) {f : Space d → ℝ} (hf : Continuous f) {G : Set (Space d)} (hG : G ∈ segGraphs d) {z : Space d} {w ρ : ℝ} (hw : 0 < w) (hρ : 0 ≤ ρ)
    (h : AnnGood ξ f z w ρ) (hz : ann z w ⊆ obox 0 8) {c : ℝ} (hc : 0 < c) (hΦ : ∀ x ∈ ann z w, c ≤ phiW a x ∧ phiW a x ≤ 4 * c)
    (hx : ∃ x ∈ G, supD z x < 2 * w) (hy : ∃ y ∈ G, 3 * w ≤ supD z y) :
    ∃ G' ∈ segGraphs d, (∀ x ∈ G, 3 * w ≤ supD z x → x ∈ G') ∧
      graphLen ξ a f G' + graphLen ξ a f (G ∩ obox z (2 * w)) ≤ graphLen ξ a f G + ENNReal.ofReal (16 * ρ) * graphLen ξ a f (G ∩ ann z w) := by
  classical
  obtain ⟨hGc, hG8, hGs⟩ := hG
  have hGs : SegU G := hGs
  obtain ⟨T, hTn, hTd, hT, hcov⟩ := exists_components hGc.isPreconnected hGs hw hx hy
  obtain ⟨G₀, h₀, h₀s, h₀a, hatt⟩ := h
  have key := fun K (hK : K ∈ T) => AnnGood.attach hf hw hatt (hT K hK).1 (hT K hK).2.1 (hT K hK).2.2.2.1 (hT K hK).2.2.2.2
  choose! A hA using fun K hK => (key K hK).2
  have hU : MeasurableSet (obox z (2 * w)) := (HigherDimLFPP.DGZ.isOpen_obox z _).measurableSet
  have hTd' : (T : Set (Set (Space d))).PairwiseDisjoint fun K => K ∩ ann z w := fun K hK K' hK' hne =>
    (hTd hK hK' hne).mono inter_subset_left inter_subset_left
  -- the cost of one piece in the annulus
  have hcost : ∀ B : Set (Space d), SegU B → B ⊆ ann z w → ∀ L : Set (Space d), MeasurableSet L → eLen ξ f B ≤ ENNReal.ofReal ρ * (2 * eLen ξ f (L ∩ ann z w)) →
      graphLen ξ a f B ≤ ENNReal.ofReal (8 * ρ) * graphLen ξ a f (L ∩ ann z w) := fun B hB hBa L hL hle => by
    have e1 := graphLen_le_eLen ξ a f hB.measurableSet (by positivity : 0 ≤ 4 * c) fun x hx => (hΦ x (hBa hx)).2
    have e2 := eLen_le_graphLen ξ a f (hL.inter (measurableSet_ann z w)) hc.le fun x hx => (hΦ x hx.2).1
    calc graphLen ξ a f B ≤ ENNReal.ofReal (4 * c) * (ENNReal.ofReal ρ * (2 * eLen ξ f (L ∩ ann z w))) := e1.trans (mul_le_mul' le_rfl hle)
      _ = ENNReal.ofReal (8 * ρ) * (ENNReal.ofReal c * eLen ξ f (L ∩ ann z w)) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8), show ENNReal.ofReal 8 = ENNReal.ofReal 4 * 2 by
          rw [show (8 : ℝ) = 4 * 2 by norm_num, ENNReal.ofReal_mul (by norm_num)]; norm_num]
        ring
      _ ≤ _ := mul_le_mul' le_rfl e2
  refine ⟨G₀ ∪ ⋃ K ∈ T, (K ∪ A K), ⟨?_, ?_, ?_⟩, fun x hx hx' => ?_, ?_⟩
  · exact isConnected_star h₀ T (fun K hK => (hT K hK).2.1.union' (hA K hK).2.2.2.2.1 (hA K hK).1.isPreconnected)
      fun K hK => by obtain ⟨x, hx1, hx2⟩ := (hA K hK).2.2.2.1; exact ⟨x, hx2, Or.inr hx1⟩
  · exact union_subset (h₀a.trans hz) (iUnion₂_subset fun K hK => union_subset (((hT K hK).2.2.1.trans sdiff_subset).trans hG8) ((hA K hK).2.2.1.trans hz))
  · exact h₀s.union (SegU.biUnion T fun K hK => (hT K hK).1.union (hA K hK).2.1)
  · obtain ⟨K, hK, hxK⟩ := hcov x hx hx'
    exact Or.inr (mem_iUnion₂.2 ⟨K, hK, Or.inl hxK⟩)
  · have e0 : graphLen ξ a f G₀ ≤ ENNReal.ofReal (8 * ρ) * graphLen ξ a f (G ∩ ann z w) := by
      obtain ⟨K, hK⟩ := hTn
      refine (hcost G₀ h₀s h₀a K (hT K hK).1.measurableSet (key K hK).1).trans (mul_le_mul' le_rfl (lintegral_mono_set ?_))
      exact inter_subset_inter_left _ ((hT K hK).2.2.1.trans sdiff_subset)
    have e1 : ∑ K ∈ T, graphLen ξ a f K ≤ graphLen ξ a f (G \ obox z (2 * w)) :=
      sum_graphLen_le ξ a f T id hTd (fun K hK => (hT K hK).1.measurableSet) fun K hK => (hT K hK).2.2.1
    have e2 : ∑ K ∈ T, graphLen ξ a f (A K) ≤ ENNReal.ofReal (8 * ρ) * graphLen ξ a f (G ∩ ann z w) := by
      refine (Finset.sum_le_sum fun K hK => hcost (A K) (hA K hK).2.1 (hA K hK).2.2.1 K (hT K hK).1.measurableSet (hA K hK).2.2.2.2.2).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul' le_rfl (sum_graphLen_le ξ a f T _ hTd' (fun K hK => (hT K hK).1.measurableSet.inter (measurableSet_ann z w))
        fun K hK => inter_subset_inter_left _ ((hT K hK).2.2.1.trans sdiff_subset))
    have e3 : graphLen ξ a f (G \ obox z (2 * w)) + graphLen ξ a f (G ∩ obox z (2 * w)) = graphLen ξ a f G := by
      rw [add_comm]; exact lintegral_inter_add_sdiff _ G hU
    have e4 : graphLen ξ a f (G₀ ∪ ⋃ K ∈ T, (K ∪ A K)) ≤ ENNReal.ofReal (8 * ρ) * graphLen ξ a f (G ∩ ann z w) +
        (graphLen ξ a f (G \ obox z (2 * w)) + ENNReal.ofReal (8 * ρ) * graphLen ξ a f (G ∩ ann z w)) := by
      refine (graphLen_union_le ξ a f _ _).trans (add_le_add e0 ((graphLen_biUnion_le ξ a f T _).trans ?_))
      refine (Finset.sum_le_sum fun K _ => graphLen_union_le ξ a f K (A K)).trans ?_
      rw [Finset.sum_add_distrib]
      exact add_le_add e1 e2
    refine (add_le_add e4 le_rfl).trans (le_of_eq ?_)
    rw [← e3, show 16 * ρ = 8 * ρ + 8 * ρ by ring, ENNReal.ofReal_add (by positivity) (by positivity)]
    ring

end NonposCharge.Proofs.Occ
