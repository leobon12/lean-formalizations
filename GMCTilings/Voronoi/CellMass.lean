import GMCTilings.Voronoi.WalkKernel

/-!
# T1 Lemma 3.2 (iv), (vi): masses of cells; Mecke and superposition for `IsPoissonLaw`

* `measure_cell_sdiff_interior_eq_zero`: (vi), a measure that does not charge hyperplanes does not charge the boundary of a bounded cell;
* `cell_mass_of_mem_goodSet`: (iv), `0 < ν(P̄_v) < ∞`, and the interior has the same mass;
* `IsPoissonLaw.lintegral_mecke`, `IsPoissonLaw.lintegral_mecke_two`, `IsPoissonLaw.measure_add`: Mecke and superposition, on the characterizing predicate.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Metric Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace GMCTilings.Voronoi

open BouRabeeGwynne ParameterizedWalk GMCTilings.Poisson

variable {d : ℕ}

/-- **T1 Lemma 3.2(vi)**: the boundary of a bounded cell lies in finitely many hyperplanes. -/
theorem measure_cell_sdiff_interior_eq_zero {S : Set (Euc d)} (hS : LocFin S) {v : Euc d} (hv : v ∈ S) (hb : Bornology.IsBounded (voronoiCell S v))
    {m : Measure (Euc d)} (hm : ∀ (u : Euc d) (a : ℝ), u ≠ 0 → m {x | ⟪u, x⟫ = a} = 0) :
    m (voronoiCell S v \ interior (voronoiCell S v)) = 0 := by
  classical
  set F := {w | w ∈ S ∧ (voronoiCell S v ∩ voronoiCell S w).Nonempty} \ {v} with hF
  have hFfin : F.Finite := (finite_touching hS hb hv).subset sdiff_subset
  have hsub : voronoiCell S v \ interior (voronoiCell S v) ⊆ ⋃ w ∈ F, {x | ⟪w - v, x⟫ = (‖w‖ ^ 2 - ‖v‖ ^ 2) / 2} := by
    rintro x ⟨hx, hxi⟩
    obtain ⟨w, hw, hwv, hxw⟩ := exists_mem_voronoiCell_of_notMem_interior hS hx hxi
    exact mem_iUnion₂.2 ⟨w, ⟨⟨hw, x, hx, hxw⟩, by simpa using hwv⟩, inner_eq_of_mem_cells hv hw hx hxw⟩
  refine measure_mono_null hsub ((measure_biUnion_null_iff hFfin.countable).2 fun w hw => hm _ _ ?_)
  exact sub_ne_zero.2 (by simpa using hw.2)

/-- **T1 Lemma 3.2(iv)**: masses of cells on `goodSet`. -/
theorem cell_mass_of_mem_goodSet (hd : 1 ≤ d) {N : Config (Euc d)} (h : N ∈ goodSet d) {m : Measure (Euc d)} [IsLocallyFiniteMeasure m]
    (hpos : ∀ z : Euc d, ∀ r : ℝ, 0 < r → m (ball z r) ≠ 0) (hplane : ∀ (u : Euc d) (a : ℝ), u ≠ 0 → m {x | ⟪u, x⟫ = a} = 0)
    {v : Euc d} (hv : v ∈ nuclei N) :
    0 < m (voronoiCell (nuclei N) v) ∧ m (voronoiCell (nuclei N) v) < ⊤ ∧
      m (interior (voronoiCell (nuclei N) v)) = m (voronoiCell (nuclei N) v) := by
  have hloc := locFin_of_mem_goodSet h
  have hb := (isGoodNuclei_of_mem_goodSet hd h).bounded_cell v hv
  have hcomp : IsCompact (voronoiCell (nuclei N) v) :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_voronoiCell _ _) hb
  obtain ⟨ρ, hρ, hsep⟩ := exists_separation hloc v
  refine ⟨?_, hcomp.measure_lt_top, ?_⟩
  · have h1 := hpos v (ρ / 2) (by positivity)
    exact pos_iff_ne_zero.2 fun h0 => h1 (measure_mono_null (ball_subset_closedBall.trans (closedBall_subset_voronoiCell hsep)) h0)
  · refine measure_congr ?_
    refine (ae_eq_set.2 ⟨?_, ?_⟩)
    · exact measure_mono_null (fun x hx => (hx.2 (interior_subset hx.1)).elim) measure_empty
    · exact measure_cell_sdiff_interior_eq_zero hloc hv hb hplane

end GMCTilings.Voronoi

namespace GMCTilings.Poisson

variable {X : Type*} [MeasurableSpace X]

/-- **The Mecke formula**, for a Poisson law with finite intensity. -/
theorem _root_.GMCTilings.IsPoissonLaw.lintegral_mecke {M : Measure X} [IsFiniteMeasure M] {L : Measure (Config X)} (h : IsPoissonLaw M L)
    {F : X → Config X → ℝ≥0∞} (hF : Measurable fun p : X × Config X => F p.1 p.2) :
    ∫⁻ N, ∫⁻ x, F x N ∂N ∂L = ∫⁻ x, ∫⁻ N, F x (N + Measure.dirac x) ∂L ∂M := by
  rw [h.eq_finiteLaw]
  exact GMCTilings.Poisson.lintegral_mecke M hF

/-- **The two-point Mecke formula**, for a Poisson law with finite intensity. -/
theorem _root_.GMCTilings.IsPoissonLaw.lintegral_mecke_two {M : Measure X} [IsFiniteMeasure M] {L : Measure (Config X)} (h : IsPoissonLaw M L)
    {F : X → X → Config X → ℝ≥0∞} (hF : Measurable fun p : X × X × Config X => F p.1 p.2.1 p.2.2) (hdiag : ∀ x N, F x x N = 0) :
    ∫⁻ N, ∫⁻ x, ∫⁻ y, F x y N ∂N ∂N ∂L = ∫⁻ x, ∫⁻ y, ∫⁻ N, F x y (N + Measure.dirac x + Measure.dirac y) ∂L ∂M ∂M := by
  rw [h.eq_finiteLaw]
  exact GMCTilings.Poisson.lintegral_mecke_two M hF hdiag

/-- **Superposition of two independent Poisson processes**, for arbitrary intensities. -/
theorem _root_.GMCTilings.IsPoissonLaw.add {M₁ M₂ : Measure X} {L₁ L₂ : Measure (Config X)} (h₁ : IsPoissonLaw M₁ L₁) (h₂ : IsPoissonLaw M₂ L₂) :
    IsPoissonLaw (M₁ + M₂) ((L₁.prod L₂).map fun p => p.1 + p.2) := by
  have hp₁ := h₁.prob
  have hp₂ := h₂.prob
  refine ⟨(Measure.isProbabilityMeasure_map_iff measurable_config_add.aemeasurable).2 inferInstance, fun n A hA hd hfin => ?_⟩
  -- restrict to the union of the sets
  set U : Set X := ⋃ i, A i with hU
  have hUm : MeasurableSet U := MeasurableSet.iUnion hA
  have hsubU : ∀ i, A i ⊆ U := fun i => subset_iUnion A i
  have hfinU : (M₁ + M₂) U ≠ ⊤ := by
    rw [hU, measure_iUnion hd hA, tsum_fintype]
    exact ENNReal.sum_ne_top.2 fun i _ => hfin i
  have hf₁ : IsFiniteMeasure (M₁.restrict U) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (ne_top_of_le_ne_top hfinU (Measure.le_add_right le_rfl U)).lt_top⟩
  have hf₂ : IsFiniteMeasure (M₂.restrict U) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (ne_top_of_le_ne_top hfinU (Measure.le_add_left le_rfl U)).lt_top⟩
  have hl₁ := (h₁.restrict hUm).eq_finiteLaw
  have hl₂ := (h₂.restrict hUm).eq_finiteLaw
  have hc := measurable_counts (X := X) hA
  have hres : ∀ i, (M₁.restrict U + M₂.restrict U) (A i) = (M₁ + M₂) (A i) := fun i => by
    simp only [Measure.add_apply, Measure.restrict_apply (hA i), inter_eq_left.2 (hsubU i)]
  have hmr := measurable_config_restrict (X := X) hUm
  have hfinal := map_counts_finiteLaw n (M₁.restrict U + M₂.restrict U) A hA hd
  simp_rw [hres] at hfinal
  rw [← hfinal, Measure.map_map hc measurable_config_add]
  ext C hC
  rw [Measure.map_apply (hc.comp measurable_config_add) hC, Measure.map_apply hc hC]
  have hind := (measurable_one : Measurable (1 : Config X → ℝ≥0∞)).indicator (hc hC)
  have hadd := lintegral_finiteLaw_add (M₁.restrict U) (M₂.restrict U) hind
  rw [lintegral_indicator_one (hc hC)] at hadd
  have hprobL₂ : IsProbabilityMeasure (L₂.map fun N => (N.restrict U : Config X)) :=
    (Measure.isProbabilityMeasure_map_iff hmr.aemeasurable).2 hp₂
  have hout : Measurable fun N₁ : Config X => ∫⁻ N₂, ((fun (N : Config X) (i : Fin n) => N (A i)) ⁻¹' C).indicator (1 : Config X → ℝ≥0∞) (N₁ + N₂)
      ∂(L₂.map fun N => (N.restrict U : Config X)) := (hind.comp measurable_config_add).lintegral_prod_right'
  rw [hadd, ← hl₁, ← hl₂, lintegral_map hout hmr, Measure.prod_apply ((hc.comp measurable_config_add) hC)]
  refine lintegral_congr fun N₁ => ?_
  rw [lintegral_map ?_ hmr, ← lintegral_indicator_one (measurable_prodMk_left ((hc.comp measurable_config_add) hC))]
  · refine lintegral_congr fun N₂ => ?_
    have hvec : (fun i => (N₁.restrict U + N₂.restrict U : Measure X) (A i)) = fun i => (N₁ + N₂) (A i) := by
      funext i
      simp only [Measure.add_apply, Measure.restrict_apply (hA i), inter_eq_left.2 (hsubU i)]
    by_cases hm : (fun i => (N₁ + N₂) (A i)) ∈ C
    · have hl : N₂ ∈ Prod.mk N₁ ⁻¹' (((fun (N : Config X) (i : Fin n) => N (A i)) ∘ fun p : Config X × Config X => p.1 + p.2) ⁻¹' C) := hm
      have hr : N₁.restrict U + N₂.restrict U ∈ (fun (N : Config X) (i : Fin n) => N (A i)) ⁻¹' C := by
        show (fun i => (N₁.restrict U + N₂.restrict U : Measure X) (A i)) ∈ C
        rw [hvec]
        exact hm
      rw [indicator_of_mem hl, indicator_of_mem hr]
      rfl
    · have hl : N₂ ∉ Prod.mk N₁ ⁻¹' (((fun (N : Config X) (i : Fin n) => N (A i)) ∘ fun p : Config X × Config X => p.1 + p.2) ⁻¹' C) := hm
      have hr : N₁.restrict U + N₂.restrict U ∉ (fun (N : Config X) (i : Fin n) => N (A i)) ⁻¹' C := by
        show (fun i => (N₁.restrict U + N₂.restrict U : Measure X) (A i)) ∉ C
        rw [hvec]
        exact hm
      rw [indicator_of_notMem hl, indicator_of_notMem hr]
  · exact hind.comp (measurable_config_add.comp (measurable_const.prodMk measurable_id))

end GMCTilings.Poisson
