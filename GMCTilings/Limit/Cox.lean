import GMCTilings.Limit.Dilation

/-!
# Poisson processes given the field: disintegration, kernels, mapping

`IsCoxGiven` is stated in integrated form on rectangles. With the kernel property of `pppLaw` it disintegrates on all joint events (`IsCoxGiven.lintegral_eq`). `pppLaw_map_dil` is the mapping theorem for a dilation,
at a fixed scale. `tendsto_measure_of_ae_eventually` turns almost sure statements along a sequence into statements in probability, and `measurable_prod_const` makes kernels of product laws.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric Limit

variable {d : ℕ}

/-- **Disintegration of `IsCoxGiven`** on joint events. -/
theorem IsCoxGiven.lintegral_eq {Ω F X : Type*} [MeasurableSpace Ω] [MeasurableSpace F] [MeasurableSpace X]
    {h : Ω → F} {N : Ω → Config X} {I : F → Measure X} {P : Measure Ω} [IsProbabilityMeasure P] (hc : IsCoxGiven h N I P) (hh : Measurable h)
    (hker : Measurable fun f => pppLaw (I f)) (hprob : ∀ f, IsProbabilityMeasure (pppLaw (I f)))
    {g : F × Config X → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, g (h ω, N ω) ∂P = ∫⁻ ω, ∫⁻ N', g (h ω, N') ∂(pppLaw (I (h ω))) ∂P := by
  let κ : Kernel F (Config X) := ⟨fun f => pppLaw (I f), hker⟩
  have : IsMarkovKernel κ := ⟨hprob⟩
  have hpair : Measurable fun ω => (h ω, N ω) := hh.prodMk hc.measurable
  have hJ : P.map (fun ω => (h ω, N ω)) = (P.map h) ⊗ₘ κ := by
    have : IsProbabilityMeasure (P.map h) := (Measure.isProbabilityMeasure_map_iff hh.aemeasurable).2 inferInstance
    refine MeasureTheory.ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
    · rintro _ ⟨A, hA, B, hB, rfl⟩
      have hA' : MeasurableSet A := hA
      have hB' : MeasurableSet B := hB
      have hset : (fun ω => (h ω, N ω)) ⁻¹' (A ×ˢ B) = h ⁻¹' A ∩ N ⁻¹' B := rfl
      rw [Measure.map_apply hpair (hA'.prod hB'), Measure.compProd_apply_prod hA' hB',
        setLIntegral_map hA' (κ.measurable_coe hB') hh, hset, hc.joint A B hA' hB']
      rfl
    · rw [Measure.map_apply hpair MeasurableSet.univ, preimage_univ, measure_univ, measure_univ]
  have h1 : ∫⁻ ω, g (h ω, N ω) ∂P = ∫⁻ q, g q ∂(P.map fun ω => (h ω, N ω)) := (lintegral_map hg hpair).symm
  have hin : Measurable fun f => ∫⁻ N', g (f, N') ∂κ f := Measurable.lintegral_kernel_prod_right' hg
  rw [h1, hJ, Measure.lintegral_compProd hg, lintegral_map hin hh]
  rfl

/-- **The mapping theorem for `pppLaw`** under a measurable bijection with a measurable inverse. -/
theorem IsPoissonLaw.map_map {X : Type*} [MeasurableSpace X] {M : Measure X} {L : Measure (Config X)} (hL : IsPoissonLaw M L) {φ : X → X}
    (hφ : Measurable φ) : IsPoissonLaw (M.map φ) (L.map fun N => N.map φ) := by
  have := hL.prob
  have hm : Measurable fun N : Config X => N.map φ := Measure.measurable_map φ hφ
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance, fun n A hA hdisj hfin => ?_⟩
  have hA' : ∀ i, MeasurableSet (φ ⁻¹' A i) := fun i => hφ (hA i)
  have hdisj' : Pairwise (Function.onFun Disjoint fun i => φ ⁻¹' A i) := fun i j hij =>
    (hdisj hij).preimage φ
  have hfin' : ∀ i, M (φ ⁻¹' A i) ≠ ⊤ := fun i => by
    have := hfin i
    rwa [Measure.map_apply hφ (hA i)] at this
  have hcounts := hL.counts n (fun i => φ ⁻¹' A i) hA' hdisj' hfin'
  have hev : Measurable fun (N : Config X) (i : Fin n) => N (A i) :=
    measurable_pi_iff.2 fun i => Measure.measurable_coe (hA i)
  rw [Measure.map_map hev hm]
  have hcomp2 : ((fun (N : Config X) (i : Fin n) => N (A i)) ∘ fun N : Config X => N.map φ) = fun (N : Config X) (i : Fin n) => N (φ ⁻¹' A i) := by
    funext N i
    exact Measure.map_apply hφ (hA i)
  rw [hcomp2, hcounts]
  simp only [Measure.map_apply hφ (hA _)]

/-- `pppLaw` is mapped by a measurable map, for σ-finite image intensity. -/
theorem pppLaw_map_of_spec (hP : PoissonInput) {M : Measure (Euc d)} [SigmaFinite M] {φ : Euc d → Euc d} (hφ : Measurable φ)
    [SigmaFinite (M.map φ)] : pppLaw (M.map φ) = (pppLaw M).map fun N => N.map φ := by
  have h1 := (hP.spec M).1
  exact ((hP.spec (M.map φ)).2 _ (h1.map_map hφ)).symm

/-- A sequence of events that eventually avoids almost every point has vanishing probability. -/
theorem tendsto_measure_of_ae_eventually {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet (A n))
    (h : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ A n) : Tendsto (fun n => P (A n)) atTop (𝓝 0) := by
  have hind : ∀ n, P (A n) = ∫⁻ ω, (A n).indicator 1 ω ∂P := fun n => (lintegral_indicator_one (hA n)).symm
  simp_rw [hind]
  have hzero : ∫⁻ _ : Ω, (0 : ℝ≥0∞) ∂P = 0 := lintegral_zero
  rw [← hzero]
  refine tendsto_lintegral_of_dominated_convergence (fun _ => 1) (fun n => measurable_one.indicator (hA n))
    (fun n => ae_of_all _ fun ω => ?_) (by simp) ?_
  · exact Set.indicator_le_self' (fun _ _ => zero_le) ω
  · filter_upwards [h] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hω] with n hn
    simp [hn]

/-- The kernel of the product with a fixed law. -/
theorem measurable_prod_const {Y A B : Type*} [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace B] {W : Y → Measure A} (hW : Measurable W)
    (ν₀ : Measure B) [SFinite ν₀] : Measurable fun y => (W y).prod ν₀ := by
  refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
  have h1 : ∀ y, ((W y).prod ν₀) E = ∫⁻ a, ν₀ (Prod.mk a ⁻¹' E) ∂W y := fun y => Measure.prod_apply hE
  simp_rw [h1]
  exact (Measure.measurable_lintegral (measurable_measure_prodMk_left hE)).comp hW

end GMCTilings
