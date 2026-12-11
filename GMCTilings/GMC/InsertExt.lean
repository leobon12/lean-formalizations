import GMCTilings.GMC.InsertOpen
import GMCTilings.Normalizer.Field

/-!
# From bounded continuous functions to all measurable `F`: Lemma 4.D

`lintegral_eq_of_rect` is the monotone class step of T3's proof of Lemma 4.D: two finite measures on `DistRd d × Z` that agree on bounded continuous
functions of finitely many pairings times a set of a generating `π`-system are equal. `insertionInput` is `InsertionInput d β` of block J.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal BoundedContinuousFunction

namespace GMCTilings

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- The pairings of `g` with a finite set of test functions. -/
noncomputable def pairF (J : Finset (TestRd d)) (g : DistRd d) : J → ℝ := fun i => g i.1

theorem measurable_pairF (J : Finset (TestRd d)) : Measurable (pairF J) :=
  measurable_pi_iff.2 fun i => measurable_distOn_apply i.1

/-- **The monotone class step.** -/
theorem ext_of_bc_cylinder {Z : Type*} [mZ : MeasurableSpace Z] {𝒟 : Set (Set Z)} (hgen : MeasurableSpace.generateFrom 𝒟 = mZ)
    (hpi : IsPiSystem 𝒟) (hsp : IsCountablySpanning 𝒟) {Λ₁ Λ₂ : Measure (DistRd d × Z)} [IsFiniteMeasure Λ₁] (huniv : Λ₁ univ = Λ₂ univ)
    (h : ∀ (J : Finset (TestRd d)) (f : (J → ℝ) →ᵇ ℝ≥0) (D : Set Z), D ∈ 𝒟 →
      ∫⁻ x in univ ×ˢ D, (f (pairF J x.1) : ℝ≥0∞) ∂Λ₁ = ∫⁻ x in univ ×ˢ D, (f (pairF J x.1) : ℝ≥0∞) ∂Λ₂) : Λ₁ = Λ₂ := by
  let ev : DistRd d → (TestRd d → ℝ) := fun g φ => g φ
  set 𝒜 : Set (Set (DistRd d)) := preimage ev '' measurableCylinders (fun _ : TestRd d => ℝ) with h𝒜
  have hA : MeasurableSpace.generateFrom 𝒜 = (DistOn.measurableSpace (⊤ : TopologicalSpace.Opens (Rd d))) := by
    rw [h𝒜, ← MeasurableSpace.comap_generateFrom, generateFrom_measurableCylinders]
    rfl
  have hApi : IsPiSystem 𝒜 := isPiSystem_measurableCylinders.comap ev
  have hAsp : IsCountablySpanning 𝒜 := ⟨fun _ => univ, fun _ => ⟨univ, univ_mem_measurableCylinders _, rfl⟩, iUnion_const _⟩
  refine ext_of_generate_finite (image2 (· ×ˢ ·) 𝒜 𝒟) (generateFrom_eq_prod hA hgen hAsp hsp).symm (hApi.prod hpi) ?_ huniv
  rintro _ ⟨A, ⟨C, hC, rfl⟩, D, hD, rfl⟩
  obtain ⟨J, S, hS, rfl⟩ := (mem_measurableCylinders _).1 hC
  have hDm : MeasurableSet D := hgen ▸ MeasurableSpace.measurableSet_generateFrom hD
  have hX : Measurable fun x : DistRd d × Z => pairF J x.1 := (measurable_pairF J).comp measurable_fst
  have hR : MeasurableSet ((univ : Set (DistRd d)) ×ˢ D) := MeasurableSet.univ.prod hDm
  have hν : (Λ₁.restrict (univ ×ˢ D)).map (fun x : DistRd d × Z => pairF J x.1) = (Λ₂.restrict (univ ×ˢ D)).map (fun x => pairF J x.1) := by
    refine ext_of_forall_lintegral_eq_of_IsFiniteMeasure fun f => ?_
    have hfm : Measurable fun y => (f y : ℝ≥0∞) := f.continuous.measurable.coe_nnreal_ennreal
    rw [lintegral_map hfm hX, lintegral_map hfm hX]
    exact h J f D hD
  have hval : (Λ₁.restrict (univ ×ˢ D)).map (fun x : DistRd d × Z => pairF J x.1) S = (Λ₂.restrict (univ ×ˢ D)).map (fun x => pairF J x.1) S := by
    rw [hν]
  rw [Measure.map_apply hX hS, Measure.map_apply hX hS, Measure.restrict_apply (hX hS), Measure.restrict_apply (hX hS)] at hval
  have e : (ev ⁻¹' cylinder J S) ×ˢ D = (fun x : DistRd d × Z => pairF J x.1) ⁻¹' S ∩ univ ×ˢ D := by
    ext x
    simp only [mem_prod, mem_preimage, mem_inter_iff, mem_univ, true_and, mem_cylinder]
    rfl
  show Λ₁ ((ev ⁻¹' cylinder J S) ×ˢ D) = Λ₂ ((ev ⁻¹' cylinder J S) ×ˢ D)
  rw [e]
  exact hval

/-- **The identity for all measurable `F`**, from the rectangles. -/
theorem lintegral_kernel_eq_of_rect {Z : Type*} [mZ : MeasurableSpace Z] {𝒟 : Set (Set Z)} (hgen : MeasurableSpace.generateFrom 𝒟 = mZ)
    (hpi : IsPiSystem 𝒟) (huniv𝒟 : univ ∈ 𝒟) {Q : Measure (DistRd d)} [IsProbabilityMeasure Q] {κ : Kernel (DistRd d) Z} [IsSFiniteKernel κ]
    {ν : Measure Z} {W : Z → ℝ≥0∞} (hW : Measurable W) {S : Z → DistRd d} (hS : Measurable fun q : Z × DistRd d => q.2 + S q.1)
    (hfin : ∫⁻ g, κ g univ ∂Q ≠ ⊤)
    (hrect : ∀ (J : Finset (TestRd d)) (f : (J → ℝ) →ᵇ ℝ≥0) (D : Set Z), D ∈ 𝒟 →
      ∫⁻ g, (f (pairF J g) : ℝ≥0∞) * κ g D ∂Q = ∫⁻ y in D, W y * ∫⁻ g, (f (pairF J (g + S y)) : ℝ≥0∞) ∂Q ∂ν)
    {F : DistRd d × Z → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ g, ∫⁻ y, F (g, y) ∂κ g ∂Q = ∫⁻ y, W y * ∫⁻ g, F (g + S y, y) ∂Q ∂ν := by
  have hT : Measurable fun q : Z × DistRd d => (q.2 + S q.1, q.1) := hS.prodMk measurable_fst
  set Λ₁ : Measure (DistRd d × Z) := Q ⊗ₘ κ with hΛ₁def
  set Λ₂ : Measure (DistRd d × Z) := ((ν.withDensity W).prod Q).map fun q => (q.2 + S q.1, q.1) with hΛ₂def
  have hΛ₁ : ∀ {G : DistRd d × Z → ℝ≥0∞}, Measurable G → ∫⁻ x, G x ∂Λ₁ = ∫⁻ g, ∫⁻ y, G (g, y) ∂κ g ∂Q := fun hG =>
    Measure.lintegral_compProd hG
  have hΛ₂ : ∀ {G : DistRd d × Z → ℝ≥0∞}, Measurable G → ∫⁻ x, G x ∂Λ₂ = ∫⁻ y, W y * ∫⁻ g, G (g + S y, y) ∂Q ∂ν := by
    intro G hG
    have hm : Measurable fun y => ∫⁻ g, G (g + S y, y) ∂Q := (hG.comp hT).lintegral_prod_right'
    rw [hΛ₂def, lintegral_map hG hT, lintegral_prod (fun a : Z × DistRd d => G (a.2 + S a.1, a.1)) (hG.comp hT).aemeasurable,
      lintegral_withDensity_eq_lintegral_mul _ hW hm]
    rfl
  have hfinite : IsFiniteMeasure Λ₁ := by
    refine ⟨?_⟩
    have := hΛ₁ (G := fun _ => 1) measurable_const
    simp only [lintegral_one] at this
    rw [this]
    exact lt_top_iff_ne_top.2 hfin
  have hrect' : ∀ (J : Finset (TestRd d)) (f : (J → ℝ) →ᵇ ℝ≥0) (D : Set Z), D ∈ 𝒟 →
      ∫⁻ x in univ ×ˢ D, (f (pairF J x.1) : ℝ≥0∞) ∂Λ₁ = ∫⁻ x in univ ×ˢ D, (f (pairF J x.1) : ℝ≥0∞) ∂Λ₂ := by
    intro J f D hD
    have hDm : MeasurableSet D := hgen ▸ MeasurableSpace.measurableSet_generateFrom hD
    have hR : MeasurableSet ((univ : Set (DistRd d)) ×ˢ D) := MeasurableSet.univ.prod hDm
    have hfm : Measurable fun x : DistRd d × Z => (f (pairF J x.1) : ℝ≥0∞) :=
      f.continuous.measurable.coe_nnreal_ennreal.comp ((measurable_pairF J).comp measurable_fst)
    rw [← lintegral_indicator hR, ← lintegral_indicator hR, hΛ₁ (hfm.indicator hR), hΛ₂ (hfm.indicator hR)]
    have e1 : ∀ g, ∫⁻ y, ((univ : Set (DistRd d)) ×ˢ D).indicator (fun x : DistRd d × Z => (f (pairF J x.1) : ℝ≥0∞)) (g, y) ∂κ g =
        (f (pairF J g) : ℝ≥0∞) * κ g D := fun g => by
      have e : ∀ y, ((univ : Set (DistRd d)) ×ˢ D).indicator (fun x : DistRd d × Z => (f (pairF J x.1) : ℝ≥0∞)) (g, y) =
          D.indicator (fun _ => (f (pairF J g) : ℝ≥0∞)) y := fun y => by
        by_cases hy : y ∈ D <;> simp [indicator, hy, mem_prod]
      simp_rw [e]
      rw [lintegral_indicator_const hDm]
    have e2 : ∀ y, W y * ∫⁻ g, ((univ : Set (DistRd d)) ×ˢ D).indicator (fun x : DistRd d × Z => (f (pairF J x.1) : ℝ≥0∞)) (g + S y, y) ∂Q =
        D.indicator (fun y => W y * ∫⁻ g, (f (pairF J (g + S y)) : ℝ≥0∞) ∂Q) y := fun y => by
      by_cases hy : y ∈ D <;> simp [indicator, hy, mem_prod]
    simp_rw [e1, e2]
    rw [hrect J f D hD, lintegral_indicator hDm]
  have huniv : Λ₁ univ = Λ₂ univ := by
    have h1 := hrect' ∅ (BoundedContinuousFunction.const _ 1) univ huniv𝒟
    simpa [univ_prod_univ] using h1
  have hsp : IsCountablySpanning 𝒟 := ⟨fun _ => univ, fun _ => huniv𝒟, iUnion_const _⟩
  have heq : Λ₁ = Λ₂ := ext_of_bc_cylinder hgen hpi hsp huniv hrect'
  rw [← hΛ₁ hF, ← hΛ₂ hF, heq]

end GMCTilings
