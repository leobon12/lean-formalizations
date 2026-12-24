import SupercriticalConformalCovariance.Root.AllXi

/-!
# Copies of a coupling on a product space

A coupling of the field with extra randomness lives on an extension of the probability space. `exists_copy` transports it to a product
`Ω × β` over the original space, by a kernel. For such an extension an almost sure statement which depends only on the point of `Ω` is almost
sure on `Ω`, WITHOUT any measurability: a set `A × β` in a null set has a null section over almost every point, and the sections over `A` are
everything.

* `IsReal`: the restriction of a field to `W` can be realized on some extension, as a whole-plane field plus a continuous function.
* `exists_realization_copy`: then it can be realized on an extension of this special kind, over any base space on which the field has the same law.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set TopologicalSpace ProbabilityTheory
open scoped ENNReal
open LQGMetric SupercriticalLQGUniqueness SupercriticalConformalCovariance
open SupercriticalConformalCovariance.Transport (RealizationData realization_of_joint_law_eq)

namespace AllChargeCovariance.Plane

/-- An extension `(Ω', P', π)` of `(Ω, P)` which reflects almost sure statements about `Ω`. -/
def Descends {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] (P : Measure Ω) (P' : Measure Ω') (π : Ω' → Ω) : Prop :=
  MeasurePreserving π P' P ∧ ∀ p : Ω → Prop, (∀ᵐ ω' ∂P', p (π ω')) → ∀ᵐ ω ∂P, p ω

theorem Descends.comp {Ω Ω' Ω'' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Ω''] {P : Measure Ω}
    {P' : Measure Ω'} {P'' : Measure Ω''} {π : Ω' → Ω} {π' : Ω'' → Ω'} (h : Descends P P' π) (h' : Descends P' P'' π') :
    Descends P P'' (π ∘ π') :=
  ⟨h.1.comp h'.1, fun p hp => h.2 p (h'.2 (fun ω' => p (π ω')) hp)⟩

/-- A copy of the coupling `(X', Y)` over a space on which `X` has the law of `X'`. -/
theorem exists_copy {Ω Ω' : Type} {α : Type*} {β : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β] (P : Measure Ω) [IsProbabilityMeasure P] (P' : Measure Ω')
    [IsProbabilityMeasure P'] {X : Ω → α} {X' : Ω' → α} {Y : Ω' → β} (hX : Measurable X) (hX' : Measurable X')
    (hY : Measurable Y) (hlaw : P.map X = P'.map X') :
    ∃ R : Measure (Ω × β), IsProbabilityMeasure R ∧ Descends P R Prod.fst ∧
      R.map (fun q => (X q.1, q.2)) = P'.map (fun ω' => (X' ω', Y ω')) := by
  let κ : Kernel Ω β := (condDistrib Y X' P').comap X hX
  have hκ : IsMarkovKernel κ := by simp only [κ]; infer_instance
  refine ⟨P ⊗ₘ κ, inferInstance, ⟨⟨measurable_fst, Measure.fst_compProd P κ⟩, fun p hp => ?_⟩, ?_⟩
  · filter_upwards [Measure.ae_ae_of_ae_compProd hp] with ω hω
    exact (hω.exists).elim fun _ h => h
  · have hm : Measurable fun p : Ω × β => (X p.1, p.2) := (hX.comp measurable_fst).prodMk measurable_snd
    refine Measure.ext_prod (fun {s t} hs ht => ?_)
    rw [Measure.map_apply hm (hs.prod ht), Measure.map_apply (hX'.prodMk hY) (hs.prod ht)]
    have h1 : (fun p : Ω × β => (X p.1, p.2)) ⁻¹' (s ×ˢ t) = (X ⁻¹' s) ×ˢ t := by ext; simp
    have h2 : (fun ω => (X' ω, Y ω)) ⁻¹' (s ×ˢ t) = X' ⁻¹' s ∩ Y ⁻¹' t := by ext; simp
    rw [h1, h2, Measure.compProd_apply_prod (hX hs) ht, ← setLIntegral_preimage_condDistrib hX' hY.aemeasurable ht hs]
    simp only [κ, Kernel.comap_apply]
    rw [← setLIntegral_map hs ((condDistrib Y X' P').measurable_coe ht) hX,
      ← setLIntegral_map hs ((condDistrib Y X' P').measurable_coe ht) hX', hlaw]

/-- The field `h` on `W` has, on some extension of the probability space, a realization as a whole-plane field plus a (possibly
dependent) continuous function. -/
def IsReal (W : Opens ℂ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → DistOn W) : Prop :=
  ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (h₀ : Ω' → DistC) (f : Ω' → C(W, ℝ)),
    MeasurePreserving π P' P ∧ IsDomainRealization W P' (fun ω' => h (π ω')) h₀ f

theorem standardBorel_data (W : Opens ℂ) : StandardBorelSpace (DistC × (C(W, ℝ) × C(ℂ, ℝ))) := by
  have : LocallyCompactSpace W := W.isOpen.locallyCompactSpace
  infer_instance

/-- **Realizations can be copied** to a product over any space on which the field has the same law. -/
theorem exists_realization_copy {W : Opens ℂ} {Ω Ω₁ : Type} [MeasurableSpace Ω] [MeasurableSpace Ω₁] {P : Measure Ω}
    [IsProbabilityMeasure P] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {h : Ω → DistOn W} {h₁ : Ω₁ → DistOn W}
    (hm : Measurable h) (hm₁ : Measurable h₁) (hlaw : P.map h = P₁.map h₁) (hR : IsReal W P₁ h₁) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P') (π : Ω' → Ω) (h₀ : Ω' → DistC)
      (f : Ω' → C(W, ℝ)), Descends P P' π ∧ IsDomainRealization W P' (fun ω' => h (π ω')) h₀ f := by
  obtain ⟨Ω', _, P', π, h₀, f, hπ, hr⟩ := hR
  have hP' : IsProbabilityMeasure P' :=
    SupercriticalConformalCovariance.Root.isProbabilityMeasure_of_measurePreserving hπ
  obtain ⟨c, hc, hw⟩ := SupercriticalConformalCovariance.GPull.exists_whole_plane_core P' W hr
  have hsb := standardBorel_data W
  have hYm : Measurable fun ω' => (h₀ ω', (f ω', c ω')) := hr.2.1.1.prodMk (hr.2.2.1.prodMk hc)
  have hl : P.map h = P'.map (fun ω' => h₁ (π ω')) := by
    rw [hlaw, ← hπ.map_eq, Measure.map_map hm₁ hπ.measurable]
    rfl
  obtain ⟨R, hRp, hd, hRl⟩ := exists_copy P P' hm (hm₁.comp hπ.measurable) hYm hl
  refine ⟨Ω × (DistC × (C(W, ℝ) × C(ℂ, ℝ))), inferInstance, R, hRp, Prod.fst, fun q => q.2.1, fun q => q.2.2.1, hd, ?_⟩
  exact realization_of_joint_law_eq W P' R (fun ω' => (h₁ (π ω'), (h₀ ω', (f ω', c ω')))) (fun q => (h q.1, q.2))
    ((hm₁.comp hπ.measurable).prodMk hYm) ((hm.comp measurable_fst).prodMk measurable_snd) hr hw hRl

end AllChargeCovariance.Plane
