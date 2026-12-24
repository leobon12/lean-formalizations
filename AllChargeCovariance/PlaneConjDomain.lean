import AllChargeCovariance.PlaneConjStrong

/-!
# Reflection for fields and metrics of an open set

If `(h₀, f)` realizes `h` on `V`, then `(h₀(z̄), f(z̄))` realizes `h(z̄)` on `V̄`, and the domain metrics correspond.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal Distributions
open LQGMetric SupercriticalLQGUniqueness SupercriticalConformalCovariance
open SupercriticalConformalCovariance.Domain (extZ extZ_of_mem extZ_of_notMem continuousOn_extZ)

namespace AllChargeCovariance.Plane

/-- `z ↦ z̄` from `V̄` to `V`. -/
def cjOn (V : Opens ℂ) : C(conjOpen V, V) := ⟨fun z => ⟨cj z, z.2⟩, (continuous_cj.comp continuous_subtype_val).subtype_mk _⟩

theorem conjDistOn_ofFun_extZ (V : Opens ℂ) (f : C(V, ℝ)) :
    conjDistOn V (Distribution.ofFun V (Function.extend Subtype.val f 0) volume ⊤) =
      Distribution.ofFun (conjOpen V) (Function.extend Subtype.val (f.comp (cjOn V)) 0) volume ⊤ := by
  have h1 : LocallyIntegrableOn (Function.extend Subtype.val f 0) (V : Set ℂ) volume :=
    (continuousOn_extZ f).locallyIntegrableOn V.isOpen.measurableSet
  have h2 : LocallyIntegrableOn (Function.extend Subtype.val (f.comp (cjOn V)) 0) (conjOpen V : Set ℂ) volume :=
    (continuousOn_extZ (V := (conjOpen V : Set ℂ)) (f.comp (cjOn V))).locallyIntegrableOn (conjOpen V).isOpen.measurableSet
  ext φ
  rw [conjDistOn_apply, Distribution.ofFun_apply h1, Distribution.ofFun_apply h2, ← integral_comp_cj]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [testConjOn_apply, cj_cj]
  congr 1
  by_cases hx : x ∈ conjOpen V
  · exact (extZ_of_mem f (z := cj x) hx).trans (extZ_of_mem (V := (conjOpen V : Set ℂ)) (f.comp (cjOn V)) hx).symm
  · exact (extZ_of_notMem f (z := cj x) hx).trans (extZ_of_notMem (V := (conjOpen V : Set ℂ)) (f.comp (cjOn V)) hx).symm

theorem isDomainRealization_conj {V : Opens ℂ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistOn V}
    {h₀ : Ω → DistC} {f : Ω → C(V, ℝ)} (hR : IsDomainRealization V P h h₀ f) :
    IsDomainRealization (conjOpen V) P (fun ω => conjDistOn V (h ω)) (fun ω => conjDist (h₀ ω))
      (fun ω => (f ω).comp (cjOn V)) := by
  refine ⟨(measurable_conjDistOn V).comp hR.1, isGFFPlusCont_conjDist hR.2.1,
    (ContinuousMap.continuous_precomp (cjOn V)).measurable.comp hR.2.2.1, ?_⟩
  filter_upwards [hR.2.2.2] with ω hω
  rw [restrictTo_conjDist, ← conjDistOn_ofFun_extZ, hω]
  rfl

/-- **Reflection covariance of the domain metric**, simultaneously for all continuous functions and all pairs. -/
theorem ae_domainMetric_conj (ξ : Set.Ioi (0 : ℝ)) (Q : ℝ) (hQ : IsLFPPExponent ξ Q) (D : DistC → LSCMetric)
    (hD : IsStrongLQGMetric ξ Q D) (V : Opens ℂ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h₀ : Ω → DistC) (hh : IsGFFPlusCont h₀ P) :
    ∀ᵐ ω ∂P, ∀ (f : C(V, ℝ)) (x y : conjOpen V),
      domainMetric (ξ : ℝ) D (conjOpen V) (conjDist (h₀ ω)) (f.comp (cjOn V)) (x, y) =
        domainMetric (ξ : ℝ) D V (h₀ ω) f (cjOn V x, cjOn V y) := by
  filter_upwards [ae_conj_covariance ξ Q hQ D hD P h₀ hh] with ω hω f x y
  unfold domainMetric
  rw [hω]
  exact weylScaleOn_conjMetric (ξ : ℝ) (D (h₀ ω)) (Y := (conjOpen V : Set ℂ)) (Y' := (V : Set ℂ)) (fun z => Iff.rfl)
    (f.comp (cjOn V)) f (fun z hz => rfl) (x, y)

end AllChargeCovariance.Plane
