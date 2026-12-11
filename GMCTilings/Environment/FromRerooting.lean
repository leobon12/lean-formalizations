import GMCTilings.Environment.RootExchange

/-!
# Block I from the rerooting: Lemma 6.2 for every realization, and `ClockLawInput`

* `ae_intGood`: the intensity environment `(ν_h, M_h)` of the cone is good almost surely (T1 Lemma 3.1 through `MassBoundsInput`,
  T1 Lemma 3.2(i) through `ConeMassInput`; atoms are excluded by the null spheres).
* `homogeneousMassTransportInput_of_rerooting`: **T5 Lemma 6.2** (6.7) from `RerootingInput` and `LBMInput`.
* `clockLawInput_of_rerooting`: **T6 Lemma 7.1 as `ClockLawInput`**, from `RerootingInput`, `LBMInput`, Theorem 6.5
  (`TranslationTrivialityInput`) and the field inputs.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace GMCTilings.Environment

open GMCTilings GMCTilings.Voronoi GMCTilings.Limit BouRabeeGwynne HigherDimLQGMetric

variable {d : ℕ}

/-- A measure with null spheres has no atoms. -/
lemma measure_singleton_of_sphere (hd : 1 ≤ d) {μ : Measure (Euc d)}
    (hs : ∀ (y : Euc d) (r : ℝ), 0 < r → μ (sphere y r) = 0) (x : Euc d) : μ {x} = 0 := by
  set v : Euc d := EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ) with hvdef
  have hv : ‖v‖ = 1 := by simp [hvdef]
  refine measure_mono_null (fun z hz => ?_) (hs (x + v) 1 one_pos)
  rw [mem_singleton_iff] at hz
  subst hz
  rw [mem_sphere, dist_eq_norm, sub_add_cancel_left, norm_neg, hv]

/-- **The intensity environment of the cone is good**, almost surely. -/
lemma ae_intGood (hmass : MassBoundsInput) (hconeM : ConeMassInput) {γ : ℝ} (hγ : InRange d γ)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (hc : IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P) :
    ∀ᵐ ω ∂P, ((gmc (alpha d γ) (h ω), gmc γ (h ω)) : IntPair d) ∈ intGood d := by
  have hd := one_le_of_inRange hγ
  filter_upwards [hmass d γ hγ Ω inferInstance P inferInstance h hc,
    hconeM d γ hγ Ω inferInstance P inferInstance h hc] with ω hmb hcone
  exact ⟨fun R => gmc_closedBall_ne_top _ _ R,
    measure_singleton_of_sphere hd (fun y r hr => (hmb.sphere y r hr).2),
    inferInstance, hcone, fun y r hr => (hmb.sphere y r hr).1,
    measure_singleton_of_sphere hd (fun y r hr => (hmb.sphere y r hr).1)⟩

/-- **T5 Lemma 6.2 for every realization of the cone and its process**, from `RerootingInput` and the LBM (Lemma 6.1). -/
theorem homogeneousMassTransportInput_of_rerooting (hR : RerootingInput) (hL : LBMInput) (hgmcI : GMCInput)
    (hmass : MassBoundsInput) (hconeM : ConeMassInput) (hpois : PoissonInput) : HomogeneousMassTransportInput := by
  intro d γ hγ Ω mΩ P hP h hc N hcox
  exact homogeneousMassTransport_of_intensity hgmcI hpois hc.measurable hcox
    (intensityMassTransport_of_rerooting hR hL hgmcI hγ hc (ae_intGood hmass hconeM hγ hc))

/-- **T6 Lemma 7.1 (Remark 7.4.a(b)) as `ClockLawInput`**, from `RerootingInput`, the LBM inputs, T5 Theorem 6.5 and the field
inputs. -/
theorem clockLawInput_of_rerooting (hR : RerootingInput) (hL : LBMInput) (hgmcI : GMCInput) (hmass : MassBoundsInput)
    (hconeM : ConeMassInput) (hpois : PoissonInput) (hnorm : NormalizerInput) (hTT : TranslationTrivialityInput) :
    ClockLawInput :=
  clockLawInput_of_inputs hgmcI hmass hconeM hpois hnorm
    (homogeneousMassTransportInput_of_rerooting hR hL hgmcI hmass hconeM hpois) hTT

end GMCTilings.Environment
