import AlmostSureLFPP.SkelC1
import AlmostSureLFPP.CncCore

/-!
# Step J10: independent micro-noise costs a constant

`main : Skel.StJ10`, with `C = e^{ψ²σ²}(1+ψ²)`. `hyp`: a continuous centred Gaussian field satisfies the hypotheses of `CncCore`; so `mean_le (hyp …) ψ`, `second_le (hyp …) … ψ` are the bounds of the mean and the variance.
`main_path`: the form for the length of a path, `len_{ψ(φ+V)} P ≤ 2e^{ψ²σ²/2} ℓ` off probability `C(γ+m)` if `len_{ψφ} P ≤ ℓ` and every cube of radius `ρ` has at most the part `mℓ` of the length.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open HigherDimLQGMetric (lfppLen)
open HigherDimLFPP.DGZ (cbox)
open PositiveQMetric NonposCharge
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Cnc

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {V : Ω → C(Space d, ℝ)}

theorem measurable_uncurry (h : Measurable V) : Measurable (Function.uncurry fun ω x => V ω x) := by
  have h1 : Measurable (Function.uncurry fun (x : Space d) ω => V ω x) :=
    measurable_uncurry_of_continuous_of_measurable (u := fun (x : Space d) ω => V ω x) (fun ω => (V ω).continuous) fun x => (ContinuousEvalConst.continuous_eval_const x).measurable.comp h
  exact h1.comp measurable_swap

theorem hyp [IsProbabilityMeasure P] (h : Skel.IsCGauss P V) {σ ρ γ m : ℝ} (hσ : ∀ x, ∫ ω, V ω x ^ 2 ∂P ≤ σ ^ 2)
    (hc : ∀ x y, y ∉ cbox x ρ → |∫ ω, V ω x * V ω y ∂P| ≤ γ) {μ : Measure (Space d)} (h1 : μ univ ≤ 1) (hm : ∀ x, μ (cbox x ρ) ≤ ENNReal.ofReal m) :
    Hyp P μ (fun ω x => V ω x) (fun x => cbox x ρ) σ γ m where
  meas := measurable_uncurry h.measurable
  gauss := h.gaussian.hasGaussianLaw_eval
  gauss_add _ _ := h.gaussian.hasGaussianLaw_fun_add
  centered := h.centered
  var_le := hσ
  near_meas _ := (isCompact_cbox _ _).isClosed.measurableSet
  cov_le := hc
  mass := h1
  near_le := hm

/-- **J10** (`Skel.StJ10`). -/
theorem main : Skel.StJ10 := fun ψ σ => ⟨Real.exp (ψ ^ 2 * σ ^ 2) * (1 + ψ ^ 2), by positivity, fun _ _ _ hV hσ _ _ _ hγ hm hc _ h1 hμ => core (hyp hV hσ hc h1 hμ) hγ hm ψ⟩

/-- The length for the field `φ + v` is `∫ e^{ψ v(P(t))} d(wTime ψ φ P)`. -/
theorem lfppLen_add {ψ : ℝ} {φ v : C(Space d, ℝ)} {Q : ℝ → Space d} (hQ : ContinuousOn Q (Icc 0 1)) :
    lfppLen ψ (fun x => φ x + v x) Q = ∫⁻ t, ENNReal.ofReal (Real.exp (ψ * v (Q t))) ∂Skel.wTime ψ φ Q := by
  have hQm : AEMeasurable Q (volume.restrict (Icc 0 1)) := hQ.aemeasurable measurableSet_Icc
  have hw : AEMeasurable (fun t => ENNReal.ofReal (Real.exp (ψ * φ (Q t)) * ‖deriv Q t‖)) (volume.restrict (Icc 0 1)) :=
    (((Real.continuous_exp.comp (φ.continuous.const_mul ψ)).measurable.comp_aemeasurable hQm).mul (measurable_deriv Q).norm.aemeasurable).ennreal_ofReal
  have hv : AEMeasurable (fun t => ENNReal.ofReal (Real.exp (ψ * v (Q t)))) (volume.restrict (Icc 0 1)) :=
    ((Real.continuous_exp.comp (v.continuous.const_mul ψ)).measurable.comp_aemeasurable hQm).ennreal_ofReal
  rw [Skel.wTime, lintegral_withDensity_eq_lintegral_mul₀ hw hv]
  refine lintegral_congr fun t => ?_
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (by positivity), mul_add, Real.exp_add]
  congr 1; ring

/-- **J10 for a path** `Q` (deterministic, continuous on `[0,1]`; for a random `Q` independent of `V` condition on it): `C` depends on `ψ, σ` only. -/
theorem main_path (ψ σ : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (V : Ω → C(Space d, ℝ)), Skel.IsCGauss P V → (∀ x, ∫ ω, V ω x ^ 2 ∂P ≤ σ ^ 2) →
    ∀ ρ γ m : ℝ, 0 ≤ γ → 0 ≤ m → (∀ x y, y ∉ cbox x ρ → |∫ ω, V ω x * V ω y ∂P| ≤ γ) →
      ∀ (φ : C(Space d, ℝ)) (Q : ℝ → Space d) (ℓ : ℝ), 0 < ℓ → ContinuousOn Q (Icc 0 1) → lfppLen ψ φ Q ≤ ENNReal.ofReal ℓ →
        (∀ x, Skel.wTime ψ φ Q {t | Q t ∈ cbox x ρ} ≤ ENNReal.ofReal (m * ℓ)) →
          P {ω | ENNReal.ofReal (2 * Real.exp (ψ ^ 2 * σ ^ 2 / 2) * ℓ) < lfppLen ψ (fun x => φ x + V ω x) Q} ≤ ENNReal.ofReal (C * (γ + m)) := by
  obtain ⟨C, hC, H⟩ := main ψ σ
  refine ⟨C, hC, @fun d _ _ P _ V hV hσ ρ γ m hγ hm hc φ Q ℓ hℓ hQ hlen hμ => ?_⟩
  have hℓ0 : ENNReal.ofReal ℓ ≠ 0 := (ENNReal.ofReal_pos.2 hℓ).ne'
  have hQm : AEMeasurable Q (Skel.wTime ψ φ Q) := (hQ.aemeasurable measurableSet_Icc).mono_ac (withDensity_absolutelyContinuous _ _)
  have hbox : ∀ x : Space d, MeasurableSet (cbox x ρ) := fun x => (isCompact_cbox x ρ).isClosed.measurableSet
  have hdiv : ∀ {a : ℝ≥0∞} {c : ℝ}, 0 ≤ c → a ≤ ENNReal.ofReal (c * ℓ) → (ENNReal.ofReal ℓ)⁻¹ * a ≤ ENNReal.ofReal c := fun {a c} h0 h => by
    rw [ENNReal.ofReal_mul h0, mul_comm] at h
    calc _ ≤ (ENNReal.ofReal ℓ)⁻¹ * (ENNReal.ofReal ℓ * ENNReal.ofReal c) := by gcongr
      _ = _ := ENNReal.inv_mul_cancel_left hℓ0 ENNReal.ofReal_ne_top
  refine (measure_mono fun ω hω => ?_).trans (H P V hV hσ ρ γ m hγ hm hc ((ENNReal.ofReal ℓ)⁻¹ • (Skel.wTime ψ φ Q).map Q) ?_ fun x => ?_)
  · change ENNReal.ofReal _ < ∫⁻ x, ENNReal.ofReal (Real.exp (ψ * V ω x)) ∂_
    have hv : Measurable fun x => ENNReal.ofReal (Real.exp (ψ * V ω x)) := (Real.continuous_exp.comp ((V ω).continuous.const_mul ψ)).measurable.ennreal_ofReal
    rw [lintegral_smul_measure, lintegral_map' hv.aemeasurable hQm, ← lfppLen_add hQ]
    by_contra hn
    refine (not_le.2 (show ENNReal.ofReal _ < lfppLen _ _ _ from hω)) ?_
    rw [smul_eq_mul, not_lt] at hn
    calc _ = ENNReal.ofReal ℓ * ((ENNReal.ofReal ℓ)⁻¹ * lfppLen ψ (fun x => φ x + V ω x) Q) := (ENNReal.mul_inv_cancel_left hℓ0 ENNReal.ofReal_ne_top).symm
      _ ≤ ENNReal.ofReal ℓ * ENNReal.ofReal (2 * Real.exp (ψ ^ 2 * σ ^ 2 / 2)) := by gcongr
      _ = _ := by rw [← ENNReal.ofReal_mul hℓ.le, mul_comm]
  · rw [Measure.smul_apply, Measure.map_apply_of_aemeasurable hQm MeasurableSet.univ, preimage_univ, Skel.wTime_univ, smul_eq_mul, ← ENNReal.ofReal_one]
    exact hdiv zero_le_one (by rwa [one_mul])
  · rw [Measure.smul_apply, Measure.map_apply_of_aemeasurable hQm (hbox x), smul_eq_mul]
    exact hdiv hm (hμ x)

end AlmostSureLFPP.Cnc
