import HigherDimLQGMetric.DGZ.Concentration

/-!
# SV-04.3: Gaussian concentration independent of cutoff representation

Paper Lemma 4.1 / (4.4), lines 911–949, using §2 Lemma 2.4. The existing
compact interpolation theorem and finite-dimensional Gaussian concentration
apply to any centered continuous Gaussian field. Only its marginal variance
bound and integrability of its compact supremum enter. This allows the same
argument for stationary convolution fields without calling them sharp bands.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open HigherDimLFPP HigherDimLFPP.Conc HigherDimLQGMetric.DGZ

namespace PositiveQMetric

/-- Compact interpolation makes a sup-Lipschitz functional measurable for
any pointwise measurable continuous field. No band representation is needed. -/
theorem measurable_gaussian_field_functional {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : Rd d → Ω → ℝ) (hc : ∀ ω, Continuous fun z => X z ω)
    (hm : ∀ z, Measurable (X z)) {K : Set (Rd d)} (hK : IsCompact K)
    {L : ℝ} {F : (Rd d → ℝ) → ℝ} (hF : IsSupLipschitzOn K L F) :
    Measurable fun ω => F fun z => X z ω := by
  obtain ⟨Zk, hrep, -, hlim⟩ := exists_interp_approx hc hK hF
  have hmeas : ∀ k, Measurable (Zk k) := by
    intro k
    obtain ⟨n, pt, Ψ, -, hΨ, he⟩ := hrep k
    have he' : Zk k = fun ω => Ψ fun i => X (pt i) ω := funext he
    rw [he']
    exact hΨ.continuous.measurable.comp (measurable_pi_iff.mpr fun i => hm (pt i))
  exact measurable_of_tendsto_metrizable hmeas (tendsto_pi_nhds.mpr hlim)

/-- General Gaussian version of the compact-sup functional concentration
theorem. The hypotheses are Gaussian field data and a deterministic Lipschitz
property; no metric concentration or exponent estimate is assumed. -/
theorem gaussian_field_functional_concentration {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Rd d → Ω → ℝ) (hX : IsGaussianProcess X P)
    (hc : ∀ ω, Continuous fun z => X z ω) (hm : ∀ z, Measurable (X z))
    (h0 : ∀ z, ∫ ω, X z ω ∂P = 0)
    {K : Set (Rd d)} (hK : IsCompact K)
    (hint : Integrable (fun ω => ⨆ z : K, |X z ω|) P)
    {σ : ℝ} (hσ : 0 ≤ σ) (hvar : ∀ z, Var[X z; P] ≤ σ ^ 2)
    {L : ℝ} {F : (Rd d → ℝ) → ℝ} (hF : IsSupLipschitzOn K L F) :
    Integrable (fun ω => F fun z => X z ω) P ∧
      ∀ t : ℝ, 0 ≤ t →
      P {ω | t ≤ |F (fun z => X z ω) - ∫ ω, F (fun z => X z ω) ∂P|} ≤
        ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * (L * σ) ^ 2))) := by
  have hMint : Integrable (fun ω => |F fun _ => 0| + L * ⨆ z : K, |X z ω|) P :=
    (integrable_const _).add (hint.const_mul L)
  have hmF := measurable_gaussian_field_functional X hc hm hK hF
  have hbound : ∀ ω, |F fun z => X z ω| ≤ |F fun _ => 0| + L * ⨆ z : K, |X z ω| :=
    fun ω => hF.abs_le (hc ω) (iSup_abs_nonneg K fun z => X z ω)
      fun z hz => abs_le_iSup_abs_of_isCompact hK (hc ω) hz
  refine ⟨Integrable.mono' hMint hmF.aestronglyMeasurable (ae_of_all _ fun ω => ?_), ?_⟩
  · simpa only [Real.norm_eq_abs] using hbound ω
  · intro t ht
    obtain ⟨Zk, hrep, hdom, hlim⟩ := exists_interp_approx hc hK hF
    have hmeas : ∀ k, Measurable (Zk k) := by
      intro k
      obtain ⟨n, pt, Ψ, -, hΨ, he⟩ := hrep k
      have he' : Zk k = fun ω => Ψ fun i => X (pt i) ω := funext he
      rw [he']
      exact hΨ.continuous.measurable.comp (measurable_pi_iff.mpr fun i => hm (pt i))
    have hfinite : ∀ k, ∀ u : ℝ, 0 ≤ u →
        P {ω | u ≤ |Zk k ω - ∫ ω, Zk k ω ∂P|} ≤
          ENNReal.ofReal (2 * Real.exp (-u ^ 2 / (2 * (L * σ) ^ 2))) := by
      intro k u hu
      obtain ⟨n, pt, Ψ, -, hΨ, he⟩ := hrep k
      have he' : Zk k = fun ω => Ψ fun i => X (pt i) ω := funext he
      rw [he']
      have hh := measureReal_abs_sub_integral_ge_le_of_lipschitzWith
        (LQGMetric.SupTail.hasGaussianLaw_finVec hX pt) (fun i => h0 (pt i)) hσ
        (fun i => hvar (pt i)) hΨ hu
      rw [← ofReal_measureReal (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal hh
    exact measure_abs_sub_integral_ge_le_of_tendsto
      (fun k => (hmeas k).aestronglyMeasurable) hMint hdom hlim (by fun_prop) hfinite ht

end PositiveQMetric

#print axioms PositiveQMetric.measurable_gaussian_field_functional
#print axioms PositiveQMetric.gaussian_field_functional_concentration
