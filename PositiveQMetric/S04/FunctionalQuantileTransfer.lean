import PositiveQMetric.S04.GaussianFunctionals
import PositiveQMetric.Field.WhiteNoise
import PositiveQMetric.Prelim.E22CutoffTransfer

/-!
# SV-04.3–4 and SV-04.10: compact field errors transfer quantiles

Paper Lemmas 4.1–4.2, lines 911–1002, and Proposition 4.4, lines 1083–1121.
This local adapter applies the proved lower-quantile inequalities to an
arbitrary positive compact-sup log-Lipschitz functional. In the applications
the functional is the literal point or compact-set path distance.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open HigherDimLFPP HigherDimLFPP.Conc HigherDimLQGMetric.DGZ
open scoped ENNReal

namespace PositiveQMetric

theorem measurable_positive_logLipschitz_functional {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (X : Space d → Ω → ℝ)
    (hc : ∀ ω, Continuous fun z => X z ω) (hm : ∀ z, Measurable (X z))
    {V : Set (Space d)} (hV : IsCompact V) {L : ℝ}
    {Φ : (Space d → ℝ) → ℝ} (hΦ : IsSupLipschitzOn V L fun φ => Real.log (Φ φ))
    (hpos : ∀ φ, Continuous φ → 0 < Φ φ) : Measurable fun ω => Φ fun z => X z ω := by
  have he : (fun ω => Φ fun z => X z ω) =
      fun ω => Real.exp (Real.log (Φ fun z => X z ω)) :=
    funext fun ω => (Real.exp_log (hpos _ (hc ω))).symm
  rw [he]
  exact (measurable_gaussian_field_functional X hc hm hV hΦ).exp

theorem functional_quantile_of_field_error
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {a b ξ : ℝ} (ha : 0 < a) (hab : a < b)
    {X Z : Space d → Ω → ℝ} (hX : IsBandVersion P W K.1 a b X)
    (hc : ∀ ω, Continuous fun z => Z z ω) (hm : ∀ z, Measurable (Z z))
    {V : Set (Space d)} (hV : IsCompact V) (hξ : 0 < ξ)
    (Φ : (Space d → ℝ) → ℝ)
    (hΦ : IsSupLipschitzOn V |ξ| fun φ => Real.log (Φ φ))
    (hpos : ∀ φ, Continuous φ → 0 < Φ φ)
    {M : ℝ} (hM : 0 ≤ M) {δ : ℝ≥0∞}
    (herror : P {ω | ∃ z ∈ V, M < |Z z ω - X z ω|} ≤ δ)
    {p lo hi : ℝ≥0∞} (hp0 : 0 < p) (hp1 : p < 1)
    (hlo0 : 0 < lo) (hlo1 : lo < 1) (hhi0 : 0 < hi) (hhi1 : hi < 1)
    (hup : p + δ ≤ hi) (hlow : lo + δ < p) :
    |Real.log (LQGMetric.lowerQuantile (P.map fun ω => Φ fun z => Z z ω) p) -
      Real.log (LQGMetric.lowerQuantile (P.map fun ω => Φ fun z => X z ω) p)| ≤
        ξ * M + ξ * Real.sqrt (Real.log (b / a)) *
          (quantileConst lo.toReal + quantileConst hi.toReal + 2 * quantileConst p.toReal) := by
  haveI : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hlog : 0 < Real.log (b / a) := Real.log_pos ((one_lt_div ha).mpr hab)
  have hσ : 0 < ξ * Real.sqrt (Real.log (b / a)) := by positivity
  have hσsq : (ξ * Real.sqrt (Real.log (b / a))) ^ 2 = ξ ^ 2 * Real.log (b / a) := by
    rw [mul_pow, Real.sq_sqrt hlog.le]
  have hlogs : ∀ ω ∉ {ω | ∃ z ∈ V, M < |Z z ω - X z ω|},
      |Real.log (Φ fun z => Z z ω) - Real.log (Φ fun z => X z ω)| ≤ ξ * M := by
    intro ω hω
    simpa only [abs_of_pos hξ] using
      hΦ _ _ (hc ω) (hX.continuous ω) M hM
        (fun z hz => not_lt.mp fun h => hω ⟨z, hz, h⟩)
  refine e22_log_quantile_cutoff_transfer
    (m := ∫ ω, Real.log (Φ fun z => X z ω) ∂P)
    (measurable_positive_logLipschitz_functional Z hc hm hV hΦ hpos).aemeasurable
    (measurable_positive_logLipschitz_functional X hX.continuous hX.measurable hV hΦ hpos).aemeasurable
    (ae_of_all _ fun ω => hpos _ (hc ω))
    (ae_of_all _ fun ω => hpos _ (hX.continuous ω)) herror (mul_nonneg hξ.le hM)
    ?_ ?_ hp0 hp1 hlo0 hlo1 hhi0 hhi1 hup hlow hσ ?_
  · intro ω hω
    have he := Real.exp_le_exp.mpr (abs_le.mp (hlogs ω hω)).2
    rw [Real.exp_sub, Real.exp_log (hpos _ (hc ω)),
      Real.exp_log (hpos _ (hX.continuous ω))] at he
    exact (div_le_iff₀ (hpos _ (hX.continuous ω))).mp he
  · intro ω hω
    have he := Real.exp_le_exp.mpr (abs_le.mp (hlogs ω hω)).1
    rw [Real.exp_sub, Real.exp_log (hpos _ (hc ω)),
      Real.exp_log (hpos _ (hX.continuous ω))] at he
    exact (le_div_iff₀ (hpos _ (hX.continuous ω))).mp he
  · intro t ht
    have hh := measure_abs_log_sub_ge_le_of_logLipschitz K.2 hW ha hab.le hX hV ξ hΦ ht
    simpa only [hσsq, mul_assoc] using hh

end PositiveQMetric

#print axioms PositiveQMetric.measurable_positive_logLipschitz_functional
#print axioms PositiveQMetric.functional_quantile_of_field_error
