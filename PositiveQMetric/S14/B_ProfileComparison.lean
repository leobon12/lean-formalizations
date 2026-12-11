import PositiveQMetric.S14.B_Scaling
import PositiveQMetric.S14.B_StrongComparison
import PositiveQMetric.S14.ProfileQuantiles
import PositiveQMetric.S14.B_CrossingBorel

/-!
# SV-14.21: the covariance-to-profile bridge and strong comparison

Retain the canonical raw profile. Exact covariance transports actual
constrained crossings, and the normalized field has the same law. A unit-scale
upper quantile and the uniform raw lower quantile bound the raw profile by the
power profile at every radius. SV-14.18 then gives the one-sided comparison.
This genuinely consumes the Proposition 13.33 gate; it does not assume that
the power profile was already admissible for the canonical metric.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.S14

/-- SV-14.21's literal raw-profile route. The exact covariance gate and the
previously transferred crossing quantiles imply a uniform power-profile upper
bound. Only the canonical crossing is used in this argument. -/
theorem raw_profile_le_power_of_exact_covariance
    (p : Assembly.Parameters) (E : Assembly.Rule p)
    (hE : Assembly.PreStrong p E) (hCov : Assembly.ExactCovariance p E)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (h : Ω → Distribution p.d) (hh : HigherDimLQGMetric.IsNormalizedLGF h μ)
    (cE : ℝ → ℝ) (hcE : ∀ r, 0 < r → 0 < cE r)
    (U K₁ K₂ : Set (Space p.d))
    (hBorel : Measurable (fun k : Distribution p.d =>
      Assembly.internalSetDist (E k) U K₁ K₂))
    (hQuantiles : CanonicalCrossingQuantilesInput p μ h E cE U K₁ K₂) :
    ∃ Rstar : ℝ, 0 < Rstar ∧ ∀ r : ℝ, 0 < r →
      cE r / r ^ (p.ξ.1 * Assembly.Q p) ≤ Rstar := by
  obtain ⟨a, b, ha, hb, hquant⟩ := hQuantiles
  let B : ℝ := b * cE 1
  have hB : 0 < B := mul_pos hb (hcE 1 zero_lt_one)
  let F := fun k : Distribution p.d => Assembly.internalSetDist (E k) U K₁ K₂
  have hbase : (3 / 4 : ℝ≥0∞) ≤ μ {ω | F (h ω) ≤ ENNReal.ofReal B} := by
    have hunit := (hquant ⟨1, zero_lt_one⟩).2
    have he : μ {ω |
        Assembly.internalSetDist (E (h ω)) ((fun x => (1 : ℝ) • x) '' U)
          ((fun x => (1 : ℝ) • x) '' K₁) ((fun x => (1 : ℝ) • x) '' K₂) ≤
        ENNReal.ofReal (b * cE 1 *
          Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg (h ω) 1 0))} =
        μ {ω | F (h ω) ≤ ENNReal.ofReal B} := by
      apply measure_congr
      filter_upwards [hh.2] with ω hω
      simp only [hω, mul_zero, Real.exp_zero, mul_one, one_smul,
        image_id', B, F]
    exact he ▸ hunit
  refine ⟨B / a, div_pos hB ha, ?_⟩
  intro r hr
  let g := HigherDimLQGMetric.s8a_pureRescaled h r
  have hg := HigherDimLQGMetric.s8a_pureRescaled_isLGF hh.1 hr
  let w := fun ω => Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg (h ω) r 0)
  let s := fun ω => r ^ (p.ξ.1 * Assembly.Q p) * w ω
  let Y := fun ω => ENNReal.ofReal (s ω) * F (g ω)
  let X := fun ω => Assembly.internalSetDist (E (h ω)) ((fun x => r • x) '' U)
    ((fun x => r • x) '' K₁) ((fun x => r • x) '' K₂)
  have hw : Measurable w := Real.measurable_exp.comp
    (measurable_const.mul ((HigherDimLQGMetric.measurable_sphereAvg_left r 0).comp
      hh.1.measurable))
  have hs : Measurable s := measurable_const.mul hw
  have hY : Measurable Y := hs.ennreal_ofReal.mul (hBorel.comp hg.measurable)
  have hlaw : μ.map g = μ.map h :=
    hh.map_affineComp_sub_sphereAvg (by have := p.dimension; omega) hr 0
  have hevent : μ {ω | F (g ω) ≤ ENNReal.ofReal B} =
      μ {ω | F (h ω) ≤ ENNReal.ofReal B} := by
    have hset : MeasurableSet {k : Distribution p.d | F k ≤ ENNReal.ofReal B} :=
      measurableSet_le hBorel measurable_const
    have hm := congrArg (fun ν : Measure (Distribution p.d) =>
      ν {k | F k ≤ ENNReal.ofReal B}) hlaw
    rw [Measure.map_apply hg.measurable hset, Measure.map_apply hh.1.measurable hset] at hm
    exact hm
  have hupper : MeasurableSet {ω | Y ω ≤
      ENNReal.ofReal (B * r ^ (p.ξ.1 * Assembly.Q p) * w ω)} :=
    measurableSet_le hY ((measurable_const.mul hw).ennreal_ofReal)
  have hupperprob : (3 / 4 : ℝ≥0∞) ≤ μ {ω | Y ω ≤
      ENNReal.ofReal (B * r ^ (p.ξ.1 * Assembly.Q p) * w ω)} := by
    apply (hbase.trans_eq hevent.symm).trans
    apply measure_mono
    intro ω hω
    change ENNReal.ofReal (s ω) * F (g ω) ≤ _
    calc
      _ ≤ ENNReal.ofReal (s ω) * ENNReal.ofReal B := mul_le_mul' le_rfl hω
      _ = _ := by
        rw [← ENNReal.ofReal_mul (mul_pos (Real.rpow_pos_of_pos hr _) (Real.exp_pos _)).le]
        congr 1
        ring
  have hcomparison : ∀ᵐ ω ∂μ, X ω ≤ ENNReal.ofReal 1 * Y ω := by
    filter_upwards [ae_crossing_rescaling_of_exact_covariance p E hE hCov μ h hh
      ⟨r, hr⟩ U K₁ K₂] with ω hω
    simpa only [ENNReal.ofReal_one, one_mul] using hω.le
  have hhbound := profile_ratio_le_of_crossing_quantiles μ Y X w
    ha hB (Real.rpow_pos_of_pos hr _) zero_lt_one (fun _ => Real.exp_pos _)
    hupper (hquant ⟨r, hr⟩).1 hupperprob hcomparison
  simpa only [one_mul] using hhbound

/-- Corollary 13.9's strong-competitor conclusion, conditional on the named
earlier SV-14.18 and §11/§12/A.2 inputs. Both the exact covariance gate and the
strong assignment assumption are consumed. No admissible canonical power
profile, upper competitor moments, or finite competitor point distances are
assumed. -/
theorem canonical_le_strong_of_covariance_and_density
    (p : Assembly.Parameters) (D E : Assembly.Rule p)
    (hCanonical : Assembly.Canonical p E) (hE : Assembly.PreStrong p E)
    (hCov : Assembly.ExactCovariance p E) (hD : Assembly.Strong p D)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (h : Ω → Distribution p.d) (hh : HigherDimLQGMetric.IsNormalizedLGF h μ)
    (cE : ℝ → ℝ) (hcE : ∀ r, 0 < r → 0 < cE r)
    (U K₁ K₂ : Set (Space p.d))
    (hBorel : ClosedCrossingBorelInput p U K₁ K₂)
    (hQuantiles : CanonicalCrossingQuantilesInput p μ h E cE U K₁ K₂)
    (hDensity : StrongProfileDenseComparisonInput p μ h E cE) :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ ω ∂μ, ∀ x y : Space p.d,
      E (h ω) (x, y) ≤ ENNReal.ofReal C * D (h ω) (x, y) := by
  obtain ⟨Rstar, hRstar, hRatio⟩ := raw_profile_le_power_of_exact_covariance p E hE hCov
    μ h hh cE hcE U K₁ K₂ (hBorel E hCanonical.1) hQuantiles
  exact comparison_of_bounded_profile_ratio μ (fun ω => (D (h ω)).toExtMetric)
    (fun ω => (E (h ω)).toExtMetric) _ _ (hDensity D hD) hRstar hRatio

/-- SV-14.21 / Corollary 13.9, with compact reference geometry and the existing
A.2/A.4 proofs supplying measurability. The only named unfinished inputs are
the canonical crossing quantiles from §11/§12 and the strong-competitor branch
of SV-14.18. Exact covariance is the explicit forward gate of Proposition
13.33. The conclusion is simultaneous at every point pair on one event. -/
theorem canonical_le_strong
    (p : Assembly.Parameters) (D E : Assembly.Rule p)
    (hCanonical : Assembly.Canonical p E) (hE : Assembly.PreStrong p E)
    (hCov : Assembly.ExactCovariance p E) (hD : Assembly.Strong p D)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (h : Ω → Distribution p.d) (hh : HigherDimLQGMetric.IsNormalizedLGF h μ)
    (cE : ℝ → ℝ) (hcE : ∀ r, 0 < r → 0 < cE r)
    (U K₁ K₂ : Set (Space p.d))
    (hU : IsCompact U) (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hQuantiles : CanonicalCrossingQuantilesInput p μ h E cE U K₁ K₂)
    (hDensity : StrongProfileDenseComparisonInput p μ h E cE) :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ ω ∂μ, ∀ x y : Space p.d,
      E (h ω) (x, y) ≤ ENNReal.ofReal C * D (h ω) (x, y) :=
  canonical_le_strong_of_covariance_and_density p D E hCanonical hE hCov hD
    μ h hh cE hcE U K₁ K₂ (closedCrossingBorelInput_of_compact p U K₁ K₂ hU hK₁ hK₂)
    hQuantiles hDensity

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.raw_profile_le_power_of_exact_covariance
#print axioms PositiveQMetric.S14.canonical_le_strong_of_covariance_and_density
#print axioms PositiveQMetric.S14.canonical_le_strong
