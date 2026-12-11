import PositiveQMetric.Field.Mollifier
import HigherDimLQGMetric.Frozen.NormLGFLawSpec
import HigherDimLQGMetric.Sphere.Scaling
import HigherDimLQGMetric.Sphere.Var
import HigherDimLQGMetric.LogEnergy.Fourier

/-!
# The unit-sphere-pinned whole-space law

The canonical normalized LGF law is reused together with its proved characterization and
uniqueness. This file supplies the law-level vocabulary and consequences of Lemmas 2.1–2.2.
It does not assert a joint coupling of this field with the arbitrary-kernel white noise of
(2.1)–(2.3); that additional construction must be proved separately.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped FourierTransform

namespace PositiveQMetric

/-- The source dimension domain, excluding the library definition's off-domain branch. -/
abbrev Dimension := {d : ℕ // 3 ≤ d}

/-- The law of the whole-space field with zero unit-sphere average, characterized below. -/
def wholeSpaceLaw (d : Dimension) : Measure (Distribution d.1) :=
  HigherDimLQGMetric.normLGFLaw d.1

/-- Complete library characterization: this is a probability law of a normalized field and is
the unique such law. Thus the reused canonical-law choice has its source meaning. -/
theorem wholeSpaceLaw_characterization (d : Dimension) :
    IsProbabilityMeasure (wholeSpaceLaw d) ∧
      HigherDimLQGMetric.IsNormalizedLGF id (wholeSpaceLaw d) ∧
      ∀ μ : Measure (Distribution d.1), IsProbabilityMeasure μ →
        HigherDimLQGMetric.IsNormalizedLGF id μ → μ = wholeSpaceLaw d :=
  HigherDimLQGMetric.normLGFLaw_spec d.1 (by have := d.2; omega)

instance wholeSpaceLaw_probability (d : Dimension) : IsProbabilityMeasure (wholeSpaceLaw d) :=
  (wholeSpaceLaw_characterization d).1

/-- A whole-space normalized field on any probability space has this law. -/
theorem wholeSpaceLaw_bridge (d : Dimension) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → Distribution d.1}
    (hh : HigherDimLQGMetric.IsNormalizedLGF h P) : P.map h = wholeSpaceLaw d :=
  (wholeSpaceLaw_characterization d).2.2 _ inferInstance hh.map_id

/-- Covariance (2.4), for the literal test-function carrier with zero-integral hypotheses. -/
theorem wholeSpace_covariance (d : Dimension) (φ ψ : Test d.1)
    (hφ : ∫ x, φ x = 0) (hψ : ∫ x, ψ x = 0) :
    cov[(fun h : Distribution d.1 => h φ), (fun h : Distribution d.1 => h ψ); wholeSpaceLaw d] =
      ∫ x, ∫ y, φ x * Real.log (1 / ‖x - y‖) * ψ y := by
  calc
    _ = HigherDimLQGMetric.logCovRd φ ψ :=
      ((wholeSpaceLaw_characterization d).2.1.1).covariance_eq ⟨φ, hφ⟩ ⟨ψ, hψ⟩
    _ = _ := by simp only [HigherDimLQGMetric.logCovRd, one_div, Real.log_inv]

/-- Sphere pinning is backed by an actual convergent sequence, not the default value of
`limUnder`: under this law the mollified unit-sphere averages tend to zero almost surely. -/
theorem wholeSpace_pinning (d : Dimension) :
    ∀ᵐ h ∂wholeSpaceLaw d,
      Tendsto (HigherDimLQGMetric.sphereAvgSeq h 1 0) atTop (𝓝 0) := by
  have hh := (wholeSpaceLaw_characterization d).2.1
  filter_upwards [hh.1.ae_exists_tendsto_sphereAvgSeq (by have := d.2; omega) one_pos 0,
    hh.2] with h hconv hzero
  rw [← hzero]
  exact HigherDimLQGMetric.tendsto_sphereAvgSeq_sphereAvg hconv

/-- Scaling and recentering in Lemma 2.1, as equality of laws on actual distributions. -/
theorem wholeSpace_scaling (d : Dimension) (r : Scale) (z : Space d.1) :
    (wholeSpaceLaw d).map (fun h => HigherDimLQGMetric.addConst
      (HigherDimLQGMetric.affineComp r.1 z h) (-HigherDimLQGMetric.sphereAvg h r.1 z)) =
        wholeSpaceLaw d := by
  have hs := ((wholeSpaceLaw_characterization d).2.1).map_affineComp_sub_sphereAvg
    (by have := d.2; omega) r.2 z
  rw [Measure.map_id] at hs
  exact hs

/-- The first estimate in (2.5), uniformly on every norm-bounded set of centers. -/
theorem wholeSpace_smallSphere_variance (d : Dimension) (L : ℝ) :
    ∃ C : ℝ, ∀ r : Scale, r.1 ≤ 1 → ∀ z : Space d.1, ‖z‖ ≤ L →
      |Var[(fun h : Distribution d.1 => HigherDimLQGMetric.sphereAvg h r.1 z); wholeSpaceLaw d] -
        Real.log (1 / r.1)| ≤ C := by
  obtain ⟨C, hC⟩ := HigherDimLQGMetric.exists_abs_variance_sphereAvg_sub_sub_log_le
    (d := d.1) (by have := d.2; omega) L
  refine ⟨C, fun r hr z hz => ?_⟩
  have hh := (wholeSpaceLaw_characterization d).2.1
  have hb := hC hh.1 r.2 hr z 0 (by simpa only [sub_zero, mul_one] using hz)
  simp only [id_eq] at hb
  have he : (fun h : Distribution d.1 => HigherDimLQGMetric.sphereAvg h r.1 z -
      HigherDimLQGMetric.sphereAvg h 1 0) =ᵐ[wholeSpaceLaw d]
      (fun h => HigherDimLQGMetric.sphereAvg h r.1 z) := by
    filter_upwards [hh.2] with h hp
    simp only [id_eq] at hp
    rw [hp, sub_zero]
  rwa [variance_congr he] at hb

/-- The large-concentric-sphere estimate in (2.5), uniformly for `R ≥ 1`. -/
theorem wholeSpace_largeSphere_variance (d : Dimension) :
    ∃ C : ℝ, ∀ R : Scale, 1 ≤ R.1 →
      |Var[(fun h : Distribution d.1 => HigherDimLQGMetric.sphereAvg h R.1 0); wholeSpaceLaw d] -
        Real.log R.1| ≤ C := by
  obtain ⟨C, hC⟩ := HigherDimLQGMetric.exists_abs_variance_sphereAvg_sub_sub_log_le
    (d := d.1) (by have := d.2; omega) 0
  refine ⟨C, fun R hR => ?_⟩
  have hh := (wholeSpaceLaw_characterization d).2.1
  have hb := hC hh.1 one_pos hR (0 : Space d.1) 0 (by simp)
  simp only [id_eq] at hb
  have he : (fun h : Distribution d.1 => HigherDimLQGMetric.sphereAvg h 1 0 -
      HigherDimLQGMetric.sphereAvg h R.1 0) =ᵐ[wholeSpaceLaw d]
      (fun h => -HigherDimLQGMetric.sphereAvg h R.1 0) := by
    filter_upwards [hh.2] with h hp
    simp only [id_eq] at hp
    rw [hp, zero_sub]
  simpa only [variance_congr he, variance_fun_neg, div_one] using hb

/-- Lemma 2.2's spectral variance with the same Fourier convention, obtained from the pinned
library's proved logarithmic-energy Fourier formula. The spectral integrand is integrable. -/
theorem wholeSpace_spectral_variance (d : Dimension) :
    ∃ κd : ℝ, 0 < κd ∧ ∀ φ : Test d.1, (∫ x, φ x = 0) →
      Var[(fun h : Distribution d.1 => h φ); wholeSpaceLaw d] =
        κd * ∫ ζ : Space d.1, ‖ζ‖ ^ (-(d.1 : ℝ)) *
          ‖𝓕 (fun x : Space d.1 => (φ x : ℂ)) ζ‖ ^ 2 := by
  obtain ⟨κd, hκd, hspec⟩ := HigherDimLQGMetric.logCovRd_eq_fourier
    (d := d.1) (by have := d.2; omega)
  refine ⟨κd, hκd, fun φ hφ => ?_⟩
  rw [← covariance_self (HigherDimLQGMetric.measurable_distOn_apply φ).aemeasurable]
  exact (((wholeSpaceLaw_characterization d).2.1.1).covariance_eq ⟨φ, hφ⟩ ⟨φ, hφ⟩).trans
    (hspec ⟨φ, hφ⟩)

theorem integrable_spectral_variance (d : Dimension) (φ : Test d.1) (hφ : ∫ x, φ x = 0) :
    Integrable (fun ζ : Space d.1 => ‖ζ‖ ^ (-(d.1 : ℝ)) *
      ‖𝓕 (fun x : Space d.1 => (φ x : ℂ)) ζ‖ ^ 2) :=
  HigherDimLQGMetric.integrable_test_fourier_weight (by have := d.2; omega) ⟨φ, hφ⟩

end PositiveQMetric
