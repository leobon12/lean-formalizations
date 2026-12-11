import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Uniform expectation stability for spatial probability laws

The estimate is uniform over both measures. It uses the actual
Lévy–Prokhorov set inequalities and layer cake; no coupling theorem or
separability hypothesis is required.
-/

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal BoundedContinuousFunction

namespace BouRabeeGwynne

variable {Ω : Type*} [PseudoMetricSpace Ω] [MeasurableSpace Ω]
  [OpensMeasurableSpace Ω]

private lemma integrableOn_measure_family (ν : Measure Ω) [IsProbabilityMeasure ν]
    (S : ℝ → Set Ω) (hS : Antitone S) (b : ℝ) :
    IntegrableOn (fun t => ν.real (S t)) (Ioc 0 b) := by
  apply Measure.integrableOn_of_bounded (M := (1 : ℝ)) measure_Ioc_lt_top.ne
  · apply Measurable.aestronglyMeasurable
    apply Measurable.ennreal_toReal
    exact Antitone.measurable (fun _ _ hst => measure_mono (hS hst))
  · apply Eventually.of_forall
    intro t
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    calc
      ν.real (S t) ≤ ν.real univ := measureReal_mono (subset_univ _)
      _ = 1 := by simp

set_option maxHeartbeats 400000 in
/-- A modulus of continuity turns the actual LP layer-cake bound into an
expectation estimate for a nonnegative bounded continuous test. -/
theorem integral_le_of_levyProkhorovEDist_lt_of_oscillation
    (f : Ω →ᵇ ℝ) (hfnn : ∀ x, 0 ≤ f x)
    {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε)
    (hmod : ∀ x y, dist x y < ε → f y ≤ f x + a)
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμν : levyProkhorovEDist μ ν < ENNReal.ofReal ε) :
    (∫ x, f x ∂μ) ≤ (∫ x, f x ∂ν) + a + ε * ‖f‖ := by
  let g : Ω →ᵇ ℝ := f + BoundedContinuousFunction.const Ω a
  have hgnn : ∀ x, 0 ≤ g x := fun x => add_nonneg (hfnn x) ha
  have hnorm : ‖f‖ ≤ ‖g‖ := by
    apply (BoundedContinuousFunction.norm_le (norm_nonneg g)).mpr
    intro x
    calc
      ‖f x‖ = f x := Real.norm_of_nonneg (hfnn x)
      _ ≤ g x := le_add_of_nonneg_right ha
      _ ≤ ‖g‖ := g.apply_le_norm x
  have hthick (t : ℝ) : thickening ε {x | t ≤ f x} ⊆ {x | t ≤ g x} := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.mp hx
    exact hy.trans (hmod x y hxy)
  have hantiThick : Antitone (fun t : ℝ => thickening ε {x : Ω | t ≤ f x}) := by
    intro s t hst
    exact thickening_subset_of_subset ε
      (show {x : Ω | t ≤ f x} ⊆ {x : Ω | s ≤ f x} from fun _ hx => hst.trans hx)
  have hintThick : IntegrableOn
      (fun t => ν.real (thickening ε {x | t ≤ f x})) (Ioc 0 ‖f‖) :=
    integrableOn_measure_family ν (fun t : ℝ => thickening ε {x : Ω | t ≤ f x})
      hantiThick ‖f‖
  have hintG (b : ℝ) : IntegrableOn (fun t => ν.real {x | t ≤ g x}) (Ioc 0 b) :=
    integrableOn_measure_family ν (fun t : ℝ => {x : Ω | t ≤ g x})
      (fun _ _ hst _ h => hst.trans h) b
  have hshift : (∫ x, g x ∂ν) = (∫ x, f x ∂ν) + a := by
    change (∫ x, f x + a ∂ν) = _
    rw [integral_add (f.integrable ν) (integrable_const a)]
    simp
  calc
    (∫ x, f x ∂μ) ≤
        (∫ t in Ioc 0 ‖f‖, ν.real (thickening ε {x | t ≤ f x})) + ε * ‖f‖ :=
      BoundedContinuousFunction.integral_le_of_levyProkhorovEDist_lt
        μ ν hε hμν f (Eventually.of_forall hfnn)
    _ ≤ (∫ t in Ioc 0 ‖f‖, ν.real {x | t ≤ g x}) + ε * ‖f‖ := by
      exact add_le_add_left
        (setIntegral_mono hintThick (hintG ‖f‖) (fun t => measureReal_mono (hthick t)))
        (ε * ‖f‖)
    _ ≤ (∫ t in Ioc 0 ‖g‖, ν.real {x | t ≤ g x}) + ε * ‖f‖ := by
      exact add_le_add_left
        (setIntegral_mono_set (hintG ‖g‖)
          (Eventually.of_forall fun _ => measureReal_nonneg)
          (Eventually.of_forall fun t ht => ⟨ht.1, ht.2.trans hnorm⟩))
        (ε * ‖f‖)
    _ = (∫ x, g x ∂ν) + ε * ‖f‖ := by
      rw [g.integral_eq_integral_meas_le ν (Eventually.of_forall hgnn)]
    _ = _ := by rw [hshift]

/-- A bounded uniformly continuous test has a uniform LP expectation modulus,
valid simultaneously for every pair of probability measures. -/
theorem exists_levyProkhorovEDist_bound_for_integral
    (f : Ω →ᵇ ℝ) (hf : UniformContinuous f) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (μ ν : Measure Ω),
      IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      levyProkhorovEDist μ ν ≤ ENNReal.ofReal δ →
      |(∫ x, f x ∂μ) - (∫ x, f x ∂ν)| ≤ η := by
  let g : Ω →ᵇ ℝ := f + BoundedContinuousFunction.const Ω ‖f‖
  have hgnn : ∀ x, 0 ≤ g x := by
    intro x
    have hx := f.neg_norm_le_apply x
    change 0 ≤ f x + ‖f‖
    linarith
  have hgUC : UniformContinuous g := by
    change UniformContinuous (fun x => f x + ‖f‖)
    exact hf.add uniformContinuous_const
  obtain ⟨r, hr, hmod⟩ := Metric.uniformContinuous_iff.mp hgUC (η / 2) (by positivity)
  let ε := min r (η / (2 * (‖g‖ + 1)))
  have hε : 0 < ε := lt_min hr (div_pos hη (by positivity))
  have hεr : ε ≤ r := min_le_left _ _
  have hcost : η / 2 + ε * ‖g‖ ≤ η := by
    have hb := (le_div_iff₀ (show 0 < 2 * (‖g‖ + 1) by positivity)).mp
      (min_le_right r (η / (2 * (‖g‖ + 1))))
    change ε * (2 * (‖g‖ + 1)) ≤ η at hb
    nlinarith [norm_nonneg g]
  have hosc : ∀ x y, dist x y < ε → g y ≤ g x + η / 2 := by
    intro x y hxy
    have h := hmod (hxy.trans_le hεr)
    rw [Real.dist_eq] at h
    have hh := (abs_lt.mp h).1
    linarith
  refine ⟨ε / 2, by positivity, ?_⟩
  intro μ ν hμ hν hclose
  letI := hμ
  letI := hν
  have hstrict : levyProkhorovEDist μ ν < ENNReal.ofReal ε :=
    hclose.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (by linarith))
  have hleft := integral_le_of_levyProkhorovEDist_lt_of_oscillation g hgnn
    (show 0 ≤ η / 2 by positivity) hε hosc μ ν hstrict
  have hright := integral_le_of_levyProkhorovEDist_lt_of_oscillation g hgnn
    (show 0 ≤ η / 2 by positivity) hε hosc ν μ (by
      rwa [levyProkhorovEDist_comm])
  have hshift (σ : Measure Ω) [IsProbabilityMeasure σ] :
      (∫ x, g x ∂σ) = (∫ x, f x ∂σ) + ‖f‖ := by
    change (∫ x, f x + ‖f‖ ∂σ) = _
    rw [integral_add (f.integrable σ) (integrable_const ‖f‖)]
    simp
  rw [hshift μ, hshift ν] at hleft hright
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end BouRabeeGwynne
