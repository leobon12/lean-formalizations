import PositiveQMetric.Field.WhiteNoise
import Mathlib.Analysis.SpecialFunctions.Log.PosLog

/-!
# Uniform logarithmic bounds for barrier kernels

Step SV-06.8, Lemma 6.1, equation (6.3), paper text lines 1409–1423.
The white-noise vectors and admissible kernel are the shared field vocabulary.
The fine-band estimate adapts the existing two-dimensional lemma
`HigherDimLFPP.TwoD.setIntegral_autoCorr_div_le` to arbitrary dimension and
arbitrary positive upper scale. Only distinct spatial points are admitted in
the logarithmic estimate.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace NNReal

namespace PositiveQMetric

/-- SV-06.8: the fine-band autocorrelation integral has a logarithmic bound
independent of its lower cutoff, in every dimension and at every positive
upper scale. This is the dimension/scale adapter of the existing
`HigherDimLFPP.TwoD.setIntegral_autoCorr_div_le`. -/
theorem s06_integral_autoCorr_div_le
    {d : ℕ} (K : NoiseKernel d) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ : ∀ y, ρ ≤ ‖y‖ → K.1 y = 0)
    {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r)
    {v : Space d} (hv : v ≠ 0) :
    ∫ t in Ioo ε r, HigherDimLFPP.autoCorr K.1 (t⁻¹ • v) / t ≤
      Real.posLog (2 * ρ * r / ‖v‖) := by
  set a : ℝ := ‖v‖ / (2 * ρ) with ha
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  have ha0 : 0 < a := by positivity
  set g : ℝ → ℝ := (Ioo a r).indicator fun t => t⁻¹ with hg
  have hg_int : Integrable g := by
    rw [hg, integrable_indicator_iff measurableSet_Ioo]
    refine (ContinuousOn.integrableOn_Icc (continuousOn_inv₀.mono ?_)).mono_set
      Ioo_subset_Icc_self
    intro t ht
    exact (ha0.trans_le ht.1).ne'
  have hg_nn : ∀ t, 0 ≤ g t := fun t => by
    rw [hg]
    by_cases ht : t ∈ Ioo a r
    · rw [indicator_of_mem ht]
      exact inv_nonneg.2 (ha0.trans ht.1).le
    · rw [indicator_of_notMem ht]
  have hle : ∀ t ∈ Ioo ε r,
      HigherDimLFPP.autoCorr K.1 (t⁻¹ • v) / t ≤ g t := by
    intro t ht
    have ht0 : 0 < t := hε.trans ht.1
    by_cases hta : a < t
    · rw [hg, indicator_of_mem (show t ∈ Ioo a r from ⟨hta, ht.2⟩), div_eq_mul_inv]
      calc HigherDimLFPP.autoCorr K.1 (t⁻¹ • v) * t⁻¹ ≤ 1 * t⁻¹ :=
            mul_le_mul_of_nonneg_right (HigherDimLFPP.autoCorr_le_one K.2 _)
              (inv_nonneg.2 ht0.le)
        _ = t⁻¹ := one_mul _
    · have hfar : 2 * ρ ≤ ‖t⁻¹ • v‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht0.le), inv_mul_eq_div,
          le_div_iff₀ ht0]
        rw [not_lt, ha, le_div_iff₀ (by positivity)] at hta
        linarith
      rw [HigherDimLFPP.autoCorr_eq_zero_of_two_mul_le hρ hfar, zero_div]
      exact hg_nn t
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo ε r)]
      fun t => HigherDimLFPP.autoCorr K.1 (t⁻¹ • v) / t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact div_nonneg (HigherDimLFPP.autoCorr_nonneg K.2 _) (hε.trans ht.1).le
  have hle' : (fun t => HigherDimLFPP.autoCorr K.1 (t⁻¹ • v) / t)
      ≤ᵐ[volume.restrict (Ioo ε r)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hle t ht
  calc ∫ t in Ioo ε r, HigherDimLFPP.autoCorr K.1 (t⁻¹ • v) / t
      ≤ ∫ t in Ioo ε r, g t := integral_mono_of_nonneg hnn hg_int.integrableOn hle'
    _ ≤ ∫ t, g t := setIntegral_le_integral hg_int (Eventually.of_forall hg_nn)
    _ = ∫ t in Ioo a r, t⁻¹ := integral_indicator measurableSet_Ioo
    _ ≤ Real.posLog (2 * ρ * r / ‖v‖) := by
        rcases lt_or_ge a r with har | har
        · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le har.le,
            integral_inv_of_pos ha0 hr, Real.posLog_apply]
          have heq : r / a = 2 * ρ * r / ‖v‖ := by rw [ha]; field_simp
          rw [heq]
          exact le_max_right _ _
        · rw [Ioo_eq_empty (not_lt.2 har), Measure.restrict_empty, integral_zero_measure]
          exact Real.posLog_nonneg

/-- SV-06.8: separating scales removes all coarse/fine cross terms in
centered barrier kernels, including empty fine bands. -/
theorem s06_inner_centered_bandVector_eq
    {d : ℕ} (K : NoiseKernel d) (a b r : Scale)
    (har : a.1 ≤ r.1) (hbr : b.1 ≤ r.1) (hr1 : r.1 ≤ 1)
    (z x y : Space d) :
    inner ℝ (bandVector K a ⟨1, zero_lt_one⟩ x - bandVector K r ⟨1, zero_lt_one⟩ z)
      (bandVector K b ⟨1, zero_lt_one⟩ y - bandVector K r ⟨1, zero_lt_one⟩ z) =
    inner ℝ (bandVector K r ⟨1, zero_lt_one⟩ x - bandVector K r ⟨1, zero_lt_one⟩ z)
      (bandVector K r ⟨1, zero_lt_one⟩ y - bandVector K r ⟨1, zero_lt_one⟩ z) +
    inner ℝ (bandVector K a r x) (bandVector K b r y) := by
  simp only [bandVector_eq_bandVec]
  have hdec (c : Scale) (hcr : c.1 ≤ r.1) (u : Space d) :
      HigherDimLFPP.bandVec K.1 c.1 1 u - HigherDimLFPP.bandVec K.1 r.1 1 z =
      (HigherDimLFPP.bandVec K.1 r.1 1 u - HigherDimLFPP.bandVec K.1 r.1 1 z) +
        HigherDimLFPP.bandVec K.1 c.1 r.1 u := by
    rw [← HigherDimLFPP.bandVec_add K.2 c.2 hcr hr1 u]
    abel
  have horth (c : Scale) (u w : Space d) :
      inner ℝ (HigherDimLFPP.bandVec K.1 r.1 1 u)
        (HigherDimLFPP.bandVec K.1 c.1 r.1 w) = 0 :=
    HigherDimLFPP.inner_bandVec_eq_zero_of_le K.2 r.2 c.2
      ((min_le_right _ _).trans (le_max_left _ _)) u w
  have hc1 : inner ℝ
      (HigherDimLFPP.bandVec K.1 r.1 1 x - HigherDimLFPP.bandVec K.1 r.1 1 z)
      (HigherDimLFPP.bandVec K.1 b.1 r.1 y) = 0 := by
    rw [inner_sub_left, horth, horth, sub_self]
  have hc2 : inner ℝ (HigherDimLFPP.bandVec K.1 a.1 r.1 x)
      (HigherDimLFPP.bandVec K.1 r.1 1 y - HigherDimLFPP.bandVec K.1 r.1 1 z) = 0 := by
    rw [real_inner_comm, inner_sub_left, horth, horth, sub_self]
  rw [hdec a har x, hdec b hbr y, inner_add_left, inner_add_right, inner_add_right,
    hc1, hc2]
  ring

/-- SV-06.8: uniform fine-band covariance control with no relation required
between the two positive lower cutoffs. -/
theorem s06_abs_inner_fine_bandVector_le
    {d : ℕ} (K : NoiseKernel d) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ : ∀ y, ρ ≤ ‖y‖ → K.1 y = 0)
    (a b r : Scale) {x y : Space d} (hxy : x ≠ y) :
    |inner ℝ (bandVector K a r x) (bandVector K b r y)| ≤
      Real.posLog (2 * ρ * r.1 / ‖x - y‖) := by
  simp only [bandVector_eq_bandVec]
  rw [HigherDimLFPP.inner_bandVec K.2 a.2 b.2, min_self]
  have hnonneg : 0 ≤ ∫ t in Ioo (max a.1 b.1) r.1,
      HigherDimLFPP.autoCorr K.1 (t⁻¹ • (x - y)) / t := by
    refine setIntegral_nonneg measurableSet_Ioo fun t ht => ?_
    exact div_nonneg (HigherDimLFPP.autoCorr_nonneg K.2 _)
      (a.2.le.trans ((le_max_left _ _).trans ht.1.le))
  rw [abs_of_nonneg hnonneg]
  exact s06_integral_autoCorr_div_le K hρ0 hρ
    (a.2.trans_le (le_max_left _ _)) r.2 (sub_ne_zero.mpr hxy)

/-- SV-06.8 / (6.3), physical-scale form. The constant depends only on
`K` and the prescribed target radius factor `CW`, and is uniform in all
positive cutoffs and all target centers. -/
theorem s06_exists_centered_kernel_bound
    {d : ℕ} (K : NoiseKernel d) {CW : ℝ} (hCW : 0 ≤ CW) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a b r : Scale),
      a.1 ≤ r.1 → b.1 ≤ r.1 → r.1 ≤ 1 → ∀ (z x y : Space d),
      ‖x - z‖ ≤ CW * r.1 → ‖y - z‖ ≤ CW * r.1 → x ≠ y →
      |inner ℝ
        (bandVector K a ⟨1, zero_lt_one⟩ x - bandVector K r ⟨1, zero_lt_one⟩ z)
        (bandVector K b ⟨1, zero_lt_one⟩ y - bandVector K r ⟨1, zero_lt_one⟩ z)| ≤
        C * (1 + max (Real.log (r.1 / ‖x - y‖)) 0) := by
  obtain ⟨ρ, hρ0, hρ⟩ := K.2.exists_radius
  obtain ⟨L, hL0, hL⟩ := HigherDimLFPP.exists_norm_bandVec_sub_sq_le K.2
  have hD : 0 ≤ L * CW ^ 2 := mul_nonneg hL0 (sq_nonneg _)
  have hB : 0 ≤ Real.posLog (2 * ρ) := Real.posLog_nonneg
  refine ⟨L * CW ^ 2 + Real.posLog (2 * ρ) + 1, by positivity, ?_⟩
  intro a b r har hbr hr1 z x y hx hy hxy
  have hcoarse (u : Space d) (hu : ‖u - z‖ ≤ CW * r.1) :
      ‖bandVector K r ⟨1, zero_lt_one⟩ u -
        bandVector K r ⟨1, zero_lt_one⟩ z‖ ^ 2 ≤ L * CW ^ 2 := by
    simp only [bandVector_eq_bandVec]
    calc ‖HigherDimLFPP.bandVec K.1 r.1 1 u - HigherDimLFPP.bandVec K.1 r.1 1 z‖ ^ 2
        ≤ L * ‖u - z‖ ^ 2 / r.1 ^ 2 := hL r.1 r.2 1 u z
      _ ≤ L * (CW * r.1) ^ 2 / r.1 ^ 2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        apply mul_le_mul_of_nonneg_left _ hL0
        exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hCW r.2.le)).mpr hu
      _ = L * CW ^ 2 := by field_simp [ne_of_gt r.2]
  have hcx := hcoarse x hx
  have hcy := hcoarse y hy
  have hcoarse_inner :
      |inner ℝ
        (bandVector K r ⟨1, zero_lt_one⟩ x - bandVector K r ⟨1, zero_lt_one⟩ z)
        (bandVector K r ⟨1, zero_lt_one⟩ y - bandVector K r ⟨1, zero_lt_one⟩ z)| ≤
        L * CW ^ 2 := by
    have hCS := abs_real_inner_le_norm
      (bandVector K r ⟨1, zero_lt_one⟩ x - bandVector K r ⟨1, zero_lt_one⟩ z)
      (bandVector K r ⟨1, zero_lt_one⟩ y - bandVector K r ⟨1, zero_lt_one⟩ z)
    nlinarith [sq_nonneg
      (‖bandVector K r ⟨1, zero_lt_one⟩ x - bandVector K r ⟨1, zero_lt_one⟩ z‖ -
        ‖bandVector K r ⟨1, zero_lt_one⟩ y - bandVector K r ⟨1, zero_lt_one⟩ z‖)]
  have hfine := s06_abs_inner_fine_bandVector_le K hρ0 hρ a b r hxy
  have hlog : Real.posLog (2 * ρ * r.1 / ‖x - y‖) ≤
      Real.posLog (2 * ρ) + Real.posLog (r.1 / ‖x - y‖) := by
    simpa only [mul_div_assoc] using
      (Real.posLog_mul (x := 2 * ρ) (y := r.1 / ‖x - y‖))
  rw [s06_inner_centered_bandVector_eq K a b r har hbr hr1 z x y]
  calc
    |inner ℝ
        (bandVector K r ⟨1, zero_lt_one⟩ x - bandVector K r ⟨1, zero_lt_one⟩ z)
        (bandVector K r ⟨1, zero_lt_one⟩ y - bandVector K r ⟨1, zero_lt_one⟩ z) +
      inner ℝ (bandVector K a r x) (bandVector K b r y)|
      ≤ |inner ℝ
        (bandVector K r ⟨1, zero_lt_one⟩ x - bandVector K r ⟨1, zero_lt_one⟩ z)
        (bandVector K r ⟨1, zero_lt_one⟩ y - bandVector K r ⟨1, zero_lt_one⟩ z)| +
        |inner ℝ (bandVector K a r x) (bandVector K b r y)| := abs_add_le _ _
    _ ≤ L * CW ^ 2 + Real.posLog (2 * ρ * r.1 / ‖x - y‖) :=
      add_le_add hcoarse_inner hfine
    _ ≤ L * CW ^ 2 + (Real.posLog (2 * ρ) + Real.posLog (r.1 / ‖x - y‖)) :=
      add_le_add le_rfl hlog
    _ ≤ (L * CW ^ 2 + Real.posLog (2 * ρ) + 1) *
        (1 + max (Real.log (r.1 / ‖x - y‖)) 0) := by
      have hu : 0 ≤ Real.posLog (r.1 / ‖x - y‖) := Real.posLog_nonneg
      rw [max_comm (Real.log (r.1 / ‖x - y‖)) 0, ← Real.posLog_apply]
      nlinarith [mul_nonneg (add_nonneg hD hB) hu]

/-- SV-06.8 / paper (6.3), dyadic form: for every `m ≤ k, ℓ`, the
centered sharp-field kernels obey one uniform logarithmic covariance bound.
The center and both spatial points vary freely subject only to the fixed
radius comparison and `x ≠ y`. -/
theorem s06_exists_dyadic_kernel_bound
    {d : ℕ} (K : NoiseKernel d) {CW : ℝ} (hCW : 0 ≤ CW) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m k ℓ : ℕ), m ≤ k → m ≤ ℓ →
      ∀ (z x y : Space d),
      ‖x - z‖ ≤ CW * (2 : ℝ) ^ (-(m : ℝ)) →
      ‖y - z‖ ≤ CW * (2 : ℝ) ^ (-(m : ℝ)) → x ≠ y →
      |inner ℝ
        (bandVector K (dyadicScale (k : ℝ≥0)) ⟨1, zero_lt_one⟩ x -
          bandVector K (dyadicScale (m : ℝ≥0)) ⟨1, zero_lt_one⟩ z)
        (bandVector K (dyadicScale (ℓ : ℝ≥0)) ⟨1, zero_lt_one⟩ y -
          bandVector K (dyadicScale (m : ℝ≥0)) ⟨1, zero_lt_one⟩ z)| ≤
        C * (1 + max (Real.log ((2 : ℝ) ^ (-(m : ℝ)) / ‖x - y‖)) 0) := by
  obtain ⟨C, hC0, hC⟩ := s06_exists_centered_kernel_bound K hCW
  refine ⟨C, hC0, ?_⟩
  intro m k ℓ hmk hmℓ z x y hx hy hxy
  have hscale (i j : ℕ) (hij : i ≤ j) :
      (dyadicScale (j : ℝ≥0)).1 ≤ (dyadicScale (i : ℝ≥0)).1 := by
    dsimp only [dyadicScale]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact neg_le_neg (by exact_mod_cast hij)
  exact hC (dyadicScale (k : ℝ≥0)) (dyadicScale (ℓ : ℝ≥0))
    (dyadicScale (m : ℝ≥0)) (hscale m k hmk) (hscale m ℓ hmℓ)
    (dyadicScale_le_one _) z x y hx hy hxy

end PositiveQMetric

#print axioms PositiveQMetric.s06_integral_autoCorr_div_le

#print axioms PositiveQMetric.s06_inner_centered_bandVector_eq
#print axioms PositiveQMetric.s06_abs_inner_fine_bandVector_le

#print axioms PositiveQMetric.s06_exists_centered_kernel_bound

#print axioms PositiveQMetric.s06_exists_dyadic_kernel_bound
