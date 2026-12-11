import PositiveQMetric.Prelim.E21PolynomialOscillation
import PositiveQMetric.Prelim.E21Regularization
import PositiveQMetric.Prelim.E21StationaryDifference
import PositiveQMetric.Field.Fine
import HigherDimLQGMetric.KernelIndep.Asymptotic

/-! Lemma 2.5(3), (2.14), for the stationary convolution field `X_t` at its
cutoff scale: the maximal oscillation over polynomially enlarged cells centered
in a working box exceeds `δ t` with probability `≤ C exp(-c t²/log(t+2))`.

Route: `|X z − X w| ≤ |H z − H w| + 2 sup |X − H|`. The sharp oscillation tail
applies at level `δ/2` (`sharp_field_polynomial_oscillation_tail`). The
difference has supremum `O(√t)` with a fixed Gaussian tail
(`gaussian_regularization_comparison`), which is negligible at level `δ t/4`. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal

namespace PositiveQMetric

/-- (2.14) for the stationary convolution field. -/
theorem stationary_field_polynomial_oscillation_tail {d : ℕ} [NeZero d] (K : NoiseKernel d)
    (ρ : Mollifier d) {R S A δ : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S) (hA : 0 ≤ A) (hδ : 0 < δ)
    (x₀ : Space d) :
    ∃ C c m₀ : ℝ, 0 < C ∧ 0 < c ∧ ∀ t : ℝ≥0, m₀ ≤ (t : ℝ) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ},
      IsWhiteNoise P W → ∀ {Hfine : Ω → Distribution d},
      IsFineVersion P W K ⟨1, zero_lt_one⟩ Hfine →
      P {ω | ∃ x ∈ HigherDimLFPP.Osc.box x₀ S,
        ∃ z ∈ HigherDimLFPP.Osc.box x (R * ((1 + (t : ℝ)) ^ A * (2 : ℝ) ^ (-(t : ℝ)))),
        ∃ w ∈ HigherDimLFPP.Osc.box x (R * ((1 + (t : ℝ)) ^ A * (2 : ℝ) ^ (-(t : ℝ)))),
        δ * t < |stationaryField ρ t (Hfine ω) z - stationaryField ρ t (Hfine ω) w|} ≤
        ENNReal.ofReal (C * Real.exp (-c * (t : ℝ) ^ 2 / Real.log (t + 2))) := by
  obtain ⟨C₁, c₁, hC₁, hc₁, hev⟩ := sharp_field_polynomial_oscillation_tail K.2 hR hS hA
    (δ := δ / 2) (by positivity) x₀
  obtain ⟨V₁, L', hV₁, hL', hdb⟩ := stationary_sharp_difference_bounds K ρ
  let R₂ := S + R
  obtain ⟨C₀, hC₀, hcmp⟩ := gaussian_regularization_comparison (d := d) hL' hV₁
    (R := R₂) (by positivity)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hb : ∀ᶠ m : ℝ in atTop, (1 + m) ^ A * (2 : ℝ) ^ (-m) < 1 :=
    (polynomial_cutoff_tendsto_zero A).eventually (Iio_mem_nhds one_pos)
  have hsq : ∀ᶠ m : ℝ in atTop, Real.sqrt (1 + Real.log 2 * m) / m < δ / (8 * C₀) :=
    (HigherDimLQGMetric.sqrt_affine_div_tendsto_zero 1 (Real.log 2) zero_le_one
      hlog2.le).eventually (Iio_mem_nhds (by positivity))
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp
    (hev.and (hb.and (hsq.and (eventually_ge_atTop (1 : ℝ)))))
  let c := min c₁ (δ ^ 2 * Real.log 2 / (128 * V₁))
  have hc : 0 < c := lt_min hc₁ (by positivity)
  refine ⟨C₁ + 2, c, m₀, by positivity, hc, fun t ht {Ω} _ {P W} hW {Hfine} hF => ?_⟩
  obtain ⟨hev_t, hb_t, hsq_t, hm1_t⟩ := hm₀ t ht
  have := hW.isProbabilityMeasure
  have ht0 : (0 : ℝ) < t := by linarith
  let a := (dyadicScale t).1
  have ha : 0 < a := (dyadicScale t).2
  have ha1 : a ≤ 1 := dyadicScale_le_one t
  have haeq : a = (2 : ℝ) ^ (-(t : ℝ)) := rfl
  have hloga : Real.log (1 / a) = (t : ℝ) * Real.log 2 := log_inv_dyadicScale t
  obtain ⟨H, hH⟩ := HigherDimLFPP.exists_isBandVersion K.2 hW ha 1
  have hHev := hev_t hW (H := H) hH
  -- the difference field
  let X : Space d → Ω → ℝ := fun z ω => stationaryField ρ t (Hfine ω) z
  let cv := convolutionVector K ⟨1, zero_lt_one⟩ ρ (dyadicScale t)
  let vD : Space d → WhiteNoiseIndex d := fun z => cv z - HigherDimLFPP.bandVec K.1 a 1 z
  have hp : ∀ φ : Test d, (fun ω => Hfine ω φ) =ᵐ[P] W (KernelBand.wnsFine K 1 φ) := by
    intro φ
    have h := hF.ae_pairing φ
    rwa [fineVector_eq_wnsFine] at h
  have hXc : ∀ ω, Continuous fun z => X z ω := fun ω =>
    continuous_stationaryField ρ t (Hfine ω)
  have hXm : ∀ z, Measurable (X z) := fun z =>
    (measurable_stationaryField ρ t).comp (hF.measurable.prodMk measurable_const)
  have hDrep : ∀ z, (fun ω => X z ω - H z ω) =ᵐ[P] W (vD z) := by
    intro z
    filter_upwards [stationaryField_ae_eq_integral K ρ t hp z, hH.ae_eq z,
      hW.sub_ae (cv z) (HigherDimLFPP.bandVec K.1 a 1 z)] with ω h1 h2 h3
    show stationaryField ρ t (Hfine ω) z - H z ω = W (vD z) ω
    rw [h3, h1, h2]
    rfl
  have hD := hcmp hW ha ha1 vD (fun z => (hdb t z z).1) (fun z w => (hdb t z w).2) X H hXc
    hH.continuous hXm hH.measurable hDrep x₀ (u := δ * t / 8) (by positivity)
  -- the event inclusion
  let r := R * ((1 + (t : ℝ)) ^ A * (2 : ℝ) ^ (-(t : ℝ)))
  have hr : r ≤ R := by
    have := mul_le_mul_of_nonneg_left hb_t.le hR
    simpa [r] using this
  have hr0 : 0 ≤ r := by positivity
  have hthr : C₀ * Real.sqrt (Real.log (1 / a) + 1) + δ * t / 8 < δ * t / 4 := by
    rw [hloga]
    have h1 := (div_lt_iff₀ ht0).mp hsq_t
    have h2 : C₀ * Real.sqrt (1 + Real.log 2 * t) < C₀ * (δ / (8 * C₀) * t) :=
      mul_lt_mul_of_pos_left h1 hC₀
    have h3 : C₀ * (δ / (8 * C₀) * t) = δ * t / 8 := by field_simp
    have h4 : Real.sqrt ((t : ℝ) * Real.log 2 + 1) = Real.sqrt (1 + Real.log 2 * t) := by
      congr 1; ring
    rw [h4]
    linarith
  have hbddD : ∀ ω, BddAbove (range fun z : HigherDimLFPP.Osc.box x₀ R₂ =>
      |X z ω - H z ω|) := by
    intro ω
    have : CompactSpace (HigherDimLFPP.Osc.box x₀ R₂) :=
      isCompact_iff_compactSpace.mp (HigherDimLFPP.Osc.isCompact_box x₀ R₂)
    exact (isCompact_range ((((hXc ω).sub (hH.continuous ω))).comp
      continuous_subtype_val).abs).bddAbove
  have hsub : {ω | ∃ x ∈ HigherDimLFPP.Osc.box x₀ S, ∃ z ∈ HigherDimLFPP.Osc.box x r,
      ∃ w ∈ HigherDimLFPP.Osc.box x r, δ * t < |X z ω - X w ω|} ⊆
      {ω | ∃ x ∈ HigherDimLFPP.Osc.box x₀ S, ∃ z ∈ HigherDimLFPP.Osc.box x r,
        ∃ w ∈ HigherDimLFPP.Osc.box x r, δ / 2 * t < |H z ω - H w ω|} ∪
      {ω | C₀ * Real.sqrt (Real.log (1 / a) + 1) + δ * t / 8 <
        ⨆ z : HigherDimLFPP.Osc.box x₀ R₂, |X z ω - H z ω|} := by
    rintro ω ⟨x, hx, z, hz, w, hw, hlt⟩
    by_cases hH2 : δ / 2 * t < |H z ω - H w ω|
    · exact Or.inl ⟨x, hx, z, hz, w, hw, hH2⟩
    · right
      have hzR : z ∈ HigherDimLFPP.Osc.box x₀ R₂ := by
        intro i
        have := abs_sub_le (z i) (x i) (x₀ i)
        have h1 := hz i
        have h2 := hx i
        dsimp [R₂]
        linarith
      have hwR : w ∈ HigherDimLFPP.Osc.box x₀ R₂ := by
        intro i
        have := abs_sub_le (w i) (x i) (x₀ i)
        have h1 := hw i
        have h2 := hx i
        dsimp [R₂]
        linarith
      have hzle := le_ciSup (hbddD ω) ⟨z, hzR⟩
      have hwle := le_ciSup (hbddD ω) ⟨w, hwR⟩
      have htri : |X z ω - X w ω| ≤ |H z ω - H w ω| + |X z ω - H z ω| + |X w ω - H w ω| := by
        have hid : X z ω - X w ω = (H z ω - H w ω) + (X z ω - H z ω) - (X w ω - H w ω) := by
          ring
        rw [hid]
        exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      have hH2' := not_lt.mp hH2
      change C₀ * Real.sqrt (Real.log (1 / a) + 1) + δ * t / 8 <
        ⨆ z : HigherDimLFPP.Osc.box x₀ R₂, |X z ω - H z ω|
      have hdt : 0 < δ * t := by positivity
      have : δ * t / 4 < ⨆ z : HigherDimLFPP.Osc.box x₀ R₂, |X z ω - H z ω| := by
        change |X z ω - H z ω| ≤ _ at hzle
        change |X w ω - H w ω| ≤ _ at hwle
        nlinarith
      linarith
  have hfinal : C₁ * Real.exp (-c₁ * (t : ℝ) ^ 2 / Real.log (t + 2)) +
      2 * Real.exp (-(δ * t / 8) ^ 2 / (2 * V₁)) ≤
      (C₁ + 2) * Real.exp (-c * (t : ℝ) ^ 2 / Real.log (t + 2)) := by
    have hlogt : Real.log 2 ≤ Real.log (t + 2) := Real.log_le_log (by norm_num) (by linarith)
    have hlogt0 : 0 < Real.log (t + 2) := hlog2.trans_le hlogt
    have e1 : Real.exp (-c₁ * (t : ℝ) ^ 2 / Real.log (t + 2)) ≤
        Real.exp (-c * (t : ℝ) ^ 2 / Real.log (t + 2)) := by
      apply Real.exp_le_exp.mpr
      have : c ≤ c₁ := min_le_left _ _
      rw [neg_mul, neg_mul, neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right this (sq_nonneg _))
        hlogt0.le
    have e2 : Real.exp (-(δ * t / 8) ^ 2 / (2 * V₁)) ≤
        Real.exp (-c * (t : ℝ) ^ 2 / Real.log (t + 2)) := by
      apply Real.exp_le_exp.mpr
      have hcle : c ≤ δ ^ 2 * Real.log 2 / (128 * V₁) := min_le_right _ _
      have hct : c * (t : ℝ) ^ 2 / Real.log (t + 2) ≤ δ ^ 2 * (t : ℝ) ^ 2 / (128 * V₁) := by
        rw [div_le_iff₀ hlogt0]
        calc c * (t : ℝ) ^ 2 ≤ δ ^ 2 * Real.log 2 / (128 * V₁) * (t : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right hcle (sq_nonneg _)
          _ = δ ^ 2 * (t : ℝ) ^ 2 / (128 * V₁) * Real.log 2 := by ring
          _ ≤ δ ^ 2 * (t : ℝ) ^ 2 / (128 * V₁) * Real.log (t + 2) :=
              mul_le_mul_of_nonneg_left hlogt (by positivity)
      have heq : -(δ * t / 8) ^ 2 / (2 * V₁) = -(δ ^ 2 * (t : ℝ) ^ 2 / (128 * V₁)) := by
        field_simp; ring
      rw [heq, neg_mul, neg_div]
      linarith
    nlinarith [Real.exp_pos (-c * (t : ℝ) ^ 2 / Real.log (t + 2))]
  calc _ ≤ P ({ω | ∃ x ∈ HigherDimLFPP.Osc.box x₀ S, ∃ z ∈ HigherDimLFPP.Osc.box x r,
          ∃ w ∈ HigherDimLFPP.Osc.box x r, δ / 2 * t < |H z ω - H w ω|} ∪
        {ω | C₀ * Real.sqrt (Real.log (1 / a) + 1) + δ * t / 8 <
          ⨆ z : HigherDimLFPP.Osc.box x₀ R₂, |X z ω - H z ω|}) := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (C₁ * Real.exp (-c₁ * (t : ℝ) ^ 2 / Real.log (t + 2))) +
        ENNReal.ofReal (2 * Real.exp (-(δ * t / 8) ^ 2 / (2 * V₁))) := add_le_add hHev hD
    _ = ENNReal.ofReal (C₁ * Real.exp (-c₁ * (t : ℝ) ^ 2 / Real.log (t + 2)) +
        2 * Real.exp (-(δ * t / 8) ^ 2 / (2 * V₁))) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hfinal

end PositiveQMetric

#print axioms PositiveQMetric.stationary_field_polynomial_oscillation_tail
