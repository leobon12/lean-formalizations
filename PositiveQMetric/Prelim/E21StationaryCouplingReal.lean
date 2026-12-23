import PositiveQMetric.Prelim.E21Regularization
import PositiveQMetric.Prelim.E21StationaryIncrement
import PositiveQMetric.Prelim.E21StationaryComparison
import PositiveQMetric.Field.Fine
import PositiveQMetric.Field.Stationary

/-! Lemma 2.6, equation (2.15), at real cutoffs: on a bounded set, the
stationary convolution field at depth `t+u`, `0 ≤ u ≤ 1`, and any sharp field at
depth `t` differ by `O_P(sqrt(t+1))`, uniformly in real `t ≥ 0`, `u`, and the version.
This is the printed form "`sup|H_t − X_t| = O_P(√(t+1))`; replacing `t` by `t+v`,
`v` in a bounded interval, has the same bound". The integer form consumed by §4 is
`stationary_sharp_coupling`.

The two convolution-kernel estimates used are proved: squared increments
(`convolutionVector_sub_norm_sq_le`) and a bounded squared norm of the difference
between the convolution integrand at depth `n+u` and the sharp integrand at
depth `n` (`convolutionVector_sub_bandVec_norm_sq_le`). The conclusion is
stated for a single sharp version at each real depth. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace PositiveQMetric

/-- (2.15) at real cutoffs, with the bounded cutoff shift `u ∈ [0,1]`. -/
theorem stationary_sharp_coupling_real
    {d : ℕ} [NeZero d] (K : NoiseKernel d) (ρ : Mollifier d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) {Hfine : Ω → Distribution d}
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Hfine) :
    ∀ V : Set (Space d), Bornology.IsBounded V → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℝ≥0, ∀ Hs : Space d → Ω → ℝ, IsSharpVersion P W K n Hs →
        ∀ u : ℝ≥0, u ≤ 1 →
        P {ω | ∃ z ∈ V, C * Real.sqrt ((n : ℝ) + 1) <
          |stationaryField ρ (n + u) (Hfine ω) z - Hs z ω|} ≤
            ENNReal.ofReal ε := by
  intro V hV ε hε
  obtain ⟨L, hL, hinc0⟩ := convolutionVector_sub_norm_sq_le K ρ
  have hinc : ∀ (t : ℝ≥0) (z w : Space d),
      ‖convolutionVector K ⟨1, zero_lt_one⟩ ρ (dyadicScale t) z -
          convolutionVector K ⟨1, zero_lt_one⟩ ρ (dyadicScale t) w‖ ^ 2 ≤
        L * ‖z - w‖ ^ 2 / (dyadicScale t).1 ^ 2 := fun t =>
    hinc0 (dyadicScale t) (dyadicScale_le_one t)
  obtain ⟨V₁, hV₁, hdiff0⟩ := convolutionVector_sub_bandVec_norm_sq_le K ρ
  have hdiff : ∀ (n : ℝ≥0) (u : ℝ≥0), u ≤ 1 → ∀ z : Space d,
      ‖convolutionVector K ⟨1, zero_lt_one⟩ ρ (dyadicScale ((n : ℝ≥0) + u)) z -
          HigherDimLFPP.bandVec K.1 (dyadicScale (n : ℝ≥0)).1 1 z‖ ^ 2 ≤ V₁ := by
    intro n u hu z
    refine hdiff0 _ _ (dyadicScale_le_one _) ?_ ?_ z
    · -- `2^(-(n+u)) ≤ 2^(-n)`
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      linarith [NNReal.coe_nonneg u]
    · -- `2^(-n) ≤ 2 · 2^(-(n+u))`
      have hsplit : (dyadicScale ((n : ℝ≥0) + u)).1 =
          (dyadicScale (n : ℝ≥0)).1 * (2 : ℝ) ^ (-(u : ℝ)) := by
        simp only [dyadicScale]
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
        push_cast
        ring
      have hu' : (2 : ℝ) ^ (-(1 : ℝ)) ≤ (2 : ℝ) ^ (-(u : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
          have : (u : ℝ) ≤ 1 := by exact_mod_cast hu
          linarith)
      rw [Real.rpow_neg_one] at hu'
      rw [hsplit]
      have ha := (dyadicScale (n : ℝ≥0)).2
      nlinarith
  obtain ⟨r, hr⟩ := hV.subset_closedBall (0 : Space d)
  let R := max r 0
  have hR : 0 ≤ R := le_max_right _ _
  have hVbox : V ⊆ HigherDimLFPP.Osc.box 0 R := by
    intro z hz i
    have h1 := hr hz
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    have h2 := PiLp.norm_apply_le z i
    rw [Real.norm_eq_abs] at h2
    simp only [PiLp.zero_apply, sub_zero]
    exact h2.trans (h1.trans (le_max_left _ _))
  obtain ⟨L₀, hL₀, hband⟩ := HigherDimLFPP.exists_norm_bandVec_sub_sq_le K.2
  let L' := 8 * L + 2 * L₀ + 1
  have hL' : 0 < L' := by dsimp [L']; positivity
  obtain ⟨C₀, hC₀, hcmp⟩ := gaussian_regularization_comparison (d := d) hL' hV₁ hR
  let s₀ := Real.sqrt (2 * V₁ * max (Real.log (2 / ε)) 0)
  have hs₀ : 0 ≤ s₀ := Real.sqrt_nonneg _
  let C := C₀ + s₀ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun n Hs hHs u hu => ?_⟩
  have := hW.isProbabilityMeasure
  let a := (dyadicScale (n : ℝ≥0)).1
  have ha : 0 < a := (dyadicScale (n : ℝ≥0)).2
  have ha1 : a ≤ 1 := dyadicScale_le_one _
  let a' := (dyadicScale ((n : ℝ≥0) + u)).1
  have ha'0 : 0 < a' := (dyadicScale ((n : ℝ≥0) + u)).2
  have ha' : a / 2 ≤ a' := by
    have hsplit : a' = a * (2 : ℝ) ^ (-(u : ℝ)) := by
      dsimp [a', a, dyadicScale]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      push_cast
      ring
    have hu' : (2 : ℝ) ^ (-(1 : ℝ)) ≤ (2 : ℝ) ^ (-(u : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        have : (u : ℝ) ≤ 1 := by exact_mod_cast hu
        linarith)
    rw [Real.rpow_neg_one] at hu'
    rw [hsplit]
    nlinarith
  let cv := convolutionVector K ⟨1, zero_lt_one⟩ ρ (dyadicScale ((n : ℝ≥0) + u))
  let b := HigherDimLFPP.bandVec K.1 a 1
  let v : Space d → WhiteNoiseIndex d := fun z => cv z - b z
  have hvV : ∀ z, ‖v z‖ ^ 2 ≤ V₁ := fun z => hdiff n u hu z
  have hvL : ∀ z w, ‖v z - v w‖ ^ 2 ≤ L' * ‖z - w‖ ^ 2 / a ^ 2 := by
    intro z w
    have hsq : ∀ x y : WhiteNoiseIndex d, ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
      intro x y
      nlinarith [norm_sub_le x y, norm_nonneg (x - y), sq_nonneg (‖x‖ - ‖y‖),
        norm_nonneg x, norm_nonneg y]
    have hid : v z - v w = (cv z - cv w) - (b z - b w) := by
      dsimp [v]; abel
    have h1 : ‖cv z - cv w‖ ^ 2 ≤ 4 * L * ‖z - w‖ ^ 2 / a ^ 2 := by
      refine (hinc _ z w).trans ?_
      have hden : a ^ 2 / 4 ≤ a' ^ 2 := by nlinarith
      have hnum : 0 ≤ L * ‖z - w‖ ^ 2 := by positivity
      calc L * ‖z - w‖ ^ 2 / a' ^ 2 ≤ L * ‖z - w‖ ^ 2 / (a ^ 2 / 4) :=
            div_le_div_of_nonneg_left hnum (by positivity) hden
        _ = 4 * L * ‖z - w‖ ^ 2 / a ^ 2 := by field_simp
    have h2 : ‖b z - b w‖ ^ 2 ≤ L₀ * ‖z - w‖ ^ 2 / a ^ 2 := hband a ha 1 z w
    rw [hid]
    refine (hsq _ _).trans ?_
    have hfin : 2 * (4 * L * ‖z - w‖ ^ 2 / a ^ 2) + 2 * (L₀ * ‖z - w‖ ^ 2 / a ^ 2) ≤
        L' * ‖z - w‖ ^ 2 / a ^ 2 := by
      have hq : 0 ≤ ‖z - w‖ ^ 2 / a ^ 2 := by positivity
      have e1 : 2 * (4 * L * ‖z - w‖ ^ 2 / a ^ 2) + 2 * (L₀ * ‖z - w‖ ^ 2 / a ^ 2) =
          (8 * L + 2 * L₀) * (‖z - w‖ ^ 2 / a ^ 2) := by ring
      have e2 : L' * ‖z - w‖ ^ 2 / a ^ 2 = L' * (‖z - w‖ ^ 2 / a ^ 2) := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_right (by dsimp [L']; linarith) hq
    linarith
  let F : Space d → Ω → ℝ := fun z ω => stationaryField ρ ((n : ℝ≥0) + u) (Hfine ω) z
  have hFc : ∀ ω, Continuous fun z => F z ω := fun ω =>
    continuous_stationaryField ρ _ (Hfine ω)
  have hFm : ∀ z, Measurable (F z) := fun z =>
    (measurable_stationaryField ρ _).comp (hF.measurable.prodMk measurable_const)
  have hp : ∀ φ : Test d, (fun ω => Hfine ω φ) =ᵐ[P] W (KernelBand.wnsFine K 1 φ) := by
    intro φ
    have h := hF.ae_pairing φ
    rwa [fineVector_eq_wnsFine] at h
  have hrepr : ∀ z, (fun ω => F z ω - Hs z ω) =ᵐ[P] W (v z) := by
    intro z
    have hFz := stationaryField_ae_eq_integral K ρ ((n : ℝ≥0) + u) hp z
    have hGz := hHs.ae_eq z
    filter_upwards [hFz, hGz, hW.sub_ae (cv z) (b z)] with ω h1 h2 h3
    show stationaryField ρ ((n : ℝ≥0) + u) (Hfine ω) z - Hs z ω = W (cv z - b z) ω
    rw [h3, h1, h2]
    rfl
  have htail := hcmp hW ha ha1 v hvV hvL F (Hs) hFc hHs.continuous hFm hHs.measurable
    hrepr 0 hs₀
  have hprob : 2 * Real.exp (-s₀ ^ 2 / (2 * V₁)) ≤ ε := by
    have hs2 : s₀ ^ 2 = 2 * V₁ * max (Real.log (2 / ε)) 0 :=
      Real.sq_sqrt (by positivity)
    have he : -s₀ ^ 2 / (2 * V₁) = -max (Real.log (2 / ε)) 0 := by
      rw [hs2]; field_simp
    rw [he]
    calc 2 * Real.exp (-max (Real.log (2 / ε)) 0) ≤ 2 * Real.exp (-Real.log (2 / ε)) := by
          gcongr
          exact le_max_left _ _
      _ = ε := by
          rw [Real.exp_neg, Real.exp_log (by positivity)]
          field_simp
  have hbdd : ∀ ω, BddAbove (range fun z : HigherDimLFPP.Osc.box (0 : Space d) R =>
      |F z ω - Hs z ω|) := by
    intro ω
    have : CompactSpace (HigherDimLFPP.Osc.box (0 : Space d) R) :=
      isCompact_iff_compactSpace.mp (HigherDimLFPP.Osc.isCompact_box 0 R)
    exact (isCompact_range ((((hFc ω).sub (hHs.continuous ω))).comp
      continuous_subtype_val).abs).bddAbove
  have hlog : Real.sqrt (Real.log (1 / a) + 1) ≤ Real.sqrt ((n : ℝ) + 1) := by
    apply Real.sqrt_le_sqrt
    have h := log_inv_dyadicScale (n : ℝ≥0)
    have h2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    have hn : (0 : ℝ) ≤ n := NNReal.coe_nonneg n
    dsimp [a]
    rw [h]
    push_cast
    nlinarith
  have hs1 : 1 ≤ Real.sqrt ((n : ℝ) + 1) := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ n + 1 by linarith [NNReal.coe_nonneg n])
  have hsub : {ω | ∃ z ∈ V, C * Real.sqrt ((n : ℝ) + 1) <
      |stationaryField ρ ((n : ℝ≥0) + u) (Hfine ω) z - Hs z ω|} ⊆
      {ω | C₀ * Real.sqrt (Real.log (1 / a) + 1) + s₀ <
        ⨆ z : HigherDimLFPP.Osc.box (0 : Space d) R, |F z ω - Hs z ω|} := by
    rintro ω ⟨z, hz, hlt⟩
    have hz' : |F z ω - Hs z ω| ≤
        ⨆ z : HigherDimLFPP.Osc.box (0 : Space d) R, |F z ω - Hs z ω| :=
      le_ciSup (f := fun z : HigherDimLFPP.Osc.box (0 : Space d) R =>
        |F z ω - Hs z ω|) (hbdd ω) ⟨z, hVbox hz⟩
    have hmain : C₀ * Real.sqrt (Real.log (1 / a) + 1) + s₀ ≤
        C * Real.sqrt ((n : ℝ) + 1) := by
      have h1 := mul_le_mul_of_nonneg_left hlog hC₀.le
      have h2 : s₀ ≤ s₀ * Real.sqrt ((n : ℝ) + 1) := le_mul_of_one_le_right hs₀ hs1
      dsimp [C]
      nlinarith
    exact lt_of_le_of_lt hmain (lt_of_lt_of_le hlt hz')
  exact (measure_mono hsub).trans (htail.trans (ENNReal.ofReal_le_ofReal hprob))

end PositiveQMetric

#print axioms PositiveQMetric.stationary_sharp_coupling_real
