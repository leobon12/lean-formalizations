import AlmostSureLFPP.ExqNoise

/-!
# The exponent in the plane, part 6: the exponent of the shell crossing for the white-noise field

`noise_cross`: from (4.1), (4.2) of Ding–Gwynne (`dg20Interfaces_proved`), the crossing for `φ_{0,n}` between the images of `C_a` and `∂C_b` is between `2^{-(1-ψq+η)n}` and `2^{-(1-ψq-η)n}`, up to a small probability, uniformly in the realization of the white noise.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open LQGMetric.DDDF (crossLenIn phiMN lambdaN)
open LQGMetric.WhiteNoise (IsWhiteNoise WNSpace)
open SupercriticalLQGUniqueness SupercriticalLQGUniqueness.Exponent
open scoped ENNReal

namespace AlmostSureLFPP.Exq

/-- The constant `T` of (4.1): both tails are small. -/
theorem exists_T {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) {ζ : ℝ} (hζ : 0 < ζ) : ∃ T : ℝ, 3 < T ∧ c₀ * Real.exp (-c₁ * Real.log T ^ 2) ≤ ζ ∧
    c₀ * Real.exp (-c₁ * Real.log T ^ 2 / Real.log (Real.log T)) ≤ ζ := by
  have hlim : Tendsto (fun y : ℝ => c₀ * Real.exp (-(c₁ * y))) atTop (𝓝 (c₀ * 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc₁)).const_mul _
  rw [mul_zero] at hlim
  obtain ⟨y, hy, hy1⟩ := ((hlim.eventually (gt_mem_nhds hζ)).and (eventually_ge_atTop 3)).exists
  have hl : 0 < Real.log y := Real.log_pos (by linarith)
  have hly : Real.log y ≤ y := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  refine ⟨Real.exp y, by have := Real.add_one_le_exp y; linarith, ?_, ?_⟩ <;> rw [Real.log_exp]
  · refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hc₀.le) hy.le
    nlinarith [mul_nonneg hc₁.le (by nlinarith : 0 ≤ y ^ 2 - y)]
  · refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hc₀.le) hy.le
    rw [neg_mul, neg_div, neg_le_neg_iff, le_div_iff₀ hl]
    nlinarith [mul_nonneg hc₁.le (mul_nonneg (by linarith : 0 ≤ y) (sub_nonneg.2 hly))]

/-- A constant is absorbed by a power. -/
theorem eventually_const_le {K η : ℝ} (hη : 0 < η) : ∀ᶠ n : ℕ in atTop, K ≤ (2 : ℝ) ^ (η * n) := by
  have h1 : Tendsto (fun n : ℕ => ((2 : ℝ) ^ η) ^ n) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_rpow one_lt_two hη)
  filter_upwards [h1.eventually_ge_atTop K] with n hn
  rwa [Real.rpow_mul two_pos.le, Real.rpow_natCast]

/-- (4.1) for the images of `C_a` and `∂C_b`. -/
theorem perc_shell {ψ : ℝ} (hψ : ψ ∈ Ioi (0 : ℝ)) {a b : ℝ} (ha : 0 < a) (hab : a < b) (c : ℂ) {s : ℝ} (hs : 0 < s) :
    ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : WNSpace → Ω → ℝ), IsWhiteNoise P W → ∀ n : ℕ, ∀ T : ℝ, 3 < T →
      P {ω | crossLenIn ψ (fun z => phiMN W P 0 n z ω) (aff c s '' obox 0 (2 * b)) (aff c s '' cbox 0 a) (aff c s '' lsph 0 b) < ENNReal.ofReal (T⁻¹ * lambdaN ψ W P n)} ≤ ENNReal.ofReal (c₀ * Real.exp (-c₁ * Real.log T ^ 2)) ∧
      P {ω | ENNReal.ofReal (T * lambdaN ψ W P n) < crossLenIn ψ (fun z => phiMN W P 0 n z ω) (aff c s '' obox 0 (2 * b)) (aff c s '' cbox 0 a) (aff c s '' lsph 0 b)} ≤ ENNReal.ofReal (c₀ * Real.exp (-c₁ * Real.log T ^ 2 / Real.log (Real.log T))) := by
  have hb : 0 < b := ha.trans hab
  have hbb : b < 2 * b := by linarith
  have hC := continuous_aff c s
  have hi : Function.Injective (aff c s) := (affHomeo c hs).injective
  have hperc : B2.Iface.DG20PercEstimate' := B2.Final.dg20Interfaces_proved.2.1
  exact hperc ⟨ψ, hψ⟩ (win c hs (2 * b)) (aff c s '' cbox 0 a) (aff c s '' lsph 0 b)
    ((isCompact_cbox _ _).image hC) ((isCompact_lsph _ _).image hC) ((isConnected_cbox ha).image _ hC.continuousOn) ((isConnected_lsph hb).image _ hC.continuousOn)
    ((nontrivial_cbox ha).image hi) ((nontrivial_lsph hb).image hi) (image_mono (cbox_subset_obox (hab.trans hbb))) (image_mono (sdiff_subset.trans (cbox_subset_obox hbb)))
    ((disjoint_image_iff hi).2 (disjoint_cbox_lsph hab)) ((isConnected_obox (by linarith)).image _ hC.continuousOn)

/-- (4.2): the median of the crossing of the square for `φ_{0,n}` against the exponent. -/
theorem lambdaN_bounds {ψ q : ℝ} (hψ : ψ ∈ Ioi (0 : ℝ)) (hq : IsLFPPExponent ⟨ψ, hψ⟩ q) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : WNSpace → Ω → ℝ), IsWhiteNoise P W → ∀ n : ℕ,
      C⁻¹ * (2 : ℝ) ^ (-(1 - ψ * q + η) * n) * lambdaN ψ W P 0 ≤ lambdaN ψ W P n ∧ lambdaN ψ W P n ≤ C * (2 : ℝ) ^ (-(1 - ψ * q - η) * n) * lambdaN ψ W P 0 := by
  have hrel : B2.Iface.DG20ExponentRelation := B2.Final.dg20Interfaces_proved.2.2.2.1
  obtain ⟨C, hC0, HC⟩ := hrel ⟨ψ, hψ⟩ q hq η hη
  refine ⟨C, hC0, fun P _ W hW n => ?_⟩
  have := HC P W hW n n le_rfl
  rwa [Nat.sub_self] at this

/-- `λ₀` does not depend on the realization of the noise. -/
theorem exists_lambda_zero (ψ : ℝ) : ∃ l : ℝ, 0 < l ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WNSpace → Ω → ℝ), IsWhiteNoise P W → lambdaN ψ W P 0 = l := by
  rcases Classical.em (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (W : WNSpace → Ω → ℝ), IsWhiteNoise P W) with ⟨Ω₀, m₀, P₀, W₀, hW₀⟩ | hex
  · exact ⟨lambdaN ψ W₀ P₀ 0, AnnularRecursion.lambdaN_pos' hW₀ ψ 0, fun P W hW => Median.lambdaN_eq_of_whiteNoise hW hW₀ ψ 0⟩
  · exact ⟨1, one_pos, fun {Ω} _ P W hW => absurd ⟨Ω, _, P, W, hW⟩ hex⟩

theorem arith_low {T C l Λ x y z : ℝ} (hT : 0 < T) (hC : 0 < C) (hl : 0 < l) (hx : 0 < x) (e : x * y = z) (hK : T * C / l ≤ y) (h : C⁻¹ * z * l ≤ Λ) : x ≤ T⁻¹ * Λ := by
  rw [div_le_iff₀ hl] at hK
  rw [← div_eq_inv_mul, le_div_iff₀ hT]
  refine le_trans ?_ h
  rw [← e, mul_assoc, ← div_eq_inv_mul, le_div_iff₀ hC]
  nlinarith [mul_le_mul_of_nonneg_left hK hx.le]

theorem arith_up {T C l Λ x y z : ℝ} (hT : 0 < T) (hz : 0 < z) (e : z * y = x) (hK : T * C * l ≤ y) (h : Λ ≤ C * z * l) : T * Λ ≤ x := by
  rw [← e]
  nlinarith [mul_le_mul_of_nonneg_left hK hz.le, mul_le_mul_of_nonneg_left h hT.le]

theorem noise_cross {ψ q : ℝ} (hψ : ψ ∈ Ioi (0 : ℝ)) (hq : IsLFPPExponent ⟨ψ, hψ⟩ q) {a b : ℝ} (ha : 0 < a) (hab : a < b) (c : ℂ) {s : ℝ} (hs : 0 < s) {η ζ : ℝ} (hη : 0 < η) (hζ : 0 < ζ) :
    ∀ᶠ n : ℕ in atTop, ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : WNSpace → Ω → ℝ), IsWhiteNoise P W →
      P {ω | crossLenIn ψ (fun z => phiMN W P 0 n z ω) (aff c s '' obox 0 (2 * b)) (aff c s '' cbox 0 a) (aff c s '' lsph 0 b) < ENNReal.ofReal ((2 : ℝ) ^ (-(1 - ψ * q + η) * n))} ≤ ENNReal.ofReal ζ ∧
      P {ω | ENNReal.ofReal ((2 : ℝ) ^ (-(1 - ψ * q - η) * n)) < crossLenIn ψ (fun z => phiMN W P 0 n z ω) (aff c s '' obox 0 (2 * b)) (aff c s '' cbox 0 a) (aff c s '' lsph 0 b)} ≤ ENNReal.ofReal ζ := by
  obtain ⟨c₀, c₁, hc₀, hc₁, H⟩ := perc_shell hψ ha hab c hs
  obtain ⟨T, hT, hT1, hT2⟩ := exists_T hc₀ hc₁ hζ
  have hT0 : 0 < T := by linarith
  obtain ⟨C, hC0, HC⟩ := lambdaN_bounds hψ hq (half_pos hη)
  obtain ⟨l, hl0, hl⟩ := exists_lambda_zero ψ
  have E1 := eventually_const_le (K := T * C / l) (half_pos hη)
  have E2 := eventually_const_le (K := T * C * l) (half_pos hη)
  refine (E1.and E2).mono fun n hn => ?_
  intro Ω _ P _ W hW
  have h12 := HC P W hW n
  rw [hl P W hW] at h12
  have e1 : (2 : ℝ) ^ (-(1 - ψ * q + η) * n) * 2 ^ (η / 2 * n) = 2 ^ (-(1 - ψ * q + η / 2) * n) := by rw [← Real.rpow_add two_pos]; congr 1; ring
  have e2 : (2 : ℝ) ^ (-(1 - ψ * q - η / 2) * n) * 2 ^ (η / 2 * n) = 2 ^ (-(1 - ψ * q - η) * n) := by rw [← Real.rpow_add two_pos]; congr 1; ring
  have a1 := arith_low hT0 hC0 hl0 (Real.rpow_pos_of_pos two_pos _) e1 hn.1 h12.1
  have a2 := arith_up hT0 (Real.rpow_pos_of_pos two_pos _) e2 hn.2 h12.2
  have g := H P W hW n T hT
  refine ⟨le_trans (measure_mono fun ω hω => ?_) (g.1.trans (ENNReal.ofReal_le_ofReal hT1)), le_trans (measure_mono fun ω hω => ?_) (g.2.trans (ENNReal.ofReal_le_ofReal hT2))⟩
  · exact lt_of_lt_of_le hω (ENNReal.ofReal_le_ofReal a1)
  · exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal a2) hω

end AlmostSureLFPP.Exq
