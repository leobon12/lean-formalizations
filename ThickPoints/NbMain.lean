import ThickPoints.SkelRT1
import ThickPoints.SkelRT5
import ThickPoints.LhPotential
import ThickPoints.StatementCheckKernel
import ThickPoints.StatementCheckBall

/-!
# Steps F7 and D18p: (2.2) and (2.3)

`incr K s t x y = E (H_{s,t}(x) - H_{s,t}(y))² = 2 ((t - s) log 2 - C_{s,t}(x,y))`. It is additive in the scales, at most `2 (t - s) log 2`, and at most `C (2^t |x-y|)^{2ν}`. The other bounds follow by splitting the scales at `|x - y|`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric
open HigherDimLFPP (bandVec)
open scoped RealInnerProductSpace

namespace ThickPoints.Nb

variable {d : ℕ} {K : Space d → ℝ}

theorem two_rpow_pos (s : ℝ) : (0 : ℝ) < 2 ^ s := Real.rpow_pos_of_pos two_pos s

theorem scales_le {s t : ℝ} (h : s ≤ t) : (2 : ℝ) ^ (-t) ≤ 2 ^ (-s) := Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg h)

theorem integrable_scales (hK : IsBandKernel K) (s t : ℝ) (x y : Space d) :
    IntegrableOn (fun u : ℝ => overlap K (u⁻¹ • (x - y)) / u) (Ioo ((2 : ℝ) ^ (-t)) ((2 : ℝ) ^ (-s))) :=
  ST.integrableOn_overlap hK (two_rpow_pos _) _ x y

theorem bandCov_nonneg (hK : IsBandKernel K) (s t : ℝ) (x y : Space d) : 0 ≤ bandCov K s t x y :=
  setIntegral_nonneg measurableSet_Ioo fun _ hu => (Lh.integrand_bounds hK _ ((two_rpow_pos _).trans hu.1)).1

/-- The covariance is additive in the scales. -/
theorem bandCov_add (hK : IsBandKernel K) {s r t : ℝ} (hsr : s ≤ r) (hrt : r ≤ t) (x y : Space d) : bandCov K s t x y = bandCov K s r x y + bandCov K r t x y := by
  have hi : ∀ p q : ℝ, p ≤ q → IntervalIntegrable (fun u : ℝ => overlap K (u⁻¹ • (x - y)) / u) volume ((2 : ℝ) ^ (-q)) ((2 : ℝ) ^ (-p)) := fun p q h =>
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (scales_le h)).2 (integrable_scales hK p q x y)
  have he : ∀ p q : ℝ, p ≤ q → bandCov K p q x y = ∫ u in ((2 : ℝ) ^ (-q))..((2 : ℝ) ^ (-p)), overlap K (u⁻¹ • (x - y)) / u := fun p q h => by
    rw [intervalIntegral.integral_of_le (scales_le h), integral_Ioc_eq_integral_Ioo]; rfl
  rw [he s t (hsr.trans hrt), he s r hsr, he r t hrt, add_comm]
  exact (intervalIntegral.integral_add_adjacent_intervals (hi r t hrt) (hi s r hsr)).symm

/-- `E (H_{s,t}(x) - H_{s,t}(y))²`, see `integral_sq_sub`. -/
def incr (K : Space d → ℝ) (s t : ℝ) (x y : Space d) : ℝ := 2 * ((t - s) * Real.log 2 - bandCov K s t x y)

theorem incr_add (hK : IsBandKernel K) {s r t : ℝ} (hsr : s ≤ r) (hrt : r ≤ t) (x y : Space d) : incr K s t x y = incr K s r x y + incr K r t x y := by
  unfold incr; rw [bandCov_add hK hsr hrt]; ring

theorem incr_le_length (hK : IsBandKernel K) (s t : ℝ) (x y : Space d) : incr K s t x y ≤ 2 * ((t - s) * Real.log 2) := by
  unfold incr; linarith [bandCov_nonneg hK s t x y]

/-- **The increments of a band, exactly**: `E (H_{s,t}(x) - H_{s,t}(y))² = 2 ((t - s) log 2 - C_{s,t}(x,y))`. -/
theorem integral_sq_sub (hK : IsBandKernel K) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) {s t : ℝ} (hst : s ≤ t)
    {H : Space d → Ω → ℝ} (hH : IsBand P W K s t H) (x y : Space d) : ∫ ω, (H x ω - H y ω) ^ 2 ∂P = incr K s t x y := by
  have ha := two_rpow_pos (-t)
  set f := bandVec K ((2 : ℝ) ^ (-t)) (2 ^ (-s)) x with hf
  set g := bandVec K ((2 : ℝ) ^ (-t)) (2 ^ (-s)) y with hg
  have hlaw := hW.hasLaw_sub f g
  have h1 : ∫ ω, (H x ω - H y ω) ^ 2 ∂P = ∫ ω, ((W f - W g) ω) ^ 2 ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hH.ae_eq x, hH.ae_eq y] with ω h1 h2
    rw [h1, h2]; rfl
  have h2 : ∫ ω, ((W f - W g) ω) ^ 2 ∂P = ∫ r, r ^ 2 ∂(gaussianReal 0 (‖f - g‖ ^ 2).toNNReal) := by
    rw [← hlaw.map_eq, integral_map hlaw.aemeasurable (by fun_prop)]; rfl
  have h3 : ∫ r, r ^ 2 ∂(gaussianReal 0 (‖f - g‖ ^ 2).toNNReal) = ‖f - g‖ ^ 2 := by
    have h := variance_id_gaussianReal (μ := 0) (v := (‖f - g‖ ^ 2).toNNReal)
    rw [variance_eq_integral measurable_id.aemeasurable] at h
    simpa [Real.coe_toNNReal _ (sq_nonneg ‖f - g‖)] using h
  have hself : ∀ z : Space d, ⟪bandVec K ((2 : ℝ) ^ (-t)) (2 ^ (-s)) z, bandVec K ((2 : ℝ) ^ (-t)) (2 ^ (-s)) z⟫ = (t - s) * Real.log 2 := fun z =>
    (ST.inner_bandVec hK ha _ z z).trans (ST.bandCov_self hK hst z)
  have hxy : ⟪f, g⟫ = bandCov K s t x y := ST.inner_bandVec hK ha _ x y
  rw [h1, h2, h3, norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hself, hself, hxy, incr]
  ring

/-- `E (H_{s,t}(x) - H_{s,t}(y))² ≤ C (2^t |x-y|)^{2ν}`, with a constant which does not depend on `s`. -/
theorem exists_incr_le (hK : IsBandKernel K) : ∃ ν C : ℝ, 0 < ν ∧ ν ≤ 1 ∧ 0 ≤ C ∧ ∀ (s t : ℝ) (x y : Space d), s ≤ t → incr K s t x y ≤ C * ((2 : ℝ) ^ t * ‖x - y‖) ^ (2 * ν) := by
  obtain ⟨ν, C, hν, hν1, hC⟩ := hK.modulus
  have h2ν : 0 < 2 * ν := by linarith
  refine ⟨ν, |C| / (2 * ν), hν, hν1, by positivity, fun s t x y hst => ?_⟩
  set v := x - y
  set a : ℝ := 2 ^ (-t) with hadef
  set b : ℝ := 2 ^ (-s)
  have ha : 0 < a := two_rpow_pos _
  have hab : a ≤ b := scales_le hst
  have hinv : IntegrableOn (fun u : ℝ => u⁻¹) (Ioo a b) := (Lh.integrableOn_inv ha).mono_set Ioo_subset_Icc_self
  have hov : IntegrableOn (fun u : ℝ => overlap K (u⁻¹ • v) / u) (Ioo a b) := integrable_scales hK s t x y
  have hcont : ContinuousOn (fun u : ℝ => u ^ (-(2 * ν) - 1)) (Icc a b) := fun u hu => (Real.continuousAt_rpow_const u _ (Or.inl (ha.trans_le hu.1).ne')).continuousWithinAt
  have hint : IntegrableOn (fun u : ℝ => |C| * ‖v‖ ^ (2 * ν) * u ^ (-(2 * ν) - 1)) (Ioo a b) := (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).const_mul _
  have hlen : ∫ u in Ioo a b, u⁻¹ = (t - s) * Real.log 2 := by
    rw [Lh.integral_inv_Ioo ha hab, Real.log_div (two_rpow_pos _).ne' ha.ne', Real.log_rpow two_pos, Real.log_rpow two_pos]; ring
  have hrep : incr K s t x y = ∫ u in Ioo a b, 2 * (u⁻¹ - overlap K (u⁻¹ • v) / u) := by
    rw [integral_const_mul, integral_sub hinv hov, hlen]; rfl
  have hpt : ∀ u ∈ Ioo a b, 2 * (u⁻¹ - overlap K (u⁻¹ • v) / u) ≤ |C| * ‖v‖ ^ (2 * ν) * u ^ (-(2 * ν) - 1) := by
    intro u hu
    have hu0 : 0 < u := ha.trans hu.1
    have h1 : 2 * (1 - overlap K (u⁻¹ • v)) ≤ |C| * ‖u⁻¹ • v‖ ^ (2 * ν) := by
      rw [ST.two_mul_one_sub_overlap hK]
      exact (hC _).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (le_min zero_le_one (by positivity))).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg C)))
    have h2 : ‖u⁻¹ • v‖ ^ (2 * ν) = ‖v‖ ^ (2 * ν) * u ^ (-(2 * ν)) := by
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hu0, Real.rpow_neg hu0.le, ← Real.inv_rpow hu0.le, ← Real.mul_rpow (norm_nonneg _) (by positivity), mul_comm]
    calc 2 * (u⁻¹ - overlap K (u⁻¹ • v) / u) = 2 * (1 - overlap K (u⁻¹ • v)) / u := by ring
      _ ≤ |C| * ‖u⁻¹ • v‖ ^ (2 * ν) / u := div_le_div_of_nonneg_right h1 hu0.le
      _ = _ := by rw [h2, Real.rpow_sub hu0, Real.rpow_one]; ring
  have hpow : ∫ u in Ioo a b, u ^ (-(2 * ν) - 1) ≤ a ^ (-(2 * ν)) / (2 * ν) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab, integral_rpow (Or.inr ⟨by linarith, by rw [uIcc_of_le hab]; exact fun h => absurd h.1 (not_le.2 ha)⟩)]
    rw [show -(2 * ν) - 1 + 1 = -(2 * ν) by ring, div_neg, ← neg_div]
    have : 0 ≤ b ^ (-(2 * ν)) := Real.rpow_nonneg (two_rpow_pos _).le _
    exact div_le_div_of_nonneg_right (by linarith) h2ν.le
  have hcancel : ‖v‖ ^ (2 * ν) * a ^ (-(2 * ν)) = ((2 : ℝ) ^ t * ‖v‖) ^ (2 * ν) := by
    rw [Real.rpow_neg ha.le, ← Real.inv_rpow ha.le, hadef, ← Real.rpow_neg two_pos.le, neg_neg, ← Real.mul_rpow (norm_nonneg _) (two_rpow_pos _).le, mul_comm]
  calc incr K s t x y ≤ ∫ u in Ioo a b, |C| * ‖v‖ ^ (2 * ν) * u ^ (-(2 * ν) - 1) := by
        rw [hrep]; exact setIntegral_mono_on ((hinv.sub hov).const_mul 2) hint measurableSet_Ioo hpt
    _ = |C| * ‖v‖ ^ (2 * ν) * ∫ u in Ioo a b, u ^ (-(2 * ν) - 1) := integral_const_mul _ _
    _ ≤ |C| * ‖v‖ ^ (2 * ν) * (a ^ (-(2 * ν)) / (2 * ν)) := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = |C| / (2 * ν) * (‖v‖ ^ (2 * ν) * a ^ (-(2 * ν))) := by ring
    _ = _ := by rw [hcancel]

/-- A positive length is `2^{-r}`. -/
theorem exists_scale {δ : ℝ} (hδ : 0 < δ) : ∃ r : ℝ, (2 : ℝ) ^ (-r) = δ ∧ r * Real.log 2 = -Real.log δ := by
  have hl : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have h : -Real.log δ / Real.log 2 * Real.log 2 = -Real.log δ := div_mul_cancel₀ _ hl
  refine ⟨-Real.log δ / Real.log 2, ?_, h⟩
  rw [Real.rpow_def_of_pos two_pos, mul_neg, mul_comm, h, neg_neg, Real.exp_log hδ]

theorem scale_le_iff {r t : ℝ} : (2 : ℝ) ^ (-t) ≤ 2 ^ (-r) ↔ r ≤ t := by rw [Real.rpow_le_rpow_left_iff one_lt_two, neg_le_neg_iff]

/-- **(2.3), logarithmic form, for every real band**: both bounds hold with one constant, and the second one for all `s ≤ t`. -/
theorem incr_bounds (hK : IsBandKernel K) : ∃ ν C : ℝ, 0 < ν ∧ ν ≤ 1 ∧ 2 ≤ C ∧ ∀ (s t : ℝ) (x y : Space d), s ≤ t →
    incr K s t x y ≤ C * ((2 : ℝ) ^ t * ‖x - y‖) ^ (2 * ν) ∧ incr K s t x y ≤ C * (1 + max 0 (Real.log ((2 : ℝ) ^ t * ‖x - y‖))) := by
  obtain ⟨ν, C₀, hν, hν1, hC0, h⟩ := exists_incr_le hK
  have hle : ∀ (s t : ℝ) (x y : Space d), s ≤ t → incr K s t x y ≤ (C₀ + 2) * ((2 : ℝ) ^ t * ‖x - y‖) ^ (2 * ν) := fun s t x y hst =>
    (h s t x y hst).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (mul_nonneg (two_rpow_pos t).le (norm_nonneg _)) _))
  refine ⟨ν, C₀ + 2, hν, hν1, by linarith, fun s t x y hst => ⟨hle s t x y hst, ?_⟩⟩
  set δ := ‖x - y‖ with hδdef
  have hδ0 : 0 ≤ δ := norm_nonneg _
  set L := max 0 (Real.log ((2 : ℝ) ^ t * δ)) with hL
  have hL0 : 0 ≤ L := le_max_left _ _
  have hsmall : ∀ p q : ℝ, p ≤ q → (2 : ℝ) ^ q * δ ≤ 1 → incr K p q x y ≤ C₀ := fun p q hpq hq =>
    (h p q x y hpq).trans (mul_le_of_le_one_right hC0 (Real.rpow_le_one (mul_nonneg (two_rpow_pos q).le hδ0) hq (by linarith)))
  have hp : 0 ≤ C₀ * L := mul_nonneg hC0 hL0
  rcases le_or_gt ((2 : ℝ) ^ t * δ) 1 with h1 | h1
  · linarith [hsmall s t hst h1]
  · have hδ : 0 < δ := by
      rcases hδ0.eq_or_lt with h2 | h2
      · rw [← h2, mul_zero] at h1; linarith
      · exact h2
    obtain ⟨r, hr, hrl⟩ := exists_scale hδ
    have hlog : t * Real.log 2 - r * Real.log 2 ≤ L := by
      refine le_trans (le_of_eq ?_) (le_max_right _ _)
      rw [Real.log_mul (two_rpow_pos t).ne' hδ.ne', Real.log_rpow two_pos, hrl]; ring
    have hrt : r ≤ t := by
      refine scale_le_iff.1 ?_
      rw [hr, Real.rpow_neg two_pos.le, inv_le_iff_one_le_mul₀ (two_rpow_pos t), mul_comm]; exact h1.le
    have hr1 : (2 : ℝ) ^ r * δ ≤ 1 := by rw [← hr, ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
    rcases le_total s r with hsr | hrs
    · rw [incr_add hK hsr hrt]
      have h2 := hsmall s r hsr hr1
      have h3 := incr_le_length hK r t x y
      linarith
    · have h3 := incr_le_length hK s t x y
      have h4 := mul_le_mul_of_nonneg_right hrs (Real.log_pos one_lt_two).le
      linarith

/-- **(2.2)**: the covariance is the truncated logarithm up to a constant. -/
theorem abs_bandCov_sub_log_le (hK : IsBandKernel K) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (x y : Space d), |bandCov K 0 n x y - max 0 (Real.log (1 / max ‖x - y‖ ((2 : ℝ)⁻¹ ^ n)))| ≤ C := by
  obtain ⟨ν, C, hν, -, hC, h⟩ := exists_incr_le hK
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨C + Real.log 2, by positivity, fun n x y => ?_⟩
  have hrn : 0 < (2 : ℝ)⁻¹ ^ n := Lh.half_pow_pos n
  set m := max ‖x - y‖ ((2 : ℝ)⁻¹ ^ n) with hm
  have hm0 : 0 < m := hrn.trans_le (le_max_right _ _)
  have hup : bandCov K 0 n x y ≤ max 0 (Real.log (1 / m)) + Real.log 2 := by
    rcases le_or_gt ‖x - y‖ ((2 : ℝ)⁻¹ ^ n) with h1 | h1
    · have h2 : Real.log (1 / m) = bandTime n := by rw [hm, max_eq_right h1, one_div, ← inv_pow, inv_inv, Real.log_pow, bandTime]
      linarith [Lh.bandCov_le_bandTime hK n x y, le_max_right 0 (Real.log (1 / m))]
    · have h2 : m = ‖x - y‖ := max_eq_left h1.le
      rw [h2]
      exact Lh.bandCov_le_log hK n (sub_ne_zero.1 (norm_pos_iff.1 (hrn.trans h1)))
  have hlow : max 0 (Real.log (1 / m)) - C ≤ bandCov K 0 n x y := by
    have h0 := bandCov_nonneg hK 0 n x y
    rcases le_or_gt 1 m with h1 | h1
    · rw [max_eq_left (Real.log_nonpos (by positivity) ((div_le_one hm0).2 h1))]; linarith
    · obtain ⟨r, hr, hrl⟩ := exists_scale hm0
      have hr0 : 0 ≤ r := by
        have := Real.log_neg hm0 h1
        by_contra hneg
        nlinarith [not_le.1 hneg]
      have hrn' : r ≤ n := by
        refine scale_le_iff.1 ?_
        rw [hr, Lh.two_rpow_neg]; exact le_max_right _ _
      have h2 : max 0 (Real.log (1 / m)) = r * Real.log 2 := by
        rw [one_div, Real.log_inv, hrl]; exact max_eq_right (by linarith [Real.log_neg hm0 h1])
      have h3 : incr K 0 r x y ≤ C := (h 0 r x y hr0).trans (mul_le_of_le_one_right hC (Real.rpow_le_one (mul_nonneg (two_rpow_pos r).le (norm_nonneg _)) (by
        calc (2 : ℝ) ^ r * ‖x - y‖ ≤ 2 ^ r * m := mul_le_mul_of_nonneg_left (le_max_left _ _) (two_rpow_pos r).le
          _ = 1 := by rw [← hr, ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]) (by linarith)))
      have h4 := bandCov_add hK hr0 hrn' x y
      have h5 := bandCov_nonneg hK r n x y
      unfold incr at h3
      rw [h2]; linarith
  rw [abs_le]; constructor <;> linarith

/-- **F7 in every universe, and (2.3) for all real `s ≤ t`** (stronger than `RT1.StF7`). -/
theorem covariance_estimates (hK : IsBandKernel K) : ∃ ν C : ℝ, 0 < ν ∧ ν ≤ 1 ∧ 0 ≤ C ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ), IsWhiteNoise P W → ∀ (s t : ℝ) (H : Space d → Ω → ℝ), s ≤ t → IsBand P W K s t H →
      ∀ x y, ∫ ω, (H x ω - H y ω) ^ 2 ∂P ≤ C * ((2 : ℝ) ^ t * ‖x - y‖) ^ (2 * ν) ∧
        ∫ ω, (H x ω - H y ω) ^ 2 ∂P ≤ C * (1 + max 0 (Real.log ((2 : ℝ) ^ t * ‖x - y‖)))) ∧
    ∀ (n : ℕ) (x y : Space d), 0 ≤ bandCov K 0 n x y ∧ |bandCov K 0 n x y - max 0 (Real.log (1 / max ‖x - y‖ ((2 : ℝ)⁻¹ ^ n)))| ≤ C := by
  obtain ⟨ν, C₁, hν, hν1, hC1, h1⟩ := incr_bounds hK
  obtain ⟨C₂, hC2, h2⟩ := abs_bandCov_sub_log_le hK
  refine ⟨ν, C₁ + C₂, hν, hν1, by linarith, fun {Ω} _ P W hW s t H hst hH x y => ?_, fun n x y => ⟨bandCov_nonneg hK 0 n x y, (h2 n x y).trans (by linarith)⟩⟩
  rw [integral_sq_sub hK hW hst hH]
  obtain ⟨h3, h4⟩ := h1 s t x y hst
  exact ⟨h3.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (mul_nonneg (two_rpow_pos t).le (norm_nonneg _)) _)),
    h4.trans (mul_le_mul_of_nonneg_right (by linarith) (add_nonneg zero_le_one (le_max_left _ _)))⟩

/-- **F7.** -/
theorem main_F7 : RT1.StF7 := by
  intro d K hK
  obtain ⟨ν, C, hν, hν1, hC, h1, h2⟩ := covariance_estimates hK
  exact ⟨ν, C, hν, hν1, hC, fun P W hW s t H hst hH => ⟨fun x y => (h1 P W hW s t H hst hH x y).1, fun _ x y => (h1 P W hW s t H hst hH x y).2⟩, h2⟩

/-- **D18p.** (The hypothesis `1 ≤ d` is not used.) -/
theorem main_D18p : RT5.StD18p := by
  intro d _
  obtain ⟨C, -, h⟩ := abs_bandCov_sub_log_le (ST.isBandKernel_ballKernel (d := d))
  exact ⟨C, fun n x y => ⟨bandCov_nonneg ST.isBandKernel_ballKernel 0 n x y, by rw [one_div (2 : ℝ)]; exact h n x y⟩⟩

end ThickPoints.Nb
