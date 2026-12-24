import ChargeContinuity.CanHiChaosTilt
import LBMHigherDim.GMC.L1Phase.UnifMoment

/-!
# The bands of the noise are a log-correlated family

`isLogCorrFamily_band`: for a starting depth `k ≥ 0`, the fields `X_ε = -β H_{k, k + log₂(1/ε)}`, `0 < ε ≤ 1`, have covariance `β² log(1/max(ε,|x-y|)) + O(1)` on bounded sets. So the moment bounds of `LBMHigherDim` apply.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open PositiveQMetric NonposCharge NonposCharge.Proofs
open scoped ENNReal

namespace ChargeContinuity.CanHi

variable {d : ℕ}

theorem abs_log_sub_log_le {a x y : ℝ} (ha : 0 < a) (hy : 0 < y) (h1 : a * y ≤ x) (h2 : x ≤ y) : |Real.log x - Real.log y| ≤ -Real.log a := by
  have hx : 0 < x := (mul_pos ha hy).trans_le h1
  have h3 := Real.log_le_log (mul_pos ha hy) h1
  rw [Real.log_mul ha.ne' hy.ne'] at h3
  rw [abs_of_nonpos (sub_nonpos.2 (Real.log_le_log hx h2))]; linarith

/-- `∫_{aε}^a Γ(v/u) du/u = log(1/max(ε,|v|)) + O(1)`, for bounded `v`. -/
theorem covInt_log (K : NoiseKernel d) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ x y : Space d, ‖x - y‖ ≤ R → |covInt K (x - y) (a * ε) a - Real.log (1 / max ε ‖x - y‖)| ≤ C := by
  obtain ⟨L, hL0, hL⟩ := kernelCovariance_quadraticBound K
  obtain ⟨Rk, hRk⟩ := exists_isKernelRadius K
  have hlogR : 0 < Real.log (2 * Rk) := Real.log_pos (by linarith [hRk.1])
  have hla : 0 ≤ -Real.log a := neg_nonneg.2 (Real.log_nonpos ha.le ha1)
  have hlR : 0 ≤ Real.log (max R 1) := Real.log_nonneg (le_max_right _ _)
  refine ⟨L / 2 + Real.log (2 * Rk) + 2 * (-Real.log a) + Real.log (max R 1), by linarith, fun ε hε hε1 x y hxy => ?_⟩
  set v := x - y with hv
  have haε : 0 < a * ε := mul_pos ha hε
  have haε1 : a * ε ≤ a := mul_le_of_le_one_right ha.le hε1
  set M := max ε ‖v‖ with hM
  have hM0 : 0 < M := lt_max_of_lt_left hε
  rw [one_div, Real.log_inv, sub_neg_eq_add]
  -- the contribution of the scales in `(ρ, a)`, `ρ ≥ |v|`
  have key : ∀ ρ, 0 < ρ → ‖v‖ ≤ ρ → ρ ≤ a → |covInt K v ρ a - Real.log (a / ρ)| ≤ L / 2 := by
    intro ρ hρ h1 h2
    have h3 := covInt_le K v hρ h2
    rw [abs_of_nonpos (by linarith)]
    have h4 : L * ‖v‖ ^ 2 / ρ ^ 2 / 2 ≤ L / 2 := by
      refine div_le_div_of_nonneg_right ?_ two_pos.le
      rw [div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 2) hL0
    linarith [log_sub_covInt_le K hL0 (fun w => (hL w).2) x y hρ h2]
  rcases le_total ‖v‖ (a * ε) with h | h
  · have h1 := abs_le.1 (key _ haε h haε1)
    have h2 : M = ε := max_eq_left (h.trans (mul_le_of_le_one_left hε.le ha1))
    rw [show a / (a * ε) = ε⁻¹ by field_simp, Real.log_inv] at h1
    rw [h2, abs_le]; constructor <;> linarith
  have hv0 : 0 < ‖v‖ := haε.trans_le h
  have hbel := covInt_below_le hRk haε h
  rcases le_total ‖v‖ a with h' | h'
  · have h1 := abs_le.1 (key _ hv0 le_rfl h')
    have h3 := covInt_nonneg K v haε h
    have h4 := covInt_add K v haε h h'
    have h5 : |Real.log ‖v‖ - Real.log M| ≤ -Real.log a := abs_log_sub_log_le ha hM0
      ((mul_max_of_nonneg _ _ ha.le).le.trans (max_le h (mul_le_of_le_one_left hv0.le ha1))) (le_max_right _ _)
    rw [Real.log_div ha.ne' hv0.ne'] at h1
    have h6 := abs_le.1 h5
    rw [abs_le]; constructor <;> linarith
  · have h3 := covInt_nonneg K v haε haε1
    have h4 := covInt_add K v haε haε1 h'
    have h5 := covInt_nonneg K v ha h'
    have h6 : Real.log a ≤ Real.log M := Real.log_le_log ha (h'.trans (le_max_right _ _))
    have h7 : Real.log M ≤ Real.log (max R 1) := Real.log_le_log hM0 (max_le (hε1.trans (le_max_right _ _)) (hxy.trans (le_max_left _ _)))
    rw [abs_le]; constructor <;> linarith

variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- the depth of the resolution `ε` -/
def lev (k ε : ℝ) : ℝ := k + Real.logb 2 (1 / ε)

theorem le_lev (k : ℝ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : k ≤ lev k ε :=
  le_add_of_nonneg_right (Real.logb_nonneg one_lt_two (by rw [le_div_iff₀ hε]; linarith))

theorem two_rpow_lev (k : ℝ) {ε : ℝ} (hε : 0 < ε) : (2 : ℝ) ^ (-lev k ε) = (2 : ℝ) ^ (-k) * ε := by
  rw [lev, neg_add, Real.rpow_add two_pos, one_div, Real.logb_inv, neg_neg, Real.rpow_logb two_pos (by norm_num) hε]

theorem lev_two (k : ℝ) (n : ℕ) : lev k ((2 : ℝ)⁻¹ ^ n) = k + n := by
  rw [lev, one_div, inv_pow, inv_inv, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]

theorem measurable_band_uncurry (S : Setup K P) {s t : ℝ} (hst : s ≤ t) : Measurable fun p : Ω × Space d => S.H s t p.2 p.1 :=
  (measurable_uncurry_of_continuous_of_measurable (u := fun (x : Space d) (ω : Ω) => S.H s t x ω) (S.continuous_H hst) (S.measurable_H hst)).comp measurable_swap

omit [NeZero d] in
theorem continuous_covInt (K : NoiseKernel d) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : Continuous (Function.uncurry fun x y : Space d => covInt K (x - y) a b) := by
  have h : (Function.uncurry fun x y : Space d => covInt K (x - y) a b) = fun p : Space d × Space d => inner ℝ (HigherDimLFPP.bandVec K.1 a b p.1) (HigherDimLFPP.bandVec K.1 a b p.2) :=
    funext fun p => covInt_eq_inner K p.1 p.2 ha hab
  rw [h]
  exact ((HigherDimLFPP.Upper.continuous_bandVec K.2 ha b).comp continuous_fst).inner ((HigherDimLFPP.Upper.continuous_bandVec K.2 ha b).comp continuous_snd)

/-- one band as a centred Gaussian field -/
theorem isCGField_band (S : Setup K P) (β : ℝ) {s t : ℝ} (hst : s ≤ t) :
    LBMHigherDim.IsCGField P (fun ω x => -β * S.H s t x ω) fun x y => β ^ 2 * covInt K (x - y) ((2 : ℝ) ^ (-t)) ((2 : ℝ) ^ (-s)) where
  gaussian := ((S.whiteNoise.isGaussianProcess_comp fun x => -β • bandKer K s t x).congr fun x => by
    filter_upwards [S.whiteNoise.smul_ae (-β) (bandKer K s t x), (S.band_le hst).ae_eq x] with ω h1 h2
    rw [h1, h2])
  measurable := (measurable_band_uncurry S hst).const_mul (-β)
  centred x := by rw [integral_const_mul, (S.band_le hst).integral_eq_zero S.whiteNoise x, mul_zero]
  cov_eq x y := by
    rw [covariance_const_mul_left, covariance_const_mul_right, ← bandCov_eq_covInt S hst, Setup.bandCov]; ring

theorem isLogCorrFamily_band (S : Setup K P) (β : ℝ) {k : ℝ} (hk : 0 ≤ k) :
    LBMHigherDim.IsLogCorrFamily P (fun ε ω x => -β * S.H k (lev k ε) x ω) (fun ε x y => β ^ 2 * covInt K (x - y) ((2 : ℝ) ^ (-lev k ε)) ((2 : ℝ) ^ (-k))) (β ^ 2) where
  nonneg := sq_nonneg β
  field ε hε hε1 := isCGField_band S β (le_lev k hε hε1)
  cont ε hε hε1 := continuous_const.mul (continuous_covInt K (scale_pos _) (scale_le (le_lev k hε hε1)))
  logBound R := by
    obtain ⟨C, hC, h⟩ := covInt_log K (scale_pos (-k)) (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.2 hk)) (R + R)
    refine ⟨β ^ 2 * C, by positivity, fun ε hε hε1 x y hx hy => ?_⟩
    rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg β), two_rpow_lev k hε]
    exact mul_le_mul_of_nonneg_left (h ε hε hε1 x y ((norm_sub_le _ _).trans (add_le_add hx hy))) (sq_nonneg β)

end ChargeContinuity.CanHi
