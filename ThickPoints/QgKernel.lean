import ThickPoints.QgDefs

/-!
# Step M11: the kernel `K_d(x) = c_d (1 - |x|²)₊⁶`

* powers of the positive part: `contDiff_maxPow`, `hasDerivAt_maxPow`;
* `kern d`, `gradKer d i` (the derivative in the coordinate `i`), their bounds and Lipschitz constants;
* `isBandKernel_kern`: `K_d` is a kernel of Section 2 (for every `d`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set Metric
open PositiveQMetric

namespace ThickPoints.Qg

variable {d : ℕ}

/-! ### Powers of the positive part -/

theorem hasDerivAt_maxPow (n : ℕ) (x : ℝ) : HasDerivAt (fun r : ℝ => (max 0 r) ^ (n + 2)) ((n + 2) * (max 0 x) ^ (n + 1)) x := by
  rcases lt_trichotomy x 0 with h | h | h
  · have h1 : (fun r : ℝ => (max 0 r) ^ (n + 2)) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with r hr
      rw [max_eq_left (le_of_lt hr), zero_pow (by omega)]
    rw [max_eq_left h.le, zero_pow (by omega), mul_zero]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h1
  · subst h
    rw [max_self, zero_pow (by omega), mul_zero]
    have h1 : (fun r : ℝ => (max 0 r) ^ (n + 2)) =O[𝓝 0] fun r => r ^ 2 := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with r hr
      rw [mem_ball_zero_iff, Real.norm_eq_abs] at hr
      have h2 : max 0 r ≤ |r| := max_le (abs_nonneg _) (le_abs_self _)
      have h3 : 0 ≤ max 0 r := le_max_left _ _
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul, pow_add]
      calc (max 0 r) ^ n * (max 0 r) ^ 2 ≤ 1 * |r| ^ 2 := by
            gcongr; exact pow_le_one₀ h3 (h2.trans hr.le)
        _ = r ^ 2 := by rw [one_mul, sq_abs]
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, max_self, smul_zero, sub_zero, ne_eq, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, not_false_eq_true, zero_pow]
    refine h1.trans_isLittleO ?_
    simpa using Asymptotics.isLittleO_pow_id (𝕜 := ℝ) one_lt_two
  · have h1 : (fun r : ℝ => (max 0 r) ^ (n + 2)) =ᶠ[𝓝 x] fun r => r ^ (n + 2) := by
      filter_upwards [Ioi_mem_nhds h] with r hr
      rw [max_eq_right (le_of_lt hr)]
    rw [max_eq_right h.le]
    have h2 := hasDerivAt_pow (n + 2) x
    push_cast at h2
    exact h2.congr_of_eventuallyEq h1

theorem contDiff_maxPow (n : ℕ) : ContDiff ℝ n fun r : ℝ => (max 0 r) ^ (n + 1) := by
  induction n with
  | zero => exact contDiff_zero.2 ((continuous_const.max continuous_id).pow _)
  | succ n ih =>
    have hd : deriv (fun r : ℝ => (max 0 r) ^ (n + 1 + 1)) = fun x => ((n : ℝ) + 2) * (max 0 x) ^ (n + 1) := funext fun x => (hasDerivAt_maxPow n x).deriv
    push_cast
    refine contDiff_succ_iff_deriv.2 ⟨fun x => (hasDerivAt_maxPow n x).differentiableAt, fun h => ?_, ?_⟩
    · exact absurd h (by simp)
    · rw [hd]; exact contDiff_const.mul ih

/-! ### The kernel -/

theorem profile_nonneg (x : Space d) : 0 ≤ profile d x := pow_nonneg (le_max_left _ _) _

theorem contDiff_profile : ContDiff ℝ 5 (profile d) := by
  have h0 : ContDiff ℝ (5 : ℕ) fun x : Space d => 1 - ‖x‖ ^ 2 := contDiff_const.sub (contDiff_norm_sq ℝ)
  exact_mod_cast (contDiff_maxPow 5).comp h0

theorem profile_eq_zero {x : Space d} (h : 1 ≤ ‖x‖) : profile d x = 0 := by
  unfold profile
  rw [max_eq_left (by nlinarith), zero_pow (by norm_num)]

theorem hasCompactSupport_profile : HasCompactSupport (profile d) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Space d) 1) fun x hx => profile_eq_zero (by rw [mem_closedBall_zero_iff, not_le] at hx; exact hx.le)

theorem profile_zero : profile d 0 = 1 := by simp [profile]

theorem hasCompactSupport_sq {f : Space d → ℝ} (h : ∀ x, 1 ≤ ‖x‖ → f x = 0) : HasCompactSupport fun x => f x ^ 2 :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Space d) 1) fun x hx => by
    rw [mem_closedBall_zero_iff, not_le] at hx
    rw [h x hx.le, zero_pow two_ne_zero]

theorem integral_profile_sq_pos : 0 < ∫ x, profile d x ^ 2 := by
  have hc : Continuous fun x => profile d x ^ 2 := contDiff_profile.continuous.pow 2
  have hs : HasCompactSupport fun x => profile d x ^ 2 := hasCompactSupport_sq fun _ h => profile_eq_zero h
  exact hc.integral_pos_of_hasCompactSupport_nonneg_nonzero hs (fun x => sq_nonneg _) (x := 0) (by simp [profile_zero])

variable (d) in
/-- `c_d = ‖(1 - |x|²)₊⁶‖₂⁻¹`. -/
def cK : ℝ := (√(∫ x, profile d x ^ 2))⁻¹

theorem cK_pos : 0 < cK d := inv_pos.2 (Real.sqrt_pos.2 integral_profile_sq_pos)

theorem kern_eq : kern d = fun x => cK d * profile d x := rfl

theorem contDiff_kern : ContDiff ℝ 5 (kern d) := contDiff_const.mul contDiff_profile

theorem kern_eq_zero {x : Space d} (h : 1 ≤ ‖x‖) : kern d x = 0 := by rw [kern_eq]; simp only [profile_eq_zero h, mul_zero]

theorem hasCompactSupport_kern : HasCompactSupport (kern d) := hasCompactSupport_profile.mul_left

theorem kern_nonneg (x : Space d) : 0 ≤ kern d x := mul_nonneg cK_pos.le (profile_nonneg x)

theorem exists_bound_kern : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : Space d, |kern d x| ≤ M := by
  obtain ⟨M, hM⟩ := contDiff_kern.continuous.bounded_above_of_compact_support hasCompactSupport_kern
  exact ⟨M, (norm_nonneg _).trans (hM 0), hM⟩

theorem exists_lipschitz {f : Space d → ℝ} (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) : ∃ L : ℝ, 0 ≤ L ∧ ∀ x y, |f x - f y| ≤ L * ‖x - y‖ := by
  obtain ⟨C, hC⟩ := hf.lipschitzWith_of_hasCompactSupport hs one_ne_zero
  exact ⟨C, C.2, fun x y => by simpa [dist_eq_norm] using hC.dist_le_mul x y⟩

theorem exists_lipschitz_kern : ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : Space d, |kern d x - kern d y| ≤ L * ‖x - y‖ :=
  exists_lipschitz (contDiff_kern.of_le (by norm_num)) hasCompactSupport_kern

/-! ### The derivative in one coordinate -/

variable (d) in
/-- `∂_iK_d(x) = -12 c_d x_i (1 - |x|²)₊⁵`. -/
def gradKer (i : Fin d) (x : Space d) : ℝ := -12 * cK d * x i * (max 0 (1 - ‖x‖ ^ 2)) ^ 5

theorem hasFDerivAt_kern (x : Space d) : HasFDerivAt (kern d) ((cK d * (6 * (max 0 (1 - ‖x‖ ^ 2)) ^ 5)) • -((2 : ℕ) • innerSL ℝ x : Space d →L[ℝ] ℝ)) x := by
  have h1 := hasDerivAt_maxPow 4 (1 - ‖x‖ ^ 2)
  have h2 : HasFDerivAt (fun y : Space d => 1 - ‖y‖ ^ 2) (-((2 : ℕ) • innerSL ℝ x : Space d →L[ℝ] ℝ)) x := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_sub 1
  have h3 := (h1.comp_hasFDerivAt x h2).const_mul (cK d)
  have h4 := h3.congr_fderiv (g' := (cK d * (6 * (max 0 (1 - ‖x‖ ^ 2)) ^ 5)) • -((2 : ℕ) • innerSL ℝ x : Space d →L[ℝ] ℝ)) (by rw [smul_smul]; norm_num)
  exact h4

theorem fderiv_kern (i : Fin d) (x : Space d) : fderiv ℝ (kern d) x (EuclideanSpace.single i 1) = gradKer d i x := by
  rw [(hasFDerivAt_kern x).fderiv]
  simp only [_root_.smul_apply, _root_.neg_apply, smul_eq_mul, innerSL_apply_apply, EuclideanSpace.inner_single_right, gradKer, nsmul_eq_mul]
  simp; ring

theorem gradKer_eq_zero (i : Fin d) {x : Space d} (h : 1 ≤ ‖x‖) : gradKer d i x = 0 := by
  unfold gradKer
  rw [max_eq_left (by nlinarith), zero_pow (by norm_num), mul_zero]

theorem contDiff_gradKer (i : Fin d) : ContDiff ℝ 4 (gradKer d i) := by
  have h0 : ContDiff ℝ (4 : ℕ) fun x : Space d => 1 - ‖x‖ ^ 2 := contDiff_const.sub (contDiff_norm_sq ℝ)
  have h := (contDiff_maxPow 4).comp h0
  have h2 : ContDiff ℝ 4 fun x : Space d => x i := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact (contDiff_const.mul h2).mul (by exact_mod_cast h)

theorem hasCompactSupport_gradKer (i : Fin d) : HasCompactSupport (gradKer d i) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Space d) 1) fun x hx => gradKer_eq_zero i (by rw [mem_closedBall_zero_iff, not_le] at hx; exact hx.le)

theorem exists_bound_gradKer (i : Fin d) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : Space d, |gradKer d i x| ≤ M := by
  obtain ⟨M, hM⟩ := (contDiff_gradKer i).continuous.bounded_above_of_compact_support (hasCompactSupport_gradKer i)
  exact ⟨M, (norm_nonneg _).trans (hM 0), hM⟩

theorem exists_lipschitz_gradKer (i : Fin d) : ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : Space d, |gradKer d i x - gradKer d i y| ≤ L * ‖x - y‖ :=
  exists_lipschitz ((contDiff_gradKer i).of_le (by norm_num)) (hasCompactSupport_gradKer i)

theorem integral_gradKer_sq_pos (i : Fin d) : 0 < ∫ x, gradKer d i x ^ 2 := by
  have hc : Continuous fun x => gradKer d i x ^ 2 := (contDiff_gradKer i).continuous.pow 2
  have hs : HasCompactSupport fun x => gradKer d i x ^ 2 := hasCompactSupport_sq fun _ h => gradKer_eq_zero i h
  refine hc.integral_pos_of_hasCompactSupport_nonneg_nonzero hs (fun x => sq_nonneg _) (x := EuclideanSpace.single i (1 / 2)) ?_
  have hc := (cK_pos (d := d)).ne'
  have : (max 0 (1 - ‖(EuclideanSpace.single i (1 / 2) : Space d)‖ ^ 2)) = 3 / 4 := by
    rw [PiLp.norm_single]; norm_num
  simp only [gradKer, this]
  simp [hc]

/-! ### `K_d` is a kernel of Section 2 -/

theorem integrable_kern_sq : Integrable fun x : Space d => kern d x ^ 2 := by
  have hc : Continuous fun x : Space d => kern d x ^ 2 := contDiff_kern.continuous.pow 2
  exact hc.integrable_of_hasCompactSupport (hasCompactSupport_sq fun _ h => kern_eq_zero h)

theorem kern_modulus_small {L : ℝ} (hL : ∀ x y : Space d, |kern d x - kern d y| ≤ L * ‖x - y‖) {z : Space d} (hz : ‖z‖ ≤ 1) :
    ∫ x, (kern d (x + z) - kern d x) ^ 2 ≤ L ^ 2 * volume.real (closedBall (0 : Space d) 2) * ‖z‖ ^ 2 := by
  have h0 : ∀ x, (kern d (x + z) - kern d x) ^ 2 ≤ (closedBall (0 : Space d) 2).indicator (fun _ => (L * ‖z‖) ^ 2) x := fun x => by
    by_cases hx : x ∈ closedBall (0 : Space d) 2
    · rw [indicator_of_mem hx]
      have h1 := hL (x + z) x
      rw [add_sub_cancel_left] at h1
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    · rw [indicator_of_notMem hx]
      rw [mem_closedBall_zero_iff, not_le] at hx
      have h1 : ‖x‖ ≤ ‖x + z‖ + ‖z‖ := by simpa using norm_sub_le (x + z) z
      rw [kern_eq_zero (by linarith : 1 ≤ ‖x + z‖), kern_eq_zero (by linarith : 1 ≤ ‖x‖), sub_zero, zero_pow two_ne_zero]
  refine (integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _) ((integrable_indicator_iff measurableSet_closedBall).2 (integrableOn_const measure_closedBall_lt_top.ne))
    (Eventually.of_forall h0)).trans_eq ?_
  rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul]; ring

theorem kern_modulus_large (z : Space d) : ∫ x, (kern d (x + z) - kern d x) ^ 2 ≤ 4 * ∫ x, kern d x ^ 2 := by
  have hi := integrable_kern_sq (d := d)
  have i2 := (hi.comp_add_right z).const_mul 2
  have h0 : ∀ x, (kern d (x + z) - kern d x) ^ 2 ≤ 2 * kern d (x + z) ^ 2 + 2 * kern d x ^ 2 := fun x => by
    have := sq_nonneg (kern d (x + z) + kern d x)
    linarith [sq_nonneg (kern d (x + z) + kern d x), add_sq (kern d (x + z)) (kern d x), sub_sq (kern d (x + z)) (kern d x)]
  refine (integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _) (i2.add (hi.const_mul 2)) (Eventually.of_forall h0)).trans_eq ?_
  have e := integral_add i2 (hi.const_mul 2)
  refine e.trans ?_
  rw [integral_const_mul, integral_const_mul, integral_add_right_eq_self (fun x => kern d x ^ 2) z]; ring

theorem kern_modulus : ∃ C : ℝ, ∀ z : Space d, ∫ x, (kern d (x + z) - kern d x) ^ 2 ≤ C * min 1 (‖z‖ ^ (2 * (1 : ℝ))) := by
  obtain ⟨L, hL0, hL⟩ := exists_lipschitz_kern (d := d)
  have hI : 0 ≤ ∫ x, kern d x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hV : 0 ≤ L ^ 2 * volume.real (closedBall (0 : Space d) 2) := by positivity
  refine ⟨L ^ 2 * volume.real (closedBall (0 : Space d) 2) + 4 * ∫ x, kern d x ^ 2, fun z => ?_⟩
  have hp : ‖z‖ ^ (2 * (1 : ℝ)) = ‖z‖ ^ 2 := by rw [mul_one]; exact Real.rpow_two _
  rw [hp]
  rcases le_total ‖z‖ 1 with hz | hz
  · rw [min_eq_right (pow_le_one₀ (norm_nonneg _) hz)]
    exact (kern_modulus_small hL hz).trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  · rw [min_eq_left (one_le_pow₀ hz), mul_one]
    exact (kern_modulus_large z).trans (by linarith)

/-- **M11 (a)**: `K_d` is a kernel of Section 2, for every `d`. -/
theorem isBandKernel_kern : IsBandKernel (kern d) where
  measurable := contDiff_kern.continuous.measurable
  radial x y h := by unfold kern profile; rw [h]
  nonneg := kern_nonneg
  support x hx := kern_eq_zero hx.le
  norm_sq := by
    simp only [kern_eq, mul_pow]
    rw [integral_const_mul, cK, inv_pow, Real.sq_sqrt integral_profile_sq_pos.le]
    exact inv_mul_cancel₀ integral_profile_sq_pos.ne'
  modulus := by
    obtain ⟨C, hC⟩ := kern_modulus (d := d)
    exact ⟨1, C, one_pos, le_rfl, hC⟩

end ThickPoints.Qg
