import AlmostSureLFPP.NeaConv
import AlmostSureLFPP.NeaCell
import LQGMetric.Field.HeatKernelSquareCK

/-!
# J12(b), part 4: decay in the plane, and the truncated Gaussian

`E4 x = (1+|x|)^{-4}`, `E8 = E4²`. `trn ϱ k` is the density `p_{1/4}` cut off at the radius `k+1`, with the lost mass put on `ϱ`; it differs from `p_{1/4}` by at most `C E8/(k+1)` (`exists_trn`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric
open HigherDimLQGMetric (radialProfile)
open AlmostSureLFPP.Exq

namespace AlmostSureLFPP.Nea

def E4 (x : Space 2) : ℝ := ((1 + ‖x‖) ^ 4)⁻¹

theorem E4_pos (x : Space 2) : 0 < E4 x := by unfold E4; positivity
theorem E4_le_one (x : Space 2) : E4 x ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [norm_nonneg x]))
theorem continuous_E4 : Continuous E4 := by
  unfold E4; exact ((continuous_const.add continuous_norm).pow 4).inv₀ fun x => pow_ne_zero 4 (by linarith [norm_nonneg x] : (0:ℝ) < 1 + ‖x‖).ne'

theorem one_add_le (x y : Space 2) : 1 + ‖x‖ ≤ (1 + ‖y‖) * (1 + ‖x - y‖) := by
  have h := norm_add_le y (x - y)
  rw [add_sub_cancel] at h
  nlinarith [norm_nonneg y, norm_nonneg (x - y), mul_nonneg (norm_nonneg y) (norm_nonneg (x - y))]

/-- `(1+|x-y|)^{-4} ≤ (1+|y|)^4 (1+|x|)^{-4}` -/
theorem E4_sub_le (x y : Space 2) : E4 (x - y) ≤ (1 + ‖y‖) ^ 4 * E4 x := by
  unfold E4
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity), ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) ((one_add_le x y).trans (le_of_eq (mul_comm _ _))) 4

theorem E4_mul_le (x y : Space 2) : E4 y * E4 (x - y) ≤ E4 x := by
  have h := mul_le_mul_of_nonneg_left (E4_sub_le x y) (E4_pos y).le
  rwa [← mul_assoc, E4, inv_mul_cancel₀ (by positivity), one_mul] at h

theorem integrable_E4 : Integrable E4 := by
  have h := integrable_one_add_norm (E := Space 2) (μ := volume) (r := 4) (by rw [finrank_euclideanSpace_fin]; norm_num)
  refine h.congr (Eventually.of_forall fun x => ?_)
  change (1 + ‖x‖) ^ (-4 : ℝ) = _
  rw [Real.rpow_neg (by positivity), E4]; norm_cast

def K₀ : ℝ := ∫ x, E4 x
theorem K₀_nonneg : 0 ≤ K₀ := integral_nonneg fun x => (E4_pos x).le

/-- decay with the power 8 -/
def Dec (f : Space 2 → ℝ) (A : ℝ) : Prop := ∀ x, |f x| ≤ A * (E4 x * E4 x)

theorem Dec.le {f : Space 2 → ℝ} {A : ℝ} (h : Dec f A) (hA : 0 ≤ A) (x : Space 2) : |f x| ≤ A * E4 x :=
  (h x).trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (E4_pos x).le (E4_le_one x)) hA)

theorem Dec.mul_le {f g : Space 2 → ℝ} {A B : ℝ} (hf : Dec f A) (hg : Dec g B) (hA : 0 ≤ A) (hB : 0 ≤ B) (x y : Space 2) : |f y * g (x - y)| ≤ A * B * E4 x * E4 y := by
  have h1 := hf y
  have h2 := hg.le hB (x - y)
  have h4 := E4_pos y
  rw [abs_mul]
  calc |f y| * |g (x - y)| ≤ A * (E4 y * E4 y) * (B * E4 (x - y)) := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = A * B * E4 y * (E4 y * E4 (x - y)) := by ring
    _ ≤ A * B * E4 y * E4 x := mul_le_mul_of_nonneg_left (E4_mul_le x y) (by positivity)
    _ = _ := by ring

theorem Dec.integrable {f g : Space 2 → ℝ} {A B : ℝ} (hf : Dec f A) (hg : Dec g B) (hA : 0 ≤ A) (hB : 0 ≤ B) (cf : Continuous f) (cg : Continuous g) (x : Space 2) : Integrable fun y => f y * g (x - y) :=
  (integrable_E4.const_mul (A * B * E4 x)).mono' (cf.mul (cg.comp (continuous_const.sub continuous_id))).aestronglyMeasurable (Eventually.of_forall fun y => hf.mul_le hg hA hB x y)

/-- a function with compact support decays -/
theorem exists_dec (f : Mollifier 2) : ∃ B : ℝ, 0 ≤ B ∧ Dec f.1 B := by
  obtain ⟨B, hB⟩ := ((mol_cont f).mul ((continuous_const.add continuous_norm).pow 8 : Continuous fun x : Space 2 => (1 + ‖x‖) ^ 8)).bounded_above_of_compact_support f.1.hasCompactSupport.mul_right
  refine ⟨B, (norm_nonneg _).trans (hB 0), fun x => ?_⟩
  have h := hB x
  have h0 : (0 : ℝ) < (1 + ‖x‖) ^ 8 := by positivity
  change ‖f.1 x * (1 + ‖x‖) ^ 8‖ ≤ B at h
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos h0, ← le_div_iff₀ h0] at h
  refine h.trans (le_of_eq ?_)
  rw [E4, div_eq_mul_inv, ← mul_inv, ← pow_add]

/-! ### the Gaussian `p_{1/4}` -/

/-- `p_{1/4}(x) = (2/π) e^{-2|x|²}` -/
def gau (x : Space 2) : ℝ := 2 * Real.pi⁻¹ * Real.exp (-2 * ‖x‖ ^ 2)

theorem gau_pos (x : Space 2) : 0 < gau x := by unfold gau; positivity
theorem continuous_gau : Continuous gau := by unfold gau; fun_prop
theorem contDiff_gau : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) gau := contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_norm_sq ℝ)))

def G₀ : ℝ := 362880 * Real.exp 2
theorem G₀_pos : 0 < G₀ := by unfold G₀; positivity

theorem gau_le (x : Space 2) : gau x * (1 + ‖x‖) ≤ G₀ * (E4 x * E4 x) := by
  have h0 := norm_nonneg x
  have h1 := Real.pow_div_factorial_le_exp (1 + ‖x‖) (by positivity) 9
  have h2 : Real.exp (-2 * ‖x‖ ^ 2) ≤ Real.exp 2 * Real.exp (-(1 + ‖x‖)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg (‖x‖ - 1 / 2)])
  have h3 : 2 * Real.pi⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
  have h4 : Real.exp (-(1 + ‖x‖)) ≤ 362880 * ((1 + ‖x‖) ^ 9)⁻¹ := by
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (Real.exp_pos _)]
    rw [div_le_iff₀ (by positivity)] at h1
    simpa [Nat.factorial] using h1
  have h5 : gau x ≤ 1 * (Real.exp 2 * (362880 * ((1 + ‖x‖) ^ 9)⁻¹)) := mul_le_mul h3 (h2.trans (mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le)) (Real.exp_pos _).le zero_le_one
  calc gau x * (1 + ‖x‖) ≤ 1 * (Real.exp 2 * (362880 * ((1 + ‖x‖) ^ 9)⁻¹)) * (1 + ‖x‖) := mul_le_mul_of_nonneg_right h5 (by positivity)
    _ = _ := by rw [G₀, E4]; field_simp

theorem dec_gau : Dec gau G₀ := fun x => by
  rw [abs_of_pos (gau_pos x)]
  exact (le_mul_of_one_le_right (gau_pos x).le (by linarith [norm_nonneg x])).trans (gau_le x)

theorem gau_eq (x y : Space 2) : gau (x - y) = LQGMetric.heatKernel (1 / 4) (iso.symm x) (iso.symm y) := by
  rw [LQGMetric.heatKernel, gau, ← map_sub, iso.symm.norm_map]
  congr 1
  · rw [show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, inv_div]; ring
  · congr 1; ring

/-- `p_{1/4} ∗ p_{1/4} = p_{1/2}` -/
theorem cf_gau (x : Space 2) : cf gau gau x = gam x := by
  have h := LQGMetric.HeatSq.integral_heatKernel_mul_heatKernel_ck (1 / 4) (1 / 4) (by norm_num) (by norm_num) (iso.symm x) 0
  have h2 : ∀ z : ℂ, LQGMetric.heatKernel (1 / 4) (iso.symm x) z * LQGMetric.heatKernel (1 / 4) z 0 = (fun y => gau y * gau (x - y)) (iso z) := fun z => by
    have e1 := gau_eq x (iso z)
    have e2 := gau_eq (iso z) 0
    rw [sub_zero, map_zero, iso.symm_apply_apply] at e2
    rw [iso.symm_apply_apply] at e1
    simp only []
    rw [e1, e2, mul_comm]
  simp only [h2] at h
  rw [integral_iso (fun y => gau y * gau (x - y))] at h
  rw [cf, h, show (1 / 4 + 1 / 4 : ℝ) = 1 ^ 2 / 2 by norm_num, heatKernel_eq, iso.apply_symm_apply, map_zero, zero_sub, gam, gam, norm_neg]

theorem integrable_gau : Integrable gau := (integrable_E4.const_mul G₀).mono' continuous_gau.aestronglyMeasurable (Eventually.of_forall fun x => dec_gau.le G₀_pos.le x)

theorem integral_gau : ∫ x, gau x = 1 := by
  rw [← integral_iso]
  have hb : (0 : ℝ) < 2 := two_pos
  have h2 := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := ℂ) hb
  simp only [gau, iso.norm_map]
  rw [integral_const_mul, h2, Complex.finrank_real_complex]
  norm_num
  field_simp

/-! ### the truncation -/

/-- the smooth cutoff at the radius `k+1` -/
def cut (k : ℕ) (x : Space 2) : ℝ := radialProfile 2 (((k : ℝ) + 1)⁻¹ • x)

theorem norm_arg (k : ℕ) (x : Space 2) : ‖((k : ℝ) + 1)⁻¹ • x‖ = ((k : ℝ) + 1)⁻¹ * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]

theorem contDiff_cut (k : ℕ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cut k) := (radialProfile 2).contDiff.comp (contDiff_id.const_smul _)

theorem cut_nonneg (k : ℕ) (x : Space 2) : 0 ≤ cut k x := HigherDimLQGMetric.radialProfile_nonneg _
theorem cut_le_one (k : ℕ) (x : Space 2) : cut k x ≤ 1 := HigherDimLQGMetric.radialProfile_le_one _

theorem one_sub_cut_le (k : ℕ) (x : Space 2) : 1 - cut k x ≤ (1 + ‖x‖) * ((k : ℝ) + 1)⁻¹ := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  by_cases h : ‖x‖ ≤ (k : ℝ) + 1
  · rw [cut, HigherDimLQGMetric.radialProfile_eq_one (by rw [norm_arg, inv_mul_le_iff₀ hk]; linarith), sub_self]; positivity
  · push Not at h
    have h1 : 1 ≤ (1 + ‖x‖) * ((k : ℝ) + 1)⁻¹ := by rw [← div_eq_mul_inv, one_le_div hk]; linarith
    linarith [cut_nonneg k x]

theorem cut_zero (k : ℕ) (x : Space 2) (h : 2 * ((k : ℝ) + 1) < ‖x‖) : cut k x = 0 :=
  HigherDimLQGMetric.radialProfile_eq_zero (by rw [norm_arg, le_inv_mul_iff₀ (by positivity)]; linarith)

/-- the lost mass -/
def los (k : ℕ) : ℝ := ∫ x, gau x * (1 - cut k x)

theorem los_nonneg (k : ℕ) : 0 ≤ los k := integral_nonneg fun x => mul_nonneg (gau_pos x).le (by linarith [cut_le_one k x])

theorem gau_cut_le (k : ℕ) (x : Space 2) : gau x * (1 - cut k x) ≤ G₀ * ((k : ℝ) + 1)⁻¹ * (E4 x * E4 x) := by
  calc gau x * (1 - cut k x) ≤ gau x * ((1 + ‖x‖) * ((k : ℝ) + 1)⁻¹) := mul_le_mul_of_nonneg_left (one_sub_cut_le k x) (gau_pos x).le
    _ = gau x * (1 + ‖x‖) * ((k : ℝ) + 1)⁻¹ := by ring
    _ ≤ G₀ * (E4 x * E4 x) * ((k : ℝ) + 1)⁻¹ := mul_le_mul_of_nonneg_right (gau_le x) (by positivity)
    _ = _ := by ring

theorem los_le (k : ℕ) : los k ≤ G₀ * K₀ * ((k : ℝ) + 1)⁻¹ := by
  have hG := G₀_pos
  have h := norm_integral_le_of_norm_le (integrable_E4.const_mul (G₀ * ((k : ℝ) + 1)⁻¹)) (f := fun x => gau x * (1 - cut k x)) (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gau_pos x).le (by linarith [cut_le_one k x]))]
    refine (gau_cut_le k x).trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (E4_pos x).le (E4_le_one x)) (by positivity)))
  rw [integral_const_mul] at h
  refine (le_abs_self _).trans (h.trans (le_of_eq ?_))
  rw [K₀]; ring

theorem hasCompactSupport_gau_cut (k : ℕ) : HasCompactSupport fun x => gau x * cut k x :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Space 2) (2 * ((k : ℝ) + 1))) fun x hx => by rw [cut_zero k x (by simpa using hx), mul_zero]

/-- the truncated Gaussian, as a test function -/
def trnT (ϱ : Mollifier 2) (k : ℕ) : Test 2 :=
  ⟨fun x => gau x * cut k x + los k * ϱ.1 x, (contDiff_gau.mul (contDiff_cut k)).add (contDiff_const.mul ϱ.1.contDiff), (hasCompactSupport_gau_cut k).add ϱ.1.hasCompactSupport.mul_left, subset_univ _⟩

/-- **the truncated Gaussian** -/
def trn (ϱ : Mollifier 2) (k : ℕ) : Mollifier 2 :=
  ⟨trnT ϱ k, fun x => add_nonneg (mul_nonneg (gau_pos x).le (cut_nonneg k x)) (mul_nonneg (los_nonneg k) (ϱ.2.1 x)), fun x y h => by
      change gau x * cut k x + los k * ϱ.1 x = gau y * cut k y + los k * ϱ.1 y
      rw [ϱ.2.2.1 x y h, gau, gau, h, cut, cut, HigherDimLQGMetric.radialProfile_eq_of_norm_eq (y := ((k : ℝ) + 1)⁻¹ • x) (w := ((k : ℝ) + 1)⁻¹ • y) (by rw [norm_arg, norm_arg, h])], by
      change ∫ x, (gau x * cut k x + los k * ϱ.1 x) = 1
      have hi : Integrable fun x => gau x * cut k x := (continuous_gau.mul (contDiff_cut k).continuous).integrable_of_hasCompactSupport (hasCompactSupport_gau_cut k)
      have h1 : los k = 1 - ∫ x, gau x * cut k x := by
        have h2 := integral_sub integrable_gau hi
        rw [integral_gau] at h2
        rw [los, ← h2]
        exact integral_congr_ae (Eventually.of_forall fun x => by ring)
      rw [integral_add hi ((mol_int ϱ).const_mul _), integral_const_mul, ϱ.2.2.2, h1]; ring⟩

theorem trn_apply (ϱ : Mollifier 2) (k : ℕ) (x : Space 2) : (trn ϱ k).1 x = gau x * cut k x + los k * ϱ.1 x := rfl

/-- **The truncation is close to the Gaussian.** -/
theorem exists_trn (ϱ : Mollifier 2) : ∃ M : ℝ, 0 < M ∧ ∀ k : ℕ, Dec (fun x => (trn ϱ k).1 x - gau x) (M * ((k : ℝ) + 1)⁻¹) := by
  obtain ⟨B, hB, hϱ⟩ := exists_dec ϱ
  have hK := K₀_nonneg
  have hG := G₀_pos
  refine ⟨G₀ + G₀ * K₀ * B, by positivity, fun k x => ?_⟩
  have h1 := gau_cut_le k x
  have h2 : 0 ≤ gau x * (1 - cut k x) := mul_nonneg (gau_pos x).le (by linarith [cut_le_one k x])
  have h3 : los k * |ϱ.1 x| ≤ G₀ * K₀ * ((k : ℝ) + 1)⁻¹ * (B * (E4 x * E4 x)) := mul_le_mul (los_le k) (hϱ x) (abs_nonneg _) (by positivity)
  have e : (trn ϱ k).1 x - gau x = -(gau x * (1 - cut k x)) + los k * ϱ.1 x := by rw [trn_apply]; ring
  simp only [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_of_nonneg h2, abs_mul, abs_of_nonneg (los_nonneg k)]
  calc _ ≤ _ := add_le_add h1 h3
    _ = _ := by ring

theorem trn_sup {ϱ : Mollifier 2} {r : ℝ} (hr : 0 ≤ r) (h : Sup ϱ r) (k : ℕ) : Sup (trn ϱ k) ((2 + r) * ((k : ℝ) + 1)) := fun x hx => by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [trn_apply, cut_zero k x (by nlinarith), h x (by nlinarith)]; ring

end AlmostSureLFPP.Nea
