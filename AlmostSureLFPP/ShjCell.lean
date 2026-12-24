import AlmostSureLFPP.JshJoint
import HigherDimLFPPAS.Gauss.CubeSup

/-!
# J14, first part: one cell

`H_t(x) = W(v_{t,x})`. A cell of level `n` is a depth interval `[α log₂ n, α log₂ (n+1)]` times a cube of side `(2M+1) n^{-α-1}`, parametrized by `[0,1]^{d+1}`.
On it `‖v_p - v_q‖² ≤ (C/n) |p-q|` (`exists_cell_bound`), so the oscillation of the field exceeds `x` with probability at most `C exp(-x² n/(4C))` (`osc_tail`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric NonposCharge AllChargeCovariance
open HigherDimLFPP (IsLFPPKernel)
open HigherDimLFPPAS.Gauss (cubeCoordF2b)
open AlmostSureLFPP.Jsh (sharpVec)
open scoped NNReal ENNReal

namespace AlmostSureLFPP.Shj
variable {d : ℕ}

/-- `H_t(x)` is a version of `W(v_{t,x})`, also at `t = 0`. -/
theorem sharp_ae_eq [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (t : ℝ≥0) (x : Space d) :
    (fun ω => S.sharp t ω x) =ᵐ[P] S.W (sharpVec K.1 t x) := by
  rcases eq_or_lt_of_le t.2 with h | h
  · have h0 : (t : ℝ) = 0 := h.symm
    filter_upwards [S.whiteNoise.smul_ae 0 0] with ω hω
    rw [Setup.sharp_apply, h0, S.band_self, Jsh.sharpVec_zero K.2]
    simpa using hω.symm
  · have h1 := (S.band 0 t h).ae_eq x
    filter_upwards [h1] with ω hω
    rw [Setup.sharp_apply, hω]
    simp only [sharpVec, neg_zero, Real.rpow_zero]

/-- **Gaussian tail of the oscillation over a cube**, for a version `Y` of `p ↦ W(v_p)` which is almost surely continuous. -/
theorem osc_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) {m : ℕ}
    (v : (Fin m → unitInterval) → WhiteNoiseIndex d) (Y : (Fin m → unitInterval) → Ω → ℝ) (hY : ∀ p, Y p =ᵐ[P] W (v p))
    (hc : ∀ᵐ ω ∂P, Continuous fun p => Y p ω) {V : ℝ} (hV : 0 < V) (hv : ∀ p q, ‖v p - v q‖ ^ 2 ≤ V * ‖cubeCoordF2b p - cubeCoordF2b q‖) {x : ℝ} (hx : 0 ≤ x) :
    P {ω | ∃ p, x ≤ |Y p ω - Y 0 ω|} ≤ ENNReal.ofReal (2 * Real.exp (1000 * (m + 1)) * Real.exp (-(x ^ 2 / (4 * V)))) := by
  have := hW.isProbabilityMeasure
  have hXe : ∀ p, (fun ω => Y p ω - Y 0 ω) =ᵐ[P] W (v p - v 0) := fun p => by
    filter_upwards [hY p, hY 0, hW.sub_ae (v p) (v 0)] with ω h1 h2 h3
    rw [h1, h2, h3]
  have hG : IsGaussianProcess (fun p ω => Y p ω - Y 0 ω) P := (hW.isGaussianProcess_comp fun p => v p - v 0).congr fun p => (hXe p).symm
  have h0 : ∀ p, ∫ ω, (Y p ω - Y 0 ω) ∂P = 0 := fun p => (integral_congr_ae (hXe p)).trans (hW.integral_eq_zero _)
  have hs : √V ^ 2 = V := Real.sq_sqrt hV.le
  have hinc : ∀ p q, ∫ ω, ((Y p ω - Y 0 ω) - (Y q ω - Y 0 ω)) ^ 2 ∂P ≤ √V ^ 2 * ‖cubeCoordF2b p - cubeCoordF2b q‖ := fun p q => by
    have e : (fun ω => ((Y p ω - Y 0 ω) - (Y q ω - Y 0 ω)) ^ 2) =ᵐ[P] fun ω => (W (v p - v q) ω) ^ 2 := by
      filter_upwards [hY p, hY q, hW.sub_ae (v p) (v q)] with ω h1 h2 h3
      rw [h1, h2, h3]; ring
    rw [integral_congr_ae e, hs]
    refine le_trans (le_of_eq ?_) (hv p q)
    rw [← hW.variance_eq (v p - v q), variance_eq_integral (hW.measurable _).aemeasurable, hW.integral_eq_zero]
    simp only [sub_zero]
  have hvar : ∀ p, Var[fun ω => Y p ω - Y 0 ω; P] ≤ √V ^ 2 := fun p => by
    rw [variance_congr (hXe p), hW.variance_eq, hs]
    exact (hv p 0).trans (mul_le_of_le_one_right hV.le (HigherDimLFPPAS.Gauss.norm_cubeCoordF2b_sub_le_one p 0))
  have hcX : ∀ᵐ ω ∂P, Continuous fun p => Y p ω - Y 0 ω := hc.mono fun ω h => h.sub continuous_const
  have ht := HigherDimLFPPAS.Gauss.cube_sup_tail_F2b hG h0 hcX (Real.sqrt_nonneg V) hinc hvar hx
  have e1 : (20 * √5 * √V * √(((m : ℝ) + 1) * 1)) ^ 2 / (2 * √V ^ 2) = 1000 * (m + 1) := by
    have h5 : √(5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hm : √(((m : ℝ) + 1) * 1) ^ 2 = m + 1 := by rw [mul_one]; exact Real.sq_sqrt (by positivity)
    rw [mul_pow, mul_pow, mul_pow, h5, hm, hs]; field_simp; ring
  have e2 : -x ^ 2 / (2 * (2 * √V ^ 2)) = -(x ^ 2 / (4 * V)) := by rw [hs]; ring
  rw [e1, e2] at ht
  calc P {ω | ∃ p, x ≤ |Y p ω - Y 0 ω|} ≤ P {ω | x ≤ ⨆ p, |Y p ω - Y 0 ω|} := by
        refine measure_mono_ae ?_
        filter_upwards [hcX] with ω hω
        rintro ⟨p, hp⟩
        exact hp.trans (le_ciSup (f := fun p => |Y p ω - Y 0 ω|) (isCompact_range hω.abs).bddAbove p)
    _ = ENNReal.ofReal (P.real {ω | x ≤ ⨆ p, |Y p ω - Y 0 ω|}) := (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal ht

/-- the depth of the cutoff `n^{-α}` -/
def tn (α : ℝ) (n : ℕ) : ℝ := α * Real.logb 2 n

theorem tn_nonneg {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) : 0 ≤ tn α n := mul_nonneg hα.le (Real.logb_nonneg one_lt_two (by exact_mod_cast hn))

theorem two_rpow_tn {α : ℝ} {n : ℕ} (hn : 1 ≤ n) : (2 : ℝ) ^ (-tn α n) = (n : ℝ) ^ (-α) := by
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  rw [tn, show -(α * Real.logb 2 n) = Real.logb 2 n * -α by ring, Real.rpow_mul two_pos.le, Real.rpow_logb two_pos (by norm_num) h]

theorem tn_lt {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) : tn α n < tn α (n + 1) :=
  mul_lt_mul_of_pos_left (Real.logb_lt_logb one_lt_two (by exact_mod_cast hn) (by exact_mod_cast Nat.lt_succ_self n)) hα

theorem tn_sub_le {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) : tn α (n + 1) - tn α n ≤ 2 * α / n := by
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  have hl : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h1 : Real.logb 2 ((n + 1 : ℕ) : ℝ) - Real.logb 2 n ≤ 2 / n := by
    rw [← Real.logb_div (by positivity) h.ne', Real.logb, div_le_iff₀ (by linarith)]
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((n + 1 : ℕ) : ℝ) / n by positivity)
    have h3 : ((n + 1 : ℕ) : ℝ) / n - 1 = 1 / n := by push_cast; field_simp; ring
    have h4 : 2 / (n : ℝ) * Real.log 2 = 2 * Real.log 2 * (1 / n) := by ring
    have h5 : (0 : ℝ) < 1 / n := by positivity
    rw [h4]; nlinarith
  calc tn α (n + 1) - tn α n = α * (Real.logb 2 ((n + 1 : ℕ) : ℝ) - Real.logb 2 n) := by rw [tn, tn]; ring
    _ ≤ α * (2 / n) := mul_le_mul_of_nonneg_left h1 hα.le
    _ = _ := by ring

/-- the unit of length of the level `n` -/
def lam (α : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ (-(α + 1))

theorem lam_pos {α : ℝ} {n : ℕ} (hn : 1 ≤ n) : 0 < lam α n := Real.rpow_pos_of_pos (by exact_mod_cast hn) _

theorem lam_div_le {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) : lam α n / ((n + 1 : ℕ) : ℝ) ^ (-α) ≤ 2 ^ α / n := by
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : ((n + 1 : ℕ) : ℝ) ^ α ≤ 2 ^ α * (n : ℝ) ^ α := by
    rw [← Real.mul_rpow two_pos.le h.le]
    exact Real.rpow_le_rpow (by positivity) (by push_cast; linarith) hα.le
  have h3 : (0 : ℝ) < (n : ℝ) ^ α := Real.rpow_pos_of_pos h _
  rw [lam, Real.rpow_neg h.le, Real.rpow_neg (by positivity), div_inv_eq_mul, Real.rpow_add_one h.ne', inv_mul_le_iff₀ (by positivity)]
  calc _ ≤ 2 ^ α * (n : ℝ) ^ α := h2
    _ = _ := by field_simp

/-- the depth at the point `p` of a cell -/
def cT (α : ℝ) (n : ℕ) (p : Fin (d + 1) → unitInterval) : ℝ≥0 := (tn α n + p 0 * (tn α (n + 1) - tn α n)).toNNReal

/-- the position at the point `p` of the cell `a` -/
def cX (α : ℝ) (M n : ℕ) (a : Fin d → ℤ) (p : Fin (d + 1) → unitInterval) : Space d := WithLp.toLp 2 fun i => lam α n * (a i - M + (2 * M + 1) * p i.succ)

theorem coe_cT {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) (p : Fin (d + 1) → unitInterval) : (cT α n p : ℝ) = tn α n + p 0 * (tn α (n + 1) - tn α n) :=
  Real.coe_toNNReal _ (add_nonneg (tn_nonneg hα hn) (mul_nonneg (p 0).2.1 (sub_nonneg.2 (tn_lt hα hn).le)))

theorem continuous_cell (α : ℝ) (M n : ℕ) (a : Fin d → ℤ) : Continuous fun p : Fin (d + 1) → unitInterval => (cT α n p, cX α M n a p) := by
  refine Continuous.prodMk (continuous_real_toNNReal.comp ?_) ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
  · exact continuous_const.add ((continuous_subtype_val.comp (continuous_apply 0)).mul continuous_const)
  · exact continuous_const.mul (continuous_const.add (continuous_const.mul (continuous_subtype_val.comp (continuous_apply i.succ))))

/-- **The variance of the increments in a cell of level `n` is `O(1/n)`.** -/
theorem exists_cell_bound {κ : Space d → ℝ} (hκ : IsLFPPKernel κ) {α : ℝ} (hα : 0 < α) (M : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ (a : Fin d → ℤ) (p q : Fin (d + 1) → unitInterval),
    ‖sharpVec κ (cT α n p) (cX α M n a p) - sharpVec κ (cT α n q) (cX α M n a q)‖ ^ 2 ≤ C / n * ‖cubeCoordF2b p - cubeCoordF2b q‖ := by
  obtain ⟨L, hL0, hL⟩ := HigherDimLFPP.exists_norm_bandVec_sub_sq_le hκ
  set G : ℝ := L * (d * (2 * M + 1) ^ 2) * (2 ^ α) ^ 2 with hGdef
  have hG0 : 0 ≤ G := by positivity
  refine ⟨2 * (2 * α + G), by positivity, fun n hn a p q => ?_⟩
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set δ := ‖cubeCoordF2b p - cubeCoordF2b q‖ with hδ
  have hδ0 : 0 ≤ δ := norm_nonneg _
  have hδ1 : δ ≤ 1 := HigherDimLFPPAS.Gauss.norm_cubeCoordF2b_sub_le_one p q
  have hco : ∀ i, |(p i : ℝ) - q i| ≤ δ := fun i => norm_le_pi_norm (cubeCoordF2b p - cubeCoordF2b q) i
  set A := sharpVec κ (cT α n p) (cX α M n a p)
  set B := sharpVec κ (cT α n q) (cX α M n a p)
  set D := sharpVec κ (cT α n q) (cX α M n a q)
  have h1 : ‖A - B‖ ^ 2 ≤ 2 * α / n * δ := by
    refine (Jsh.norm_sharpVec_sub_time_le' hκ (cT α n q).coe_nonneg (cT α n p).coe_nonneg _).trans ?_
    rw [coe_cT hα hn, coe_cT hα hn, show tn α n + p 0 * (tn α (n + 1) - tn α n) - (tn α n + q 0 * (tn α (n + 1) - tn α n)) = (tn α (n + 1) - tn α n) * ((p 0 : ℝ) - q 0) by ring,
      abs_mul, abs_of_nonneg (sub_nonneg.2 (tn_lt hα hn).le)]
    exact mul_le_mul (tn_sub_le hα hn) (hco 0) (abs_nonneg _) (by positivity)
  have he0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ (-α) := Real.rpow_pos_of_pos (by positivity) _
  have hT : ((n + 1 : ℕ) : ℝ) ^ (-α) ≤ (2 : ℝ) ^ (-(cT α n q : ℝ)) := by
    rw [← two_rpow_tn (by omega), coe_cT hα hn]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have := mul_le_of_le_one_left (sub_nonneg.2 (tn_lt hα hn).le) (q 0).2.2
    linarith
  have hX : ‖cX α M n a p - cX α M n a q‖ ^ 2 ≤ d * (lam α n * ((2 * M + 1) * δ)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc _ ≤ ∑ _i : Fin d, (lam α n * ((2 * M + 1) * δ)) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have e : (cX α M n a p - cX α M n a q) i = lam α n * ((2 * M + 1) * ((p i.succ : ℝ) - q i.succ)) := by simp only [cX, PiLp.sub_apply]; ring
          rw [e, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (lam_pos hn), abs_of_pos (by positivity : (0 : ℝ) < 2 * M + 1)]
          have := hco i.succ
          have := (lam_pos (α := α) hn).le
          gcongr
      _ = _ := by simp
  have h2 : ‖B - D‖ ^ 2 ≤ G / n * δ := by
    have hr := lam_div_le hα hn
    have hr0 : 0 ≤ lam α n / ((n + 1 : ℕ) : ℝ) ^ (-α) := (div_pos (lam_pos hn) he0).le
    calc ‖B - D‖ ^ 2 ≤ L * ‖cX α M n a p - cX α M n a q‖ ^ 2 / ((2 : ℝ) ^ (-(cT α n q : ℝ))) ^ 2 := hL _ (Jsh.two_rpow_pos _) 1 _ _
      _ ≤ L * (d * (lam α n * ((2 * M + 1) * δ)) ^ 2) / (((n + 1 : ℕ) : ℝ) ^ (-α)) ^ 2 := by gcongr
      _ = L * (d * (2 * M + 1) ^ 2) * (lam α n / ((n + 1 : ℕ) : ℝ) ^ (-α)) ^ 2 * δ ^ 2 := by ring
      _ ≤ L * (d * (2 * M + 1) ^ 2) * (2 ^ α / n) ^ 2 * δ ^ 2 := by gcongr
      _ = G * ((1 / n) ^ 2 * δ ^ 2) := by rw [hGdef]; ring
      _ ≤ G * (1 / n * δ) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (sq_nonneg _) (by positivity)) hG0
          · exact pow_le_of_le_one (by positivity) (by rw [div_le_one h]; exact h1n) two_ne_zero
          · exact pow_le_of_le_one hδ0 hδ1 two_ne_zero
      _ = _ := by ring
  have h4 : ‖A - D‖ ≤ ‖A - B‖ + ‖B - D‖ := norm_sub_le_norm_sub_add_norm_sub A B D
  have h5 : ‖A - D‖ ^ 2 ≤ (‖A - B‖ + ‖B - D‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h4 2
  have e : 2 * (2 * α + G) / n * δ = 2 * (2 * α / n * δ + G / n * δ) := by ring
  rw [e]
  nlinarith [sq_nonneg (‖A - B‖ - ‖B - D‖)]

end AlmostSureLFPP.Shj
