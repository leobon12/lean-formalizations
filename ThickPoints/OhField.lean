import ThickPoints.LhMain
import ThickPoints.LdMain
import HigherDimLFPP.Field.OscBlock
import HigherDimLFPP.Exist.SupBound

/-!
# The ball bands near a fixed point (for step L8e)

`ae_ball_small`: almost surely the supremum of `|H_n|` over the ball of radius `2^{-n}` about a fixed point `x` is `o(n)`. For the ball kernel the increments satisfy `E (H_n(z) - H_n(w))² ≤ C ‖z - w‖ 2^n`,
so chaining bounds the expected supremum by a constant which does not depend on `n`; then Borell–TIS and Borel–Cantelli.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric
open HigherDimLFPP (bandVec)
open scoped RealInnerProductSpace

namespace ThickPoints.Oh

variable {d : ℕ}

/-- The increments of the ball bands. -/
theorem norm_bandVec_sub_sq_le {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (z w : Space d) :
    ‖bandVec (ballKernel d) a 1 z - bandVec (ballKernel d) a 1 w‖ ^ 2 ≤ (d * 2 ^ d + 2 ^ d) * ‖z - w‖ / a := by
  have hK : IsBandKernel (ballKernel d) := ST.isBandKernel_ballKernel
  set c : ℝ := d * 2 ^ d + 2 ^ d with hc
  have hc0 : 0 ≤ c := by positivity
  have h1 : ‖bandVec (ballKernel d) a 1 z - bandVec (ballKernel d) a 1 w‖ ^ 2 = ∫ t in Ioo a 1, (2 * t⁻¹ - 2 * (overlap (ballKernel d) (t⁻¹ • (z - w)) / t)) := by
    rw [integral_sub ((HigherDimLFPP.integrableOn_inv_Ioo ha 1).const_mul 2) ((ST.integrableOn_overlap hK ha 1 z w).const_mul 2), integral_const_mul, integral_const_mul, norm_sub_sq_real,
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ST.inner_bandVec hK ha, ST.inner_bandVec hK ha, ST.inner_bandVec hK ha]
    simp only [sub_self, smul_zero, ST.overlap_zero hK, one_div]
    ring
  have hcont : ContinuousOn (fun t : ℝ => c * ‖z - w‖ * (t ^ 2)⁻¹) (Icc a 1) := by
    refine continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun t ht => ?_)
    have := ha.trans_le ht.1; positivity
  have h2 : ∫ t in Ioo a 1, (2 * t⁻¹ - 2 * (overlap (ballKernel d) (t⁻¹ • (z - w)) / t)) ≤ ∫ t in Ioo a 1, c * ‖z - w‖ * (t ^ 2)⁻¹ := by
    refine setIntegral_mono_on (((HigherDimLFPP.integrableOn_inv_Ioo ha 1).const_mul 2).sub ((ST.integrableOn_overlap hK ha 1 z w).const_mul 2))
      ((hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self) measurableSet_Ioo fun t ht => ?_
    have ht0 : 0 < t := ha.trans ht.1
    have h3 : 2 * (1 - overlap (ballKernel d) (t⁻¹ • (z - w))) ≤ c * (t⁻¹ * ‖z - w‖) := by
      rw [ST.two_mul_one_sub_overlap hK]
      refine (ST.ballKernel_modulus _).trans (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans_eq ?_) hc0)
      rw [show 2 * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht0.le)]
    calc 2 * t⁻¹ - 2 * (overlap (ballKernel d) (t⁻¹ • (z - w)) / t) = 2 * (1 - overlap (ballKernel d) (t⁻¹ • (z - w))) * t⁻¹ := by ring
      _ ≤ c * (t⁻¹ * ‖z - w‖) * t⁻¹ := mul_le_mul_of_nonneg_right h3 (inv_nonneg.2 ht0.le)
      _ = c * ‖z - w‖ * (t ^ 2)⁻¹ := by field_simp
  have h4 : ∫ t in Ioo a 1, (t ^ 2)⁻¹ = a⁻¹ - 1 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha1]
    have hd : ∀ t ∈ uIcc a 1, HasDerivAt (fun t : ℝ => -t⁻¹) ((t ^ 2)⁻¹) t := fun t ht => by
      rw [uIcc_of_le ha1] at ht
      simpa using (hasDerivAt_inv (ha.trans_le ht.1).ne').fun_neg
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
    · simp; ring
    · refine ContinuousOn.intervalIntegrable (ContinuousOn.inv₀ (by fun_prop) fun t ht => ?_)
      rw [uIcc_of_le ha1] at ht
      have := ha.trans_le ht.1; positivity
  rw [h1]
  refine h2.trans ?_
  rw [integral_const_mul, h4, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}

/-- The constant of the chaining bound. -/
def supConst (d : ℕ) : ℝ := 20 * √5 * √((d * 2 ^ d + 2 ^ d) * √d) * √((d + 1) * 2)

/-- The Gaussian tail of the supremum over the ball of radius `r_n`, with a constant which does not depend on `n`. -/
theorem sup_tail (hW : IsWhiteNoise P W) {n : ℕ} {H : Space d → Ω → ℝ} (hH : IsBand P W (ballKernel d) 0 n H) (x : Space d) {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | ∃ z, ‖z - x‖ ≤ (2 : ℝ)⁻¹ ^ n ∧ supConst d + u ≤ |H z ω|} ≤ 2 * Real.exp (-u ^ 2 / (2 * bandTime n)) := by
  have hprob := hW.isProbabilityMeasure
  set a : ℝ := (2 : ℝ)⁻¹ ^ n with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hH' : HigherDimLFPP.IsBandVersion P W (ballKernel d) a 1 H := by
    have h := hH
    unfold IsBand at h
    rwa [Lh.two_rpow_neg, neg_zero, Real.rpow_zero] at h
  let T := Metric.closedBall x a
  have hTc : CompactSpace T := isCompact_iff_compactSpace.1 (isCompact_closedBall x a)
  have hTn : Nonempty T := ⟨⟨x, Metric.mem_closedBall_self ha0.le⟩⟩
  set c : ℝ := d * 2 ^ d + 2 ^ d with hc
  have hc0 : 0 ≤ c := by positivity
  have hY : IsGaussianProcess (fun (z : T) ω => H z ω) P := (hH'.isGaussianProcess hW).comp_right (fun z : T => (z : Space d))
  have hY0 : ∀ z : T, ∫ ω, H z ω ∂P = 0 := fun z => hH'.integral_eq_zero hW z
  have hYc : ∀ ω, Continuous fun z : T => H z ω := fun ω => (hH'.continuous ω).comp continuous_subtype_val
  have hinc : ∀ z w : T, ∫ ω, (H z ω - H w ω) ^ 2 ∂P ≤ √(c * √d / a) ^ 2 * ‖WithLp.ofLp (z : Space d) - WithLp.ofLp (w : Space d)‖ := fun z w => by
    rw [HigherDimLFPP.Conc.integral_sub_sq_eq hH' hW, Real.sq_sqrt (by positivity)]
    refine (norm_bandVec_sub_sq_le ha0 ha1 _ _).trans ?_
    have h := HigherDimLFPP.Conc.norm_sub_le_sqrt_dim_mul (z : Space d) w
    calc c * ‖(z : Space d) - w‖ / a ≤ c * (√d * ‖WithLp.ofLp (z : Space d) - WithLp.ofLp (w : Space d)‖) / a := by gcongr
      _ = _ := by ring
  have hdiam : ∀ z w : T, ‖WithLp.ofLp (z : Space d) - WithLp.ofLp (w : Space d)‖ ≤ 2 * a := fun z w => by
    refine (HigherDimLFPP.Conc.norm_ofLp_sub_le_norm _ _).trans ?_
    have h1 := Metric.mem_closedBall.1 z.2
    have h2 := Metric.mem_closedBall'.1 w.2
    rw [← dist_eq_norm]
    linarith [dist_triangle (z : Space d) x w]
  have hconst : 20 * √5 * √(c * √d / a) * √((d + 1) * (2 * a)) = supConst d := by
    rw [supConst, mul_assoc, mul_assoc _ (√(c * √d)), ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 2
    field_simp
  have hfin : ∀ (m : ℕ) (t : Fin (m + 1) → T), ∫ ω, (⨆ i, H (t i) ω) ∂P ≤ supConst d := fun m t => by
    rw [← hconst]
    exact LQGMetric.SupTail.integral_iSup_family_le hY hY0 (Nat.succ_pos m) t (fun z => WithLp.ofLp (z : Space d)) (Real.sqrt_nonneg _) (fun i j => hdiam _ _) (fun i j => hinc _ _)
  have hnY : IsGaussianProcess (fun (z : T) ω => -H z ω) P := LQGMetric.SupTail.isGaussianProcess_neg hY
  have hfin' : ∀ (m : ℕ) (t : Fin (m + 1) → T), ∫ ω, (⨆ i, -H (t i) ω) ∂P ≤ supConst d := fun m t => by
    rw [← hconst]
    refine LQGMetric.SupTail.integral_iSup_family_le hnY (fun z => by rw [integral_neg, hY0, neg_zero]) (Nat.succ_pos m) t (fun z => WithLp.ofLp (z : Space d)) (Real.sqrt_nonneg _)
      (fun i j => hdiam _ _) (fun i j => ?_)
    have e : ∀ ω, (-H (t i) ω - -H (t j) ω) ^ 2 = (H (t i) ω - H (t j) ω) ^ 2 := fun ω => by ring
    simp_rw [e]
    exact hinc _ _
  obtain ⟨hi, hM⟩ := LQGMetric.SupTail.integrable_iSup_of_continuous hY hYc hfin
  obtain ⟨hi', hM'⟩ := LQGMetric.SupTail.integrable_iSup_of_continuous hnY (fun ω => (hYc ω).neg) hfin'
  have hvar : ∀ z : T, Var[fun ω => H z ω; P] ≤ √(bandTime n) ^ 2 := fun z => by
    have h1 := ST.covariance_isBand ST.isBandKernel_ballKernel hW hH (z : Space d) z
    rw [ST.bandCov_self ST.isBandKernel_ballKernel n.cast_nonneg, covariance_self (hH'.measurable _).aemeasurable, sub_zero] at h1
    rw [Real.sq_sqrt (Lh.bandTime_nonneg n)]
    exact h1.le
  have h := LQGMetric.SupTail.tail_iSup_abs_le hY hY0 hYc hi hi' hM hM' hvar hu
  rw [Real.sq_sqrt (Lh.bandTime_nonneg n)] at h
  refine (measureReal_mono ?_).trans h
  rintro ω ⟨z, hz, hzu⟩
  have hb : BddAbove (range fun z : T => |H z ω|) := (isCompact_range (hYc ω).abs).bddAbove
  exact hzu.trans (le_ciSup hb ⟨z, mem_closedBall_iff_norm.2 hz⟩)

/-- **The ball bands near a fixed point**: `sup_{‖z - x‖ ≤ r_n} |H_n(z)| = o(n)` almost surely. -/
theorem ae_ball_small (hW : IsWhiteNoise P W) {H : ℕ → Space d → Ω → ℝ} (hH : IsBandSequence P W (ballKernel d) H) (x : Space d) :
    ∀ᵐ ω ∂P, ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ z, ‖z - x‖ ≤ (2 : ℝ)⁻¹ ^ n → |H n z ω| ≤ δ * n := by
  have hprob := hW.isProbabilityMeasure
  have key : ∀ m : ℕ, ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ z, ‖z - x‖ ≤ (2 : ℝ)⁻¹ ^ n → |H n z ω| ≤ supConst d + 1 / ((m : ℝ) + 1) * n := by
    intro m
    set δ : ℝ := 1 / ((m : ℝ) + 1) with hδ
    have hδ0 : 0 < δ := by positivity
    have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hs : Summable fun n : ℕ => 2 * Real.exp (n * -(δ ^ 2 / (2 * Real.log 2))) :=
      (Real.summable_exp_nat_mul_iff.2 (neg_lt_zero.2 (by positivity))).mul_left 2
    have hle : ∀ n : ℕ, P {ω | ∃ z, ‖z - x‖ ≤ (2 : ℝ)⁻¹ ^ n ∧ supConst d + δ * n ≤ |H n z ω|} ≤ ENNReal.ofReal (2 * Real.exp (n * -(δ ^ 2 / (2 * Real.log 2)))) := fun n => by
      rw [← ofReal_measureReal]
      refine ENNReal.ofReal_le_ofReal ((sup_tail hW (hH n) x (by positivity)).trans_eq ?_)
      congr 2
      rcases Nat.eq_zero_or_pos n with h | h
      · simp [h]
      · have : (n : ℝ) ≠ 0 := by positivity
        rw [bandTime]; field_simp
    filter_upwards [ae_eventually_notMem (ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hle))] with ω hω
    filter_upwards [hω] with n hn z hz
    by_contra h
    exact hn ⟨z, hz, (not_le.1 h).le⟩
  filter_upwards [ae_all_iff.2 key] with ω h δ hδ
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hδ)
  filter_upwards [h m, (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hδ)).eventually_ge_atTop (supConst d)] with n h1 h2 z hz
  have h3 := mul_le_mul_of_nonneg_right hm.le (n.cast_nonneg (α := ℝ))
  linarith [h1 z hz]

end ThickPoints.Oh
