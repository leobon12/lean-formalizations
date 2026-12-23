import PositiveQMetric.Field.WhiteNoise
import HigherDimLQGMetric.KernelIndep.GenericSup

/-!
# Suprema of white-noise fields with small variance (for Lemma 13.5, `lem:smoothing`)

If the kernel vectors `v_n` satisfy `‖v_n(z)‖² ≤ D (1+t_n) 2^{-t_n/4}` and `‖v_n(z) - v_n(w)‖ ≤ Λ (2^{t_n})^{d+1} ‖z-w‖` on bounded sets, `t_n ≥ n`, then the
fields tend to `0` uniformly on boxes, almost surely.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.Osc (box)
open HigherDimLFPP.SupB (supMean)

namespace NonposCharge.Proofs.S08Smo

variable {d : ℕ}

/-! ### Projection to a box -/

/-- The projection to `[-R,R]^d`. -/
def clamp (R : ℝ) (z : Space d) : Space d := WithLp.toLp 2 fun i => max (-R) (min R (z i))

theorem clamp_apply (R : ℝ) (z : Space d) (i : Fin d) : clamp R z i = max (-R) (min R (z i)) := rfl

theorem norm_clamp_sub_le (R : ℝ) (z w : Space d) : ‖clamp R z - clamp R w‖ ≤ ‖z - w‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  simp only [PiLp.sub_apply, clamp_apply, Real.norm_eq_abs]
  have h1 : |max (-R) (min R (z i)) - max (-R) (min R (w i))| ≤ |min R (z i) - min R (w i)| := by
    rw [max_comm (-R), max_comm (-R)]; exact abs_max_sub_max_le_abs _ _ _
  have h2 : |min R (z i) - min R (w i)| ≤ |z i - w i| := by
    rw [min_comm R, min_comm R]
    simpa using abs_min_sub_min_le_max (z i) R (w i) R
  exact h1.trans h2

theorem continuous_clamp (R : ℝ) : Continuous (clamp R : Space d → Space d) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun z w => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
  exact norm_clamp_sub_le R z w

theorem norm_clamp_le {R : ℝ} (hR : 0 ≤ R) (z : Space d) : ‖clamp R z‖ ≤ √(d : ℝ) * R := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  refine (Finset.sum_le_card_nsmul _ _ (R ^ 2) fun i _ => ?_).trans (by simp)
  rw [Real.norm_eq_abs, sq_abs, clamp_apply]
  refine sq_le_sq' (le_max_left _ _) (max_le (by linarith) (min_le_left _ _))

theorem clamp_of_mem {R : ℝ} {z : Space d} (hz : z ∈ box (0 : Space d) R) : clamp R z = z := by
  ext i
  have := abs_le.1 (hz i)
  simp only [PiLp.zero_apply, sub_zero] at this
  rw [clamp_apply, min_eq_right this.2, max_eq_right this.1]

/-! ### Limits -/

theorem tendsto_poly_mul (k : ℕ) {c : ℝ} (hc : 0 < c) : Tendsto (fun t : ℝ => (1 + t) ^ k * (2 : ℝ) ^ (-(c * t))) atTop (𝓝 0) := by
  have h1 : 0 < Real.log 2 * c := mul_pos (Real.log_pos one_lt_two) hc
  have h2 := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero k _ h1).comp (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)).const_mul
    (Real.exp (Real.log 2 * c))
  rw [mul_zero] at h2
  refine h2.congr fun t => ?_
  simp only [Function.comp_apply, id_eq, Real.rpow_natCast]
  rw [Real.rpow_def_of_pos two_pos, mul_left_comm, ← Real.exp_add]
  congr 2; ring

/-- The variance bound. -/
def vb (D t : ℝ) : ℝ := D * ((1 + t) * (2 : ℝ) ^ (-(1 / 4 * t)))

theorem tendsto_vb_mul {D : ℝ} (E : ℝ) : Tendsto (fun t => E * (1 + t) * vb D t) atTop (𝓝 0) := by
  have h := (tendsto_poly_mul 2 (c := 1 / 4) (by norm_num)).const_mul (E * D)
  rw [mul_zero] at h
  exact h.congr fun t => by rw [vb]; ring

/-- The bound of the increments. -/
def lb (Λ t : ℝ) : ℝ := Λ ^ 2 * (2 : ℝ) ^ (-(2 * t))

theorem tendsto_lb_mul (Λ E : ℝ) : Tendsto (fun t : ℝ => E * (1 + t) * lb Λ t) atTop (𝓝 0) := by
  have h := (tendsto_poly_mul 1 (c := 2) (by norm_num)).const_mul (E * Λ ^ 2)
  rw [mul_zero] at h
  exact h.congr fun t => by rw [lb]; ring

/-- The bound of the supremum. -/
def mb (d : ℕ) (D Λ E t : ℝ) : ℝ := supMean d (lb Λ t) (vb D t) (E * (1 + t) - 1) + √(2 * vb D t * t)

theorem supMean_le (d : ℕ) {L V E t : ℝ} (hL : 0 ≤ L) (hE : 0 ≤ E) (ht : 0 ≤ t) :
    supMean d L V (E * (1 + t) - 1) ≤ 2 * √(E / 2 * (1 + t) * V) + 40 * √5 * √(d : ℝ) * √(√(d : ℝ) * (d + 1) * (1 + t) * L) +
      2 * √(E * (Real.pi ^ 2 * √(d : ℝ) ^ 2 / 8) * (1 + t) * L) := by
  rw [supMean, HigherDimLFPP.Osc.blockConst, add_sub_cancel]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_of_eq (by ring))) (by norm_num)
  · have h6 : 0 ≤ √(d : ℝ) * (d + 1) * L := by positivity
    have h7 : √(L * √(d : ℝ) * (d + 1)) ≤ √(√(d : ℝ) * (d + 1) * (1 + t) * L) := Real.sqrt_le_sqrt (by nlinarith [mul_nonneg h6 ht])
    calc _ = 40 * √5 * √(d : ℝ) * √(L * √(d : ℝ) * (d + 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h7 (by positivity)
  · rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_of_eq (by ring))) (by norm_num)

theorem tendsto_const_sqrt (c : ℝ) {f : ℝ → ℝ} (h : Tendsto f atTop (𝓝 0)) : Tendsto (fun t => c * √(f t)) atTop (𝓝 0) := by
  have h1 := ((Real.continuous_sqrt.tendsto 0).comp h).const_mul c
  rw [Real.sqrt_zero, mul_zero] at h1
  exact h1

theorem tendsto_mb {D Λ E : ℝ} (hD : 0 ≤ D) (hE : 0 ≤ E) : Tendsto (mb d D Λ E) atTop (𝓝 0) := by
  have h5 := (((tendsto_const_sqrt 2 (tendsto_vb_mul (D := D) (E / 2))).add
    (tendsto_const_sqrt (40 * √5 * √(d : ℝ)) (tendsto_lb_mul Λ (√(d : ℝ) * (d + 1))))).add
    (tendsto_const_sqrt 2 (tendsto_lb_mul Λ (E * (Real.pi ^ 2 * √(d : ℝ) ^ 2 / 8))))).add (tendsto_const_sqrt 1 (tendsto_vb_mul (D := D) 2))
  simp only [add_zero] at h5
  refine squeeze_zero' (Eventually.of_forall fun t => ?_) ?_ h5
  · rw [mb, supMean]
    have := HigherDimLFPP.Osc.blockConst_nonneg d (L := lb Λ t) (Real.sqrt_nonneg (d : ℝ))
    positivity
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hv : 0 ≤ vb D t := by unfold vb; positivity
    have hl : 0 ≤ lb Λ t := by unfold lb; positivity
    rw [mb, one_mul]
    exact add_le_add (supMean_le d hl hE ht) (Real.sqrt_le_sqrt (by nlinarith))

/-- The number of points of the grid. -/
theorem exists_log_bound (d : ℕ) {R : ℝ} (hR : 0 ≤ R) : ∃ E : ℝ, 0 ≤ E ∧ ∀ t : ℝ, 0 ≤ t →
    d * Real.log (2 * R / ((2 : ℝ) ^ t) ^ (-((d : ℤ) + 2)) + 1) ≤ E * (1 + t) - 1 := by
  have h0 : 0 ≤ Real.log (2 * R + 1) := Real.log_nonneg (by linarith)
  refine ⟨d * Real.log (2 * R + 1) + d * (d + 2) + 1, by positivity, fun t ht => ?_⟩
  have hq : 1 ≤ (2 : ℝ) ^ t := Real.one_le_rpow one_le_two ht
  have h1 : 2 * R / ((2 : ℝ) ^ t) ^ (-((d : ℤ) + 2)) + 1 ≤ (2 * R + 1) * ((2 : ℝ) ^ t) ^ (d + 2) := by
    rw [zpow_neg, div_inv_eq_mul, show ((2 : ℝ) ^ t) ^ ((d : ℤ) + 2) = ((2 : ℝ) ^ t) ^ (d + 2) by exact_mod_cast rfl]
    nlinarith [one_le_pow₀ hq (n := d + 2)]
  have h2 : Real.log (2 * R / ((2 : ℝ) ^ t) ^ (-((d : ℤ) + 2)) + 1) ≤ Real.log (2 * R + 1) + (d + 2) * t := by
    refine (Real.log_le_log (by positivity) h1).trans ?_
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_rpow two_pos]
    push_cast
    have h3 : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
    have h4 : t * Real.log 2 ≤ t := mul_le_of_le_one_right ht h3
    have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ d + 2)
    linarith
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h6 := mul_le_mul_of_nonneg_left h2 hd
  nlinarith [mul_nonneg (mul_nonneg hd h0) ht, mul_nonneg hd (by positivity : (0 : ℝ) ≤ d + 2)]

/-! ### The fields -/

variable [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}

/-- One field. -/
theorem field_tail (hW : IsWhiteNoise P W) {v : Space d → WhiteNoiseIndex d} {X : Space d → Ω → ℝ} (hXc : ∀ ω, Continuous fun z => X z ω)
    (hXm : ∀ z, Measurable (X z)) (hX : ∀ z, X z =ᵐ[P] W (v z)) {R : ℝ} (hR : 0 ≤ R) {D Λ E t : ℝ} (hD : 0 < D) (hΛ : 0 < Λ) (ht : 0 ≤ t)
    (hE : d * Real.log (2 * R / ((2 : ℝ) ^ t) ^ (-((d : ℤ) + 2)) + 1) ≤ E * (1 + t) - 1)
    (h1 : ∀ z, ‖z‖ ≤ √(d : ℝ) * R → ‖v z‖ ^ 2 ≤ vb D t)
    (h2 : ∀ z w, ‖z‖ ≤ √(d : ℝ) * R → ‖w‖ ≤ √(d : ℝ) * R → ‖v z - v w‖ ≤ Λ * ((2 : ℝ) ^ t) ^ (d + 1) * ‖z - w‖) :
    P {ω | mb d D Λ E t ≤ ⨆ z : box (0 : Space d) R, |X z ω|} ≤ ENNReal.ofReal (2 * Real.exp (-t)) := by
  have hq : 0 < (2 : ℝ) ^ t := by positivity
  have hv : 0 < vb D t := by unfold vb; positivity
  have h := vecSup_tail hW (fun z => v (clamp R z)) (L := lb Λ t) (V := vb D t) (a := ((2 : ℝ) ^ t) ^ (-((d : ℤ) + 2)))
    (zpow_pos hq _) (by unfold lb; positivity) hv (fun z => h1 _ (norm_clamp_le hR z)) (fun z w => ?_)
    (X := fun z => X (clamp R z)) (fun ω => (hXc ω).comp (continuous_clamp R)) (fun z => hXm _) (fun z => hX _) 0 hR
    (u := √(2 * vb D t * t)) (Real.sqrt_nonneg _)
  · have e1 : -√(2 * vb D t * t) ^ 2 / (2 * vb D t) = -t := by
      rw [Real.sq_sqrt (by positivity)]; field_simp
    rw [e1] at h
    refine (measure_mono fun ω hω => ?_).trans h
    have e2 : (⨆ z : box (0 : Space d) R, |X (clamp R z) ω|) = ⨆ z : box (0 : Space d) R, |X z ω| :=
      iSup_congr fun z => by rw [clamp_of_mem z.2]
    simp only [mem_ofPred_eq] at hω ⊢
    rw [e2]
    exact (add_le_add (HigherDimLFPP.SupB.supMean_mono d le_rfl hE) le_rfl).trans hω
  · have h3 := (h2 _ _ (norm_clamp_le hR z) (norm_clamp_le hR w)).trans
      (mul_le_mul_of_nonneg_left (norm_clamp_sub_le R z w) (by positivity))
    refine (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans (le_of_eq ?_)
    have e3 : (2 : ℝ) ^ (-(2 * t)) = (((2 : ℝ) ^ t) ^ 2)⁻¹ := by
      rw [Real.rpow_neg (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 2; push_cast; ring
    have e4 : ((2 : ℝ) ^ t) ^ (-((d : ℤ) + 2)) = (((2 : ℝ) ^ t) ^ (d + 2))⁻¹ := by
      rw [zpow_neg]; congr 1
    rw [lb, e3, e4]
    field_simp
    ring

/-- **Uniform convergence on a box.** -/
theorem ae_box_tendsto (hW : IsWhiteNoise P W) {v : ℕ → Space d → WhiteNoiseIndex d} {X : ℕ → Space d → Ω → ℝ}
    (hXc : ∀ n ω, Continuous fun z => X n z ω) (hXm : ∀ n z, Measurable (X n z)) (hX : ∀ n z, X n z =ᵐ[P] W (v n z)) {t : ℕ → ℝ}
    (ht : ∀ n : ℕ, (n : ℝ) ≤ t n) {R : ℝ} (hR : 0 ≤ R) {D Λ : ℝ} (hD : 0 < D) (hΛ : 0 < Λ)
    (h1 : ∀ n, 1 ≤ n → ∀ z, ‖z‖ ≤ √(d : ℝ) * R → ‖v n z‖ ^ 2 ≤ vb D (t n))
    (h2 : ∀ n, ∀ z w, ‖z‖ ≤ √(d : ℝ) * R → ‖w‖ ≤ √(d : ℝ) * R → ‖v n z - v n w‖ ≤ Λ * ((2 : ℝ) ^ t n) ^ (d + 1) * ‖z - w‖) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z ∈ box (0 : Space d) R, |X n z ω| < ε := by
  obtain ⟨E, hE0, hE⟩ := exists_log_bound d hR
  have ht0 : ∀ n, 0 ≤ t n := fun n => (Nat.cast_nonneg n).trans (ht n)
  have htt : Tendsto t atTop atTop := tendsto_atTop_mono ht tendsto_natCast_atTop_atTop
  have hm := (tendsto_mb (d := d) (Λ := Λ) hD.le hE0).comp htt
  have hs : ∑' n, P {ω | 1 ≤ n ∧ mb d D Λ E (t n) ≤ ⨆ z : box (0 : Space d) R, |X n z ω|} ≠ ⊤ := by
    have h3 : Summable fun n : ℕ => 2 * Real.exp (-(n : ℝ)) := Real.summable_exp_neg_nat.mul_left 2
    refine ne_top_of_le_ne_top h3.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun n => ?_)
    by_cases hn : 1 ≤ n
    · simp only [hn, true_and]
      refine (field_tail hW (hXc n) (hXm n) (hX n) hR hD hΛ (ht0 n) (hE _ (ht0 n)) (h1 n hn) (h2 n)).trans (ENNReal.ofReal_le_ofReal ?_)
      have := Real.exp_le_exp.2 (neg_le_neg (ht n))
      linarith
    · simp [hn]
  filter_upwards [ae_eventually_notMem hs] with ω hω ε hε
  filter_upwards [hω, hm.eventually (gt_mem_nhds hε), eventually_ge_atTop 1] with n h3 h4 h5 z hz
  have h6 : (⨆ z : box (0 : Space d) R, |X n z ω|) < mb d D Λ E (t n) := by
    by_contra h; exact h3 ⟨h5, not_lt.1 h⟩
  have : CompactSpace (box (0 : Space d) R) := isCompact_iff_compactSpace.1 (HigherDimLFPP.Osc.isCompact_box _ R)
  have h7 : BddAbove (range fun z : box (0 : Space d) R => |X n z ω|) :=
    (isCompact_range ((hXc n ω).comp continuous_subtype_val).abs).bddAbove
  exact ((le_ciSup h7 ⟨z, hz⟩).trans_lt h6).trans h4

end NonposCharge.Proofs.S08Smo
