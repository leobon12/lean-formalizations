import ThickPoints.QgSlabs
import ThickPoints.StatementCheckKernel

/-!
# Step M11: part (c) and the theorem `main_M11`

* `inner_pVec`: `⟨p^lam_u, p^lam_v⟩ = (log S/log lam) ∫_{1/lam}^1 q((u-v,0)/s) ds/s`, by the substitution `s ↦ s^θ`, `θ = log lam/log S`;
* `exists_norm_pVec_sub_le`: `‖p^lam_u - p_u‖ ≤ C log(lam/S)`: with `s' = s e^{-x}`, `0 ≤ x ≤ log(lam/S) ≤ log 2`, a pointwise bound.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set Metric
open PositiveQMetric
open scoped ENNReal RealInnerProductSpace

namespace ThickPoints.Qg

variable {d m : ℕ} {S lam : ℝ}

/-! ### The covariance of `p^lam` -/

theorem weight_p (hS : 1 < S) {s : ℝ} (hs : s ∈ Ioo S⁻¹ 1) : wP d S lam s * wP d S lam s * scP S lam s ^ d = s⁻¹ := by
  have h0 : 0 < s := (inv_pos.2 (one_pos.trans hS)).trans hs.1
  have h1 : 0 < scP S lam s := Real.rpow_pos_of_pos h0 _
  have e1 : s ^ (-(1 / 2) : ℝ) * s ^ (-(1 / 2) : ℝ) = s⁻¹ := by rw [← Real.rpow_add h0, ← Real.rpow_neg_one]; norm_num
  have e2 : scP S lam s ^ (-(d : ℝ) / 2) * scP S lam s ^ (-(d : ℝ) / 2) * scP S lam s ^ d = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add h1, ← Real.rpow_add h1, ← Real.rpow_zero (scP S lam s)]
    congr 1; ring
  calc _ = (s ^ (-(1 / 2) : ℝ) * s ^ (-(1 / 2) : ℝ)) * (scP S lam s ^ (-(d : ℝ) / 2) * scP S lam s ^ (-(d : ℝ) / 2) * scP S lam s ^ d) := by rw [wP]; ring
    _ = s⁻¹ := by rw [e1, e2, mul_one]

theorem image_scP (hS : 1 < S) (h : S ≤ lam) : scP S lam '' Ioo S⁻¹ 1 = Ioo lam⁻¹ 1 := by
  have hl : 1 < lam := hS.trans_le h
  have hθ : 0 < Real.log lam / Real.log S := div_pos (Real.log_pos hl) (Real.log_pos hS)
  ext t
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨(scale_bounds hS h hs).1, (scale_bounds hS h hs).2.trans_lt hs.2⟩
  · intro ht
    have h0 : 0 < t := (inv_pos.2 (one_pos.trans hl)).trans ht.1
    refine ⟨t ^ (Real.log lam / Real.log S)⁻¹, ⟨?_, Real.rpow_lt_one h0.le ht.2 (inv_pos.2 hθ)⟩, ?_⟩
    · have h2 : lam⁻¹ ^ (Real.log lam / Real.log S)⁻¹ = S⁻¹ := by
        rw [Real.rpow_def_of_pos (inv_pos.2 (one_pos.trans hl)), Real.log_inv, inv_div, neg_mul, mul_div_cancel₀ _ (Real.log_pos hl).ne', Real.exp_neg, Real.exp_log (one_pos.trans hS)]
      rw [← h2]
      exact Real.rpow_lt_rpow (inv_nonneg.2 (one_pos.trans hl).le) ht.1 (inv_pos.2 hθ)
    · rw [scP, ← Real.rpow_mul h0.le, inv_mul_cancel₀ hθ.ne', Real.rpow_one]

/-- `∫_{1/lam}^1 F(t) dt/t = θ ∫_{1/S}^1 F(s^θ) ds/s`. -/
theorem integral_scP (hS : 1 < S) (h : S ≤ lam) (F : ℝ → ℝ) : ∫ t in Ioo lam⁻¹ 1, F t / t = Real.log lam / Real.log S * ∫ s in Ioo S⁻¹ 1, s⁻¹ * F (scP S lam s) := by
  have hθ : 0 < Real.log lam / Real.log S := one_pos.trans_le (one_le_exponent hS h)
  have hpos : ∀ s ∈ Ioo S⁻¹ (1 : ℝ), 0 < s := fun s hs => (inv_pos.2 (one_pos.trans hS)).trans hs.1
  have hd : ∀ s ∈ Ioo S⁻¹ (1 : ℝ), HasDerivWithinAt (scP S lam) (Real.log lam / Real.log S * s ^ (Real.log lam / Real.log S - 1)) (Ioo S⁻¹ 1) s :=
    fun s hs => (Real.hasDerivAt_rpow_const (Or.inl (hpos s hs).ne')).hasDerivWithinAt
  have hi : InjOn (scP S lam) (Ioo S⁻¹ 1) := fun s hs t ht e => (Real.rpow_left_inj (hpos s hs).le (hpos t ht).le hθ.ne').1 e
  rw [← image_scP hS h, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hi, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  have h0 := hpos s hs
  have h1 : s ^ (Real.log lam / Real.log S - 1) = scP S lam s * s⁻¹ := by rw [Real.rpow_sub_one h0.ne', div_eq_mul_inv, scP]
  have h2 : 0 < scP S lam s := Real.rpow_pos_of_pos h0 _
  simp only [smul_eq_mul]
  rw [abs_of_nonneg (mul_nonneg hθ.le (Real.rpow_nonneg h0.le _)), h1]
  field_simp

/-- **M11 (c), the covariance.** -/
theorem inner_pVec (hS : 1 < S) (h : S ≤ lam) (u v : Space m) :
    ⟪pVec S lam u, pVec S lam v⟫ = Real.log S / Real.log lam * ∫ s in Ioo lam⁻¹ 1, overlap (kern (m + 1)) (s⁻¹ • (pt u 0 - pt v 0)) / s := by
  rw [integral_scP hS h fun t => overlap (kern (m + 1)) (t⁻¹ • (pt u 0 - pt v 0)), ← mul_assoc,
    show Real.log S / Real.log lam * (Real.log lam / Real.log S) = 1 by
      have h1 := (Real.log_pos hS).ne'
      have h2 := (Real.log_pos (hS.trans_le h)).ne'
      field_simp, one_mul, pVec_eq, pVec_eq, inner_slab (adm_p hS h) (adm_p hS h)]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  rw [weight_p hS hs]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)

/-- `‖k_x‖² = log S`. -/
theorem norm_kVec_sq (hS : 1 < S) (x : Space d) : ‖kVec S x‖ ^ 2 = Real.log S := by
  have h0 : 0 < S⁻¹ := inv_pos.2 (one_pos.trans hS)
  have h1 : S⁻¹ ≤ 1 := (inv_lt_one_of_one_lt₀ hS).le
  rw [← real_inner_self_eq_norm_sq, kVec, ST.inner_bandVec isBandKernel_kern h0]
  simp only [sub_self, smul_zero, ST.overlap_zero isBandKernel_kern, one_div]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h1, integral_inv_of_pos h0 one_pos, one_div, inv_inv]

/-! ### `p^lam` is close to `p` -/

/-- `s' = s e^{-x}` with `0 ≤ x ≤ log(lam/S)`. -/
theorem scP_eq (hS : 1 < S) (h : S ≤ lam) {s : ℝ} (hs : s ∈ Ioo S⁻¹ 1) : ∃ x, 0 ≤ x ∧ x ≤ Real.log (lam / S) ∧ scP S lam s = s * Real.exp (-x) := by
  have hS0 : 0 < S := one_pos.trans hS
  have h0 : 0 < s := (inv_pos.2 hS0).trans hs.1
  have hl := Real.log_pos hS
  have h1 := one_le_exponent hS h
  have h2 : Real.log s ≤ 0 := Real.log_nonpos h0.le hs.2.le
  have h3 : -Real.log s ≤ Real.log S := by
    have := Real.log_le_log (inv_pos.2 hS0) hs.1.le
    rw [Real.log_inv] at this; linarith
  refine ⟨(Real.log lam / Real.log S - 1) * -Real.log s, mul_nonneg (by linarith) (by linarith), ?_, ?_⟩
  · refine (mul_le_mul_of_nonneg_left h3 (by linarith)).trans_eq ?_
    rw [Real.log_div (hS0.trans_le h).ne' hS0.ne', sub_mul, div_mul_cancel₀ _ hl.ne', one_mul]
  · rw [scP, Real.rpow_def_of_pos h0]
    nth_rewrite 2 [← Real.exp_log h0]
    rw [← Real.exp_add]; congr 1; ring

theorem exp_sub_one_le {x X : ℝ} (hx : 0 ≤ x) (hX : x ≤ X) : |Real.exp x - 1| ≤ x * Real.exp X := by
  have h1 := Real.add_one_le_exp (-x)
  rw [abs_of_nonneg (by linarith [Real.add_one_le_exp x])]
  have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h3 : Real.exp x - 1 ≤ x * Real.exp x := by nlinarith [Real.exp_pos x]
  exact h3.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hX) hx)

variable (d) in
/-- The pointwise bound. -/
theorem exists_pointwise (hS : 1 < S) : ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℝ, S ≤ lam → lam ≤ 2 * S → ∀ s ∈ Ioo S⁻¹ (1 : ℝ), ∀ z : Space d,
    |wP d S lam s * kern d ((scP S lam s)⁻¹ • z) - wK d s * kern d (s⁻¹ • z)| ≤ C * Real.log (lam / S) := by
  obtain ⟨L, hL0, hL⟩ := exists_lipschitz_kern (d := d)
  obtain ⟨M, hM0, hM⟩ := exists_bound_kern (d := d)
  have hS0 : 0 < S := one_pos.trans hS
  set E := Real.exp ((d : ℝ) / 2 * Real.log 2)
  have hE : 0 < E := Real.exp_pos _
  refine ⟨S ^ (((d : ℝ) + 1) / 2) * ((d : ℝ) / 2 * E * M + L * (S * 2)), by positivity, fun lam h h2 s hs z => ?_⟩
  have h0 : 0 < s := (inv_pos.2 hS0).trans hs.1
  obtain ⟨x, hx0, hx, e⟩ := scP_eq hS h hs
  have hX : 0 ≤ Real.log (lam / S) := hx0.trans hx
  have hx2 : x ≤ Real.log 2 := hx.trans (Real.log_le_log (div_pos (hS0.trans_le h) hS0) ((div_le_iff₀ hS0).2 h2))
  have hw : wP d S lam s = wK d s * Real.exp ((d : ℝ) / 2 * x) := by
    rw [wP, e, Real.mul_rpow h0.le (Real.exp_pos _).le, ← Real.exp_mul, ← mul_assoc, ← Real.rpow_add h0, wK]
    congr 2 <;> ring
  have hinv : (scP S lam s)⁻¹ = s⁻¹ * Real.exp x := by rw [e, mul_inv, Real.exp_neg, inv_inv]
  have hwK : |wK d s| ≤ S ^ (((d : ℝ) + 1) / 2) := abs_rpow_le hS hs (by positivity)
  have hR : 0 ≤ S ^ (((d : ℝ) + 1) / 2) * ((d : ℝ) / 2 * E * M + L * (S * 2)) * Real.log (lam / S) := by positivity
  rcases le_total 1 ‖s⁻¹ • z‖ with hz | hz
  · have h3 : 1 ≤ ‖(scP S lam s)⁻¹ • z‖ := by
      rw [hinv, mul_comm, mul_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp hx0) hz
    rw [kern_eq_zero h3, kern_eq_zero hz, mul_zero, mul_zero, sub_zero, abs_zero]; exact hR
  · have a1 : |Real.exp ((d : ℝ) / 2 * x) - 1| ≤ (d : ℝ) / 2 * E * Real.log (lam / S) := by
      refine (exp_sub_one_le (mul_nonneg (by positivity) hx0) (mul_le_mul_of_nonneg_left hx2 (by positivity))).trans ?_
      calc (d : ℝ) / 2 * x * E ≤ (d : ℝ) / 2 * Real.log (lam / S) * E := by gcongr
        _ = _ := by ring
    have a2 : |kern d ((scP S lam s)⁻¹ • z) - kern d (s⁻¹ • z)| ≤ L * (S * 2) * Real.log (lam / S) := by
      refine (hL _ _).trans ?_
      have h4 : (scP S lam s)⁻¹ • z - s⁻¹ • z = (Real.exp x - 1) • s⁻¹ • z := by rw [hinv, sub_smul, one_smul, mul_comm, mul_smul]
      have h5 := exp_sub_one_le hx0 hx2
      rw [Real.exp_log two_pos] at h5
      rw [h4, norm_smul, Real.norm_eq_abs, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hL0
      calc |Real.exp x - 1| * ‖s⁻¹ • z‖ ≤ x * 2 * 1 := mul_le_mul h5 hz (norm_nonneg _) (by positivity)
        _ ≤ Real.log (lam / S) * 2 * S := by gcongr
        _ = _ := by ring
    have e3 : wP d S lam s * kern d ((scP S lam s)⁻¹ • z) - wK d s * kern d (s⁻¹ • z) =
        wK d s * ((Real.exp ((d : ℝ) / 2 * x) - 1) * kern d ((scP S lam s)⁻¹ • z) + (kern d ((scP S lam s)⁻¹ • z) - kern d (s⁻¹ • z))) := by rw [hw]; ring
    rw [e3, abs_mul, mul_assoc]
    refine mul_le_mul hwK ((abs_add_le _ _).trans ?_) (abs_nonneg _) (by positivity)
    rw [abs_mul]
    calc _ ≤ (d : ℝ) / 2 * E * Real.log (lam / S) * M + L * (S * 2) * Real.log (lam / S) := add_le_add (mul_le_mul a1 (hM _) (abs_nonneg _) (by positivity)) a2
      _ = _ := by ring

/-- **M11 (c), the distance.** -/
theorem exists_norm_pVec_sub_le (hS : 1 < S) : ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℝ, S ≤ lam → lam ≤ 2 * S → ∀ u : Space m, ‖pVec S lam u - kVec S (pt u 0)‖ ≤ C * Real.log (lam / S) := by
  obtain ⟨C, hC0, hC⟩ := exists_pointwise (m + 1) hS
  refine ⟨C * √(volume.real (box S (0 : Space (m + 1)))), by positivity, fun lam h h2 u => ?_⟩
  have hX : 0 ≤ Real.log (lam / S) := Real.log_nonneg ((one_le_div (one_pos.trans hS)).2 h)
  refine (norm_sub_le_of_ae (coeFn_pVec hS h u) (coeFn_kVec hS _) (measurableSet_box (pt u 0)) (volume_box_ne_top _) (mul_nonneg hC0 hX) (fun p hp => ?_)
    fun p hp => ⟨slab_eq_zero (adm_p hS h) hp, slab_eq_zero (adm_k hS) hp⟩).trans_eq ?_
  · have hs := (mem_prod.1 hp).1
    rw [slab_of_mem hs, slab_of_mem hs]
    exact hC lam h h2 _ hs _
  · rw [volume_real_box]; ring

/-! ### The theorem -/

/-- `K_d(x) = κ(|x|²)` with `κ` of class `C⁵`, zero on `[1,∞)`. -/
theorem exists_profile (d : ℕ) : ∃ κ : ℝ → ℝ, ContDiff ℝ 5 κ ∧ (∀ q, 1 ≤ q → κ q = 0) ∧ ∀ x, kern d x = κ (‖x‖ ^ 2) := by
  refine ⟨fun q => (√(∫ y, profile d y ^ 2))⁻¹ * max 0 (1 - q) ^ 6, ?_, fun q hq => ?_, fun x => rfl⟩
  · have h := (contDiff_maxPow 5).comp (contDiff_const.sub contDiff_id : ContDiff ℝ (5 : ℕ) fun q : ℝ => 1 - q)
    exact contDiff_const.mul (by exact_mod_cast h)
  · simp only
    rw [max_eq_left (by linarith), zero_pow (by norm_num), mul_zero]

/-- **M11: the kernel and the flat vectors.** -/
theorem main_M11 : StM11 := by
  refine ⟨fun d _ => ⟨isBandKernel_kern, exists_profile d⟩, fun m S _ hS => ?_⟩
  obtain ⟨C₁, h1, hC₁⟩ := exists_lipschitz_gVec (m := m) hS
  obtain ⟨C₂, h2, hC₂⟩ := exists_norm_pVec_sub_le (m := m) hS
  refine ⟨sigma m S, max C₁ C₂, sigma_pos hS, fun u v => ⟨inner_kVec_gVec hS u v, norm_gVec hS u, ?_, inner_gVec_far hS⟩, fun lam h h' u v => ⟨?_, inner_pVec hS h u v⟩⟩
  · exact (hC₁ u v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · exact (hC₂ lam h h' u).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.log_nonneg ((one_le_div (one_pos.trans hS)).2 h)))

end ThickPoints.Qg
