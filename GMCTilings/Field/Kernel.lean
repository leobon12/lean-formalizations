import Mathlib

/-!
# The kernel `q_d` of the moving average (blueprint T2, §2 conventions)

For `d ≥ 3`, `ρ = (d-2)/2`, `K_d(u) = (1 - e^{-2u})^ρ` and `q_d = K_d'`, that is
`q_d(u) = (d-2) e^{-2u} (1 - e^{-2u})^{(d-4)/2}`. Here: positivity, `∫ q_d = 1`, the exponential decay, moments.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology Real

namespace GMCTilings

/-- `ρ = (d-2)/2`. -/
noncomputable def rhoD (d : ℕ) : ℝ := ((d : ℝ) - 2) / 2

/-- `K_d(u) = (1 - e^{-2u})^ρ`. -/
noncomputable def Kd (d : ℕ) (u : ℝ) : ℝ := (1 - exp (-2 * u)) ^ rhoD d

/-- `q_d(u) = (d-2) e^{-2u} (1 - e^{-2u})^{(d-4)/2}`. -/
noncomputable def qd (d : ℕ) (u : ℝ) : ℝ :=
  ((d : ℝ) - 2) * exp (-2 * u) * (1 - exp (-2 * u)) ^ (((d : ℝ) - 4) / 2)

variable {d : ℕ}

lemma three_le_real (hd : 3 ≤ d) : (3 : ℝ) ≤ d := by exact_mod_cast hd

lemma rhoD_pos (hd : 3 ≤ d) : 0 < rhoD d := by
  have := three_le_real hd
  unfold rhoD; linarith

lemma one_sub_exp_pos {u : ℝ} (hu : 0 < u) : 0 < 1 - exp (-2 * u) := by
  have : exp (-2 * u) < 1 := by rw [exp_lt_one_iff]; linarith
  linarith

lemma one_sub_exp_lt_one (u : ℝ) : 1 - exp (-2 * u) < 1 := by
  have := exp_pos (-2 * u); linarith

lemma Kd_zero (hd : 3 ≤ d) : Kd d 0 = 0 := by
  simp [Kd, Real.zero_rpow (rhoD_pos hd).ne']

lemma continuous_Kd (hd : 3 ≤ d) : Continuous (Kd d) := by
  unfold Kd
  exact Continuous.rpow_const (by fun_prop) fun _ => Or.inr (rhoD_pos hd).le

lemma Kd_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ Kd d u := by
  unfold Kd
  have : exp (-2 * u) ≤ 1 := by rw [exp_le_one_iff]; linarith
  exact Real.rpow_nonneg (by linarith) _

lemma Kd_le_one (hd : 3 ≤ d) {u : ℝ} (hu : 0 ≤ u) : Kd d u ≤ 1 := by
  unfold Kd
  have : exp (-2 * u) ≤ 1 := by rw [exp_le_one_iff]; linarith
  exact Real.rpow_le_one (by linarith) (one_sub_exp_lt_one u).le (rhoD_pos hd).le

lemma qd_pos (hd : 3 ≤ d) {u : ℝ} (hu : 0 < u) : 0 < qd d u := by
  have := three_le_real hd
  unfold qd
  have h1 := one_sub_exp_pos hu
  have h2 : 0 < (d : ℝ) - 2 := by linarith
  positivity

lemma qd_nonneg_of_pos (hd : 3 ≤ d) {u : ℝ} (hu : 0 < u) : 0 ≤ qd d u := (qd_pos hd hu).le

lemma hasDerivAt_Kd {u : ℝ} (hu : 0 < u) : HasDerivAt (Kd d) (qd d u) u := by
  have h1 := one_sub_exp_pos hu
  have hb : HasDerivAt (fun u : ℝ => 1 - exp (-2 * u)) (2 * exp (-2 * u)) u := by
    have h0 : HasDerivAt (fun u : ℝ => -2 * u) (-2) u := by
      simpa using (hasDerivAt_id u).const_mul (-2 : ℝ)
    have := (h0.exp).const_sub (1 : ℝ)
    rw [show 2 * exp (-2 * u) = -(exp (-2 * u) * -2) by ring]
    exact this
  have := hb.rpow_const (p := rhoD d) (Or.inl h1.ne')
  unfold Kd qd
  convert this using 1
  unfold rhoD
  have e : ((d : ℝ) - 4) / 2 = ((d : ℝ) - 2) / 2 - 1 := by ring
  rw [e]; ring

lemma continuousOn_qd : ContinuousOn (qd d) (Ioi 0) := by
  unfold qd
  refine ContinuousOn.mul (by fun_prop) ?_
  refine ContinuousOn.rpow_const (by fun_prop) fun u hu => Or.inl (one_sub_exp_pos hu).ne'

lemma measurable_qd : Measurable (qd d) := by
  unfold qd; fun_prop

lemma tendsto_Kd_atTop : Tendsto (Kd d) atTop (𝓝 1) := by
  have h : Tendsto (fun u : ℝ => 1 - exp (-2 * u)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun u : ℝ => -2 * u) atTop atBot := by
      simpa using (tendsto_id.const_mul_atTop_of_neg (r := (-2 : ℝ)) (by norm_num))
    have h2 := (Real.tendsto_exp_atBot.comp h1).const_sub (1 : ℝ)
    simpa using h2
  have := h.rpow_const (p := rhoD d) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at this
  exact this

lemma integrableOn_qd (hd : 3 ≤ d) : IntegrableOn (qd d) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg (continuous_Kd hd).continuousWithinAt
    (fun _ hu => hasDerivAt_Kd hu) (fun _ hu => qd_nonneg_of_pos hd hu) tendsto_Kd_atTop

/-- `∫_0^∞ q_d = 1`. -/
lemma integral_qd (hd : 3 ≤ d) : ∫ u in Ioi (0 : ℝ), qd d u = 1 := by
  have := integral_Ioi_of_hasDerivAt_of_nonneg (continuous_Kd hd).continuousWithinAt
    (fun _ hu => hasDerivAt_Kd hu) (fun _ hu => qd_nonneg_of_pos hd hu) tendsto_Kd_atTop
  rw [this, Kd_zero hd]; ring

/-- `q_d(u) (e^{2u} - 1) = (d-2) K_d(u)`. -/
lemma qd_mul_exp_sub_one {u : ℝ} (hu : 0 < u) :
    qd d u * (exp (2 * u) - 1) = ((d : ℝ) - 2) * Kd d u := by
  have h1 := one_sub_exp_pos hu
  have e1 : exp (-2 * u) * (exp (2 * u) - 1) = 1 - exp (-2 * u) := by
    rw [mul_sub, ← exp_add]; simp
  have e2 : rhoD d = ((d : ℝ) - 4) / 2 + 1 := by unfold rhoD; ring
  unfold qd Kd
  rw [e2, Real.rpow_add h1, Real.rpow_one]
  calc _ = ((d : ℝ) - 2) * (1 - exp (-2 * u)) ^ (((d : ℝ) - 4) / 2) *
        (exp (-2 * u) * (exp (2 * u) - 1)) := by ring
    _ = _ := by rw [e1]; ring

/-- The bound `q_d(u) ≤ C e^{-2u}` on `[u₀, ∞)`. -/
noncomputable def qdConst (d : ℕ) (u₀ : ℝ) : ℝ :=
  ((d : ℝ) - 2) * (1 + (1 - exp (-2 * u₀)) ^ (((d : ℝ) - 4) / 2))

lemma qdConst_pos (hd : 3 ≤ d) {u₀ : ℝ} (hu₀ : 0 < u₀) : 0 < qdConst d u₀ := by
  have := three_le_real hd
  have h1 := one_sub_exp_pos hu₀
  unfold qdConst
  have h2 : 0 < (d : ℝ) - 2 := by linarith
  positivity

lemma qd_le_of_le (hd : 3 ≤ d) {u₀ u : ℝ} (hu₀ : 0 < u₀) (hu : u₀ ≤ u) :
    qd d u ≤ qdConst d u₀ * exp (-2 * u) := by
  have hd' := three_le_real hd
  have h1 := one_sub_exp_pos hu₀
  have h2 := one_sub_exp_pos (hu₀.trans_le hu)
  have hle : 1 - exp (-2 * u₀) ≤ 1 - exp (-2 * u) := by
    have : exp (-2 * u) ≤ exp (-2 * u₀) := exp_le_exp.2 (by linarith)
    linarith
  have key : (1 - exp (-2 * u)) ^ (((d : ℝ) - 4) / 2) ≤
      1 + (1 - exp (-2 * u₀)) ^ (((d : ℝ) - 4) / 2) := by
    rcases le_or_gt 0 (((d : ℝ) - 4) / 2) with hp | hp
    · have := Real.rpow_le_one h2.le (one_sub_exp_lt_one u).le hp
      have h3 : 0 ≤ (1 - exp (-2 * u₀)) ^ (((d : ℝ) - 4) / 2) := by positivity
      linarith
    · have := Real.rpow_le_rpow_of_nonpos h1 hle hp.le
      linarith
  unfold qd qdConst
  have h3 : 0 < (d : ℝ) - 2 := by linarith
  calc ((d : ℝ) - 2) * exp (-2 * u) * (1 - exp (-2 * u)) ^ (((d : ℝ) - 4) / 2)
      ≤ ((d : ℝ) - 2) * exp (-2 * u) * (1 + (1 - exp (-2 * u₀)) ^ (((d : ℝ) - 4) / 2)) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by ring

/-- `q_d` is bounded on `[u₀, ∞)`. -/
lemma qd_le_const (hd : 3 ≤ d) {u₀ u : ℝ} (hu₀ : 0 < u₀) (hu : u₀ ≤ u) :
    qd d u ≤ qdConst d u₀ := by
  have h1 := qd_le_of_le hd hu₀ hu
  have h2 : exp (-2 * u) ≤ 1 := by
    rw [exp_le_one_iff]; nlinarith
  have h3 := qdConst_pos hd hu₀
  nlinarith

/-- **Polynomial moments.** If `g` is a.e.-strongly measurable and `|g(u)| ≤ C (1+u)^N` on `(0,∞)`, then `q_d g` is integrable. -/
lemma integrableOn_qd_mul (hd : 3 ≤ d) {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (Ioi 0))) {C : ℝ} {N : ℕ}
    (hb : ∀ u, 0 < u → |g u| ≤ C * (1 + u) ^ N) :
    IntegrableOn (fun u => qd d u * g u) (Ioi 0) := by
  have hC : 0 ≤ C := by
    have := (abs_nonneg _).trans (hb 1 one_pos)
    have h2 : (0 : ℝ) < (1 + 1) ^ N := by positivity
    exact nonneg_of_mul_nonneg_left this h2
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit, integrableOn_union]
  have hgm : AEStronglyMeasurable (fun u => qd d u * g u) (volume.restrict (Ioi 0)) :=
    measurable_qd.aestronglyMeasurable.mul hg
  constructor
  · refine Integrable.mono' (g := fun u => qd d u * (C * 2 ^ N))
      ((integrableOn_qd hd).mono_set Ioc_subset_Ioi_self |>.mul_const _)
      (hgm.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun u hu => ?_)
    rw [norm_mul, Real.norm_of_nonneg (qd_nonneg_of_pos hd hu.1), Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((hb u hu.1).trans ?_) (qd_nonneg_of_pos hd hu.1)
    have : (1 + u) ^ N ≤ 2 ^ N := pow_le_pow_left₀ (by linarith [hu.1]) (by linarith [hu.2]) N
    exact mul_le_mul_of_nonneg_left this hC
  · have hdom : IntegrableOn (fun u : ℝ => qdConst d 1 * C * ((1 + u) ^ N * exp (-2 * u))) (Ioi 1) := by
      have h1 : IntegrableOn (fun u : ℝ => (2 : ℝ) ^ N * (u ^ N * exp (-2 * u))) (Ioi 1) := by
        have h2 : IntegrableOn (fun u : ℝ => u ^ N * exp (-(2 * u))) (Ioi 0) := by
          have := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (N : ℝ)) (p := 1) (b := 2)
            (by have : (0 : ℝ) ≤ N := by positivity
                linarith) one_pos (by norm_num)
          refine this.congr ?_
          refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun u _ => ?_)
          simp
        have h3 := h2.mono_set (Ioi_subset_Ioi zero_le_one)
        refine (h3.const_mul ((2 : ℝ) ^ N)).congr ?_
        refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun u _ => ?_)
        simp only
        rw [neg_mul]
      refine Integrable.const_mul (Integrable.mono' h1 ?_ ?_) _
      · exact Measurable.aestronglyMeasurable (by fun_prop)
      · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun u hu => ?_)
        have hu1 : (1 : ℝ) < u := hu
        rw [Real.norm_of_nonneg (by positivity), ← mul_assoc, ← mul_pow]
        refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) N)
          (exp_pos _).le
    refine Integrable.mono' hdom
      (hgm.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi zero_le_one) le_rfl)) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun u hu => ?_)
    have hu1 : (1 : ℝ) < u := hu
    have hu0 : 0 < u := by linarith
    rw [norm_mul, Real.norm_of_nonneg (qd_nonneg_of_pos hd hu0), Real.norm_eq_abs]
    have h1 := qd_le_of_le hd one_pos hu1.le
    have h2 := hb u hu0
    have h3 : 0 < qdConst d 1 := qdConst_pos hd one_pos
    calc qd d u * |g u| ≤ (qdConst d 1 * exp (-2 * u)) * (C * (1 + u) ^ N) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = _ := by ring

end GMCTilings
