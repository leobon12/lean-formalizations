import GMCTilings.Forgetting.Tail

/-!
# The memory profile: joint continuity and evolution

For a continuous path `ω` of polynomial growth, `(t, r) ↦ M_t(r)` is continuous on `ℝ × [0, ∞)`, and (7.7), (7.8) hold as
identities between paths; `pwzH d r u w` is `∫_0^u H_d(r + u - v) dw_v` (for `w 0 = 0`), integrated by parts.
The continuity follows by dominated convergence; the Kolmogorov–Chentsov theorem is not needed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology Real
open scoped NNReal

namespace OddDimQuantumCones.Mm

open GMCTilings GMCTilings.Forgetting

variable {d : ℕ}

/-! ### Domination of the kernel -/

/-- `q_d(r + v) ≤ (d-2)/2 · q_4(v) + q_d(v)` for `r ≥ 0`, `v > 0`. -/
lemma qd_add_le (hd : 3 ≤ d) {r v : ℝ} (hr : 0 ≤ r) (hv : 0 < v) :
    qd d (r + v) ≤ ((d : ℝ) - 2) / 2 * qd 4 v + qd d v := by
  have hd' := three_le_real hd
  have h1 := one_sub_exp_pos hv
  have h2 := one_sub_exp_pos (show 0 < r + v by linarith)
  have hexp : exp (-2 * (r + v)) ≤ exp (-2 * v) := exp_le_exp.2 (by linarith)
  have h4 : qd 4 v = 2 * exp (-2 * v) := by unfold qd; norm_num
  have h3 : (0 : ℝ) < (d : ℝ) - 2 := by linarith
  have hE := exp_pos (-2 * v)
  have key : (1 - exp (-2 * (r + v))) ^ (((d : ℝ) - 4) / 2) ≤
      1 + (1 - exp (-2 * v)) ^ (((d : ℝ) - 4) / 2) := by
    have h5 : 0 ≤ (1 - exp (-2 * v)) ^ (((d : ℝ) - 4) / 2) := by positivity
    rcases le_or_gt 0 (((d : ℝ) - 4) / 2) with hp | hp
    · have := Real.rpow_le_one h2.le (one_sub_exp_lt_one _).le hp
      linarith
    · have := Real.rpow_le_rpow_of_nonpos h1 (show 1 - exp (-2 * v) ≤ 1 - exp (-2 * (r + v)) by linarith) hp.le
      linarith
  rw [h4]
  unfold qd
  calc ((d : ℝ) - 2) * exp (-2 * (r + v)) * (1 - exp (-2 * (r + v))) ^ (((d : ℝ) - 4) / 2)
      ≤ ((d : ℝ) - 2) * exp (-2 * v) * (1 + (1 - exp (-2 * v)) ^ (((d : ℝ) - 4) / 2)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hexp h3.le) key (by positivity) (by positivity)
    _ = _ := by ring

/-! ### Joint continuity -/

/-- `(t, r) ↦ M_t(ω)(r)` is continuous on `ℝ × ℝ≥0`, for every continuous path of polynomial growth. -/
theorem continuous_Mt_joint (hd : 3 ≤ d) {ω : ℝ → ℝ} (hc : Continuous ω) (h : PolyGrowth ω) :
    Continuous fun p : ℝ × ℝ≥0 => Mt d ω p.1 p.2 := by
  obtain ⟨C, N, hC⟩ := h
  have hC0 : 0 ≤ C := by
    have := (abs_nonneg _).trans (hC 0)
    simpa using this
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, r₀⟩
  set A : ℝ := 2 * (C * (2 + |t₀|) ^ N) with hA
  have hA0 : 0 ≤ A := by positivity
  have hg : ∀ e : ℕ, 3 ≤ e → IntegrableOn (fun u => qd e u * (A * (1 + u) ^ N)) (Ioi 0) := fun e he =>
    integrableOn_qd_mul he (g := fun u => A * (1 + u) ^ N) (C := A) (N := N)
      (Measurable.aestronglyMeasurable (by fun_prop)) (fun u hu => by
        rw [abs_of_nonneg (by positivity)])
  have hbound : IntegrableOn (fun u => (((d : ℝ) - 2) / 2 * qd 4 u + qd d u) * (A * (1 + u) ^ N)) (Ioi 0) := by
    refine (((hg 4 (by norm_num)).const_mul (((d : ℝ) - 2) / 2)).add (hg d hd)).congr (ae_of_all _ fun u => ?_)
    simp only [Pi.add_apply]
    ring
  have hgrow : ∀ t v : ℝ, |t| ≤ |t₀| + 1 → 0 ≤ v → |ω (t - v)| ≤ C * (2 + |t₀|) ^ N * (1 + v) ^ N := by
    intro t v ht hv
    refine (hC _).trans ?_
    rw [mul_assoc, ← mul_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ N) hC0
    have h1 : |t - v| ≤ |t| + v := by
      have := abs_sub t v
      rwa [abs_of_nonneg hv] at this
    nlinarith [abs_nonneg t₀]
  refine continuousAt_of_dominated
    (F := fun (p : ℝ × ℝ≥0) (v : ℝ) => qd d (p.2 + v) * (ω (p.1 - v) - ω p.1))
    (bound := fun u => (((d : ℝ) - 2) / 2 * qd 4 u + qd d u) * (A * (1 + u) ^ N))
    (Eventually.of_forall fun p => ((measurable_qd.comp (by fun_prop)).mul
      ((hc.comp (by fun_prop)).sub continuous_const).measurable).aestronglyMeasurable) ?_ hbound ?_
  · have hU : ∀ᶠ p : ℝ × ℝ≥0 in 𝓝 (t₀, r₀), |p.1 - t₀| < 1 :=
      (continuous_fst.sub continuous_const).abs.continuousAt.eventually_lt continuousAt_const (by simp)
    filter_upwards [hU] with p hp
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun v hv => ?_)
    have hv0 : (0 : ℝ) < v := hv
    have hr := p.2.coe_nonneg
    have ht : |p.1| ≤ |t₀| + 1 := by
      have := abs_sub_abs_le_abs_sub p.1 t₀
      linarith
    rw [norm_mul, Real.norm_of_nonneg (qd_pos hd (by linarith)).le, Real.norm_eq_abs]
    refine mul_le_mul (qd_add_le hd hr hv0) ?_ (abs_nonneg _)
      ((qd_pos hd (by linarith : 0 < (p.2 : ℝ) + v)).le.trans (qd_add_le hd hr hv0))
    have h1 := hgrow p.1 v ht hv0.le
    have h2 := hgrow p.1 0 ht le_rfl
    rw [sub_zero, add_zero, one_pow, mul_one] at h2
    have h3 : (1 : ℝ) ≤ (1 + v) ^ N := one_le_pow₀ (by linarith)
    have h4 : C * (2 + |t₀|) ^ N ≤ C * (2 + |t₀|) ^ N * (1 + v) ^ N := le_mul_of_one_le_right (by positivity) h3
    have h5 := abs_sub (ω (p.1 - v)) (ω p.1)
    rw [hA]
    linarith
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun v hv => ?_)
    have hv0 : (0 : ℝ) < v := hv
    have hpos : (0 : ℝ) < r₀ + v := by have := r₀.coe_nonneg; linarith
    have hq : ContinuousAt (qd d) ((r₀ : ℝ) + v) := continuousOn_qd.continuousAt (Ioi_mem_nhds hpos)
    refine ContinuousAt.mul ?_ (by fun_prop)
    have hf : Continuous fun p : ℝ × ℝ≥0 => (p.2 : ℝ) + v :=
      (NNReal.continuous_coe.comp continuous_snd).add continuous_const
    exact ContinuousAt.comp (f := fun p : ℝ × ℝ≥0 => (p.2 : ℝ) + v) (x := (t₀, r₀)) hq hf.continuousAt

/-- The same with a real variable `r ≥ 0`. -/
theorem continuousOn_Mt_joint (hd : 3 ≤ d) {ω : ℝ → ℝ} (hc : Continuous ω) (h : PolyGrowth ω) :
    ContinuousOn (fun p : ℝ × ℝ => Mt d ω p.1 p.2) (univ ×ˢ Ici 0) := by
  have h1 : Continuous fun p : ℝ × ℝ => Mt d ω p.1 (p.2.toNNReal : ℝ) :=
    (continuous_Mt_joint hd hc h).comp (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))
  refine h1.continuousOn.congr fun p hp => ?_
  simp only [Real.coe_toNNReal _ (show (0 : ℝ) ≤ p.2 from hp.2)]

/-! ### The increment integral of (7.7) -/

/-- `∫_0^u H_d(r + u - v) dw_v`, integrated by parts (`w 0 = 0`). -/
noncomputable def pwzH (d : ℕ) (r u : ℝ) (w : C(ℝ, ℝ)) : ℝ :=
  Hd d r * w u - ∫ v in (0 : ℝ)..u, qd d (r + u - v) * w v

lemma continuous_Hd (hd : 3 ≤ d) : Continuous (Hd d) := continuous_const.sub (continuous_Kd hd)

lemma Hd_zero (hd : 3 ≤ d) : Hd d 0 = 1 := by simp [Hd, Kd_zero hd]

/-- `∫_0^∞ q_d(r + v) dv = H_d(r)`. -/
lemma integral_qd_add (hd : 3 ≤ d) {r : ℝ} (hr : 0 ≤ r) : ∫ v in Ioi (0 : ℝ), qd d (r + v) = Hd d r := by
  have h1 : ∀ v : ℝ, 0 < v → 0 < r + v := fun v hv => by linarith
  have h2 := integral_Ioi_of_hasDerivAt_of_nonneg (a := 0) (g := fun v => Kd d (r + v)) (g' := fun v => qd d (r + v))
    (l := 1) (((continuous_Kd hd).comp (continuous_const.add continuous_id)).continuousWithinAt)
    (fun v hv => by simpa using (hasDerivAt_Kd (d := d) (h1 v hv)).comp_const_add r v)
    (fun v hv => (qd_pos hd (h1 v hv)).le)
    (tendsto_Kd_atTop.comp (tendsto_atTop_add_const_left _ r tendsto_id))
  rw [h2, add_zero, Hd]

lemma integrableOn_qd_add (hd : 3 ≤ d) {r : ℝ} (hr : 0 ≤ r) : IntegrableOn (fun v => qd d (r + v)) (Ioi 0) := by
  have h1 : ∀ v : ℝ, 0 < v → 0 < r + v := fun v hv => by linarith
  exact integrableOn_Ioi_deriv_of_nonneg (g := fun v => Kd d (r + v)) (l := 1)
    (((continuous_Kd hd).comp (continuous_const.add continuous_id)).continuousWithinAt)
    (fun v hv => by simpa using (hasDerivAt_Kd (d := d) (h1 v hv)).comp_const_add r v)
    (fun v hv => (qd_pos hd (h1 v hv)).le)
    (tendsto_Kd_atTop.comp (tendsto_atTop_add_const_left _ r tendsto_id))

/-- The integrand of `pwzH` is integrable. -/
lemma intervalIntegrable_pwzH (hd : 3 ≤ d) {r u : ℝ} (hr : 0 ≤ r) (hu : 0 ≤ u) {w : ℝ → ℝ} (hw : Continuous w) :
    IntervalIntegrable (fun v => qd d (r + u - v) * w v) volume 0 u := by
  have h2 : IntervalIntegrable (fun v => qd d (r + v)) volume 0 u := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu]
    exact (integrableOn_qd_add hd hr).mono_set Ioc_subset_Ioi_self
  have h3 := (h2.comp_sub_left u).symm
  simp only [sub_self, sub_zero] at h3
  have h4 : (fun v => qd d (r + u - v)) = fun v => qd d (r + (u - v)) := by funext v; rw [add_sub_assoc]
  exact (h4 ▸ h3 : IntervalIntegrable (fun v => qd d (r + u - v)) volume 0 u).mul_continuousOn hw.continuousOn

/-- `∫_0^u q_d(r + u - v) dv = H_d(r) - H_d(r + u)`. -/
lemma integral_qd_window (hd : 3 ≤ d) {r u : ℝ} (hr : 0 ≤ r) (hu : 0 ≤ u) :
    ∫ v in (0 : ℝ)..u, qd d (r + u - v) = Hd d r - Hd d (r + u) := by
  have e : ∫ v in (0 : ℝ)..u, qd d (r + u - v) = ∫ v in (0 : ℝ)..u, qd d (r + v) := by
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := u) (fun s => qd d (r + s)) u
    simp only [sub_self, sub_zero] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun v _ => ?_
    simp only [add_sub_assoc]
  have hi : IntervalIntegrable (fun v => qd d (r + v)) volume 0 u := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu]
    exact (integrableOn_qd_add hd hr).mono_set Ioc_subset_Ioi_self
  rw [e, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu
    (f := fun v => Kd d (r + v)) ((continuous_Kd hd).comp (continuous_const.add continuous_id)).continuousOn
    (fun v hv => by simpa using (hasDerivAt_Kd (d := d) (show 0 < r + v by linarith [hv.1])).comp_const_add r v) hi]
  simp only [Hd, add_zero]
  ring

/-! ### Evolution -/

/-- (7.7) for functions, with the increments `ω (t + v) - ω t` written out. -/
theorem Mt_add_aux (hd : 3 ≤ d) {ω : ℝ → ℝ} (hc : Continuous ω) (h : PolyGrowth ω) (t : ℝ) {u r : ℝ} (hu : 0 ≤ u)
    (hr : 0 ≤ r) :
    Mt d ω (t + u) r = Mt d ω t (r + u) -
      (Hd d r * (ω (t + u) - ω t) - ∫ v in (0 : ℝ)..u, qd d (r + u - v) * (ω (t + v) - ω t)) := by
  have i1 := integrableOn_Mt hd hc h (t + u) hr
  have i2 := integrableOn_qd_add (d := d) hd hr
  -- recentre at `ω t`
  have i3 : IntegrableOn (fun v => qd d (r + v) * (ω (t + u - v) - ω t)) (Ioi 0) := by
    refine (i1.add (i2.mul_const (ω (t + u) - ω t))).congr (ae_of_all _ fun v => ?_)
    simp only [Pi.add_apply]
    ring
  have e1 : Mt d ω (t + u) r =
      (∫ v in Ioi (0 : ℝ), qd d (r + v) * (ω (t + u - v) - ω t)) - Hd d r * (ω (t + u) - ω t) := by
    rw [← integral_qd_add hd hr, ← integral_mul_const, ← integral_sub i3 (i2.mul_const _)]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    ring
  -- split at `u`
  have e2 : ∫ v in Ioi (0 : ℝ), qd d (r + v) * (ω (t + u - v) - ω t) =
      (∫ v in Ioc (0 : ℝ) u, qd d (r + v) * (ω (t + u - v) - ω t)) +
        ∫ v in Ioi u, qd d (r + v) * (ω (t + u - v) - ω t) := by
    rw [← Ioc_union_Ioi_eq_Ioi hu, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (i3.mono_set Ioc_subset_Ioi_self) (i3.mono_set (Ioi_subset_Ioi hu))]
  have e3 : ∫ v in Ioc (0 : ℝ) u, qd d (r + v) * (ω (t + u - v) - ω t) =
      ∫ v in (0 : ℝ)..u, qd d (r + u - v) * (ω (t + v) - ω t) := by
    rw [← intervalIntegral.integral_of_le hu]
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := u)
      (fun s => qd d (r + u - s) * (ω (t + s) - ω t)) u
    simp only [sub_self, sub_zero] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun v _ => ?_
    rw [show r + u - (u - v) = r + v by ring, show t + (u - v) = t + u - v by ring]
  have e4 : ∫ v in Ioi u, qd d (r + v) * (ω (t + u - v) - ω t) = Mt d ω t (r + u) := by
    have hpre : ((fun v : ℝ => u + v) ⁻¹' Ioi u) = Ioi 0 := by ext v; simp
    have := (measurePreserving_add_left (volume : Measure ℝ) u).setIntegral_preimage_emb
      (measurableEmbedding_addLeft u) (fun v => qd d (r + v) * (ω (t + u - v) - ω t)) (Ioi u)
    rw [hpre] at this
    rw [← this]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    rw [show r + (u + v) = r + u + v by ring, show t + u - (u + v) = t - v by ring]
  rw [e1, e2, e3, e4]
  ring

/-- `pwzH` only reads the path on `[0, u]`. -/
lemma pwzH_congr {r u : ℝ} (hu : 0 ≤ u) {w w' : C(ℝ, ℝ)} (h : ∀ v ∈ Icc 0 u, w v = w' v) :
    pwzH d r u w = pwzH d r u w' := by
  unfold pwzH
  rw [h u ⟨hu, le_rfl⟩]
  congr 1
  refine intervalIntegral.integral_congr fun v hv => ?_
  rw [uIcc_of_le hu] at hv
  simp only [h v hv]

/-- `Λ_u` only reads the path on `[0, u]`. -/
lemma Lam_congr {u : ℝ} (hu : 0 ≤ u) {w w' : ℝ → ℝ} (h : ∀ v ∈ Icc 0 u, w v = w' v) : Lam d u w = Lam d u w' := by
  unfold Lam
  refine intervalIntegral.integral_congr fun v hv => ?_
  rw [uIcc_of_le hu] at hv
  simp only [h v hv]

lemma futAt_apply_of_nonneg (t : ℝ) (ω : C(ℝ, ℝ)) {v : ℝ} (hv : 0 ≤ v) : futAt t ω v = ω (t + v) - ω t := by
  show ω (t + max v 0) - ω t = _
  rw [max_eq_left hv]

lemma futAt_eq_pathShift (t : ℝ) (ω : C(ℝ, ℝ)) {v : ℝ} (hv : 0 ≤ v) : futAt t ω v = pathShift t ω v :=
  futAt_apply_of_nonneg t ω hv

/-- **(7.7)**: `M_{t+u}(r) = M_t(r + u) - ∫_0^u H_d(r + u - v) dW_v`, `W` the increments after `t`. -/
theorem Mt_add (hd : 3 ≤ d) {ω : C(ℝ, ℝ)} (h : PolyGrowth ω) (t : ℝ) {u r : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) :
    Mt d ω (t + u) r = Mt d ω t (r + u) - pwzH d r u (futAt t ω) := by
  rw [Mt_add_aux hd ω.continuous h t hu hr, pwzH, futAt_apply_of_nonneg t ω hu]
  congr 2
  refine intervalIntegral.integral_congr fun v hv => ?_
  rw [uIcc_of_le hu] at hv
  simp only [futAt_apply_of_nonneg t ω hv.1]

/-- (7.7) with `W = θ_t ω`. -/
theorem Mt_add_pathShift (hd : 3 ≤ d) {ω : C(ℝ, ℝ)} (h : PolyGrowth ω) (t : ℝ) {u r : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) :
    Mt d ω (t + u) r = Mt d ω t (r + u) - pwzH d r u (pathShift t ω) := by
  rw [Mt_add hd h t hu hr, pwzH_congr hu fun v hv => futAt_eq_pathShift t ω hv.1]

/-- **(7.8)**: `S_{t+u} = S_t + M_t(u) - M_t(0) + ∫_0^u K_d(u - v) dW_v`. -/
theorem Sd_add_futAt (hd : 3 ≤ d) {ω : C(ℝ, ℝ)} (h : PolyGrowth ω) (t : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    Sd d ω (t + u) = Sd d ω t + Mt d ω t u - Mt d ω t 0 + Lam d u (futAt t ω) := by
  have e : Lam d u (shiftFun t ω) = Lam d u (futAt t ω) :=
    Lam_congr hu fun v hv => (futAt_apply_of_nonneg t ω hv.1).symm
  rw [Sd_add hd ω.continuous h t hu, e]
  ring

/-- (7.8) with `W = θ_t ω`. -/
theorem Sd_add_pathShift (hd : 3 ≤ d) {ω : C(ℝ, ℝ)} (h : PolyGrowth ω) (t : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    Sd d ω (t + u) = Sd d ω t + Mt d ω t u - Mt d ω t 0 + Lam d u (pathShift t ω) := by
  rw [Sd_add_futAt hd h t hu, Lam_congr hu fun v hv => futAt_eq_pathShift t ω hv.1]

end OddDimQuantumCones.Mm
