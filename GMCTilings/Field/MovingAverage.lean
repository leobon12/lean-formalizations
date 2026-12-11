import GMCTilings.Field.KernelODE
import GMCTilings.Field.TwoSidedBMGrowth
import GMCTilings.Prototype.Field

/-!
# The pathwise moving average (blueprint T2, Definition 2.A, Lemma 2.B)

For a continuous path `ω` of at most polynomial growth, `S_d(ω)_t = ∫_0^∞ q_d(u) (ω(t-u) - ω(-u)) du`,
`M_t(ω)(r) = ∫_0^∞ q_d(r+v) (ω(t-v) - ω(t)) dv`, `Λ_w(η) = ∫_0^w q_d(w-s) η(s) ds`, `Z_t(ω) = M_t(ω)(0)`. All identities are deterministic.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology

namespace GMCTilings

variable {d : ℕ}

/-- `S_d(ω)_t`, (2.a). -/
noncomputable def Sd (d : ℕ) (ω : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), qd d u * (ω (t - u) - ω (-u))

/-- `M_t(ω)(r)`, (2.a). -/
noncomputable def Mt (d : ℕ) (ω : ℝ → ℝ) (t r : ℝ) : ℝ :=
  ∫ v in Ioi (0 : ℝ), qd d (r + v) * (ω (t - v) - ω t)

/-- `Λ_w(η)`, (2.a). -/
noncomputable def Lam (d : ℕ) (w : ℝ) (η : ℝ → ℝ) : ℝ := ∫ s in (0 : ℝ)..w, qd d (w - s) * η s

/-- `Z_t(ω) = M_t(ω)(0)`, (2.a). -/
noncomputable def Zt (d : ℕ) (ω : ℝ → ℝ) (t : ℝ) : ℝ := Mt d ω t 0

/-- The recentred shift `θ_t ω = ω(t + ·) - ω(t)` on functions. -/
def shiftFun (t : ℝ) (ω : ℝ → ℝ) (u : ℝ) : ℝ := ω (t + u) - ω t

section Growth

variable {ω : ℝ → ℝ}

lemma PolyGrowth.exists_bound_shift (h : PolyGrowth ω) (a : ℝ) :
    ∃ (C : ℝ) (N : ℕ), ∀ u, 0 < u → |ω (a - u)| ≤ C * (1 + u) ^ N := by
  obtain ⟨C, N, hC⟩ := h
  have hC0 : 0 ≤ C := by
    have := (abs_nonneg _).trans (hC 0)
    simpa using this
  refine ⟨C * (1 + |a|) ^ N, N, fun u hu => (hC _).trans ?_⟩
  rw [mul_assoc, ← mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ N) hC0
  have h1 : |a - u| ≤ |a| + |u| := abs_sub _ _
  rw [abs_of_pos hu] at h1
  nlinarith [abs_nonneg a]

lemma PolyGrowth.neg_comp (h : PolyGrowth ω) (a : ℝ) : PolyGrowth fun t => ω (a + t) := by
  obtain ⟨C, N, hC⟩ := h
  have hC0 : 0 ≤ C := by
    have := (abs_nonneg _).trans (hC 0)
    simpa using this
  refine ⟨C * (1 + |a|) ^ N, N, fun t => (hC _).trans ?_⟩
  rw [mul_assoc, ← mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ N) hC0
  have h1 := abs_add_le a t
  nlinarith [abs_nonneg a, abs_nonneg t]

lemma PolyGrowth.shiftFun (h : PolyGrowth ω) (t : ℝ) : PolyGrowth (shiftFun t ω) := by
  obtain ⟨C, N, hC⟩ := h.neg_comp t
  have hC0 : 0 ≤ C := by
    have := (abs_nonneg _).trans (hC 0)
    simpa using this
  refine ⟨C + |ω t|, N, fun u => ?_⟩
  unfold GMCTilings.shiftFun
  have h2 : (1 : ℝ) ≤ (1 + |u|) ^ N := one_le_pow₀ (by linarith [abs_nonneg u])
  calc |ω (t + u) - ω t| ≤ |ω (t + u)| + |ω t| := abs_sub _ _
    _ ≤ C * (1 + |u|) ^ N + |ω t| * (1 + |u|) ^ N := by
        have := hC u
        nlinarith [abs_nonneg (ω t)]
    _ = _ := by ring

variable (hd : 3 ≤ d)
include hd

/-- The basic integrability. -/
lemma integrableOn_qd_mul_path (hc : Continuous ω) (h : PolyGrowth ω) (a : ℝ) :
    IntegrableOn (fun u => qd d u * ω (a - u)) (Ioi 0) := by
  obtain ⟨C, N, hC⟩ := h.exists_bound_shift a
  exact integrableOn_qd_mul hd (hc.comp (by fun_prop)).aestronglyMeasurable hC

lemma Sd_eq_sub (hc : Continuous ω) (h : PolyGrowth ω) (t : ℝ) :
    Sd d ω t = (∫ u in Ioi (0 : ℝ), qd d u * ω (t - u)) - ∫ u in Ioi (0 : ℝ), qd d u * ω (0 - u) := by
  unfold Sd
  rw [← integral_sub (integrableOn_qd_mul_path hd hc h t) (integrableOn_qd_mul_path hd hc h 0)]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  simp only [zero_sub]; ring

/-- **Definition 2.A**: the integral defining `S_d` converges absolutely. -/
lemma integrableOn_Sd (hc : Continuous ω) (h : PolyGrowth ω) (t : ℝ) :
    IntegrableOn (fun u => qd d u * (ω (t - u) - ω (-u))) (Ioi 0) := by
  have i1 := integrableOn_qd_mul_path hd hc h t
  have i2 := integrableOn_qd_mul_path hd hc h 0
  refine (i1.sub i2).congr (ae_of_all _ fun u => ?_)
  simp only [Pi.sub_apply, zero_sub]
  ring

/-- **Definition 2.A**: the integral defining `M_t(ω)(r)` converges absolutely. -/
lemma integrableOn_Mt (hc : Continuous ω) (h : PolyGrowth ω) (t : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    IntegrableOn (fun v => qd d (r + v) * (ω (t - v) - ω t)) (Ioi 0) := by
  obtain ⟨C, N, hC⟩ := h.exists_bound_shift t
  have hC0 : 0 ≤ C := by
    have h1 := (abs_nonneg _).trans (hC 1 one_pos)
    exact nonneg_of_mul_nonneg_left h1 (by positivity)
  -- `q(r + v) (1 + v)^N` is the translate of an integrable function on `(r, ∞)`
  have hint : IntegrableOn (fun u => qd d u * ((C + |ω t|) * (1 + u) ^ N)) (Ioi 0) :=
    integrableOn_qd_mul hd (C := C + |ω t|) (N := N) (Measurable.aestronglyMeasurable (by fun_prop))
      fun u hu => by
        have hu0 : (0 : ℝ) < u := hu
        rw [abs_of_nonneg (by positivity)]
  have hpre : ((fun v : ℝ => r + v) ⁻¹' Ioi 0) ⊇ Ioi 0 := fun v hv => by
    have hv0 : (0 : ℝ) < v := hv
    show 0 < r + v
    linarith
  have htr : IntegrableOn (fun v => qd d (r + v) * ((C + |ω t|) * (1 + (r + v)) ^ N)) (Ioi 0) := by
    have h1 := (measurePreserving_add_left (volume : Measure ℝ) r).integrableOn_comp_preimage
      (measurableEmbedding_addLeft r) (f := fun u => qd d u * ((C + |ω t|) * (1 + u) ^ N)) (s := Ioi 0)
    exact (h1.2 hint).mono_set hpre
  refine Integrable.mono' htr
    ((measurable_qd.comp (by fun_prop)).aestronglyMeasurable.mul
      ((hc.comp (by fun_prop)).sub continuous_const).aestronglyMeasurable) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun v hv => ?_)
  have hv0 : (0 : ℝ) < v := hv
  have hrv : 0 < r + v := by linarith
  have hq := qd_pos hd hrv
  rw [norm_mul, Real.norm_of_nonneg hq.le, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ hq.le
  have h1 : (1 : ℝ) ≤ (1 + (r + v)) ^ N := one_le_pow₀ (by linarith)
  have h3 : (1 + v) ^ N ≤ (1 + (r + v)) ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
  have h4 := mul_le_mul_of_nonneg_left h3 hC0
  calc |ω (t - v) - ω t| ≤ |ω (t - v)| + |ω t| := abs_sub _ _
    _ ≤ C * (1 + (r + v)) ^ N + |ω t| * (1 + (r + v)) ^ N := by
        have := hC v hv0
        nlinarith [abs_nonneg (ω t)]
    _ = _ := by ring

/-- **Definition 2.A**: the integral defining `Λ_w(η)` converges absolutely, for continuous `η` and `w ≥ 0`. -/
lemma intervalIntegrable_Lam {η : ℝ → ℝ} (hcη : Continuous η) {w : ℝ} (hw : 0 ≤ w) :
    IntervalIntegrable (fun s => qd d (w - s) * η s) volume 0 w := by
  have hq := integrableOn_qd (d := d) hd
  -- `q(w - ·)` is integrable on `[0, w)`, and `η` is bounded there
  have h1 : IntervalIntegrable (fun s => qd d (w - s)) volume 0 w := by
    have h2 : IntervalIntegrable (qd d) volume 0 w := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hw]
      exact hq.mono_set Ioc_subset_Ioi_self
    have h3 := h2.comp_sub_left w
    simpa using h3.symm
  exact h1.mul_continuousOn hcη.continuousOn

/-- Continuity of the convolution `t ↦ ∫ q(u) ω(t-u) du`. -/
lemma continuous_conv (hc : Continuous ω) (h : PolyGrowth ω) :
    Continuous fun t => ∫ u in Ioi (0 : ℝ), qd d u * ω (t - u) := by
  obtain ⟨C, N, hC⟩ := h
  have hC0 : 0 ≤ C := by
    have := (abs_nonneg _).trans (hC 0)
    simpa using this
  rw [continuous_iff_continuousAt]
  intro t₀
  have hbound : IntegrableOn (fun u => qd d u * (C * (2 + |t₀|) ^ N * (1 + u) ^ N)) (Ioi 0) := by
    refine integrableOn_qd_mul hd (g := fun u => C * (2 + |t₀|) ^ N * (1 + u) ^ N)
      (C := C * (2 + |t₀|) ^ N) (N := N) (Measurable.aestronglyMeasurable (by fun_prop)) (fun u hu => ?_)
    have hu0 : (0 : ℝ) < u := hu
    rw [abs_of_nonneg (by positivity)]
  refine continuousAt_of_dominated (bound := fun u => qd d u * (C * (2 + |t₀|) ^ N * (1 + u) ^ N))
    (Eventually.of_forall fun t =>
      (measurable_qd.mul (hc.comp (by fun_prop)).measurable).aestronglyMeasurable) ?_ hbound
    (ae_of_all _ fun u => ?_)
  · filter_upwards [Metric.ball_mem_nhds t₀ one_pos] with t ht
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun u hu => ?_)
    have hu0 : (0 : ℝ) < u := hu
    rw [norm_mul, Real.norm_of_nonneg (qd_pos hd hu0).le, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((hC _).trans ?_) (qd_pos hd hu0).le
    rw [mul_assoc, ← mul_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ N) hC0
    have h1 : |t - u| ≤ |t| + u := by
      have := abs_sub t u
      rwa [abs_of_pos hu0] at this
    have h2 : |t| ≤ |t₀| + 1 := by
      have h3 : |t - t₀| < 1 := by simpa [Real.dist_eq] using ht
      have := abs_sub_abs_le_abs_sub t t₀
      linarith
    nlinarith [abs_nonneg t₀]
  · exact (continuousAt_const.mul (hc.continuousAt.comp (by fun_prop)))

/-- **Lemma 2.B(a)**, continuity. -/
theorem continuous_Sd (hc : Continuous ω) (h : PolyGrowth ω) : Continuous (Sd d ω) := by
  have : Sd d ω = fun t => (∫ u in Ioi (0 : ℝ), qd d u * ω (t - u)) -
      ∫ u in Ioi (0 : ℝ), qd d u * ω (0 - u) := funext (Sd_eq_sub hd hc h)
  rw [this]
  exact (continuous_conv hd hc h).sub continuous_const

omit hd in
/-- **Lemma 2.B(a)**, the value at `0`. -/
lemma Sd_zero : Sd d ω 0 = 0 := by simp [Sd]

/-- **Lemma 2.B(a)**, the shift identity `θ_t S_d(ω) = S_d(θ_t ω)`. -/
theorem shiftFun_Sd (hc : Continuous ω) (h : PolyGrowth ω) (t u : ℝ) :
    shiftFun t (Sd d ω) u = Sd d (shiftFun t ω) u := by
  unfold shiftFun Sd
  have i1 := integrableOn_qd_mul_path hd hc h (t + u)
  have i2 := integrableOn_qd_mul_path hd hc h 0
  have i3 := integrableOn_qd_mul_path hd hc h t
  have e1 : ∀ a, (∫ x in Ioi (0 : ℝ), qd d x * (ω (a - x) - ω (-x))) =
      (∫ x in Ioi (0 : ℝ), qd d x * ω (a - x)) - ∫ x in Ioi (0 : ℝ), qd d x * ω (0 - x) := fun a =>
    Sd_eq_sub hd hc h a
  rw [e1, e1, sub_sub_sub_cancel_right, ← integral_sub i1 i3]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  have e2 : t + u - x = t + (u - x) := by ring
  have e3 : t - x = t + -x := by ring
  simp only [e2, e3]
  ring

omit hd in
/-- **Lemma 2.B(c)**, second part: `Z_t(ω) = Z_0(θ_t ω)`. -/
lemma Zt_eq_shift (t : ℝ) : Zt d ω t = Zt d (shiftFun t ω) 0 := by
  unfold Zt Mt shiftFun
  refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
  simp [sub_eq_add_neg]

/-- **Lemma 2.B(c)**, first part: `S_d(ω)_t = ω(t) + Z_t(ω) - Z_0(ω)`, for `ω(0) = 0`. -/
theorem Sd_eq_add_Zt (hc : Continuous ω) (h : PolyGrowth ω) (ω₀ : ω 0 = 0) (t : ℝ) :
    Sd d ω t = ω t + Zt d ω t - Zt d ω 0 := by
  have hq := integrableOn_qd (d := d) hd
  have i1 := integrableOn_qd_mul_path hd hc h t
  have i2 := integrableOn_qd_mul_path hd hc h 0
  have eZ : ∀ a, Zt d ω a = (∫ v in Ioi (0 : ℝ), qd d v * ω (a - v)) - ω a := fun a => by
    unfold Zt Mt
    have : ∀ v ∈ Ioi (0 : ℝ), qd d (0 + v) * (ω (a - v) - ω a) = qd d v * ω (a - v) - qd d v * ω a :=
      fun v _ => by rw [zero_add]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi this,
      integral_sub (integrableOn_qd_mul_path hd hc h a) (hq.mul_const _), integral_mul_const,
      integral_qd hd, one_mul]
  rw [Sd_eq_sub hd hc h, eZ, eZ, ω₀]
  ring

/-- **Lemma 2.B(b)**: the splitting of the future at `t`. -/
theorem Sd_add (hc : Continuous ω) (h : PolyGrowth ω) (t : ℝ) {w : ℝ} (hw' : 0 ≤ w) :
    Sd d ω (t + w) = Sd d ω t + Lam d w (shiftFun t ω) + Mt d ω t w - Mt d ω t 0 := by
  rcases hw'.eq_or_lt with rfl | hw
  · simp [Lam]
  have hcη : Continuous (shiftFun t ω) := by
    unfold shiftFun; exact (hc.comp (by fun_prop)).sub continuous_const
  have hpη := h.shiftFun t
  set η := shiftFun t ω with hη
  -- the increment in terms of `η`
  have hinc : Sd d ω (t + w) - Sd d ω t = Sd d η w := by
    have := shiftFun_Sd hd hc h t w
    simpa only [shiftFun] using this
  have i1 := integrableOn_qd_mul_path hd hcη hpη w
  have i2 := integrableOn_qd_mul_path hd hcη hpη 0
  have hS : Sd d η w = (∫ u in Ioi (0 : ℝ), qd d u * η (w - u)) - ∫ u in Ioi (0 : ℝ), qd d u * η (0 - u) :=
    Sd_eq_sub hd hcη hpη w
  -- `M_t(0)` and `M_t(w)` in terms of `η`
  have hM0 : Mt d ω t 0 = ∫ u in Ioi (0 : ℝ), qd d u * η (0 - u) := by
    unfold Mt
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    simp [hη, shiftFun, sub_eq_add_neg]
  -- split at `w`
  have hsplit : ∫ u in Ioi (0 : ℝ), qd d u * η (w - u) =
      (∫ u in Ioc (0 : ℝ) w, qd d u * η (w - u)) + ∫ u in Ioi w, qd d u * η (w - u) := by
    rw [← Ioc_union_Ioi_eq_Ioi hw.le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (i1.mono_set Ioc_subset_Ioi_self) (i1.mono_set (Ioi_subset_Ioi hw.le))]
  have hLam : ∫ u in Ioc (0 : ℝ) w, qd d u * η (w - u) = Lam d w η := by
    unfold Lam
    rw [← intervalIntegral.integral_of_le hw.le]
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := w)
      (fun s => qd d (w - s) * η s) w
    simpa only [sub_self, sub_zero, sub_sub_cancel] using this
  have hMw : ∫ u in Ioi w, qd d u * η (w - u) = Mt d ω t w := by
    have hpre : ((fun v : ℝ => w + v) ⁻¹' Ioi w) = Ioi 0 := by
      ext v; simp
    have := (measurePreserving_add_left (volume : Measure ℝ) w).setIntegral_preimage_emb
      (measurableEmbedding_addLeft w) (fun u => qd d u * η (w - u)) (Ioi w)
    rw [hpre] at this
    rw [← this]
    unfold Mt
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    simp only [hη, shiftFun]
    have e1 : w - (w + v) = -v := by ring
    have e2 : t + -v = t - v := by ring
    rw [e1, e2]
  linarith

/-- The limit along `l` for Lemma 2.B(d). -/
private lemma tendsto_Sd_div (hc : Continuous ω) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ t, |ω t| ≤ C * (1 + |t|))
    {l : Filter ℝ} [l.IsCountablyGenerated] (hl : Tendsto (fun t : ℝ => ω t / t) l (𝓝 0))
    (hsub : ∀ u : ℝ, Tendsto (fun t : ℝ => t - u) l l) (hinv : Tendsto (fun t : ℝ => t⁻¹) l (𝓝 0))
    (hge : ∀ᶠ t in l, 1 ≤ |t|) :
    Tendsto (fun t => Sd d ω t / t) l (𝓝 0) := by
  have hint : IntegrableOn (fun u => qd d u * (C * 3 * (1 + u))) (Ioi 0) := by
    refine integrableOn_qd_mul hd (g := fun u => C * 3 * (1 + u)) (C := C * 3) (N := 1)
      (Measurable.aestronglyMeasurable (by fun_prop)) (fun u hu => ?_)
    have hu0 : (0 : ℝ) < u := hu
    rw [abs_of_nonneg (by positivity), pow_one]
  have hlim : Tendsto (fun t => ∫ u in Ioi (0 : ℝ), qd d u * ((ω (t - u) - ω (-u)) / t)) l
      (𝓝 (∫ u in Ioi (0 : ℝ), (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u => qd d u * (C * 3 * (1 + u))) ?_ ?_ hint ?_
    · exact Eventually.of_forall fun t => (measurable_qd.mul
        (((hc.comp (by fun_prop)).sub (hc.comp (by fun_prop))).measurable.div_const t)).aestronglyMeasurable
    · filter_upwards [hge] with t ht
      refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun u hu => ?_)
      have hu0 : (0 : ℝ) < u := hu
      have hq := qd_pos hd hu0
      rw [norm_mul, Real.norm_of_nonneg hq.le, Real.norm_eq_abs, abs_div]
      refine mul_le_mul_of_nonneg_left ?_ hq.le
      rw [div_le_iff₀ (by linarith)]
      have h1 : |ω (t - u) - ω (-u)| ≤ |ω (t - u)| + |ω (-u)| := abs_sub _ _
      have h2 := hC (t - u)
      have h3 := hC (-u)
      have h4 : |t - u| ≤ |t| + u := by
        have := abs_sub t u
        rwa [abs_of_pos hu0] at this
      rw [abs_neg, abs_of_pos hu0] at h3
      have h5 : C * (1 + |t - u|) ≤ C * (1 + (|t| + u)) := mul_le_mul_of_nonneg_left (by linarith) hC0
      have h6 : C * 3 * (1 + u) * |t| - (C * (1 + (|t| + u)) + C * (1 + u)) =
          C * (2 * (|t| - 1) + u * (3 * |t| - 2)) := by ring
      have h7 : 0 ≤ C * (2 * (|t| - 1) + u * (3 * |t| - 2)) := by
        refine mul_nonneg hC0 (add_nonneg ?_ (mul_nonneg hu0.le ?_)) <;> linarith
      linarith
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun u _ => ?_)
      have h1 : Tendsto (fun t : ℝ => ω (t - u) / (t - u)) l (𝓝 0) := hl.comp (hsub u)
      have h2 : Tendsto (fun t : ℝ => (t - u) * t⁻¹) l (𝓝 1) := by
        have : Tendsto (fun t : ℝ => 1 - u * t⁻¹) l (𝓝 (1 - u * 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv)
        rw [mul_zero, sub_zero] at this
        refine this.congr' ?_
        filter_upwards [hge] with t ht
        have ht0 : t ≠ 0 := by
          intro h0; rw [h0, abs_zero] at ht; linarith
        field_simp
      have h3 : Tendsto (fun t : ℝ => ω (t - u) / (t - u) * ((t - u) * t⁻¹)) l (𝓝 (0 * 1)) := h1.mul h2
      rw [zero_mul] at h3
      have h4 : Tendsto (fun t : ℝ => ω (-u) * t⁻¹) l (𝓝 (ω (-u) * 0)) := tendsto_const_nhds.mul hinv
      rw [mul_zero] at h4
      have h5 := (h3.sub h4).const_mul (qd d u)
      simp only [sub_zero, mul_zero] at h5
      refine h5.congr' ?_
      have hne : ∀ᶠ t in l, t - u ≠ 0 := ((hsub u).eventually hge).mono fun t ht h0 => by
        rw [h0, abs_zero] at ht; linarith
      filter_upwards [hne] with t ht
      field_simp
  rw [integral_zero] at hlim
  refine hlim.congr fun t => ?_
  unfold Sd
  rw [div_eq_mul_inv, ← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  simp only [div_eq_mul_inv]
  ring

/-- **Lemma 2.B(d)**. -/
theorem Sublinear.Sd (hc : Continuous ω) (h : Sublinear ω) : Sublinear (Sd d ω) := by
  obtain ⟨C, hC0, hC⟩ := h.exists_linear hc
  refine ⟨tendsto_Sd_div hd hc hC0 hC h.1
      (fun u => tendsto_atTop_add_const_right _ _ tendsto_id) tendsto_inv_atTop_zero ?_,
    tendsto_Sd_div hd hc hC0 hC h.2
      (fun u => tendsto_atBot_add_const_right _ _ tendsto_id) tendsto_inv_atBot_zero ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with t ht
    rw [abs_of_nonneg (by linarith)]; exact ht
  · filter_upwards [eventually_le_atBot (-1)] with t ht
    rw [abs_of_nonpos (by linarith)]; linarith

end Growth

end GMCTilings
