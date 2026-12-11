import GMCTilings.Forgetting.Shift

/-!
# The memory and its derivatives

For a past path `η` put `D_{k,a}(w) = ∫_0^∞ q_{k,a}(w+v) η(v) dv`, with `q_{k,a}(x) = e^{-2(k+1)x}(1-e^{-2x})^a`, so `q_d = (d-2) q_{0,(d-4)/2}`. The family is
closed under differentiation in `w > 0`: `D'_{k,a} = -2(k+1) D_{k,a} + 2a D_{k+1,a-1}`, and `|D_{k,a}(w)| ≤ c e^{-2w} ‖η‖` for `w ≥ 1`, with
`‖η‖ = ∫_0^∞ e^{-2v}|η(v)|dv`. This norm replaces the space `E_{λ,m}` of [2, Def 5.2].

The cut-off memory `χ(w-u+1) D(w)` has its derivatives written as finite sums of `χ^{(m)}(w-u+1) D_{k,a}(w)`, tracked by a list (`derivL`), with constants
that depend only on `d` and on the order.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology Real

namespace GMCTilings.Forgetting

variable {d : ℕ}

/-! ### The cut-off -/

/-- `χ = 0` on `(-∞, 1/3]`, `χ = 1` on `[2/3, ∞)`. -/
noncomputable def chi (x : ℝ) : ℝ := Real.smoothTransition (3 * x - 1)

lemma contDiff_chi : ContDiff ℝ (⊤ : ℕ∞) chi := Real.smoothTransition.contDiff.comp (by fun_prop)

lemma chi_of_le {x : ℝ} (hx : x ≤ 1 / 3) : chi x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma chi_of_ge {x : ℝ} (hx : 2 / 3 ≤ x) : chi x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- `χ^{(m)}`. -/
noncomputable def chiD (m : ℕ) : ℝ → ℝ := iteratedDeriv m chi

lemma contDiff_chiD (m : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (chiD m) := by
  unfold chiD
  rw [iteratedDeriv_eq_iterate]
  exact ContDiff.iterate_deriv m contDiff_chi

lemma continuous_chiD (m : ℕ) : Continuous (chiD m) := (contDiff_chiD m).continuous

lemma hasDerivAt_chiD (m : ℕ) (x : ℝ) : HasDerivAt (chiD m) (chiD (m + 1) x) x := by
  have h : DifferentiableAt ℝ (chiD m) x := ((contDiff_chiD m).differentiable (by simp)).differentiableAt
  have := h.hasDerivAt
  rwa [show deriv (chiD m) x = chiD (m + 1) x by simp only [chiD, iteratedDeriv_succ]] at this

lemma chiD_of_lt (m : ℕ) {x : ℝ} (hx : x < 1 / 3) : chiD m x = 0 := by
  have : chi =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [Iio_mem_nhds hx] with y hy using chi_of_le (le_of_lt hy)
  unfold chiD
  rw [this.iteratedDeriv_eq]
  simp

lemma chiD_of_le (m : ℕ) {x : ℝ} (hx : x ≤ 1 / 3) : chiD m x = 0 := by
  have hcl : IsClosed {y | chiD m y = 0} := isClosed_eq (continuous_chiD m) continuous_const
  have hsub : Iio (1 / 3 : ℝ) ⊆ {y | chiD m y = 0} := fun y hy => chiD_of_lt m hy
  have := hcl.closure_subset_iff.2 hsub
  rw [closure_Iio] at this
  exact this hx

lemma chiD_of_gt (m : ℕ) {x : ℝ} (hx : 2 / 3 < x) : chiD (m + 1) x = 0 := by
  have : chi =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [Ioi_mem_nhds hx] with y hy using chi_of_ge (le_of_lt hy)
  unfold chiD
  rw [this.iteratedDeriv_eq, iteratedDeriv_succ']
  simp

lemma chiD_of_ge (m : ℕ) {x : ℝ} (hx : 2 / 3 ≤ x) : chiD (m + 1) x = 0 := by
  have hcl : IsClosed {y | chiD (m + 1) y = 0} := isClosed_eq (continuous_chiD _) continuous_const
  have hsub : Ioi (2 / 3 : ℝ) ⊆ {y | chiD (m + 1) y = 0} := fun y hy => chiD_of_gt m hy
  have := hcl.closure_subset_iff.2 hsub
  rw [closure_Ioi] at this
  exact this hx

lemma chiD_bdd (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |chiD m x| ≤ C := by
  rcases m with _ | m
  · refine ⟨1, zero_le_one, fun x => ?_⟩
    have e : chiD 0 x = chi x := by simp [chiD]
    rw [e, chi, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (1 / 3 : ℝ) (2 / 3)) (continuous_chiD (m + 1)).continuousOn
    refine ⟨|C|, abs_nonneg _, fun x => ?_⟩
    by_cases hx : x ∈ Icc (1 / 3 : ℝ) (2 / 3)
    · exact (hC x hx).trans (le_abs_self _)
    · rcases not_and_or.1 hx with h | h
      · rw [chiD_of_lt _ (not_le.1 h), abs_zero]; exact abs_nonneg _
      · rw [chiD_of_gt _ (not_le.1 h), abs_zero]; exact abs_nonneg _

/-- The bound of `χ^{(m)}`. -/
noncomputable def cChi (m : ℕ) : ℝ := (chiD_bdd m).choose

lemma cChi_nonneg (m : ℕ) : 0 ≤ cChi m := (chiD_bdd m).choose_spec.1

lemma abs_chiD_le (m : ℕ) (x : ℝ) : |chiD m x| ≤ cChi m := (chiD_bdd m).choose_spec.2 x

/-! ### The kernels -/

/-- `q_{k,a}(x) = e^{-2(k+1)x} (1 - e^{-2x})^a`. -/
noncomputable def qk (k : ℕ) (a x : ℝ) : ℝ := exp (-2 * ((k : ℝ) + 1) * x) * (1 - exp (-2 * x)) ^ a

lemma qd_eq_qk (x : ℝ) : qd d x = ((d : ℝ) - 2) * qk 0 (((d : ℝ) - 4) / 2) x := by
  simp only [qd, qk]
  rw [show -2 * (((0 : ℕ) : ℝ) + 1) * x = -2 * x by push_cast; ring]
  ring

lemma measurable_qk (k : ℕ) (a : ℝ) : Measurable (qk k a) := by
  unfold qk
  fun_prop

lemma hasDerivAt_qk (k : ℕ) (a : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (qk k a) (-2 * ((k : ℝ) + 1) * qk k a x + 2 * a * qk (k + 1) (a - 1) x) x := by
  have h1 : HasDerivAt (fun x => exp (-2 * ((k : ℝ) + 1) * x)) (-2 * ((k : ℝ) + 1) * exp (-2 * ((k : ℝ) + 1) * x)) x := by
    have := ((hasDerivAt_id x).const_mul (-2 * ((k : ℝ) + 1))).exp
    simpa [mul_comm] using this
  have h2 : HasDerivAt (fun x => 1 - exp (-2 * x)) (2 * exp (-2 * x)) x := by
    simpa using (hasDerivAt_exp_neg_two x).const_sub 1
  have hpos := one_sub_exp_pos hx
  have h3 := h1.mul (h2.rpow_const (p := a) (Or.inl hpos.ne'))
  refine h3.congr_deriv ?_
  simp only [qk]
  have e : exp (-2 * (((k + 1 : ℕ) : ℝ) + 1) * x) = exp (-2 * ((k : ℝ) + 1) * x) * exp (-2 * x) := by
    rw [← exp_add]; congr 1; push_cast; ring
  rw [e]
  ring

lemma abs_qk_le (k : ℕ) (a : ℝ) {x₀ x : ℝ} (hx₀ : 0 < x₀) (hx : x₀ ≤ x) :
    |qk k a x| ≤ (1 + (1 - exp (-2 * x₀)) ^ a) * exp (-2 * x) := by
  have hx0 : 0 < x := hx₀.trans_le hx
  have h1 := one_sub_exp_pos hx₀
  have h2 := one_sub_exp_pos hx0
  have hle : 1 - exp (-2 * x₀) ≤ 1 - exp (-2 * x) := by
    have : exp (-2 * x) ≤ exp (-2 * x₀) := exp_le_exp.2 (by linarith)
    linarith
  have key : (1 - exp (-2 * x)) ^ a ≤ 1 + (1 - exp (-2 * x₀)) ^ a := by
    rcases le_or_gt 0 a with hp | hp
    · have := Real.rpow_le_one h2.le (one_sub_exp_lt_one x).le hp
      have h3 : 0 ≤ (1 - exp (-2 * x₀)) ^ a := by positivity
      linarith
    · have := Real.rpow_le_rpow_of_nonpos h1 hle hp.le
      linarith
  have hk : exp (-2 * ((k : ℝ) + 1) * x) ≤ exp (-2 * x) := exp_le_exp.2 (by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith)
  unfold qk
  rw [abs_of_pos (mul_pos (exp_pos _) (Real.rpow_pos_of_pos h2 _))]
  have h4 : 0 ≤ (1 - exp (-2 * x)) ^ a := by positivity
  calc exp (-2 * ((k : ℝ) + 1) * x) * (1 - exp (-2 * x)) ^ a ≤ exp (-2 * x) * (1 + (1 - exp (-2 * x₀)) ^ a) :=
        mul_le_mul hk key h4 (exp_pos _).le
    _ = _ := mul_comm _ _

/-! ### The past path -/

/-- The class of past paths. -/
structure IsPast (η : ℝ → ℝ) : Prop where
  continuous : Continuous η
  integrable : IntegrableOn (fun v => exp (-2 * v) * η v) (Ioi 0)

/-- `‖η‖ = ∫_0^∞ e^{-2v} |η(v)| dv`. -/
noncomputable def pastNorm (η : ℝ → ℝ) : ℝ := ∫ v in Ioi 0, exp (-2 * v) * |η v|

lemma pastNorm_nonneg (η : ℝ → ℝ) : 0 ≤ pastNorm η :=
  integral_nonneg fun v => mul_nonneg (exp_pos _).le (abs_nonneg _)

lemma IsPast.integrable_abs {η : ℝ → ℝ} (hη : IsPast η) : IntegrableOn (fun v => exp (-2 * v) * |η v|) (Ioi 0) := by
  refine hη.integrable.abs.congr (ae_of_all _ fun v => ?_)
  simp only [abs_mul, abs_of_pos (exp_pos _)]

/-- `D_{k,a}(w) = ∫_0^∞ q_{k,a}(w+v) η(v) dv`. -/
noncomputable def dKer (k : ℕ) (a : ℝ) (η : ℝ → ℝ) (w : ℝ) : ℝ := ∫ v in Ioi 0, qk k a (w + v) * η v

/-- The bound of `q_{k,a}(w+v) η(v)` for `w ≥ x₀`. -/
lemma integrable_qk_mul {η : ℝ → ℝ} (hη : IsPast η) (k : ℕ) (a : ℝ) {w : ℝ} (hw : 0 < w) :
    IntegrableOn (fun v => qk k a (w + v) * η v) (Ioi 0) := by
  refine (hη.integrable_abs.const_mul (1 + (1 - exp (-2 * w)) ^ a)).mono'
    (((measurable_qk k a).comp (by fun_prop)).mul hη.continuous.measurable).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun v hv => ?_))
  have hv0 : (0 : ℝ) < v := hv
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 := abs_qk_le k a hw (by linarith : w ≤ w + v)
  have h2 : exp (-2 * (w + v)) ≤ exp (-2 * v) := exp_le_exp.2 (by nlinarith)
  have h3 : 0 ≤ 1 + (1 - exp (-2 * w)) ^ a := by
    have := one_sub_exp_pos hw
    positivity
  calc |qk k a (w + v)| * |η v| ≤ ((1 + (1 - exp (-2 * w)) ^ a) * exp (-2 * v)) * |η v| :=
        mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left h2 h3)) (abs_nonneg _)
    _ = _ := by ring

theorem hasDerivAt_dKer {η : ℝ → ℝ} (hη : IsPast η) (k : ℕ) (a : ℝ) {w : ℝ} (hw : 0 < w) :
    HasDerivAt (dKer k a η) (-2 * ((k : ℝ) + 1) * dKer k a η w + 2 * a * dKer (k + 1) (a - 1) η w) w := by
  set x₀ := w / 2 with hx₀
  have hx₀0 : 0 < x₀ := by positivity
  set c1 := 1 + (1 - exp (-2 * x₀)) ^ a with hc1
  set c2 := 1 + (1 - exp (-2 * x₀)) ^ (a - 1) with hc2
  have hc1p : 0 ≤ c1 := by
    have := one_sub_exp_pos hx₀0
    positivity
  have hc2p : 0 ≤ c2 := by
    have := one_sub_exp_pos hx₀0
    positivity
  have hball : Metric.ball w x₀ ∈ 𝓝 w := Metric.ball_mem_nhds _ hx₀0
  have hposb : ∀ w' ∈ Metric.ball w x₀, x₀ < w' := fun w' hw' => by
    have := (abs_lt.1 (by simpa [Real.dist_eq] using hw')).1
    linarith
  have hmeas : ∀ w', AEStronglyMeasurable (fun v => qk k a (w' + v) * η v) (volume.restrict (Ioi 0)) := fun w' =>
    (((measurable_qk k a).comp (by fun_prop)).mul hη.continuous.measurable).aestronglyMeasurable
  have hderF : ∀ w' v, 0 < w' → 0 < v → HasDerivAt (fun w => qk k a (w + v) * η v)
      ((-2 * ((k : ℝ) + 1) * qk k a (w' + v) + 2 * a * qk (k + 1) (a - 1) (w' + v)) * η v) w' := fun w' v h1 h2 => by
    have := (hasDerivAt_qk k a (by linarith : 0 < w' + v)).comp_add_const w' v
    exact this.mul_const _
  have hint1 := integrable_qk_mul hη k a hw
  have hint2 := integrable_qk_mul hη (k + 1) (a - 1) hw
  have hbdd : ∀ w' ∈ Metric.ball w x₀, ∀ v, 0 < v →
      ‖(-2 * ((k : ℝ) + 1) * qk k a (w' + v) + 2 * a * qk (k + 1) (a - 1) (w' + v)) * η v‖ ≤
        (2 * ((k : ℝ) + 1) * c1 + 2 * |a| * c2) * (exp (-2 * v) * |η v|) := fun w' hw' v hv => by
    have hp := hposb w' hw'
    have hle : x₀ ≤ w' + v := by linarith
    have he : exp (-2 * (w' + v)) ≤ exp (-2 * v) := exp_le_exp.2 (by nlinarith)
    have h1 := (abs_qk_le k a hx₀0 hle).trans (mul_le_mul_of_nonneg_left he hc1p)
    have h2 := (abs_qk_le (k + 1) (a - 1) hx₀0 hle).trans (mul_le_mul_of_nonneg_left he hc2p)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hk : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
    have h3 : |-2 * ((k : ℝ) + 1) * qk k a (w' + v) + 2 * a * qk (k + 1) (a - 1) (w' + v)| ≤
        2 * ((k : ℝ) + 1) * (c1 * exp (-2 * v)) + 2 * |a| * (c2 * exp (-2 * v)) := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, abs_neg, abs_two, abs_of_nonneg hk]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      · rw [abs_mul, abs_mul, abs_two]
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
    calc _ ≤ (2 * ((k : ℝ) + 1) * (c1 * exp (-2 * v)) + 2 * |a| * (c2 * exp (-2 * v))) * |η v| :=
          mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
      _ = _ := by ring
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun w v => qk k a (w + v) * η v)
    (F' := fun w v => (-2 * ((k : ℝ) + 1) * qk k a (w + v) + 2 * a * qk (k + 1) (a - 1) (w + v)) * η v)
    (bound := fun v => (2 * ((k : ℝ) + 1) * c1 + 2 * |a| * c2) * (exp (-2 * v) * |η v|))
    (μ := volume.restrict (Ioi 0)) hball (Eventually.of_forall hmeas) hint1
    (by
      refine AEStronglyMeasurable.mul ?_ hη.continuous.aestronglyMeasurable
      exact (((measurable_const.mul ((measurable_qk k a).comp (by fun_prop))).add
        (measurable_const.mul ((measurable_qk (k + 1) (a - 1)).comp (by fun_prop))))).aestronglyMeasurable)
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun v hv w' hw' => hbdd w' hw' v hv))
    (hη.integrable_abs.const_mul _)
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun v hv w' hw' =>
      hderF w' v (hx₀0.trans (hposb w' hw')) hv))).2
  have e : ∫ v in Ioi 0, (-2 * ((k : ℝ) + 1) * qk k a (w + v) + 2 * a * qk (k + 1) (a - 1) (w + v)) * η v =
      -2 * ((k : ℝ) + 1) * dKer k a η w + 2 * a * dKer (k + 1) (a - 1) η w := by
    have e1 : (fun v => (-2 * ((k : ℝ) + 1) * qk k a (w + v) + 2 * a * qk (k + 1) (a - 1) (w + v)) * η v) =
        fun v => -2 * ((k : ℝ) + 1) * (qk k a (w + v) * η v) + 2 * a * (qk (k + 1) (a - 1) (w + v) * η v) := by
      funext v; ring
    rw [e1, integral_add (hint1.const_mul _) (hint2.const_mul _), integral_const_mul, integral_const_mul]
    rfl
  rw [← e]
  exact key

/-- The decay of the memory, with a constant that does not depend on `η`. -/
theorem abs_dKer_le {η : ℝ → ℝ} (hη : IsPast η) (k : ℕ) (a : ℝ) {w : ℝ} (hw : 1 ≤ w) :
    |dKer k a η w| ≤ (1 + (1 - exp (-2)) ^ a) * exp (-2 * w) * pastNorm η := by
  have hpos : 0 ≤ 1 + (1 - exp (-2)) ^ a := by
    have := one_sub_exp_pos (u := 1) one_pos
    rw [mul_one] at this
    positivity
  rw [dKer, ← Real.norm_eq_abs, pastNorm, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hη.integrable_abs.const_mul _)
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun v hv => ?_))
  have hv0 : (0 : ℝ) < v := hv
  have h1 := abs_qk_le k a one_pos (by linarith : (1 : ℝ) ≤ w + v)
  rw [mul_one] at h1
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  have e : exp (-2 * (w + v)) = exp (-2 * w) * exp (-2 * v) := by rw [← exp_add]; congr 1; ring
  calc |qk k a (w + v)| * |η v| ≤ ((1 + (1 - exp (-2)) ^ a) * exp (-2 * (w + v))) * |η v| :=
        mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    _ = _ := by rw [e]; ring

/-! ### The cut-off memory and its derivatives -/

/-- `χ^{(m)}(w - u + 1) D_{k,a}(w)`. -/
noncomputable def term (u : ℝ) (η : ℝ → ℝ) (m k : ℕ) (a w : ℝ) : ℝ := chiD m (w - u + 1) * dKer k a η w

lemma term_of_le {u : ℝ} (η : ℝ → ℝ) (m k : ℕ) (a : ℝ) {w : ℝ} (hw : w ≤ u - 2 / 3) : term u η m k a w = 0 := by
  rw [term, chiD_of_le m (by linarith), zero_mul]

lemma hasDerivAt_term {u : ℝ} (hu : 3 ≤ u) {η : ℝ → ℝ} (hη : IsPast η) (m k : ℕ) (a w : ℝ) :
    HasDerivAt (term u η m k a)
      (term u η (m + 1) k a w + -2 * ((k : ℝ) + 1) * term u η m k a w + 2 * a * term u η m (k + 1) (a - 1) w) w := by
  rcases lt_or_ge 0 w with hw | hw
  · have h1' : HasDerivAt (fun w => chiD m (w - u + 1)) (chiD (m + 1) (w - u + 1)) w := by
      have := (hasDerivAt_chiD m (w - u + 1)).comp w (((hasDerivAt_id w).sub_const u).add_const 1)
      simpa [Function.comp_def] using this
    have h2 := h1'.mul (hasDerivAt_dKer hη k a hw)
    refine h2.congr_deriv ?_
    simp only [term]
    ring
  · have hev : term u η m k a =ᶠ[𝓝 w] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds (by linarith : w < u - 2 / 3)] with y hy
      exact term_of_le η m k a (le_of_lt hy)
    have hw' : w ≤ u - 2 / 3 := by linarith
    rw [term_of_le η _ _ _ hw', term_of_le η _ _ _ hw', term_of_le η _ _ _ hw']
    simp only [mul_zero, add_zero]
    exact (hasDerivAt_const w (0 : ℝ)).congr_of_eventuallyEq hev

/-- The constant of `D_{k,a}`. -/
noncomputable def cA (a : ℝ) : ℝ := 1 + (1 - exp (-2)) ^ a

lemma cA_nonneg (a : ℝ) : 0 ≤ cA a := by
  have := one_sub_exp_pos (u := 1) one_pos
  rw [mul_one] at this
  unfold cA
  positivity

/-- The bound of a term: `c e^{-2w} ‖η‖` on `[u - 1, ∞)`, and `0` before. -/
lemma abs_term_le {u : ℝ} (hu : 3 ≤ u) {η : ℝ → ℝ} (hη : IsPast η) (m k : ℕ) (a w : ℝ) :
    |term u η m k a w| ≤ cChi m * cA a * ((Ici (u - 1)).indicator (fun w => exp (-2 * w) * pastNorm η) w) := by
  have hc := mul_nonneg (cChi_nonneg m) (cA_nonneg a)
  have hN := pastNorm_nonneg η
  by_cases hw : w ∈ Ici (u - 1)
  · have hw1 : 1 ≤ w := by
      have : u - 1 ≤ w := hw
      linarith
    rw [indicator_of_mem hw, term, abs_mul]
    have h1 := abs_chiD_le m (w - u + 1)
    have h2 := abs_dKer_le hη k a hw1
    calc |chiD m (w - u + 1)| * |dKer k a η w| ≤ cChi m * ((1 + (1 - exp (-2)) ^ a) * exp (-2 * w) * pastNorm η) :=
          mul_le_mul h1 h2 (abs_nonneg _) (cChi_nonneg m)
      _ = _ := by rw [cA]; ring
  · have hw1 : w < u - 1 := not_le.1 hw
    rw [indicator_of_notMem hw, term_of_le η m k a (by linarith)]
    simp

/-- A finite sum of terms: `(c, m, k, a)` stands for `c χ^{(m)} D_{k,a}`. -/
abbrev Mono := ℝ × ℕ × ℕ × ℝ

/-- The value of a finite sum. -/
noncomputable def evalL (E : List Mono) (u : ℝ) (η : ℝ → ℝ) (w : ℝ) : ℝ :=
  (E.map fun M => M.1 * term u η M.2.1 M.2.2.1 M.2.2.2 w).sum

/-- The derivative of a finite sum. -/
noncomputable def derivL (E : List Mono) : List Mono :=
  E.flatMap fun M => [(M.1, M.2.1 + 1, M.2.2.1, M.2.2.2), (M.1 * (-2 * ((M.2.2.1 : ℝ) + 1)), M.2.1, M.2.2.1, M.2.2.2),
    (M.1 * (2 * M.2.2.2), M.2.1, M.2.2.1 + 1, M.2.2.2 - 1)]

/-- The bound of a finite sum. -/
noncomputable def boundL (E : List Mono) : ℝ := (E.map fun M => |M.1| * (cChi M.2.1 * cA M.2.2.2)).sum

lemma boundL_nonneg (E : List Mono) : 0 ≤ boundL E := by
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨M, -, rfl⟩ := List.mem_map.1 hx
  exact mul_nonneg (abs_nonneg _) (mul_nonneg (cChi_nonneg _) (cA_nonneg _))

lemma evalL_cons (M : Mono) (E : List Mono) (u : ℝ) (η : ℝ → ℝ) (w : ℝ) :
    evalL (M :: E) u η w = M.1 * term u η M.2.1 M.2.2.1 M.2.2.2 w + evalL E u η w := by
  simp [evalL]

lemma evalL_append (E E' : List Mono) (u : ℝ) (η : ℝ → ℝ) (w : ℝ) :
    evalL (E ++ E') u η w = evalL E u η w + evalL E' u η w := by
  simp [evalL]

lemma hasDerivAt_evalL {u : ℝ} (hu : 3 ≤ u) {η : ℝ → ℝ} (hη : IsPast η) (E : List Mono) (w : ℝ) :
    HasDerivAt (evalL E u η) (evalL (derivL E) u η w) w := by
  induction E with
  | nil =>
    have e : evalL [] u η = fun _ => 0 := by funext w; simp [evalL]
    have e2 : evalL (derivL []) u η w = 0 := by simp [evalL, derivL]
    rw [e, e2]
    exact hasDerivAt_const w (0 : ℝ)
  | cons M E ih =>
    have e : evalL (M :: E) u η = fun w => M.1 * term u η M.2.1 M.2.2.1 M.2.2.2 w + evalL E u η w := by
      funext w; exact evalL_cons M E u η w
    have e2 : derivL (M :: E) = [(M.1, M.2.1 + 1, M.2.2.1, M.2.2.2), (M.1 * (-2 * ((M.2.2.1 : ℝ) + 1)), M.2.1, M.2.2.1, M.2.2.2),
        (M.1 * (2 * M.2.2.2), M.2.1, M.2.2.1 + 1, M.2.2.2 - 1)] ++ derivL E := by
      simp [derivL]
    rw [e, e2, evalL_append]
    have h1 := ((hasDerivAt_term hu hη M.2.1 M.2.2.1 M.2.2.2 w).const_mul M.1).add ih
    refine h1.congr_deriv ?_
    simp only [evalL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring

lemma abs_evalL_le {u : ℝ} (hu : 3 ≤ u) {η : ℝ → ℝ} (hη : IsPast η) (E : List Mono) (w : ℝ) :
    |evalL E u η w| ≤ boundL E * ((Ici (u - 1)).indicator (fun w => exp (-2 * w) * pastNorm η) w) := by
  induction E with
  | nil => simp [evalL, boundL]
  | cons M E ih =>
    rw [evalL_cons]
    refine (abs_add_le _ _).trans ?_
    have h1 := abs_term_le hu hη M.2.1 M.2.2.1 M.2.2.2 w
    have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg M.1)
    rw [abs_mul]
    simp only [boundL, List.map_cons, List.sum_cons] at ih ⊢
    calc _ ≤ _ := add_le_add h2 ih
      _ = _ := by ring

lemma evalL_of_le (E : List Mono) {u : ℝ} (η : ℝ → ℝ) {w : ℝ} (hw : w ≤ u - 2 / 3) : evalL E u η w = 0 := by
  induction E with
  | nil => simp [evalL]
  | cons M E ih => rw [evalL_cons, ih, term_of_le η _ _ _ hw]; simp

/-- The start: `χ(w - u + 1) ∫ q_d(w+v) η(v) dv`. -/
noncomputable def listD (d : ℕ) : List Mono := [((d : ℝ) - 2, 0, 0, ((d : ℝ) - 4) / 2)]

lemma evalL_listD (u : ℝ) (η : ℝ → ℝ) (w : ℝ) :
    evalL (listD d) u η w = chi (w - u + 1) * ∫ v in Ioi 0, qd d (w + v) * η v := by
  have e : ∫ v in Ioi 0, qd d (w + v) * η v = ((d : ℝ) - 2) * dKer 0 (((d : ℝ) - 4) / 2) η w := by
    rw [dKer, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only [qd_eq_qk]
    ring
  have e2 : chiD 0 = chi := by funext x; simp [chiD]
  simp only [evalL, listD, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, term, e2, add_zero]
  rw [e]
  ring

/-- The sequence of derivatives of the cut-off memory. -/
noncomputable def memSeq (d : ℕ) (u : ℝ) (η : ℝ → ℝ) (i : ℕ) (w : ℝ) : ℝ := evalL (derivL^[i] (listD d)) u η w

/-- The constants of the cut-off memory. -/
noncomputable def bMem (d i : ℕ) : ℝ := boundL (derivL^[i] (listD d))

lemma hasDerivAt_memSeq {u : ℝ} (hu : 3 ≤ u) {η : ℝ → ℝ} (hη : IsPast η) (i : ℕ) (w : ℝ) :
    HasDerivAt (memSeq d u η i) (memSeq d u η (i + 1) w) w := by
  have := hasDerivAt_evalL hu hη (derivL^[i] (listD d)) w
  rwa [← Function.iterate_succ_apply' derivL i (listD d)] at this

lemma abs_memSeq_le {u : ℝ} (hu : 3 ≤ u) {η : ℝ → ℝ} (hη : IsPast η) (i : ℕ) (w : ℝ) :
    |memSeq d u η i w| ≤ bMem d i * ((Ici (u - 1)).indicator (fun w => exp (-2 * w) * pastNorm η) w) :=
  abs_evalL_le hu hη _ w

lemma memSeq_of_le (i : ℕ) {u : ℝ} (η : ℝ → ℝ) {w : ℝ} (hw : w ≤ u - 2 / 3) : memSeq d u η i w = 0 :=
  evalL_of_le _ η hw


end GMCTilings.Forgetting
