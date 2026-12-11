import GMCTilings.Field.MovingAverage
import Mathlib.Probability.Distributions.Beta

/-!
# The inversion of the kernel `q_d`, uniform in the dimension

Remark 2.H of T2 asks for `g` with `q_d * g = Φ'` (for odd `d` the source proves this by a Hardy space argument, [2, Prop 5.8]). Here is an
explicit inverse, the same in both parities. Put `a_n(x) = e^{-2x}(1 - e^{-2x})^n` and `p(x) = e^{-dx}(1 - e^{-2x})^{d/2}`. Then

* `∫_0^w a_n(w-s) ∏_{j≤n+1}(j + ½∂) f(s) ds = (n!/2) f(w)` for `f` vanishing on `(-∞, 0]` (repeated integration by parts: `conv_aKer_opG`);
* `q_d * p = ((d-2)/2) B a_{d-1}`, with `B = ∫_0^1 x^{(d-4)/2}(1-x)^{d/2} dx`: the substitution `x = (e^{2s}-1)/(e^{2w}-1)` (`conv_qd_pKer`).

So `H = c p * ∏_{j≤d}(j + ½∂) f` solves `Λ_w(H) = f(w)`: `lam_invH`. All the derivatives are carried in a sequence `F` (`DSeq`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology Real

namespace GMCTilings.Forgetting

variable {d : ℕ} {F : ℕ → ℝ → ℝ}

/-- `a_n(x) = e^{-2x} (1 - e^{-2x})^n`. -/
noncomputable def aKer (n : ℕ) (x : ℝ) : ℝ := exp (-2 * x) * (1 - exp (-2 * x)) ^ n

lemma continuous_aKer (n : ℕ) : Continuous (aKer n) := by unfold aKer; fun_prop

lemma hasDerivAt_exp_neg_two (x : ℝ) : HasDerivAt (fun x => exp (-2 * x)) (-2 * exp (-2 * x)) x := by
  have := ((hasDerivAt_id x).const_mul (-2 : ℝ)).exp
  simpa [mul_comm] using this

lemma hasDerivAt_aKer_zero (x : ℝ) : HasDerivAt (aKer 0) (-2 * aKer 0 x) x := by
  have e : aKer 0 = fun x => exp (-2 * x) := by funext y; simp [aKer]
  rw [e]
  exact hasDerivAt_exp_neg_two x

lemma hasDerivAt_aKer_succ (n : ℕ) (x : ℝ) :
    HasDerivAt (aKer (n + 1)) (2 * ((n : ℝ) + 1) * aKer n x - 2 * ((n : ℝ) + 2) * aKer (n + 1) x) x := by
  have h1 := hasDerivAt_exp_neg_two x
  have h2 : HasDerivAt (fun x => 1 - exp (-2 * x)) (2 * exp (-2 * x)) x := by
    simpa using h1.const_sub 1
  have h3 := h1.mul (h2.pow (n + 1))
  refine h3.congr_deriv ?_
  simp only [aKer, Pi.pow_apply, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  rw [pow_succ (1 - exp (-2 * x)) n]
  ring

/-- A sequence of successive derivatives, vanishing on `(-∞, 0]`. -/
structure DSeq (F : ℕ → ℝ → ℝ) : Prop where
  hasDeriv : ∀ i x, HasDerivAt (F i) (F (i + 1) x) x
  zero : ∀ i x, x ≤ 0 → F i x = 0

lemma DSeq.continuous (hF : DSeq F) (i : ℕ) : Continuous (F i) :=
  continuous_iff_continuousAt.2 fun x => (hF.hasDeriv i x).continuousAt

/-- `j + ½∂`, on a sequence of derivatives. -/
noncomputable def opT (j : ℝ) (F : ℕ → ℝ → ℝ) (i : ℕ) (x : ℝ) : ℝ := j * F i x + 1 / 2 * F (i + 1) x

lemma DSeq.opT (hF : DSeq F) (j : ℝ) : DSeq (opT j F) where
  hasDeriv i x := by
    have := ((hF.hasDeriv i x).const_mul j).add ((hF.hasDeriv (i + 1) x).const_mul (1 / 2 : ℝ))
    exact this
  zero i x hx := by simp [Forgetting.opT, hF.zero _ x hx]

/-- `(n + ½∂) ⋯ (1 + ½∂)`. -/
noncomputable def opG : ℕ → (ℕ → ℝ → ℝ) → ℕ → ℝ → ℝ
  | 0, F => F
  | n + 1, F => opT ((n : ℝ) + 1) (opG n F)

lemma DSeq.opG (hF : DSeq F) (n : ℕ) : DSeq (opG n F) := by
  induction n with
  | zero => exact hF
  | succ n ih => exact ih.opT _

/-- The integration by parts, with `a_n(w - s)`. -/
lemma conv_parts (hF : DSeq F) {a a' : ℝ → ℝ} (ha : ∀ x, HasDerivAt a (a' x) x) (ha' : Continuous a') (w : ℝ) :
    ∫ s in (0 : ℝ)..w, a (w - s) * F 1 s = a 0 * F 0 w + ∫ s in (0 : ℝ)..w, a' (w - s) * F 0 s := by
  have hu : ∀ s ∈ uIcc 0 w, HasDerivAt (fun s => a (w - s)) (-a' (w - s)) s := fun s _ => by
    have := (ha (w - s)).comp s ((hasDerivAt_id s).const_sub w)
    simp only [mul_neg, mul_one] at this
    exact this
  have hv : ∀ s ∈ uIcc 0 w, HasDerivAt (F 0) (F 1 s) s := fun s _ => hF.hasDeriv 0 s
  have hci : IntervalIntegrable (fun s => -a' (w - s)) volume 0 w :=
    (Continuous.neg (ha'.comp (by fun_prop))).intervalIntegrable _ _
  have := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hci ((hF.continuous 1).intervalIntegrable _ _)
  rw [this, hF.zero 0 0 le_rfl, mul_zero, sub_zero, sub_self]
  simp only [neg_mul, intervalIntegral.integral_neg, sub_neg_eq_add]

/-- The base of the ladder: `∫_0^w a_0(w-s)(1 + ½∂)f(s)ds = ½ f(w)`. -/
lemma conv_aKer_zero (hF : DSeq F) (w : ℝ) :
    ∫ s in (0 : ℝ)..w, aKer 0 (w - s) * opT 1 F 0 s = 1 / 2 * F 0 w := by
  have hc0 : Continuous fun s => aKer 0 (w - s) * F 0 s :=
    ((continuous_aKer 0).comp (by fun_prop)).mul (hF.continuous 0)
  have hc1 : Continuous fun s => aKer 0 (w - s) * F 1 s :=
    ((continuous_aKer 0).comp (by fun_prop)).mul (hF.continuous 1)
  have hp := conv_parts hF hasDerivAt_aKer_zero (continuous_const.mul (continuous_aKer 0)) w
  have e : (fun s => aKer 0 (w - s) * opT 1 F 0 s) =
      fun s => aKer 0 (w - s) * F 0 s + 1 / 2 * (aKer 0 (w - s) * F 1 s) := by
    funext s; simp only [opT]; ring
  rw [e, intervalIntegral.integral_add (hc0.intervalIntegrable _ _) ((hc1.const_mul _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, hp]
  have e2 : (fun s => -2 * aKer 0 (w - s) * F 0 s) = fun s => -2 * (aKer 0 (w - s) * F 0 s) := by
    funext s; ring
  rw [e2, intervalIntegral.integral_const_mul]
  simp [aKer]
  ring

/-- The step of the ladder: `∫_0^w a_{n+1}(w-s)(n+2 + ½∂)f(s)ds = (n+1) ∫_0^w a_n(w-s) f(s) ds`. -/
lemma conv_aKer_succ (hF : DSeq F) (n : ℕ) (w : ℝ) :
    ∫ s in (0 : ℝ)..w, aKer (n + 1) (w - s) * opT ((n : ℝ) + 2) F 0 s =
      ((n : ℝ) + 1) * ∫ s in (0 : ℝ)..w, aKer n (w - s) * F 0 s := by
  have hca : ∀ m, Continuous fun s => aKer m (w - s) := fun m => (continuous_aKer m).comp (by fun_prop)
  have hc0 : ∀ m, Continuous fun s => aKer m (w - s) * F 0 s := fun m => (hca m).mul (hF.continuous 0)
  have hc1 : Continuous fun s => aKer (n + 1) (w - s) * F 1 s := (hca _).mul (hF.continuous 1)
  have hp := conv_parts hF (hasDerivAt_aKer_succ n)
    (((continuous_aKer n).const_mul _).sub ((continuous_aKer (n + 1)).const_mul _)) w
  have e : (fun s => aKer (n + 1) (w - s) * opT ((n : ℝ) + 2) F 0 s) =
      fun s => ((n : ℝ) + 2) * (aKer (n + 1) (w - s) * F 0 s) + 1 / 2 * (aKer (n + 1) (w - s) * F 1 s) := by
    funext s; simp only [opT]; ring
  have e2 : (fun s => (2 * ((n : ℝ) + 1) * aKer n (w - s) - 2 * ((n : ℝ) + 2) * aKer (n + 1) (w - s)) * F 0 s) =
      fun s => 2 * ((n : ℝ) + 1) * (aKer n (w - s) * F 0 s) - 2 * ((n : ℝ) + 2) * (aKer (n + 1) (w - s) * F 0 s) := by
    funext s; ring
  rw [e, intervalIntegral.integral_add (((hc0 _).const_mul _).intervalIntegrable _ _) ((hc1.const_mul _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hp, e2,
    intervalIntegral.integral_sub (((hc0 _).const_mul _).intervalIntegrable _ _) (((hc0 _).const_mul _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have : aKer (n + 1) 0 = 0 := by simp [aKer]
  rw [this]
  ring

/-- **The ladder.** `∫_0^w a_n(w-s) ∏_{j≤n+1}(j + ½∂) f(s) ds = (n!/2) f(w)`. -/
theorem conv_aKer_opG (hF : DSeq F) (n : ℕ) (w : ℝ) :
    ∫ s in (0 : ℝ)..w, aKer n (w - s) * opG (n + 1) F 0 s = (n.factorial : ℝ) / 2 * F 0 w := by
  induction n with
  | zero =>
    have := conv_aKer_zero hF w
    simp only [opG] at *
    have e : ((0 : ℕ) : ℝ) + 1 = 1 := by simp
    rw [e, this]
    simp
  | succ n ih =>
    have h := conv_aKer_succ (hF.opG (n + 1)) n w
    have e : opG (n + 1 + 1) F 0 = opT ((n : ℝ) + 2) (opG (n + 1) F) 0 := by
      funext s
      simp only [opG]
      push_cast
      ring_nf
    rw [e, h, ih, Nat.factorial_succ]
    push_cast
    ring

/-- `p(x) = e^{-dx} (1 - e^{-2x})^{d/2}`. -/
noncomputable def pKer (d : ℕ) (x : ℝ) : ℝ := exp (-(d : ℝ) * x) * (1 - exp (-2 * x)) ^ ((d : ℝ) / 2)

/-- `B = ∫_0^1 x^{(d-4)/2} (1-x)^{d/2} dx`. -/
noncomputable def betaD (d : ℕ) : ℝ := ∫ x in Ioo (0 : ℝ) 1, x ^ (((d : ℝ) - 4) / 2) * (1 - x) ^ ((d : ℝ) / 2)

lemma integrableOn_betaD (hd : 3 ≤ d) :
    IntegrableOn (fun x : ℝ => x ^ (((d : ℝ) - 4) / 2) * (1 - x) ^ ((d : ℝ) / 2)) (Ioo 0 1) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : IntegrableOn (fun x : ℝ => x ^ (((d : ℝ) - 4) / 2)) (Ioo 0 1) := by
    have := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := ((d : ℝ) - 4) / 2) (by linarith)
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at this
    exact this
  refine h1.mono' ?_ ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun x hx => ?_))
  · exact (((measurable_id.pow_const _).mul ((measurable_const.sub measurable_id).pow_const _)).aestronglyMeasurable)
  · have hx0 : 0 ≤ x := hx.1.le
    have hx1 : 0 ≤ 1 - x := by linarith [hx.2]
    have h3 : (1 - x) ^ ((d : ℝ) / 2) ≤ 1 := Real.rpow_le_one hx1 (by linarith [hx.1]) (by positivity)
    have h4 : 0 ≤ x ^ (((d : ℝ) - 4) / 2) := by positivity
    have h5 : 0 ≤ (1 - x) ^ ((d : ℝ) / 2) := by positivity
    rw [Real.norm_of_nonneg (by positivity)]
    nlinarith

lemma betaD_pos (hd : 3 ≤ d) : 0 < betaD d := by
  unfold betaD
  rw [setIntegral_pos_iff_support_of_nonneg_ae ?_ (integrableOn_betaD hd)]
  · have hsub : Ioo (0 : ℝ) 1 ⊆ Function.support fun x : ℝ => x ^ (((d : ℝ) - 4) / 2) * (1 - x) ^ ((d : ℝ) / 2) := by
      intro x hx
      have h1 : 0 < x ^ (((d : ℝ) - 4) / 2) := Real.rpow_pos_of_pos hx.1 _
      have h2 : 0 < (1 - x) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos (by linarith [hx.2]) _
      exact (mul_pos h1 h2).ne'
    have : Ioo (0 : ℝ) 1 ⊆ (Function.support fun x : ℝ => x ^ (((d : ℝ) - 4) / 2) * (1 - x) ^ ((d : ℝ) / 2)) ∩ Ioo 0 1 :=
      fun x hx => ⟨hsub hx, hx⟩
    refine lt_of_lt_of_le ?_ (measure_mono this)
    simp
  · refine (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun x hx => ?_)
    have h1 : 0 < x ^ (((d : ℝ) - 4) / 2) := Real.rpow_pos_of_pos hx.1 _
    have h2 : 0 < (1 - x) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos (by linarith [hx.2]) _
    exact (mul_pos h1 h2).le

/-- The pointwise form of the substitution `x = (e^{2s}-1)/(e^{2w}-1)`. -/
lemma qd_mul_pKer_eq (hd : 3 ≤ d) {s w : ℝ} (hs : 0 < s) (hsw : s < w) :
    qd d s * pKer d (w - s) = ((d : ℝ) - 2) / 2 * aKer (d - 1) w *
      (2 * exp (2 * s) / (exp (2 * w) - 1) *
        (((exp (2 * s) - 1) / (exp (2 * w) - 1)) ^ (((d : ℝ) - 4) / 2) *
          (1 - (exp (2 * s) - 1) / (exp (2 * w) - 1)) ^ ((d : ℝ) / 2))) := by
  have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  set y := exp (2 * s) with hy
  set Y := exp (2 * w) with hY
  have hy1 : 1 < y := by rw [hy]; exact one_lt_exp_iff.2 (by linarith)
  have hyY : y < Y := by rw [hy, hY]; exact exp_lt_exp.2 (by linarith)
  have hy0 : 0 < y := by linarith
  have hY0 : 0 < Y := by linarith
  have hA : 0 < y - 1 := by linarith
  have hB : 0 < Y - y := by linarith
  have hC : 0 < Y - 1 := by linarith
  have e1 : exp (-2 * s) = 1 / y := by rw [hy, one_div, ← exp_neg]; congr 1; ring
  have e2 : exp (-2 * w) = 1 / Y := by rw [hY, one_div, ← exp_neg]; congr 1; ring
  have e3 : exp (-2 * (w - s)) = y / Y := by rw [hy, hY, ← exp_sub]; congr 1; ring
  have e4 : exp (-(d : ℝ) * (w - s)) = (y / Y) ^ ((d : ℝ) / 2) := by
    rw [← e3, ← exp_mul]; congr 1; ring
  have e5 : 1 - (y - 1) / (Y - 1) = (Y - y) / (Y - 1) := by field_simp; ring
  have e6 : 1 - 1 / y = (y - 1) / y := by field_simp
  have e7 : 1 - y / Y = (Y - y) / Y := by field_simp
  have e8 : 1 - 1 / Y = (Y - 1) / Y := by field_simp
  rw [e5]
  simp only [qd, pKer, aKer, e1, e2, e3, e4, e6, e7, e8]
  rw [Real.div_rpow hA.le hy0.le, Real.div_rpow hy0.le hY0.le, Real.div_rpow hB.le hY0.le,
    Real.div_rpow hA.le hC.le, Real.div_rpow hB.le hC.le, div_pow]
  set e := ((d : ℝ) - 4) / 2 with he
  set f := (d : ℝ) / 2 with hf
  have hfe : f = e + 2 := by rw [he, hf]; ring
  have hyf : y ^ f = y ^ e * y ^ 2 := by
    rw [hfe, Real.rpow_add hy0]; norm_cast
  have hCf : (Y - 1) ^ f = (Y - 1) ^ e * (Y - 1) ^ 2 := by
    rw [hfe, Real.rpow_add hC]; norm_cast
  have hCd : (Y - 1) ^ (d - 1) = (Y - 1) ^ f * (Y - 1) ^ f / (Y - 1) := by
    rw [← Real.rpow_add hC, eq_div_iff hC.ne', ← Real.rpow_natCast, hd1, ← Real.rpow_add_one hC.ne']
    congr 1; rw [hf]; ring
  have hYd : Y ^ (d - 1) = Y ^ f * Y ^ f / Y := by
    rw [← Real.rpow_add hY0, eq_div_iff hY0.ne', ← Real.rpow_natCast, hd1, ← Real.rpow_add_one hY0.ne']
    congr 1; rw [hf]; ring
  rw [hCd, hYd, hyf, hCf]
  have h1 : 0 < y ^ e := by positivity
  have h2 : 0 < (Y - 1) ^ e := by positivity
  have h3 : 0 < Y ^ f := by positivity
  field_simp

/-- **The Beta convolution:** `q_d * p = ((d-2)/2) B a_{d-1}`. -/
theorem conv_qd_pKer (hd : 3 ≤ d) {w : ℝ} (hw : 0 < w) :
    ∫ s in Ioo 0 w, qd d s * pKer d (w - s) = ((d : ℝ) - 2) / 2 * betaD d * aKer (d - 1) w := by
  set Y := exp (2 * w) with hY
  have hY1 : 1 < Y := by rw [hY]; exact one_lt_exp_iff.2 (by linarith)
  have hC : 0 < Y - 1 := by linarith
  let φ : ℝ → ℝ := fun s => (exp (2 * s) - 1) / (Y - 1)
  let φ' : ℝ → ℝ := fun s => 2 * exp (2 * s) / (Y - 1)
  have hφd : ∀ s ∈ Ioo 0 w, HasDerivWithinAt φ (φ' s) (Ioo 0 w) s := fun s _ => by
    have h1 : HasDerivAt (fun s => exp (2 * s)) (2 * exp (2 * s)) s := by
      have := ((hasDerivAt_id s).const_mul (2 : ℝ)).exp
      simpa [mul_comm] using this
    exact ((h1.sub_const 1).div_const (Y - 1)).hasDerivWithinAt
  have hφm : StrictMono φ := fun a b hab => by
    apply div_lt_div_of_pos_right _ hC
    have : exp (2 * a) < exp (2 * b) := exp_lt_exp.2 (by linarith)
    linarith
  have himg : φ '' Ioo 0 w = Ioo 0 1 := by
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      have h0 : φ 0 = 0 := by simp [φ]
      have h1 : φ w = 1 := by simp only [φ, ← hY]; exact div_self hC.ne'
      exact ⟨h0 ▸ hφm hs.1, h1 ▸ hφm hs.2⟩
    · rintro ⟨h0, h1⟩
      have hpos : 0 < x * (Y - 1) + 1 := by positivity
      refine ⟨Real.log (x * (Y - 1) + 1) / 2, ⟨?_, ?_⟩, ?_⟩
      · have : 0 < Real.log (x * (Y - 1) + 1) := Real.log_pos (by nlinarith)
        linarith
      · have : Real.log (x * (Y - 1) + 1) < 2 * w := by
          rw [Real.log_lt_iff_lt_exp hpos, ← hY]; nlinarith
        linarith
      · simp only [φ]
        rw [show 2 * (Real.log (x * (Y - 1) + 1) / 2) = Real.log (x * (Y - 1) + 1) by ring, Real.exp_log hpos]
        field_simp
        ring
  have hchg := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hφd hφm.injective.injOn
    (fun x : ℝ => x ^ (((d : ℝ) - 4) / 2) * (1 - x) ^ ((d : ℝ) / 2))
  rw [himg] at hchg
  have hB : betaD d = ∫ s in Ioo 0 w, φ' s * (φ s ^ (((d : ℝ) - 4) / 2) * (1 - φ s) ^ ((d : ℝ) / 2)) := by
    unfold betaD
    rw [hchg]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ => ?_
    have : 0 ≤ φ' s := by simp only [φ']; positivity
    simp only [smul_eq_mul]
    rw [abs_of_nonneg this]
  have e : ((d : ℝ) - 2) / 2 * betaD d * aKer (d - 1) w =
      ∫ s in Ioo 0 w, ((d : ℝ) - 2) / 2 * aKer (d - 1) w * (φ' s * (φ s ^ (((d : ℝ) - 4) / 2) * (1 - φ s) ^ ((d : ℝ) / 2))) := by
    rw [integral_const_mul, ← hB]; ring
  rw [e]
  exact setIntegral_congr_fun measurableSet_Ioo fun s hs => qd_mul_pKer_eq hd hs.1 hs.2

/-- `p` extended by `0` to `(-∞, 0]`. -/
noncomputable def pTil (d : ℕ) : ℝ → ℝ := (Ioi (0 : ℝ)).indicator (pKer d)

lemma pTil_nonneg (x : ℝ) : 0 ≤ pTil d x := by
  unfold pTil
  refine indicator_nonneg (fun x hx => ?_) x
  have h1 : 0 ≤ 1 - exp (-2 * x) := (one_sub_exp_pos hx).le
  unfold pKer
  positivity

lemma pTil_le (hd : 3 ≤ d) (x : ℝ) : pTil d x ≤ (Ioi (0 : ℝ)).indicator (fun x => exp (-3 * x)) x := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  unfold pTil
  by_cases hx : x ∈ Ioi (0 : ℝ)
  · have hx0 : (0 : ℝ) < x := hx
    rw [indicator_of_mem hx, indicator_of_mem hx]
    have h1 := one_sub_exp_pos hx0
    have h2 := one_sub_exp_lt_one x
    have h3 : (1 - exp (-2 * x)) ^ ((d : ℝ) / 2) ≤ 1 := Real.rpow_le_one h1.le h2.le (by positivity)
    have h4 : exp (-(d : ℝ) * x) ≤ exp (-3 * x) := exp_le_exp.2 (by nlinarith)
    unfold pKer
    calc _ ≤ exp (-(d : ℝ) * x) * 1 := mul_le_mul_of_nonneg_left h3 (exp_pos _).le
      _ ≤ _ := by rw [mul_one]; exact h4
  · rw [indicator_of_notMem hx, indicator_of_notMem hx]

lemma measurable_pTil (d : ℕ) : Measurable (pTil d) := by
  unfold pTil pKer
  refine Measurable.indicator ?_ measurableSet_Ioi
  fun_prop

lemma integrable_exp_neg_three : Integrable ((Ioi (0 : ℝ)).indicator fun x => exp (-3 * x)) := by
  rw [integrable_indicator_iff measurableSet_Ioi]
  exact integrableOn_exp_mul_Ioi (by norm_num) 0

lemma integrable_pTil (hd : 3 ≤ d) : Integrable (pTil d) := by
  refine integrable_exp_neg_three.mono' (measurable_pTil d).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (pTil_nonneg x)]
  exact pTil_le hd x

/-- `(p * f)(w) = ∫ p(x) f(w - x) dx`. -/
noncomputable def convP (d : ℕ) (f : ℝ → ℝ) (w : ℝ) : ℝ := ∫ x, pTil d x * f (w - x)

lemma integrable_convP (hd : 3 ≤ d) {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) (w : ℝ) :
    Integrable fun x => pTil d x * f (w - x) := by
  refine (integrable_pTil hd).mul_bdd (c := C) (hf.comp (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]
  exact hC _

lemma hasDerivAt_convP (hd : 3 ≤ d) {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : Continuous f') {C C' : ℝ}
    (hC : ∀ x, |f x| ≤ C) (hC' : ∀ x, |f' x| ≤ C') (w : ℝ) : HasDerivAt (convP d f) (convP d f' w) w := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun w x => pTil d x * f (w - x))
    (F' := fun w x => pTil d x * f' (w - x)) (bound := fun x => pTil d x * C') (s := univ) univ_mem
    (Eventually.of_forall fun w => (integrable_convP hd hfc hC w).aestronglyMeasurable)
    (integrable_convP hd hfc hC w) (integrable_convP hd hf' hC' w).aestronglyMeasurable
    (ae_of_all _ fun x w _ => ?_) ((integrable_pTil hd).mul_const _) (ae_of_all _ fun x w _ => ?_)).2
  · rw [norm_mul, Real.norm_of_nonneg (pTil_nonneg x), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hC' _) (pTil_nonneg x)
  · have := (hf (w - x)).comp_sub_const w x
    exact this.const_mul _

/-- The constant of the inverse. -/
noncomputable def cInv (d : ℕ) : ℝ := 4 / (((d : ℝ) - 2) * betaD d * ((d - 1).factorial : ℝ))

/-- The sequence of derivatives of `H = c p * ∏_{j≤d}(j + ½∂) f`. -/
noncomputable def invH (d : ℕ) (F : ℕ → ℝ → ℝ) (i : ℕ) (w : ℝ) : ℝ := cInv d * convP d (opG d F i) w

/-- `F` and its derivatives are bounded. -/
def BddSeq (F : ℕ → ℝ → ℝ) : Prop := ∀ i, ∃ C, ∀ x, |F i x| ≤ C

lemma BddSeq.opT (hb : BddSeq F) (j : ℝ) : BddSeq (opT j F) := fun i => by
  obtain ⟨C, hC⟩ := hb i
  obtain ⟨C', hC'⟩ := hb (i + 1)
  refine ⟨|j| * C + 1 / 2 * C', fun x => ?_⟩
  simp only [Forgetting.opT]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  exact add_le_add (mul_le_mul_of_nonneg_left (hC x) (abs_nonneg _)) (mul_le_mul_of_nonneg_left (hC' x) (by norm_num))

lemma BddSeq.opG (hb : BddSeq F) (n : ℕ) : BddSeq (opG n F) := by
  induction n with
  | zero => exact hb
  | succ n ih => exact ih.opT _

lemma invH_zero (hF : DSeq F) (i : ℕ) (w : ℝ) (hw : w ≤ 0) : invH d F i w = 0 := by
  have : ∀ x, pTil d x * opG d F i (w - x) = 0 := fun x => by
    by_cases hx : x ∈ Ioi (0 : ℝ)
    · rw [(hF.opG d).zero i (w - x) (by linarith [show (0 : ℝ) < x from hx]), mul_zero]
    · rw [pTil, indicator_of_notMem hx, zero_mul]
  simp [invH, convP, this]

theorem DSeq.invH (hd : 3 ≤ d) (hF : DSeq F) (hb : BddSeq F) : DSeq (Forgetting.invH d F) where
  hasDeriv i w := by
    obtain ⟨C, hC⟩ := hb.opG d i
    obtain ⟨C', hC'⟩ := hb.opG d (i + 1)
    exact (hasDerivAt_convP hd ((hF.opG d).hasDeriv i) ((hF.opG d).continuous (i + 1)) hC hC' w).const_mul _
  zero i w hw := invH_zero hF i w hw

/-- The inner integral after the swap. -/
lemma integral_qd_pTil (hd : 3 ≤ d) {w z : ℝ} (hz : 0 < z) (hzw : z < w) :
    ∫ t in Ioc 0 w, qd d t * pTil d (z - t) = ((d : ℝ) - 2) / 2 * betaD d * aKer (d - 1) z := by
  have hsub : Ioo 0 z ⊆ Ioc 0 w := fun t ht => ⟨ht.1, ht.2.le.trans hzw.le⟩
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc hsub (f := fun t => qd d t * pTil d (z - t)),
    ← conv_qd_pKer hd hz]
  · refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have : z - t ∈ Ioi (0 : ℝ) := by
      show 0 < z - t
      linarith [ht.2]
    simp only [pTil, indicator_of_mem this]
  · intro t ht
    have ht2 : z ≤ t := by
      by_contra hcon
      exact ht.2 ⟨ht.1.1, not_le.1 hcon⟩
    have : z - t ∉ Ioi (0 : ℝ) := by
      simp only [mem_Ioi, not_lt]
      linarith
    simp only [pTil, indicator_of_notMem this, mul_zero]

/-- **The inversion.** `Λ_w(H) = f(w)` for `H = c p * ∏_{j≤d}(j + ½∂) f`, `w ≥ 0`. -/
theorem lam_invH (hd : 3 ≤ d) (hF : DSeq F) (hb : BddSeq F) {w : ℝ} (hw : 0 ≤ w) :
    Lam d w (invH d F 0) = F 0 w := by
  rcases hw.eq_or_lt with rfl | hw
  · simp [Lam, hF.zero 0 0 le_rfl]
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  set ψ := opG d F 0 with hψ
  have hψc : Continuous ψ := (hF.opG d).continuous 0
  have hψz : ∀ x, x ≤ 0 → ψ x = 0 := (hF.opG d).zero 0
  obtain ⟨C, hC⟩ := hb.opG d 0
  have hq : IntegrableOn (qd d) (Ioc 0 w) := (integrableOn_qd hd).mono_set Ioc_subset_Ioi_self
  -- the reflection
  have e1 : Lam d w (invH d F 0) = cInv d * ∫ t in Ioc 0 w, qd d t * convP d ψ (w - t) := by
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := w) (fun t => qd d t * invH d F 0 (w - t)) w
    simp only [sub_sub_cancel, sub_self, sub_zero] at this
    rw [Lam, this, intervalIntegral.integral_of_le hw.le, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
    simp only [invH]
    ring
  -- the translation
  have e2 : ∀ t, convP d ψ (w - t) = ∫ z, pTil d (z - t) * ψ (w - z) := fun t => by
    show (∫ x, pTil d x * ψ (w - t - x)) = _
    rw [← integral_sub_right_eq_self (μ := volume) (fun x => pTil d x * ψ (w - t - x)) t]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show pTil d (z - t) * ψ (w - t - (z - t)) = _
    congr 2
    ring
  -- the swap
  have hint : Integrable (Function.uncurry fun (z t : ℝ) => qd d t * (pTil d (z - t) * ψ (w - z)))
      (volume.prod (volume.restrict (Ioc 0 w))) := by
    have h1 := Integrable.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) (μ := volume)
      (ν := volume.restrict (Ioc 0 w)) hq (integrable_pTil hd)
    have h2 := h1.mul_bdd (c := C) (g := fun p : ℝ × ℝ => ψ (w - p.1))
      (hψc.comp (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs]; exact hC _)
    refine h2.congr (ae_of_all _ fun p => ?_)
    simp only [Function.uncurry, ContinuousLinearMap.mul_apply']
    ring
  have e3 : ∫ t in Ioc 0 w, qd d t * convP d ψ (w - t) =
      ∫ z, ∫ t in Ioc 0 w, qd d t * (pTil d (z - t) * ψ (w - z)) := by
    rw [integral_integral_swap hint]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
    simp only [e2, integral_const_mul]
  -- the inner integral
  have e4 : ∀ z, (∫ t in Ioc 0 w, qd d t * (pTil d (z - t) * ψ (w - z))) =
      (∫ t in Ioc 0 w, qd d t * pTil d (z - t)) * ψ (w - z) := fun z => by
    rw [← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
    ring
  have e5 : ∫ z, (∫ t in Ioc 0 w, qd d t * pTil d (z - t)) * ψ (w - z) =
      ∫ z in Ioo 0 w, ((d : ℝ) - 2) / 2 * betaD d * (aKer (d - 1) z * ψ (w - z)) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo 0 w)]
    · refine setIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
      show (∫ t in Ioc 0 w, qd d t * pTil d (z - t)) * ψ (w - z) = _
      rw [integral_qd_pTil hd hz.1 hz.2]
      ring
    · intro z hz
      by_cases h0 : z ≤ 0
      · have : (∫ t in Ioc 0 w, qd d t * pTil d (z - t)) = 0 := by
          rw [setIntegral_congr_fun (g := fun _ => (0 : ℝ)) measurableSet_Ioc]
          · simp
          · intro t ht
            have : z - t ∉ Ioi (0 : ℝ) := by
              simp only [mem_Ioi, not_lt]
              linarith [ht.1]
            simp only [pTil, indicator_of_notMem this, mul_zero]
        rw [this, zero_mul]
      · have h1 : w ≤ z := by
          by_contra hcon
          exact hz ⟨not_le.1 h0, not_le.1 hcon⟩
        rw [hψz _ (by linarith), mul_zero]
  have e6 : ∫ z in Ioo 0 w, aKer (d - 1) z * ψ (w - z) = ((d - 1).factorial : ℝ) / 2 * F 0 w := by
    have h := conv_aKer_opG hF (d - 1) w
    have hd1 : d - 1 + 1 = d := by omega
    rw [hd1, intervalIntegral.integral_of_le hw.le] at h
    rw [← h, ← integral_Ioc_eq_integral_Ioo]
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := w) (fun s => aKer (d - 1) (w - s) * ψ s) w
    simp only [sub_sub_cancel, sub_self, sub_zero] at this
    rw [intervalIntegral.integral_of_le hw.le, intervalIntegral.integral_of_le hw.le] at this
    exact this
  simp_rw [e4] at e3
  rw [e1, e3, e5, integral_const_mul, e6, cInv]
  have h1 := betaD_pos hd
  have h2 : (0 : ℝ) < (d : ℝ) - 2 := by linarith
  have h3 : (0 : ℝ) < ((d - 1).factorial : ℝ) := by positivity
  field_simp
  ring

end GMCTilings.Forgetting
