import MinkowskiContent.Filtration.Markov

/-!
# Far-apart decorrelation and the `L²` increment bound (blueprint C, node F5)

Source: [MC] §10 (the `L²` bound for the martingale increments of `H^a_t`), §11 ((11.6)); blueprint `blueprint/C.md`
§C.F, **F5**.

For `0 ≤ s ≤ t` and bounded Borel `f` (`|f| ≤ M`), `V_x = V^t_x = e^{dt} f(Y^a_t(x)) 1{t < τ_a(x)}` and
`V̄_x = e^{ds} (P_{t-s} f)(Y^a_s(x)) 1{s < τ_a(x)}` (its one-step mean, F4); `cVar … x = V_x − V̄_x`.

* **F5 (a)** `integral_cVar_mul_cVar_eq_zero`: if `|x − x'| ≥ 2e^{-s}`, `E[(V_x − V̄_x)(V_{x'} − V̄_{x'})] = 0`.
* `integral_cVar_sq_le`: `E(V_x − V̄_x)² ≤ E V_x² = e^{dt} (P_t f²)(a)` (`a > 0`; the right side does not depend on `x`;
  `e^{dt} (P_t f²)(a) = e^{2dt} E[f(Y^a_t)²; t < τ_a]`, blueprint F5 (b)'s last factor).
* **F5 (b)** `integral_sq_integral_cVar_le`: for `w` Borel, integrable, `|w| ≤ C_w`,
  `E(∫ w(x)(V_x − V̄_x) dx)² ≤ |B(0,1)| (2e^{-s})^d C_w ‖w‖₁ e^{dt} (P_t f²)(a)`
  (`= c_d 2^d ‖w‖_∞ ‖w‖₁ e^{-ds} e^{2dt} E[f(Y^a_t)²; t < τ_a]`).

Proofs: (a) freeze `V = ((Y^a_s(x), 1{s<τ_a(x)}), (Y^a_s(x'), 1{s<τ_a(x')}))` against `(−D^{s,x}, −D^{s,x'})` (law
`W ⊗ W`, independent of `𝓕_s`; `integral_freeze_pair`); the frozen product integrates to the product of the two
frozen means, each `0`. Second moment: `E[V_x V̄_x] = E[V̄_x²]` (F4 with `Z = V̄_x`), so
`E(V_x − V̄_x)² = E V_x² − E V̄_x²`; `E V_x² = e^{dt} E V^t_x[f²] = e^{dt}(P_t f²)(a)` (F4 at `s = 0`).
(b) Expand the square as a double integral, Fubini; far pairs vanish by (a); for near pairs
`|E[ab]| ≤ (E a² + E b²)/2`; integrate over `x' ∈ B(x, 2e^{-s})`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warn.classDefReducibility false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)
open ConformalDimension.Chaos (bandField)
open MinkowskiContent.Field (filt)

namespace MinkowskiContent.Filtration

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- A bounded measurable real function is integrable for a finite measure. -/
theorem integrable_of_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {g : α → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) : Integrable g μ :=
  Integrable.of_bound hg.aestronglyMeasurable C (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]; exact hC x)

/-- **The centred one-step variable** `V_x − V̄_x = e^{dt} f(Y^a_t(x)) 1{t < τ_a(x)} − e^{ds} (P_{t-s} f)(Y^a_s(x))
1{s < τ_a(x)}` (blueprint C, F5). -/
def cVar (P : Measure Ω) (W : WN d → Ω → ℝ) (Q a s t : ℝ) (f : ℝ → ℝ) (x : Rd d) (ω : Ω) : ℝ :=
  stepVar P W Q a t f x ω - stepVar P W Q a s (killedOpR d Q (t - s) f) x ω

theorem measurable_cVar (Q a : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {f : ℝ → ℝ} (hf : Measurable f)
    (x : Rd d) : Measurable (cVar P W Q a s t f x) :=
  (measurable_stepVar Q a (hs.trans hst) hf x).sub (measurable_stepVar Q a hs (measurable_killedOpR d Q _ hf) x)

theorem measurable_cVar_uncurry (Q a : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {f : ℝ → ℝ}
    (hf : Measurable f) : Measurable fun p : Rd d × Ω => cVar P W Q a s t f p.1 p.2 :=
  (measurable_stepVar_uncurry Q a (hs.trans hst) hf).sub
    (measurable_stepVar_uncurry Q a hs (measurable_killedOpR d Q _ hf))

theorem abs_cVar_le (Q a : ℝ) {s t : ℝ} {f : ℝ → ℝ} {M : ℝ} (hM : ∀ y, |f y| ≤ M) (x : Rd d) (ω : Ω) :
    |cVar P W Q a s t f x ω| ≤ 2 * (Real.exp (d * t) * M) := by
  have h1 := abs_stepVar_le (P := P) (W := W) Q a t hM x ω
  have h2 := abs_stepVar_le (P := P) (W := W) Q a s (abs_killedOpR_le d Q (r := t - s) hM) x ω
  have e : Real.exp (d * s) * (Real.exp (d * (t - s)) * M) = Real.exp (d * t) * M := by
    rw [← mul_assoc, ← Real.exp_add]; ring_nf
  rw [e] at h2
  exact (abs_sub _ _).trans (by linarith)

/-- The frozen form of the centred variable: `(y, c) ↦ c (e^{dt} stepFun(y, w) − e^{ds} (P_{t-s} f)(y))`. -/
def cFun (d : ℕ) (Q s t : ℝ) (f : ℝ → ℝ) (v : ℝ × ℝ) (w : C(ℝ≥0, ℝ)) : ℝ :=
  v.2 * (Real.exp (d * t) * stepFun Q (t - s) f (v.1, w) - Real.exp (d * s) * killedOpR d Q (t - s) f v.1)

theorem measurable_cFun (d : ℕ) (Q s t : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable fun p : (ℝ × ℝ) × C(ℝ≥0, ℝ) => cFun d Q s t f p.1 p.2 :=
  (measurable_snd.comp measurable_fst).mul ((measurable_const.mul ((measurable_stepFun Q (t - s) hf).comp
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).sub
      (measurable_const.mul ((measurable_killedOpR d Q (t - s) hf).comp (measurable_fst.comp measurable_fst))))

theorem cVar_eq_cFun (Q a : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (f : ℝ → ℝ) (x : Rd d) (ω : Ω) :
    cVar P W Q a s t f x ω = cFun d Q s t f
      (height P W Q a s x ω, (alive P W Q a s x).indicator (fun _ => (1 : ℝ)) ω) (-incrPath P W s x ω) := by
  rw [cVar, stepVar_eq_stepFun Q a hs hst f x ω, cFun]
  by_cases h : ω ∈ alive P W Q a s x
  · rw [stepVar, indicator_of_mem h, indicator_of_mem h]; ring
  · rw [stepVar, indicator_of_notMem h, indicator_of_notMem h]; ring

/-- The frozen centred variable has mean zero under the Wiener law. -/
theorem integral_cFun_eq_zero (d : ℕ) (Q : ℝ) {s t : ℝ} {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ y, |f y| ≤ M) (v : ℝ × ℝ) :
    ∫ w, cFun d Q s t f v w ∂BouRabeeGwynne.realWienerLaw = 0 := by
  have hi : Integrable (fun w => stepFun Q (t - s) f (v.1, w)) BouRabeeGwynne.realWienerLaw :=
    integrable_of_abs_le ((measurable_stepFun Q (t - s) hf).comp measurable_prodMk_left)
      fun w => abs_stepFun_le Q (t - s) hM _
  simp only [cFun]
  rw [integral_const_mul, integral_sub (hi.const_mul _) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul, ← integral_stepFun d Q (t - s) f v.1]
  have he : Real.exp (d * t) = Real.exp (d * s) * Real.exp (d * (t - s)) := by
    rw [← Real.exp_add]; ring_nf
  rw [he]
  ring

/-- **F5 (a)**: for `|x − x'| ≥ 2e^{-s}`, `E[(V_x − V̄_x)(V_{x'} − V̄_{x'})] = 0`. -/
theorem integral_cVar_mul_cVar_eq_zero (hW : IsWhiteNoise P W) (Q a : ℝ) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ y, |f y| ≤ M) {x x' : Rd d}
    (hxx : 2 * Real.exp (-s) ≤ dist x x') :
    ∫ ω, cVar P W Q a s t f x ω * cVar P W Q a s t f x' ω ∂P = 0 := by
  have := hW.isProbabilityMeasure
  set c : Rd d → Ω → ℝ := fun y => (alive P W Q a s y).indicator fun _ => (1 : ℝ) with hc
  have hcm : ∀ y, Measurable[filt P W s] (c y) := fun y =>
    measurable_const.indicator (measurableSet_alive_filt hW Q a hs le_rfl y)
  set V : Ω → (ℝ × ℝ) × (ℝ × ℝ) := fun ω =>
    ((height P W Q a s x ω, c x ω), (height P W Q a s x' ω, c x' ω)) with hV
  have hVm : Measurable[filt P W s] V :=
    ((measurable_height_filt hW Q a le_rfl x).prodMk (hcm x)).prodMk
      ((measurable_height_filt hW Q a le_rfl x').prodMk (hcm x'))
  set Φ : ((ℝ × ℝ) × (ℝ × ℝ)) × (C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) → ℝ := fun p =>
    cFun d Q s t f p.1.1 p.2.1 * cFun d Q s t f p.1.2 p.2.2 with hΦ
  have hΦm : Measurable Φ :=
    ((measurable_cFun d Q s t hf).comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_fst.comp measurable_snd))).mul ((measurable_cFun d Q s t hf).comp
        ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))
  have hL : ∀ ω, cVar P W Q a s t f x ω * cVar P W Q a s t f x' ω =
      Φ (V ω, (-incrPath P W s x ω, -incrPath P W s x' ω)) := by
    intro ω
    simp only [hΦ, hV, hc]
    rw [cVar_eq_cFun Q a hs hst f x ω, cVar_eq_cFun Q a hs hst f x' ω]
  have hint : Integrable (fun ω => Φ (V ω, (-incrPath P W s x ω, -incrPath P W s x' ω))) P := by
    refine (integrable_of_abs_le ((measurable_cVar Q a hs hst hf x).mul (measurable_cVar Q a hs hst hf x'))
      (C := 2 * (Real.exp (d * t) * M) * (2 * (Real.exp (d * t) * M))) fun ω => ?_).congr
        (Eventually.of_forall hL)
    rw [Pi.mul_apply, abs_mul]
    have h1 := abs_cVar_le (P := P) (W := W) (s := s) (t := t) Q a hM x ω
    have h2 := abs_cVar_le (P := P) (W := W) (s := s) (t := t) Q a hM x' ω
    exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
  have hR : ∀ ω, ∫ w, Φ (V ω, w) ∂(BouRabeeGwynne.realWienerLaw.prod BouRabeeGwynne.realWienerLaw) = 0 := by
    intro ω
    simp only [hΦ]
    rw [integral_prod_mul (f := fun w₁ => cFun d Q s t f (V ω).1 w₁)
      (g := fun w₂ => cFun d Q s t f (V ω).2 w₂), integral_cFun_eq_zero d Q hf hM, zero_mul]
  simp_rw [hL]
  rw [integral_freeze_pair hW hs hxx hVm hΦm hint]
  simp_rw [hR, integral_zero]

/-- `V_x² = e^{dt} V^t_x[f²]`. -/
theorem stepVar_sq (Q a t : ℝ) (f : ℝ → ℝ) (x : Rd d) (ω : Ω) :
    stepVar P W Q a t f x ω ^ 2 = Real.exp (d * t) * stepVar P W Q a t (fun y => f y ^ 2) x ω := by
  by_cases h : ω ∈ alive P W Q a t x
  · rw [stepVar, stepVar, indicator_of_mem h, indicator_of_mem h]; ring
  · rw [stepVar, stepVar, indicator_of_notMem h, indicator_of_notMem h]; ring

/-- **Second moment of the centred variable** (`a > 0`): `E(V_x − V̄_x)² ≤ E V_x² = e^{dt} (P_t f²)(a)`. -/
theorem integral_cVar_sq_le (hW : IsWhiteNoise P W) (Q : ℝ) {a : ℝ} (ha : 0 < a) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ y, |f y| ≤ M) (x : Rd d) :
    ∫ ω, cVar P W Q a s t f x ω ^ 2 ∂P ≤ Real.exp (d * t) * killedOpR d Q t (fun y => f y ^ 2) a := by
  have := hW.isProbabilityMeasure
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set V : Ω → ℝ := stepVar P W Q a t f x with hVdef
  set Vb : Ω → ℝ := stepVar P W Q a s (killedOpR d Q (t - s) f) x with hVbdef
  have hVm : Measurable V := measurable_stepVar Q a (hs.trans hst) hf x
  have hVbm' : Measurable[filt P W s] Vb :=
    measurable_stepVar_filt hW Q a hs le_rfl (measurable_killedOpR d Q _ hf) x
  have hVbm : Measurable Vb := hVbm'.mono (MinkowskiContent.Field.filt_le s) le_rfl
  have hVb : ∀ ω, |Vb ω| ≤ Real.exp (d * t) * M := fun ω => by
    have h2 := abs_stepVar_le (P := P) (W := W) Q a s (abs_killedOpR_le d Q (r := t - s) hM) x ω
    have e : Real.exp (d * s) * (Real.exp (d * (t - s)) * M) = Real.exp (d * t) * M := by
      rw [← mul_assoc, ← Real.exp_add]; ring_nf
    rwa [e] at h2
  have hV : ∀ ω, |V ω| ≤ Real.exp (d * t) * M := fun ω => abs_stepVar_le Q a t hM x ω
  set B : ℝ := Real.exp (d * t) * M with hB
  have hB0 : 0 ≤ B := mul_nonneg (Real.exp_pos _).le hM0
  have hi1 : Integrable (fun ω => V ω ^ 2 - Vb ω ^ 2) P :=
    integrable_of_abs_le ((hVm.pow_const 2).sub (hVbm.pow_const 2)) (C := B ^ 2 + B ^ 2) fun ω => by
      refine (abs_sub _ _).trans (add_le_add ?_ ?_) <;> rw [abs_pow]
      · exact pow_le_pow_left₀ (abs_nonneg _) (hV ω) 2
      · exact pow_le_pow_left₀ (abs_nonneg _) (hVb ω) 2
  have hi2 : Integrable (fun ω => Vb ω * V ω) P :=
    integrable_of_abs_le (hVbm.mul hVm) (C := B * B) fun ω => by
      rw [abs_mul]; exact mul_le_mul (hVb ω) (hV ω) (abs_nonneg _) hB0
  have hi3 : Integrable (fun ω => Vb ω * Vb ω) P :=
    integrable_of_abs_le (hVbm.mul hVbm) (C := B * B) fun ω => by
      rw [abs_mul]; exact mul_le_mul (hVb ω) (hVb ω) (abs_nonneg _) hB0
  -- `E[V̄ V] = E[V̄ V̄]` (F4 with `Z = V̄`)
  have hF4 : ∫ ω, Vb ω * V ω ∂P = ∫ ω, Vb ω * Vb ω ∂P :=
    integral_mul_stepVar_eq hW Q a hs hst x hf hM hVbm' hVb
  have hexp : ∀ ω, cVar P W Q a s t f x ω ^ 2 = (V ω ^ 2 - Vb ω ^ 2) - 2 * (Vb ω * V ω - Vb ω * Vb ω) := by
    intro ω; simp only [cVar, hVdef, hVbdef]; ring
  have hi23 : Integrable (fun ω => 2 * (Vb ω * V ω - Vb ω * Vb ω)) P := (hi2.sub hi3).const_mul 2
  have hi4 : Integrable (fun ω => V ω ^ 2) P := integrable_of_abs_le (hVm.pow_const 2) (C := B ^ 2)
    fun ω => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hV ω) 2
  have hi5 : Integrable (fun ω => Vb ω ^ 2) P := integrable_of_abs_le (hVbm.pow_const 2) (C := B ^ 2)
    fun ω => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hVb ω) 2
  simp_rw [hexp]
  rw [integral_sub hi1 hi23, integral_const_mul, integral_sub hi2 hi3, hF4, sub_self,
    mul_zero, sub_zero, integral_sub hi4 hi5]
  have hV2 : ∫ ω, V ω ^ 2 ∂P = Real.exp (d * t) * killedOpR d Q t (fun y => f y ^ 2) a := by
    simp only [hVdef]
    simp_rw [stepVar_sq]
    rw [integral_const_mul, integral_stepVar_eq hW Q ha (hs.trans hst) x (hf.pow_const 2) (M := M ^ 2)
      fun y => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM y) 2]
  rw [hV2]
  have : 0 ≤ ∫ ω, Vb ω ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  linarith

omit [MeasurableSpace Ω] in
/-- `|B(x, r)| = r^d |B(0, 1)|` in `ℝ^d`. -/
theorem volume_real_ball (x : Rd d) {r : ℝ} (hr : 0 < r) :
    volume.real (Metric.ball x r) = r ^ d * volume.real (Metric.ball (0 : Rd d) 1) := by
  rw [measureReal_def, Measure.addHaar_ball_of_pos volume x hr, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), measureReal_def]

/-- **F5 (b), the `L²` increment bound**: for `0 ≤ s ≤ t`, `a > 0`, bounded Borel `f` and Borel integrable `w` with
`|w| ≤ C_w`, `E(∫ w(x)(V_x − V̄_x) dx)² ≤ |B(0,1)| (2e^{-s})^d C_w ‖w‖₁ · e^{dt} (P_t f²)(a)`. -/
theorem integral_sq_integral_cVar_le (hW : IsWhiteNoise P W) (Q : ℝ) {a : ℝ} (ha : 0 < a) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ y, |f y| ≤ M)
    {w : Rd d → ℝ} (hwm : Measurable w) (hw : Integrable w) {Cw : ℝ} (hCw : ∀ x, |w x| ≤ Cw) :
    ∫ ω, (∫ x, w x * cVar P W Q a s t f x ω) ^ 2 ∂P ≤
      volume.real (Metric.ball (0 : Rd d) 1) * (2 * Real.exp (-s)) ^ d * Cw * (∫ x, |w x|) *
        (Real.exp (d * t) * killedOpR d Q t (fun y => f y ^ 2) a) := by
  have := hW.isProbabilityMeasure
  set m₂ : ℝ := Real.exp (d * t) * killedOpR d Q t (fun y => f y ^ 2) a with hm₂
  set B : ℝ := 2 * (Real.exp (d * t) * M) with hB
  set r : ℝ := 2 * Real.exp (-s) with hr
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hB0 : 0 ≤ B := by positivity
  have hr0 : 0 < r := by positivity
  have hCw0 : 0 ≤ Cw := (abs_nonneg _).trans (hCw 0)
  have hm₂0 : 0 ≤ m₂ := (integral_nonneg fun ω => sq_nonneg _).trans
    (integral_cVar_sq_le (P := P) hW Q ha hs hst hf hM 0)
  set g : Rd d → Ω → ℝ := fun x ω => w x * cVar P W Q a s t f x ω with hg
  have hgm : Measurable fun p : Rd d × Ω => g p.1 p.2 :=
    (hwm.comp measurable_fst).mul (measurable_cVar_uncurry Q a hs hst hf)
  set G : Ω → (Rd d × Rd d) → ℝ := fun ω z => g z.1 ω * g z.2 ω with hG
  have hGm : Measurable (Function.uncurry G) :=
    (hgm.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)).mul
      (hgm.comp ((measurable_snd.comp measurable_snd).prodMk measurable_fst))
  have hGi : Integrable (Function.uncurry G) (P.prod ((volume : Measure (Rd d)).prod volume)) := by
    have hdom := (integrable_const (B * B) (μ := P)).mul_prod (hw.abs.mul_prod hw.abs)
    refine hdom.mono' hGm.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    simp only [Function.uncurry, hG, hg, Real.norm_eq_abs, abs_mul]
    have h1 := abs_cVar_le (P := P) (W := W) (s := s) (t := t) Q a hM p.2.1 p.1
    have h2 := abs_cVar_le (P := P) (W := W) (s := s) (t := t) Q a hM p.2.2 p.1
    calc |w p.2.1| * |cVar P W Q a s t f p.2.1 p.1| * (|w p.2.2| * |cVar P W Q a s t f p.2.2 p.1|)
        ≤ |w p.2.1| * B * (|w p.2.2| * B) := by gcongr
      _ = B * B * (|w p.2.1| * |w p.2.2|) := by ring
  -- the square as a double integral, and Fubini
  have h1 : ∀ ω, (∫ x, g x ω) ^ 2 = ∫ z, G ω z ∂((volume : Measure (Rd d)).prod volume) := by
    intro ω
    rw [sq, ← integral_prod_mul]
  have h2 : ∫ ω, (∫ x, g x ω) ^ 2 ∂P = ∫ z, ∫ ω, G ω z ∂P ∂((volume : Measure (Rd d)).prod volume) := by
    simp_rw [h1]
    exact integral_integral_swap hGi
  -- pointwise bound: far pairs vanish, near pairs are bounded by `m₂`
  set S : Set (Rd d × Rd d) := {z | dist z.1 z.2 < r} with hS
  have hSm : MeasurableSet S := (isOpen_lt continuous_dist continuous_const).measurableSet
  have h3 : ∀ z, ∫ ω, G ω z ∂P ≤ m₂ * S.indicator (fun z => |w z.1| * |w z.2|) z := by
    intro z
    have e : ∫ ω, G ω z ∂P = w z.1 * w z.2 *
        ∫ ω, cVar P W Q a s t f z.1 ω * cVar P W Q a s t f z.2 ω ∂P := by
      rw [← integral_const_mul]
      congr 1
      funext ω
      simp only [hG, hg]
      ring
    rw [e]
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz]
      have hc1 := measurable_cVar (P := P) (W := W) Q a hs hst hf z.1
      have hc2 := measurable_cVar (P := P) (W := W) Q a hs hst hf z.2
      have hb1 := abs_cVar_le (P := P) (W := W) (s := s) (t := t) Q a hM z.1
      have hb2 := abs_cVar_le (P := P) (W := W) (s := s) (t := t) Q a hM z.2
      have hi1 : Integrable (fun ω => cVar P W Q a s t f z.1 ω ^ 2) P :=
        integrable_of_abs_le (hc1.pow_const 2) (C := B ^ 2) fun ω => by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hb1 ω) 2
      have hi2 : Integrable (fun ω => cVar P W Q a s t f z.2 ω ^ 2) P :=
        integrable_of_abs_le (hc2.pow_const 2) (C := B ^ 2) fun ω => by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hb2 ω) 2
      have hi12 : Integrable (fun ω => |cVar P W Q a s t f z.1 ω * cVar P W Q a s t f z.2 ω|) P :=
        integrable_of_abs_le (hc1.mul hc2).abs (C := B * B) fun ω => by
          rw [abs_abs, abs_mul]; exact mul_le_mul (hb1 ω) (hb2 ω) (abs_nonneg _) hB0
      have hab : |∫ ω, cVar P W Q a s t f z.1 ω * cVar P W Q a s t f z.2 ω ∂P| ≤ m₂ := by
        calc |∫ ω, cVar P W Q a s t f z.1 ω * cVar P W Q a s t f z.2 ω ∂P|
            ≤ ∫ ω, |cVar P W Q a s t f z.1 ω * cVar P W Q a s t f z.2 ω| ∂P :=
              abs_integral_le_integral_abs
          _ ≤ ∫ ω, (cVar P W Q a s t f z.1 ω ^ 2 + cVar P W Q a s t f z.2 ω ^ 2) / 2 ∂P := by
              refine integral_mono hi12 ((hi1.add hi2).div_const 2) fun ω => ?_
              simp only
              rw [abs_mul]
              nlinarith [sq_nonneg (|cVar P W Q a s t f z.1 ω| - |cVar P W Q a s t f z.2 ω|), sq_abs
                (cVar P W Q a s t f z.1 ω), sq_abs (cVar P W Q a s t f z.2 ω)]
          _ = ((∫ ω, cVar P W Q a s t f z.1 ω ^ 2 ∂P) + ∫ ω, cVar P W Q a s t f z.2 ω ^ 2 ∂P) / 2 := by
              rw [integral_div, integral_add hi1 hi2]
          _ ≤ (m₂ + m₂) / 2 := by
              gcongr
              · exact integral_cVar_sq_le hW Q ha hs hst hf hM z.1
              · exact integral_cVar_sq_le hW Q ha hs hst hf hM z.2
          _ = m₂ := by ring
      calc w z.1 * w z.2 * ∫ ω, cVar P W Q a s t f z.1 ω * cVar P W Q a s t f z.2 ω ∂P
          ≤ |w z.1 * w z.2 * ∫ ω, cVar P W Q a s t f z.1 ω * cVar P W Q a s t f z.2 ω ∂P| := le_abs_self _
        _ = |w z.1| * |w z.2| * |∫ ω, cVar P W Q a s t f z.1 ω * cVar P W Q a s t f z.2 ω ∂P| := by
            rw [abs_mul, abs_mul]
        _ ≤ |w z.1| * |w z.2| * m₂ := by gcongr
        _ = m₂ * (|w z.1| * |w z.2|) := by ring
    · rw [indicator_of_notMem hz, mul_zero]
      have hfar : 2 * Real.exp (-s) ≤ dist z.1 z.2 := not_lt.1 hz
      rw [integral_cVar_mul_cVar_eq_zero hW Q a hs hst hf hM hfar, mul_zero]
  -- integrate the pointwise bound
  have hwS : Integrable (S.indicator fun z : Rd d × Rd d => |w z.1| * |w z.2|)
      ((volume : Measure (Rd d)).prod volume) :=
    (hw.abs.mul_prod hw.abs).indicator hSm
  rw [h2]
  refine (integral_mono hGi.integral_prod_right (hwS.const_mul m₂) h3).trans ?_
  rw [integral_const_mul, integral_prod _ hwS]
  -- the inner integral over `x'`
  have h4 : ∀ x, ∫ x', S.indicator (fun z : Rd d × Rd d => |w z.1| * |w z.2|) (x, x') ≤
      |w x| * (Cw * (r ^ d * volume.real (Metric.ball (0 : Rd d) 1))) := by
    intro x
    have e : (fun x' => S.indicator (fun z : Rd d × Rd d => |w z.1| * |w z.2|) (x, x')) =
        fun x' => |w x| * (Metric.ball x r).indicator (fun x' => |w x'|) x' := by
      funext x'
      by_cases h : dist x x' < r
      · have h' : x' ∈ Metric.ball x r := by rw [Metric.mem_ball, dist_comm]; exact h
        have hz : (x, x') ∈ S := h
        rw [indicator_of_mem hz, indicator_of_mem h']
      · have h' : x' ∉ Metric.ball x r := by rw [Metric.mem_ball, dist_comm]; exact h
        have hz : (x, x') ∉ S := h
        rw [indicator_of_notMem hz, indicator_of_notMem h', mul_zero]
    rw [e, integral_const_mul, integral_indicator measurableSet_ball, ← volume_real_ball x hr0]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h5 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Metric.ball x r)
      (f := fun x' => |w x'|) measure_ball_lt_top (fun x' _ => by rw [Real.norm_eq_abs, abs_abs]; exact hCw x')
    exact (le_abs_self _).trans (by rwa [Real.norm_eq_abs] at h5)
  have h6 : ∫ x, ∫ x', S.indicator (fun z : Rd d × Rd d => |w z.1| * |w z.2|) (x, x') ≤
      ∫ x, |w x| * (Cw * (r ^ d * volume.real (Metric.ball (0 : Rd d) 1))) :=
    integral_mono hwS.integral_prod_left (hw.abs.mul_const _) h4
  rw [integral_mul_const] at h6
  calc m₂ * ∫ x, ∫ x', S.indicator (fun z : Rd d × Rd d => |w z.1| * |w z.2|) (x, x')
      ≤ m₂ * ((∫ x, |w x|) * (Cw * (r ^ d * volume.real (Metric.ball (0 : Rd d) 1)))) :=
        mul_le_mul_of_nonneg_left h6 hm₂0
    _ = volume.real (Metric.ball (0 : Rd d) 1) * r ^ d * Cw * (∫ x, |w x|) * m₂ := by ring

end MinkowskiContent.Filtration
