import LBMHigherDim.GMC.L1Phase.Tilt
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# OT (MK (6.2)): weighted Hölder and the per-level Gaussian tilts of the killed path functional

Packet OT of `planning/PACKETS-MK.md`; graph nodes `MK:eq6.2#level-holder` (MK l. 588–598) and `MK:eq6.2#per-level-tilt`
(MK l. 601–608).

* `lintegral_mul_prod_le` (**weighted Hölder**, node `#level-holder`): for weights `r_i > 0` with `Σ r_i ≤ 1`,
  `∫ F Π_i X_i ≤ Π_i (∫ F X_i^{1/r_i})^{r_i} · (∫ F)^{1 − Σ r_i}` (Mathlib's `ENNReal.lintegral_prod_norm_pow_le` on the
  family `F^{1 − Σ r}, (F X_i^{1/r_i})^{r_i}`, which multiplies to `F Π X_i`).
* `killedFun`: the killed endpoint functional `1{∀ q, −A ≤ a + σ x(t_q) + μ τ_q} f(a + σ x(t_{q_T}) + μ T)` of a path
  sampled along countably many (rational) labels; `killedFun_add_le`: a path shift bounded by `b` costs at most `A ↦ A + σb`
  in the barrier and `e^{cσb}` in the endpoint weight (`log f` `c`-Lipschitz).
* `lintegral_mul_exp_comb_eq` (**Cameron–Martin**, from LBMHigherDim's `lintegral_mul_wick_two`): for a centred measurable
  Gaussian process `Z` and `W = αZ_i + βZ_j`, `E[Φ(Z) e^W] = e^{E W²/2} E[Φ(Z + E[Z_· W])]`.
* `lintegral_killedFun_mul_exp_le`, `lintegral_killedFun_mul_exp_abs_le`, `lintegral_killedFun_mul_exp_max_le`
  (**per-level tilt**, node `#per-level-tilt`): each summand `e^{±θΔ}` of `e^{θ max |Δ|} ≤ Σ_Δ (e^{θΔ} + e^{−θΔ})` is a
  Gaussian tilt that shifts every sampled `B_t` by at most `θ b` (`b` the cross-covariance bound) and has normalizing factor
  `e^{θ² v/2}` (`v` the variance bound); hence `E[F e^{θ max|Δ|}] ≤ 2 #pairs e^{θ²v/2 + cσθb} E[F_{A+σθb}]`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace CriticalCase.MK.Gauss

/-! ### Weighted Hölder (node `MK:eq6.2#level-holder`) -/

theorem prod_rpow_eq_rpow_sum {ι : Type*} (s : Finset ι) (x : ℝ≥0∞) {r : ι → ℝ} (hr : ∀ i ∈ s, 0 ≤ r i) :
    ∏ i ∈ s, x ^ r i = x ^ (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, ih fun i hi => hr i (Finset.mem_insert_of_mem hi),
      ENNReal.rpow_add_of_nonneg _ _ (hr j (Finset.mem_insert_self j s))
        (Finset.sum_nonneg fun i hi => hr i (Finset.mem_insert_of_mem hi))]

/-- **Weighted Hölder for a finite family** (node `MK:eq6.2#level-holder`): for weights `r_i > 0` with `Σ r_i ≤ 1`,
`∫ F Π_i X_i ≤ Π_i (∫ F X_i^{1/r_i})^{r_i} · (∫ F)^{1 − Σ r_i}`. -/
theorem lintegral_mul_prod_le {α ι : Type*} [MeasurableSpace α] {μ : Measure α} (s : Finset ι) {F : α → ℝ≥0∞}
    (hF : AEMeasurable F μ) {X : ι → α → ℝ≥0∞} (hX : ∀ i ∈ s, AEMeasurable (X i) μ) {r : ι → ℝ}
    (hr : ∀ i ∈ s, 0 < r i) (hsum : ∑ i ∈ s, r i ≤ 1) :
    ∫⁻ a, F a * ∏ i ∈ s, X i a ∂μ ≤
      (∏ i ∈ s, (∫⁻ a, F a * X i a ^ (1 / r i) ∂μ) ^ r i) * (∫⁻ a, F a ∂μ) ^ (1 - ∑ i ∈ s, r i) := by
  classical
  set f : Option ι → α → ℝ≥0∞ := fun o => Option.elim o F fun i a => F a * X i a ^ (1 / r i) with hfdef
  set p : Option ι → ℝ := fun o => Option.elim o (1 - ∑ i ∈ s, r i) r with hpdef
  have hf : ∀ o ∈ Finset.insertNone s, AEMeasurable (f o) μ := by
    intro o ho
    cases o with
    | none => exact hF
    | some i => exact hF.mul ((hX i (Finset.some_mem_insertNone.1 ho)).pow_const _)
  have hp : ∑ o ∈ Finset.insertNone s, p o = 1 := by
    rw [Finset.sum_insertNone]
    simp only [hpdef, Option.elim]
    ring
  have h2p : ∀ o ∈ Finset.insertNone s, 0 ≤ p o := by
    intro o ho
    cases o with
    | none => simp only [hpdef, Option.elim]; linarith
    | some i => exact (hr i (Finset.some_mem_insertNone.1 ho)).le
  have hH := ENNReal.lintegral_prod_norm_pow_le (Finset.insertNone s) hf hp h2p
  have hsum0 : 0 ≤ ∑ i ∈ s, r i := Finset.sum_nonneg fun i hi => (hr i hi).le
  have hpt : ∀ a, ∏ o ∈ Finset.insertNone s, f o a ^ p o = F a * ∏ i ∈ s, X i a := by
    intro a
    rw [Finset.prod_insertNone]
    simp only [hfdef, hpdef, Option.elim]
    have h1 : ∀ i ∈ s, (F a * X i a ^ (1 / r i)) ^ r i = F a ^ r i * X i a := by
      intro i hi
      rw [ENNReal.mul_rpow_of_nonneg _ _ (hr i hi).le, ← ENNReal.rpow_mul, one_div_mul_cancel (hr i hi).ne',
        ENNReal.rpow_one]
    rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, prod_rpow_eq_rpow_sum s (F a) fun i hi => (hr i hi).le,
      ← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by linarith) hsum0, sub_add_cancel, ENNReal.rpow_one]
  simp_rw [hpt] at hH
  refine hH.trans (le_of_eq ?_)
  rw [Finset.prod_insertNone]
  simp only [hfdef, hpdef, Option.elim]
  ring

/-! ### The killed endpoint functional -/

/-- The killed endpoint functional of a path sampled along the labels `tm q` (`q : ℚ`) at times `τ q`:
`1{∀ q, −A ≤ a + σ x(tm q) + μ τ_q} · f(a + σ x(tm q_T) + μ T)`. -/
def killedFun {ι : Type*} (tm : ℚ → ι) (τ : ℚ → ℝ) (qT : ℚ) (a σ μd TT A : ℝ) (f : ℝ → ℝ) (x : ι → ℝ) : ℝ≥0∞ :=
  {x : ι → ℝ | ∀ q, -A ≤ a + σ * x (tm q) + μd * τ q}.indicator
    (fun x => ENNReal.ofReal (f (a + σ * x (tm qT) + μd * TT))) x

section Killed

variable {ι : Type*} (tm : ℚ → ι) (τ : ℚ → ℝ) (qT : ℚ) (a σ μd TT : ℝ) (f : ℝ → ℝ)

theorem measurable_killedFun (A : ℝ) (hf : Measurable f) : Measurable (killedFun tm τ qT a σ μd TT A f) := by
  unfold killedFun
  refine Measurable.indicator ?_ ?_
  · exact ENNReal.measurable_ofReal.comp (hf.comp (by fun_prop))
  · rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun q => measurableSet_le measurable_const (by fun_prop)

theorem killedFun_anti {A A' : ℝ} (hA : A ≤ A') (x : ι → ℝ) :
    killedFun tm τ qT a σ μd TT A f x ≤ killedFun tm τ qT a σ μd TT A' f x := by
  unfold killedFun
  refine Set.indicator_le_indicator_of_subset (fun x hx q => ?_) (fun _ => zero_le) x
  have := hx q
  linarith

/-- `f(y + h) ≤ e^{c|h|} f(y)` for `f > 0` with `c`-Lipschitz logarithm. -/
theorem le_exp_mul_of_log_lipschitz {c : ℝ} (hfpos : ∀ y, 0 < f y)
    (hfl : ∀ y y', |Real.log (f y) - Real.log (f y')| ≤ c * |y - y'|) (y h : ℝ) :
    f (y + h) ≤ Real.exp (c * |h|) * f y := by
  have h1 := hfl (y + h) y
  have h2 : Real.log (f (y + h)) ≤ Real.log (f y) + c * |h| := by
    have := le_of_abs_le h1
    rw [add_sub_cancel_left] at this
    linarith
  calc f (y + h) = Real.exp (Real.log (f (y + h))) := (Real.exp_log (hfpos _)).symm
    _ ≤ Real.exp (Real.log (f y) + c * |h|) := Real.exp_le_exp.2 h2
    _ = Real.exp (c * |h|) * f y := by rw [Real.exp_add, Real.exp_log (hfpos _), mul_comm]

/-- **Shift of the killed functional**: a path shift `s` with `|s(tm q)| ≤ b` for all `q` moves the barrier from `−A` to
`−(A + σb)` and multiplies the endpoint weight by at most `e^{cσb}`. -/
theorem killedFun_add_le {c : ℝ} (hc : 0 ≤ c) (hσ : 0 < σ) (hfpos : ∀ y, 0 < f y)
    (hfl : ∀ y y', |Real.log (f y) - Real.log (f y')| ≤ c * |y - y'|) (A b : ℝ) (x s : ι → ℝ)
    (hs : ∀ q, |s (tm q)| ≤ b) :
    killedFun tm τ qT a σ μd TT A f (x + s) ≤
      ENNReal.ofReal (Real.exp (c * (σ * b))) * killedFun tm τ qT a σ μd TT (A + σ * b) f x := by
  unfold killedFun
  by_cases hx : (x + s) ∈ {x : ι → ℝ | ∀ q, -A ≤ a + σ * x (tm q) + μd * τ q}
  · have hx' : x ∈ {x : ι → ℝ | ∀ q, -(A + σ * b) ≤ a + σ * x (tm q) + μd * τ q} := by
      intro q
      have h1 := hx q
      simp only [Pi.add_apply] at h1
      have h2 : σ * s (tm q) ≤ σ * b := mul_le_mul_of_nonneg_left (le_of_abs_le (hs q)) hσ.le
      linarith
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx', ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [Pi.add_apply]
    have h3 := le_exp_mul_of_log_lipschitz f hfpos hfl (a + σ * x (tm qT) + μd * TT) (σ * s (tm qT))
    have h4 : |σ * s (tm qT)| ≤ σ * b := by
      rw [abs_mul, abs_of_pos hσ]
      exact mul_le_mul_of_nonneg_left (hs qT) hσ.le
    have h5 : Real.exp (c * |σ * s (tm qT)|) ≤ Real.exp (c * (σ * b)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h4 hc)
    calc f (a + σ * (x (tm qT) + s (tm qT)) + μd * TT) = f (a + σ * x (tm qT) + μd * TT + σ * s (tm qT)) := by
          ring_nf
      _ ≤ Real.exp (c * |σ * s (tm qT)|) * f (a + σ * x (tm qT) + μd * TT) := h3
      _ ≤ Real.exp (c * (σ * b)) * f (a + σ * x (tm qT) + μd * TT) :=
          mul_le_mul_of_nonneg_right h5 (hfpos _).le
  · rw [Set.indicator_of_notMem hx]
    exact zero_le

end Killed

/-! ### Cameron–Martin for a two-term combination -/

section CM

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ι → Ω → ℝ}

theorem integrable_mul_of_isGaussianProcess (hZ : IsGaussianProcess Z P) (k l : ι) :
    Integrable (fun ω => Z k ω * Z l ω) P :=
  (hZ.hasGaussianLaw_eval k).memLp_two.integrable_mul (hZ.hasGaussianLaw_eval l).memLp_two

theorem covariance_eq_integral_mul (hZc : ∀ i, P[Z i] = 0) (k l : ι) :
    cov[Z k, Z l; P] = ∫ ω, Z k ω * Z l ω ∂P := by
  simp [covariance, hZc k, hZc l]

/-- **Cameron–Martin for `W = αZ_i + βZ_j`** (from `LBMHigherDim.lintegral_mul_wick_two`):
`E[Φ(Z) e^W] = e^{E W²/2} E[Φ(Z + E[Z_· W])]`. -/
theorem lintegral_mul_exp_comb_eq (hZ : IsGaussianProcess Z P) (hZm : ∀ i, Measurable (Z i))
    (hZc : ∀ i, P[Z i] = 0) (i j : ι) (α β : ℝ) {Φ : (ι → ℝ) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ ω, Φ (fun k => Z k ω) * ENNReal.ofReal (Real.exp (α * Z i ω + β * Z j ω)) ∂P =
      ENNReal.ofReal (Real.exp ((∫ ω, (α * Z i ω + β * Z j ω) ^ 2 ∂P) / 2)) *
        ∫⁻ ω, Φ (fun k => Z k ω + ∫ ω', Z k ω' * (α * Z i ω' + β * Z j ω') ∂P) ∂P := by
  have hW := LBMHigherDim.lintegral_mul_wick_two hZ hZm hZc i j α β hΦ
  have hI := integrable_mul_of_isGaussianProcess hZ
  have hcv := covariance_eq_integral_mul hZc
  set Q : ℝ := α ^ 2 * cov[Z i, Z i; P] + β ^ 2 * cov[Z j, Z j; P] with hQ
  have hpt : ∀ ω, Φ (fun k => Z k ω) * ENNReal.ofReal (Real.exp (α * Z i ω + β * Z j ω)) =
      ENNReal.ofReal (Real.exp (Q / 2)) * (Φ (fun k => Z k ω) *
        ENNReal.ofReal (Real.exp (α * Z i ω - α ^ 2 * cov[Z i, Z i; P] / 2)) *
        ENNReal.ofReal (Real.exp (β * Z j ω - β ^ 2 * cov[Z j, Z j; P] / 2))) := by
    intro ω
    rw [mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, mul_left_comm,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, hQ]
    congr 3
    ring
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hW, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add]
  have hsq : ∫ ω, (α * Z i ω + β * Z j ω) ^ 2 ∂P = Q + 2 * (α * β * cov[Z i, Z j; P]) := by
    have e : (fun ω => (α * Z i ω + β * Z j ω) ^ 2) = fun ω =>
        α ^ 2 * (Z i ω * Z i ω) + (2 * α * β * (Z i ω * Z j ω) + β ^ 2 * (Z j ω * Z j ω)) := by
      funext ω
      ring
    have h1 : Integrable (fun ω => α ^ 2 * (Z i ω * Z i ω)) P := (hI i i).const_mul _
    have h2 : Integrable (fun ω => 2 * α * β * (Z i ω * Z j ω)) P := (hI i j).const_mul _
    have h3 : Integrable (fun ω => β ^ 2 * (Z j ω * Z j ω)) P := (hI j j).const_mul _
    have h23 : Integrable (fun ω => 2 * α * β * (Z i ω * Z j ω) + β ^ 2 * (Z j ω * Z j ω)) P := h2.add h3
    rw [e, integral_add h1 h23, integral_add h2 h3, integral_const_mul, integral_const_mul,
      integral_const_mul, hQ, hcv, hcv, hcv]
    ring
  have hsh : ∀ k, α * cov[Z k, Z i; P] + β * cov[Z k, Z j; P] = ∫ ω', Z k ω' * (α * Z i ω' + β * Z j ω') ∂P := by
    intro k
    have e : (fun ω' => Z k ω' * (α * Z i ω' + β * Z j ω')) = fun ω' =>
        α * (Z k ω' * Z i ω') + β * (Z k ω' * Z j ω') := by
      funext ω'
      ring
    rw [e, integral_add ((hI k i).const_mul _) ((hI k j).const_mul _), integral_const_mul, integral_const_mul,
      hcv, hcv]
  simp_rw [hsh]
  rw [hsq]
  congr 3
  ring

/-! ### Per-level tilts (node `MK:eq6.2#per-level-tilt`) -/

variable (hZ : IsGaussianProcess Z P) (hZm : ∀ i, Measurable (Z i)) (hZc : ∀ i, P[Z i] = 0)
variable (tm : ℚ → ι) (τ : ℚ → ℝ) (qT : ℚ) (a σ μd TT : ℝ) (f : ℝ → ℝ)

include hZ hZm hZc in
/-- **One tilt**: `E[F_A e^W] ≤ e^{v/2 + cσb} E[F_{A+σb}]` for `W = αZ_i + βZ_j` with `E W² ≤ v` and
`|E[Z(tm q) W]| ≤ b` for every `q`. -/
theorem lintegral_killedFun_mul_exp_le {c : ℝ} (hc : 0 ≤ c) (hσ : 0 < σ) (hfm : Measurable f)
    (hfpos : ∀ y, 0 < f y) (hfl : ∀ y y', |Real.log (f y) - Real.log (f y')| ≤ c * |y - y'|) (A : ℝ) (i j : ι)
    (α β v b : ℝ) (hv : ∫ ω, (α * Z i ω + β * Z j ω) ^ 2 ∂P ≤ v)
    (hb : ∀ q, |∫ ω, Z (tm q) ω * (α * Z i ω + β * Z j ω) ∂P| ≤ b) :
    ∫⁻ ω, killedFun tm τ qT a σ μd TT A f (fun k => Z k ω) * ENNReal.ofReal (Real.exp (α * Z i ω + β * Z j ω)) ∂P ≤
      ENNReal.ofReal (Real.exp (v / 2 + c * (σ * b))) *
        ∫⁻ ω, killedFun tm τ qT a σ μd TT (A + σ * b) f (fun k => Z k ω) ∂P := by
  rw [lintegral_mul_exp_comb_eq hZ hZm hZc i j α β (measurable_killedFun tm τ qT a σ μd TT f A hfm)]
  set s : ι → ℝ := fun k => ∫ ω', Z k ω' * (α * Z i ω' + β * Z j ω') ∂P with hs
  have hshift : ∀ ω, killedFun tm τ qT a σ μd TT A f (fun k => Z k ω + s k) ≤
      ENNReal.ofReal (Real.exp (c * (σ * b))) * killedFun tm τ qT a σ μd TT (A + σ * b) f (fun k => Z k ω) :=
    fun ω => killedFun_add_le tm τ qT a σ μd TT f hc hσ hfpos hfl A b (fun k => Z k ω) s hb
  calc ENNReal.ofReal (Real.exp ((∫ ω, (α * Z i ω + β * Z j ω) ^ 2 ∂P) / 2)) *
        ∫⁻ ω, killedFun tm τ qT a σ μd TT A f (fun k => Z k ω + s k) ∂P
      ≤ ENNReal.ofReal (Real.exp (v / 2)) *
          ∫⁻ ω, ENNReal.ofReal (Real.exp (c * (σ * b))) *
            killedFun tm τ qT a σ μd TT (A + σ * b) f (fun k => Z k ω) ∂P := by
        gcongr with ω
        · exact hshift ω
    _ = ENNReal.ofReal (Real.exp (v / 2 + c * (σ * b))) *
          ∫⁻ ω, killedFun tm τ qT a σ μd TT (A + σ * b) f (fun k => Z k ω) ∂P := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← Real.exp_add]

include hZ hZm hZc in
/-- **Tilt of one value** (the base factor): `E[F_A e^{θ|Z_j|}] ≤ 2 e^{θ²v/2 + cσθb} E[F_{A+σθb}]` when `E Z_j² ≤ v`
and `|E[Z(tm q) Z_j]| ≤ b`. -/
theorem lintegral_killedFun_mul_exp_abs_le {c : ℝ} (hc : 0 ≤ c) (hσ : 0 < σ) (hfm : Measurable f)
    (hfpos : ∀ y, 0 < f y) (hfl : ∀ y y', |Real.log (f y) - Real.log (f y')| ≤ c * |y - y'|) (A : ℝ) (j : ι)
    {θ : ℝ} (hθ : 0 ≤ θ) (v b : ℝ) (hv : ∫ ω, Z j ω ^ 2 ∂P ≤ v) (hb : ∀ q, |∫ ω, Z (tm q) ω * Z j ω ∂P| ≤ b) :
    ∫⁻ ω, killedFun tm τ qT a σ μd TT A f (fun k => Z k ω) * ENNReal.ofReal (Real.exp (θ * |Z j ω|)) ∂P ≤
      ENNReal.ofReal (2 * Real.exp (θ ^ 2 * v / 2 + c * (σ * (θ * b)))) *
        ∫⁻ ω, killedFun tm τ qT a σ μd TT (A + σ * (θ * b)) f (fun k => Z k ω) ∂P := by
  have hK := measurable_killedFun tm τ qT a σ μd TT f A hfm
  have hKZ : Measurable fun ω => killedFun tm τ qT a σ μd TT A f (fun k => Z k ω) :=
    hK.comp (measurable_pi_iff.2 hZm)
  have hone : ∀ ε : ℝ, ε = 1 ∨ ε = -1 →
      ∫⁻ ω, killedFun tm τ qT a σ μd TT A f (fun k => Z k ω) *
          ENNReal.ofReal (Real.exp ((ε * θ) * Z j ω + 0 * Z j ω)) ∂P ≤
        ENNReal.ofReal (Real.exp (θ ^ 2 * v / 2 + c * (σ * (θ * b)))) *
          ∫⁻ ω, killedFun tm τ qT a σ μd TT (A + σ * (θ * b)) f (fun k => Z k ω) ∂P := by
    intro ε hε
    have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
    have hεa : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
    refine lintegral_killedFun_mul_exp_le hZ hZm hZc tm τ qT a σ μd TT f hc hσ hfm hfpos hfl A j j _ 0
      (θ ^ 2 * v) (θ * b) ?_ ?_
    · have e : (fun ω => ((ε * θ) * Z j ω + 0 * Z j ω) ^ 2) = fun ω => θ ^ 2 * Z j ω ^ 2 := by
        funext ω
        linear_combination (θ ^ 2 * Z j ω ^ 2) * hε2
      rw [e, integral_const_mul]
      exact mul_le_mul_of_nonneg_left hv (sq_nonneg θ)
    · intro q
      have e : (fun ω => Z (tm q) ω * ((ε * θ) * Z j ω + 0 * Z j ω)) = fun ω => (ε * θ) * (Z (tm q) ω * Z j ω) := by
        funext ω
        ring
      rw [e, integral_const_mul, abs_mul, abs_mul, hεa, one_mul, abs_of_nonneg hθ]
      exact mul_le_mul_of_nonneg_left (hb q) hθ
  have hpt : ∀ ω, killedFun tm τ qT a σ μd TT A f (fun k => Z k ω) * ENNReal.ofReal (Real.exp (θ * |Z j ω|)) ≤
      killedFun tm τ qT a σ μd TT A f (fun k => Z k ω) *
          ENNReal.ofReal (Real.exp ((1 * θ) * Z j ω + 0 * Z j ω)) +
        killedFun tm τ qT a σ μd TT A f (fun k => Z k ω) *
          ENNReal.ofReal (Real.exp ((-1 * θ) * Z j ω + 0 * Z j ω)) := by
    intro ω
    rw [← mul_add, ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
    gcongr
    rcases le_total 0 (Z j ω) with h | h
    · rw [abs_of_nonneg h]
      have : Real.exp (θ * Z j ω) ≤ Real.exp (1 * θ * Z j ω + 0 * Z j ω) := by ring_nf; rfl
      linarith [Real.exp_pos ((-1 * θ) * Z j ω + 0 * Z j ω)]
    · rw [abs_of_nonpos h]
      have : Real.exp (θ * -Z j ω) ≤ Real.exp (-1 * θ * Z j ω + 0 * Z j ω) := by ring_nf; rfl
      linarith [Real.exp_pos ((1 * θ) * Z j ω + 0 * Z j ω)]
  calc _ ≤ ∫⁻ ω, (killedFun tm τ qT a σ μd TT A f (fun k => Z k ω) *
          ENNReal.ofReal (Real.exp ((1 * θ) * Z j ω + 0 * Z j ω)) +
        killedFun tm τ qT a σ μd TT A f (fun k => Z k ω) *
          ENNReal.ofReal (Real.exp ((-1 * θ) * Z j ω + 0 * Z j ω))) ∂P := lintegral_mono hpt
    _ = (∫⁻ ω, killedFun tm τ qT a σ μd TT A f (fun k => Z k ω) *
          ENNReal.ofReal (Real.exp ((1 * θ) * Z j ω + 0 * Z j ω)) ∂P) +
        ∫⁻ ω, killedFun tm τ qT a σ μd TT A f (fun k => Z k ω) *
          ENNReal.ofReal (Real.exp ((-1 * θ) * Z j ω + 0 * Z j ω)) ∂P := by
        refine lintegral_add_left (hKZ.mul ?_) _
        exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (by fun_prop))
    _ ≤ ENNReal.ofReal (Real.exp (θ ^ 2 * v / 2 + c * (σ * (θ * b)))) *
          ∫⁻ ω, killedFun tm τ qT a σ μd TT (A + σ * (θ * b)) f (fun k => Z k ω) ∂P +
        ENNReal.ofReal (Real.exp (θ ^ 2 * v / 2 + c * (σ * (θ * b)))) *
          ∫⁻ ω, killedFun tm τ qT a σ μd TT (A + σ * (θ * b)) f (fun k => Z k ω) ∂P :=
        add_le_add (hone 1 (Or.inl rfl)) (hone (-1) (Or.inr rfl))
    _ = _ := by
        rw [← two_mul, ← mul_assoc, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

include hZ hZm hZc in
/-- **Tilt of a level maximum** (node `MK:eq6.2#per-level-tilt`): for a nonempty finite family of increments
`Δ_e = Z(π₁ e) − Z(π₂ e)` with `E Δ_e² ≤ v` and `|E[Z(tm q) Δ_e]| ≤ b`,
`E[F_A e^{θ max_e |Δ_e|}] ≤ 2 #E e^{θ²v/2 + cσθb} E[F_{A+σθb}]`. -/
theorem lintegral_killedFun_mul_exp_max_le {c : ℝ} (hc : 0 ≤ c) (hσ : 0 < σ) (hfm : Measurable f)
    (hfpos : ∀ y, 0 < f y) (hfl : ∀ y y', |Real.log (f y) - Real.log (f y')| ≤ c * |y - y'|) (A : ℝ)
    {κ : Type*} (E : Finset κ) (hE : E.Nonempty) (π₁ π₂ : κ → ι) {θ : ℝ} (hθ : 0 ≤ θ) (v b : ℝ)
    (hv : ∀ e ∈ E, ∫ ω, (Z (π₁ e) ω - Z (π₂ e) ω) ^ 2 ∂P ≤ v)
    (hb : ∀ e ∈ E, ∀ q, |∫ ω, Z (tm q) ω * (Z (π₁ e) ω - Z (π₂ e) ω) ∂P| ≤ b) :
    ∫⁻ ω, killedFun tm τ qT a σ μd TT A f (fun k => Z k ω) *
        ENNReal.ofReal (Real.exp (θ * ((E.sup fun e => ‖Z (π₁ e) ω - Z (π₂ e) ω‖₊ : ℝ≥0) : ℝ))) ∂P ≤
      ENNReal.ofReal (2 * E.card * Real.exp (θ ^ 2 * v / 2 + c * (σ * (θ * b)))) *
        ∫⁻ ω, killedFun tm τ qT a σ μd TT (A + σ * (θ * b)) f (fun k => Z k ω) ∂P := by
  have hK := measurable_killedFun tm τ qT a σ μd TT f A hfm
  have hKZ : Measurable fun ω => killedFun tm τ qT a σ μd TT A f (fun k => Z k ω) :=
    hK.comp (measurable_pi_iff.2 hZm)
  set K : ℝ≥0∞ := ENNReal.ofReal (Real.exp (θ ^ 2 * v / 2 + c * (σ * (θ * b)))) with hKdef
  set I : ℝ≥0∞ := ∫⁻ ω, killedFun tm τ qT a σ μd TT (A + σ * (θ * b)) f (fun k => Z k ω) ∂P with hIdef
  set Φ : Ω → ℝ≥0∞ := fun ω => killedFun tm τ qT a σ μd TT A f (fun k => Z k ω) with hΦdef
  have hone : ∀ e ∈ E, ∀ ε : ℝ, ε = 1 ∨ ε = -1 →
      ∫⁻ ω, Φ ω * ENNReal.ofReal (Real.exp ((ε * θ) * Z (π₁ e) ω + (-(ε * θ)) * Z (π₂ e) ω)) ∂P ≤ K * I := by
    intro e he ε hε
    have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
    have hεa : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
    refine lintegral_killedFun_mul_exp_le hZ hZm hZc tm τ qT a σ μd TT f hc hσ hfm hfpos hfl A (π₁ e) (π₂ e) _ _
      (θ ^ 2 * v) (θ * b) ?_ ?_
    · have e' : (fun ω => ((ε * θ) * Z (π₁ e) ω + (-(ε * θ)) * Z (π₂ e) ω) ^ 2) = fun ω =>
          θ ^ 2 * (Z (π₁ e) ω - Z (π₂ e) ω) ^ 2 := by
        funext ω
        linear_combination (θ ^ 2 * (Z (π₁ e) ω - Z (π₂ e) ω) ^ 2) * hε2
      rw [e', integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hv e he) (sq_nonneg θ)
    · intro q
      have e' : (fun ω => Z (tm q) ω * ((ε * θ) * Z (π₁ e) ω + (-(ε * θ)) * Z (π₂ e) ω)) = fun ω =>
          (ε * θ) * (Z (tm q) ω * (Z (π₁ e) ω - Z (π₂ e) ω)) := by
        funext ω
        ring
      rw [e', integral_const_mul, abs_mul, abs_mul, hεa, one_mul, abs_of_nonneg hθ]
      exact mul_le_mul_of_nonneg_left (hb e he q) hθ
  set g : κ → Ω → ℝ≥0∞ := fun e ω =>
    Φ ω * ENNReal.ofReal (Real.exp ((1 * θ) * Z (π₁ e) ω + (-(1 * θ)) * Z (π₂ e) ω)) +
      Φ ω * ENNReal.ofReal (Real.exp ((-1 * θ) * Z (π₁ e) ω + (-(-1 * θ)) * Z (π₂ e) ω)) with hg
  have hgm : ∀ e, Measurable (g e) := by
    intro e
    refine (hKZ.mul ?_).add (hKZ.mul ?_) <;>
      exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (by fun_prop))
  have hpt : ∀ ω, Φ ω * ENNReal.ofReal (Real.exp (θ * ((E.sup fun e => ‖Z (π₁ e) ω - Z (π₂ e) ω‖₊ : ℝ≥0) : ℝ))) ≤
      ∑ e ∈ E, g e ω := by
    intro ω
    obtain ⟨e₀, he₀, hsup⟩ := Finset.exists_mem_eq_sup E hE fun e => ‖Z (π₁ e) ω - Z (π₂ e) ω‖₊
    rw [hsup, coe_nnnorm, Real.norm_eq_abs]
    refine le_trans ?_ (Finset.single_le_sum (f := fun e => g e ω) (fun e _ => zero_le) he₀)
    simp only [hg]
    rw [← mul_add, ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
    gcongr
    rcases le_total 0 (Z (π₁ e₀) ω - Z (π₂ e₀) ω) with h | h
    · rw [abs_of_nonneg h]
      have : Real.exp (θ * (Z (π₁ e₀) ω - Z (π₂ e₀) ω)) ≤
          Real.exp (1 * θ * Z (π₁ e₀) ω + -(1 * θ) * Z (π₂ e₀) ω) := by ring_nf; rfl
      linarith [Real.exp_pos ((-1 * θ) * Z (π₁ e₀) ω + (-(-1 * θ)) * Z (π₂ e₀) ω)]
    · rw [abs_of_nonpos h]
      have : Real.exp (θ * -(Z (π₁ e₀) ω - Z (π₂ e₀) ω)) ≤
          Real.exp (-1 * θ * Z (π₁ e₀) ω + -(-1 * θ) * Z (π₂ e₀) ω) := by ring_nf; rfl
      linarith [Real.exp_pos ((1 * θ) * Z (π₁ e₀) ω + (-(1 * θ)) * Z (π₂ e₀) ω)]
  calc _ ≤ ∫⁻ ω, ∑ e ∈ E, g e ω ∂P := lintegral_mono hpt
    _ = ∑ e ∈ E, ∫⁻ ω, g e ω ∂P := lintegral_finsetSum E fun e _ => hgm e
    _ ≤ ∑ _e ∈ E, (K * I + K * I) := by
        refine Finset.sum_le_sum fun e he => ?_
        simp only [hg]
        rw [lintegral_add_left]
        · exact add_le_add (hone e he 1 (Or.inl rfl)) (hone e he (-1) (Or.inr rfl))
        · exact hKZ.mul (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (by fun_prop)))
    _ = ENNReal.ofReal (2 * E.card * Real.exp (θ ^ 2 * v / 2 + c * (σ * (θ * b)))) * I := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast, ← two_mul]
        ring

end CM

end CriticalCase.MK.Gauss
