import ConformalDimension.Field.Kernel

/-!
# The pathwise radial operator `P(v)` (blueprint B §B4.2(c), Lemma B4.4)

For a path `v : ℝ → ℝ` with linear growth (`LinGrowth v`: `|v t| ≤ A (1 + |t|)`) and `x ∈ ℝ^d`,
`P(v)(x) = ∫_ℝ v(t) ∂_t[k(e^{-t} x)] dt` (`projP v x`; `P(v)(0) = 0` as junk value). Then:

* `exists_integral_abs_mul_kdot_le`, `exists_abs_projP_le`: `|P(v)(x)| ≤ B (1 + |log ‖x‖|)`;
* `measurable_projP`, `continuousOn_projP` (continuous on `ℝ^d ∖ {0}`), `locallyIntegrable_projP`;
* `projPDist v`: the distribution `φ ↦ ∫ φ P(v)` (`projPDist_apply`), and the Fubini form
  `⟨P(v), φ⟩ = ∫ v(t) ψ_φ(t) dt` (`projPDist_apply_eq_integral_psi`), `ψ_φ(t) = ∫ φ(x) ∂_t k(e^{-t}x) dx`;
* Lemma B4.4 (3.3): `projP_exp_smul_sub` (`P(v)(e^s x) − v(s) = P(v(s+·) − v(s))(x)`) and
  `projP_sub_eq_integral_Ioi` (outside the kernel range, `P(v)(x) − v(0) = ∫_0^∞ ∂_r k(e^{-r}x)(v(r) − v(0)) dr`);
* `ψ_φ` and `M_φ(t) = ∫ φ(x) k(e^{-t}x) dx`: `M_φ' = ψ_φ` (`hasDerivAt_mPhi`), limits `0` at `-∞` and `∫ φ` at `+∞`,
  `|ψ_φ(t)| ≤ C e^{-|t|}` (`exists_abs_psiPhi_le`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric
open HigherDimLFPP (Rd)
open HigherDimLQGMetric (DistRd TestRd)

namespace ConformalDimension.Field

variable {d : ℕ}

/-! ## Linear growth -/

/-- Linear growth `|v t| ≤ A (1 + |t|)`. -/
def LinGrowth (v : ℝ → ℝ) : Prop := ∃ A : ℝ, ∀ t, |v t| ≤ A * (1 + |t|)

theorem LinGrowth.exists_nonneg {v : ℝ → ℝ} (hv : LinGrowth v) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t, |v t| ≤ A * (1 + |t|) := by
  obtain ⟨A, hA⟩ := hv
  refine ⟨A, ?_, hA⟩
  have h := hA 0
  simp only [abs_zero, add_zero, mul_one] at h
  exact (abs_nonneg _).trans h

theorem LinGrowth.comp_add {v : ℝ → ℝ} (hv : LinGrowth v) (s : ℝ) :
    LinGrowth fun t => v (s + t) - v s := by
  obtain ⟨A, hA0, hA⟩ := hv.exists_nonneg
  refine ⟨A * (1 + |s|) + A * (1 + |s|), fun t => ?_⟩
  have h1 := hA (s + t)
  have h2 := hA s
  have h3 : |s + t| ≤ |s| + |t| := abs_add_le s t
  calc |v (s + t) - v s| ≤ |v (s + t)| + |v s| := abs_sub _ _
    _ ≤ A * (1 + |s + t|) + A * (1 + |s|) := add_le_add h1 h2
    _ ≤ (A * (1 + |s|) + A * (1 + |s|)) * (1 + |t|) := by
        have := abs_nonneg s; have := abs_nonneg t
        nlinarith [mul_nonneg hA0 (abs_nonneg s), mul_nonneg hA0 (abs_nonneg t),
          mul_nonneg (mul_nonneg hA0 (abs_nonneg s)) (abs_nonneg t)]

theorem linGrowth_const_mul_id (a : ℝ) : LinGrowth fun t => a * t :=
  ⟨|a|, fun t => by rw [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg t]⟩

/-- `1 + |t| ≤ (1 + |c|)(1 + |t - c|)`. -/
theorem one_add_abs_le_mul (t c : ℝ) : 1 + |t| ≤ (1 + |c|) * (1 + |t - c|) := by
  have h : |t| ≤ |c| + |t - c| := by
    calc |t| = |c + (t - c)| := by ring_nf
      _ ≤ |c| + |t - c| := abs_add_le _ _
  nlinarith [abs_nonneg c, abs_nonneg (t - c), mul_nonneg (abs_nonneg c) (abs_nonneg (t - c))]

/-! ## The operator `P` -/

/-- **The pathwise radial operator** (blueprint B4.2(c)): `P(v)(x) = ∫_ℝ v(t) ∂_t[k(e^{-t} x)] dt`. -/
def projP (v : ℝ → ℝ) (x : Rd d) : ℝ := ∫ t, v t * kdot x t

theorem projP_zero_right (v : ℝ → ℝ) : projP v (0 : Rd d) = 0 := by
  simp only [projP, kdot_zero_left, mul_zero, integral_zero]

/-- The integrable majorant `(1 + |c|)(1 + |t − c|) e^{-|t − c|}`. -/
theorem integrable_majorant (c : ℝ) :
    Integrable fun t : ℝ => (1 + |c|) * ((1 + |t - c|) * Real.exp (-|t - c|)) :=
  (integrable_one_add_abs_mul_exp_neg_abs.comp_sub_right c).const_mul _

/-- The integral `I = ∫ (1 + |s|) e^{-|s|} ds`. -/
def profileInt : ℝ := ∫ s : ℝ, (1 + |s|) * Real.exp (-|s|)

theorem profileInt_nonneg : 0 ≤ profileInt :=
  integral_nonneg fun s => by positivity

theorem integral_majorant (c : ℝ) :
    ∫ t : ℝ, (1 + |c|) * ((1 + |t - c|) * Real.exp (-|t - c|)) = (1 + |c|) * profileInt := by
  rw [integral_const_mul, profileInt,
    integral_sub_right_eq_self (fun s : ℝ => (1 + |s|) * Real.exp (-|s|)) c]

/-- Pointwise domination of `v(t) kdot(x, t)` for `x ≠ 0`. -/
theorem exists_abs_mul_kdot_le {v : ℝ → ℝ} (hv : LinGrowth v) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ (x : Rd d), x ≠ 0 → ∀ t : ℝ, |v t * kdot x t| ≤
      B * ((1 + |Real.log ‖x‖|) * ((1 + |t - Real.log ‖x‖|) * Real.exp (-|t - Real.log ‖x‖|))) := by
  obtain ⟨A, hA0, hA⟩ := hv.exists_nonneg
  obtain ⟨C, hC0, hC⟩ := exists_abs_kdot_le_exp (d := d)
  refine ⟨A * C, by positivity, fun x hx t => ?_⟩
  set c := Real.log ‖x‖
  rw [abs_mul]
  calc |v t| * |kdot x t| ≤ (A * (1 + |t|)) * (C * Real.exp (-|t - c|)) :=
        mul_le_mul (hA t) (hC x hx t) (abs_nonneg _) (by positivity)
    _ ≤ (A * ((1 + |c|) * (1 + |t - c|))) * (C * Real.exp (-|t - c|)) := by
        gcongr; exact one_add_abs_le_mul t c
    _ = A * C * ((1 + |c|) * ((1 + |t - c|) * Real.exp (-|t - c|))) := by ring

theorem integrable_mul_kdot {v : ℝ → ℝ} (hv : LinGrowth v) (hvm : AEStronglyMeasurable v)
    (x : Rd d) : Integrable fun t => v t * kdot x t := by
  by_cases hx : x = 0
  · subst hx; simp only [kdot_zero_left, mul_zero]; exact integrable_zero _ _ _
  obtain ⟨B, -, hB⟩ := exists_abs_mul_kdot_le (d := d) hv
  refine ((integrable_majorant (Real.log ‖x‖)).const_mul B).mono'
    (hvm.mul (continuous_kdot.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs]
  exact hB x hx t

/-- `∫ |v(t) kdot(x, t)| dt ≤ B (1 + |log ‖x‖|)`. -/
theorem exists_integral_abs_mul_kdot_le {v : ℝ → ℝ} (hv : LinGrowth v) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ x : Rd d, ∫ t, |v t * kdot x t| ≤ B * (1 + |Real.log ‖x‖|) := by
  obtain ⟨B, hB0, hB⟩ := exists_abs_mul_kdot_le (d := d) hv
  refine ⟨B * profileInt, mul_nonneg hB0 profileInt_nonneg, fun x => ?_⟩
  by_cases hx : x = 0
  · subst hx
    simp only [kdot_zero_left, mul_zero, abs_zero, integral_zero]
    exact mul_nonneg (mul_nonneg hB0 profileInt_nonneg) (by positivity)
  calc ∫ t, |v t * kdot x t| ≤ ∫ t, B * ((1 + |Real.log ‖x‖|) *
        ((1 + |t - Real.log ‖x‖|) * Real.exp (-|t - Real.log ‖x‖|))) :=
        integral_mono_of_nonneg (Eventually.of_forall fun t => abs_nonneg _)
          ((integrable_majorant _).const_mul B) (Eventually.of_forall fun t => hB x hx t)
    _ = B * profileInt * (1 + |Real.log ‖x‖|) := by
        rw [integral_const_mul, integral_majorant]; ring

/-- `|P(v)(x)| ≤ B (1 + |log ‖x‖|)` (blueprint B4.2(c): `P(v)(x) = O(1 + |log |x||)`). -/
theorem exists_abs_projP_le {v : ℝ → ℝ} (hv : LinGrowth v) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ x : Rd d, |projP v x| ≤ B * (1 + |Real.log ‖x‖|) := by
  obtain ⟨B, hB0, hB⟩ := exists_integral_abs_mul_kdot_le (d := d) hv
  exact ⟨B, hB0, fun x => (abs_integral_le_integral_abs).trans (hB x)⟩

theorem measurable_projP {v : ℝ → ℝ} (hvm : Measurable v) : Measurable (projP (d := d) v) := by
  have h : StronglyMeasurable (Function.uncurry fun (x : Rd d) (t : ℝ) => v t * kdot x t) :=
    ((hvm.comp measurable_snd).mul measurable_kdot).stronglyMeasurable
  exact (h.integral_prod_right (ν := volume)).measurable

/-- `log ‖x‖` and `1 + |log ‖x‖|` are locally integrable (`d ≥ 1`). -/
theorem locallyIntegrable_one_add_abs_log (hd : 1 ≤ d) :
    LocallyIntegrable (fun x : Rd d => 1 + |Real.log ‖x‖|) volume := by
  have h1 := HigherDimLQGMetric.markov_locallyIntegrable_log_norm hd
  have h2 : LocallyIntegrable (fun x : Rd d => |Real.log ‖x‖|) volume :=
    h1.mono (continuous_abs.measurable.comp measurable_norm.log).aestronglyMeasurable
      (Eventually.of_forall fun x => by simp only [Real.norm_eq_abs, abs_abs, le_refl])
  exact (locallyIntegrable_const (1 : ℝ)).add h2

theorem locallyIntegrable_projP (hd : 1 ≤ d) {v : ℝ → ℝ} (hv : LinGrowth v) (hvm : Measurable v) :
    LocallyIntegrable (projP (d := d) v) volume := by
  obtain ⟨B, hB0, hB⟩ := exists_abs_projP_le (d := d) hv
  refine ((locallyIntegrable_one_add_abs_log hd).smul B).mono
    (measurable_projP hvm).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hB0 (by positivity))]
  exact hB x

theorem LinGrowth.comp_add_left {v : ℝ → ℝ} (hv : LinGrowth v) (s : ℝ) :
    LinGrowth fun t => v (s + t) := by
  obtain ⟨A, hA0, hA⟩ := hv.exists_nonneg
  refine ⟨A * (1 + |s|), fun t => ?_⟩
  have h1 := hA (s + t)
  have h3 : |s + t| ≤ |s| + |t| := abs_add_le s t
  calc |v (s + t)| ≤ A * (1 + |s + t|) := h1
    _ ≤ A * (1 + |s|) * (1 + |t|) := by
        nlinarith [mul_nonneg hA0 (abs_nonneg s), mul_nonneg hA0 (abs_nonneg t),
          mul_nonneg (mul_nonneg hA0 (abs_nonneg s)) (abs_nonneg t)]

/-- **Continuity of `P(v)` on `ℝ^d ∖ {0}`** (dominated convergence). -/
theorem continuousOn_projP {v : ℝ → ℝ} (hv : LinGrowth v) (hvm : Measurable v) :
    ContinuousOn (projP (d := d) v) {x | x ≠ 0} := by
  intro x₀ hx₀
  have hx₀' : x₀ ≠ 0 := hx₀
  have hn₀ : 0 < ‖x₀‖ := norm_pos_iff.2 hx₀'
  obtain ⟨A, hA0, hA⟩ := hv.exists_nonneg
  obtain ⟨C, hC0, hC⟩ := exists_abs_kdot_le_exp (d := d)
  set c₀ := Real.log ‖x₀‖ with hc₀
  set U : Set (Rd d) := {x | ‖x₀‖ / 2 < ‖x‖ ∧ ‖x‖ < 2 * ‖x₀‖} with hU
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hx₀U : x₀ ∈ U := ⟨by linarith, by linarith⟩
  have hbd : ∀ x ∈ U, ∀ t : ℝ, |v t * kdot x t| ≤
      2 * A * C * ((1 + |c₀|) * ((1 + |t - c₀|) * Real.exp (-|t - c₀|))) := by
    intro x hx t
    have hn : 0 < ‖x‖ := by have := hx.1; linarith
    have hx0 : x ≠ 0 := norm_pos_iff.1 hn
    set c := Real.log ‖x‖
    have hcc : |c - c₀| ≤ Real.log 2 := by
      have e : c - c₀ = Real.log (‖x‖ / ‖x₀‖) := (Real.log_div hn.ne' hn₀.ne').symm
      rw [e, abs_le]
      have h1 : ‖x‖ / ‖x₀‖ < 2 := by rw [div_lt_iff₀ hn₀]; linarith [hx.2]
      have h2 : 1 / 2 < ‖x‖ / ‖x₀‖ := by rw [lt_div_iff₀ hn₀]; linarith [hx.1]
      have hp : 0 < ‖x‖ / ‖x₀‖ := div_pos hn hn₀
      constructor
      · have := Real.log_lt_log (by norm_num) h2
        rw [one_div, Real.log_inv] at this
        linarith
      · exact (Real.log_lt_log hp h1).le
    have hexp : Real.exp (-|t - c|) ≤ 2 * Real.exp (-|t - c₀|) := by
      have h1 : |t - c₀| ≤ |t - c| + |c - c₀| := by
        calc |t - c₀| = |(t - c) + (c - c₀)| := by ring_nf
          _ ≤ |t - c| + |c - c₀| := abs_add_le _ _
      calc Real.exp (-|t - c|) ≤ Real.exp (Real.log 2 + -|t - c₀|) :=
            Real.exp_le_exp.2 (by linarith)
        _ = 2 * Real.exp (-|t - c₀|) := by rw [Real.exp_add, Real.exp_log (by norm_num)]
    rw [abs_mul]
    calc |v t| * |kdot x t| ≤ (A * (1 + |t|)) * (C * Real.exp (-|t - c|)) :=
          mul_le_mul (hA t) (hC x hx0 t) (abs_nonneg _) (by positivity)
      _ ≤ (A * ((1 + |c₀|) * (1 + |t - c₀|))) * (C * (2 * Real.exp (-|t - c₀|))) := by
          gcongr
          · exact one_add_abs_le_mul t c₀
      _ = 2 * A * C * ((1 + |c₀|) * ((1 + |t - c₀|) * Real.exp (-|t - c₀|))) := by ring
  refine ContinuousAt.continuousWithinAt (continuousAt_of_dominated
    (bound := fun t => 2 * A * C * ((1 + |c₀|) * ((1 + |t - c₀|) * Real.exp (-|t - c₀|))))
    (Eventually.of_forall fun x =>
      (hvm.mul (measurable_kdot.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
    ?_ ((integrable_majorant c₀).const_mul _) (Eventually.of_forall fun t => ?_))
  · filter_upwards [hUo.mem_nhds hx₀U] with x hx
    exact Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact hbd x hx t
  · exact (continuous_const.mul (continuous_kdot.comp
      (continuous_id.prodMk continuous_const))).continuousAt

/-! ## The distribution `P(v)` -/

/-- **The distribution `P(v)`**: `⟨P(v), φ⟩ = ∫ φ(x) P(v)(x) dx` (Mathlib's `Distribution.ofFun`; `P(v)` is locally
integrable for `v` of linear growth, `projPDist_apply`). -/
def projPDist (v : ℝ → ℝ) : DistRd d := Distribution.ofFun ⊤ (projP v) volume ⊤

theorem projPDist_apply (hd : 1 ≤ d) {v : ℝ → ℝ} (hv : LinGrowth v) (hvm : Measurable v)
    (φ : TestRd d) : projPDist (d := d) v φ = ∫ x, φ x * projP v x := by
  rw [projPDist, Distribution.ofFun_apply ((locallyIntegrable_projP hd hv hvm).locallyIntegrableOn _)]
  simp only [smul_eq_mul]

/-! ## `ψ_φ` and `M_φ` -/

/-- `ψ_φ(t) = ∫ φ(x) ∂_t k(e^{-t} x) dx`. -/
def psiPhi (φ : Rd d → ℝ) (t : ℝ) : ℝ := ∫ x, φ x * kdot x t

/-- `M_φ(t) = ∫ φ(x) k(e^{-t} x) dx`. -/
def mPhi (φ : Rd d → ℝ) (t : ℝ) : ℝ := ∫ x, φ x * kk d (Real.exp (-t) • x)

/-- `|kdot| ≤ C₀` everywhere. -/
theorem exists_abs_kdot_le_const : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (x : Rd d) (t : ℝ), |kdot x t| ≤ C₀ := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_kdot_le (d := d)
  refine ⟨4 * C, by positivity, fun x t => ?_⟩
  obtain ⟨h1, h2⟩ := hC x t
  by_cases h : 2 < Real.exp (-t) * ‖x‖
  · rw [h2 h, abs_zero]; positivity
  · push Not at h
    have h0 : 0 ≤ Real.exp (-t) * ‖x‖ := by positivity
    calc |kdot x t| ≤ C * (Real.exp (-t) * ‖x‖) ^ 2 := h1
      _ ≤ C * 2 ^ 2 := by gcongr
      _ = 4 * C := by ring

theorem exists_bound_testRd (φ : TestRd d) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |φ x| ≤ M := by
  obtain ⟨M, hM⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  exact ⟨M, (norm_nonneg _).trans (hM 0), fun x => by simpa only [Real.norm_eq_abs] using hM x⟩

theorem integrable_mul_kdot_left (φ : TestRd d) (t : ℝ) :
    Integrable fun x => φ x * kdot x t := by
  obtain ⟨C₀, -, hC₀⟩ := exists_abs_kdot_le_const (d := d)
  refine ((HigherDimLQGMetric.integrable_testOn φ).norm.const_mul C₀).mono'
    (φ.continuous.mul (continuous_kdot.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  nlinarith [abs_nonneg (φ x), hC₀ x t]

theorem integrable_mul_kk_left (φ : TestRd d) (t : ℝ) :
    Integrable fun x => φ x * kk d (Real.exp (-t) • x) := by
  refine (HigherDimLQGMetric.integrable_testOn φ).norm.mono'
    (φ.continuous.mul (continuous_kk.comp (continuous_id.const_smul (Real.exp (-t))))).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg (kk_nonneg _)]
  nlinarith [abs_nonneg (φ x), kk_le_one (d := d) (Real.exp (-t) • x)]

/-- `M_φ' = ψ_φ` (differentiation under the integral sign). -/
theorem hasDerivAt_mPhi (φ : TestRd d) (t : ℝ) : HasDerivAt (mPhi φ) (psiPhi φ t) t := by
  obtain ⟨C₀, -, hC₀⟩ := exists_abs_kdot_le_const (d := d)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := t)
    (s := univ) (bound := fun x => C₀ * ‖φ x‖)
    (F := fun (s : ℝ) (x : Rd d) => φ x * kk d (Real.exp (-s) • x))
    (F' := fun (s : ℝ) (x : Rd d) => φ x * kdot x s) Filter.univ_mem
    (Eventually.of_forall fun s => (integrable_mul_kk_left φ s).aestronglyMeasurable)
    (integrable_mul_kk_left φ t) (integrable_mul_kdot_left φ t).aestronglyMeasurable
    (Eventually.of_forall fun x s _ => by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      nlinarith [abs_nonneg (φ x), hC₀ x s])
    ((HigherDimLQGMetric.integrable_testOn φ).norm.const_mul C₀)
    (Eventually.of_forall fun x s _ => (hasDerivAt_kk_exp x s).const_mul (φ x))
  exact h.2

theorem continuous_psiPhi (φ : TestRd d) : Continuous (psiPhi φ) := by
  obtain ⟨C₀, -, hC₀⟩ := exists_abs_kdot_le_const (d := d)
  refine continuous_of_dominated (bound := fun x => C₀ * ‖φ x‖)
    (fun t => (integrable_mul_kdot_left φ t).aestronglyMeasurable)
    (fun t => Eventually.of_forall fun x => ?_)
    ((HigherDimLQGMetric.integrable_testOn φ).norm.const_mul C₀)
    (Eventually.of_forall fun x => continuous_const.mul
      (continuous_kdot.comp (continuous_const.prodMk continuous_id)))
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  nlinarith [abs_nonneg (φ x), hC₀ x t]

theorem ae_ne_zero (hd : 1 ≤ d) : ∀ᵐ x : Rd d, x ≠ 0 := by
  have : Nontrivial (Rd d) := by
    have : NeZero d := ⟨by omega⟩
    refine ⟨⟨EuclideanSpace.single (0 : Fin d) (1 : ℝ), 0, fun h => ?_⟩⟩
    have := congrArg (fun z : Rd d => z (0 : Fin d)) h
    simp at this
  exact compl_mem_ae_iff.2 (measure_singleton 0)

theorem tendsto_mPhi_atBot (hd : 1 ≤ d) (φ : TestRd d) : Tendsto (mPhi φ) atBot (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ := (volume : Measure (Rd d)))
    (l := atBot) (F := fun (s : ℝ) (x : Rd d) => φ x * kk d (Real.exp (-s) • x))
    (f := fun _ => 0) (fun x => ‖φ x‖)
    (Eventually.of_forall fun s => (integrable_mul_kk_left φ s).aestronglyMeasurable)
    (Eventually.of_forall fun s => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg (kk_nonneg _)]
      nlinarith [abs_nonneg (φ x), kk_le_one (d := d) (Real.exp (-s) • x)])
    (HigherDimLQGMetric.integrable_testOn φ).norm
    ((ae_ne_zero hd).mono fun x hx => by
      simpa using (tendsto_kk_exp_atBot hx).const_mul (φ x))
  simp only [integral_zero] at h
  exact h

theorem tendsto_mPhi_atTop (φ : TestRd d) : Tendsto (mPhi φ) atTop (𝓝 (∫ x, φ x)) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ := (volume : Measure (Rd d)))
    (l := atTop) (F := fun (s : ℝ) (x : Rd d) => φ x * kk d (Real.exp (-s) • x))
    (f := fun x => φ x) (fun x => ‖φ x‖)
    (Eventually.of_forall fun s => (integrable_mul_kk_left φ s).aestronglyMeasurable)
    (Eventually.of_forall fun s => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg (kk_nonneg _)]
      nlinarith [abs_nonneg (φ x), kk_le_one (d := d) (Real.exp (-s) • x)])
    (HigherDimLQGMetric.integrable_testOn φ).norm
    (Eventually.of_forall fun x => by
      simpa using (tendsto_kk_exp_atTop x).const_mul (φ x))
  exact h

theorem mPhi_log (φ : Rd d → ℝ) {r : ℝ} (hr : 0 < r) :
    mPhi φ (Real.log r) = ∫ x, φ x * kk d (r⁻¹ • x) := by
  simp only [mPhi, Real.exp_neg, Real.exp_log hr]

/-- **Decay of `ψ_φ`**: `|ψ_φ(t)| ≤ C e^{-|t|}` (`d ≥ 1`; `O(e^{dt})` at `-∞`, `O(e^{-2t})` at `+∞`). -/
theorem exists_abs_psiPhi_le (hd : 1 ≤ d) (φ : TestRd d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, |psiPhi φ t| ≤ C * Real.exp (-|t|) := by
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_abs_kdot_le (d := d)
  obtain ⟨M, hM0, hM⟩ := exists_bound_testRd φ
  have hA₂i : Integrable fun x : Rd d => |φ x| * ‖x‖ ^ 2 :=
    (φ.continuous.abs.mul (continuous_norm.pow 2)).integrable_of_hasCompactSupport
      (φ.hasCompactSupport.abs.mul_right)
  set A₂ : ℝ := ∫ x : Rd d, |φ x| * ‖x‖ ^ 2 with hA₂
  have hA₂0 : 0 ≤ A₂ := integral_nonneg fun x => by positivity
  set V : ℝ := HigherDimLQGMetric.volBall d with hV
  have hV0 : 0 ≤ V := HigherDimLQGMetric.volBall_nonneg
  refine ⟨C₂ * A₂ + 4 * C₂ * M * 2 ^ d * V, by positivity, fun t => ?_⟩
  have habs : |psiPhi φ t| ≤ ∫ x, |φ x * kdot x t| := abs_integral_le_integral_abs
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    have h1 : ∫ x, |φ x * kdot x t| ≤ ∫ x, C₂ * Real.exp (-t) ^ 2 * (|φ x| * ‖x‖ ^ 2) := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _)
        (hA₂i.const_mul _) (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [abs_mul]
      calc |φ x| * |kdot x t| ≤ |φ x| * (C₂ * (Real.exp (-t) * ‖x‖) ^ 2) :=
            mul_le_mul_of_nonneg_left (hC₂ x t).1 (abs_nonneg _)
        _ = C₂ * Real.exp (-t) ^ 2 * (|φ x| * ‖x‖ ^ 2) := by ring
    rw [integral_const_mul] at h1
    have he : Real.exp (-t) ^ 2 ≤ Real.exp (-t) := by
      have h0 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      nlinarith [Real.exp_pos (-t)]
    calc |psiPhi φ t| ≤ C₂ * Real.exp (-t) ^ 2 * A₂ := habs.trans h1
      _ ≤ C₂ * Real.exp (-t) * A₂ := by gcongr
      _ ≤ (C₂ * A₂ + 4 * C₂ * M * 2 ^ d * V) * Real.exp (-t) := by
          nlinarith [Real.exp_pos (-t), mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
            (by norm_num : (0 : ℝ) ≤ 4) hC₂0) hM0) (by positivity : (0 : ℝ) ≤ 2 ^ d)) hV0]
  · rw [abs_of_neg ht, neg_neg]
    set Bt : Set (Rd d) := closedBall 0 (2 * Real.exp t) with hBt
    have h1 : ∫ x, |φ x * kdot x t| ≤ ∫ x, Bt.indicator (fun _ => 4 * C₂ * M) x := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _)
        ((integrable_indicator_iff measurableSet_closedBall).2
          (integrableOn_const measure_closedBall_lt_top.ne))
        (Eventually.of_forall fun x => ?_)
      dsimp only
      by_cases hx : x ∈ Bt
      · rw [indicator_of_mem hx, abs_mul]
        have hxn : ‖x‖ ≤ 2 * Real.exp t := by simpa [hBt] using hx
        have h2 : Real.exp (-t) * ‖x‖ ≤ 2 := by
          rw [Real.exp_neg]
          rw [inv_mul_le_iff₀ (Real.exp_pos t)]; linarith
        have h3 : |kdot x t| ≤ 4 * C₂ := by
          calc |kdot x t| ≤ C₂ * (Real.exp (-t) * ‖x‖) ^ 2 := (hC₂ x t).1
            _ ≤ C₂ * 2 ^ 2 := by gcongr
            _ = 4 * C₂ := by ring
        nlinarith [abs_nonneg (φ x), abs_nonneg (kdot x t), hM x]
      · rw [indicator_of_notMem hx]
        have hxn : 2 * Real.exp t < ‖x‖ := by simpa [hBt] using hx
        have h2 : 2 < Real.exp (-t) * ‖x‖ := by
          rw [Real.exp_neg, lt_inv_mul_iff₀ (Real.exp_pos t)]; linarith
        rw [(hC₂ x t).2 h2, mul_zero, abs_zero]
    rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, measureReal_def,
      HigherDimLQGMetric.volume_closedBall_real _ (by positivity)] at h1
    have hpow : Real.exp t ^ d ≤ Real.exp t :=
      pow_le_of_le_one (Real.exp_pos t).le (Real.exp_le_one_iff.2 ht.le) (by omega)
    calc |psiPhi φ t| ≤ (2 * Real.exp t) ^ d * V * (4 * C₂ * M) := habs.trans h1
      _ = 4 * C₂ * M * 2 ^ d * V * Real.exp t ^ d := by rw [mul_pow]; ring
      _ ≤ 4 * C₂ * M * 2 ^ d * V * Real.exp t := by gcongr
      _ ≤ (C₂ * A₂ + 4 * C₂ * M * 2 ^ d * V) * Real.exp t := by
          nlinarith [Real.exp_pos t, mul_nonneg hC₂0 hA₂0]

/-- **Fubini**: `⟨P(v), φ⟩ = ∫ v(t) ψ_φ(t) dt`. -/
theorem projPDist_apply_eq_integral_psi (hd : 1 ≤ d) {v : ℝ → ℝ} (hv : LinGrowth v)
    (hvm : Measurable v) (φ : TestRd d) : projPDist (d := d) v φ = ∫ t, v t * psiPhi φ t := by
  rw [projPDist_apply hd hv hvm]
  obtain ⟨B, hB0, hB⟩ := exists_integral_abs_mul_kdot_le (d := d) hv
  set F : Rd d → ℝ → ℝ := fun x t => φ x * (v t * kdot x t) with hF
  have hFm : Measurable (Function.uncurry F) :=
    (φ.continuous.measurable.comp measurable_fst).mul ((hvm.comp measurable_snd).mul measurable_kdot)
  have hFi : Integrable (Function.uncurry F) (volume.prod volume) := by
    refine (integrable_prod_iff hFm.aestronglyMeasurable).2 ⟨Eventually.of_forall fun x => ?_, ?_⟩
    · exact (integrable_mul_kdot hv hvm.aestronglyMeasurable x).const_mul (φ x)
    · have hg : Integrable fun x : Rd d => |φ x| • (B • fun x : Rd d => 1 + |Real.log ‖x‖|) x :=
        ((locallyIntegrable_one_add_abs_log hd).smul B).integrable_smul_left_of_hasCompactSupport
          φ.continuous.abs φ.hasCompactSupport.abs
      have hm : StronglyMeasurable fun x => ∫ t, ‖Function.uncurry F (x, t)‖ :=
        (hFm.norm.stronglyMeasurable).integral_prod_right (ν := volume)
      refine hg.mono' hm.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      have e : ∫ t, ‖Function.uncurry F (x, t)‖ = |φ x| * ∫ t, |v t * kdot x t| := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        simp only [Function.uncurry_apply_pair, hF, Real.norm_eq_abs, abs_mul]
      rw [e, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _)
        (integral_nonneg fun t => abs_nonneg _))]
      simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hB x) (abs_nonneg _)
  have e1 : ∀ x, φ x * projP v x = ∫ t, F x t := fun x => by
    rw [projP, ← integral_const_mul]
  have e2 : ∀ t, ∫ x, F x t = v t * psiPhi φ t := fun t => by
    rw [psiPhi, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hF]; ring
  simp_rw [e1]
  rw [integral_integral_swap hFi]
  simp_rw [e2]

/-! ## Lemma B4.4 ((3.3)) -/

theorem kdot_exp_smul (s t : ℝ) (x : Rd d) : kdot (Real.exp s • x) t = kdot x (t - s) := by
  have e : Real.exp (-t) • Real.exp s • x = Real.exp (-(t - s)) • x := by
    rw [smul_smul, ← Real.exp_add]; ring_nf
  simp only [kdot, e]

/-- **(3.3), dilation**: `P(v)(e^s x) − v(s) = P(v(s + ·) − v(s))(x)` for `x ≠ 0`. -/
theorem projP_exp_smul_sub {v : ℝ → ℝ} (hv : LinGrowth v) (hvm : Measurable v) {x : Rd d}
    (hx : x ≠ 0) (s : ℝ) :
    projP v (Real.exp s • x) - v s = projP (fun t => v (s + t) - v s) x := by
  have h1 : projP v (Real.exp s • x) = ∫ t, v (s + t) * kdot x t := by
    rw [projP]
    have := integral_sub_right_eq_self (μ := volume) (fun u => v (s + u) * kdot x u) s
    simp only [add_sub_cancel] at this
    rw [← this]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [kdot_exp_smul]
  have hi1 : Integrable fun t => v (s + t) * kdot x t :=
    integrable_mul_kdot (hv.comp_add_left s) (hvm.comp (measurable_const_add s)).aestronglyMeasurable x
  have hi2 : Integrable fun t => v s * kdot x t := (integrable_kdot x).const_mul (v s)
  rw [h1, projP]
  have e : (fun t => (v (s + t) - v s) * kdot x t) = fun t => v (s + t) * kdot x t - v s * kdot x t := by
    funext t; ring
  rw [e, integral_sub hi1 hi2, integral_const_mul, integral_kdot hx, mul_one]

theorem kdot_eq_zero_of_kk_eq_zero {x : Rd d} {a : ℝ}
    (hx : ∀ r ≤ a, kk d (Real.exp (-r) • x) = 0) {r : ℝ} (hr : r < a) : kdot x r = 0 := by
  have h1 := hasDerivAt_kk_exp x r
  have h2 : (fun s => kk d (Real.exp (-s) • x)) =ᶠ[𝓝 r] fun _ => (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds hr] with s hs
    exact hx s (le_of_lt hs)
  exact h1.unique ((hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq h2)

/-- **(3.3), outside the kernel range** (used for (4.3)): if `k(e^{-r} x) = 0` for all `r ≤ 0` (e.g. `‖x‖ ≥ 2`),
`P(v)(x) − v(0) = ∫_0^∞ ∂_r[k(e^{-r} x)] (v(r) − v(0)) dr`. -/
theorem projP_sub_eq_integral_Ioi {v : ℝ → ℝ} (hv : LinGrowth v) (hvm : Measurable v) {x : Rd d}
    (hx : ∀ r ≤ 0, kk d (Real.exp (-r) • x) = 0) :
    projP v x - v 0 = ∫ r in Ioi 0, kdot x r * (v r - v 0) := by
  have hi : Integrable fun t => v t * kdot x t := integrable_mul_kdot hv hvm.aestronglyMeasurable x
  have h0 : ∫ r in Iio 0, v r * kdot x r = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun r hr => by
      rw [kdot_eq_zero_of_kk_eq_zero hx (mem_Iio.1 hr), mul_zero]
  have hsplit : projP v x = ∫ r in Ioi 0, v r * kdot x r := by
    rw [projP, ← integral_add_compl measurableSet_Ici hi, compl_Ici, h0, add_zero,
      integral_Ici_eq_integral_Ioi]
  have hk : ∫ r in Ioi 0, kdot x r = 1 := by
    rw [integral_Ioi_kdot, neg_zero, Real.exp_zero, one_smul]
    have := hx 0 le_rfl
    rw [neg_zero, Real.exp_zero, one_smul] at this
    rw [this, sub_zero]
  rw [hsplit]
  have e : (fun r => kdot x r * (v r - v 0)) = fun r => v r * kdot x r - v 0 * kdot x r := by
    funext r; ring
  rw [e, integral_sub hi.integrableOn ((integrable_kdot x).integrableOn.const_mul (v 0)),
    integral_const_mul, hk, mul_one]

/-! ## `P(a ·) = a log |·| − a c_K` -/

/-- The first unit vector `e₁`. -/
def unitE1 (d : ℕ) [NeZero d] : Rd d := EuclideanSpace.single 0 1

theorem norm_unitE1 [NeZero d] : ‖unitE1 d‖ = 1 := by
  simp [unitE1]

theorem unitE1_ne_zero [NeZero d] : unitE1 d ≠ 0 := by
  intro h
  have := norm_unitE1 (d := d)
  rw [h, norm_zero] at this
  exact zero_ne_one this

/-- `c_K = ∫_ℝ [k(e^{-t} e₁) − 1_{t ≥ 0}] dt` (blueprint Lemma B4.4). -/
def cK (d : ℕ) [NeZero d] : ℝ :=
  ∫ t, (kk d (Real.exp (-t) • unitE1 d) - (Ici (0 : ℝ)).indicator 1 t)

/-- Radiality in scale: `∂_t k(e^{-t} x) = (∂_t k(e^{-t} e))(t − log ‖x‖)` for a unit vector `e`. -/
theorem kdot_eq_kdot_unit {x : Rd d} (hx : x ≠ 0) {e : Rd d} (he : ‖e‖ = 1) (t : ℝ) :
    kdot x t = kdot e (t - Real.log ‖x‖) := by
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h1 := hasDerivAt_kk_exp x t
  have h2 := (hasDerivAt_kk_exp e (t - Real.log ‖x‖)).comp_sub_const t (Real.log ‖x‖)
  have hfun : (fun s => kk d (Real.exp (-s) • x)) =
      fun s => kk d (Real.exp (-(s - Real.log ‖x‖)) • e) := by
    funext s
    refine kk_eq_of_norm_eq ?_
    rw [norm_exp_smul, norm_exp_smul, he, mul_one, neg_sub, Real.exp_sub, Real.exp_log hxn,
      Real.exp_neg]
    field_simp
  rw [hfun] at h1
  exact h1.unique h2

/-- `∫ t ∂_t k(e^{-t} e₁) dt = -c_K` (integration by parts on both half lines). -/
theorem integral_mul_kdot_unit [NeZero d] : ∫ t, t * kdot (unitE1 d) t = -cK d := by
  set e := unitE1 d with he
  have hen : ‖e‖ = 1 := norm_unitE1
  set f : ℝ → ℝ := fun t => kk d (Real.exp (-t) • e) with hf
  have hfn : ∀ t, ‖Real.exp (-t) • e‖ = Real.exp (-t) := fun t => by rw [norm_exp_smul, hen, mul_one]
  obtain ⟨L, hL0, hL⟩ := HigherDimLFPP.exists_one_sub_autoCorr_le
    (isLFPPKernel_kappa0 (d := d))
  have hf1 : ∀ t, 0 ≤ 1 - f t ∧ 1 - f t ≤ L * Real.exp (-t) ^ 2 := fun t => by
    have := hL (Real.exp (-t) • e); rw [hfn] at this; exact this
  have hf0 : ∀ t, 0 ≤ f t := fun t => kk_nonneg _
  have hfle : ∀ t, f t ≤ 1 := fun t => kk_le_one _
  have hfz : ∀ t, t ≤ -Real.log 2 → f t = 0 := fun t ht => by
    refine kk_eq_zero ?_
    rw [hfn]
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (-t) := Real.exp_le_exp.2 (by linarith)
  have hf2 : ∀ t, f t ≤ 2 * Real.exp t := fun t => by
    by_cases ht : t ≤ -Real.log 2
    · rw [hfz t ht]; positivity
    · push Not at ht
      have : 1 / 2 < Real.exp t := by
        calc (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
              rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
          _ < Real.exp t := Real.exp_lt_exp.2 ht
      linarith [hfle t]
  have hfc : Continuous f := continuous_kk_exp e
  have hexpIci : IntegrableOn (fun t : ℝ => L * Real.exp (-1 * t)) (Ici 0) :=
    ((integrableOn_Ici_iff_integrableOn_Ioi enorm_ne_top).2
      (exp_neg_integrableOn_Ioi 0 one_pos)).const_mul L
  have hint1 : IntegrableOn (fun t => f t - 1) (Ici 0) := by
    refine hexpIci.mono' ((hfc.sub continuous_const).aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Ici).2 (Eventually.of_forall fun t ht => ?_))
    have ht0 : (0 : ℝ) ≤ t := ht
    rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (hf1 t).1]
    have : Real.exp (-t) ^ 2 ≤ Real.exp (-1 * t) := by
      rw [neg_one_mul]
      have h0 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      nlinarith [Real.exp_pos (-t)]
    nlinarith [(hf1 t).2]
  have hint2 : IntegrableOn f (Iic 0) := by
    refine ((integrableOn_exp_Iic 0).const_mul 2).mono' hfc.aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 t)]
    exact hf2 t
  have hlin : LinGrowth fun t : ℝ => t := by simpa using linGrowth_const_mul_id 1
  have hint3 : Integrable fun t => t * kdot e t :=
    integrable_mul_kdot hlin measurable_id.aestronglyMeasurable e
  -- integration by parts on `(0, ∞)`
  have hIoi : ∫ t in Ioi 0, t * kdot e t = -∫ t in Ioi 0, (f t - 1) := by
    have h := integral_Ioi_mul_deriv_eq_deriv_mul (a := 0) (a' := 0) (b' := 0)
      (u := fun t : ℝ => t) (v := fun t => f t - 1) (u' := fun _ => 1) (v' := kdot e)
      (fun t _ => hasDerivAt_id t) (fun t _ => (hasDerivAt_kk_exp e t).sub_const 1)
      hint3.integrableOn ((hint1.mono_set Ioi_subset_Ici_self).congr_fun
        (fun t _ => by simp) measurableSet_Ioi)
      ?_ ?_
    · simpa using h
    · have hc : Continuous fun t : ℝ => t * (f t - 1) := continuous_id.mul (hfc.sub continuous_const)
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rw [zero_mul] at this
      exact this
    · have hlim : Tendsto (fun t : ℝ => L * (t ^ 1 * Real.exp (-t))) atTop (𝓝 0) := by
        simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul L
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [eventually_ge_atTop 0] with t ht
      rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg ht, abs_sub_comm,
        abs_of_nonneg (hf1 t).1, pow_one]
      have : Real.exp (-t) ^ 2 ≤ Real.exp (-t) := by
        have h0 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
        nlinarith [Real.exp_pos (-t)]
      nlinarith [mul_le_mul_of_nonneg_left (hf1 t).2 ht,
        mul_le_mul_of_nonneg_left this (mul_nonneg ht hL0)]
  -- integration by parts on `(-∞, 0]`
  have hIic : ∫ t in Iic 0, t * kdot e t = -∫ t in Iic 0, f t := by
    have h := integral_Iic_mul_deriv_eq_deriv_mul (a := 0) (a' := 0) (b' := 0)
      (u := fun t : ℝ => t) (v := f) (u' := fun _ => 1) (v' := kdot e)
      (fun t _ => hasDerivAt_id t) (fun t _ => hasDerivAt_kk_exp e t)
      hint3.integrableOn (hint2.congr_fun (fun t _ => by simp) measurableSet_Iic) ?_ ?_
    · simpa using h
    · have hc : Continuous fun t : ℝ => t * f t := continuous_id.mul hfc
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Iio 0))
      rw [zero_mul] at this
      exact this
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_le_atBot (-Real.log 2)] with t ht
      rw [Pi.mul_apply, hfz t ht, mul_zero]
  -- assemble
  have hg : Integrable fun t => f t - (Ici (0 : ℝ)).indicator 1 t := by
    have h1 : IntegrableOn (fun t => f t - (Ici (0 : ℝ)).indicator 1 t) (Ici 0) :=
      hint1.congr_fun (fun t ht => by rw [indicator_of_mem ht, Pi.one_apply]) measurableSet_Ici
    have h2 : IntegrableOn (fun t => f t - (Ici (0 : ℝ)).indicator 1 t) (Iio 0) :=
      (hint2.mono_set Iio_subset_Iic_self).congr_fun
        (fun t ht => by rw [indicator_of_notMem (fun h => absurd (mem_Ici.1 h) (not_le.2 ht)),
          sub_zero]) measurableSet_Iio
    have := h2.union h1
    rwa [Iio_union_Ici, integrableOn_univ] at this
  have hcK : cK d = (∫ t in Ioi 0, (f t - 1)) + ∫ t in Iic 0, f t := by
    have e0 : cK d = ∫ t, (f t - (Ici (0 : ℝ)).indicator 1 t) := rfl
    rw [e0, ← integral_add_compl measurableSet_Ici hg, compl_Ici, integral_Ici_eq_integral_Ioi,
      integral_Iic_eq_integral_Iio]
    have e1 : ∫ t in Ioi 0, (f t - (Ici (0 : ℝ)).indicator 1 t) = ∫ t in Ioi 0, (f t - 1) :=
      setIntegral_congr_fun measurableSet_Ioi fun t ht => by
        rw [indicator_of_mem (mem_Ici.2 (le_of_lt ht)), Pi.one_apply]
    have e2 : ∫ t in Iio 0, (f t - (Ici (0 : ℝ)).indicator 1 t) = ∫ t in Iio 0, f t :=
      setIntegral_congr_fun measurableSet_Iio fun t ht => by
        rw [indicator_of_notMem (fun h => absurd (mem_Ici.1 h) (not_le.2 ht)), sub_zero]
    rw [e1, e2]
  rw [← integral_add_compl measurableSet_Ioi hint3, compl_Ioi, hIoi, hIic, hcK]
  ring

/-- **(3.3), linear paths**: `P(a ·)(x) = a log ‖x‖ − a c_K` for `x ≠ 0`. -/
theorem projP_const_mul_id [NeZero d] (a : ℝ) {x : Rd d} (hx : x ≠ 0) :
    projP (fun t => a * t) x = a * Real.log ‖x‖ - a * cK d := by
  set c := Real.log ‖x‖ with hc
  have hlin : LinGrowth fun t : ℝ => t := by simpa using linGrowth_const_mul_id 1
  have hint3 : Integrable fun t => t * kdot (unitE1 d) t :=
    integrable_mul_kdot hlin measurable_id.aestronglyMeasurable _
  have h1 : projP (fun t => a * t) x = ∫ u, a * (u + c) * kdot (unitE1 d) u := by
    rw [projP]
    have := integral_sub_right_eq_self (μ := volume)
      (fun u => a * (u + c) * kdot (unitE1 d) u) c
    simp only [sub_add_cancel] at this
    rw [← this]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [kdot_eq_kdot_unit hx norm_unitE1 t, hc]
  have e : (fun u => a * (u + c) * kdot (unitE1 d) u) =
      fun u => a * (u * kdot (unitE1 d) u) + a * c * kdot (unitE1 d) u := by
    funext u; ring
  rw [h1, e, integral_add (hint3.const_mul a) ((integrable_kdot _).const_mul _),
    integral_const_mul, integral_const_mul, integral_mul_kdot_unit, integral_kdot unitE1_ne_zero]
  ring

end ConformalDimension.Field
