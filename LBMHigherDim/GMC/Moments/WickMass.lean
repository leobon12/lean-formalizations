import LBMHigherDim.GMC.Moments.GaussField

/-!
# Wick chaos masses of a Gaussian field over a finite measure (blueprint L1, proof of Cor L1.6)

For a centred Gaussian field `X` with covariance `C` (`IsCGField`), a finite measure `ν` on `E` and a measurable map
`σ : E → E` (the identity, or a Riemann selector), `chaosMassAt ν C σ x = ∫⁻ e^{x(σ t) − C(σt,σt)/2} ν(dt)`.

* `lintegral_chaosMassAt`: `E I_σ = ν(E)`;
* `lintegral_chaosMassAt_rpow_le`: `E I_σ^p ≤ ν(E)^p e^{(p²−p)M/2}` (`p ≥ 1`, `C(σt,σt) ≤ M`), by Jensen (`lintegral_rpow_le`);
* `lintegral_sq_toReal_sub_le`: `E (I_σ − I_τ)² ≤ ν(E) ∫ (e^{C(σt,σt)} − 2e^{C(σt,τt)} + e^{C(τt,τt)}) ν(dt)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace LBMHigherDim

/-! ### Jensen for `x ↦ x^p` (`p ≥ 1`) over a finite measure, in `ℝ≥0∞` -/

theorem lintegral_rpow_le {α : Type*} [MeasurableSpace α] (μ : Measure α) {f : α → ℝ≥0∞} (hf : AEMeasurable f μ)
    {p : ℝ} (hp : 1 ≤ p) : (∫⁻ a, f a ∂μ) ^ p ≤ μ univ ^ (p - 1) * ∫⁻ a, f a ^ p ∂μ := by
  rcases hp.eq_or_lt with h1 | h1
  · subst h1; simp
  set q := p / (p - 1) with hq
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent h1
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hf (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul] at h
  have hp0 : 0 ≤ p := by linarith
  calc (∫⁻ a, f a ∂μ) ^ p
      ≤ ((∫⁻ a, f a ^ p ∂μ) ^ (1 / p) * μ univ ^ (1 / q)) ^ p := ENNReal.rpow_le_rpow h hp0
    _ = (∫⁻ a, f a ^ p ∂μ) * μ univ ^ (p - 1) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        congr 1
        · rw [one_div_mul_cancel (by linarith), ENNReal.rpow_one]
        · congr 1; rw [hq]; field_simp
    _ = μ univ ^ (p - 1) * ∫⁻ a, f a ^ p ∂μ := mul_comm _ _

variable {E : Type*} [MeasurableSpace E]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {X : Ω → E → ℝ} {C : E → E → ℝ}

open IsCGField

/-- `I_σ(x) = ∫⁻ e^{x(σ t) − C(σt,σt)/2} ν(dt)`. -/
noncomputable def chaosMassAt (ν : Measure E) (C : E → E → ℝ) (σ : E → E) (x : E → ℝ) : ℝ≥0∞ :=
  ∫⁻ t, ENNReal.ofReal (wick C x (σ t)) ∂ν

/-- **The Wick chaos mass** `I^X = ∫⁻ e^{X(t) − C(t,t)/2} ν(dt)` (blueprint L1, Cor L1.6; L1B, Lemma L1B.1). -/
noncomputable def chaosMass (ν : Measure E) (C : E → E → ℝ) (x : E → ℝ) : ℝ≥0∞ := chaosMassAt ν C id x

namespace IsCGField

/-- `t ↦ C(t,t) = E X(t)²` is measurable. -/
theorem measurable_C_diag (hX : IsCGField P X C) : Measurable fun t => C t t := by
  have hP := hX.isProbabilityMeasure
  have : (fun t => C t t) = fun t => ∫ ω, X ω t ^ 2 ∂P := by
    funext t
    rw [← hX.variance_eq, variance_eq_integral (hX.measurable_eval t).aemeasurable, hX.centred]
    simp
  rw [this]
  have hm : StronglyMeasurable (Function.uncurry fun ω t => X ω t ^ 2) :=
    (hX.measurable.pow_const 2).stronglyMeasurable
  exact (hm.integral_prod_left' (μ := P)).measurable

theorem measurable_wick_uncurry (hX : IsCGField P X C) {σ : E → E} (hσ : Measurable σ) :
    Measurable fun p : Ω × E => wick C (X p.1) (σ p.2) := by
  unfold wick
  refine Real.measurable_exp.comp (Measurable.sub ?_ ?_)
  · exact hX.measurable.comp (measurable_fst.prodMk (hσ.comp measurable_snd))
  · exact ((hX.measurable_C_diag.comp (hσ.comp measurable_snd)).div_const 2)

theorem measurable_chaosMassAt (hX : IsCGField P X C) {ν : Measure E} [SFinite ν] {σ : E → E}
    (hσ : Measurable σ) : Measurable fun ω => chaosMassAt ν C σ (X ω) :=
  (ENNReal.measurable_ofReal.comp (hX.measurable_wick_uncurry hσ)).lintegral_prod_right'

/-- `E I_σ = ν(E)`. -/
theorem lintegral_chaosMassAt (hX : IsCGField P X C) {ν : Measure E} [SFinite ν] {σ : E → E}
    (hσ : Measurable σ) : ∫⁻ ω, chaosMassAt ν C σ (X ω) ∂P = ν univ := by
  have hP := hX.isProbabilityMeasure
  unfold chaosMassAt
  rw [lintegral_lintegral_swap (show Measurable (Function.uncurry fun ω t =>
    ENNReal.ofReal (wick C (X ω) (σ t))) from
      ENNReal.measurable_ofReal.comp (hX.measurable_wick_uncurry hσ)).aemeasurable]
  have : ∀ t, ∫⁻ ω, ENNReal.ofReal (wick C (X ω) (σ t)) ∂P = 1 := fun t => by
    rw [← ofReal_integral_eq_lintegral_ofReal (by simpa using hX.integrable_wick_rpow 1 (σ t))
      (Eventually.of_forall fun ω => (wick_pos _ _).le), hX.integral_wick, ENNReal.ofReal_one]
  simp [this]

theorem ae_chaosMassAt_lt_top (hX : IsCGField P X C) {ν : Measure E} [IsFiniteMeasure ν] {σ : E → E}
    (hσ : Measurable σ) : ∀ᵐ ω ∂P, chaosMassAt ν C σ (X ω) < ⊤ :=
  ae_lt_top (hX.measurable_chaosMassAt hσ) (by rw [hX.lintegral_chaosMassAt hσ]; exact measure_ne_top _ _)

/-- **Moment bound** `E I_σ^p ≤ ν(E)^p e^{(p²−p)M/2}` for `p ≥ 1` when `C(σt,σt) ≤ M` (Jensen). -/
theorem lintegral_chaosMassAt_rpow_le (hX : IsCGField P X C) {ν : Measure E} [IsFiniteMeasure ν] {σ : E → E}
    (hσ : Measurable σ) {M : ℝ} (hM : ∀ᵐ t ∂ν, C (σ t) (σ t) ≤ M) {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ ω, chaosMassAt ν C σ (X ω) ^ p ∂P ≤ ν univ ^ p * ENNReal.ofReal (Real.exp ((p ^ 2 - p) * M / 2)) := by
  have hP := hX.isProbabilityMeasure
  have hp0 : 0 ≤ p := by linarith
  have hJ : ∀ ω, chaosMassAt ν C σ (X ω) ^ p ≤
      ν univ ^ (p - 1) * ∫⁻ t, ENNReal.ofReal (wick C (X ω) (σ t) ^ p) ∂ν := fun ω => by
    refine (lintegral_rpow_le ν ?_ hp).trans_eq ?_
    · exact (ENNReal.measurable_ofReal.comp
        ((hX.measurable_wick_uncurry hσ).comp (measurable_const.prodMk measurable_id))).aemeasurable
    · congr 1
      refine lintegral_congr fun t => ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (wick_pos _ _).le hp0]
  have hmeas : Measurable fun p' : Ω × E => ENNReal.ofReal (wick C (X p'.1) (σ p'.2) ^ p) :=
    ENNReal.measurable_ofReal.comp ((hX.measurable_wick_uncurry hσ).pow_const p)
  calc ∫⁻ ω, chaosMassAt ν C σ (X ω) ^ p ∂P
      ≤ ∫⁻ ω, ν univ ^ (p - 1) * ∫⁻ t, ENNReal.ofReal (wick C (X ω) (σ t) ^ p) ∂ν ∂P := lintegral_mono hJ
    _ = ν univ ^ (p - 1) * ∫⁻ t, ∫⁻ ω, ENNReal.ofReal (wick C (X ω) (σ t) ^ p) ∂P ∂ν := by
        rw [lintegral_const_mul _ hmeas.lintegral_prod_right', lintegral_lintegral_swap
          (show Measurable (Function.uncurry fun ω t => ENNReal.ofReal (wick C (X ω) (σ t) ^ p)) from
            hmeas).aemeasurable]
    _ ≤ ν univ ^ (p - 1) * ∫⁻ _t, ENNReal.ofReal (Real.exp ((p ^ 2 - p) * M / 2)) ∂ν := by
        refine mul_le_mul_of_nonneg_left (lintegral_mono_ae ?_) zero_le
        filter_upwards [hM] with t ht
        rw [← ofReal_integral_eq_lintegral_ofReal (hX.integrable_wick_rpow p (σ t))
          (Eventually.of_forall fun ω => Real.rpow_nonneg (wick_pos _ _).le _), hX.integral_wick_rpow]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        have : 0 ≤ p ^ 2 - p := by nlinarith
        have := mul_le_mul_of_nonneg_left ht this
        linarith
    _ = ν univ ^ p * ENNReal.ofReal (Real.exp ((p ^ 2 - p) * M / 2)) := by
        rw [lintegral_const]
        rcases eq_or_ne (ν univ) 0 with h0 | h0
        · simp [h0, ENNReal.zero_rpow_of_pos (by linarith : (0 : ℝ) < p)]
        · calc ν univ ^ (p - 1) * (ENNReal.ofReal (Real.exp ((p ^ 2 - p) * M / 2)) * ν univ)
              = ν univ ^ (p - 1) * ν univ ^ (1 : ℝ) * ENNReal.ofReal (Real.exp ((p ^ 2 - p) * M / 2)) := by
                rw [ENNReal.rpow_one]; ring
            _ = _ := by rw [← ENNReal.rpow_add _ _ h0 (measure_ne_top _ _), sub_add_cancel]

theorem integrable_wick_of_lt_top {ν : Measure E} (hX : IsCGField P X C) {σ : E → E} (hσ : Measurable σ) {ω : Ω}
    (h : chaosMassAt ν C σ (X ω) < ⊤) : Integrable (fun t => wick C (X ω) (σ t)) ν := by
  have hm : Measurable fun t => wick C (X ω) (σ t) :=
    (hX.measurable_wick_uncurry hσ).comp (measurable_const.prodMk measurable_id)
  exact (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
    (Eventually.of_forall fun t => (wick_pos _ _).le)).1 h.ne

theorem toReal_chaosMassAt {ν : Measure E} (hX : IsCGField P X C) {σ : E → E} (hσ : Measurable σ) (ω : Ω) :
    (chaosMassAt ν C σ (X ω)).toReal = ∫ t, wick C (X ω) (σ t) ∂ν := by
  have hm : Measurable fun t => wick C (X ω) (σ t) :=
    (hX.measurable_wick_uncurry hσ).comp (measurable_const.prodMk measurable_id)
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun t => (wick_pos _ _).le)
    hm.aestronglyMeasurable]
  rfl

/-- **The `L²` Riemann error** `E (I_σ − I_τ)² ≤ ν(E) ∫ (e^{C(σt,σt)} − 2e^{C(σt,τt)} + e^{C(τt,τt)}) ν(dt)`
(blueprint L1, proof of Cor L1.6). -/
theorem lintegral_sq_toReal_sub_le (hX : IsCGField P X C) {ν : Measure E} [IsFiniteMeasure ν] {σ τ : E → E}
    (hσ : Measurable σ) (hτ : Measurable τ) :
    ∫⁻ ω, ENNReal.ofReal (((chaosMassAt ν C σ (X ω)).toReal - (chaosMassAt ν C τ (X ω)).toReal) ^ 2) ∂P ≤
      ν univ * ∫⁻ t, ENNReal.ofReal (Real.exp (C (σ t) (σ t)) - 2 * Real.exp (C (σ t) (τ t)) +
        Real.exp (C (τ t) (τ t))) ∂ν := by
  have hP := hX.isProbabilityMeasure
  set D : Ω → E → ℝ := fun ω t => wick C (X ω) (σ t) - wick C (X ω) (τ t) with hD
  have hDm : Measurable (Function.uncurry D) :=
    (hX.measurable_wick_uncurry hσ).sub (hX.measurable_wick_uncurry hτ)
  have hpt : ∀ᵐ ω ∂P, ENNReal.ofReal (((chaosMassAt ν C σ (X ω)).toReal -
      (chaosMassAt ν C τ (X ω)).toReal) ^ 2) ≤ ν univ * ∫⁻ t, ENNReal.ofReal (D ω t ^ 2) ∂ν := by
    filter_upwards [hX.ae_chaosMassAt_lt_top (ν := ν) hσ, hX.ae_chaosMassAt_lt_top (ν := ν) hτ] with ω h1 h2
    have i1 := hX.integrable_wick_of_lt_top hσ h1
    have i2 := hX.integrable_wick_of_lt_top hτ h2
    rw [hX.toReal_chaosMassAt hσ, hX.toReal_chaosMassAt hτ, ← integral_sub i1 i2]
    have hDω : Measurable (D ω) := hDm.comp (measurable_const.prodMk measurable_id)
    calc ENNReal.ofReal ((∫ t, D ω t ∂ν) ^ 2) = ENNReal.ofReal |∫ t, D ω t ∂ν| ^ (2 : ℝ) := by
          rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), ENNReal.rpow_two]
      _ ≤ (∫⁻ t, ENNReal.ofReal |D ω t| ∂ν) ^ (2 : ℝ) := by
          refine ENNReal.rpow_le_rpow ?_ (by norm_num)
          refine (ENNReal.ofReal_le_ofReal (abs_integral_le_integral_abs)).trans ?_
          have hi : Integrable (fun t => |D ω t|) ν := (i1.sub i2).abs
          rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun t => abs_nonneg _)]
      _ ≤ ν univ ^ ((2 : ℝ) - 1) * ∫⁻ t, ENNReal.ofReal |D ω t| ^ (2 : ℝ) ∂ν :=
          lintegral_rpow_le ν (ENNReal.measurable_ofReal.comp hDω.abs).aemeasurable (by norm_num)
      _ = ν univ * ∫⁻ t, ENNReal.ofReal (D ω t ^ 2) ∂ν := by
          norm_num
          congr 1
          refine lintegral_congr fun t => ?_
          rw [← sq_abs (D ω t), ENNReal.ofReal_pow (abs_nonneg _)]
  have hDm2 : Measurable fun p : Ω × E => ENNReal.ofReal (D p.1 p.2 ^ 2) :=
    ENNReal.measurable_ofReal.comp (hDm.pow_const 2)
  calc _ ≤ ∫⁻ ω, ν univ * ∫⁻ t, ENNReal.ofReal (D ω t ^ 2) ∂ν ∂P := lintegral_mono_ae hpt
    _ = ν univ * ∫⁻ t, ∫⁻ ω, ENNReal.ofReal (D ω t ^ 2) ∂P ∂ν := by
        rw [lintegral_const_mul _ hDm2.lintegral_prod_right', lintegral_lintegral_swap
          (show Measurable (Function.uncurry fun ω t => ENNReal.ofReal (D ω t ^ 2)) from hDm2).aemeasurable]
    _ = _ := by
        congr 1
        refine lintegral_congr fun t => ?_
        have hi : Integrable (fun ω => D ω t ^ 2) P := by
          have e : (fun ω => D ω t ^ 2) = fun ω => wick C (X ω) (σ t) * wick C (X ω) (σ t) -
              2 * (wick C (X ω) (σ t) * wick C (X ω) (τ t)) + wick C (X ω) (τ t) * wick C (X ω) (τ t) := by
            funext ω; simp only [hD]; ring
          rw [e]
          exact ((hX.integrable_wick_mul _ _).sub ((hX.integrable_wick_mul _ _).const_mul 2)).add
            (hX.integrable_wick_mul _ _)
        rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun ω => sq_nonneg _),
          hD, hX.integral_wick_sub_sq]

end IsCGField

end LBMHigherDim
