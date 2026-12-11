import LBMHigherDim.Prototype.GMC
import GMCTilings.GMC.MollCov
import GMCTilings.GMC.Kernel
import HigherDimLQGMetric.Sphere.Var
import HigherDimLQGMetric.Frozen.NormLGFLawSpec
import Mathlib

/-!
# The covariance kernel of the normalized LGF (blueprint L1, Lemma L1.2; L1-notes "Covariance of the normalized field")

* `sphLog_eq_neg_sphPot`, `continuous_sphLog`: `g = −F₁` (HigherDimLQGMetric's `sphPot`), continuous for `d ≥ 2` (Lemma L1.2(i));
* `kernelPot_eq`, `continuous_kernelPot`: `u_ψ(x) = ∫ K(x,y) ψ(y) dy = −(log|·| ∗ ψ)(x) + (g(x) + κ_d) ∫ψ + ∫ g ψ`, continuous;
* `covBil_eq_kernelBil`: GMCTilings' `covBil` (the covariance of the normalized LGF on all test functions,
  `IsNormalizedLGF.isCovField`) is `∬ K φ ψ` (prototype lemma of `Prototype/GMC.lean`);
* `covBil_eq_covariance`, `covBilLin`: `covBil` is the covariance of the canonical normalized LGF `normLGFLaw d`, hence a
  symmetric positive semidefinite bilinear form (Definition L1.10b);
* `abs_covBil_le`: the sup-norm bound `|B(f,f)| ≤ C_k ‖f‖²_∞` for `f` supported in `B(0,k)` (proof of Lemma L1.10c (M3)).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal

namespace LBMHigherDim

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-! ### `g` and the kernel -/

/-- `g = −F₁`, where `F₁ = sphPot d` is HigherDimLQGMetric's logarithmic potential of the unit sphere. -/
theorem sphLog_eq_neg_sphPot (d : ℕ) (x : Rd d) : sphLog d x = -sphPot d x := by
  simp only [sphLog, sphPot, logPotM, integral_neg, neg_neg]

/-- Lemma L1.2(i): `g` is continuous (`d ≥ 2`). -/
theorem continuous_sphLog (hd : 2 ≤ d) : Continuous (sphLog d) := by
  have : sphLog d = fun x => -sphPot d x := funext (sphLog_eq_neg_sphPot d)
  rw [this]
  exact (continuous_sphPot hd).neg

/-- `K = covKer` of GMCTilings (written with `sphPot`). -/
theorem lgfKernel_eq (x y : Rd d) :
    lgfKernel d x y = -Real.log ‖x - y‖ - sphPot d x - sphPot d y + GMCTilings.kappaSphere d := by
  simp only [lgfKernel, sphLog_eq_neg_sphPot]
  ring

theorem integrable_sphLog_mul (hd : 2 ≤ d) (ψ : TestRd d) : Integrable fun y => sphLog d y * ψ y :=
  ((continuous_sphLog hd).mul ψ.continuous).integrable_of_hasCompactSupport ψ.hasCompactSupport.mul_left

theorem integrable_mul_sphLog (hd : 2 ≤ d) (ψ : TestRd d) : Integrable fun y => ψ y * sphLog d y :=
  (ψ.continuous.mul (continuous_sphLog hd)).integrable_of_hasCompactSupport ψ.hasCompactSupport.mul_right

theorem integrable_test (ψ : TestRd d) : Integrable fun y => ψ y :=
  ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport

/-- `u_ψ(x) = −(log|·| ∗ ψ)(x) + (g(x) + κ_d) ∫ψ + ∫ g ψ`. -/
theorem kernelPot_eq (hd : 2 ≤ d) (ψ : TestRd d) (x : Rd d) :
    kernelPot ψ x = markovLogPot ψ x + (sphLog d x + GMCTilings.kappaSphere d) * (∫ y, ψ y) +
      ∫ y, sphLog d y * ψ y := by
  have hd1 : 1 ≤ d := by omega
  have h1 : Integrable fun y => -Real.log ‖x - y‖ * ψ y := GMCTilings.integrable_mul_log hd1 ψ x
  have h2 : Integrable fun y => (sphLog d x + GMCTilings.kappaSphere d) * ψ y := (integrable_test ψ).const_mul _
  have h3 := integrable_sphLog_mul hd ψ
  have e : (fun y => lgfKernel d x y * ψ y) =
      fun y => (-Real.log ‖x - y‖ * ψ y + (sphLog d x + GMCTilings.kappaSphere d) * ψ y) + sphLog d y * ψ y := by
    funext y
    simp only [lgfKernel]
    ring
  have h12 : Integrable fun y => -Real.log ‖x - y‖ * ψ y + (sphLog d x + GMCTilings.kappaSphere d) * ψ y :=
    h1.add h2
  rw [kernelPot, e, integral_add h12 h3, integral_add h1 h2, integral_const_mul]
  rfl

/-- `u_ψ` is continuous (Lemma L1.10c (ii)). -/
theorem continuous_kernelPot (hd : 2 ≤ d) (ψ : TestRd d) : Continuous (kernelPot ψ) := by
  have hd1 : 1 ≤ d := by omega
  have : kernelPot ψ = fun x => markovLogPot ψ x + (sphLog d x + GMCTilings.kappaSphere d) * (∫ y, ψ y) +
      ∫ y, sphLog d y * ψ y := funext (kernelPot_eq hd ψ)
  rw [this]
  have hm := GMCTilings.continuous_markovLogPot hd1 ψ
  have hg := continuous_sphLog hd
  fun_prop

/-- **`covBil = ∬ K φ ψ`** (L1-notes "Covariance of the normalized field"; prototype `covBil_eq_kernelBil`). -/
theorem covBil_eq_kernelBil' (hd : 2 ≤ d) (φ ψ : TestRd d) : Copy.covBil φ ψ = kernelBil φ ψ := by
  have hd1 : 1 ≤ d := by omega
  rw [Copy.covBil_eq]
  have hA : ∀ χ : TestRd d, GMCTilings.sphA χ = -∫ v, χ v * sphLog d v := by
    intro χ
    rw [GMCTilings.sphA_eq_integral hd, ← integral_neg]
    congr 1
    funext v
    rw [sphLog_eq_neg_sphPot]
    ring
  have hm := GMCTilings.continuous_markovLogPot hd1 ψ
  have i1 : Integrable fun x => φ x * markovLogPot ψ x :=
    (φ.continuous.mul hm).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_right
  have i2 : Integrable fun x => φ x * ((sphLog d x + GMCTilings.kappaSphere d) * (∫ y, ψ y)) :=
    (φ.continuous.mul (((continuous_sphLog hd).add continuous_const).mul continuous_const)).integrable_of_hasCompactSupport
      φ.hasCompactSupport.mul_right
  have i3 : Integrable fun x => φ x * ∫ y, sphLog d y * ψ y := (integrable_test φ).mul_const _
  have e : (fun x => φ x * kernelPot ψ x) = fun x => (φ x * markovLogPot ψ x +
      φ x * ((sphLog d x + GMCTilings.kappaSphere d) * (∫ y, ψ y))) + φ x * ∫ y, sphLog d y * ψ y := by
    funext x
    rw [kernelPot_eq hd]
    ring
  have e2 : ∫ x, φ x * ((sphLog d x + GMCTilings.kappaSphere d) * (∫ y, ψ y)) =
      (∫ y, ψ y) * (∫ x, φ x * sphLog d x) + (∫ y, ψ y) * (∫ x, φ x) * GMCTilings.kappaSphere d := by
    have e3 : (fun x => φ x * ((sphLog d x + GMCTilings.kappaSphere d) * (∫ y, ψ y))) =
        fun x => (∫ y, ψ y) * (φ x * sphLog d x) + ((∫ y, ψ y) * GMCTilings.kappaSphere d) * φ x := by
      funext x
      ring
    rw [e3, integral_add ((integrable_mul_sphLog hd φ).const_mul _) ((integrable_test φ).const_mul _),
      integral_const_mul, integral_const_mul]
    ring
  have e4 : ∫ y, sphLog d y * ψ y = ∫ y, ψ y * sphLog d y := by
    congr 1
    funext y
    ring
  have i12 : Integrable fun x => φ x * markovLogPot ψ x +
      φ x * ((sphLog d x + GMCTilings.kappaSphere d) * (∫ y, ψ y)) := i1.add i2
  rw [kernelBil, e, integral_add i12 i3, integral_add i1 i2, ← GMCTilings.logCovRd_eq_integral_mul_pot, e2,
    integral_mul_const, GMCTilings.covBil, hA, hA, e4]
  ring

/-! ### `covBil` as the covariance of the canonical normalized LGF -/

theorem isCovField_normLGFLaw (hd : 2 ≤ d) : GMCTilings.IsCovField (id : DistRd d → DistRd d) (normLGFLaw d) :=
  GMCTilings.IsNormalizedLGF.isCovField hd (normLGFLaw_spec d hd).2.1

theorem isProbabilityMeasure_normLGFLaw' (hd : 2 ≤ d) : IsProbabilityMeasure (normLGFLaw d) :=
  (normLGFLaw_spec d hd).1

theorem memLp_eval_normLGFLaw (hd : 2 ≤ d) (φ : TestRd d) :
    MemLp (fun g : DistRd d => g φ) 2 (normLGFLaw d) :=
  ((isCovField_normLGFLaw hd).gaussian.hasGaussianLaw_eval φ).memLp_two

/-- `B(φ, ψ) = Cov(g(φ), g(ψ))` under the law of the normalized LGF. -/
theorem covBil_eq_covariance (hd : 2 ≤ d) (φ ψ : TestRd d) :
    Copy.covBil φ ψ = cov[fun g : DistRd d => g φ, fun g => g ψ; normLGFLaw d] :=
  ((isCovField_normLGFLaw hd).cov φ ψ).symm

theorem covBil_comm (hd : 2 ≤ d) (φ ψ : TestRd d) : Copy.covBil φ ψ = Copy.covBil ψ φ := by
  rw [covBil_eq_covariance hd, covBil_eq_covariance hd, covariance_comm]

theorem covBil_add_left (hd : 2 ≤ d) (φ φ' ψ : TestRd d) :
    Copy.covBil (φ + φ') ψ = Copy.covBil φ ψ + Copy.covBil φ' ψ := by
  have := isProbabilityMeasure_normLGFLaw' hd
  simp only [covBil_eq_covariance hd, map_add]
  exact covariance_add_left (memLp_eval_normLGFLaw hd φ) (memLp_eval_normLGFLaw hd φ') (memLp_eval_normLGFLaw hd ψ)

theorem covBil_smul_left (hd : 2 ≤ d) (c : ℝ) (φ ψ : TestRd d) :
    Copy.covBil (c • φ) ψ = c * Copy.covBil φ ψ := by
  simp only [covBil_eq_covariance hd, map_smul, smul_eq_mul]
  exact covariance_const_mul_left c

theorem covBil_self_nonneg (hd : 2 ≤ d) (φ : TestRd d) : 0 ≤ Copy.covBil φ φ := by
  rw [covBil_eq_covariance hd, covariance_self (memLp_eval_normLGFLaw hd φ).aemeasurable]
  exact variance_nonneg _ _

/-- `B` as a bilinear map (Definition L1.10b). -/
noncomputable def covBilLin (hd : 2 ≤ d) : TestRd d →ₗ[ℝ] TestRd d →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ Copy.covBil (covBil_add_left hd) (covBil_smul_left hd)
    (fun φ ψ ψ' => by rw [covBil_comm hd, covBil_add_left hd, covBil_comm hd ψ, covBil_comm hd ψ'])
    (fun c φ ψ => by rw [covBil_comm hd, covBil_smul_left hd, covBil_comm hd, smul_eq_mul])

@[simp] theorem covBilLin_apply (hd : 2 ≤ d) (φ ψ : TestRd d) : covBilLin hd φ ψ = Copy.covBil φ ψ := rfl

/-! ### The sup-norm bound (proof of Lemma L1.10c (M3)) -/

/-- On `B(0,R)²`, `|K(x,v)| ≤ |log(|x−v|/R)| + c₀` (with GMCTilings' dominating function `logDom`). -/
theorem abs_lgfKernel_le (hd : 2 ≤ d) {R : ℝ} (hR : 0 < R) {x v : Rd d} (hx : ‖x‖ < R) (hv : ‖v‖ < R) :
    |lgfKernel d x v| ≤ GMCTilings.logDom d (R⁻¹ • (x - v)) +
      (|Real.log R| + 2 * (2 ^ d + Real.log (R + 1)) + |GMCTilings.kappaSphere d|) := by
  have hdom : |Real.log (‖x - v‖ / R)| = GMCTilings.logDom d (R⁻¹ • (x - v)) :=
    GMCTilings.abs_log_scaled_eq (y := 0) hR (by rw [sub_zero]; linarith) (by rwa [mem_ball_zero_iff])
  have hlog : |Real.log ‖x - v‖| ≤ |Real.log (‖x - v‖ / R)| + |Real.log R| := by
    rcases eq_or_ne ‖x - v‖ 0 with h0 | h0
    · rw [h0, Real.log_zero, abs_zero]
      positivity
    · rw [Real.log_div h0 hR.ne']
      have := abs_sub_abs_le_abs_sub (Real.log ‖x - v‖) (Real.log R)
      have := abs_sub (Real.log ‖x - v‖) (Real.log R)
      linarith [abs_add_le (Real.log ‖x - v‖ - Real.log R) (Real.log R), (by ring :
        Real.log ‖x - v‖ - Real.log R + Real.log R = Real.log ‖x - v‖)]
  have hP : ∀ w : Rd d, ‖w‖ < R → |sphPot d w| ≤ 2 ^ d + Real.log (R + 1) := fun w hw =>
    (abs_sphPot_le hd w).trans (by gcongr)
  have h1 := abs_le.1 hlog
  have hx' := abs_le.1 (hP x hx)
  have hv' := abs_le.1 (hP v hv)
  have hk := abs_le.1 (le_refl |GMCTilings.kappaSphere d|)
  have hl := abs_le.1 (le_refl |Real.log ‖x - v‖|)
  rw [lgfKernel_eq, abs_le, ← hdom]
  have hlR := abs_nonneg (Real.log R)
  constructor <;> nlinarith [abs_le.1 hlog, abs_nonneg (Real.log (‖x - v‖ / R))]

/-- **Sup-norm bound**: for `f` supported in `B(0,R)` with `|f| ≤ A`, `|B(f,f)| ≤ C A²` (Lemma L1.10c, proof of (M3):
`B(f,f) ≤ ‖f‖²_∞ ∬_{B(0,R)²} |K|`). -/
theorem exists_abs_covBil_le (hd : 2 ≤ d) {R : ℝ} (hR : 0 < R) :
    ∃ C, ∀ (f : TestRd d) (A : ℝ), (∀ v, |f v| ≤ A) → (∀ v, R ≤ ‖v‖ → f v = 0) →
      |Copy.covBil f f| ≤ C * A ^ 2 := by
  have hd1 : 1 ≤ d := by omega
  set c₀ : ℝ := |Real.log R| + 2 * (2 ^ d + Real.log (R + 1)) + |GMCTilings.kappaSphere d| with hc₀
  set V : ℝ := volume.real (ball (0 : Rd d) R) with hV
  set C₁ : ℝ := R ^ d * GMCTilings.cNear d + c₀ * V with hC₁
  refine ⟨C₁ * V, fun f A hA hf => ?_⟩
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0)
  have hc0 : 0 ≤ c₀ := by
    have : 0 ≤ Real.log (R + 1) := Real.log_nonneg (by linarith)
    positivity
  have hball : ∀ v : Rd d, v ∉ ball (0 : Rd d) R → f v = 0 := fun v hv =>
    hf v (by rw [mem_ball_zero_iff, not_lt] at hv; exact hv)
  have hpot : ∀ x : Rd d, ‖x‖ < R → |kernelPot f x| ≤ A * C₁ := by
    intro x hx
    have hint : Integrable fun v => A * GMCTilings.logDom d (R⁻¹ • (x - v)) +
        (ball (0 : Rd d) R).indicator (fun _ => A * c₀) v :=
      ((GMCTilings.integrable_logDom_comp hd1 x hR).const_mul A).add
        ((integrableOn_const (C := A * c₀) measure_ball_lt_top.ne).integrable_indicator measurableSet_ball)
    calc |kernelPot f x| = |∫ v, lgfKernel d x v * f v| := rfl
      _ ≤ ∫ v, |lgfKernel d x v * f v| := abs_integral_le_integral_abs
      _ ≤ ∫ v, (A * GMCTilings.logDom d (R⁻¹ • (x - v)) + (ball (0 : Rd d) R).indicator (fun _ => A * c₀) v) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun v => abs_nonneg _) hint (ae_of_all _ fun v => ?_)
          dsimp only
          by_cases hv : v ∈ ball (0 : Rd d) R
          · rw [indicator_of_mem hv, abs_mul]
            have hk := abs_lgfKernel_le hd hR hx (by rwa [mem_ball_zero_iff] at hv)
            have hl := GMCTilings.logDom_nonneg (d := d) (R⁻¹ • (x - v))
            calc |lgfKernel d x v| * |f v| ≤ (GMCTilings.logDom d (R⁻¹ • (x - v)) + c₀) * A :=
                  mul_le_mul hk (hA v) (abs_nonneg _) (by positivity)
              _ = _ := by ring
          · rw [indicator_of_notMem hv, hball v hv, mul_zero, abs_zero, add_zero]
            exact mul_nonneg hA0 (GMCTilings.logDom_nonneg _)
      _ = A * C₁ := by
          rw [integral_add ((GMCTilings.integrable_logDom_comp hd1 x hR).const_mul A)
            ((integrableOn_const (C := A * c₀) measure_ball_lt_top.ne).integrable_indicator measurableSet_ball),
            integral_const_mul, GMCTilings.integral_logDom_comp x hR, integral_indicator_const _ measurableSet_ball,
            smul_eq_mul, hC₁]
          ring
  rw [covBil_eq_kernelBil' hd, kernelBil]
  have hint2 : Integrable fun x : Rd d => (ball (0 : Rd d) R).indicator (fun _ => A * (A * C₁)) x :=
    (integrableOn_const (C := A * (A * C₁)) measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
  calc |∫ x, f x * kernelPot f x| ≤ ∫ x, |f x * kernelPot f x| := abs_integral_le_integral_abs
    _ ≤ ∫ x, (ball (0 : Rd d) R).indicator (fun _ => A * (A * C₁)) x := by
        refine integral_mono_of_nonneg (ae_of_all _ fun v => abs_nonneg _) hint2 (ae_of_all _ fun x => ?_)
        dsimp only
        by_cases hx : x ∈ ball (0 : Rd d) R
        · rw [indicator_of_mem hx, abs_mul]
          exact mul_le_mul (hA x) (hpot x (by rwa [mem_ball_zero_iff] at hx)) (abs_nonneg _) hA0
        · rw [indicator_of_notMem hx, hball x hx, zero_mul, abs_zero]
    _ = C₁ * V * A ^ 2 := by
        rw [integral_indicator_const _ measurableSet_ball, smul_eq_mul, hV]
        ring

end LBMHigherDim
