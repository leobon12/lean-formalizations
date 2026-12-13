import HigherDimLQGMetric.LogEnergy.QuantCM

/-!
# A homogeneous quantitative Cameron–Martin bound (packet G2-P9e of `planning/PLAN-G.md`)

G (`source/transverse-geodesics-every-dimension-2026-10-26.pdf`), §9, (9.2) and (9.4) (pp. 28–29), bounds the
Cameron–Martin norm of the bending drift `g_{b,R}` by `C_d Q R^{3/2}`. In Lean the Cameron–Martin norm is the dual bound
`HigherDimLQGMetric.IsCMBounded F C` (`HDM/LogEnergy/Basic.lean:27`: `|∫ F φ| ≤ C · logNorm φ` on mean-zero tests; flaw
F9.5 of `blueprint/G2.md`). The upstream quantitative bound `HigherDimLQGMetric.exists_isCMBounded_quantLap`
(`HDM/LogEnergy/QuantCM.lean:210`) is *inhomogeneous* — it controls `IsCMBounded F (K √(‖F‖₂² + ‖Δ^m F‖₂²))` — and is
too weak for the anisotropic scaling of `g_{b,R}`. This file proves the *homogeneous* form

  `IsCMBounded F (K ‖F‖₂^{1-θ} ‖Δ^m F‖₂^θ)`,  `θ = d / (4m)`,  `d ≤ 4m`,

by Hölder interpolation on the Fourier side: with `a = |F̂|²`,
`|ζ|^d a = a^{1-θ} (|ζ|^{4m} a)^θ ≤ a^{1-θ} (|(Δ^m F)^|²)^θ` (since `|(Δ^m F)^| = (2π)^{2m}|ζ|^{2m}|F̂|` and `2π ≥ 1`),
then `∫ a^{1-θ} b^θ ≤ (∫ a)^{1-θ} (∫ b)^θ` (`ENNReal.lintegral_mul_norm_pow_le`) and Plancherel.

The Parseval and weighted Cauchy–Schwarz steps are private upstream (`QuantCM.lean`, `QuantLap.lean`); they are repeated
here verbatim (same proofs) as private lemmas.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open MeasureTheory FourierTransform
open HigherDimLFPP (Rd)
open HigherDimLQGMetric
open scoped SchwartzMap FourierTransform RealInnerProductSpace Laplacian
open scoped ENNReal

namespace SmallParameterAllDim.G

variable {d : ℕ}

/-! ### Private steps repeated from `HDM/LogEnergy/QuantCM.lean` and `QuantLap.lean` -/

/-- A Schwartz function has finite squared Fourier mass with any natural polynomial weight. -/
private theorem integrable_schwartz_weight_sq (f : 𝓢(Rd d, ℂ)) (n : ℕ) :
    Integrable (fun ζ : Rd d => ‖ζ‖ ^ n * ‖f ζ‖ ^ 2) := by
  have hf : Integrable (fun ζ : Rd d => ‖ζ‖ ^ n * ‖f ζ‖) :=
    f.integrable_pow_mul volume n
  let M : ℝ := SchwartzMap.seminorm ℂ 0 0 f
  have hM : ∀ ζ, ‖f ζ‖ ≤ M := SchwartzMap.norm_le_seminorm ℂ f
  apply Integrable.mono' (hf.const_mul M)
  · fun_prop
  · exact ae_of_all _ fun ζ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc
        ‖ζ‖ ^ n * ‖f ζ‖ ^ 2 = ‖f ζ‖ * (‖ζ‖ ^ n * ‖f ζ‖) := by ring
        _ ≤ M * (‖ζ‖ ^ n * ‖f ζ‖) :=
          mul_le_mul_of_nonneg_right (hM ζ) (by positivity)

/-- The positive homogeneous Sobolev energy of a compact smooth shift is finite. -/
private theorem integrable_compact_fourier_weight {F : Rd d → ℝ}
    (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (hc : HasCompactSupport F) :
    Integrable (fun ζ : Rd d => ‖ζ‖ ^ (d : ℝ) *
      ‖𝓕 (fun x : Rd d => (F x : ℂ)) ζ‖ ^ 2) := by
  have h := integrable_schwartz_weight_sq
    (𝓕 (compactComplexSchwartz hF hc)) d
  convert h using 1
  ext ζ
  rw [Real.rpow_natCast, SchwartzMap.fourier_coe]
  rfl

/-- Real pairings are the complex Fourier pairings supplied by Parseval. -/
private theorem integral_real_mul_eq_integral_fourier_inner {F : Rd d → ℝ}
    (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (hc : HasCompactSupport F)
    (φ : TestRd d) :
    ((∫ x, F x * φ x : ℝ) : ℂ) =
      ∫ ζ : Rd d, inner ℂ (𝓕 (fun x : Rd d => (F x : ℂ)) ζ)
        (𝓕 (fun x : Rd d => (φ x : ℂ)) ζ) := by
  let f := compactComplexSchwartz hF hc
  let g := testComplexSchwartz φ
  have hp := SchwartzMap.integral_inner_fourier_fourier f g
  have hr : ((∫ x, F x * φ x : ℝ) : ℂ) =
      ∫ x : Rd d, inner ℂ (f x) (g x) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change (↑(F x * φ x) : ℂ) = inner ℂ (↑(F x) : ℂ) (↑(φ x) : ℂ)
    simp [Complex.ofReal_mul, mul_comm]
  rw [hr, ← hp]
  refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
  rfl

/-- Parseval followed by the pointwise inner-product estimate. -/
private theorem abs_integral_mul_le_fourier_norm {F : Rd d → ℝ}
    (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (hc : HasCompactSupport F)
    (φ : TestRd d) :
    |∫ x, F x * φ x| ≤ ∫ ζ : Rd d,
      ‖𝓕 (fun x : Rd d => (F x : ℂ)) ζ‖ *
        ‖𝓕 (fun x : Rd d => (φ x : ℂ)) ζ‖ := by
  let f : 𝓢(Rd d, ℂ) := 𝓕 (compactComplexSchwartz hF hc)
  let g : 𝓢(Rd d, ℂ) := 𝓕 (testComplexSchwartz φ)
  have hf : MemLp f 2 volume := f.memLp 2 volume
  have hg : MemLp g 2 volume := g.memLp 2 volume
  have hinner : Integrable (fun ζ : Rd d => inner ℂ (f ζ) (g ζ)) := by
    have h := hf.star.integrable_mul hg
    convert h using 1
    ext ζ
    simp [mul_comm]
  have hprod : Integrable (fun ζ : Rd d => ‖f ζ‖ * ‖g ζ‖) :=
    hf.norm.integrable_mul hg.norm
  calc
    |∫ x, F x * φ x| = ‖((∫ x, F x * φ x : ℝ) : ℂ)‖ := by simp
    _ = ‖∫ ζ : Rd d, inner ℂ (f ζ) (g ζ)‖ := by
      rw [integral_real_mul_eq_integral_fourier_inner hF hc φ]
      rfl
    _ ≤ ∫ ζ : Rd d, ‖inner ℂ (f ζ) (g ζ)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ ζ : Rd d, ‖f ζ‖ * ‖g ζ‖ :=
      integral_mono hinner.norm hprod (fun ζ => norm_inner_le_norm _ _)
    _ = _ := by
      apply integral_congr_ae
      refine ae_of_all _ fun ζ => ?_
      simp only [f, g, SchwartzMap.fourier_coe]
      rfl

/-- Weighted Cauchy–Schwarz on the Fourier side. -/
private theorem fourier_norm_cauchy_schwarz (hd : 1 ≤ d) {F : Rd d → ℝ}
    (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (hc : HasCompactSupport F)
    (φ : TestRd0 d) :
    (∫ ζ : Rd d, ‖𝓕 (fun x : Rd d => (F x : ℂ)) ζ‖ *
      ‖𝓕 (fun x : Rd d => (φ.1 x : ℂ)) ζ‖) ≤
      Real.sqrt (∫ ζ : Rd d, ‖ζ‖ ^ (d : ℝ) *
        ‖𝓕 (fun x : Rd d => (F x : ℂ)) ζ‖ ^ 2) *
      Real.sqrt (∫ ζ : Rd d, ‖ζ‖ ^ (-(d : ℝ)) *
        ‖𝓕 (fun x : Rd d => (φ.1 x : ℂ)) ζ‖ ^ 2) := by
  haveI : NeZero d := ⟨Nat.ne_of_gt hd⟩
  let f : 𝓢(Rd d, ℂ) := 𝓕 (compactComplexSchwartz hF hc)
  let g : 𝓢(Rd d, ℂ) := 𝓕 (testComplexSchwartz φ.1)
  let a : Rd d → ℝ := fun ζ => Real.sqrt (‖ζ‖ ^ (d : ℝ)) * ‖f ζ‖
  let b : Rd d → ℝ := fun ζ => Real.sqrt (‖ζ‖ ^ (-(d : ℝ))) * ‖g ζ‖
  have ha2 : Integrable (fun ζ : Rd d => a ζ ^ 2) := by
    convert integrable_compact_fourier_weight hF hc using 1
    ext ζ
    simp only [a, mul_pow, Real.sq_sqrt (Real.rpow_nonneg (norm_nonneg _) _),
      f, SchwartzMap.fourier_coe]
    rfl
  have hb2 : Integrable (fun ζ : Rd d => b ζ ^ 2) := by
    convert integrable_test_fourier_weight hd φ using 1
    ext ζ
    simp only [b, mul_pow, Real.sq_sqrt (Real.rpow_nonneg (norm_nonneg _) _),
      g, SchwartzMap.fourier_coe]
    rfl
  have hameas : Measurable a := by
    dsimp [a]
    simp_rw [Real.rpow_natCast]
    fun_prop
  have hbmeas : Measurable b := by
    dsimp [b]
    simp_rw [Real.rpow_neg (norm_nonneg _), Real.rpow_natCast]
    fun_prop
  have ha : MemLp a 2 volume :=
    (memLp_two_iff_integrable_sq hameas.aestronglyMeasurable).2 ha2
  have hb : MemLp b 2 volume :=
    (memLp_two_iff_integrable_sq hbmeas.aestronglyMeasurable).2 hb2
  have heq : (fun ζ : Rd d => ‖f ζ‖ * ‖g ζ‖) =ᵐ[volume]
      (fun ζ => a ζ * b ζ) := by
    filter_upwards [Measure.ae_ne volume (0 : Rd d)] with ζ hζ
    have hr : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ
    have hp : ‖ζ‖ ^ (d : ℝ) * ‖ζ‖ ^ (-(d : ℝ)) = 1 := by
      rw [← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero]
    have hs : Real.sqrt (‖ζ‖ ^ (d : ℝ)) *
        Real.sqrt (‖ζ‖ ^ (-(d : ℝ))) = 1 := by
      rw [← Real.sqrt_mul (Real.rpow_nonneg hr.le _), hp, Real.sqrt_one]
    dsimp [a, b]
    calc
      ‖f ζ‖ * ‖g ζ‖ = (Real.sqrt (‖ζ‖ ^ (d : ℝ)) *
          Real.sqrt (‖ζ‖ ^ (-(d : ℝ)))) * (‖f ζ‖ * ‖g ζ‖) := by rw [hs, one_mul]
      _ = _ := by ring
  have hholder : (2 : ℝ).HolderConjugate 2 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  calc
    (∫ ζ : Rd d, ‖𝓕 (fun x : Rd d => (F x : ℂ)) ζ‖ *
      ‖𝓕 (fun x : Rd d => (φ.1 x : ℂ)) ζ‖) = ∫ ζ : Rd d, a ζ * b ζ := by
      rw [← integral_congr_ae heq]
      rfl
    _ ≤ (∫ ζ : Rd d, a ζ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
        (∫ ζ : Rd d, b ζ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
      integral_mul_le_Lp_mul_Lq_of_nonneg hholder
        (ae_of_all _ fun ζ => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
        (ae_of_all _ fun ζ => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
        (by simpa using ha) (by simpa using hb)
    _ = _ := by
      simp only [Real.rpow_natCast]
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
      congr 1
      · congr 1
        apply integral_congr_ae
        exact ae_of_all _ fun ζ => by
          change (Real.sqrt (‖ζ‖ ^ (d : ℝ)) *
            ‖𝓕 (compactComplexSchwartz hF hc) ζ‖) ^ 2 =
            ‖ζ‖ ^ d * ‖𝓕 (fun x : Rd d => (F x : ℂ)) ζ‖ ^ 2
          simp [mul_pow, SchwartzMap.fourier_coe, Real.rpow_natCast]
          left
          rfl
      · congr 1
        apply integral_congr_ae
        exact ae_of_all _ fun ζ => by
          change (Real.sqrt (‖ζ‖ ^ (-(d : ℝ))) *
            ‖𝓕 (testComplexSchwartz φ.1) ζ‖) ^ 2 =
            ‖ζ‖ ^ (-(d : ℝ)) *
              ‖𝓕 (fun x : Rd d => (φ.1 x : ℂ)) ζ‖ ^ 2
          simp [mul_pow, SchwartzMap.fourier_coe]
          left
          rfl

private theorem fourier_laplacian (f : 𝓢(Rd d, ℂ)) (ζ : Rd d) :
    𝓕 (Δ f) ζ = -((2 * Real.pi) ^ 2 * ‖ζ‖ ^ 2 : ℝ) • 𝓕 f ζ := by
  rw [SchwartzMap.laplacian_eq_fourierMultiplierCLM]
  rw [SchwartzMap.fourierMultiplierCLM_apply, fourier_smul, fourier_fourierInv_eq]
  have hg : (fun x : Rd d => ‖x‖ ^ 2).HasTemperateGrowth := by fun_prop
  change (-(2 * Real.pi) ^ 2 : ℝ) •
    ((SchwartzMap.smulLeftCLM ℂ (fun x : Rd d => ‖x‖ ^ 2)) (𝓕 f) ζ) =
    -((2 * Real.pi) ^ 2 * ‖ζ‖ ^ 2 : ℝ) • 𝓕 f ζ
  rw [SchwartzMap.smulLeftCLM_apply_apply hg]
  simp [mul_smul]


private theorem fourier_iterLap (m : ℕ) (f : 𝓢(Rd d, ℂ)) (ζ : Rd d) :
    𝓕 (iterLap m f) ζ =
      (-(2 * Real.pi) ^ 2 * ‖ζ‖ ^ 2 : ℝ) ^ m • 𝓕 f ζ := by
  induction m with
  | zero => simp [iterLap]
  | succ m ih =>
    let a : ℝ := -(2 * Real.pi) ^ 2 * ‖ζ‖ ^ 2
    change 𝓕 (Δ (iterLap m f)) ζ = a ^ (m + 1) • 𝓕 f ζ
    rw [fourier_laplacian, ih]
    have ha : -((2 * Real.pi) ^ 2 * ‖ζ‖ ^ 2) =
        (-(2 * Real.pi) ^ 2 * ‖ζ‖ ^ 2 : ℝ) := by ring
    rw [ha]
    change a • (a ^ m • 𝓕 f ζ) = a ^ (m + 1) • 𝓕 f ζ
    rw [smul_smul, pow_succ']


/-! ### Hölder interpolation on the Fourier side -/

private theorem rpow_mul_rpow_nonneg {x y θ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ x ^ (1 - θ) * y ^ θ :=
  mul_nonneg (Real.rpow_nonneg hx _) (Real.rpow_nonneg hy _)

/-- The interpolated integrand of two nonnegative integrable functions is integrable
(weighted AM–GM). -/
theorem integrable_rpow_mul_rpow {a b : Rd d → ℝ} (ha0 : ∀ ζ, 0 ≤ a ζ) (hb0 : ∀ ζ, 0 ≤ b ζ)
    (ha : Integrable a) (hb : Integrable b) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    Integrable (fun ζ => a ζ ^ (1 - θ) * b ζ ^ θ) := by
  have hmeas : AEStronglyMeasurable (fun ζ => a ζ ^ (1 - θ) * b ζ ^ θ) volume :=
    ((ha.aestronglyMeasurable.aemeasurable.pow_const _).mul
      (hb.aestronglyMeasurable.aemeasurable.pow_const _)).aestronglyMeasurable
  refine Integrable.mono' ((ha.const_mul (1 - θ)).add (hb.const_mul θ)) hmeas
    (ae_of_all _ fun ζ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (rpow_mul_rpow_nonneg (ha0 ζ) (hb0 ζ))]
  exact Real.geom_mean_le_arith_mean2_weighted (by linarith) hθ0 (ha0 ζ) (hb0 ζ) (by ring)

/-- Two-function Hölder interpolation: `∫ a^{1-θ} b^θ ≤ (∫ a)^{1-θ} (∫ b)^θ` for nonnegative
integrable `a, b` and `0 ≤ θ ≤ 1`. -/
theorem integral_rpow_mul_rpow_le {a b : Rd d → ℝ} (ha0 : ∀ ζ, 0 ≤ a ζ) (hb0 : ∀ ζ, 0 ≤ b ζ)
    (ha : Integrable a) (hb : Integrable b) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (∫ ζ, a ζ ^ (1 - θ) * b ζ ^ θ) ≤ (∫ ζ, a ζ) ^ (1 - θ) * (∫ ζ, b ζ) ^ θ := by
  have hint := integrable_rpow_mul_rpow ha0 hb0 ha hb hθ0 hθ1
  have hIa : 0 ≤ ∫ ζ, a ζ := integral_nonneg ha0
  have hIb : 0 ≤ ∫ ζ, b ζ := integral_nonneg hb0
  have hθ1' : 0 ≤ 1 - θ := by linarith
  rw [← ENNReal.ofReal_le_ofReal_iff (rpow_mul_rpow_nonneg hIa hIb),
    ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun ζ => rpow_mul_rpow_nonneg (ha0 ζ) (hb0 ζ))]
  have hpt : ∀ ζ, ENNReal.ofReal (a ζ ^ (1 - θ) * b ζ ^ θ) =
      ENNReal.ofReal (a ζ) ^ (1 - θ) * ENNReal.ofReal (b ζ) ^ θ := by
    intro ζ
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (ha0 ζ) _),
      ENNReal.ofReal_rpow_of_nonneg (ha0 ζ) hθ1',
      ENNReal.ofReal_rpow_of_nonneg (hb0 ζ) hθ0]
  simp_rw [hpt]
  calc
    _ ≤ (∫⁻ ζ, ENNReal.ofReal (a ζ)) ^ (1 - θ) * (∫⁻ ζ, ENNReal.ofReal (b ζ)) ^ θ :=
      ENNReal.lintegral_mul_norm_pow_le ha.aestronglyMeasurable.aemeasurable.ennreal_ofReal
        hb.aestronglyMeasurable.aemeasurable.ennreal_ofReal hθ1' hθ0 (by ring)
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal ha (ae_of_all _ ha0),
        ← ofReal_integral_eq_lintegral_ofReal hb (ae_of_all _ hb0),
        ENNReal.ofReal_mul (Real.rpow_nonneg hIa _),
        ENNReal.ofReal_rpow_of_nonneg hIa hθ1', ENNReal.ofReal_rpow_of_nonneg hIb hθ0]

/-- Pointwise: `|ζ|^d |f̂|² ≤ (|f̂|²)^{1-θ} (|(Δ^m f)^|²)^θ` when `4mθ = d`, `θ > 0`. -/
private theorem fourier_weight_le_interp (f : 𝓢(Rd d, ℂ)) (m : ℕ) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ : (4 * m : ℝ) * θ = d) (ζ : Rd d) :
    ‖ζ‖ ^ (d : ℝ) * ‖𝓕 f ζ‖ ^ 2 ≤
      (‖𝓕 f ζ‖ ^ 2) ^ (1 - θ) * (‖𝓕 (iterLap m f) ζ‖ ^ 2) ^ θ := by
  have ha : 0 ≤ ‖𝓕 f ζ‖ ^ 2 := sq_nonneg _
  have ht : 0 ≤ ‖ζ‖ := norm_nonneg _
  have hn : ‖𝓕 (iterLap m f) ζ‖ ^ 2 =
      ((2 * Real.pi) ^ 2) ^ (2 * m) * (‖ζ‖ ^ (4 * m) * ‖𝓕 f ζ‖ ^ 2) := by
    rw [fourier_iterLap, norm_smul, Real.norm_eq_abs]
    have hcoeff : |(-(2 * Real.pi) ^ 2 * ‖ζ‖ ^ 2) ^ m| =
        ((2 * Real.pi) ^ 2 * ‖ζ‖ ^ 2) ^ m := by
      rw [abs_pow, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _),
        abs_of_nonneg (sq_nonneg _)]
    rw [hcoeff, mul_pow, mul_pow]
    ring
  have hπ : 1 ≤ (2 * Real.pi) ^ 2 := by
    nlinarith [Real.one_le_pi_div_two, Real.pi_pos]
  have hA : 1 ≤ ((2 * Real.pi) ^ 2) ^ (2 * m) := one_le_pow₀ hπ
  have hle : ‖ζ‖ ^ (4 * m) * ‖𝓕 f ζ‖ ^ 2 ≤ ‖𝓕 (iterLap m f) ζ‖ ^ 2 := by
    rw [hn]
    have hpos : 0 ≤ ‖ζ‖ ^ (4 * m) * ‖𝓕 f ζ‖ ^ 2 := by positivity
    nlinarith
  have hpow : (‖ζ‖ ^ (4 * m) * ‖𝓕 f ζ‖ ^ 2) ^ θ = ‖ζ‖ ^ (d : ℝ) * (‖𝓕 f ζ‖ ^ 2) ^ θ := by
    rw [Real.mul_rpow (by positivity) ha, ← Real.rpow_natCast, ← Real.rpow_mul ht]
    push_cast
    rw [hθ]
  have hsplit : (‖𝓕 f ζ‖ ^ 2) ^ (1 - θ) * (‖𝓕 f ζ‖ ^ 2) ^ θ = ‖𝓕 f ζ‖ ^ 2 := by
    rw [← Real.rpow_add' ha (by rw [sub_add_cancel]; exact one_ne_zero), sub_add_cancel,
      Real.rpow_one]
  calc
    ‖ζ‖ ^ (d : ℝ) * ‖𝓕 f ζ‖ ^ 2 =
        (‖𝓕 f ζ‖ ^ 2) ^ (1 - θ) * (‖ζ‖ ^ (4 * m) * ‖𝓕 f ζ‖ ^ 2) ^ θ := by
      rw [hpow]
      linear_combination (‖ζ‖ ^ (d : ℝ)) * hsplit.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hle hθ0.le)
      (Real.rpow_nonneg ha _)

/-- **Homogeneous Fourier energy bound.** For `1 ≤ d ≤ 4m` and `θ = d/(4m)`,
`∫ |ζ|^d |f̂|² ≤ ‖f‖₂^{2(1-θ)} ‖Δ^m f‖₂^{2θ}`. -/
theorem fourier_energy_le_interp (hd : 1 ≤ d) (f : 𝓢(Rd d, ℂ)) (m : ℕ) (hdm : d ≤ 4 * m) :
    (∫ ζ : Rd d, ‖ζ‖ ^ (d : ℝ) * ‖𝓕 f ζ‖ ^ 2) ≤
      (∫ x : Rd d, ‖f x‖ ^ 2) ^ (1 - (d : ℝ) / (4 * m)) *
        (∫ x : Rd d, ‖iterLap m f x‖ ^ 2) ^ ((d : ℝ) / (4 * m)) := by
  have hm0 : (0 : ℝ) < m := by
    have : 0 < m := by omega
    exact_mod_cast this
  have hm : (0 : ℝ) < 4 * m := by positivity
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set θ : ℝ := (d : ℝ) / (4 * m) with hθdef
  have hθ0 : 0 < θ := div_pos hd0 hm
  have hθ1 : θ ≤ 1 := (div_le_one hm).2 (by exact_mod_cast hdm)
  have hθ : (4 * m : ℝ) * θ = d := by
    rw [hθdef]
    field_simp [hm0.ne']
  have hf : Integrable (fun ζ : Rd d => ‖𝓕 f ζ‖ ^ 2) :=
    ((𝓕 f).memLp 2 volume).integrable_norm_pow (by norm_num)
  have hl : Integrable (fun ζ : Rd d => ‖𝓕 (iterLap m f) ζ‖ ^ 2) :=
    ((𝓕 (iterLap m f)).memLp 2 volume).integrable_norm_pow (by norm_num)
  have hInt := integrable_rpow_mul_rpow (fun ζ => sq_nonneg ‖𝓕 f ζ‖)
    (fun ζ => sq_nonneg ‖𝓕 (iterLap m f) ζ‖) hf hl hθ0.le hθ1
  have hI := integral_rpow_mul_rpow_le (fun ζ => sq_nonneg ‖𝓕 f ζ‖)
    (fun ζ => sq_nonneg ‖𝓕 (iterLap m f) ζ‖) hf hl hθ0.le hθ1
  calc
    _ ≤ ∫ ζ : Rd d, (‖𝓕 f ζ‖ ^ 2) ^ (1 - θ) * (‖𝓕 (iterLap m f) ζ‖ ^ 2) ^ θ :=
      integral_mono_of_nonneg (ae_of_all _ fun ζ => by positivity) hInt
        (ae_of_all _ (fourier_weight_le_interp f m hθ0 hθ))
    _ ≤ _ := hI
    _ = _ := by
      rw [SchwartzMap.integral_norm_sq_fourier f,
        SchwartzMap.integral_norm_sq_fourier (iterLap m f)]

private theorem sqrt_rpow_eq {x p : ℝ} (hx : 0 ≤ x) : Real.sqrt (x ^ p) = Real.sqrt x ^ p := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx, ← Real.rpow_mul hx, mul_comm]

/-! ### The homogeneous Cameron–Martin bound -/

/-- **G2-P9e, uniform form.** One constant `K > 0` (depending only on `d`) such that for every
`m` with `d ≤ 4m`, `θ = d/(4m)`, and every compact smooth `F`,
`IsCMBounded F (K ‖F‖₂^{1-θ} ‖Δ^m F‖₂^θ)`. -/
theorem isCMBounded_homogeneous_uniform (hd : 1 ≤ d) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (m : ℕ), d ≤ 4 * m →
      ∀ {F : Rd d → ℝ}
        (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F)
        (hc : HasCompactSupport F),
        IsCMBounded F (K * Real.sqrt (∫ x : Rd d, F x ^ 2) ^ (1 - (d : ℝ) / (4 * m)) *
          Real.sqrt (∫ x : Rd d, ‖iterLap m (compactComplexSchwartz hF hc) x‖ ^ 2) ^
            ((d : ℝ) / (4 * m))) := by
  obtain ⟨κd, hκd, hFL⟩ := logCovRd_eq_fourier hd
  let K : ℝ := (Real.sqrt κd)⁻¹
  have hκs : 0 < Real.sqrt κd := Real.sqrt_pos.2 hκd
  refine ⟨K, inv_pos.mpr hκs, ?_⟩
  intro m hdm F hF hc φ
  set θ : ℝ := (d : ℝ) / (4 * m) with hθdef
  let f : 𝓢(Rd d, ℂ) := compactComplexSchwartz hF hc
  let A : ℝ := ∫ ζ : Rd d, ‖ζ‖ ^ (d : ℝ) *
    ‖𝓕 (fun x : Rd d => (F x : ℂ)) ζ‖ ^ 2
  let a : ℝ := ∫ x : Rd d, F x ^ 2
  let b : ℝ := ∫ x : Rd d, ‖iterLap m f x‖ ^ 2
  let B : ℝ := ∫ ζ : Rd d, ‖ζ‖ ^ (-(d : ℝ)) *
    ‖𝓕 (fun x : Rd d => (φ.1 x : ℂ)) ζ‖ ^ 2
  have ha0 : 0 ≤ a := integral_nonneg fun x => sq_nonneg _
  have hb0 : 0 ≤ b := integral_nonneg fun x => sq_nonneg _
  have hAW : A ≤ a ^ (1 - θ) * b ^ θ := by
    have h := fourier_energy_le_interp hd f m hdm
    have hA : A = ∫ ζ : Rd d, ‖ζ‖ ^ (d : ℝ) * ‖𝓕 f ζ‖ ^ 2 := by
      refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
      simp only [f, SchwartzMap.fourier_coe]
      rfl
    have hfa : (∫ x : Rd d, ‖f x‖ ^ 2) = a := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [f, compactComplexSchwartz_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hA]
    rw [hfa] at h
    exact h
  have hA0 : 0 ≤ A := integral_nonneg fun ζ =>
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _)
  have hC : Real.sqrt A / Real.sqrt κd ≤ K * Real.sqrt (a ^ (1 - θ) * b ^ θ) := by
    have hs := Real.sqrt_le_sqrt hAW
    dsimp [K]
    rw [div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hκs.le)
  calc
    |∫ x, F x * φ.1 x| ≤ ∫ ζ : Rd d,
        ‖𝓕 (fun x : Rd d => (F x : ℂ)) ζ‖ *
          ‖𝓕 (fun x : Rd d => (φ.1 x : ℂ)) ζ‖ :=
      abs_integral_mul_le_fourier_norm hF hc φ.1
    _ ≤ Real.sqrt A * Real.sqrt B := fourier_norm_cauchy_schwarz hd hF hc φ
    _ = (Real.sqrt A / Real.sqrt κd) * logNorm φ.1 := by
      rw [logNorm, hFL φ, Real.sqrt_mul hκd.le]
      dsimp [A, B]
      field_simp
    _ ≤ (K * Real.sqrt (a ^ (1 - θ) * b ^ θ)) * logNorm φ.1 :=
      mul_le_mul_of_nonneg_right hC (logNorm_nonneg _)
    _ = _ := by
      rw [Real.sqrt_mul (Real.rpow_nonneg ha0 _), sqrt_rpow_eq ha0, sqrt_rpow_eq hb0]
      ring

/-- **G2-P9e** (`isCMBounded_homogeneous`, `blueprint/G2.md` §9.1(c)): for `1 ≤ d ≤ 4m` and
`θ = d/(4m)` there is `K > 0` with `IsCMBounded F (K ‖F‖₂^{1-θ} ‖Δ^m F‖₂^θ)` for every compact
smooth `F`; here `‖F‖₂ = √(∫ F²)` and `‖Δ^m F‖₂` is the `L²` norm of the `m`-fold Laplacian of `F`
viewed as a complex Schwartz function (`HigherDimLQGMetric.iterLap`,
`HigherDimLQGMetric.compactComplexSchwartz`), exactly as in the inhomogeneous upstream
`HigherDimLQGMetric.exists_isCMBounded_quantLap`. -/
theorem isCMBounded_homogeneous (hd : 1 ≤ d) (m : ℕ) (hdm : d ≤ 4 * m) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {F : Rd d → ℝ}
        (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F)
        (hc : HasCompactSupport F),
        IsCMBounded F (K * Real.sqrt (∫ x : Rd d, F x ^ 2) ^ (1 - (d : ℝ) / (4 * m)) *
          Real.sqrt (∫ x : Rd d, ‖iterLap m (compactComplexSchwartz hF hc) x‖ ^ 2) ^
            ((d : ℝ) / (4 * m))) := by
  obtain ⟨K, hK, h⟩ := isCMBounded_homogeneous_uniform hd
  exact ⟨K, hK, fun hF hc => h m hdm hF hc⟩

end SmallParameterAllDim.G
