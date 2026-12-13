import LFPPSmallDisorder.Profile.Mixture
import LFPPSmallDisorder.Defs.Periodic
import LFPPSmallDisorder.Defs.Action
import LFPPSmallDisorder.Defs.Nodal
import LQGDimension.Blueprint.Gaussian
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# U2 (part 2) — Positive semidefiniteness of compact-mixture covariances

Packet P-LS-U2 of `planning/PACKETS-LS.md`.  Nodes: `ext:gaussian-mixture-psd` and `L2:S1-PSD`.

* `U2.integral_cos_inner_stdGaussian`: `∫ cos ⟪ξ, w⟫ γ(dξ) = e^{-|w|²/2}` (real part of Mathlib's
  `charFun_stdGaussian`).
* `U2.sum_mul_exp_neg_mul_sq_norm_sub_nonneg`: the Gaussian kernel `e^{-r|x-y|²}` (`r ≥ 0`) is PSD
  on every finite family of points of a finite-dimensional real inner product space (Bochner:
  `cos(a - b) = cos a cos b + sin a sin b`, so the quadratic form is `∫ (Σ cᵢ cos aᵢ)² + (Σ cᵢ sin aᵢ)²`).
* `IsCompactMixture.sum_mul_sq_norm_sub_nonneg`: for a compact mixture `B` and `c₀ ≥ 0`,
  `B(c₀|x-y|²) = ∫ e^{-c₀ l |x-y|²} ν(dl)` is PSD (mixture of Gaussian kernels, `l ≥ 0` ν-a.e.).
* Headlines `P_U2_perCov_psd`, `P_U2_pathCov_psd`; exports `nodalCov_psdOn`, the general
  `pathCov_psdOn_of_continuousOn` (families indexed by any type, e.g. `DyPath` subtypes) and
  `IsCompactMixture.psdOn_sum` (nonnegative combinations of `B(|x_k a − x_k b|²/d)`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace Matrix

namespace LFPPSmallDisorder

open HigherDimLFPP (Rd)
open LQGDimension (PSDOn)

namespace U2

/-- The quadratic-form criterion for `PSDOn`. -/
theorem psdOn_of_quadForm {ι : Type*} (F : Finset ι) (C : ι → ι → ℝ)
    (hsymm : ∀ i ∈ F, ∀ j ∈ F, C i j = C j i)
    (hq : ∀ c : F → ℝ, 0 ≤ ∑ i : F, ∑ j : F, c i * c j * C i j) : PSDOn F C := by
  rw [LQGDimension.PSDOn, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.IsHermitian.ext fun i j => ?_, fun c => ?_⟩
  · simp only [Matrix.of_apply, star_trivial]
    exact hsymm _ j.2 _ i.2
  · have h : star c ⬝ᵥ ((Matrix.of fun i j : F => C i j) *ᵥ c)
        = ∑ i : F, ∑ j : F, c i * c j * C i j := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h]
    exact hq c

/-- `(a, b) ↦ cos (a - b)` is a PSD kernel on `ℝ`. -/
lemma sum_mul_cos_sub_nonneg {ι : Type*} [Fintype ι] (a c : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * Real.cos (a i - a j) := by
  have h : ∑ i, ∑ j, c i * c j * Real.cos (a i - a j) =
      (∑ i, c i * Real.cos (a i)) ^ 2 + (∑ i, c i * Real.sin (a i)) ^ 2 := by
    rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.cos_sub]
    ring
  rw [h]
  positivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `∫ cos ⟪ξ, w⟫ γ(dξ) = e^{-|w|²/2}` for the standard Gaussian `γ` of `E`. -/
theorem integral_cos_inner_stdGaussian [MeasurableSpace E] [BorelSpace E] (w : E) :
    ∫ x, Real.cos ⟪x, w⟫ ∂(ProbabilityTheory.stdGaussian E) = Real.exp (-‖w‖ ^ 2 / 2) := by
  have h := congrArg Complex.re (ProbabilityTheory.charFun_stdGaussian (E := E) w)
  rw [charFun_apply] at h
  have hc : Continuous fun x : E => Complex.exp (((⟪x, w⟫ : ℝ) : ℂ) * Complex.I) := by fun_prop
  have hint : Integrable (fun x : E => Complex.exp (((⟪x, w⟫ : ℝ) : ℂ) * Complex.I))
      (ProbabilityTheory.stdGaussian E) :=
    Integrable.of_bound hc.aestronglyMeasurable 1
      (ae_of_all _ fun x => by rw [Complex.norm_exp_ofReal_mul_I])
  rw [← RCLike.re_to_complex, ← integral_re hint] at h
  simp only [RCLike.re_to_complex, Complex.exp_ofReal_mul_I_re] at h
  rw [h, show (-(‖w‖ : ℂ) ^ 2 / 2) = ((-‖w‖ ^ 2 / 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.exp_ofReal_re]

/-- The Gaussian kernel `e^{-|x-y|²/2}` is PSD on every finite family of points. -/
theorem sum_mul_exp_neg_sq_norm_sub_nonneg {ι : Type*} [Fintype ι] (x : ι → E) (c : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * Real.exp (-‖x i - x j‖ ^ 2 / 2) := by
  borelize E
  have hint : ∀ i j, Integrable (fun ξ : E => c i * c j * Real.cos ⟪ξ, x i - x j⟫)
      (ProbabilityTheory.stdGaussian E) := fun i j => by
    have hc : Continuous fun ξ : E => c i * c j * Real.cos ⟪ξ, x i - x j⟫ := by fun_prop
    refine Integrable.of_bound hc.aestronglyMeasurable (|c i * c j|) (ae_of_all _ fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hrep : ∑ i, ∑ j, c i * c j * Real.exp (-‖x i - x j‖ ^ 2 / 2) =
      ∫ ξ, ∑ i, ∑ j, c i * c j * Real.cos ⟪ξ, x i - x j⟫ ∂(ProbabilityTheory.stdGaussian E) := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hint i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, integral_cos_inner_stdGaussian]
  rw [hrep]
  refine integral_nonneg fun ξ => ?_
  change 0 ≤ ∑ i, ∑ j, c i * c j * Real.cos ⟪ξ, x i - x j⟫
  simpa only [inner_sub_right] using sum_mul_cos_sub_nonneg (fun i => ⟪ξ, x i⟫) c

/-- The Gaussian kernel `e^{-r|x-y|²}`, `r ≥ 0`, is PSD on every finite family of points. -/
theorem sum_mul_exp_neg_mul_sq_norm_sub_nonneg {ι : Type*} [Fintype ι] {r : ℝ} (hr : 0 ≤ r)
    (x : ι → E) (c : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * Real.exp (-(r * ‖x i - x j‖ ^ 2)) := by
  have key : ∀ i j, -(r * ‖x i - x j‖ ^ 2) =
      -‖Real.sqrt (2 * r) • x i - Real.sqrt (2 * r) • x j‖ ^ 2 / 2 := fun i j => by
    rw [← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (by positivity)]
    ring
  simp only [key]
  exact sum_mul_exp_neg_sq_norm_sub_nonneg (fun i => Real.sqrt (2 * r) • x i) c

end U2

/-! ## Mixtures of Gaussian kernels (`ext:gaussian-mixture-psd`) -/

namespace IsCompactMixture

variable {B : ℝ → ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- `(x, y) ↦ B(c₀ |x - y|²)` is a PSD kernel for a compact mixture `B` and `c₀ ≥ 0`. -/
theorem sum_mul_sq_norm_sub_nonneg (hB : IsCompactMixture B) {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    {ι : Type*} [Fintype ι] (x : ι → E) (c : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * B (c₀ * ‖x i - x j‖ ^ 2) := by
  obtain ⟨ν, L, hfin, hsupp, hBν⟩ := hB
  have hint : ∀ i j, Integrable
      (fun l => c i * c j * Real.exp (-(c₀ * ‖x i - x j‖ ^ 2) * l)) ν := fun i j => by
    have := mixMoment_integrable hsupp 0 (c₀ * ‖x i - x j‖ ^ 2)
    simp only [pow_zero, one_mul] at this
    exact this.const_mul _
  have hrep : ∑ i, ∑ j, c i * c j * B (c₀ * ‖x i - x j‖ ^ 2) =
      ∫ l, ∑ i, ∑ j, c i * c j * Real.exp (-(c₀ * ‖x i - x j‖ ^ 2) * l) ∂ν := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hint i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, hBν]
  rw [hrep]
  refine integral_nonneg_of_ae ?_
  filter_upwards [mixMoment_ae_mem hsupp] with l hl
  have e : ∀ i j, Real.exp (-(c₀ * ‖x i - x j‖ ^ 2) * l) =
      Real.exp (-((c₀ * l) * ‖x i - x j‖ ^ 2)) := fun i j => by ring_nf
  simp only [e, Pi.zero_apply]
  exact U2.sum_mul_exp_neg_mul_sq_norm_sub_nonneg (mul_nonneg hc₀ hl.1) x c

/-- `(a, b) ↦ B(c₀ |x a - x b|²)` is PSD on every finite set, for a compact mixture `B`. -/
theorem psdOn_comp_sq_norm_sub (hB : IsCompactMixture B) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) {ι : Type*}
    (F : Finset ι) (x : ι → E) : PSDOn F (fun a b => B (c₀ * ‖x a - x b‖ ^ 2)) :=
  U2.psdOn_of_quadForm F _ (fun i _ j _ => by rw [norm_sub_rev])
    fun c => hB.sum_mul_sq_norm_sub_nonneg hc₀ (fun a : F => x a) c

/-- Nonnegative combinations of the kernels `B(|x_k a − x_k b|²/d)`, `d ≥ 0`, are PSD (the shape
of `perCov` and `nodalCov`). -/
theorem psdOn_sum (hB : IsCompactMixture B) {κ : Type*} (S : Finset κ) (w : κ → ℝ)
    (hw : ∀ k ∈ S, 0 ≤ w k) {d : ℝ} (hd : 0 ≤ d) {ι : Type*} (x : κ → ι → E) (F : Finset ι) :
    PSDOn F (fun a b => ∑ k ∈ S, w k * B (‖x k a - x k b‖ ^ 2 / d)) := by
  refine U2.psdOn_of_quadForm F _ (fun a _ b _ => ?_) fun c => ?_
  · exact Finset.sum_congr rfl fun k _ => by rw [norm_sub_rev]
  · simp_rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_nonneg fun k hk => ?_
    have h : ∑ a : F, ∑ b : F, c a * c b * (w k * B (‖x k a - x k b‖ ^ 2 / d)) =
        w k * ∑ a : F, ∑ b : F, c a * c b * B (d⁻¹ * ‖x k a - x k b‖ ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [div_eq_inv_mul]
      ring
    rw [h]
    exact mul_nonneg (hw k hk)
      (hB.sum_mul_sq_norm_sub_nonneg (inv_nonneg.2 hd) (fun a : F => x k a) c)

end IsCompactMixture

/-! ## The covariances of the plan (`L2:S1-PSD`) -/

/-- **U2**: the periodic `m`-component covariance of a compact mixture is PSD. -/
theorem P_U2_perCov_psd (m M : ℕ) (hm : 1 ≤ m) {h : ℝ} (hh : 0 ≤ h) (B : ℝ → ℝ) (hB : IsCompactMixture B)
    (F : Finset (Fin M → Rd m)) : PSDOn F (perCov m M h B) := by
  have e : perCov m M h B =
      fun u w => ∑ j ∈ Finset.univ, (m : ℝ) * h * B (‖u j - w j‖ ^ 2 / m) := rfl
  rw [e]
  exact hB.psdOn_sum (E := Rd m) (Finset.univ : Finset (Fin M)) (fun _ => (m : ℝ) * h)
    (fun _ _ => mul_nonneg (Nat.cast_nonneg m) hh) (Nat.cast_nonneg m)
    (fun (j : Fin M) (u : Fin M → Rd m) => u j) F

/-- PSD of the path covariance `∫₀^T B(|f(t) − g(t)|²) dt` on finite families of paths that are
continuous on `[0, T]`, indexed by any type. -/
theorem pathCov_psdOn_of_continuousOn (m : ℕ) {B : ℝ → ℝ} (hB : IsCompactMixture B) {T : ℝ}
    (hT : 0 ≤ T) {ι : Type*} (F : Finset ι) (φ : ι → ℝ → Rd m)
    (hφ : ∀ i ∈ F, ContinuousOn (φ i) (Icc 0 T)) :
    PSDOn F (fun i j => pathCov m (fun x => B (‖x‖ ^ 2)) T (φ i) (φ j)) := by
  refine U2.psdOn_of_quadForm F _ (fun i _ j _ => ?_) fun c => ?_
  · simp only [pathCov]
    exact intervalIntegral.integral_congr fun t _ => by simp only [norm_sub_rev]
  · have hcont : ∀ a b : F, ContinuousOn (fun t => c a * c b * B (‖φ a t - φ b t‖ ^ 2))
        (uIcc 0 T) := fun a b => by
      rw [uIcc_of_le hT]
      exact continuousOn_const.mul
        (hB.continuous.comp_continuousOn (((hφ a a.2).sub (hφ b b.2)).norm.pow 2))
    have hrep : ∑ a : F, ∑ b : F, c a * c b * pathCov m (fun x => B (‖x‖ ^ 2)) T (φ a) (φ b) =
        ∫ t in (0 : ℝ)..T, ∑ a : F, ∑ b : F, c a * c b * B (‖φ a t - φ b t‖ ^ 2) := by
      rw [intervalIntegral.integral_finsetSum fun a _ =>
        (continuousOn_finsetSum _ fun b _ => hcont a b).intervalIntegrable]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [intervalIntegral.integral_finsetSum fun b _ => (hcont a b).intervalIntegrable]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [pathCov, intervalIntegral.integral_const_mul]
    rw [hrep]
    refine intervalIntegral.integral_nonneg hT fun t _ => ?_
    simpa only [one_mul] using
      hB.sum_mul_sq_norm_sub_nonneg zero_le_one (fun a : F => φ a t) c

/-- **U2** (`L2:S1-PSD`): the path covariance `X_{T,C}` with `C(x) = B(|x|²)` is PSD on finite
families of continuous paths. -/
theorem P_U2_pathCov_psd (m : ℕ) (B : ℝ → ℝ) (hB : IsCompactMixture B) {T : ℝ} (hT : 0 ≤ T)
    (F : Finset (ℝ → Rd m)) (hF : ∀ f ∈ F, Continuous f) :
    PSDOn F (pathCov m (fun x => B (‖x‖ ^ 2)) T) :=
  pathCov_psdOn_of_continuousOn m hB hT F id fun f hf => (hF f hf).continuousOn

/-- PSD of the smooth nodal covariance (SD l. 881–890) on any finite family of profiles, for
`ε ∈ (0, 1)` (e.g. `φ = Subtype.val` on `Vg (Rd m) n` for `Seps`). -/
theorem nodalCov_psdOn (m n : ℕ) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) {ι : Type*} (F : Finset ι)
    (φ : ι → ℝ → Rd m) : PSDOn F (fun i j => nodalCov m n ε (φ i) (φ j)) := by
  have e : (fun i j => nodalCov m n ε (φ i) (φ j)) = fun i j =>
      ∑ k ∈ Finset.Ioo (0 : ℕ) (2 ^ n), (m : ℝ) * (2 : ℝ)⁻¹ ^ n *
        Beps ε (‖φ i ((k : ℝ) / 2 ^ n) - φ j ((k : ℝ) / 2 ^ n)‖ ^ 2 / m) := rfl
  rw [e]
  exact (P_U2_Beps_mixture hε).1.psdOn_sum (Finset.Ioo (0 : ℕ) (2 ^ n))
    (fun _ => (m : ℝ) * (2 : ℝ)⁻¹ ^ n) (fun _ _ => by positivity) (Nat.cast_nonneg m)
    (fun (k : ℕ) i => φ i ((k : ℝ) / 2 ^ n)) F

end LFPPSmallDisorder
