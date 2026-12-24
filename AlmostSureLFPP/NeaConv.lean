import PositiveQMetric.Field.Mollifier
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Convolution of mollifiers and their Fourier transforms

`cnv f g = f ∗ g` for two mollifiers; `(f ∗ g)^ = f̂ ĝ` (`ct_cnv`); dilation `scl f δ` with `(scl f δ)^(ζ) = f̂(δζ)` (`ct_scl`). `ct f ζ = ∫ f(x) cos(2π⟨x,ζ⟩) dx` is the same as `Skel.cosT`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric
open scoped Convolution

namespace AlmostSureLFPP.Nea
variable {d : ℕ}

/-- `∫ f(x) cos(2π⟨x,ζ⟩) dx` -/
def ct (f : Space d → ℝ) (ζ : Space d) : ℝ := ∫ x, f x * Real.cos (2 * Real.pi * inner ℝ x ζ)

theorem mol_cont (f : Mollifier d) : Continuous f.1 := f.1.contDiff.continuous

theorem mol_int (f : Mollifier d) : Integrable f.1 := (mol_cont f).integrable_of_hasCompactSupport f.1.hasCompactSupport

theorem mol_even (f : Mollifier d) (x : Space d) : f.1 (-x) = f.1 x := f.2.2.1 _ _ (norm_neg x)

theorem mol_int_mul (f : Mollifier d) {g : Space d → ℝ} (hg : Continuous g) : Integrable fun x => f.1 x * g x :=
  ((mol_cont f).mul hg).integrable_of_hasCompactSupport f.1.hasCompactSupport.mul_right

theorem cont_cos (ζ : Space d) : Continuous fun x : Space d => Real.cos (2 * Real.pi * inner ℝ x ζ) := by fun_prop
theorem cont_sin (ζ : Space d) : Continuous fun x : Space d => Real.sin (2 * Real.pi * inner ℝ x ζ) := by fun_prop

theorem abs_ct_le (f : Mollifier d) (ζ : Space d) : |ct f.1 ζ| ≤ 1 := by
  have h := norm_integral_le_of_norm_le (mol_int f) (f := fun x => f.1 x * Real.cos (2 * Real.pi * inner ℝ x ζ)) (Eventually.of_forall fun x => by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (f.2.1 x)]
    exact mul_le_of_le_one_right (f.2.1 x) (Real.abs_cos_le_one _))
  rwa [f.2.2.2, Real.norm_eq_abs] at h

theorem sin_zero (f : Mollifier d) (ζ : Space d) : ∫ x, f.1 x * Real.sin (2 * Real.pi * inner ℝ x ζ) = 0 := by
  have h := integral_neg_eq_self (fun x : Space d => f.1 x * Real.sin (2 * Real.pi * inner ℝ x ζ)) volume
  have h2 : (fun x : Space d => f.1 (-x) * Real.sin (2 * Real.pi * inner ℝ (-x) ζ)) = fun x => -(f.1 x * Real.sin (2 * Real.pi * inner ℝ x ζ)) := by
    funext x
    rw [mol_even, inner_neg_left, mul_neg, Real.sin_neg, mul_neg]
  rw [h2, integral_neg] at h
  linarith

/-- the convolution as a function -/
def cf (f g : Space d → ℝ) (x : Space d) : ℝ := ∫ y, f y * g (x - y)

theorem cf_eq (f g : Space d → ℝ) : cf f g = f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g := rfl

theorem cf_radial (f g : Mollifier d) (x y : Space d) (h : ‖x‖ = ‖y‖) : cf f.1 g.1 x = cf f.1 g.1 y := by
  let A := (ℝ ∙ (x - y))ᗮ.reflection
  have hA : A x = y := Submodule.reflection_sub h
  have h1 := A.measurePreserving.integral_comp A.toHomeomorph.measurableEmbedding (fun z => f.1 z * g.1 (y - z))
  rw [cf, cf, ← h1]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  change f.1 z * g.1 (x - z) = f.1 (A z) * g.1 (y - A z)
  rw [f.2.2.1 (A z) z (A.norm_map z), ← hA, ← map_sub, g.2.2.1 (A (x - z)) (x - z) (A.norm_map _)]

/-! ### supports -/

/-- `f = 0` outside the ball of radius `r` -/
def Sup (f : Mollifier d) (r : ℝ) : Prop := ∀ x, r < ‖x‖ → f.1 x = 0

theorem exists_sup (f : Mollifier d) : ∃ r : ℝ, 0 ≤ r ∧ Sup f r := by
  obtain ⟨r, hr⟩ := f.1.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : Space d)
  refine ⟨max r 0, le_max_right _ _, fun x hx => image_eq_zero_of_notMem_tsupport fun h => ?_⟩
  exact absurd (mem_closedBall_zero_iff.1 (hr h)) (not_le.2 ((le_max_left _ _).trans_lt hx))

theorem Sup.mono {f : Mollifier d} {r r' : ℝ} (h : Sup f r) (hr : r ≤ r') : Sup f r' := fun x hx => h x (hr.trans_lt hx)

theorem Sup.tsupport {f : Mollifier d} {r : ℝ} (h : Sup f r) : tsupport f.1 ⊆ Metric.closedBall 0 r :=
  closure_minimal (fun x hx => mem_closedBall_zero_iff.2 (not_lt.1 fun hl => hx (h x hl))) Metric.isClosed_closedBall

theorem cf_zero {f g : Mollifier d} {r r' : ℝ} (hf : Sup f r) (hg : Sup g r') (x : Space d) (hx : r + r' < ‖x‖) : cf (fun x => f.1 x) (fun x => g.1 x) x = 0 := by
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
  change f.1 y * g.1 (x - y) = 0
  by_cases hy : r < ‖y‖
  · rw [hf y hy, zero_mul]
  · rw [hg (x - y) (by have := norm_sub_norm_le x y; linarith), mul_zero]

theorem cf_contDiff {f g : Space d → ℝ} (hf : LocallyIntegrable f volume) (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (hs : HasCompactSupport g) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cf f g) :=
  hs.contDiff_convolution_right (n := ⊤) (ContinuousLinearMap.lsmul ℝ ℝ) hf hg

theorem cf_support (f g : Mollifier d) : HasCompactSupport (cf (fun x => f.1 x) (fun x => g.1 x)) := by
  obtain ⟨r, -, hr⟩ := exists_sup f
  obtain ⟨r', -, hr'⟩ := exists_sup g
  exact HasCompactSupport.intro (isCompact_closedBall (0 : Space d) (r + r')) fun x hx => cf_zero hr hr' x (by simpa using hx)

theorem cf_integral {f g : Space d → ℝ} (hf : Integrable f) (hg : Integrable g) : ∫ x, cf f g x = (∫ x, f x) * ∫ x, g x :=
  integral_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hf hg

/-- the test function `f ∗ g` -/
def cnvT (f g : Mollifier d) : Test d := ⟨cf (fun x => f.1 x) (fun x => g.1 x), cf_contDiff (mol_int f).locallyIntegrable g.1.contDiff g.1.hasCompactSupport, cf_support f g, subset_univ _⟩

/-- `f ∗ g` -/
def cnv (f g : Mollifier d) : Mollifier d :=
  ⟨cnvT f g, fun _ => integral_nonneg fun _ => mul_nonneg (f.2.1 _) (g.2.1 _), fun x y h => cf_radial f g x y h, by
      have h := cf_integral (mol_int f) (mol_int g)
      rw [f.2.2.2, g.2.2.2, one_mul] at h
      exact h⟩

theorem cnv_apply (f g : Mollifier d) (x : Space d) : (cnv f g).1 x = ∫ y, f.1 y * g.1 (x - y) := rfl

/-- **`(f ∗ g)^ = f̂ ĝ`** -/
theorem ct_cnv (f g : Mollifier d) (ζ : Space d) : ct (cnv f g).1 ζ = ct f.1 ζ * ct g.1 ζ := by
  have hI : Integrable (fun p : Space d × Space d => f.1 p.2 * g.1 (p.1 - p.2) * Real.cos (2 * Real.pi * inner ℝ p.1 ζ)) (volume.prod volume) := by
    have h := (mol_int f).convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ) (mol_int g)
    exact h.mul_bdd (c := 1) ((cont_cos ζ).comp continuous_fst).aestronglyMeasurable (Eventually.of_forall fun p => Real.abs_cos_le_one _)
  calc ct (cnv f g).1 ζ = ∫ x, ∫ y, f.1 y * g.1 (x - y) * Real.cos (2 * Real.pi * inner ℝ x ζ) := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        exact (integral_mul_const _ _).symm
    _ = ∫ y, ∫ x, f.1 y * g.1 (x - y) * Real.cos (2 * Real.pi * inner ℝ x ζ) := integral_integral_swap hI
    _ = ∫ y, f.1 y * Real.cos (2 * Real.pi * inner ℝ y ζ) * ct g.1 ζ := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        have h1 := integral_sub_right_eq_self (fun z : Space d => f.1 y * g.1 z * Real.cos (2 * Real.pi * inner ℝ (z + y) ζ)) y (μ := volume)
        simp only [sub_add_cancel] at h1
        change ∫ x, f.1 y * g.1 (x - y) * Real.cos (2 * Real.pi * inner ℝ x ζ) = f.1 y * Real.cos (2 * Real.pi * inner ℝ y ζ) * ct g.1 ζ
        rw [h1]
        have h2 : (fun z : Space d => f.1 y * g.1 z * Real.cos (2 * Real.pi * inner ℝ (z + y) ζ)) =
            fun z => f.1 y * Real.cos (2 * Real.pi * inner ℝ y ζ) * (g.1 z * Real.cos (2 * Real.pi * inner ℝ z ζ)) - f.1 y * Real.sin (2 * Real.pi * inner ℝ y ζ) * (g.1 z * Real.sin (2 * Real.pi * inner ℝ z ζ)) := by
          funext z
          rw [inner_add_left, mul_add, Real.cos_add]; ring
        rw [h2, integral_sub ((mol_int_mul g (cont_cos ζ)).const_mul _) ((mol_int_mul g (cont_sin ζ)).const_mul _), integral_const_mul, integral_const_mul, sin_zero, mul_zero, sub_zero]
        rfl
    _ = _ := by rw [integral_mul_const]; rfl

/-- the dilation `δ^{-d} f(x/δ)` -/
def scl (f : Mollifier d) (δ : Scale) : Mollifier d :=
  ⟨mollifierTest f δ 0, fun x => mollifierTest_nonneg f δ 0 x, fun x y h => by
      rw [mollifierTest_apply, mollifierTest_apply]
      exact congrArg _ (f.2.2.1 _ _ (by rw [norm_smul, norm_smul, zero_sub, zero_sub, norm_neg, norm_neg, h])), integral_mollifierTest f δ 0⟩

theorem scl_apply (f : Mollifier d) (δ : Scale) (x : Space d) : (scl f δ).1 x = (δ.1 ^ d)⁻¹ * f.1 (δ.1⁻¹ • x) := by
  change mollifierTest f δ 0 x = _
  rw [mollifierTest_apply]
  exact congrArg _ (f.2.2.1 _ _ (by rw [norm_smul, norm_smul, zero_sub, norm_neg]))

theorem ct_scl (f : Mollifier d) (δ : Scale) (ζ : Space d) : ct (scl f δ).1 ζ = ct f.1 (δ.1 • ζ) := by
  have h := Measure.integral_comp_inv_smul_of_nonneg volume (fun x : Space d => f.1 x * Real.cos (2 * Real.pi * inner ℝ x (δ.1 • ζ))) δ.2.le
  have h2 : ∀ x : Space d, (scl f δ).1 x * Real.cos (2 * Real.pi * inner ℝ x ζ) = (δ.1 ^ d)⁻¹ * (f.1 (δ.1⁻¹ • x) * Real.cos (2 * Real.pi * inner ℝ (δ.1⁻¹ • x) (δ.1 • ζ))) := fun x => by
    rw [scl_apply, inner_smul_left, inner_smul_right]
    have : (starRingEnd ℝ) δ.1⁻¹ * (δ.1 * inner ℝ x ζ) = inner ℝ x ζ := by
      change δ.1⁻¹ * (δ.1 * inner ℝ x ζ) = _
      rw [inv_mul_cancel_left₀ δ.2.ne']
    rw [this]; ring
  simp only [ct, h2]
  rw [integral_const_mul, h, finrank_euclideanSpace_fin, smul_eq_mul, inv_mul_cancel_left₀ (pow_pos δ.2 d).ne']

theorem Sup.cnv {f g : Mollifier d} {r r' : ℝ} (hf : Sup f r) (hg : Sup g r') : Sup (cnv f g) (r + r') := cf_zero hf hg

theorem Sup.scl {f : Mollifier d} {r : ℝ} (hf : Sup f r) (δ : Scale) : Sup (scl f δ) (r * δ.1) := fun x hx => by
  rw [scl_apply, hf _ (by rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos δ.2, lt_inv_mul_iff₀ δ.2]; linarith), mul_zero]

end AlmostSureLFPP.Nea
