import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# `StC8`, part 5a: two facts on integrals with parameters (abstract)
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ChargeContinuity.C8

/-- `∫ f(p,z) ν(y(p))(dz)` is measurable in `p` -/
theorem measurable_param {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] {ν : Y → Measure Z} (hν : Measurable ν) (hν1 : ∀ y, ν y univ ≤ 1) {y : X → Y} (hy : Measurable y)
    {f : X × Z → ℝ} (hf : Measurable f) : Measurable fun p => ∫ z, f (p, z) ∂(ν (y p)) := by
  let κ : Kernel X Z := ⟨fun p => ν (y p), hν.comp hy⟩
  have : IsFiniteKernel κ := ⟨1, ENNReal.one_lt_top, fun p => hν1 _⟩
  exact (hf.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable

/-- Fubini for a bounded kernel which lives on a set of finite measure, and `w ∈ L²` -/
theorem fubini_kernel {Q Z : Type*} [MeasurableSpace Q] [MeasurableSpace Z] {ρ : Measure Q} [SigmaFinite ρ] {ν : Measure Z} [IsFiniteMeasure ν] {k : Z → Q → ℝ} (hk : Measurable fun p : Q × Z => k p.2 p.1)
    {B : ℝ} (h0 : ∀ z q, 0 ≤ k z q) (hB : ∀ z q, k z q ≤ B) (hB0 : 0 ≤ B) {Q₀ : Set Q} (hQ₀ : MeasurableSet Q₀) (hρ : ρ Q₀ ≠ ∞) (hs : ∀ᵐ z ∂ν, ∀ q ∉ Q₀, k z q = 0) {w : Q → ℝ} (hwm : Measurable w) (hw : MemLp w 2 ρ) :
    ∫ q, (∫ z, k z q ∂ν) * w q ∂ρ = ∫ z, ∫ q, k z q * w q ∂ρ ∂ν := by
  have hw' : Integrable (fun q => Q₀.indicator (fun _ => B) q * w q) ρ := (memLp_indicator_const 2 hQ₀ B (Or.inr hρ)).integrable_mul hw
  have hi : Integrable (Function.uncurry fun (q : Q) (z : Z) => k z q * w q) (ρ.prod ν) := by
    refine (hw'.mul_prod (integrable_const (1 : ℝ)) (ν := ν)).mono (hk.mul (hwm.comp measurable_fst)).aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hs] with p hp
    change ‖k p.2 p.1 * w p.1‖ ≤ ‖Q₀.indicator (fun _ => B) p.1 * w p.1 * 1‖
    rw [mul_one, norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    by_cases hq : p.1 ∈ Q₀
    · rw [indicator_of_mem hq, Real.norm_of_nonneg (h0 _ _), Real.norm_of_nonneg hB0]; exact hB _ _
    · rw [hp _ hq]; simp
  rw [← integral_integral_swap hi]
  exact integral_congr_ae (ae_of_all _ fun q => (integral_mul_const _ _).symm)

section Shift
variable {U T : Type*} [MeasurableSpace U] [MeasurableSpace T] [Add U] [MeasurableAdd₂ U] {H : U → T → ℝ}

theorem measurable_shift_integral {Y : Type*} [MeasurableSpace Y] {ν : Y → Measure U} (hν : Measurable ν) (hν1 : ∀ y, ν y univ ≤ 1) (hH : Measurable fun p : U × T => H p.1 p.2) :
    Measurable fun p : (U × Y) × T => ∫ z, H (z + p.1.1) p.2 ∂(ν p.1.2) := by
  have h1 : Measurable fun z : ((U × Y) × T) × U => (z.2 + z.1.1.1, z.1.2) := (measurable_snd.add measurable_fst.fst.fst).prodMk measurable_fst.snd
  exact measurable_param hν hν1 (y := fun p : (U × Y) × T => p.1.2) measurable_fst.snd (hH.comp h1)

theorem fubini_shift {ρ : Measure T} [SigmaFinite ρ] {ν : Measure U} [IsFiniteMeasure ν] (hH : Measurable fun p : U × T => H p.1 p.2) {B : ℝ} (h0 : ∀ z q, 0 ≤ H z q) (hB : ∀ z q, H z q ≤ B) (hB0 : 0 ≤ B)
    (v : U) {Q₀ : Set T} (hQ₀ : MeasurableSet Q₀) (hρ : ρ Q₀ ≠ ∞) (hs : ∀ᵐ z ∂ν, ∀ q ∉ Q₀, H (z + v) q = 0) {w : T → ℝ} (hwm : Measurable w) (hw : MemLp w 2 ρ) :
    ∫ q, (∫ z, H (z + v) q ∂ν) * w q ∂ρ = ∫ z, ∫ q, H (z + v) q * w q ∂ρ ∂ν := by
  have h1 : Measurable fun p : T × U => (p.2 + v, p.1) := (measurable_snd.add measurable_const).prodMk measurable_fst
  exact fubini_kernel (k := fun z q => H (z + v) q) (hH.comp h1) (fun _ _ => h0 _ _) (fun _ _ => hB _ _) hB0 hQ₀ hρ hs hwm hw
end Shift

end ChargeContinuity.C8
