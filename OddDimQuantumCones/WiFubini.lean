import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# An `L²`-valued Bochner integral is computed pointwise

For a jointly measurable `φ : T → α → ℝ` for which `v ↦ φ v` is Bochner integrable with values in `L²(μ)`, the vector
`∫ φ v dν(v) ∈ L²(μ)` is `μ`-a.e. the function `x ↦ ∫ φ v x dν(v)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set

namespace OddDimQuantumCones.Wi

variable {T α : Type*} [MeasurableSpace T] [MeasurableSpace α] {ν : Measure T} {μ : Measure α}

lemma integrable_prod_of_toLp [SFinite ν] [SigmaFinite μ] {φ : T → α → ℝ} (hm : Measurable (Function.uncurry φ))
    (hL : ∀ v, MemLp (φ v) 2 μ) (hi : Integrable (fun v => (hL v).toLp) ν) {A : Set α} (hA : MeasurableSet A)
    (hμA : μ A < ⊤) : Integrable (Function.uncurry φ) (ν.prod (μ.restrict A)) := by
  have hfin : IsFiniteMeasure (μ.restrict A) := ⟨by simpa using hμA⟩
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall fun v => ((hL v).restrict A).integrable one_le_two, ?_⟩
  refine (hi.norm.const_mul ‖indicatorConstLp 2 hA hμA.ne (1 : ℝ)‖).mono'
    (hm.norm.aestronglyMeasurable.integral_prod_right') (Filter.Eventually.of_forall fun v => ?_)
  have h1 : ∫ x in A, ‖φ v x‖ ∂μ = inner ℝ (indicatorConstLp 2 hA hμA.ne (1 : ℝ)) |(hL v).toLp| := by
    rw [L2.inner_indicatorConstLp_one]
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [Lp.coeFn_abs (hL v).toLp, (hL v).coeFn_toLp] with x h2 h3
    rw [h2, h3, Real.norm_eq_abs]
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  show ∫ x in A, ‖φ v x‖ ∂μ ≤ _
  rw [h1]
  refine (real_inner_le_norm _ _).trans (le_of_eq ?_)
  rw [norm_abs_eq_norm]

theorem coeFn_integral_toLp [SFinite ν] [SigmaFinite μ] {φ : T → α → ℝ} (hm : Measurable (Function.uncurry φ))
    (hL : ∀ v, MemLp (φ v) 2 μ) (hi : Integrable (fun v => (hL v).toLp) ν) :
    (∫ v, (hL v).toLp ∂ν : Lp ℝ 2 μ) =ᵐ[μ] fun x => ∫ v, φ v x ∂ν := by
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun A hA hμA => ?_) (fun A hA hμA => ?_)
    fun A hA hμA => ?_
  · have hfin : IsFiniteMeasure (μ.restrict A) := ⟨by simpa using hμA⟩
    exact ((Lp.memLp _).restrict A).integrable one_le_two
  · exact (integrable_prod_of_toLp hm hL hi hA hμA).integral_prod_right
  · rw [← L2.inner_indicatorConstLp_one hA hμA.ne, ← integral_inner hi,
      ← integral_integral_swap (integrable_prod_of_toLp hm hL hi hA hμA)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    simp only
    rw [L2.inner_indicatorConstLp_one]
    exact integral_congr_ae (ae_restrict_of_ae (hL v).coeFn_toLp)

end OddDimQuantumCones.Wi
