import Mathlib

/-!
# Finite measures are determined by their exponential moments (blueprint L1, proof of Prop L1.13 (4))

On a complete second-countable real normed space, two finite measures `μ`, `ν` with
`∫ e^{L x} μ(dx) = ∫ e^{L x} ν(dx) < ∞` for every continuous linear functional `L` are equal
(`ext_of_lintegral_exp_eq`). Proof: for each `L` the image measures `μ ∘ L⁻¹`, `ν ∘ L⁻¹` on `ℝ` have the same
moment-generating function, finite everywhere, hence the same complex moment-generating function (analytic continuation,
Mathlib `eqOn_complexMGF_of_mgf'`), hence they are equal (`Measure.ext_of_complexMGF_eq`); so `charFunDual μ = charFunDual ν`
and `Measure.ext_of_charFunDual` concludes. This is the step "exponential moments finite on all of `ℝ^k` determine a finite
measure on `ℝ^k`" of the blueprint's proof of Proposition L1.13 (4).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Complex
open scoped ENNReal

namespace LBMHigherDim

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A real exponential with finite `lintegral` is integrable. -/
theorem integrable_exp_of_lintegral_ne_top {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}
    (hf : Measurable f) (hfin : ∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂μ ≠ ⊤) :
    Integrable (fun x => Real.exp (f x)) μ := by
  refine ⟨(Real.measurable_exp.comp hf).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => (Real.exp_pos _).le)]
  exact lt_top_iff_ne_top.2 hfin

/-- The moment-generating function of `L` under `μ` at `s` is the integral of `e^{(sL)(x)}`. -/
theorem mgf_eq_toReal_lintegral {μ : Measure E} (L : StrongDual ℝ E) (s : ℝ) :
    mgf (fun x => L x) μ s = (∫⁻ x, ENNReal.ofReal (Real.exp ((s • L) x)) ∂μ).toReal := by
  rw [mgf, ← integral_toReal (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]

/-- **Exponential moments determine a finite measure.** -/
theorem ext_of_lintegral_exp_eq [SecondCountableTopology E] [CompleteSpace E] {μ ν : Measure E}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ L : StrongDual ℝ E, ∫⁻ x, ENNReal.ofReal (Real.exp (L x)) ∂μ = ∫⁻ x, ENNReal.ofReal (Real.exp (L x)) ∂ν)
    (hfin : ∀ L : StrongDual ℝ E, ∫⁻ x, ENNReal.ofReal (Real.exp (L x)) ∂μ ≠ ⊤) : μ = ν := by
  have hfin' : ∀ L : StrongDual ℝ E, ∫⁻ x, ENNReal.ofReal (Real.exp (L x)) ∂ν ≠ ⊤ := fun L => h L ▸ hfin L
  -- total masses
  have huniv : μ univ = ν univ := by
    have := h 0
    simpa using this
  have hzero : μ = 0 ↔ ν = 0 := by
    rw [← Measure.measure_univ_eq_zero, ← Measure.measure_univ_eq_zero (μ := ν), huniv]
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  have hL : Measurable fun x => L x := L.continuous.measurable
  -- equal mgf
  have hmgf : mgf (fun x => L x) μ = mgf (fun x => L x) ν := by
    funext s
    rw [mgf_eq_toReal_lintegral, mgf_eq_toReal_lintegral, h]
  have hset : integrableExpSet (fun x => L x) μ = univ := by
    refine eq_univ_of_forall fun s => ?_
    show Integrable (fun x => Real.exp (s * L x)) μ
    have := integrable_exp_of_lintegral_ne_top (μ := μ) (f := fun x => (s • L) x) (s • L).continuous.measurable
      (hfin (s • L))
    simpa [smul_eq_mul] using this
  have hc : complexMGF (fun x => L x) μ = complexMGF (fun x => L x) ν := by
    funext z
    exact eqOn_complexMGF_of_mgf' hmgf hzero (by simp [hset])
  have hmap : μ.map (fun x => L x) = ν.map (fun x => L x) :=
    Measure.ext_of_complexMGF_eq hL.aemeasurable hL.aemeasurable hc
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one]
  exact congrArg (fun m => charFun m 1) hmap

end LBMHigherDim
