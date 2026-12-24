import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L2Space

/-!
# From square integrals to `eLpNorm`, for the last clause of Theorem 7.1
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology

namespace OddDimQuantumCones.Sh

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

lemma eLpNorm_two_eq {f : Ω → ℝ} (hf : MemLp f 2 P) : eLpNorm f 2 P = ENNReal.ofReal (√(∫ ω, f ω ^ 2 ∂P)) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, Real.sqrt_eq_rpow]
  simp

/-- Square integrals tending to `0` give `L²` convergence, if the functions are eventually in `L²`. -/
lemma tendsto_eLpNorm_of_integral_sq {ι : Type*} {l : Filter ι} {f : ι → Ω → ℝ} (hf : ∀ᶠ i in l, MemLp (f i) 2 P)
    (h : Tendsto (fun i => ∫ ω, f i ω ^ 2 ∂P) l (𝓝 0)) : Tendsto (fun i => eLpNorm (f i) 2 P) l (𝓝 0) := by
  have h1 : Tendsto (fun i => ENNReal.ofReal (√(∫ ω, f i ω ^ 2 ∂P))) l (𝓝 0) := by
    have := ENNReal.tendsto_ofReal ((Real.continuous_sqrt.tendsto 0).comp h)
    simpa using this
  exact h1.congr' (hf.mono fun i hi => (eLpNorm_two_eq hi).symm)

end OddDimQuantumCones.Sh
