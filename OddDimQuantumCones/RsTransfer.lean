import GMCTilings.Field.RadialLaw
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.Matrix

/-!
# Proposition 7.2 (ii): transfer of second moments between equal laws on `ℝ → ℝ`
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory GMCTilings

namespace OddDimQuantumCones.Rs

variable {d : ℕ}

lemma measurable_coe_path : Measurable fun (S : C(ℝ, ℝ)) (t : ℝ) => S t :=
  measurable_pi_iff.2 fun t => (ContinuousEvalConst.continuous_eval_const t).measurable

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ → ℝ}

/-- The integrated output is a measurable function of the state path. (This has to be proved: `Measure.map` of a function which is
not a.e. measurable is a Dirac mass, so the equation between the laws does not give it.) -/
lemma measurable_output {n : ℕ} (c : Fin n → ℝ) {Y : Ω → C(ℝ, Fin n → ℝ)} (hY : Measurable Y) :
    Measurable fun ω (t : ℝ) => ∫ u in (0 : ℝ)..t, c ⬝ᵥ Y ω u := by
  refine measurable_pi_iff.2 fun t => ?_
  have h : Continuous fun f : C(ℝ, Fin n → ℝ) => ∫ u in (0 : ℝ)..t, c ⬝ᵥ f u := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 t
    have h1 : Continuous fun p : C(ℝ, Fin n → ℝ) × ℝ => p.1 p.2 := ContinuousEval.continuous_eval
    exact Continuous.dotProduct continuous_const h1
  exact h.measurable.comp hY

/-- Integrals of a measurable function of the path. -/
lemma integral_transfer (hd : 3 ≤ d) (hU : AEMeasurable U P) (h : P.map U = (lgfRadialLaw d).map (fun S (t : ℝ) => S t))
    {F : (ℝ → ℝ) → ℝ} (hF : Measurable F) :
    ∫ ω, F (U ω) ∂P = ∫ f : C(ℝ, ℝ), F (Sd d f) ∂twoSidedWienerLaw := by
  rw [← integral_map hU hF.aestronglyMeasurable, h,
    integral_map measurable_coe_path.aemeasurable hF.aestronglyMeasurable, ← map_twoSidedWienerLaw_maPath hd,
    integral_map (f := fun S : C(ℝ, ℝ) => F fun t => S t) (measurable_maPath d).aemeasurable
      (hF.comp measurable_coe_path).aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [isBMPath_id.ae_polyGrowth] with f hf
  have hf' : PolyGrowth f := hf
  have e : (fun t => maPath d f t) = Sd d f := funext fun t => maPath_apply hd hf' t
  simp only [e]

/-- Integrability of the square of a finite linear combination of values. -/
lemma integrable_transfer (hd : 3 ≤ d) (hU : AEMeasurable U P) (h : P.map U = (lgfRadialLaw d).map (fun S (t : ℝ) => S t))
    {n : ℕ} (a t : ℕ → ℝ) : Integrable (fun ω => (∑ i ∈ Finset.range n, a i * U ω (t i)) ^ 2) P := by
  have hF : Measurable fun x : ℝ → ℝ => (∑ i ∈ Finset.range n, a i * x (t i)) ^ 2 := by fun_prop
  have h1 : Integrable (fun S : C(ℝ, ℝ) => (∑ i ∈ Finset.range n, a i * S (t i)) ^ 2) (lgfRadialLaw d) := by
    have hG := isGaussianProcess_lgfRadialLaw (d := d) hd
    exact (memLp_finsetSum _ fun i _ => ((hG.hasGaussianLaw_eval (t i)).memLp_two).const_mul (a i)).integrable_sq
  have h2 : Integrable (fun x : ℝ → ℝ => (∑ i ∈ Finset.range n, a i * x (t i)) ^ 2) (P.map U) := by
    rw [h, integrable_map_measure hF.aestronglyMeasurable measurable_coe_path.aemeasurable]
    exact h1
  exact (integrable_map_measure hF.aestronglyMeasurable hU).1 h2

end OddDimQuantumCones.Rs
