import LBMHigherDim.TimeChange.Spectral.HeatKernel
import LBMHigherDim.TimeChange.Inputs
import LBMHigherDim.TimeChange.Canonical
import LBMHigherDim.TimeChange.Conditional

/-!
# The Liouville heat kernel (blueprint L2A, Theorem L2A.11(b) for the LBM; Proposition 2.5, deterministic form)

For `ν` satisfying Hypothesis L2A.1 (`IsTCMeasure ν`), the laws `tcKernel ν x = lbmLawFrom ν x` form a Markov family of
continuous paths with the Markov property at fixed times (`isMarkovPathFamily_tcKernel`, from LBM-TC's
`isStrongMarkovFamily_of_tc'`), and the killed Green identity (Lemma L2A.4) holds (`hasGreenIdentity_tcKernel`, file
`GreenLBM.lean`). Hence `HasHeatKernel (lbmLawFrom ν) ν` (`hasHeatKernel_lbmLawFrom_of`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim.Spectral

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

theorem coordSigma_mono {s t : ℝ≥0} (hst : s ≤ t) : coordSigma d s ≤ coordSigma d t := by
  rw [coordSigma_eq_comap, coordSigma_eq_comap]
  exact MeasurableSpace.comap_mono (PCAF.pathSigma_mono hst)

/-- **Lemma L2A.1a(c) at fixed times** for the canonical laws of the LBM. -/
theorem isMarkovPathFamily_tcKernel (hd : 2 ≤ d) {ν : Measure (Euc d)} (hν : IsTCMeasure ν) :
    haveI := hν.1.1
    IsMarkovPathFamily (tcKernel ν) := by
  have := hν.1.1
  have hSM := isStrongMarkovFamily_of_tc' hd hν.1 hν.2 (hasStrongMarkovTC' hd hν.1 hν.2)
  have hlaw : ∀ y, lbmLawFrom ν y = tcKernel ν y := lbmLawFrom_eq_tcKernel hd hν.1 hν.2
  intro x t A hA Ψ hΨ
  have hτ : ∀ u : ℝ≥0, MeasurableSet[coordSigma d u] {p : PathSpace d | ((t : ℝ≥0) : ℝ≥0∞) < u} := by
    intro u
    by_cases h : ((t : ℝ≥0) : ℝ≥0∞) < u
    · simp only [h, setOf_true]; exact @MeasurableSet.univ _ (coordSigma d u)
    · simp only [h, setOf_false]; exact @MeasurableSet.empty _ (coordSigma d u)
  have hA' : ∀ u : ℝ≥0, MeasurableSet[coordSigma d u] (A ∩ {p : PathSpace d | ((t : ℝ≥0) : ℝ≥0∞) < u}) := by
    intro u
    by_cases h : ((t : ℝ≥0) : ℝ≥0∞) < u
    · simp only [h, setOf_true, inter_univ]
      exact coordSigma_mono (ENNReal.coe_lt_coe.1 h).le A hA
    · simp only [h, setOf_false, inter_empty]; exact @MeasurableSet.empty _ (coordSigma d u)
  have := hSM x (fun _ => (t : ℝ≥0∞)) hτ A (coordSigma_le t A hA) hA' Ψ hΨ
  have hU : A ∩ {p : PathSpace d | ((t : ℝ≥0) : ℝ≥0∞) < ⊤} = A := by
    ext p; simp
  simp only [hU, ENNReal.toNNReal_coe, hlaw] at this
  exact this

/-- **Theorem L2A.11(b) for the LBM** (deterministic form of Proposition 2.5): under Hypothesis L2A.1 and the killed Green
identity, `HasHeatKernel (lbmLawFrom ν) ν`. -/
theorem hasHeatKernel_lbmLawFrom_of (hd : 2 ≤ d) {ν : Measure (Euc d)} (hν : IsTCMeasure ν)
    (hG : haveI := hν.1.1; HasGreenIdentity (tcKernel ν) ν) : HasHeatKernel (lbmLawFrom ν) ν := by
  have := hν.1.1
  have e : lbmLawFrom ν = fun x => tcKernel ν x := funext (lbmLawFrom_eq_tcKernel hd hν.1 hν.2)
  rw [e]
  exact hasHeatKernel_of_greenIdentity hd hν.1 (isMarkovPathFamily_tcKernel hd hν) hG

end LBMHigherDim.Spectral
