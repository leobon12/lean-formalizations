import NonposCharge.Defs.ABPath
import NonposCharge.Defs.ABMetric

/-!
# The normalized strong assignment (the paper, Theorem A, page 3)

"There is a strong assignment, unique ... when normalized by `Med T(D_h) = 1`." The metric `D_h` of Theorem B is this one. So both
theorems are stated for a map `D` with the predicate `S.IsNormalizedAssignment pin ρ ξ D`; nothing is chosen.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox)
open HigherDimLQGMetric.DGZ
open scoped NNReal ENNReal

namespace NonposCharge

variable {d : ℕ}

/-- `D ↦ T_D(a,b)` is a Borel function on the lsc extended metrics. -/
theorem measurable_crossT (a b : ℝ) : Measurable fun D : LSCMetric (Space d) => crossT D a b := by
  have h1 := measurable_setDist_epigraph (isCompact_cbox (0 : Space d) a) (isCompact_lsph (0 : Space d) b)
  have h2 : (fun D : LSCMetric (Space d) => crossT D a b) =
      (fun F : LSC d => setDist F (cbox 0 a) (lsph 0 b)) ∘ LSCMetric.toEpigraph := by
    funext D; simp only [Function.comp_apply, crossT]; rfl
  rw [h2]
  exact @Measurable.comp _ _ _ _ (borel (LSC d)) _ _ _ h1 LSCMetric.measurable_toEpigraph

namespace Setup

variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **The normalized strong assignment of Theorem A**: `D` satisfies Definition 1.1 with the parameters `(ξ, q)`, where `q` is the charge
(1.2), and `Med T(D_h) = 1` for the pinned field `h`, with `T(D) = D(C_ρ, S_{2ρ})`. -/
structure IsNormalizedAssignment (S : Setup K P) (pin : Pinning d) (ρ ξ : ℝ) (D : Distribution d → LSCMetric (Space d)) : Prop where
  strong : IsStrongExpMetric ξ (S.charge pin ρ ξ) D
  median : lowerMed P (fun ω => crossT (D (S.hp pin ω)) ρ (2 * ρ)) = 1

/-- The number `Med T(D_h)` depends only on the law of `h`, hence neither on the kernel nor on the probability space. -/
theorem median_eq (hd : 3 ≤ d) (S : Setup K P) {K' : NoiseKernel d} {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    (S' : Setup K' P') (pin : Pinning d) {D : Distribution d → LSCMetric (Space d)} (hD : Measurable D) (a b : ℝ) :
    lowerMed P (fun ω => crossT (D (S.hp pin ω)) a b) = lowerMed P' (fun ω => crossT (D (S'.hp pin ω)) a b) :=
  lowerMed_comp (S.measurable_hp pin) (S'.measurable_hp pin) (map_hp_eq hd S S' pin) ((measurable_crossT a b).comp hD)

end Setup
end NonposCharge
