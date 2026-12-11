import LBMHigherDim.Sphere.TwoDim
import GMCTilings.Cone.Measurable
import GMCTilings.Field.ConeInput
import GMCTilings.Field.TwoSidedBMGrowth
import GMCTilings.Spec.Anchors

/-!
# The support anchors `aemeasurable_coneKernel_even`, `aemeasurable_firstPassageShift_even` (SV#02, ruling L28)

Both GMCTilings proofs (`GMCTilings/Spec/Anchors.lean`, `aemeasurable_coneKernel_proof`, `aemeasurable_firstPassageShift_proof`)
use only the almost-sure sublinearity of `lgfRadialLaw d`. For `d ≥ 3` it is GMCTilings' `radialInput_lgfRadialLaw`; for
`d = 2`, `lgfRadialLaw 2` is the two-sided Wiener law (LBM-SPHERE `lgfRadialLaw_two'`) and two-sided Brownian motion grows
sublinearly (GMCTilings `IsBMPath.ae_sublinear`).

* `isSublinear_of_sublinear`: GMCTilings' two notions of sublinear growth agree for continuous paths.
* `ae_isSublinear_lgfRadialLaw`: `lgfRadialLaw d`-a.s. sublinearity for every `d ≥ 2`.
* `aemeasurable_coneKernel_even'`, `aemeasurable_firstPassageShift_even'`: the anchors' statements (every `d ≥ 2`; parity unused).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace LBMHigherDim

variable {d : ℕ}

/-- A continuous path with `S t / t → 0` at `±∞` satisfies `|S t| ≤ ε|t| + C`. -/
theorem isSublinear_of_sublinear {S : C(ℝ, ℝ)} (hS : GMCTilings.Sublinear S) : GMCTilings.Cone.IsSublinear S := by
  rw [GMCTilings.Cone.isSublinear_iff_tendsto]
  rw [cocompact_eq_atBot_atTop, tendsto_sup]
  refine ⟨?_, ?_⟩
  · have h := hS.2.neg
    rw [neg_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
    rw [abs_of_neg ht, div_neg]
  · refine hS.1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [abs_of_pos ht]

/-- The radial law of the normalized LGF grows sublinearly almost surely, for every `d ≥ 2`. -/
theorem ae_isSublinear_lgfRadialLaw (hd : 2 ≤ d) :
    ∀ᵐ S ∂(GMCTilings.lgfRadialLaw d), GMCTilings.Cone.IsSublinear S := by
  rcases eq_or_lt_of_le hd with h2 | h3
  · subst h2
    rw [lgfRadialLaw_two', Copy.twoSidedWienerLaw_eq]
    filter_upwards [GMCTilings.isBMPath_id.ae_sublinear] with S hS
    exact isSublinear_of_sublinear hS
  · exact (GMCTilings.radialInput_lgfRadialLaw (by omega)).sublinear

/-- **Support anchor (SV#02)**, proof: the kernel of `coneRadialLaw d κ` is a.e. measurable under `lgfRadialLaw d`,
every `d ≥ 2`. -/
theorem aemeasurable_coneKernel_even' (hd2 : 2 ≤ d) {κ : ℝ} (hκ : 0 < κ) :
    AEMeasurable (fun S : C(ℝ, ℝ) => ((GMCTilings.recordMeasure κ S).restrict (Set.Ioc 0 1)).map fun t =>
      GMCTilings.pathShift t S) (GMCTilings.lgfRadialLaw d) :=
  GMCTilings.Cone.aemeasurable_recKernel hκ (ae_isSublinear_lgfRadialLaw hd2)

/-- **Support anchor (SV#02)**, proof: the first-passage recentring is a.e. measurable under `lgfRadialLaw d`, every
`d ≥ 2`. -/
theorem aemeasurable_firstPassageShift_even' (hd2 : 2 ≤ d) {κ : ℝ} (hκ : 0 < κ) (b : ℝ) :
    AEMeasurable (fun S : C(ℝ, ℝ) => GMCTilings.pathShift (GMCTilings.firstPassage κ S b) S)
      (GMCTilings.lgfRadialLaw d) := by
  refine ⟨fun S => GMCTilings.Cone.recenterM κ (b, S),
    (GMCTilings.Cone.measurable_recenterM hκ).comp measurable_prodMk_left, ?_⟩
  filter_upwards [ae_isSublinear_lgfRadialLaw hd2] with S hS
  exact (GMCTilings.Cone.recenterM_of_sublinear hS).symm

/-- The anchor statement verbatim (`Prototype/TierC.lean`). -/
theorem aemeasurable_coneKernel_even_proof (_hd : Even d) (hd2 : 2 ≤ d) {κ : ℝ} (hκ : 0 < κ) :
    AEMeasurable (fun S : C(ℝ, ℝ) => ((GMCTilings.recordMeasure κ S).restrict (Set.Ioc 0 1)).map fun t =>
      GMCTilings.pathShift t S) (GMCTilings.lgfRadialLaw d) :=
  aemeasurable_coneKernel_even' hd2 hκ

/-- The anchor statement verbatim (`Prototype/TierC.lean`). -/
theorem aemeasurable_firstPassageShift_even_proof (_hd : Even d) (hd2 : 2 ≤ d) {κ : ℝ} (hκ : 0 < κ) (b : ℝ) :
    AEMeasurable (fun S : C(ℝ, ℝ) => GMCTilings.pathShift (GMCTilings.firstPassage κ S b) S)
      (GMCTilings.lgfRadialLaw d) :=
  aemeasurable_firstPassageShift_even' hd2 hκ b

end LBMHigherDim
