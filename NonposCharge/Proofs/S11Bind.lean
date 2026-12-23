import NonposCharge.Proofs.S11BindMain
import NonposCharge.Proofs.S11Res
import NonposCharge.Proofs.S11Sol
import NonposCharge.Proofs.S11Fin
import NonposCharge.Proofs.S09StaMark

/-!
# Proposition 11.13 (`prop:binding`)

The proposition, from `binding_of_inputs` and the lemmas `restoration`, `contact_solid_slab`, `finite_points`, `mark_shape`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}
variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ}

/-- **Proposition 11.13** (`prop:binding`), existence of a binding profile. -/
theorem exists_binding_profile (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {b₀ : ℕ} (hb₀ : IsBaseShift K b₀) {v : ℕ → TestNoise d}
    (hv : IsProfileList K ξ b₀ v) {C₇ : ℝ} (hC₇ : 1 ≤ C₇) (κ : ℕ → PosReal) (η : ℕ → Space d → ℝ) (D E : ExtMetric (Space d)) {L₅ J₅ L : ℕ}
    (hreg : IsRegularTriple ξ (charge K ξ) C₇ κ η D E L₅ J₅) (hcert : Certified ξ (charge K ξ) L ⊤ η D E) {AP ε₀ ell0 : ℝ} (hAP : 1 ≤ AP)
    (hε₀ : ε₀ ∈ Ioo (0 : ℝ) 1) (hell : IsCrossConst d ξ (charge K ξ) L ell0) {T₀ : ℝ} {P₀ : ℝ → Space d} (hP : InLevelClass D AP T₀ P₀) :
    ∃ (i : ℕ) (c b : ℝ), c ∈ Ioo (0 : ℝ) 1 ∧ 0 < b ∧ IsBinding ξ ((v i).T K) c b (1 / 2 * ε₀) D E ∧
      ∃ (A Ap V Vp : Set (Space d)) (lam mu : ℚ), IsProfileData A Ap V Vp lam mu ∧ IsProfile K ξ b₀ A Ap V Vp lam mu (v i) ∧
        ENNReal.ofReal (7 / 8 * ell0) ≤ volume {s | s ∈ Icc 0 T₀ ∧ P₀ s ∈ interior A} ∧ (lam : ℝ) ≤ 1 / 4 := 
  Bind.exists_binding_profile_of_inputs @restoration @contact_solid_slab @finite_points @mark_shape hd hξ hq hb₀ hv hC₇ κ η D E hreg hcert hAP hε₀ hell hP

end NonposCharge.Proofs
