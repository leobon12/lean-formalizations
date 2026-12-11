import PositiveQMetric.S21.T21R2
import PositiveQMetric.Interfaces.I15S21Xfer

/-! Scratch check (T21-R2): `t21r2_localSublevel` discharges the `S21LocalSublevelInput` conjunct of
IF-15's `I15S21SublevelD3Inputs` / `I15S21SublevelInputs`, so `strongRigidity` follows without it. -/

set_option autoImplicit false
noncomputable section
namespace PositiveQMetric.Interfaces
open Assembly

theorem t21r2_i15_sublevel_d3_xferA (p : Parameters) (hd3 : p.d ≤ 3) (xfer : XferS11InputsA p)
    (hin : ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → Normalized Ecan →
      I15StrongProfileDenseInput p Ecan (i15PowerProfile p) ∧
      ∀ Dcomp : Rule p, Strong p Dcomp → ∀ C : ℝ, I15OptimalConstant p Ecan Dcomp C →
        ∀ τ, 0 < HigherDimLQGMetric.normLGFLaw p.d (i15S21Template p Ecan Dcomp C τ) →
          I15S21SublevelD3 p Ecan Dcomp C) :
    StrongRigidityStatement p :=
  i15_holds_s21_sublevel_d3_xferA p hd3 xfer fun Ecan hC hS hN =>
    ⟨(hin Ecan hC hS hN).1, t21r2_localSublevel p Ecan hC hS, (hin Ecan hC hS hN).2⟩

theorem t21r2_i15_sublevel_xferA (p : Parameters) (xfer : XferS11InputsA p)
    (hin : ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → Normalized Ecan →
      I15StrongProfileDenseInput p Ecan (i15PowerProfile p) ∧
      ∀ Dcomp : Rule p, Strong p Dcomp → ∀ C : ℝ, I15OptimalConstant p Ecan Dcomp C →
        ∀ τ, 0 < HigherDimLQGMetric.normLGFLaw p.d (i15S21Template p Ecan Dcomp C τ) →
          I15S21Sublevel p Ecan Dcomp C) :
    StrongRigidityStatement p :=
  i15_holds_s21_sublevel_xferA p xfer fun Ecan hC hS hN =>
    ⟨(hin Ecan hC hS hN).1, t21r2_localSublevel p Ecan hC hS, (hin Ecan hC hS hN).2⟩

/-- The `hsub` hypothesis of `s21_theorem12_actual_sublevel(_d3)`, verbatim. -/
example (p : Parameters) :
    ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → S21LocalSublevelInput p Ecan :=
  t21r2_localSublevel p

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.t21r2_i15_sublevel_d3_xferA
#print axioms PositiveQMetric.Interfaces.t21r2_i15_sublevel_xferA
