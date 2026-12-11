import PositiveQMetric.S18.AssemblyNearEvent

/-!
# The ledger's lower bound from the full output event, for signed profiles

`i11_hlower_of_nearEvent` (run e) asks `F ≥ 0` to get `D_{h+F}[K] ≥ D_h[K]`. The paper's
profiles are **signed** (SV-18.17), so that hypothesis fails in general. Membership of `h + F`
in `i11FullOutputEvent2` already contains the drop clause
`D_h[K](x,y) + θ·u(h+F) ≤ D_{h+F}[K](x,y)` (SV-18.20, "(13.29) gives `D[K]_{h+f_Z} ≥ L`").
`i11_hlower_of_fullEvent2` uses it with the near-maximal clause and the Weyl identity
`E_{h+F} = E_h^{e^{ξF}}` and gives the ledger's `hlower`, with no sign condition on `F`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-- **The ledger's lower bound from the full output event** (signed profiles). -/
theorem i11_hlower_of_fullEvent2 (p : Parameters) (D E : Rule p) (h : Distribution p.d)
    (Sel : Distribution p.d → C(unitInterval, Space p.d)) {α : Type*} (f : α → Space p.d → ℝ)
    (U : α → Set (Space p.d)) (Z : Finset α) (F : C(Space p.d, ℝ)) (K : Set (Space p.d))
    (x y : K) (c : ℝ → ℝ) (R θ b c1 : ℝ) (n : ℕ) {C δ L S ξ : ℝ} (hC : 0 ≤ C)
    (hδS : 0 ≤ δ * S)
    (hmem : addFun h F ∈ i11FullOutputEvent2 p D E Sel f U Z F K x y c R θ b c1 n C δ)
    (hθu : 0 ≤ θ * i11RawUnit p c R 0 (addFun h F))
    (hvE : Continuous ((fun z => Real.exp (ξ * F z)) ∘ (E h).toExtMetric.val))
    (hWE : (E (addFun h F)).toExtMetric =
      (E h).toExtMetric.weighted (fun z => Real.exp (ξ * F z)) hvE (fun _ => Real.exp_pos _))
    (hu : i11RawUnit p c R 0 (addFun h F) = S)
    (hLint : (D h).toExtMetric.internal K (x, y) = ENNReal.ofReal L) :
    ENNReal.ofReal (C * L - δ * S) ≤
      (E h).toExtMetric.weightedDistOn (fun z => Real.exp (ξ * F z)) K (x, y) := by
  obtain ⟨⟨⟨-, hdrop⟩, -⟩, hnear⟩ := hmem
  -- the drop clause at `h + F`: `D_h[K] ≤ D_{h+F}[K]`
  have hd : (D (addFun (addFun h F) (-F))).toExtMetric.internal K (x, y) +
      ENNReal.ofReal (θ * i11RawUnit p c R 0 (addFun h F)) ≤
        (D (addFun h F)).toExtMetric.internal K (x, y) := hdrop
  rw [addFun_neg] at hd
  have hge : ENNReal.ofReal L ≤ (D (addFun h F)).toExtMetric.internal K (x, y) :=
    hLint ▸ (le_self_add.trans hd)
  -- the near-maximal clause at `h + F`
  have hn : ENNReal.ofReal C * (D (addFun h F)).toExtMetric.internal K (x, y) ≤
      (E (addFun h F)).toExtMetric.internal K (x, y) +
        ENNReal.ofReal (δ * i11RawUnit p c R 0 (addFun h F)) := hnear
  rw [hWE, ExtMetric.internal_weighted, hu] at hn
  have hCL : ENNReal.ofReal (C * L) ≤
      (E h).toExtMetric.weightedDistOn (fun z => Real.exp (ξ * F z)) K (x, y) +
        ENNReal.ofReal (δ * S) := by
    rw [ENNReal.ofReal_mul hC]
    exact (mul_le_mul' le_rfl hge).trans hn
  rw [ENNReal.ofReal_sub _ hδS]
  exact tsub_le_iff_right.mpr hCL

end PositiveQMetric

#print axioms PositiveQMetric.i11_hlower_of_fullEvent2
