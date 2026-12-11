import PositiveQMetric.S21.ShellQuantileCanonical
import PositiveQMetric.S09.R7FieldOneT12
import PositiveQMetric.S09.R7FieldOneT12Three
import PositiveQMetric.S10.LimitStdCore

/-!
# X-ShellQ, field 4 under `0 < Q p` alone

`XferS11InputsA p` holds under `0 < Q p` (`s21sq_xferA_of_pos`, the project's proved chain
`s09_uniformEstimates_holds` → `s09_pinnedCore_holds` → `s10f_stdCappedInput_of_pinnedCore` →
`s09_xferS11InputsA_holds`), so D3a's `hmac` holds for every canonical rule with a rescaling profile
(`s21_macroShell_canonical`) and, through the record's upper comparison, for its competitor
(`s21_macroShell_canonical_of_upper`). Leaf file: it imports the §9 chain.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open Assembly Interfaces S11

/-- `XferS11InputsA p` under `0 < Q p` alone. -/
theorem s21sq_xferA_of_pos (p : Parameters) (hQ : 0 < Q p) : XferS11InputsA p := by
  have : NeZero p.d := ⟨by have := p.dimension; omega⟩
  have est : UniformEstimates p := _root_.PositiveQMetric.s09_uniformEstimates_holds p hQ
  exact _root_.PositiveQMetric.S01.s09_xferS11InputsA_holds p hQ
    (s10f_stdCappedInput_of_pinnedCore p est (_root_.PositiveQMetric.S01.s09_pinnedCore_holds p hQ))

/-- **D3a's `hmac` in field 4's unit under `0 < Q p` alone.** -/
theorem s21_macroShell_canonical (p : Parameters) (hQ : 0 < Q p) {E : Rule p} {c : ℝ → ℝ}
    (hc : I11RescalingProfile p E c) :
    ∀ q : ℝ, 0 < q → ∃ ℓ : ℝ, 0 < ℓ ∧ ∀ R : ℝ, 0 < R →
      i11Law p {h | ¬ ∀ a c' : Space p.d, cubicalRadius a = 11 * R / 8 →
        cubicalRadius c' = 13 * R / 8 →
        ENNReal.ofReal (ℓ * i11RawUnit p c R 0 h) ≤ i11Metric E h (a, c')} ≤
        ENNReal.ofReal q :=
  s21_macroShell_canonicalA (s21sq_xferA_of_pos p hQ) hc

/-- **D3a's `hmac` for the competitor `D` of field 4's record under `0 < Q p` alone**, through
`UpperConst (i11Law p) (i11Metric D) (i11Metric E) C`. -/
theorem s21_macroShell_canonical_of_upper (p : Parameters) (hQ : 0 < Q p) {D E : Rule p}
    {c : ℝ → ℝ} (hc : I11RescalingProfile p E c) {C : ℝ} (hC : 0 < C)
    (hup : UpperConst (i11Law p) (i11Metric D) (i11Metric E) C) :
    ∀ q : ℝ, 0 < q → ∃ ℓ : ℝ, 0 < ℓ ∧ ∀ R : ℝ, 0 < R →
      i11Law p {h | ¬ ∀ a c' : Space p.d, cubicalRadius a = 11 * R / 8 →
        cubicalRadius c' = 13 * R / 8 →
        ENNReal.ofReal (ℓ * i11RawUnit p c R 0 h) ≤ i11Metric D h (a, c')} ≤
        ENNReal.ofReal q :=
  s21_macroShell_canonicalA_of_upper (s21sq_xferA_of_pos p hQ) hc hC hup

end PositiveQMetric

#print axioms PositiveQMetric.s21sq_xferA_of_pos
#print axioms PositiveQMetric.s21_macroShell_canonical
#print axioms PositiveQMetric.s21_macroShell_canonical_of_upper
