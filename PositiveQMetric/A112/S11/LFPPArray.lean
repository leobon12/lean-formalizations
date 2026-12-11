import PositiveQMetric.S11.LFPPArray
import PositiveQMetric.S11.Prop112Allowed

/-! PR-SV-11 round 8 (ruling Q27): the declarations of `PositiveQMetric.S11.LFPPArray` that depend on
`S11Prop112`, restated for the allowed-cutoff form `S11Prop112A` (suffix `A`). Generated
copy; proofs unchanged except for the renaming. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric.S11

open Assembly

local instance instA112_LFPPArray_1 {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] : MeasurableSpace (Appendix.EpigraphFun X) := borel _

section Indices
variable {d : ℕ} {Core : Type}

end Indices

variable (p : Parameters) (ε : ℕ → Scale)

/-- The success bit coordinate. -/
def lfppBitA (I2 : S11Prop112A p ε) (θ : ℕ → I2.Θ) (M : ℕ → ℝ) (n : ℕ)
    (A : S11AnnularIndex p.d) (h : Distribution p.d) : Bool :=
  I2.bit (θ (Nat.unpair A.2.2).1) (M (Nat.unpair A.2.2).1) n A.1 (Nat.unpair A.2.2).2 h

/-- The whole enhanced array at cutoff `ε n`, as a function of its own field sample. -/
def lfppArrayA (I2 : S11Prop112A p ε) (I8 : S11Prop82 p ε) (θ : ℕ → I2.Θ) (M : ℕ → ℝ) (n : ℕ)
    (h : S11FieldModel p.d) : S11EnhancedArray p.d I8.Core
  | .inl () => h
  | .inr (.inl s) => lfppScalar p ε I8 n h s
  | .inr (.inr (.inl A)) => lfppBitA p ε I2 θ M n A h
  | .inr (.inr (.inr ())) => epiVal p (ε n) h

theorem measurable_lfppArrayA (I2 : S11Prop112A p ε) (I8 : S11Prop82 p ε) (θ : ℕ → I2.Θ)
    (M : ℕ → ℝ) (n : ℕ) : Measurable (lfppArrayA p ε I2 I8 θ M n) := by
  refine measurable_pi_iff.mpr fun i => ?_
  rcases i with ⟨⟩ | s | A | ⟨⟩
  · exact measurable_id
  · exact measurable_lfppScalar p ε I8 n s
  · exact I2.measurable_bit _ _ n _ _
  · exact measurable_epiVal p (ε n)

theorem lfppArray_fieldA (I2 : S11Prop112A p ε) (I8 : S11Prop82 p ε) (θ : ℕ → I2.Θ)
    (M : ℕ → ℝ) (n : ℕ) (h : S11FieldModel p.d) :
    lfppArrayA p ε I2 I8 θ M n h (.inl ()) = h := rfl

@[simp] theorem lfppArray_bitA (I2 : S11Prop112A p ε) (I8 : S11Prop82 p ε) (θ : ℕ → I2.Θ)
    (M : ℕ → ℝ) (n : ℕ) (h : S11FieldModel p.d) (k : ℕ) (z : Fin p.d → ℚ) (m : ℕ) :
    lfppArrayA p ε I2 I8 θ M n h (bitIdx k z m) = I2.bit (θ k) (M k) n z m h := by
  simp only [lfppArrayA, bitIdx, lfppBitA, Nat.unpair_pair]
  rfl

end PositiveQMetric.S11

