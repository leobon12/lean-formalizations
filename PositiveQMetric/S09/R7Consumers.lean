import PositiveQMetric.S09.R7FieldOneT12
import PositiveQMetric.S12.T12LSWrap

/-!
# Round 7 (integration): the other consumers of field 1 without `convBernstein`

Each theorem below is an existing consumer of `hb : S10yConvBernsteinInputs p` with its proof
term unchanged except that `s10y_vanishingInputs p (s10y_localizedInputs p hb)` (resp.
`asm5_uniformEstimates p hQ hb`, `asm6_xferS11InputsA p hQ hb hs`) is replaced by round 7's
unconditional `s09_vanishingInputs_holds p` (resp. `s09_uniformEstimates_holds p hQ`,
`s09_xferS11InputsA_holds p hQ hs`):

* `s09_xferS11Inputs_holds` ← `s10y_xferS11Inputs`; `s09_asm5_xferS11Inputs_holds` ←
  `asm5_xferS11Inputs` (XFER-1's bundle from Proposition 11.2 in S11's form alone);
* `s09_i05_holds` ← `s10y_i05_holds`; `s09_i06_holds` ← `s10y_i06_holds`;
* `s09_xferS11InputsA_of_I2I8` ← `s10y_xferS11InputsA` (A112); `s09_asm5_xferS11InputsA_holds` ←
  `asm5_xferS11InputsA`;
* `s09_localShell_holds` ← `T12LS.t12ls_localShell_of_fields`;
* `s09_cappedOccupationField_holds` ← `T12LS.t12ls_cappedOccupationField`;
* `s09_fields34_holds` ← `t15conv_fields34`.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.S01

open Assembly Interfaces S11

/-- `s10y_xferS11Inputs` without (9.8). -/
theorem s09_xferS11Inputs_holds (p : Parameters) (hQ : 0 < Q p)
    (hI2 : ∀ ε : ℕ → Scale, Tendsto ε atTop smallScales → Nonempty (S11Prop112 p ε))
    (hI8 : ∀ ε : ℕ → Scale, Tendsto ε atTop smallScales → Nonempty (S11Prop82 p ε)) :
    XferS11Inputs p :=
  s10x_xferS11Inputs_of_vanishing p hQ (s09_vanishingInputs_holds p) hI2 hI8

/-- `asm5_xferS11Inputs` without (9.8): XFER-1's bundle from Proposition 11.2 in S11's form. -/
theorem s09_asm5_xferS11Inputs_holds (p : Parameters) (hQ : 0 < Q p)
    (hI2 : ∀ ε : ℕ → Scale, Tendsto ε atTop smallScales → Nonempty (S11.S11Prop112 p ε)) :
    Interfaces.XferS11Inputs p :=
  s09_xferS11Inputs_holds p hQ hI2 (asm5_xferI8 p)

/-- `s10y_i05_holds` without (9.8): I05 (bounded comparison, pinned) from the exponent statement. -/
theorem s09_i05_holds (p : Parameters) (hQ : 0 < Q p) (exponent : ExponentStatement p) :
    BoundedComparisonStatement p :=
  s10b2_i05_holds_final p hQ exponent (s09_vanishingInputs_holds p)

/-- `s10y_i06_holds` without (9.8): I06 (Theorem 11.1 items 1–3, pinned). -/
theorem s09_i06_holds (p : Parameters) (hQ : 0 < Q p) : QuantitativeOutputStatement p :=
  s10b2_i06_holds_noEnd p hQ (s10b2_inputs_of_vanishing p (s09_vanishingInputs_holds p))

/-- `s10y_xferS11InputsA` (A112) without (9.8). -/
theorem s09_xferS11InputsA_of_I2I8 (p : Parameters) (hQ : 0 < Q p)
    (hI2 : ∀ ε : ℕ → Scale, Tendsto ε atTop smallScales → Nonempty (S11Prop112A p ε))
    (hI8 : ∀ ε : ℕ → Scale, Tendsto ε atTop smallScales → Nonempty (S11Prop82 p ε)) :
    XferS11InputsA p :=
  s10x_xferS11Inputs_of_vanishingA p hQ (s09_vanishingInputs_holds p) hI2 hI8

/-- `asm5_xferS11InputsA` without (9.8): the A-form bundle from Proposition 11.2 in the
allowed-cutoff form alone. -/
theorem s09_asm5_xferS11InputsA_holds (p : Parameters) (hQ : 0 < Q p)
    (hI2 : ∀ ε : ℕ → Scale, Tendsto ε atTop smallScales → Nonempty (S11.S11Prop112A p ε)) :
    Interfaces.XferS11InputsA p :=
  s09_xferS11InputsA_of_I2I8 p hQ hI2 (asm5_xferI8 p)

/-- `T12LS.t12ls_localShell_of_fields` without (9.8): Lemma 12.9, local form, from `stdCapped`. -/
theorem s09_localShell_holds (p : Parameters) (hQ : 0 < Q p) (hs : S11StdCappedInput p) :
    S15.I11LocalShellInput p :=
  T12LS.t12ls_localShell p (s09_xferS11InputsA_holds p hQ hs) hs

/-- `T12LS.t12ls_cappedOccupationField` without (9.8): field `cappedOccupation` from `stdCapped`. -/
theorem s09_cappedOccupationField_holds (p : Parameters) (hQ : 0 < Q p)
    (hs : S11StdCappedInput p) : ASM5CappedOccupationField p :=
  t15conv_cappedOccupationField p (s09_xferS11InputsA_holds p hQ hs) (s09_localShell_holds p hQ hs)

/-- `t15conv_fields34` without (9.8). -/
theorem s09_fields34_holds (p : Parameters) (hQ : 0 < Q p) (hs : S11.S11StdCappedInput p)
    (hL : S15.I11LocalShellInput p) (hcore : T15ConvCoreMomentsField p)
    (hbdry : T15ConvBoundarySpanField p) :
    ASM5CappedSpanField p ∧ ASM5CappedOccupationField p :=
  ⟨t15conv_cappedSpanField p (s09_xferS11InputsA_holds p hQ hs) hcore hbdry,
    t15conv_cappedOccupationField p (s09_xferS11InputsA_holds p hQ hs) hL⟩

end PositiveQMetric.S01

#print axioms PositiveQMetric.S01.s09_xferS11Inputs_holds
#print axioms PositiveQMetric.S01.s09_asm5_xferS11Inputs_holds
#print axioms PositiveQMetric.S01.s09_i05_holds
#print axioms PositiveQMetric.S01.s09_i06_holds
#print axioms PositiveQMetric.S01.s09_xferS11InputsA_of_I2I8
#print axioms PositiveQMetric.S01.s09_asm5_xferS11InputsA_holds
#print axioms PositiveQMetric.S01.s09_localShell_holds
#print axioms PositiveQMetric.S01.s09_cappedOccupationField_holds
#print axioms PositiveQMetric.S01.s09_fields34_holds
