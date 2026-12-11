import PositiveQMetric.S10.BridgedXferFinal

/-!
# `XferS11Inputs.I8` from the empty core family

`S11Prop82 p ε` (S11's import of Proposition 8.2 / Theorem 11.1(4)) asks for a *countable family*
of core annuli with their factors, masses, moments and network estimates. Every field is
quantified over the core index, and nothing requires the family to be nonempty. So the empty
family (`Core := Empty`) satisfies it (`s11Prop82_empty`), as PR-SV-10c3 found.

This discharges `XferS11Inputs.I8` (`s11_xferS11Inputs_I8_free`). The real content of
Proposition 8.2 is not lost: it is required where it is used.

* S11 uses `I8` only to retain the core masses in the enhanced array and to state Lemma 12.9's
  common-mass clause *for the cores of the given family* (`S11Realization.commonMass`,
  `S11LFPPCoupling.realizationAt_core`). With the empty family these statements are vacuous, and
  every other S11 result is unchanged.
* The consumers that need real cores state that requirement separately, as named hypotheses on
  the family:
  * S13's `SmallCoreCoefficientInput I8` (cores with arbitrarily small limiting factor, for
    `lfpp_eq13_1_small`, (13.1) with coefficient `ε`);
  * S13's `CoreMassAllMomentsInput I8` (for `lfpp_sv13_2_allMoments`);
  * downstream, S15's `CanonicalCoreMomentsInput` ((13.1) moments for canonical metrics, SV-15.14).
  None of them is a field of `XferS11Inputs`, and the Theorem 1.2 chain through `XferS11Inputs`
  does not use nonempty cores.
-/

set_option autoImplicit false

noncomputable section

open Filter

namespace PositiveQMetric.S11

open Assembly

/-- **The empty core family satisfies `S11Prop82`.** -/
def s11Prop82_empty (p : Parameters) (ε : ℕ → Scale) : S11Prop82 p ε where
  Core := Empty
  countable := inferInstance
  I := Empty.elim
  O := Empty.elim
  Ipre := Empty.elim
  Opre := Empty.elim
  hIbuffer := fun c => c.elim
  hObuffer := fun c => c.elim
  hIOpre := fun c => c.elim
  K := Empty.elim
  compact := fun c => c.elim
  α := Empty.elim
  αlim := Empty.elim
  tendsto_α := fun c => c.elim
  αlim_lt := fun c => c.elim
  mass := Empty.elim
  measurable_mass := fun c => c.elim
  mass_moment := fun c => c.elim
  network := fun c => c.elim

/-- `XferS11Inputs.I8` holds along every cutoff sequence. -/
theorem s11Prop82_nonempty (p : Parameters) (ε : ℕ → Scale) (_ : Tendsto ε atTop smallScales) :
    Nonempty (S11Prop82 p ε) :=
  ⟨s11Prop82_empty p ε⟩

/-- **`s10x_xferS11Inputs_final` with `I8` discharged.** `Interfaces.XferS11Inputs p` from `0 < Q`,
the localized inputs of SV-10.4/SV-10.6 and Proposition 11.2 in S11's form. -/
theorem s11_xferS11Inputs_I8_free (p : Parameters) (hQ : 0 < Q p)
    (hloc : S10xLocalizedInputs p)
    (hI2 : ∀ ε : ℕ → Scale, Tendsto ε atTop smallScales → Nonempty (S11Prop112 p ε)) :
    Interfaces.XferS11Inputs p :=
  s10x_xferS11Inputs_final p hQ hloc hI2 (s11Prop82_nonempty p)

/-- **`s10x_xferS11Inputs_of_vanishing` with `I8` discharged.** -/
theorem s11_xferS11Inputs_of_vanishing_I8_free (p : Parameters) (hQ : 0 < Q p)
    (hvan : S10B2VanishingInputs p)
    (hI2 : ∀ ε : ℕ → Scale, Tendsto ε atTop smallScales → Nonempty (S11Prop112 p ε)) :
    Interfaces.XferS11Inputs p :=
  s10x_xferS11Inputs_of_vanishing p hQ hvan hI2 (s11Prop82_nonempty p)

end PositiveQMetric.S11

#print axioms PositiveQMetric.S11.s11Prop82_nonempty
#print axioms PositiveQMetric.S11.s11_xferS11Inputs_I8_free
#print axioms PositiveQMetric.S11.s11_xferS11Inputs_of_vanishing_I8_free
