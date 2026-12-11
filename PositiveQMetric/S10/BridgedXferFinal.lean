import PositiveQMetric.S10.BridgedXfer
import PositiveQMetric.S10.OrderedLemma101

/-!
# XFER-1's `XferS11Inputs p` from the landed §§5–10 results

Packet PR-SV-10 (round 3). The headline theorem `s10x_xferS11Inputs_final`:

* `I1, I2c, I3` (Theorem 11.1(1)–(3) in S11's pinned forms): `BridgedXfer.lean`, from I06's
  `UniformEstimates`, which comes from PR-SV-10-B2's `S10B2LocalInputs`;
* `S10B2LocalInputs p` itself from `S10xLocalizedInputs p` (`OrderedLemma101.lean`), with
  B2's finding F1 repaired. SV-10.1 is now proved in the paper's order (`s10o_fixed_deletion_at`):
  the shell radius `R = 2^{k₁}` is fixed by the kernel and mollifier supports, and the crossing
  level `p₀` is then chosen below every smallness threshold;
* `I2` (Proposition 11.2 in S11's form `S11Prop112`) and `I8` (Proposition 8.2 / Theorem
  11.1(4) in S11's form `S11Prop82`) are carried; see the report for what each needs.

Remaining named inputs: `S10xLocalizedInputs p` (the localized menus of SV-10.4 and
Proposition 9.3 / (9.8) for the convolution objective on them), `I2`, `I8`.
-/

set_option autoImplicit false

noncomputable section

open Filter

namespace PositiveQMetric

open Assembly Interfaces S11

/-- **`Interfaces.XferS11Inputs p` from the landed results.** Theorem 11.1(1)–(3) in pinned units
are proved from the localized inputs of SV-10.4/SV-10.6 (`S10xLocalizedInputs`); Proposition 11.2
and Proposition 8.2 in S11's every-sample forms are carried. -/
theorem s10x_xferS11Inputs_final (p : Parameters) (hQ : 0 < Q p)
    (hloc : S10xLocalizedInputs p)
    (hI2 : ∀ ε : ℕ → Scale, Tendsto ε atTop smallScales → Nonempty (S11Prop112 p ε))
    (hI8 : ∀ ε : ℕ → Scale, Tendsto ε atTop smallScales → Nonempty (S11Prop82 p ε)) :
    XferS11Inputs p :=
  s10x_xferS11Inputs p hQ (s10x_localInputs p hloc) hI2 hI8

/-- **Theorem 11.1(1)–(3) in S11's pinned forms from the localized inputs alone.** -/
theorem s10x_theorem_11_1_S11_final (p : Parameters) (hQ : 0 < Q p)
    (hloc : S10xLocalizedInputs p) :
    S11NormalizerRatioLFPP p ∧ S11InverseCrossingLFPP p ∧ S11InternalPointMomentLFPP p :=
  s10x_theorem_11_1_S11 p hQ (s10x_localInputs p hloc)

/-- `UniformEstimates p` (Theorem 11.1 items 1–3, pinned) from PR-SV-10-B2's SV-10.6 output
`S10B2VanishingInputs p` (the vanishing bridge at a crossing-shell radius chosen per kernel),
through B2's `s10b2_inputs_of_vanishing` and `s10b2_i06Section10Input_noEnd`. -/
theorem s10x_uniformEstimates_of_vanishing (p : Parameters) (hQ : 0 < Q p)
    (hvan : S10B2VanishingInputs p) : UniformEstimates p := by
  obtain ⟨hI, hF, hInv, hE⟩ := i06_inputs_of_stationary p
    (i06_stationaryOutput_of_s10 p hQ (i02_exponent p)
      (s10b2_i06Section10Input_noEnd p (s10b2_inputs_of_vanishing p hvan)))
  exact s10x_uniformEstimates_of_pinned p hI hF hInv hE

/-- **`Interfaces.XferS11Inputs p` from the SV-10.6 output** (alternative to
`s10x_xferS11Inputs_final`, avoiding B2's localized bundle): `I1, I2c, I3` from
`S10B2VanishingInputs p`; `I2`, `I8` carried. -/
theorem s10x_xferS11Inputs_of_vanishing (p : Parameters) (hQ : 0 < Q p)
    (hvan : S10B2VanishingInputs p)
    (hI2 : ∀ ε : ℕ → Scale, Tendsto ε atTop smallScales → Nonempty (S11Prop112 p ε))
    (hI8 : ∀ ε : ℕ → Scale, Tendsto ε atTop smallScales → Nonempty (S11Prop82 p ε)) :
    XferS11Inputs p := by
  have hU := s10x_uniformEstimates_of_vanishing p hQ hvan
  exact ⟨hQ, s10x_normalizerRatio p hU, s10x_inverseCrossing p hU, s10x_internalPointMoment p hU,
    hI2, hI8⟩

end PositiveQMetric

#print axioms PositiveQMetric.s10x_xferS11Inputs_final
#print axioms PositiveQMetric.s10x_theorem_11_1_S11_final
#print axioms PositiveQMetric.s10x_uniformEstimates_of_vanishing
#print axioms PositiveQMetric.s10x_xferS11Inputs_of_vanishing
