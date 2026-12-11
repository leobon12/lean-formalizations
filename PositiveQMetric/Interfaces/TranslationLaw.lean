import PositiveQMetric.Interfaces.TranslationLawCanonical
import PositiveQMetric.Interfaces.I11Inputs

/-!
# TRANS-1: the joint translation law of canonical pairs (`S18BufferedTranslationInput`)

SV-18.11 (Proposition 13.31's proof, paper text lines 4173–4233): "Translation of the normalized
local pair uses the joint translation law inherited from the LFPP construction (or exact strong
covariance), with the common pinning scalar removed." SV-18.2 uses it to move a
positive-probability buffered witness to centre `0`.

For canonical rules `D, E` (no `PreStrong`, no exact covariance, no section input) and every raw
profile `c`, the buffered-witness event at centre `z` with the raw unit `s_R(z) = c_R e^{ξ h_R(z)}`
has the same `normLGFLaw`-probability as at centre `0` (`tl_witnessEvent_translate_eq`, every
`z ∈ ℝ^d`). This is `S18BufferedTranslationInput` (`tl_bufferedTranslation_canonical`), hence
`I11BufferedTranslationInput` in both orders (`tl_i11BufferedTranslationInput_both`).

Proof. Write `T_v h = h(·+v) − h_1(v)`. Almost surely (`tl_canonical_shift`, both rules)
`D_h(x+v, y+v) = e^{ξ h_1(v)} D_{T_v h}(x,y)`, the same for `E`, and
`s_R(w)[h] = e^{ξ h_1(v)} s_R(w − v)[T_v h]` (`tl_ae_sphereAvg_shift`). The common factor
`e^{ξ h_1(v)}` is removed by rescaling time (`tl_bufferedWitness_translate`), so a witness at `w`
for `h` is a witness at `w − v` for `T_v h`. As `T_v` preserves the law, `μ(A_w) ≤ μ(T_v⁻¹ A_{w−v})
≤ (μ.map T_v)(A_{w−v}) = μ(A_{w−v})`; no measurability of the witness event is needed. Applying
this with `(w,v) = (z,z)` and `(0,−z)` gives equality. Radii `R ≤ 0` carry no witness.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.Interfaces

open Assembly

/-- The buffered-witness event of the pair `(D,E)` in the capped constraint at centre `w`,
radius `R`, with the raw unit `c_R e^{ξ h_R(w)}` (`i11RawUnit`). -/
def tlWitnessEvent (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (w : Space p.d)
    (R cc aBuf ABuf ρBuf ρEnd : ℝ) : Set (Distribution p.d) :=
  {h | BufferedWitness (i11Metric D h) (i11Metric E h) (cappedConstraint w R) cc
    (i11RawUnit p c R w h) aBuf ABuf ρBuf ρEnd}

/-- **One translation step.** If `w' + v = w`, the witness event at `w` has at most the
probability of the witness event at `w'`. -/
theorem tl_witnessEvent_le (p : Parameters) {D E : Rule p} (hD : Canonical p D)
    (hE : Canonical p E) (c : ℝ → ℝ) {w w' v : Space p.d} (hw : w' + v = w)
    (R cc aBuf ABuf ρBuf ρEnd : ℝ) :
    i11Law p (tlWitnessEvent p D E c w R cc aBuf ABuf ρBuf ρEnd) ≤
      i11Law p (tlWitnessEvent p D E c w' R cc aBuf ABuf ρBuf ρEnd) := by
  rcases le_or_gt R 0 with hR | hR
  · have hempty : tlWitnessEvent p D E c w R cc aBuf ABuf ρBuf ρEnd = ∅ := by
      ext h
      simp only [tlWitnessEvent, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact tl_not_bufferedWitness_nonpos hR
    rw [hempty, measure_empty]
    exact zero_le
  have hsub : ∀ᵐ h ∂i11Law p, h ∈ tlWitnessEvent p D E c w R cc aBuf ABuf ρBuf ρEnd →
      h ∈ tlShift v ⁻¹' tlWitnessEvent p D E c w' R cc aBuf ABuf ρBuf ρEnd := by
    filter_upwards [tl_canonical_shift p hD v, tl_canonical_shift p hE v,
      tl_ae_sphereAvg_shift p v w hR] with h hDh hEh hu hW
    have hw' : w - v = w' := by rw [← hw, add_sub_cancel_right]
    have hunit : i11RawUnit p c R w h =
        Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h 1 v) *
          i11RawUnit p c R w' (tlShift v h) := by
      unfold i11RawUnit
      rw [hu, hw', mul_add, Real.exp_add]
      ring
    have hK : cappedConstraint w R = (Equiv.addRight v) '' cappedConstraint w' R := by
      rw [tl_addRight_image_cappedConstraint, hw]
    change BufferedWitness (i11Metric D h) (i11Metric E h) (cappedConstraint w R) cc
      (i11RawUnit p c R w h) aBuf ABuf ρBuf ρEnd at hW
    rw [hunit, hK] at hW
    exact tl_bufferedWitness_translate (i11Metric D h) (i11Metric E h)
      (i11Metric D (tlShift v h)) (i11Metric E (tlShift v h)) v (cappedConstraint w' R)
      (Real.exp_pos _) (fun x y => hDh x y) (fun x y => hEh x y) hW
  calc i11Law p (tlWitnessEvent p D E c w R cc aBuf ABuf ρBuf ρEnd)
      ≤ i11Law p (tlShift v ⁻¹' tlWitnessEvent p D E c w' R cc aBuf ABuf ρBuf ρEnd) :=
        measure_mono_ae hsub
    _ ≤ (i11Law p).map (tlShift v) (tlWitnessEvent p D E c w' R cc aBuf ABuf ρBuf ρEnd) :=
        Measure.le_map_apply (tl_measurable_shift v).aemeasurable _
    _ = i11Law p (tlWitnessEvent p D E c w' R cc aBuf ABuf ρBuf ρEnd) := by
        rw [tl_map_shift p v]

/-- **The translation law at every centre.** For canonical `D, E`, every raw profile `c` and
every `z ∈ ℝ^d`, the buffered-witness event at centre `z` with unit `c_R e^{ξ h_R(z)}` has the
same probability as at centre `0` with unit `c_R e^{ξ h_R(0)}`. -/
theorem tl_witnessEvent_translate_eq (p : Parameters) {D E : Rule p} (hD : Canonical p D)
    (hE : Canonical p E) (c : ℝ → ℝ) (z : Space p.d) (R cc aBuf ABuf ρBuf ρEnd : ℝ) :
    i11Law p (tlWitnessEvent p D E c z R cc aBuf ABuf ρBuf ρEnd) =
      i11Law p (tlWitnessEvent p D E c 0 R cc aBuf ABuf ρBuf ρEnd) :=
  le_antisymm (tl_witnessEvent_le p hD hE c (zero_add z) R cc aBuf ABuf ρBuf ρEnd)
    (tl_witnessEvent_le p hD hE c (add_neg_cancel z) R cc aBuf ABuf ρBuf ρEnd)

/-- **`S18BufferedTranslationInput` for canonical pairs** (SV-18.11), on the pinned law with the
raw unit of §13, for every raw profile `c`. -/
theorem tl_bufferedTranslation_canonical (p : Parameters) {D E : Rule p} (hD : Canonical p D)
    (hE : Canonical p E) (c : ℝ → ℝ) :
    S18BufferedTranslationInput (i11Law p) (i11Metric D) (i11Metric E) (i11RawUnit p c) :=
  fun r R cc aBuf ABuf ρBuf ρEnd =>
    tl_witnessEvent_translate_eq p hD hE c (HigherDimLFPP.ratPt r) R cc aBuf ABuf ρBuf ρEnd

/-- **`I11BufferedTranslationInput` for canonical pairs.** -/
theorem tl_i11BufferedTranslationInput (p : Parameters) {D E : Rule p} (hD : Canonical p D)
    (hE : Canonical p E) (c : ℝ → ℝ) : I11BufferedTranslationInput p D E c :=
  tl_bufferedTranslation_canonical p hD hE c

/-- Both orders of a canonical pair, as `I11PairInputs` consumes them. -/
theorem tl_i11BufferedTranslationInput_both (p : Parameters) {D E : Rule p}
    (hD : Canonical p D) (hE : Canonical p E) (c : ℝ → ℝ) :
    I11BufferedTranslationInput p D E c ∧ I11BufferedTranslationInput p E D c :=
  ⟨tl_i11BufferedTranslationInput p hD hE c, tl_i11BufferedTranslationInput p hE hD c⟩

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.tl_witnessEvent_translate_eq
#print axioms PositiveQMetric.Interfaces.tl_bufferedTranslation_canonical
#print axioms PositiveQMetric.Interfaces.tl_i11BufferedTranslationInput
#print axioms PositiveQMetric.Interfaces.tl_i11BufferedTranslationInput_both
