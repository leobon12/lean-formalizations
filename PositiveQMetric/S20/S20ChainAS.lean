import PositiveQMetric.S18.T18PDbClose
import PositiveQMetric.A112.Interfaces.TransferInputs
import PositiveQMetric.S16.Unconditional
import PositiveQMetric.Interfaces.I11Close

/-!
# S20-Chain: the almost-sure sample inputs of §20 for a canonical rule

The per-sample inputs that §20's chain (Propositions 13.40 and 13.42) reads from the canonical
metric, each proved almost surely for every canonical (and, where needed, strong) rule from
`0 < Q p` alone, through the proved transfer bundle `XferS11InputsA p` (`t18pdbc_xferA`):

* `BoundedPathGermAccessInput` (Lemma 12.10, SV-11.23; feeds `GermAccessInput` by
  `germAccessInput_of_boundedPathGermAccess`): `s20ch_ae_germ`;
* `LocalIntrinsicRationalDensityInput` (Proposition 12.7): `s20ch_ae_intrinsicDensity`;
* `S16LocalRationalDensityInput` (Proposition 12.7, SV-11.16): `s20ch_ae_density16`;
* `S18UnitSpeedGeodesicInput` (Proposition 12.7, from bounded balls and the length property,
  `i11_unitSpeedGeodesic_of_balls`): `s20ch_ae_unitSpeedGeodesic`;
* `S16RationalBufferedBoxInput` (SV-12.2 in the form of SV-16): from Corollary 12.12's
  finiteness of internal distances between deterministic points of a deterministic connected open
  set (`I10DeterministicPointFinitenessInput_holdsA`) on the countably many rational boxes:
  `s20ch_ae_rationalBufferedBox`.

`s20ch_ae_sample` bundles the four inputs of `s20_ae_protected_trees`'s `hsample`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
open HigherDimLFPP.DGZ (obox cbox)

namespace PositiveQMetric

open Assembly Interfaces

variable {p : Parameters}

/-- Lemma 12.10 (SV-11.23) for every canonical rule, almost surely. -/
theorem s20ch_ae_germ (H : XferS11InputsA p) {E : Rule p} (hcan : Canonical p E) :
    ∀ᵐ g ∂(HigherDimLQGMetric.normLGFLaw p.d), BoundedPathGermAccessInput (E g).toExtMetric :=
  xfer_canonical_of_realization'A H hcan
    (Q := fun _ M => BoundedPathGermAccessInput M.toExtMetric)
    fun _ ρ => ρ.s16_boundedPathGermAccess p.dimension

/-- Proposition 12.7's local intrinsic rational density for every canonical rule. -/
theorem s20ch_ae_intrinsicDensity (H : XferS11InputsA p) {E : Rule p} (hcan : Canonical p E) :
    ∀ᵐ g ∂(HigherDimLQGMetric.normLGFLaw p.d),
      LocalIntrinsicRationalDensityInput (E g).toExtMetric :=
  xfer_ae_localIntrinsicRationalDensityA H hcan

/-- SV-11.16 in S16's form, for every canonical rule. -/
theorem s20ch_ae_density16 (H : XferS11InputsA p) {E : Rule p} (hcan : Canonical p E) :
    ∀ᵐ g ∂(HigherDimLQGMetric.normLGFLaw p.d), S16LocalRationalDensityInput (E g).toExtMetric :=
  xfer_canonical_of_realization'A H hcan
    (Q := fun _ M => S16LocalRationalDensityInput M.toExtMetric)
    fun _ ρ => ρ.s16_density (xfer_dim_pos p)

/-- Unit-speed geodesics for every canonical rule (bounded balls and the length property). -/
theorem s20ch_ae_unitSpeedGeodesic (H : XferS11InputsA p) {E : Rule p} (hcan : Canonical p E)
    (hpre : PreStrong p E) :
    ∀ᵐ g ∂(HigherDimLQGMetric.normLGFLaw p.d), S18UnitSpeedGeodesicInput (E g).toExtMetric := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, -, hplus⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  filter_upwards [I13CanonicalBoundedBallsInput_holdsA H E hcan,
    hpre.length (HigherDimLQGMetric.normLGFLaw p.d) id hplus] with g hB hL
  exact i11_unitSpeedGeodesic_of_balls (E g) hL hB

/-- An open sup-norm box of positive radius is connected. -/
theorem s20ch_isConnected_obox (c : Space p.d) {r : ℝ} (hr : 0 < r) :
    IsConnected (obox c r) :=
  (HigherDimLFPP.DGZ.convex_obox c r).isConnected ⟨c, HigherDimLFPP.DGZ.mem_obox_self c hr⟩

/-- **SV-12.2 in SV-16's form for every canonical rule, almost surely.** Rational points of a
rational open box are joined by a finite-length path inside the closed box of twice the radius.
Proof: Corollary 12.12 (`I10DeterministicPointFinitenessInput_holdsA`) gives, for each of the
countably many rational data, almost surely a finite internal distance in the open doubled box. -/
theorem s20ch_ae_rationalBufferedBox (H : XferS11InputsA p) {E : Rule p} (hcan : Canonical p E) :
    ∀ᵐ g ∂(HigherDimLQGMetric.normLGFLaw p.d), S16RationalBufferedBoxInput (E g).toExtMetric := by
  have hfin := I10DeterministicPointFinitenessInput_holdsA H
  have hall : ∀ᵐ g ∂(HigherDimLQGMetric.normLGFLaw p.d),
      ∀ t : (Fin p.d → ℚ) × ℚ × (Fin p.d → ℚ) × (Fin p.d → ℚ),
        0 < t.2.1 → HigherDimLFPP.ratPt t.2.2.1 ∈ obox (HigherDimLFPP.ratPt t.1) t.2.1 →
        HigherDimLFPP.ratPt t.2.2.2 ∈ obox (HigherDimLFPP.ratPt t.1) t.2.1 →
        internal (E g) (obox (HigherDimLFPP.ratPt t.1) (2 * (t.2.1 : ℝ)))
          (HigherDimLFPP.ratPt t.2.2.1) (HigherDimLFPP.ratPt t.2.2.2) < ∞ := by
    rw [ae_all_iff]
    intro t
    by_cases hr : (0 : ℝ) < t.2.1
    · by_cases hp : HigherDimLFPP.ratPt t.2.2.1 ∈ obox (HigherDimLFPP.ratPt t.1) t.2.1
      · by_cases hq : HigherDimLFPP.ratPt t.2.2.2 ∈ obox (HigherDimLFPP.ratPt t.1) t.2.1
        · have hsub : obox (HigherDimLFPP.ratPt t.1) (t.2.1 : ℝ) ⊆
              obox (HigherDimLFPP.ratPt t.1) (2 * (t.2.1 : ℝ)) := fun x hx i =>
            (hx i).trans_le (by linarith)
          let U : TopologicalSpace.Opens (Space p.d) :=
            ⟨obox (HigherDimLFPP.ratPt t.1) (2 * (t.2.1 : ℝ)), HigherDimLFPP.DGZ.isOpen_obox _ _⟩
          have h := hfin E hcan U (s20ch_isConnected_obox _ (by linarith)) _ _ (hsub hp)
            (hsub hq)
          filter_upwards [h] with g hg
          intro _ _ _
          exact hg
        · exact Eventually.of_forall fun g _ _ h => absurd h hq
      · exact Eventually.of_forall fun g _ h => absurd h hp
    · exact Eventually.of_forall fun g h => absurd (by exact_mod_cast h) hr
  filter_upwards [hall] with g hg
  intro c r hr p' q hp hq
  have hlt := hg (c, r, p', q) hr hp hq
  unfold internal LQGMetric.MetricGeometry.internalEDist at hlt
  obtain ⟨γ, hγ⟩ := iInf_lt_iff.mp hlt
  refine ⟨γ.1, fun t => ?_, hγ.ne⟩
  obtain ⟨a, ha, hat⟩ := γ.2 t
  rw [← hat, ExtMetric.val_pt]
  exact HigherDimLFPP.DGZ.obox_subset_cbox _ _ ha

/-- The four sample inputs of `s20_ae_protected_trees` (`hsample`) for a canonical PreStrong rule,
almost surely, from `XferS11InputsA p`. -/
theorem s20ch_ae_sample (H : XferS11InputsA p) {E : Rule p} (hcan : Canonical p E)
    (hpre : PreStrong p E) :
    ∀ᵐ g ∂(HigherDimLQGMetric.normLGFLaw p.d), S18UnitSpeedGeodesicInput (E g).toExtMetric ∧
      LowerSemicontinuous (fun q : Space p.d × Space p.d => (E g).toExtMetric q) ∧
      S16RationalBufferedBoxInput (E g).toExtMetric ∧
      S16LocalRationalDensityInput (E g).toExtMetric := by
  filter_upwards [s20ch_ae_unitSpeedGeodesic H hcan hpre, s20ch_ae_rationalBufferedBox H hcan,
    s20ch_ae_density16 H hcan] with g h1 h2 h3
  exact ⟨h1, (E g).2.2, h2, h3⟩

end PositiveQMetric

#print axioms PositiveQMetric.s20ch_ae_germ
#print axioms PositiveQMetric.s20ch_ae_intrinsicDensity
#print axioms PositiveQMetric.s20ch_ae_density16
#print axioms PositiveQMetric.s20ch_ae_unitSpeedGeodesic
#print axioms PositiveQMetric.s20ch_ae_rationalBufferedBox
#print axioms PositiveQMetric.s20ch_ae_sample
