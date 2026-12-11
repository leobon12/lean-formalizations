import PositiveQMetric.Interfaces.I11CanonicalRigidity
import PositiveQMetric.Interfaces.TransferInputs
import PositiveQMetric.S13.Geodesics
import LQGMetric.Metric.WeylConcat

/-!
# I11 with the landed §12 producers: fewer inputs

`i11_holds` (`I11CanonicalRigidity.lean`) takes `I11SectionInputs`. Four of its inputs
per canonical pair are now proved from landed results:
* Corollary 12.12 for both rules (`I11PointFinitenessInput`), by XFER-1's
  `I10DeterministicPointFinitenessInput_holds`. This is PR-SV-12's
  `lfpp_ae_intrinsic_lt_top`, transferred to every canonical rule;
* Proposition 12.7's unit-speed geodesics and Euclidean continuity for both rules
  (`I11UnitSpeedGeodesicInput`). These follow from:
  * bounded metric balls (SV-11.15), from XFER-1's `I13CanonicalBoundedBallsInput_holds`;
  * the length property, Definition 1.1(i) of the `PreStrong` rules, which I11 assumes;
  * the landed SV-13.10 geodesic extraction `S13.exists_unit_geodesic`;
  * `LSCMetric.continuous_val_of_bounded_balls`.

Both use only XFER-1's bundle `XferS11Inputs p`: `0 < Q p` and the five §§8, 10–11
inputs of `S11.s11_lfpp_construction`, owned by PR-SV-10 and PR-SV-08. The other
interfaces (I10, I13, I16) use the same bundle.

All other inputs are carried unchanged in `I11ClosePairInputs`, with their producers
named in `I11Inputs.lean`. `planning/reports/IF-11.md` says why each could not yet be
discharged.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric.Interfaces

open Assembly

variable {p : Parameters}

/-! ## Proposition 12.7's geodesic clause, per field -/

/-- An isometric parametrization of an interval has unit speed. -/
theorem i11_unitSpeed_of_isometric {E : Type*} [PseudoEMetricSpace E] {F : ℝ → E} {L : ℝ}
    (hF : ∀ u ∈ Icc 0 L, ∀ v ∈ Icc 0 L, edist (F u) (F v) = ENNReal.ofReal |u - v|) :
    HasUnitSpeedOn F (Icc 0 L) := by
  have hLip : LipschitzOnWith 1 F (Icc 0 L) := by
    intro u hu v hv
    rw [hF u hu v hv, ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq]
  refine hasUnitSpeedOn_Icc_iff'.mpr fun s t hs hst ht => le_antisymm ?_ ?_
  · have hsub : Icc s t ⊆ Icc 0 L := Icc_subset_Icc hs ht
    calc curveLength F s t = eVariationOn (F ∘ id) (Icc s t) := rfl
      _ ≤ (1 : ℝ≥0) * eVariationOn id (Icc s t) :=
          (hLip.mono hsub).comp_eVariationOn_le (mapsTo_id _)
      _ = ENNReal.ofReal (t - s) := by rw [eVariationOn_id_Icc, ENNReal.coe_one, one_mul]
  · calc ENNReal.ofReal (t - s) = edist (F s) (F t) := by
          rw [hF s ⟨hs, hst.trans ht⟩ t ⟨hs.trans hst, ht⟩, abs_sub_comm,
            abs_of_nonneg (sub_nonneg.mpr hst)]
      _ ≤ curveLength F s t := edist_le_curveLength F hst

/-- **Proposition 12.7's geodesic clause in the form SV-18.2 consumes.** A length metric
whose finite closed balls are Euclidean bounded has Euclidean-continuous identity, and
unit-speed geodesics on `[0, D(x,y)]` for every finite pair. -/
theorem i11_unitSpeedGeodesic_of_balls (M : MetricValue p) (hL : M.toExtMetric.IsLength)
    (hB : MetricBallsBoundedInput M.toExtMetric) :
    S18UnitSpeedGeodesicInput M.toExtMetric := by
  refine ⟨M.continuous_val_of_bounded_balls fun x => ?_, fun x y hfin => ?_⟩
  · have hx := hB x 1 ENNReal.one_lt_top
    convert hx using 1
    ext y
    simp only [mem_ofPred_eq]
    rw [M.toExtMetric.comm]
    rfl
  · obtain ⟨γ, h0, h1, -, hγ⟩ := S13.exists_unit_geodesic M hL (fun z B hB' => hB z B hB') hfin
    exact ⟨γ, h0, h1, i11_unitSpeed_of_isometric fun u hu v hv => hγ u hu v hv⟩

/-! ## The two discharged inputs, for every canonical rule -/

/-- **`I11PointFinitenessInput`, discharged** (Corollary 12.12, SV-12.5), for every canonical
rule, from XFER-1's transfer of PR-SV-12's enhanced-coupling theorem. -/
theorem i11_pointFiniteness_of_xfer (H : XferS11Inputs p) {D : Rule p} (hD : Canonical p D) :
    I11PointFinitenessInput p D :=
  fun U hU hUc x hx y hy =>
    I10DeterministicPointFinitenessInput_holds H D hD ⟨U, hU⟩ hUc x y hx hy

/-- **`I11UnitSpeedGeodesicInput`, discharged** (Proposition 12.7, SV-11.14–SV-11.17), for every
canonical `PreStrong` rule. Bounded balls come from XFER-1 (SV-11.15 on every realization,
transferred). The length property is Definition 1.1(i) of the rule. -/
theorem i11_unitSpeedGeodesic_of_xfer (H : XferS11Inputs p) {D : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) : I11UnitSpeedGeodesicInput p D := by
  filter_upwards [I13CanonicalBoundedBallsInput_holds H D hD,
    hDpre.length (i11Law p) id (i11_isNormalizedLGF_id p).1.isLGFPlusCont] with h hB hL
  exact i11_unitSpeedGeodesic_of_balls (D h) hL hB

/-! ## The remaining inputs and the restated interface -/

/-- The inputs of `I11PairInputs` that are not yet proved for a canonical pair. They are
literally `I11PairInputs` without Corollary 12.12 and the Proposition 12.7 geodesics; each
conjunct keeps its definition and producer from `I11Inputs.lean`.
* SV-14.18 dense-profile comparison, both orders (PR-SV-14).
* The joint translation law of the normalized pair, both orders (§12 construction;
  PR-SV-11/PR-SV-15).
* SV-18.5's inputs, both orders: Lemma 2.9 labels (E-24 with PR-SV-13) and Lemma 13.14
  spans (PR-SV-15).
* SV-18.6's inputs for `E`: the SV-13.3 crossing quantile (PR-SV-13) and Lemma 13.13
  occupation (PR-SV-15).
* SV-18.23's SV-18.3–SV-18.22 predecessors (PR-SV-18). -/
def I11ClosePairInputs (p : Parameters) (D E : Rule p) : Prop :=
  ∃ (c cD cE : ℝ → ℝ) (aUp AUp pUp aRev ARev pRev : ℝ),
    (∀ r, 0 ≤ c r) ∧ (∀ r, 0 < r → 0 < c r) ∧
    (∀ r, 0 < r → 0 < cD r) ∧ (∀ r, 0 < r → 0 < cE r) ∧
    0 < aUp ∧ aUp ≤ AUp ∧ 0 < pUp ∧ 0 < aRev ∧ aRev ≤ ARev ∧ 0 < pRev ∧
    -- SV-14.19 (Corollary 13.9): SV-14.18 in both orders
    I11ProfileDenseInput p D E cD cE ∧ I11ProfileDenseInput p E D cE cD ∧
    -- SV-18.2: the joint translation law
    I11BufferedTranslationInput p D E c ∧ I11BufferedTranslationInput p E D c ∧
    -- SV-18.5, both orders: Lemma 2.9 labels and Lemma 13.14 spans
    I11LabelConcentrationInput p D E c (i11Upper p D E) aUp AUp pUp ∧
    I11SpanEnvelopeInput p D c AUp ∧
    I11LabelConcentrationInput p E D c (i11Upper p E D) aRev ARev pRev ∧
    I11SpanEnvelopeInput p E c ARev ∧
    -- SV-18.6, reverse order: crossing quantile and occupation
    I11MiddleCrossingQuantileInput p E c ∧ I11ParentOccupationInput p E c ∧
    -- SV-18.23: its SV-18.3–SV-18.22 predecessors
    I11SuppressionPredecessorsInput p D E c AUp pUp ARev pRev

/-- The remaining inputs, for every pair of canonical `PreStrong` rules. -/
def I11CloseInputs (p : Parameters) : Prop :=
  ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    I11ClosePairInputs p D E

/-- The full per-pair inputs from XFER-1's bundle and the remaining inputs. -/
theorem i11_pairInputs_of_close (H : XferS11Inputs p) {D E : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E)
    (hin : I11ClosePairInputs p D E) : I11PairInputs p D E := by
  obtain ⟨c, cD, cE, aUp, AUp, pUp, aRev, ARev, pRev, hc0, hcpos, hcD, hcE,
    haUp, haAUp, hpUp, haRev, haARev, hpRev, hdenseDE, hdenseED, htransDE, htransED,
    hlabelUp, hspanUp, hlabelRev, hspanRev, hcrossRev, hoccRev, hpred⟩ := hin
  exact ⟨c, cD, cE, aUp, AUp, pUp, aRev, ARev, pRev, hc0, hcpos, hcD, hcE,
    haUp, haAUp, hpUp, haRev, haARev, hpRev, hdenseDE, hdenseED,
    i11_pointFiniteness_of_xfer H hD, i11_pointFiniteness_of_xfer H hE,
    i11_unitSpeedGeodesic_of_xfer H hD hDpre, i11_unitSpeedGeodesic_of_xfer H hE hEpre,
    htransDE, htransED, hlabelUp, hspanUp, hlabelRev, hspanRev, hcrossRev, hoccRev, hpred⟩

/-- `I11SectionInputs` from XFER-1's bundle and the remaining inputs. -/
theorem i11_sectionInputs_of_close (H : XferS11Inputs p) (hrest : I11CloseInputs p) :
    I11SectionInputs p :=
  fun _ _ hD hDpre hE hEpre =>
    i11_pairInputs_of_close H hD hDpre hE hEpre (hrest _ _ hD hDpre hE hEpre)

/-- **Assembly row I11 with fewer inputs.** Compared with `i11_holds`, Corollary 12.12 and
the Proposition 12.7 geodesics of both rules are no longer inputs. The new hypothesis
is XFER-1's bundle `XferS11Inputs p`, shared with I10, I13 and I16. The interface
statement is unchanged. -/
theorem i11_holds_close (p : Parameters) (H : XferS11Inputs p) (hrest : I11CloseInputs p) :
    CanonicalRigidityStatement p :=
  i11_holds p (i11_sectionInputs_of_close H hrest)

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.i11_unitSpeedGeodesic_of_balls
#print axioms PositiveQMetric.Interfaces.i11_pointFiniteness_of_xfer
#print axioms PositiveQMetric.Interfaces.i11_unitSpeedGeodesic_of_xfer
#print axioms PositiveQMetric.Interfaces.i11_holds_close
