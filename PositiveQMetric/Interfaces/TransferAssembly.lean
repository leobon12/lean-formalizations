import PositiveQMetric.Interfaces.TransferInputs
import PositiveQMetric.Interfaces.I10Reconstruction
import PositiveQMetric.Interfaces.I13ReferenceLaw
import PositiveQMetric.Interfaces.I16Geometry

/-!
# XFER-1: the interfaces I10, I13, I16 with their transfer inputs discharged

With the projection adapter (`TransferProjection.lean`) and the discharged inputs
(`TransferInputs.lean`):

* `xfer_i13_holds`: **I13** (`ReferenceLawStatement`, Lemma 13.34) from the §§8, 10–11 inputs
  of the §§12.1–12.4 construction alone (`XferS11Inputs`);
* `xfer_i16_holds`: **I16** (`GeometryStatement`, Lemma 12.2, Proposition 12.7, Corollary 12.12)
  from the same inputs alone (no I10 reconstruction is needed: the length property of every
  canonical rule is itself transferred);
* `xfer_i10_holds`: **I10** (`ReconstructionStatement`) from the same inputs and the
  architecture's I09 premise, which IF-10's `i10_holds` passes to its original-space input; the
  discharged input `I10OriginalSpaceGoodInput_holds` does not use it;
* `I16CanonicalBoundedBallsInput_holds`, `I16CanonicalRationalDensityInput_holds`: I16's two
  named inputs.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped ENNReal

namespace PositiveQMetric.Interfaces

open Assembly

attribute [local instance] epigraphBorel

variable {p : Parameters}

/-- I16's bounded-balls input (literally I13's), discharged. -/
theorem I16CanonicalBoundedBallsInput_holds (H : XferS11Inputs p) :
    I16CanonicalBoundedBallsInput p :=
  I13CanonicalBoundedBallsInput_holds H

/-- I16's rational-density input (Proposition 12.7, SV-11.16), discharged. -/
theorem I16CanonicalRationalDensityInput_holds (H : XferS11Inputs p) :
    I16CanonicalRationalDensityInput p :=
  fun _ hD => xfer_ae_localIntrinsicRationalDensity H hD

/-- Corollary 12.12 in the `Set`-open form of `I11PointFinitenessInput` (that predicate, with
`i11Law = normLGFLaw`, is this statement verbatim for the rule `D`). -/
theorem xfer_pointFiniteness_set (H : XferS11Inputs p) {D : Rule p} (hD : Canonical p D) :
    ∀ U : Set (Space p.d), IsOpen U → IsConnected U → ∀ x ∈ U, ∀ y ∈ U,
      ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d, internal (D h) U x y < ∞ :=
  fun U hU hUc x hx y hy =>
    I10DeterministicPointFinitenessInput_holds H D hD ⟨U, hU⟩ hUc x y hx hy

/-- An isometric parametrization of an interval has unit speed. -/
theorem xfer_hasUnitSpeedOn_of_isometric {X : Type*} [PseudoEMetricSpace X] {f : ℝ → X} {L : ℝ}
    (hf : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, edist (f s) (f t) = ENNReal.ofReal |s - t|) :
    HasUnitSpeedOn f (Icc 0 L) := by
  rw [HasUnitSpeedOn, hasConstantSpeedOnWith_iff_ordered]
  intro x hx y hy hxy
  simp only [NNReal.coe_one, one_mul]
  apply le_antisymm
  · have hlip : LipschitzOnWith 1 f (Icc 0 L) := by
      intro s hs t ht
      rw [ENNReal.coe_one, one_mul, hf s hs t ht, edist_dist, Real.dist_eq]
    have h := hlip.comp_eVariationOn_le (g := id) (s := Icc 0 L ∩ Icc x y)
      (fun z hz => hz.1)
    rw [eVariationOn_id hx hy, ENNReal.coe_one, one_mul] at h
    exact h
  · calc ENNReal.ofReal (y - x) = edist (f x) (f y) := by
          rw [hf x hx y hy, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hxy)]
      _ ≤ eVariationOn f (Icc 0 L ∩ Icc x y) :=
          eVariationOn.edist_le f ⟨hx, le_rfl, hxy⟩ ⟨hy, hxy, le_rfl⟩

/-- Unit-speed geodesics between finite-distance points of a length metric with bounded balls,
and Euclidean continuity of its metric-topology identity (SV-11.14/SV-11.15/SV-11.17). This is
`S18UnitSpeedGeodesicInput` (`S18/Inputs.lean`) verbatim. -/
theorem xfer_unitSpeedGeodesic_of {d : ℕ} (M : LSCMetric (Space d)) (hL : M.toExtMetric.IsLength)
    (hb : MetricBallsBoundedInput M.toExtMetric) :
    Continuous M.toExtMetric.val ∧ ∀ x y : Space d, M.toExtMetric (x, y) < ∞ →
      ∃ P : ℝ → Space d, P 0 = x ∧ P (M.toExtMetric (x, y)).toReal = y ∧
        HasUnitSpeedOn (M.toExtMetric.pt ∘ P) (Icc 0 (M.toExtMetric (x, y)).toReal) := by
  refine ⟨sv12_continuous_val M hb, fun x y hxy => ?_⟩
  obtain ⟨γ, h0, h1, -, hγ⟩ := S13.exists_unit_geodesic M hL (fun z B hB => hb z B hB) hxy
  exact ⟨γ, h0, h1, xfer_hasUnitSpeedOn_of_isometric fun s hs t ht => hγ s hs t ht⟩

/-- **I11's unit-speed geodesic input for every canonical rule** (SV-11.14–SV-11.17): for
`normLGFLaw`-a.e. `h`, `D h` satisfies `S18UnitSpeedGeodesicInput` (the body of
`I11UnitSpeedGeodesicInput p D`, with `i11Metric D h = (D h).toExtMetric`). -/
theorem xfer_ae_unitSpeedGeodesic (H : XferS11Inputs p) {D : Rule p} (hD : Canonical p D) :
    ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d,
      Continuous (D h).toExtMetric.val ∧ ∀ x y : Space p.d, (D h).toExtMetric (x, y) < ∞ →
        ∃ P : ℝ → Space p.d, P 0 = x ∧ P ((D h).toExtMetric (x, y)).toReal = y ∧
          HasUnitSpeedOn ((D h).toExtMetric.pt ∘ P) (Icc 0 ((D h).toExtMetric (x, y)).toReal) := by
  filter_upwards [xfer_ae_isLength H hD, I13CanonicalBoundedBallsInput_holds H D hD] with h h1 h2
  exact xfer_unitSpeedGeodesic_of (D h) h1 h2

/-- **I13 from the §§12.1–12.4 inputs alone.** -/
theorem xfer_i13_holds (H : XferS11Inputs p) : ReferenceLawStatement p :=
  i13_holds p (I10DeterministicPointFinitenessInput_holds H) (I13CanonicalBoundedBallsInput_holds H)

/-- **I16 from the §§12.1–12.4 inputs alone.** -/
theorem xfer_i16_holds (H : XferS11Inputs p) : GeometryStatement p := by
  intro _ _ D hD
  refine i16_geometry_of_ae D ?_ (I10DeterministicPointFinitenessInput_holds H D hD)
  filter_upwards [xfer_ae_isLength H hD, I13CanonicalBoundedBallsInput_holds H D hD,
    xfer_ae_localIntrinsicRationalDensity H hD] with h h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- **I10 from the §§12.1–12.4 inputs** and the architecture's I09 premise of `i10_holds`. -/
theorem xfer_i10_holds (H : XferS11Inputs p) (hfield : FieldDeterminationStatement p) :
    ReconstructionStatement p :=
  i10_holds p hfield (I10OriginalSpaceGoodInput_holds H) (I10DeterministicPointFinitenessInput_holds H)

/-! ## I09: field determination transfers from the enhanced limit -/

/-- **Proposition 13.10 for the SV-11.2 enhanced limit** (the paper's own statement: "every
enhanced canonical subsequential metric is determined by `h`"): along every cutoff sequence
tending to zero, SOME enhanced coupling of the actual normalized LFPP arrays (SV-11.2,
`S11.S11LFPPCoupling`) has its limiting metric almost surely equal to a Borel rule of its
limiting field. Owners: PR-SV-15 / IF-09 (SV-15.1–SV-15.6 and SV-12.18 on the enhanced coupling,
which must also retain the white noise), with PR-SV-11 for the coupling. -/
def XferEnhancedFieldDeterminationInput (p : Parameters) : Prop :=
  ∀ (ε : ℕ → Scale), Tendsto ε atTop smallScales →
    ∃ (I2 : S11.S11Prop112 p ε) (I8 : S11.S11Prop82 p ε) (S : S11.S11LFPPCoupling p ε I2 I8)
      (D : Rule p), BorelRule D ∧ ∀ᵐ ω ∂S.P, epi (D (S.hlim ω)) = S.epiLim ω

/-- **I09 from Proposition 13.10 on the enhanced limit** (assembly note 7 for I09): the Borel
version of the enhanced limit is a Borel version of EVERY raw coupled limit along the same
cutoffs, because `{(h, e) : e = epi (D h)}` is a Borel set of `Distribution × EpigraphFun` and the
two joint `(h, epi D)` laws agree (`xfer_projection_law`). No other input is used. -/
theorem xfer_i09_of_enhanced (hEnh : XferEnhancedFieldDeterminationInput p) :
    FieldDeterminationStatement p := by
  intro ε C hC
  obtain ⟨I2, I8, S, D, hDB, hSD⟩ := hEnh ε hC.1
  let G : Set (Distribution p.d × Appendix.EpigraphFun (Space p.d × Space p.d)) :=
    {x | epi (D x.1) = x.2}
  have hG : MeasurableSet G :=
    measurableSet_eq_fun ((by exact hDB : Measurable fun h => epi (D h)).comp measurable_fst)
      measurable_snd
  refine ⟨D, hDB, ?_⟩
  filter_upwards [xfer_transfer_measurable S hC (G := G) (by exact hG) hSD] with ω hω
  have hω' : epi (D (C.field ω)) = epi (C.metric ω) := hω
  exact Subtype.ext (show (D (C.field ω)).1 = (C.metric ω).1 from
    congrArg (fun e : Appendix.EpigraphFun (Space p.d × Space p.d) => e.1) hω')

/-- I10 from the §§12.1–12.4 inputs and Proposition 13.10 on the enhanced limit. -/
theorem xfer_i10_holds_of_enhanced (H : XferS11Inputs p)
    (hEnh : XferEnhancedFieldDeterminationInput p) : ReconstructionStatement p :=
  xfer_i10_holds H (xfer_i09_of_enhanced hEnh)

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.I16CanonicalBoundedBallsInput_holds
#print axioms PositiveQMetric.Interfaces.I16CanonicalRationalDensityInput_holds
#print axioms PositiveQMetric.Interfaces.xfer_pointFiniteness_set
#print axioms PositiveQMetric.Interfaces.xfer_ae_unitSpeedGeodesic
#print axioms PositiveQMetric.Interfaces.xfer_i13_holds
#print axioms PositiveQMetric.Interfaces.xfer_i16_holds
#print axioms PositiveQMetric.Interfaces.xfer_i10_holds
#print axioms PositiveQMetric.Interfaces.xfer_i09_of_enhanced
#print axioms PositiveQMetric.Interfaces.xfer_i10_holds_of_enhanced
