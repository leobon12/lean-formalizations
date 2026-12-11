import PositiveQMetric.Interfaces.I16Geometry
import PositiveQMetric.Interfaces.I09Inputs
import LQGMetric.Meas.UM

/-!
# I16 from IF-09's enhanced limit: the projected-limit transfer (assembly note 7)

IF-09's named input `I09EnhancedLimitInput` lifts every coupled LFPP limit to
an enhanced limit with the SAME joint `(h, D)` law (`projection`) and carries,
almost surely under the law of the enhanced metric code, Proposition 12.7's
per-field geometry (`geometry`: SV-11.14–SV-11.16, SV-11.23, SV-12.4).

The per-field properties are not known to be Borel in the epigraph code, so
equality of laws alone does not move them from the enhanced limit to an
arbitrary canonical rule. Lusin's theorem does: the image of a Borel set under a
Borel map between standard Borel spaces is universally measurable
(`LQGMetric.UMeasurableSet.image`, lqg_metric `Meas/UM.lean`, via QuantumZipper's
`analyticSet_nullMeasurableSet`; Kechris Thm 21.10). The general step is
`ae_map_of_ae_comp_standardBorel`; the I09 instance is `i16_ae_of_enhanced`.

Consequences: both Proposition 12.7 inputs of I16 (`i16_inputs_of_enhanced`) and
the whole interface (`i16_holds_of_i09Input`) follow from IF-09's input and
IF-10's Corollary 12.12 input; I16 then has no input of its own.

This file imports IF-09's `I09Inputs.lean`. It is kept apart from
`I16Geometry.lean`, whose imports are all committed modules.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology TopologicalSpace MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PositiveQMetric.Interfaces
open Assembly

/-- The Borel sigma field on A.4's epigraph carrier, as in `Assembly.Vocab` and
`I09Inputs` (all three are `borel _`). -/
local instance i16EpiMeasurableSpace {α : Type*} [TopologicalSpace α] [LocallyCompactSpace α]
    [SecondCountableTopology α] : MeasurableSpace (Appendix.EpigraphFun α) := borel _

/-! ## Lusin transfer of an almost-sure property through a Borel map -/

/-- **Push an a.e. property forward without measurability.** If `G (f x)` holds
`ν`-a.e. for a Borel map `f` between standard Borel spaces and a finite measure
`ν`, then `G` holds a.e. for the image law `ν.map f`. The property `G` is
arbitrary: a measurable full-measure set `S` of good points has a universally
measurable image `f '' S ⊆ {G}` (Lusin), whose complement is `ν.map f`-null. -/
theorem ae_map_of_ae_comp_standardBorel {X Y : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    {ν : Measure X} [IsFiniteMeasure ν] {f : X → Y} (hf : Measurable f)
    {G : Y → Prop} (hG : ∀ᵐ x ∂ν, G (f x)) : ∀ᵐ y ∂ν.map f, G y := by
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hG)
  have hA : LQGMetric.UMeasurableSet (f '' Nᶜ) := LQGMetric.UMeasurableSet.image hf hNm.compl
  have hAsub : f '' Nᶜ ⊆ {y | G y} := by
    rintro _ ⟨x, hx, rfl⟩
    by_contra hc
    exact hx (hNsub hc)
  have hnull : ν.map f (f '' Nᶜ)ᶜ = 0 := by
    rw [Measure.map_apply₀ hf.aemeasurable (hA.compl _ inferInstance)]
    refine measure_mono_null (fun x hx => ?_) hN0
    by_contra hxN
    exact hx ⟨x, hxN, rfl⟩
  have hmem : ∀ᵐ y ∂ν.map f, y ∈ f '' Nᶜ := ae_iff.mpr hnull
  exact hmem.mono fun y hy => hAsub hy

/-! ## The I09 enhanced limit and an arbitrary canonical rule -/

/-- A.4's code space is standard Borel (compact metrizable, Borel sigma field). -/
theorem i16_code_standardBorel (p : Parameters) : StandardBorelSpace (I09Code p) := by
  have : BorelSpace (I09Code p) := ⟨rfl⟩
  let _ : MetricSpace (I09Code p) := TopologicalSpace.metrizableSpaceMetric (I09Code p)
  infer_instance

/-- Reading a metric value as its epigraph code is injective. -/
theorem i16_epi_injective {p : Parameters} {M M' : MetricValue p} (h : epi M = epi M') :
    M = M' := by
  have h1 : (epi M).1 = (epi M').1 := congrArg Subtype.val h
  exact Subtype.ext h1

/-- **Transfer (assembly note 7) for every per-metric property.** Let `E` be an
enhanced limit of the coupled limit `C` (IF-09's record), and `D` a Borel rule
agreeing with `C`'s metric on its field. Any property `G` of metric values that
holds a.s. under the law of `E`'s metric code holds for `D h` at
`normLGFLaw`-a.e. pinned field `h`. No measurability of `G` is assumed. -/
theorem i16_ae_of_enhanced {p : Parameters} {ε : ℕ → Scale} {C : Coupling p}
    (E : I09EnhancedLimit p ε C) (hC : IsCoupledLimit p ε C) {D : Rule p}
    (hDB : BorelRule D) (hDC : ∀ᵐ ω ∂C.P, D (C.field ω) = C.metric ω)
    {G : MetricValue p → Prop}
    (hG : ∀ᵐ m ∂(LQGDimension.ExistAsm.stdP ⊗ₘ E.κ).map Prod.snd, G (E.metric m)) :
    ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d, G (D h) := by
  have := E.markov
  have := i16_code_standardBorel p
  have := hC.2.1
  let ν : Measure (I09Code p) := (LQGDimension.ExistAsm.stdP ⊗ₘ E.κ).map Prod.snd
  have hfE : Measurable fun m : I09Code p => epi (E.metric m) := E.measurable_metric
  have hfD : Measurable fun h : Distribution p.d => epi (D h) := hDB
  have hfield : Measurable C.field := hC.2.2.2.1
  have hmetric : Measurable fun ω => epi (C.metric ω) := hC.2.2.2.2.2.1
  -- the code law of the enhanced metric is the code law of `D` at the pinned field
  have hlaw : ν.map (fun m => epi (E.metric m)) =
      (HigherDimLQGMetric.normLGFLaw p.d).map (fun h => epi (D h)) := by
    have hpair : Measurable fun x : (ℕ → ℝ) × I09Code p => (E.field x.1, epi (E.metric x.2)) :=
      (E.measurable_field.comp measurable_fst).prodMk (hfE.comp measurable_snd)
    calc ν.map (fun m => epi (E.metric m))
        = (LQGDimension.ExistAsm.stdP ⊗ₘ E.κ).map (fun x => epi (E.metric x.2)) :=
          Measure.map_map hfE measurable_snd
      _ = ((LQGDimension.ExistAsm.stdP ⊗ₘ E.κ).map
            (fun x => (E.field x.1, epi (E.metric x.2)))).map Prod.snd :=
          (Measure.map_map measurable_snd hpair).symm
      _ = (C.P.map fun ω => (C.field ω, epi (C.metric ω))).map Prod.snd := by
          rw [E.projection]
      _ = C.P.map (fun ω => epi (C.metric ω)) :=
          Measure.map_map measurable_snd (hfield.prodMk hmetric)
      _ = C.P.map (fun ω => epi (D (C.field ω))) := by
          refine Measure.map_congr ?_
          filter_upwards [hDC] with ω hω
          rw [hω]
      _ = (C.P.map C.field).map (fun h => epi (D h)) :=
          (Measure.map_map hfD hfield).symm
      _ = (HigherDimLQGMetric.normLGFLaw p.d).map (fun h => epi (D h)) := by
          rw [hC.2.2.2.2.1]
  -- push the good property of codes through Lusin, then back to the field
  let G' : I09Code p → Prop := fun c => ∃ M : MetricValue p, epi M = c ∧ G M
  have hG' : ∀ᵐ m ∂ν, G' (epi (E.metric m)) := hG.mono fun m hm => ⟨E.metric m, rfl, hm⟩
  have hcode : ∀ᵐ c ∂ν.map (fun m => epi (E.metric m)), G' c :=
    ae_map_of_ae_comp_standardBorel hfE hG'
  rw [hlaw] at hcode
  filter_upwards [ae_of_ae_map hfD.aemeasurable hcode] with h hh
  obtain ⟨M, hM, hGM⟩ := hh
  rw [← i16_epi_injective hM]
  exact hGM

/-- Both Proposition 12.7 inputs of I16 (SV-11.15, SV-11.16), and the length
property (SV-11.14), for every canonical rule, from IF-09's enhanced limit. -/
theorem i16_ae_geometry_of_enhanced (p : Parameters) (hEnh : I09EnhancedLimitInput p)
    (D : Rule p) (hD : Canonical p D) :
    ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d,
      (D h).toExtMetric.IsLength ∧ MetricBallsBoundedInput (D h).toExtMetric ∧
        LocalIntrinsicRationalDensityInput (D h).toExtMetric := by
  obtain ⟨hDB, ε, C, hC, hDC⟩ := hD
  obtain ⟨E⟩ := hEnh ε C hC
  let G : MetricValue p → Prop := fun M =>
    M.toExtMetric.IsLength ∧ MetricBallsBoundedInput M.toExtMetric ∧
      LocalIntrinsicRationalDensityInput M.toExtMetric
  have hG : ∀ᵐ m ∂(LQGDimension.ExistAsm.stdP ⊗ₘ E.κ).map Prod.snd, G (E.metric m) :=
    E.geometry.mono fun _ hm => ⟨hm.1, hm.2.1, hm.2.2.2.1⟩
  exact i16_ae_of_enhanced (G := G) E hC hDB hDC hG

/-- IF-09's input discharges both I16 inputs. -/
theorem i16_inputs_of_enhanced (p : Parameters) (hEnh : I09EnhancedLimitInput p) :
    I16CanonicalBoundedBallsInput p ∧ I16CanonicalRationalDensityInput p :=
  ⟨fun D hD => (i16_ae_geometry_of_enhanced p hEnh D hD).mono fun _ hh => hh.2.1,
    fun D hD => (i16_ae_geometry_of_enhanced p hEnh D hD).mono fun _ hh => hh.2.2⟩

/-- **Interface I16 from IF-09's and IF-10's inputs only**: the enhanced
limit `I09EnhancedLimitInput` (SV-11.2 extraction with its §12 geometry and the
same joint law) and Corollary 12.12 (`I10DeterministicPointFinitenessInput`).
No I16-specific input and no other interface is used. -/
theorem i16_holds_of_i09Input (p : Parameters) (hEnh : I09EnhancedLimitInput p)
    (hpoint : I10DeterministicPointFinitenessInput p) : GeometryStatement p := by
  intro _ _ D hD
  have hgood := i16_ae_geometry_of_enhanced p hEnh D hD
  intro Ω _ P _ g hg
  exact i16_geometry_of_ae D hgood (hpoint D hD) P g hg

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.ae_map_of_ae_comp_standardBorel
#print axioms PositiveQMetric.Interfaces.i16_code_standardBorel
#print axioms PositiveQMetric.Interfaces.i16_ae_of_enhanced
#print axioms PositiveQMetric.Interfaces.i16_ae_geometry_of_enhanced
#print axioms PositiveQMetric.Interfaces.i16_inputs_of_enhanced
#print axioms PositiveQMetric.Interfaces.i16_holds_of_i09Input
