import PositiveQMetric.S12.EnvelopeRegularization
import PositiveQMetric.S12.CompactMinimum
import PositiveQMetric.Appendix.A34Topology

/-!
# Borel lower envelopes in the countable epigraph encoding

SV-12.19, Proposition 12.18, text lines 2696–2711. This uses precisely the
hit/compact-miss topology proved in Appendix A.4, rather than a stronger
pointwise-function measurable structure.
-/

noncomputable section
open Set Filter Topology TopologicalSpace MeasureTheory
open scoped ENNReal NNReal
namespace PositiveQMetric
namespace S12

/-- Compact minimum as a Borel operation on the original countable array. -/
theorem measurable_arrayLowerEnvelope_compactMinimum
    {I X : Type*} [Countable I] [MetricSpace X] [SecondCountableTopology X]
    (q : I → X) {K : Set X} (hK : IsCompact K) :
    Measurable (fun a : I → ℝ≥0∞ => ⨅ x ∈ K, arrayLowerEnvelope q a x) := by
  simp_rw [arrayLowerEnvelope_eq_iSup_lipschitzEnvelope]
  exact measurable_compact_iInf_iSup hK
    (fun a k x => lipschitzEnvelope q a k x)
    (fun a k => continuous_lipschitzEnvelope q a k)
    (fun k x => measurable_lipschitzEnvelope q k x)
    (fun a x => monotone_lipschitzEnvelope q a x)

/-- Compact minima suffice for Borel measurability into Appendix A.4's
countable epigraph space. Open hits use compact exhaustions inside that open
set, so their dense sets and buffers never leave the constraint. -/
theorem measurable_epigraphFun_of_compactMinima
    {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space X]
    (f : Ω → Appendix.EpigraphFun X)
    (hm : ∀ K : Set X, IsCompact K → Measurable (fun ω => ⨅ x ∈ K, f ω x)) :
    @Measurable Ω (Appendix.EpigraphFun X) _ (borel _) f := by
  rw [borel_eq_generateFrom_of_subbasis
    (show Appendix.EpigraphFun.instTopologicalSpace =
      generateFrom (Appendix.EpigraphFun.tests (X := X)) from rfl)]
  apply measurable_generateFrom
  rintro t (⟨⟨⟨O, hO⟩, r⟩, rfl⟩ | ⟨⟨⟨K, hKS⟩, r⟩, rfl⟩)
  · have hOopen : IsOpen O := isOpen_of_mem_countableBasis hO
    let : LocallyCompactSpace O := hOopen.locallyCompactSpace
    let C : CompactExhaustion O := CompactExhaustion.choice O
    let K : ℕ → Set X := fun n => Subtype.val '' (C n : Set O)
    have hK : ∀ n, IsCompact (K n) := fun n => (C.isCompact n).image continuous_subtype_val
    have heq : f ⁻¹' Appendix.EpigraphFun.hit O r.1 =
        ⋃ n, {ω | (⨅ x ∈ K n, f ω x) < r.1} := by
      ext ω
      simp only [Set.mem_preimage, Appendix.EpigraphFun.hit, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨x, hx, hfx⟩
        obtain ⟨n, hn⟩ := C.exists_mem ⟨x, hx⟩
        exact ⟨n, (iInf₂_le x ⟨⟨x, hx⟩, hn, rfl⟩).trans_lt hfx⟩
      · rintro ⟨n, hn⟩
        simp only [iInf_lt_iff] at hn
        obtain ⟨x, ⟨x', hx', rfl⟩, hfx⟩ := hn
        exact ⟨x', x'.2, hfx⟩
    rw [heq]
    exact MeasurableSet.iUnion fun n => measurableSet_lt (hm (K n) (hK n)) measurable_const
  · have hK : IsCompact K := by
      simp only [Appendix.EpigraphFun.spatialCompacts, Set.mem_iUnion, Set.mem_range] at hKS
      obtain ⟨U, n, rfl⟩ := hKS
      exact (CompactExhaustion.isCompact _ n).image continuous_subtype_val
    have heq : f ⁻¹' Appendix.EpigraphFun.miss K r.1 =
        {ω | r.1 < ⨅ x ∈ K, f ω x} := by
      ext ω
      change (∀ x ∈ K, r.1 < f ω x) ↔ r.1 < ⨅ x ∈ K, f ω x
      rcases K.eq_empty_or_nonempty with hKe | hne
      · simp [hKe]
        exact (ne_of_mem_of_not_mem r.2
          ENNReal.exists_countable_dense_no_zero_top.choose_spec.2.2.2).lt_top
      · obtain ⟨x, hx, hmin⟩ := (f ω).2.lowerSemicontinuousOn K
          |>.exists_isMinOn hne hK
        constructor
        · intro h
          exact (h x hx).trans_le (le_iInf₂ fun y hy => hmin hy)
        · intro h x hx
          exact h.trans_le (iInf₂_le x hx)
    rw [heq]
    exact measurableSet_lt measurable_const (hm K hK)

/-- The lower-envelope map, with its actual lsc proof, into A.4's carrier. -/
def arrayEnvelopeAsEpigraph {I X : Type*} [MetricSpace X]
    (q : I → X) (a : I → ℝ≥0∞) : Appendix.EpigraphFun X :=
  ⟨arrayLowerEnvelope q a, lowerSemicontinuous_arrayLowerEnvelope q a⟩

/-- SV-12.19: the entire envelope, rather than just its fixed-point
coordinates, is Borel in the countable epigraph encoding. -/
theorem measurable_arrayEnvelopeAsEpigraph
    {I X : Type*} [Countable I] [MetricSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] (q : I → X) :
    @Measurable (I → ℝ≥0∞) (Appendix.EpigraphFun X) _ (borel _)
      (arrayEnvelopeAsEpigraph q) := by
  apply measurable_epigraphFun_of_compactMinima
  intro K hK
  exact measurable_arrayLowerEnvelope_compactMinimum q hK

end S12
end PositiveQMetric

#print axioms PositiveQMetric.S12.measurable_arrayEnvelopeAsEpigraph
#print axioms PositiveQMetric.S12.measurable_arrayLowerEnvelope_compactMinimum
