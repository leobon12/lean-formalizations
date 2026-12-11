import PositiveQMetric.Interfaces.I10Adapters
import PositiveQMetric.Interfaces.I10Inputs
import PositiveQMetric.Interfaces.I10LinkRecovery
import PositiveQMetric.S12.B_21_Assignment

/-! # Conditional reconstruction of a canonical rule (I10) -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology TopologicalSpace MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.Interfaces
open Assembly

/-- A Borel modification on the pinned field keeps the very same concrete
LFPP-limit witness. No new compactness or uniqueness assumption is needed. -/
theorem i10_canonical_of_ae_eq {p : Parameters} {D E : Rule p}
    (hD : Canonical p D) (hE : BorelRule E)
    (hEq : ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d, E h = D h) : Canonical p E := by
  obtain ⟨_, ε, C, hC, hCD⟩ := hD
  refine ⟨hE, ε, C, hC, ?_⟩
  have hEqC : ∀ᵐ ω ∂C.P, E (C.field ω) = D (C.field ω) := by
    apply ae_of_ae_map (μ := C.P)
      (p := fun h : Distribution p.d => E h = D h) hC.2.2.2.1.aemeasurable
    rw [hC.2.2.2.2.1]
    exact hEq
  filter_upwards [hEqC, hCD] with ω he hd
  exact he.trans hd

/-- **I10**, conditional only on the two named section-to-canonical inputs in
`I10Inputs` and the architecture's I09 predecessor. On the original-space good
event (SV-12.18) the landed PR-SV-12 theorem
`backward_inputs_of_originalSpaceGoodField`, with the proved
`rationalLinkRecoveryInput_holds`, gives the weighted envelope and weighted
buffered reconstruction for every continuous perturbation; the rule `E` is
PR-SV-12-B's literal buffered LFPP assignment. Producers of the inputs have the
standing positive-Q hypothesis; this deterministic assembly needs none. -/
theorem i10_holds (p : Parameters)
    (hfield : FieldDeterminationStatement p)
    (horiginal : I10OriginalSpaceGoodInput p)
    (hpoint : I10DeterministicPointFinitenessInput p) : ReconstructionStatement p := by
  intro D hD
  obtain ⟨ε, b, hε, hgoodField⟩ := horiginal hfield D hD
  have hε0 : Tendsto (fun n => (ε n).1) atTop (𝓝 0) :=
    (tendsto_comap_iff.mp hε)
  let E : Rule p := S12.Backward.borelAssignment p.ξ.1 p.ρ ε b
  have hEb : BorelRule E := by
    exact measurable_comap_iff.mp (S12.Backward.measurable_borelAssignment p.ξ.1 p.ρ ε b)
  have hgood : ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d,
      ∃ hc : Continuous (D h).toExtMetric.val,
        LengthMetricInput (D h).toExtMetric ∧
        S12.Backward.WeightedIntrinsicEnvelopeInput (D h) hc ∧
        S12.Backward.OriginalSpaceWeightedBufferedInput p.ξ.1 p.ρ ε b h (D h) hc := by
    filter_upwards [hgoodField] with h hh
    exact backward_inputs_of_originalSpaceGoodField p.ξ.1 p.ρ ε b hε0 h (D h) hh
      (rationalLinkRecoveryInput_holds p.d)
  have hEq : ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d, E h = D h := by
    filter_upwards [hgood] with h hh
    obtain ⟨hc, hlen, henv, hb⟩ := hh
    apply Subtype.ext
    funext z
    have he := congrFun
      (S12.Backward.borelAssignment_eq_weylScale p.ξ.1 p.ρ ε b h (D h)
        hc henv hb 0) z
    rw [HigherDimLQGMetric.addFun_zero] at he
    exact he.trans (i10_weylScale_zero (D h).toExtMetric hc hlen p.ξ.1 z)
  refine ⟨E, i10_canonical_of_ae_eq hD hEb hEq, ?_, hEq⟩
  refine ⟨hEb, ?_, ?_, ?_, ?_⟩
  · intro Ω _ P _ g hg
    obtain ⟨h₀, f, hh₀, _, hdec⟩ :=
      HigherDimLQGMetric.l8_lgfPlusCont_decomp (by have := p.dimension; omega) P g hg
    filter_upwards [i10_ae_of_normalized_field (p := p) P h₀ hh₀ hgood] with ω hω
    obtain ⟨hc, _, henv, hb⟩ := hω
    change (S12.Backward.borelAssignment p.ξ.1 p.ρ ε b (g ω)).toExtMetric.IsLength
    rw [hdec ω, S12.Backward.borelAssignment_eq_weighted
      p.ξ.1 p.ρ ε b (h₀ ω) (D (h₀ ω)) hc henv hb (f ω)]
    exact (D (h₀ ω)).toExtMetric.weightedMetric_isLength hc _
  · intro Ω _ P _ g hg U
    obtain ⟨h₀, f, hh₀, _, hdec⟩ :=
      HigherDimLQGMetric.l8_lgfPlusCont_decomp (by have := p.dimension; omega) P g hg
    obtain ⟨κ, hκ, hκeq⟩ :=
      S12.Backward.exists_bufferedLFPPArray_restriction_factor p.ξ.1 p.ρ ε b hε0 U
    let F : HigherDimLQGMetric.DistOn U → (U × U → ℝ≥0∞) := fun r z =>
      S12.Backward.localRationalEnvelope U (κ r) (z.1, z.2)
    refine ⟨F, ?_, ?_⟩
    · apply Measurable.of_eval
      intro z
      exact (S12.measurable_arrayLowerEnvelope _ _).comp
        ((Measurable.of_eval fun q : S12.Backward.RationalPairsIn (U : Set (Space p.d)) =>
          measurable_pi_apply q.1).comp hκ)
    · filter_upwards [i10_ae_of_normalized_field (p := p) P h₀ hh₀ hgood] with ω hω
      obtain ⟨hc, _, henv, hb⟩ := hω
      intro z
      change (S12.Backward.borelAssignment p.ξ.1 p.ρ ε b (g ω)).toExtMetric.internal U z = _
      rw [hdec ω, S12.Backward.borelAssignment_internal_eq_localEnvelope
        p.ξ.1 p.ρ ε b (h₀ ω) (D (h₀ ω)) hc henv hb (f ω) U U.isOpen z]
      change S12.Backward.localRationalEnvelope U
        (S12.Backward.bufferedLFPPArray p.ξ.1 p.ρ ε b U
          (HigherDimLQGMetric.addFun (h₀ ω) (f ω))) (z.1, z.2) = _
      rw [hκeq]
  · intro Ω _ P _ g hg
    obtain ⟨h₀, f, hh₀, _, hdec⟩ :=
      HigherDimLQGMetric.l8_lgfPlusCont_decomp (by have := p.dimension; omega) P g hg
    filter_upwards [i10_ae_of_normalized_field (p := p) P h₀ hh₀ hgood] with ω hω
    obtain ⟨hc, hlen, henv, hb⟩ := hω
    intro t x y
    rw [hdec ω]
    have he := congrFun
      (S12.Backward.borelAssignment_weyl p.ξ.1 p.ρ ε b (h₀ ω) (D (h₀ ω))
        hc hlen henv hb (f ω) t) (x, y)
    have hEc : Continuous (E (HigherDimLQGMetric.addFun (h₀ ω) (f ω))).toExtMetric.val := by
      change Continuous (S12.Backward.borelAssignment p.ξ.1 p.ρ ε b
        (HigherDimLQGMetric.addFun (h₀ ω) (f ω))).toExtMetric.val
      rw [S12.Backward.borelAssignment_eq_weighted
        p.ξ.1 p.ρ ε b (h₀ ω) (D (h₀ ω)) hc henv hb (f ω)]
      exact hc.comp ((D (h₀ ω)).toExtMetric.continuous_from_weighted
        _ ((PositiveWeight.exp p.ξ.1 (f ω)).continuous.comp hc) (PositiveWeight.exp _ _).pos)
    exact he.trans (ExtMetric.weightedArclength_eq
      (E (HigherDimLQGMetric.addFun (h₀ ω) (f ω))).toExtMetric
      hEc (PositiveWeight.exp p.ξ.1 t) (x, y))
  · intro Ω _ P _ g hg U hUc K₁ K₂ _ _ _ _ hK₁ hK₂ hK₁U hK₂U _
    obtain ⟨x, hx⟩ := hK₁.nonempty
    obtain ⟨y, hy⟩ := hK₂.nonempty
    obtain ⟨h₀, f, hh₀, _, hdec⟩ :=
      HigherDimLQGMetric.l8_lgfPlusCont_decomp (by have := p.dimension; omega) P g hg
    filter_upwards [i10_ae_of_normalized_field (p := p) P h₀ hh₀ hgood,
      i10_ae_of_normalized_field (p := p) P h₀ hh₀
        (hpoint D hD U hUc x y (hK₁U hx) (hK₂U hy))] with ω hω hxy
    obtain ⟨hc, _, henv, hb⟩ := hω
    have hfin : internal (E (g ω)) U x y < ∞ := by
      change (S12.Backward.borelAssignment p.ξ.1 p.ρ ε b (g ω)).toExtMetric.internal U
        (⟨x, hK₁U hx⟩, ⟨y, hK₂U hy⟩) < ∞
      rw [hdec ω, S12.Backward.borelAssignment_eq_weighted
        p.ξ.1 p.ρ ε b (h₀ ω) (D (h₀ ω)) hc henv hb (f ω)]
      exact i10_weighted_internal_finite (D (h₀ ω)).toExtMetric hc (PositiveWeight.exp _ _) U _ hxy
    exact (iInf_le_of_le x (iInf_le_of_le hx
      (iInf_le_of_le y (iInf_le_of_le hy le_rfl)))).trans_lt hfin

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.i10_canonical_of_ae_eq
#print axioms PositiveQMetric.Interfaces.i10_holds
