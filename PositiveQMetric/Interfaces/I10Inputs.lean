import PositiveQMetric.Assembly.Interfaces
import PositiveQMetric.S12.Assignment

/-!
# I10: remaining section-to-canonical-limit inputs

These are conditional section results on the projected canonical class, not
proofs of those results. Both inputs keep the enhanced-to-projected transfer
obligation of assembly note 7: the section theorems are proved for enhanced
limits (or on explicitly retained coordinates), and must be transferred to an
arbitrary `Canonical` rule through its joint law with the field. All expected
producers work under the standing source hypothesis `0 < Assembly.Q p`.

Everything SV-12.18 derives *from* the original-space good event is proved
and used, not assumed: the weighted buffered reconstruction for every
continuous perturbation (`originalSpaceWeightedBuffered_of_epigraph`), the
weighted envelope identity (`Interfaces.i10_weightedEnvelope_of_geometry`), and
the deterministic rational-link recovery (`rationalLinkRecoveryInput_holds`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology TopologicalSpace MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.Interfaces
open Assembly

/-- Producing step **SV-12.18** (Proposition 12.18, first part, text lines
2659–2681): "Along the retained LFPP subsequence, joint convergence of
(W,D_n,rational D_n-array) then yields convergence in probability on the
original white-noise probability space to (F(W),rational F(W)-array). A
deterministic further subsequence converges almost surely in the joint
coordinate."

The limit carries the enhanced conclusions listed at the head of
`blueprint/SV-12.md`, i.e. **SV-11.7/SV-11.10** ((12.3), (12.4)): "D_n→D
epigraphically; D_n(p,q)→D(p,q)<∞ for all p,q∈R"; **SV-11.14–SV-11.16**
(Proposition 12.7): "D is a length metric; … D-bounded sets are
Euclidean-bounded; for nonsingular x∈U open and every η>0 there is q∈R∩U with
Dᵁ(x,q)<η"; and **SV-11.23** (Lemma 12.10), the germ access. This is exactly
the per-field conclusion `OriginalSpaceGoodField` of the landed
`exists_originalSpace_good_event_of_noise_graph` (PR-SV-12), whose own premises
are the Q6 noise-graph law (SV-15.5), joint convergence in law of the
retained coordinates (SV-11.2) and `EnhancedLimitCodeGood` (SV-11).

Remaining obligation (producers PR-SV-12 with PR-SV-11/PR-SV-15): transfer to
an arbitrary canonical rule `D`, i.e. the good event holds for the pinned field
`h` and the metric `D h`. The normalizers `b` are any positive deterministic
sequence; the natural choice is `(b n).1 = a p (ε n)`, the normalizer of
`normalizedLFPP` in the canonical coupling (the consumer does not use it).
The premise I09 is the architecture's predecessor; a canonical rule is already
a Borel version, so a producer need not use it. -/
def I10OriginalSpaceGoodInput (p : Parameters) : Prop :=
  FieldDeterminationStatement p →
    ∀ D : Rule p, Canonical p D →
      ∃ ε b : ℕ → Scale, Tendsto ε atTop smallScales ∧
        ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d,
          OriginalSpaceGoodField p.ξ.1 p.ρ ε b h (D h)

/-- Producing step **SV-12.5**, Corollary 12.12:
"Fix deterministic connected open U and deterministic x,y∈U. Then Dᵁ(x,y)<∞ a.s."
Producer: PR-SV-12. `ae_intrinsic_lt_top` already proves the section lemma
from retained-coordinate, moment, extraction and density predecessors; the
remaining obligation is its application to every projected canonical rule.
The deterministic endpoints precede the almost-everywhere quantifier (XR-1,
row SV-01.21: not one all-point event). -/
def I10DeterministicPointFinitenessInput (p : Parameters) : Prop :=
  ∀ D : Rule p, Canonical p D →
    ∀ U : Opens (Space p.d), IsConnected (U : Set (Space p.d)) →
      ∀ (x y : Space p.d), x ∈ U → y ∈ U →
        ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d, internal (D h) U x y < ∞

end PositiveQMetric.Interfaces
