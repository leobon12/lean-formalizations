import PositiveQMetric.Assembly.Interfaces
import PositiveQMetric.Interfaces.I01Normalizer
import PositiveQMetric.S12.Assignment

/-!
# I14: the remaining section input of Theorem 13.35 on the projected canonical class

Interface I14 (`Assembly.NormalizationStatement`, Theorem 13.35, text lines
4575–4620) needs, beyond the architecture's I01/I06/I11–I13 premises and the
predecessor interfaces I07–I10 (see `I14Normalization.lean`), exactly one fact
that is not yet in the library for an arbitrary projected `Canonical` rule:
the **original-space good event of Proposition 12.18** along a further
subsequence of every coupled limit, with the normalizer `a_ε` of (2.8).

Everything Theorem 13.35 derives from that event is proved in
`I14Normalization.lean` and `I14RegularVariation.lean`, not assumed: Lemma 12.8's
rational-link recovery (`rationalLinkRecoveryInput_holds`, IF-10), the
open/closed reference identification (13.32) at `R = 2`
(`s19_fixed_radius_open_eq_closed`, PR-SV-19, with the dilation identity taken
from exact covariance), the convergence of the normalizing internal variable,
its median one, the fixing of the canonical scalar (13.31 with 13.34), the
convergence of the whole family, and (1.8).

The input keeps the enhanced-to-projected transfer obligation of assembly note 7
explicit, exactly as IF-10's `I10OriginalSpaceGoodInput`: SV-12.18 is proved on
the enhanced coupling (`exists_originalSpace_good_event_of_noise_graph`, PR-SV-12)
and must be transferred to an arbitrary coupled limit and Borel version through
its joint law with the field. `i14_originalSpaceGood_to_i10` proves that it implies
IF-10's input, so no separate I10 input is needed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.Interfaces
open Assembly

/-- The point median `a_ε` of (2.8) as a positive scale (positive by I01). -/
def i14Normalizer (p : Parameters) (ε : Scale) : Scale :=
  ⟨a p ε, (i01_holds p).1 ε⟩

@[simp] theorem i14Normalizer_val (p : Parameters) (ε : Scale) :
    (i14Normalizer p ε).1 = a p ε := rfl

/-- Producing step **SV-12.18** (Proposition 12.18, first part, text lines
2659–2681): "Along the retained LFPP subsequence, joint convergence of
(W,D_n,rational D_n-array) then yields convergence in probability on the
original white-noise probability space to (F(W),rational F(W)-array). A
deterministic further subsequence converges almost surely in the joint
coordinate."

Stated for the projected class: for every coupled LFPP limit `C` along `ε`
(`IsCoupledLimit`, with the normalizer `a_ε` of (1.7)) and every Borel version
`E` of its metric (`E (field) = metric` a.s., so `E` is `Canonical`), a
deterministic further subsequence `ε ∘ φ` makes almost every pinned field `h`
good on the original space for the metric `E h`
(`OriginalSpaceGoodField`, PR-SV-12): the normalized LFPP metrics
`a_{ε_n}⁻¹ D_h^{ε_n}` of that same `h` converge to `E h` epigraphically
(**SV-11.7**, (12.3)) and at every rational pair (**SV-11.10**, (12.4)), and
`E h` has the Proposition 12.7 / Lemma 12.10 geometry (**SV-11.14–SV-11.16**,
**SV-11.23**).

Producers: PR-SV-12 (`exists_originalSpace_good_event_of_noise_graph`, the
per-field conclusion on the noise space, from SV-15.5's graph law, SV-11.2's
joint convergence in law and `EnhancedLimitCodeGood`), with PR-SV-11 / PR-SV-15;
remaining obligation: the assembly note-7 transfer to an arbitrary projected
coupled limit and Borel version. The normalizer is the literal `a_ε` of the
coupling (the enhanced extraction of SV-11.2 normalizes by the same `a_ε`).
The expected producer has the standing source hypothesis `0 < Q p`. -/
def I14OriginalSpaceGoodInput (p : Parameters) : Prop :=
  ∀ (ε : ℕ → Scale) (C : Coupling p), IsCoupledLimit p ε C →
    ∀ E : Rule p, BorelRule E → (∀ᵐ ω ∂C.P, E (C.field ω) = C.metric ω) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d,
        OriginalSpaceGoodField p.ξ.1 p.ρ (ε ∘ φ) (fun n => i14Normalizer p (ε (φ n))) h (E h)

end PositiveQMetric.Interfaces
