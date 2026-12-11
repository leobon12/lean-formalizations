import PositiveQMetric.Field.WhiteNoise
import PositiveQMetric.Metric.Internal
import HigherDimLQGMetric.DGZ.Functionals
import PositiveQMetric.S12.Inputs
import PositiveQMetric.S15.GeometryInputs
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.MeasureTheory.Measure.AEMeasurable

/-!
# The external germ-access input

SV-20.1 uses SV-15.10–SV-15.11, Lemma 13.12, paper p. 64,
text lines 3372–3381. This is its bounded-path conclusion, with the
source's open sup-norm cubes and actual internal metric. The finite-shell
calculation in `S15.GermAccess` does not yet supply this full conclusion.
There are no hypotheses standing in for steps of SV-20 itself.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ENNReal
open HigherDimLFPP.DGZ (obox)

namespace PositiveQMetric

/-- SV-15.10–SV-15.11, Lemma 13.12: bounded finite paths meeting a sufficiently
small inner cube and leaving its outer chart have an actual contact with
arbitrarily small internal access to a nonsingular point. -/
def GermAccessInput {d : ℕ} (E : ExtMetric (Space d)) : Prop :=
  ∀ x, E.Nonsingular x → ∀ O : Set (Space d), IsOpen O → ∀ hxO : x ∈ O,
    ∀ T η : ℝ, 0 < η →
      ∃ ρ R : ℝ, 0 < ρ ∧ ρ < R ∧ IsCompact (closure (obox x R)) ∧
        closure (obox x R) ⊆ O ∧
        ∀ (P : ℝ → Space d) (a b : ℝ), E.IsCurve P a b →
          ContinuousOn P (Icc a b) → E.len P a b ≤ ENNReal.ofReal T →
          (∃ t ∈ Icc a b, P t ∈ obox x ρ) →
          (∃ t ∈ Icc a b, P t ∉ obox x R) →
          ∃ t, ∃ _ht : t ∈ Icc a b, ∃ hPt : P t ∈ O,
            E.internal O (⟨P t, hPt⟩, ⟨x, hxO⟩) < ENNReal.ofReal η

/-- Reuse SV-12's exact existing germ interface; no new independent germ
assumption is needed. Its conclusion at `U=W=O` is Lemma 13.12. -/
theorem germAccessInput_of_boundedPathGermAccess {d : ℕ} (E : ExtMetric (Space d))
    (h : BoundedPathGermAccessInput E) : GermAccessInput E := by
  intro x hx O hO hxO T η hη
  obtain ⟨ρ, R, hρ, hρR, hcl, hgate⟩ :=
    h x hx O O hO hxO hO hxO (max T 0) η hη
  refine ⟨ρ, R, hρ, hρR, ?_, fun z hz => (hcl hz).1, ?_⟩
  · exact (HigherDimLQGMetric.DGZ.isCompact_cbox x R).of_isClosed_subset
      isClosed_closure (closure_minimal (HigherDimLFPP.DGZ.obox_subset_cbox x R)
        (HigherDimLFPP.DGZ.isClosed_cbox x R))
  · intro P a b hP _hcont hlen hmeet hleave
    have hfin : E.len P a b < ∞ := hlen.trans_lt ENNReal.ofReal_lt_top
    have hreal : (E.len P a b).toReal ≤ max T 0 := by
      have hreal' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlen
      simpa only [ENNReal.toReal_ofReal'] using hreal'
    obtain ⟨t, ht, hPt, hacc⟩ := hgate P a b hP hfin hreal hmeet hleave
    refine ⟨t, ht, hPt.1, ?_⟩
    rw [E.internal_comm]
    exact (E.internal_anti (inter_subset_left : O ∩ O ⊆ O) _ _).trans_lt hacc

#print axioms germAccessInput_of_boundedPathGermAccess

/-- SV-19.17–SV-19.20, Lemma 13.37 (2), paper p. 88, text lines 4659–4688, at
unit local scale `s = 1`, in the form proved by SV-19.19. For fixed `0 < c` and
`ε > 0` with `q = ε/(c+ε)` chosen as in the lemma, the discounted thin-shell sum
`H = ∑ q^j H_{j,ε}` is an almost surely finite random variable. For every
continuous path carrying a finite nonatomic chronological measure `μ` which
dominates competitor arclength on the untouched thin-shell arms (paths in
`shells`), its mass elsewhere being arbitrary: if for some `0 < b ≤ 1` no tested
interval of mass at least `b` has an `E` shortcut in the working region `W` of
ratio less than `c`, then the first-to-last mass span of the inner collector is
at most `1/(1-q) + H/(c+ε)`. The span is stated for every pair of collector
visits, which is equivalent to the first-to-last span.

The tested intervals are exactly the shell-bracketed intervals `J_j` used in the
proof (SV-19.18–SV-19.19): endpoints on the thin-shell region `ends`, containing a
collector visit. The printed lemma assumes the absence of shortcuts on all
intervals; its proof applies the premise only to these `J_j`. SV-20.21 needs this
restricted form (blueprint SV-20.21: "the thin-shell shortcuts tested by the
span-cap recurrence all have the collector crossing"), since only these intervals
carry an own-region charge. -/
def ThinShellSpanCapInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : MeasureTheory.Measure Ω) (E D : Ω → ExtMetric (Space d))
    (collector W shells ends : Set (Space d)) (c ε : ℝ) : Prop :=
  ∃ H : Ω → ℝ≥0∞, AEMeasurable H ℙ ∧ (∀ᵐ ω ∂ℙ, H ω < ∞) ∧
    ∀ (ω : Ω) (P : ℝ → Space d) (μ : MeasureTheory.Measure ℝ),
      ContinuousOn P (Icc (0 : ℝ) 1) → MeasureTheory.IsFiniteMeasure μ →
      MeasureTheory.NullSingletonClass μ →
      (∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → MapsTo P (Icc a b) shells →
        (D ω).len P a b ≤ μ (Icc a b)) →
      ∀ b ∈ Ioc (0 : ℝ) 1,
        (¬ ∃ a t : ℝ, 0 ≤ a ∧ a < t ∧ t ≤ 1 ∧ P a ∈ ends ∧ P t ∈ ends ∧
            (∃ u ∈ Icc a t, P u ∈ collector) ∧
            ∃ ha : P a ∈ W, ∃ ht : P t ∈ W,
            ENNReal.ofReal b ≤ μ (Icc a t) ∧
            (E ω).internal W (⟨P a, ha⟩, ⟨P t, ht⟩) <
              ENNReal.ofReal c * μ (Icc a t)) →
        ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 → P s ∈ collector → P t ∈ collector →
          μ (Icc s t) ≤ ENNReal.ofReal (1 / (1 - ε / (c + ε))) +
            H ω / ENNReal.ofReal (c + ε)

/-- SV-12.4 (Proposition 12.11, locality and Borel versions) with Appendix A.2:
the set-to-set distance between two fixed Euclidean compact sets is a measurable
function of the local field, i.e. almost everywhere measurable under the law. -/
def CompactDistanceMeasurableInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : MeasureTheory.Measure Ω) (D : Ω → ExtMetric (Space d)) : Prop :=
  ∀ K₁ K₂ : Set (Space d), IsCompact K₁ → IsCompact K₂ →
    AEMeasurable (fun ω => ⨅ (x ∈ K₁) (y ∈ K₂), D ω (x, y)) ℙ


/-- The all-point good-shell event, uniform on compact sets. Almost surely, for every compact
`K` there is one index `N₀` such that every `x ∈ K` has nested retained all-arm shell
successes at radii `R₀ b^(-k)` (Lemma 12.9 in shell form, SV-11.20, `S15.AllArmAnnulus`)
on a set of indices of lower density `θ` beyond `N₀` (the all-point log-block density of
Lemma 2.9/12.1; the field density is supplied by E-24). This is the geometric good-shell
event of S15's Lemma 13.13 (`S15.bridged_lemma_13_13_ae`, where it is also a hypothesis).
Consumed by SV-20.3 (`s20_geodesic_codes_event`) and SV-20.9
(`s20_ae_small_replacements_of_inputs`). -/
def S20GoodShellEventInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : MeasureTheory.Measure Ω) (E : Ω → ExtMetric (Space d)) (Cs θd R₀ b : ℝ) : Prop :=
  ∀ᵐ ω ∂ℙ, ∀ K : Set (Space d), IsCompact K → ∃ N₀ : ℕ, ∀ x ∈ K,
    ∃ (good : ℕ → Bool) (buffer : ℕ → Set (Space d)),
      (∀ k, good k → S15.AllArmAnnulus (E ω) (HigherDimLFPP.DGZ.cbox x (R₀ / b ^ k))
        (obox x (b * (R₀ / b ^ k))) (buffer k) univ Cs) ∧
      ∀ n N : ℕ, N₀ ≤ N →
        θd * N ≤ (((Finset.range N).filter (fun k => good (n + k))).card : ℝ)

end PositiveQMetric
