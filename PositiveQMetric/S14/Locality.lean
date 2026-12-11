import PositiveQMetric.Metric.Internal
import LQGMetric.Prob.CondIndepAEDet

/-!
# Local constrained coordinates

SV-14.15, paper Proposition 13.8, text lines 3175–3212. The deterministic
identity uses actual internal metrics with their own topologies. The
probabilistic adapter uses the fully proved two-copy criterion and a faithful
standard Borel coordinate carrier; it never asserts that an arbitrary open
internal metric is ambient-lower-semicontinuous.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.S14

/-- SV-14.15: a contained metric-continuous path has exactly the same
partition length in the actual internal metric. -/
theorem length_internal_eq_length {X : Type*} (D : ExtMetric X)
    (U : Set X) (P : ℝ → U) (a b : ℝ)
    (hP : ContinuousOn (fun t => D.pt (P t)) (Icc a b)) :
    (D.internalMetric U).len P a b = D.len (fun t => (P t : X)) a b :=
  D.len_internalMetric U P a b hP

/-- SV-14.15: equality of actual internal metrics on the determining domain
forces equality of actual constrained distances on every smaller constraint.
No ambient topology or compactness is needed for this deterministic identity. -/
theorem constrained_eq_of_internal_eq {X : Type*} (D E : ExtMetric X)
    {K U : Set X} (hKU : K ⊆ U)
    (h : ∀ p : U × U, D.internal U p = E.internal U p) (p : K × K) :
    D.internal K p = E.internal K p := by
  have heq : D.internalMetric U = E.internalMetric U := ExtMetric.ext h
  calc
    D.internal K p = (D.internalMetric U).internal {x : U | (x : X) ∈ K}
        (⟨⟨p.1, hKU p.1.2⟩, p.1.2⟩, ⟨⟨p.2, hKU p.2.2⟩, p.2.2⟩) :=
      (D.internalMetric_internal hKU p).symm
    _ = (E.internalMetric U).internal {x : U | (x : X) ∈ K}
        (⟨⟨p.1, hKU p.1.2⟩, p.1.2⟩, ⟨⟨p.2, hKU p.2.2⟩, p.2.2⟩) := by rw [heq]
    _ = E.internal K p := E.internalMetric_internal hKU p

/-- SV-14.15: the conditional-copy adapter for any faithful standard Borel
code of constrained distances. `Y` and `Y'` code the actual constrained
metrics, as specified by `hYdist` and `hY'dist`. The conditional independence
and local agreement are supplied by the two conditional copies of 12.17/A.5;
the measurability of the codes is the A.2/A.4 input at application. -/
theorem constrained_code_determinedBy_localBlock
    {Ω X B C : Type*} [mΩ : MeasurableSpace Ω]
    [mB : MeasurableSpace B] [mC : MeasurableSpace C]
    [StandardBorelSpace C] [Nonempty C]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (D E : Ω → ExtMetric X) {K U : Set X} (hKU : K ⊆ U)
    (block : Ω → B) (hblock : Measurable block)
    (Y Y' : Ω → C) (hY : Measurable Y)
    (decode : C → K × K → ℝ≥0∞) (hdecode : Function.Injective decode)
    (hYdist : ∀ ω p, decode (Y ω) p = (D ω).internal K p)
    (hY'dist : ∀ ω p, decode (Y' ω) p = (E ω).internal K p)
    (hind : LQGMetric.CondIndepEv (mB.comap block) (mC.comap Y) (mC.comap Y') μ)
    (hlocal : ∀ᵐ ω ∂μ, ∀ p, (D ω).internal U p = (E ω).internal U p) :
    LQGMetric.AEDeterminedBy Y block μ := by
  apply LQGMetric.aeDeterminedBy_of_condIndepEv_of_ae_eq hblock hY hind
  filter_upwards [hlocal] with ω hω
  apply hdecode
  funext p
  rw [hYdist, hY'dist]
  exact constrained_eq_of_internal_eq (D ω) (E ω) hKU hω p

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.length_internal_eq_length
#print axioms PositiveQMetric.S14.constrained_eq_of_internal_eq
#print axioms PositiveQMetric.S14.constrained_code_determinedBy_localBlock
