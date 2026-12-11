import ParameterizedWalk.Frozen.PathExitTime
import ParameterizedWalk.Frozen.StartAt
import ParameterizedWalk.Frozen.BrownianLIntegral
import ParameterizedWalk.Frozen.IsGreenFunction
import ParameterizedWalk.Frozen.ShiftPath
import ParameterizedWalk.Frozen.ValueUpTo

/-!
# Frozen definition: `IsRevuzPCAF`

Anchor of the statement surface of the parameterized-walk formalization (manifest
`ParameterizedWalk/Frozen/frozen-anchors.json`; rulings `planning/RULINGS.md`).
Source: `source/parameterized-walk.pdf`, Definition 1.3(b), Remark 1.5: PDF p. 4, txt l. 172–179; blueprint W1 §1.3 (1.14′) with `f ≡ 1`, Lemma
1.5(iii),(v), Convention 9.0(a) (additive functional), W5 Prop 9.9.B and Lemma 9.9.D; ruling W17. Strict:
every clause is for every `x ∈ D`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory
open scoped ENNReal NNReal

open BouRabeeGwynne

namespace ParameterizedWalk

/-- `A` is a strict positive continuous additive functional of `B` killed on leaving `D` with Revuz measure
`μ` (blueprint (1.14′) with `f ≡ 1`, Lemma 1.5; [FOT11] §5, [Bro70]). -/
structure IsRevuzPCAF {d : ℕ} (D : Set (Euc d)) (μ : Measure (Euc d)) (A : BrownianPath d → ℝ≥0 → ℝ≥0) :
    Prop where
  measurable : ∀ t, Measurable fun f => A f t
  adapted : ∀ (t : ℝ≥0) (f g : BrownianPath d), (∀ s ≤ t, f s = g s) → A f t = A g t
  pathwise : ∀ x ∈ D, ∀ᵐ ω ∂euclideanWienerLaw d,
    A (startAt x ω) 0 = 0 ∧ Monotone (A (startAt x ω)) ∧ Continuous (A (startAt x ω)) ∧
    (∀ t : ℝ≥0, pathExitTime D (startAt x ω) ≤ t →
      (A (startAt x ω) t : ℝ≥0∞) = valueUpTo (A (startAt x ω)) (pathExitTime D (startAt x ω))) ∧
    ∀ s t : ℝ≥0, (s : ℝ≥0∞) < pathExitTime D (startAt x ω) →
      A (startAt x ω) (s + t) = A (startAt x ω) s + A (shiftPath s (startAt x ω)) t
  revuz : ∀ W : Set (Euc d), IsOpen W → W ⊆ D → ∀ G, IsGreenFunction W G → ∀ x ∈ W,
    brownianLIntegral x (fun f => valueUpTo (A f) (pathExitTime W f)) = ∫⁻ y in W, G x y ∂μ

end ParameterizedWalk
