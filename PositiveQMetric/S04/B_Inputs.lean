import PositiveQMetric.S03.Tubes
import PositiveQMetric.S03.Quantile

/-!
# Backward inputs for SV-04.17

The packet PR-SV-04-B explicitly permits named hypotheses for unfinished
predecessors. These are their conclusions, not assertions that they are proved.
`H` is the sharp coarse field and `Y` is the chosen cutoff model (sharp or
stationary convolution). Distances use the shared literal path infimum.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace PositiveQMetric

/-- Producing steps SV-03.8 and SV-03.11, Proposition 3.3, (3.4)--(3.5),
paper lines 794--847. This is the simultaneous `S,U` version of the blueprint.
The tubes already include the fixed paid-edge and mollifier buffers. `C₀`
is the fixed proximity constant, part of the indicated geometric data.
For `C₀ = 1` this is precisely SV-03.11's displayed assertion; other fixed
values use the same initial good-component route with an enlarged constant.
The tail sum is indexed by `k + (m-1)`, hence starts at `max(0,m-1)`.
For the sharp model take `Y = H`; for convolution the terminal field is `Y`.
-/
def SV03RawSuccessiveMeshInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ξ : ℝ) (H Y : ℕ → Ω → C(Space d, ℝ))
    (W : Set (Space d)) (C₀ : ℝ) : Prop :=
  ∃ q₀ C c A : ℝ, 0 < q₀ ∧ q₀ < 1 ∧ 0 < C ∧ 0 < c ∧ 0 < A ∧
    ∀ q : ℝ, q₀ < q → q < 1 → ∃ E : ℕ → ℕ → Set Ω,
      (∀ m n, MeasurableSet (E m n)) ∧
      (∀ m n, m ≤ n → P (E m n)ᶜ ≤ ENNReal.ofReal C *
        ∑' k : ℕ, ENNReal.ofReal
          ((2 : ℝ) ^ (d * (k + (m - 1))) *
            Real.exp (-c * (1 + ((k + (m - 1) : ℕ) : ℝ)) ^ 2))) ∧
      (∀ m n, m ≤ n → ∀ ω ∈ E m n, ∀ r, m ≤ r → r ≤ n →
        ∀ (S U : Set (Space d)), IsOpen U → S.Nonempty → Bornology.IsBounded S →
        (∀ j ∈ Finset.Icc r n, tube A j S ⊆ U ∩ W) →
        ∀ x ∈ S, ∀ y ∈ S, maxDistance x y ≤ C₀ * rscale r →
        weightedDistanceIn ξ (Y n ω) U x y ≤ ENNReal.ofReal
          (C * ∑ j ∈ Finset.Ico r n,
            (1 + (j : ℝ)) ^ (2 * d) * rscale j * pointQuantile P Y ξ q (n - j) *
              Real.exp (ξ * tubeSup (H j ω) A j S) +
           C * (1 + (n : ℝ)) ^ (2 * d) * rscale n *
              Real.exp (ξ * tubeSup (Y n ω) A n S)))

/-- Producing step SV-04.15, (4.10), including its explicit finiteness clause.
For a fixed buffered family `G` of triples `(x,y,U)`, every admissible positive
moment order and every positive slack have one constant uniform in the cutoff
and in the family. The source parameter is `Q = Q_p` (point, not moment order).
No point-exponent limit or envelope estimate is included in this input.
-/
def SV04PointMomentsInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ξ Q : ℝ) (Y : ℕ → Ω → C(Space d, ℝ))
    (G : Finset (Space d × Space d × Set (Space d))) : Prop :=
  ∀ p : ℝ, 0 < p → p < 2 * Q / ξ → ∀ δ : ℝ, 0 < δ →
    ∃ C > 0, ∀ n : ℕ, ∀ g ∈ G,
      Integrable (fun ω =>
        (HigherDimLFPP.lfppDistOn ξ (Y n ω) g.2.2 g.1 g.2.1) ^ p) P ∧
      (∫ ω, (HigherDimLFPP.lfppDistOn ξ (Y n ω) g.2.2 g.1 g.2.1) ^ p ∂P) ^ (1 / p)
        ≤ C * (2 : ℝ) ^ (-(1 - ξ * Q - δ) * (n : ℝ))

end PositiveQMetric
