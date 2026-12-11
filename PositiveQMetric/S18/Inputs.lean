import PositiveQMetric.S12.Inputs
import PositiveQMetric.S18.Constrained
import HigherDimLQGMetric.Freq.ScaleCount
import Mathlib.MeasureTheory.Measure.MeasureSpace

/-!
# Exact predecessor inputs consumed by SV-18

Every definition here is the conclusion of a step of ANOTHER part of the paper
(its producing step is named in the docstring), stated on the project's real
carriers. None packages an SV-18 conclusion.

* SV-11.14 / Proposition 12.7 (paper text lines 2276–2340) and SV-11.16 /
  Proposition 12.7 (the intrinsic rational-density clause used again in
  Proposition 12.11, text lines 2409–2438). These reuse S12's exact predicates.
* Lemma 2.9 (prescribed-density, all-point form; SV-02.16–.21, E-24, text
  lines 588–700) applied, together with the canonical lower crossing quantile
  (§13 consequence 4, SV-13.3), to the local labels of Lemma 13.29.
* Lemma 13.14 (span envelopes; SV-15.14–.16, text lines 2935–2990).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

/-- SV-11.14, Proposition 12.7: the actual global internal length metric equals
D, including pairs at infinite distance. This is precisely S12's input. -/
def S18LengthMetricInput {X : Type*} (D : ExtMetric X) : Prop := LengthMetricInput D

/-- SV-11.16, Proposition 12.7: for every open U, every nonsingular x in U,
and every positive real η, there is a rational q in U with actual internal
D-distance from x to q less than η. This reuses the literal quantified S12
predicate without changing its domain, constants, or hypotheses. -/
def S18IntrinsicRationalDensityInput {d : ℕ} (D : ExtMetric (Space d)) : Prop :=
  LocalIntrinsicRationalDensityInput D

/-- Lemma 2.9, prescribed-density all-point form (SV-02.16–.21 / E-24), with
the canonical lower crossing quantile `aH` (§13 consequence 4 / SV-13.3),
applied to the local labels of Lemma 13.29 (`LocalLabel`: no capped witness at
threshold `c` and the middle-shell lower crossing `≥ aH s_r(z)`, at a site
`z` within `r/2`). For every threshold `c ∈ [C₀/2,C₀)` there are `Cc` and a
rate `ac > 0` such that, for every radius `R`, small `ε`, and every set `J`
of levels of the window `Win(ε,R)` whose capped-witness probability is below
`p*`, outside probability `≤ Cc e^{-ac|J|}` every point of the macroscopic
annulus carries the label at least at half of the levels of `J`.
(The label locality and measurability needed to apply Lemma 2.9 — §13
consequence 4 after Proposition 13.10, Appendix A.2/A.8 — are part of this
producer's application, not proved in SV-18.) -/
def S18LocalLabelConcentrationInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A B : Ω → ExtMetric (Space d)) (s : ℝ → Space d → Ω → ℝ)
    (C₀ aH AH pStar : ℝ) : Prop :=
  ∀ c : ℝ, C₀ / 2 ≤ c → c < C₀ → ∃ Cc ac : ℝ, 0 < ac ∧
    ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ε < 1 / 64 → ∀ J : Set ℤ,
      J ⊆ HigherDimLQGMetric.scaleWin ε R →
      (∀ j ∈ J, P {ω | CappedWitness (A ω) (B ω) 0 ((64 : ℝ) ^ j) c
        (s ((64 : ℝ) ^ j) 0 ω) AH} < ENNReal.ofReal pStar) →
      P {ω | ¬ ∀ x ∈ cappedConstraint (0 : Space d) R,
        J.ncard ≤ 2 * {j ∈ J | LocalLabel (A ω) (B ω) (fun r z => s r z ω) c aH AH x j}.ncard}
        ≤ ENNReal.ofReal (Cc * Real.exp (-ac * J.ncard))

/-- Lemma 13.14 (SV-15.14–.16), span envelopes at density `15/16` with an
exponential failure rate in the window length: outside probability
`≤ Cs e^{-as |Win(ε,R)|}`, for every unit-speed `A[K_R]`-geodesic and every
point on it, at most a sixteenth of the levels of `Win(ε,R)` violate the
visit-span bound `AH s_r(z)` (`SpanGood`). -/
def S18SpanEnvelopeInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A : Ω → ExtMetric (Space d)) (s : ℝ → Space d → Ω → ℝ)
    (AH : ℝ) : Prop :=
  ∃ Cs as : ℝ, 0 < as ∧ ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ε < 1 / 64 →
    P {ω | ¬ ∀ (L : ℝ) (Q : ℝ → cappedConstraint (0 : Space d) R),
        ConstrainedGeodesic (A ω) (cappedConstraint (0 : Space d) R) Q 0 L →
        HasUnitSpeedOn ((A ω).pt ∘ fun t => (Q t : Space d)) (Icc 0 L) →
        ∀ t ∈ Icc 0 L, 16 * {j ∈ HigherDimLQGMetric.scaleWin ε R |
          ¬ SpanGood (fun r z => s r z ω) AH (fun τ => (Q τ : Space d)) L (Q t)
            ((64 : ℝ) ^ j)}.ncard ≤ (HigherDimLQGMetric.scaleWin ε R).ncard}
      ≤ ENNReal.ofReal (Cs * Real.exp (-as * (HigherDimLQGMetric.scaleWin ε R).ncard))

/-- Lemma 13.13 at radius `R` for capped parents (occupation away from the
parent's endpoints): for every unit-speed `A[K_{0,R}]`-geodesic parent from
radius `R/2` to `3R` and every contact `P w` in the middle shell
`{R ≤ ρ ≤ 2R}`, the first-to-last visit span of the Euclidean ball of radius
`ηR` about `P w` is less than `m`. -/
def ParentOccupation {d : ℕ} (A : ExtMetric (Space d)) (R η m : ℝ) : Prop :=
  ∀ (a b : ℝ) (P : ℝ → cappedConstraint (0 : Space d) R),
    ConstrainedGeodesic A (cappedConstraint (0 : Space d) R) P a b →
    HasUnitSpeedOn (A.pt ∘ fun t => (P t : Space d)) (Icc a b) →
    cubicalRadius ((P a : Space d) - 0) = R / 2 →
    cubicalRadius ((P b : Space d) - 0) = 3 * R →
    ∀ w ∈ Icc a b, R ≤ cubicalRadius ((P w : Space d) - 0) →
      cubicalRadius ((P w : Space d) - 0) ≤ 2 * R →
    ∀ t₁ ∈ Icc a b, ∀ t₂ ∈ Icc a b, dist (P t₁ : Space d) (P w) < η * R →
      dist (P t₂ : Space d) (P w) < η * R → t₂ - t₁ < m

/-- §13 consequence 4 / SV-13.3 (canonical crossings have every negative
moment in their own unit): a lower quantile of the middle-shell crossing,
uniform in the radius. -/
def S18MiddleCrossingQuantileInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A : Ω → ExtMetric (Space d)) (s : ℝ → Space d → Ω → ℝ) : Prop :=
  ∀ q : ℝ, 0 < q → ∃ aH : ℝ, 0 < aH ∧ ∀ R : ℝ, 0 < R →
    P {ω | ¬ MiddleShellLowerCrossing (A ω) 0 R (aH * s R 0 ω)} ≤ ENNReal.ofReal (q / 8)

/-- Lemma 13.13 (SV-15.12–.13: positive-power first-to-last small-ball visit
spans away from endpoints, with an a.s. finite constant), quantiled: for
every failure `q` and target span `κ s_R(0)` there is a ball ratio `η`,
uniform in the radius. -/
def S18ParentOccupationInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A : Ω → ExtMetric (Space d)) (s : ℝ → Space d → Ω → ℝ) : Prop :=
  ∀ q κ : ℝ, 0 < q → 0 < κ → ∃ η : ℝ, 0 < η ∧ ∀ R : ℝ, 0 < R →
    P {ω | ¬ ParentOccupation (A ω) R η (κ * s R 0 ω)} ≤ ENNReal.ofReal (q / 8)

/-- Proposition 12.7 (SV-11.14–.17), for one realization: every finite-distance
pair is joined by a unit-speed (arclength) `D`-geodesic of length `D(x,y)`;
and `D`-convergence implies Euclidean convergence (the finite component has
Euclidean-bounded metric balls; cf. `LSCMetric` continuity adapter in
`Metric/LowerSemicontinuous.lean`). -/
def S18UnitSpeedGeodesicInput {d : ℕ} (D : ExtMetric (Space d)) : Prop :=
  Continuous D.val ∧ ∀ x y : Space d, D (x, y) < ∞ →
    ∃ P : ℝ → Space d, P 0 = x ∧ P (D (x, y)).toReal = y ∧
      HasUnitSpeedOn (D.pt ∘ P) (Icc 0 (D (x, y)).toReal)

/-- The joint translation law of the normalized pair (§12 construction for
canonical pairs; Definition 1.1 coordinate covariance for strong metrics),
read on buffered-witness events at rational centres: the event at centre
`z` with the unit `s_R(z)` has the same probability as at centre `0`. The
deterministic translation covariance of the literal witness predicate is
part of this producer's statement. -/
def S18BufferedTranslationInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (D E : Ω → ExtMetric (Space d)) (s : ℝ → Space d → Ω → ℝ) : Prop :=
  ∀ (r : Fin d → ℚ) (R c aBuf ABuf ρBuf ρEnd : ℝ),
    P {ω | BufferedWitness (D ω) (E ω) (cappedConstraint (HigherDimLFPP.ratPt r) R) c
      (s R (HigherDimLFPP.ratPt r) ω) aBuf ABuf ρBuf ρEnd} =
    P {ω | BufferedWitness (D ω) (E ω) (cappedConstraint (0 : Space d) R) c
      (s R 0 ω) aBuf ABuf ρBuf ρEnd}

/-- Lemma 13.2 / §13 consequence 4 (SV-13.12–.16 and SV-13.3: fixed annular
crossings have all negative moments in their own unit), as a lower quantile
uniform in the centre (translation invariance of the normalized law): for
every failure `q` and fixed cubical shell `r₁ < r₂` there is `β > 0` with
`P(D({ρ(·-z) ≤ r₁}, {ρ(·-z) ≥ r₂}) < β s) ≤ q` for every centre `z`. -/
def S18ShellCrossingQuantileInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (D : Ω → ExtMetric (Space d)) (s : Ω → ℝ) : Prop :=
  ∀ q : ℝ, 0 < q → ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ → ∃ β : ℝ, 0 < β ∧ ∀ z : Space d,
    P {ω | ∃ x y : Space d, cubicalRadius (x - z) ≤ r₁ ∧ r₂ ≤ cubicalRadius (y - z) ∧
      D ω (x, y) < ENNReal.ofReal (β * s ω)} ≤ ENNReal.ofReal q

/-- Rational access from `x` to a rational vertex `v` inside the open collar `U`
of cost at most `m`, in the actual internal metric of `U`. -/
def RationalAccess {d : ℕ} (A : ExtMetric (Space d)) (U : Set (Space d)) (x : Space d)
    (v : Fin d → ℚ) (m : ℝ) : Prop :=
  ∃ (hx : x ∈ U) (hv : HigherDimLFPP.ratPt v ∈ U),
    A.internal U (⟨x, hx⟩, ⟨HigherDimLFPP.ratPt v, hv⟩) ≤ ENNReal.ofReal m

/-- Local core attachment at one candidate centre: Proposition 11.2 / Lemma
12.9 (finite rational core attachments, SV-10.14–.16), Lemma 13.13 (terminal
parent segments in a ball of radius `u = c δ^a` cost `≤ δs/4` on an
occupation event chosen by a quantile, failure `≤ ζ/2`; XR-F10: fixed `ζ`)
and Proposition 3.3 (superexponential tail of the first good core depth,
SV-03.6–.12). For every tolerance `ζ`: deterministic local vertex sets
`Vloc z m` of size `≤ C₁ e^{C₂ m}`; on the occupation event and the success
event `Att δ z m` every eligible contact within `c δ^a` of `z` has a rational
access of cost `≤ δ s`; and the first good depth has the superexponential
tail, uniformly in `δ ∈ (0,1)` and the centre. -/
def S18LocalCoreAttachmentInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A : Ω → ExtMetric (Space d)) (U : Set (Space d)) (s : Ω → ℝ)
    (Contact : Ω → Space d → Prop) : Prop :=
  ∀ ζ : ℝ, 0 < ζ → ∃ (c a C₁ C₂ C c' : ℝ) (Occ : Set Ω)
      (Vloc : Space d → ℕ → Finset (Fin d → ℚ)) (Att : ℝ → Space d → ℕ → Set Ω),
    0 < c ∧ 0 < a ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 < C ∧ 0 < c' ∧
    P Occᶜ ≤ ENNReal.ofReal (ζ / 2) ∧
    (∀ z m, ((Vloc z m).card : ℝ) ≤ C₁ * Real.exp (C₂ * m)) ∧
    (∀ δ z m ω, ω ∈ Occ → ω ∈ Att δ z m → ∀ x, Contact ω x →
      cubicalRadius (x - z) ≤ c * δ ^ a →
      ∃ v ∈ Vloc z m, RationalAccess (A ω) U x v (δ * s ω)) ∧
    (∀ δ ∈ Ioo (0 : ℝ) 1, ∀ z (m : ℕ),
      (P {ω | ¬ ∃ m' ≤ m, ω ∈ Att δ z m'}).toReal ≤
        C * Real.exp (-c' * (m : ℝ) ^ 2 / Real.log ((m : ℝ) + 2)))

/-- Lemma 2.9 (prescribed-density all-point form, SV-02.16–.21 / E-24) applied
to the working events of the finite signed profile family (Lemma 13.26
sufficient working events, Q7 C2; SV-18.12 output) at admissible levels:
`Work ω z j` is the working event of the profile at the site `z`, radius
`64^j`. For every radius `R`, small `ε` and every set `J` of admissible levels
of `Win(ε,R)`, outside probability `≤ Cw e^{-aw|J|}` every point of the
macroscopic annulus has a working site within `64^j/2` at half of the levels
of `J`. -/
def S18WorkingLabelConcentrationInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Work : Ω → Space d → ℤ → Prop) (G : Set ℤ) : Prop :=
  ∃ Cw aw : ℝ, 0 < aw ∧ ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ε < 1 / 64 → ∀ J : Set ℤ,
    J ⊆ HigherDimLQGMetric.scaleWin ε R → J ⊆ G →
    P {ω | ¬ ∀ x ∈ cappedConstraint (0 : Space d) R,
      J.ncard ≤ 2 * {j ∈ J | ∃ z : Space d, cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧
        Work ω z j}.ncard} ≤ ENNReal.ofReal (Cw * Real.exp (-aw * J.ncard))

/-- Access from `x` to the menu point `p` inside the open collar `U`, of cost at
most `m`, in the actual internal metric of `U`. -/
def PointAccess {d : ℕ} (A : ExtMetric (Space d)) (U : Set (Space d)) (x p : Space d)
    (m : ℝ) : Prop :=
  ∃ (hx : x ∈ U) (hp : p ∈ U), A.internal U (⟨x, hx⟩, ⟨p, hp⟩) ≤ ENNReal.ofReal m

/-- `S18LocalCoreAttachmentInput` for a family (radii) in normalized coordinates
`nrm i`, with radius-uniform constants and local vertex sets. Producers as for
`S18LocalCoreAttachmentInput` (Prop. 11.2 / Lemma 12.9, Lemma 13.13, Prop. 3.3),
plus the scaling covariance of the normalized pair. -/
def S18UniformCoreAttachmentInput {d : ℕ} {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A : ι → Ω → ExtMetric (Space d)) (U : ι → Set (Space d))
    (s : ι → Ω → ℝ) (Contact : ι → Ω → Space d → Prop) (nrm : ι → Space d → Space d)
    (pt : ι → (Fin d → ℚ) → Space d) : Prop :=
  ∀ ζ : ℝ, 0 < ζ → ∃ (c a C₁ C₂ C c' : ℝ) (Occ : ι → Set Ω)
      (Vloc : Space d → ℕ → Finset (Fin d → ℚ)) (Att : ι → ℝ → Space d → ℕ → Set Ω),
    0 < c ∧ 0 < a ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 < C ∧ 0 < c' ∧
    (∀ i, P (Occ i)ᶜ ≤ ENNReal.ofReal (ζ / 2)) ∧
    (∀ z m, ((Vloc z m).card : ℝ) ≤ C₁ * Real.exp (C₂ * m)) ∧
    (∀ i δ z m ω, ω ∈ Occ i → ω ∈ Att i δ z m → ∀ x, Contact i ω x →
      cubicalRadius (nrm i x - z) ≤ c * δ ^ a →
      ∃ v ∈ Vloc z m, PointAccess (A i ω) (U i) x (pt i v) (δ * s i ω)) ∧
    (∀ i, ∀ δ ∈ Ioo (0 : ℝ) 1, ∀ z (m : ℕ),
      (P {ω | ¬ ∃ m' ≤ m, ω ∈ Att i δ z m'}).toReal ≤
        C * Real.exp (-c' * (m : ℝ) ^ 2 / Real.log ((m : ℝ) + 2)))

end PositiveQMetric
