import PositiveQMetric.Metric.ContinuousWeights
import PositiveQMetric.S18.Constrained
import PositiveQMetric.Field.Mollifier
import HigherDimLQGMetric.Freq.ScaleCount
import HigherDimLQGMetric.CM.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Explicit predecessor conclusions for the backward SV-18 prover

These are conditional interfaces, not proved dependencies or replacements for
Proposition 13.31. Each predicate records only the indicated predecessor's
conclusion on the project's actual extended-metric carrier.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

/-- SV-18.13, comparison conclusion: `0 < c* ≤ C < ∞` and
`c* D ≤ E ≤ C D` simultaneously on all pairs, on one common probability-one
event. The real carrier of the deterministic constants ensures finiteness. -/
def S18OptimalComparisonBoundsInput {X Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (D E : Ω → ExtMetric X) (c C : ℝ) : Prop :=
  0 < c ∧ c ≤ C ∧ ∀ᵐ ω ∂P, ∀ x y,
    ENNReal.ofReal c * D ω (x, y) ≤ E ω (x, y) ∧
      E ω (x, y) ≤ ENNReal.ofReal C * D ω (x, y)

/-- SV-18.24, conclusion for either the weak canonical pair or the exactly
covariant comparable canonical/strong pair: `c* = C`. This input carries no
claim that its quantitative density/counting predecessors are discharged.
The conditional provider is `s18_optimal_constants_equal` in `B_24`. -/
def S18OptimalConstantsEqualInput (c C : ℝ) : Prop := c = C

/-- Definition 1.1(iii), or the already established simultaneous weighted
identities in the canonical weak setting: on one base event, for every
continuous perturbation the shifted assignment is the Weyl scaling. -/
def S18SimultaneousWeylInput {X Ω : Type*} [TopologicalSpace X]
    [MeasurableSpace Ω] (P : Measure Ω) (ξ : ℝ) (D : Ω → ExtMetric X)
    (Df : Ω → C(X, ℝ) → ExtMetric X) : Prop :=
  ∀ᵐ ω ∂P, ∀ (f : C(X, ℝ)) (p : X × X),
    Df ω f p = (D ω).weightedDistOn (fun z => Real.exp (ξ * f z)) Set.univ p


/-- Literal capped-witness probability, with center zero in the normalized
coordinate system. `s R ω` is the raw common unit at physical radius `R`. -/
def S18CappedProbability {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (D E : Ω → ExtMetric (Space d))
    (s : ℝ → Ω → ℝ) (AH c R : ℝ) : ℝ≥0∞ :=
  P {ω | CappedWitness (D ω) (E ω) 0 R c (s R ω) AH}

/-- The deterministic set of levels defined by probabilities of local events. -/
def S18CappedGoodLevels {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (D E : Ω → ExtMetric (Space d))
    (s : ℝ → Ω → ℝ) (AH p c : ℝ) : Set ℤ :=
  {j | ENNReal.ofReal p ≤ S18CappedProbability P D E s AH c ((64 : ℝ) ^ j)}

/-- Literal three-quarter density in the base-64 window. -/
def S18ScaleDensity (G : Set ℤ) (ε R : ℝ) : Prop :=
  (3 / 4 : ℝ) * (HigherDimLQGMetric.scaleWin ε R).ncard ≤
    ({j ∈ HigherDimLQGMetric.scaleWin ε R | j ∈ G} : Set ℤ).ncard

/-- Literal density at a prescribed fraction `θ` in the base-64 window
`Win(ε,R)`; `S18ScaleDensity` is the case `θ = 3/4`. Used for the profile
levels after the fixed microscopic index shift of SV-18.24 step 3. -/
def S18ScaleDensityAt (θ : ℝ) (G : Set ℤ) (ε R : ℝ) : Prop :=
  θ * (HigherDimLQGMetric.scaleWin ε R).ncard ≤
    ({j ∈ HigherDimLQGMetric.scaleWin ε R | j ∈ G} : Set ℤ).ncard

/-- Literal buffered-witness probability in the closed annular template.
The geometric clearance and endpoint margins are physical multiples of `R`. -/
def S18BufferedProbability {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (D E : Ω → ExtMetric (Space d))
    (s : ℝ → Ω → ℝ) (c aBuf ABuf ρBuf ρEnd R : ℝ) : ℝ≥0∞ :=
  P {ω | BufferedWitness (D ω) (E ω) (cappedConstraint 0 R)
    c (s R ω) aBuf ABuf (ρBuf * R) (ρEnd * R)}

/-- SV-18.2 and SV-18.13, the optimality/extraction conclusion after
normalization: every threshold strictly below the optimal upper comparison
constant has a buffered witness of positive probability at some radius.
No uniform probability in this threshold is asserted. -/
def S18OptimalBufferedWitnessInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (D E : Ω → ExtMetric (Space d))
    (s : ℝ → Ω → ℝ) (C : ℝ) : Prop :=
  ∀ v : ℝ, 0 < v → v < C →
    ∃ R p aBuf ABuf ρBuf ρEnd : ℝ,
      0 < R ∧ 0 < p ∧ 0 < aBuf ∧ 0 < ABuf ∧ 0 < ρBuf ∧ 0 < ρEnd ∧
      ENNReal.ofReal p ≤ S18BufferedProbability P D E s v aBuf ABuf ρBuf ρEnd R

/-- SV-18.5, its uniform density conclusion specialized to the closed annular
buffered template used by SV-18.6. The inner cutoff is chosen from the fixed
buffered probability and margins before quantifying over radius. The witness
threshold is exactly `u = C₀ - γ/8`, `γ = (C₀-c)aH/AH`. -/
def S18UniformCappedDensityInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (D E : Ω → ExtMetric (Space d))
    (s : ℝ → Ω → ℝ) (C₀ aH AH pStar : ℝ) : Prop :=
  ∀ c : ℝ, C₀ / 2 ≤ c → c < C₀ →
    ∀ p aBuf ABuf ρBuf ρEnd : ℝ,
      0 < p → 0 < aBuf → 0 < ABuf → 0 < ρBuf → 0 < ρEnd →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ R : ℝ, 0 < R →
        ENNReal.ofReal p ≤ S18BufferedProbability P D E s
          (C₀ - (C₀ - c) * aH / AH / 8) aBuf ABuf ρBuf ρEnd R →
        ∀ ε ∈ Set.Ioo 0 ε₀,
          S18ScaleDensity (S18CappedGoodLevels P D E s AH pStar c) ε R

/-- SV-18.6, uniform capped-to-buffered conclusion: fixed capped constants
and probability give common deterministic buffered lengths and margins, and
buffered probability at least half the capped lower bound, uniformly in the
threshold on the fixed upper half-interval and in radius. -/
def S18CappedToBufferedInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (D E : Ω → ExtMetric (Space d))
    (s : ℝ → Ω → ℝ) (C₀ AH qCap : ℝ) : Prop :=
  ∃ aBuf ABuf ρBuf ρEnd : ℝ,
    0 < aBuf ∧ 0 < ABuf ∧ 0 < ρBuf ∧ 0 < ρEnd ∧
    ∀ c : ℝ, C₀ / 2 ≤ c → c < C₀ → ∀ R : ℝ, 0 < R →
      ENNReal.ofReal qCap ≤ S18CappedProbability P D E s AH c R →
      ENNReal.ofReal (qCap / 2) ≤
        S18BufferedProbability P D E s c aBuf ABuf ρBuf ρEnd R

/-- SV-18.23, fixed-threshold upper-witness suppression, with its choice
order explicit. For every prescribed microscopic cutoff choose one smaller
fixed microscopic scale and then one fixed upper threshold. Suppression holds
at each macro radius whose inner reverse levels have the stated density.
Finite trial/profile shifts and the common environment are part of the
producing step's proof, not an assumed density of arbitrary sliding windows. -/
def S18FixedThresholdSuppressionInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (D E : Ω → ExtMetric (Space d))
    (s : ℝ → Ω → ℝ) (C AHup pUp AHrev pRev b₂ : ℝ) : Prop :=
  ∀ ε₀ : ℝ, 0 < ε₀ → ∃ ε : ℝ, 0 < ε ∧ ε < min 1 ε₀ ∧
    ∃ u : ℝ, C / 2 ≤ u ∧ u < C ∧ ∀ R : ℝ, 0 < R →
      S18ScaleDensity (S18CappedGoodLevels P E D s AHrev pRev b₂) ε R →
      S18CappedProbability P D E s AHup u R < ENNReal.ofReal (pUp / 2)


/-- SV-18.15/SV-18.19, the pointwise weighted many-output conclusion on the
macro near-maximal event with the common environment. `A e b m ω` denotes
its size-`m` output count for endpoint index `e` and deterministic bin `b`.
Only finite deterministic menus/bins occur in the existential quantifiers. -/
def S18WeightedOutputCountInput {Ω ι β : Type*}
    (event : Set Ω) (menu : Finset ι) (bins : Finset β)
    (A : ι → β → ℕ → Ω → ℝ) (q : β → ℝ)
    (r k : ℕ) (c v : ℝ) : Prop :=
  ∀ ω ∈ event, ∃ e ∈ menu, ∃ b ∈ bins,
    c * v ^ k ≤ ∑ m ∈ Finset.Icc r k, q b ^ m * A e b m ω

/-- SV-18.22, the weighted output expectation conclusion, simultaneously
for the finite deterministic endpoint/bin universe. Integrability is a
property of the finite counts. The Gaussian bound is `q^m E A_m ≤ C ε^(γm)`;
no probability estimate for the near-maximal event is assumed. -/
def S18OutputMomentInput {Ω ι β : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (menu : Finset ι) (bins : Finset β)
    (A : ι → β → ℕ → Ω → ℝ) (q : β → ℝ)
    (r k : ℕ) (C ε γ : ℝ) : Prop :=
  ∀ e ∈ menu, ∀ b ∈ bins, ∀ m ∈ Finset.Icc r k,
    Integrable (A e b m) P ∧
      q b ^ m * (∫ ω, A e b m ω ∂P) ≤ C * ε ^ (γ * (m : ℝ))

/-- SV-18.14, capped-to-menu event transfer at each fixed microscopic accuracy.
`event ε R` is the menu near-maximal event with the common environment;
`bad ε R` is the union of its common geometric/environment failures. The
threshold is fixed after ε and before radius. The producing steps must
identify those events with their literal metric predicates and prove this
inclusion. It asserts neither suppression nor a probability bound. -/
def S18UpperCappedMenuTransferInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (_P : Measure Ω) (D E : Ω → ExtMetric (Space d))
    (s : ℝ → Ω → ℝ) (C AH εMax : ℝ)
    (event bad : ℝ → ℝ → Set Ω) : Prop :=
  ∀ ε ∈ Set.Ioo 0 εMax, ∃ u : ℝ, C / 2 ≤ u ∧ u < C ∧
    ∀ R : ℝ, 0 < R →
      {ω | CappedWitness (D ω) (E ω) 0 R u (s R ω) AH} ⊆ bad ε R ∪ event ε R

/-- SV-18.14, polynomial cardinality of deterministic endpoint-menu pairs,
after substituting `δ = ε^(B₀+1)`. The numerical substitution itself is
`s18_endpoint_menu_power`; in the source `Ecost = 2K₀(B₀+1)`. -/
def S18EndpointMenuCardinalityInput {ι : Type*} (menu : ℝ → Finset ι)
    (CM Ecost εMax : ℝ) : Prop :=
  ∀ ε ∈ Set.Ioo 0 εMax, (menu ε).card ≤ CM * ε ^ (-Ecost)

/-- SV-18.15, the logarithmic cost of enumerating all deterministic bins. -/
def S18BinCardinalityInput {β : Type*} (bins : ℝ → Finset β)
    (CB : ℝ) (a : ℕ) (εMax : ℝ) : Prop :=
  ∀ ε ∈ Set.Ioo 0 εMax, (bins ε).card ≤ CB * (Real.log ε⁻¹) ^ a

/-- SV-18.3/SV-18.14/SV-18.15, the single common failure event, with its
tolerance fixed below the uniform upper-witness probability before menu/bin
enumeration. It is uniform in the normalized macro radius. -/
def S18CommonEnvironmentFailureInput {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (bad : ℝ → ℝ → Set Ω) (pUp εMax : ℝ) : Prop :=
  ∀ ε ∈ Set.Ioo 0 εMax, ∀ R : ℝ, 0 < R → P.real (bad ε R) ≤ pUp / 8

/-- SV-18.15, the deterministic size-`m` label universe (SV-18.22: "the
deterministic `m`-label universe has `≤ (Hε^(-2d))^m` subsets"), at every
endpoint pair, bin and output size `m ∈ [r,k]`. -/
def S18LabelUniverseCardInput {ι β L : Type*} (d : ℕ)
    (menu : Finset ι) (bins : Finset β) (r k : ℕ)
    (U : ι → β → ℕ → Finset L) (H ε : ℝ) : Prop :=
  ∀ e ∈ menu, ∀ b ∈ bins, ∀ m ∈ Finset.Icc r k,
    ((U e b m).card : ℝ) ≤ (H * ε ^ (-2 * (d : ℝ))) ^ m

open Classical in
/-- SV-18.21, the shifted-output bound `B_m(h) ≤ C_k q^(-(m-r_m))`, read in
the library's pinned representation `shiftNorm h f_Z = h + f_Z - (f_Z)_1(0)`.
This is SV-18.21's conclusion after SV-18.22's pinning identification: the
normalized events, units and selector inputs are invariant under the common
constant Weyl factor, so the pinned shifted count is `B_m`. It is NOT an
assertion that pinned and unpinned events coincide for an arbitrary event.
`Ev e b m Z` is the Borel representative of the output event `A_Z`, `F e b m Z`
the summed profile `f_Z`, `active m = r_m = ⌈κ₂ m⌉`, and `K = C_k`. -/
def S18PinnedShiftedCountInput {d : ℕ} {Ω ι β L : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (h : Ω → Distribution d)
    (menu : Finset ι) (bins : Finset β) (r k : ℕ)
    (U : ι → β → ℕ → Finset L) (Ev : ι → β → ℕ → L → Set (Distribution d))
    (F : ι → β → ℕ → L → C(Space d, ℝ)) (q : β → ℝ) (active : ℕ → ℕ)
    (K : ℝ) : Prop :=
  ∀ e ∈ menu, ∀ b ∈ bins, ∀ m ∈ Finset.Icc r k, ∀ᵐ ω ∂P,
    (((U e b m).filter (fun Z =>
        HigherDimLQGMetric.shiftNorm (h ω) (F e b m Z) ∈ Ev e b m Z)).card : ℝ) ≤
      K * q b ^ (-((m : ℝ) - active m))

end PositiveQMetric
