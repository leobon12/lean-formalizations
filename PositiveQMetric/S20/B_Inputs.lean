import PositiveQMetric.Field.WhiteNoise
import PositiveQMetric.Metric.Weighted
import PositiveQMetric.S17.Profiles
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Literal pure-discount contracts and the backward prover's inputs

SV-20.21–SV-20.24, Proposition 13.42, paper pp. 92–94,
text lines 4859–4956. The metrics and their actual weighted/internal
distances are the shared `ExtMetric` objects. A chronological measure is
a finite nonatomic Borel measure on the parameter interval, represented
by its extension by zero to `ℝ`. Its mass is never identified with
arclength except in the explicitly named arclength specialization.

The named inputs below are open predecessors, as authorized by packet
PR-SV-20-B. They are not axioms or proofs of the corresponding steps.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.S20

/-- Nonnegative smooth profiles with compact support in the fixed region.
`SmoothCompactlySupportedIn` is reused from SV-17.18. -/
abbrev PureProfile {d : ℕ} (O : Set (Space d)) :=
  {f : Space d → ℝ // SmoothCompactlySupportedIn O f ∧ ∀ x, 0 ≤ f x}

/-- The literal Weyl discount associated with the nonnegative shift. -/
def discount {X : Type*} (ξ : ℝ) (f : X → ℝ) : X → ℝ :=
  fun x => Real.exp (-ξ * f x)

/-- The local weighted-length domination contract from the blueprint's
interface. There is no restriction on the finite mass outside the buffer. -/
def ChronologicalAdmissible {X : Type*} (D : ExtMetric X) (w : X → ℝ)
    (U : Set X) (P : ℝ → X) (μ : Measure ℝ) : Prop :=
  IsFiniteMeasure μ ∧ NullSingletonClass μ ∧ μ (Icc (0 : ℝ) 1)ᶜ = 0 ∧
    ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → MapsTo P (Icc a b) U →
      D.weightedLen w P a b ≤ μ (Icc a b)

/-- An actual chronological interval with a shortcut in `W` and a
subinterval supplying strictly positive own-region charge. The whole
active interval need not stay in `W`. -/
def ActiveWithOwnCharge {X : Type*} (E : ExtMetric X) (w : X → ℝ)
    (W : Set X) (c b : ℝ) (P : ℝ → X) (μ : Measure ℝ) : Prop :=
  ∃ a t : ℝ, 0 ≤ a ∧ a < t ∧ t ≤ 1 ∧ P a ∈ W ∧ P t ∈ W ∧
    ENNReal.ofReal b < μ (Icc a t) ∧
    E.weightedDistOn w W (P a, P t) < ENNReal.ofReal c * μ (Icc a t) ∧
    ∃ u v : ℝ, a ≤ u ∧ u ≤ v ∧ v ≤ t ∧ MapsTo P (Icc u v) W ∧
      ENNReal.ofReal b < μ (Icc u v)

/-- Original canonical restoration, bracketing every visit to the local
positive support. The connection uses the actual internal metric in `W`. -/
def InactiveRestore {X : Type*} (E : ExtMetric X) (W : Set X)
    (f : X → ℝ) (ε : ℝ) (P : ℝ → X) : Prop :=
  ∃ a t : ℝ, 0 ≤ a ∧ a < t ∧ t ≤ 1 ∧ ∃ ha : P a ∈ W, ∃ ht : P t ∈ W,
    (∀ s ∈ Icc (0 : ℝ) 1, 0 < f (P s) → s ∈ Icc a t) ∧
      E.internal W (⟨P a, ha⟩, ⟨P t, ht⟩) < ENNReal.ofReal ε

/-- The universal chronological local contract. All endpoints and all
support visits refer to actual points of the original path. -/
def ChronologicalContract {X : Type*} [TopologicalSpace X]
    (E D : ExtMetric X) (w f : X → ℝ) (U W : Set X) (c b ε : ℝ) : Prop :=
  ∀ (P : ℝ → X) (μ : Measure ℝ), ContinuousOn P (Icc (0 : ℝ) 1) →
    ChronologicalAdmissible D w U P μ → P 0 ∉ W → P 1 ∉ W →
    (∃ s ∈ Icc (0 : ℝ) 1, 0 < f (P s)) →
    ActiveWithOwnCharge E w W c b P μ ∨ InactiveRestore E W f ε P

/-- The active alternative of the local contract: both endpoints lie in the
annular path buffer `U`, where the chronological measure dominates weighted
length. Otherwise it is literally `ActiveWithOwnCharge` (shortcut in `W`,
own-region charge `J ⊆ I` with `P(J) ⊆ W`, the same chronological measure).
SV-20.22 needs the endpoints in `U`: only there does local length domination
give the metric continuity that moves witnessing times to rational times. -/
def LocalActiveWithOwnCharge {X : Type*} (E : ExtMetric X) (w : X → ℝ)
    (U W : Set X) (c b : ℝ) (P : ℝ → X) (μ : Measure ℝ) : Prop :=
  ∃ a t : ℝ, 0 ≤ a ∧ a < t ∧ t ≤ 1 ∧ P a ∈ U ∧ P t ∈ U ∧
    ENNReal.ofReal b < μ (Icc a t) ∧
    E.weightedDistOn w W (P a, P t) < ENNReal.ofReal c * μ (Icc a t) ∧
    ∃ u v : ℝ, a ≤ u ∧ u ≤ v ∧ v ≤ t ∧ MapsTo P (Icc u v) W ∧
      ENNReal.ofReal b < μ (Icc u v)

/-- The inactive alternative of the local contract: the two bracketing actual
contacts lie in the annular path buffer `U`; the canonical connection is the
actual internal metric of `W`. -/
def LocalInactiveRestore {X : Type*} (E : ExtMetric X) (U W : Set X)
    (f : X → ℝ) (ε : ℝ) (P : ℝ → X) : Prop :=
  ∃ a t : ℝ, 0 ≤ a ∧ a < t ∧ t ≤ 1 ∧ P a ∈ U ∧ P t ∈ U ∧
    ∃ ha : P a ∈ W, ∃ ht : P t ∈ W,
      (∀ s ∈ Icc (0 : ℝ) 1, 0 < f (P s) → s ∈ Icc a t) ∧
        E.internal W (⟨P a, ha⟩, ⟨P t, ht⟩) < ENNReal.ofReal ε

/-- The universal chronological contract with its witnesses in the dominated
buffer (the form produced by the SV-20.17–SV-20.21 construction, all of whose
contacts and shortcut endpoints lie in the annulus `U`). -/
def LocalChronologicalContract {X : Type*} [TopologicalSpace X]
    (E D : ExtMetric X) (w f : X → ℝ) (U W : Set X) (c b ε : ℝ) : Prop :=
  ∀ (P : ℝ → X) (μ : Measure ℝ), ContinuousOn P (Icc (0 : ℝ) 1) →
    ChronologicalAdmissible D w U P μ → P 0 ∉ W → P 1 ∉ W →
    (∃ s ∈ Icc (0 : ℝ) 1, 0 < f (P s)) →
    LocalActiveWithOwnCharge E w U W c b P μ ∨ LocalInactiveRestore E U W f ε P

theorem LocalActiveWithOwnCharge.toActive {X : Type*} {E : ExtMetric X} {w : X → ℝ}
    {U W : Set X} {c b : ℝ} {P : ℝ → X} {μ : Measure ℝ} (hUW : U ⊆ W)
    (h : LocalActiveWithOwnCharge E w U W c b P μ) : ActiveWithOwnCharge E w W c b P μ := by
  obtain ⟨a, t, ha, hat, ht, haU, htU, rest⟩ := h
  exact ⟨a, t, ha, hat, ht, hUW haU, hUW htU, rest⟩

theorem LocalInactiveRestore.toInactive {X : Type*} {E : ExtMetric X} {U W : Set X}
    {f : X → ℝ} {ε : ℝ} {P : ℝ → X} (h : LocalInactiveRestore E U W f ε P) :
    InactiveRestore E W f ε P := by
  obtain ⟨a, t, ha, hat, ht, -, -, rest⟩ := h
  exact ⟨a, t, ha, hat, ht, rest⟩

/-- The local contract implies the contract with witnesses anywhere in `W`. -/
theorem LocalChronologicalContract.toChronologicalContract {X : Type*} [TopologicalSpace X]
    {E D : ExtMetric X} {w f : X → ℝ} {U W : Set X} {c b ε : ℝ} (hUW : U ⊆ W)
    (h : LocalChronologicalContract E D w f U W c b ε) :
    ChronologicalContract E D w f U W c b ε := fun P μ hc hμ h0 h1 hvis =>
  (h P μ hc hμ h0 h1 hvis).imp (fun ha => ha.toActive hUW) (fun hi => hi.toInactive)

/-- Confined baseline crossings are specified geometrically, independently
of the profile. The insertion gain is a saving on every such finite path,
without a positive moment or an upper bound on its original length. -/
def InsertionGain {X : Type*} (D : ExtMetric X) (w : X → ℝ)
    (crossing : (ℝ → X) → Prop) (g : ℝ) : Prop :=
  ∀ P : ℝ → X, crossing P → D.len P 0 1 < ∞ →
    D.weightedLen w P 0 1 + ENNReal.ofReal g ≤ D.len P 0 1

/-- A deterministic profile's working event, with the prescribed inactive
budget. The geometric buffer and the crossing test are fixed parameters.
The contract is the local one (witnesses in the dominated buffer `U`); it
implies `ChronologicalContract` by `LocalChronologicalContract.toChronologicalContract`. -/
def ProfileWorks {d : ℕ} {Ω : Type*} {O : Set (Space d)}
    (E D : Ω → ExtMetric (Space d)) (ξ : ℝ) (U W : Set (Space d))
    (crossing : (ℝ → Space d) → Prop) (f : PureProfile O)
    (g c b ε : ℝ) (ω : Ω) : Prop :=
  InsertionGain (D ω) (discount ξ f.1) crossing g ∧
    LocalChronologicalContract (E ω) (D ω) (discount ξ f.1) f.1 U W c b ε

/-- SV-20.22: for each fixed deterministic smooth profile, the success
event asserting baseline gain and the universal chronological contract is
measurable in the completion of the local field sigma field. Here `law`
is the law on that fixed local Borel code space. -/
def ProfileSuccessMeasurableInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {O : Set (Space d)} (law : Measure Ω) (E D : Ω → ExtMetric (Space d))
    (ξ : ℝ) (U W : Set (Space d)) (crossing : (ℝ → Space d) → Prop) : Prop :=
  ∀ (f : PureProfile O) (g c b ε : ℝ),
    NullMeasurableSet {ω | ProfileWorks E D ξ U W crossing f g c b ε ω} law

/-- SV-20.15–SV-20.16, the baseline plateau and original crossing lower
quantile used by SV-20.23. The final fixed-depth weights remain below
the baseline weight, hence below `a₀` on the confined baseline shell.
`a` is the positive lower crossing bound, fixed before the inactive budget. -/
def BaselinePlateauInput {d : ℕ} {Ω : Type*} {O : Set (Space d)}
    (D : Ω → ExtMetric (Space d)) (ξ : ℝ)
    (crossing : (ℝ → Space d) → Prop) (construction : Set Ω)
    (constructed : Ω → PureProfile O) (a a₀ : ℝ) : Prop :=
  ∀ ω ∈ construction, ∀ P : ℝ → Space d, crossing P →
    ENNReal.ofReal a ≤ (D ω).len P 0 1 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, discount ξ (constructed ω).1 (P t) ≤ a₀

/-- SV-20.20–SV-20.21: after selecting a sufficiently large fixed depth,
every locally admissible chronological path has charged activity or original
canonical restoration with the reserved half-budget, with its shortcut
endpoints or restoration contacts in the annular path buffer `U`. The selected profile
and its positive threshold precede the tested paths. -/
def FixedDepthChronologicalInput {d : ℕ} {Ω : Type*} {O : Set (Space d)}
    (E D : Ω → ExtMetric (Space d)) (ξ : ℝ) (U W : Set (Space d))
    (construction : Set Ω) (constructed : Ω → PureProfile O)
    (c ε : ℝ) : Prop :=
  ∀ ω ∈ construction, ∃ b : ℝ, 0 < b ∧
    LocalChronologicalContract (E ω) (D ω) (discount ξ (constructed ω).1)
      (constructed ω).1 U W c b (ε / 2)

/-- SV-20.23: one deterministic countable catalog retains the baseline
gain, final ratio, positive threshold, prescribed inactive budget and
own-region charges of every construction profile. `construction` is the
event produced by SV-20.15–SV-20.21 at this prescribed budget. A baseline
gain `g₀` is fixed before that budget. -/
def CountablePureProfilesInput {d : ℕ} {Ω : Type*} {O : Set (Space d)}
    (E D : Ω → ExtMetric (Space d)) (ξ : ℝ) (U W : Set (Space d))
    (crossing : (ℝ → Space d) → Prop) (construction : Set Ω)
    (constructed : Ω → PureProfile O)
    (g₀ c₁ ε : ℝ) : Prop :=
  ∃ F : Set (PureProfile O), F.Countable ∧
    ∀ ω ∈ construction, ∃ f ∈ F,
      {x | 0 < f.1 x} ⊆ {x | 0 < (constructed ω).1 x} ∧
      ∃ b : ℝ, 0 < b ∧ ProfileWorks E D ξ U W crossing f (g₀ / 2) c₁ b ε ω

end PositiveQMetric.S20
