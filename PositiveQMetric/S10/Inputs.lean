import PositiveQMetric.S06.Inputs
import PositiveQMetric.S07.Envelopes
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Exact earlier-section inputs used by §§10–11

These predicates record only producing results from other blueprints, each
with its producing step in the docstring. No SV-10 conclusion is made into an
input, and no integer estimate is silently strengthened to a real-depth
estimate. (The θ-parameterized Proposition 8.2 input,
`S08ResidualCommonCoreInput`, lives in `S10/RealCore.lean` because it is stated
with the core vocabulary `S10Core`.) Inputs already defined by other packets
are reused, not redefined: `S05PointCrossingComparisonInput` (`S06/Inputs.lean`),
`S05TargetMenuInput`, `S05CheapArmsInput` (`S06/Inputs.lean`),
`ConvolutionDecompositionInput`, `FineRestrictionInput` (`S03/Inputs.lean`),
`S04WeightedErasureInput` (`S07/Inputs.lean`).

Field-level inputs (section `FieldInputs`): `E21RealDepthSupMomentInput` and
`E21RealDepthSupGaussianInput` (Lemmas 2.4–2.5 at bounded or real depth),
`S07DilatedReferenceMomentInput` and `S07DilatedFamilyMomentInput` ((7.4) on
compact families of dilated geometries).
-/

noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace PositiveQMetric

/-- Producing step SV-07.4, Lemma 7.1 / (7.2), paper text lines
1509–1526: for every positive slack there is a deletion threshold,
uniform in the nonnegative integer residual cutoff. This input has only
integer deletion depths, exactly as in the producing step. -/
def S07CrossingLargeGapInput (c : ℕ → ℝ) (chi : ℝ) : Prop :=
  ∀ delta : ℝ, 0 < delta → ∃ M : ℕ, ∀ s m : ℕ, M ≤ m →
    c s * pow2 (-(chi + delta) * m) ≤ c (s + m)

/-- Producing step **SV-07.13**, Proposition 7.4 / (7.6), text lines
1592–1610: "If `R_n` is unbounded, a sequence of contacts `C_n=c_n` tends to
infinity with `R_n → ∞` and `c_* ≤ A_n/B_n ≤ 1`." This is exactly the
conclusion of `simultaneous_records_of_comparisons` (`S07/Records.lean`),
whose two comparison premises (SV-07.11–07.12) are the outstanding part. -/
def S07SimultaneousRecordsInput (A c : ℕ → ℝ) (a : ℝ) : Prop :=
  ¬ BddAbove (Set.range (recordRatio A (crossingEnvelope c a))) →
  ∃ cstar : ℝ, 0 < cstar ∧ ∃ ns : ℕ → ℕ, StrictMono ns ∧
    Tendsto (fun i => recordRatio A (crossingEnvelope c a) (ns i)) atTop atTop ∧
    ∀ i, crossingEnvelope c a (ns i) = c (ns i) ∧
      cstar ≤ A (ns i) / combinedEnvelope A (crossingEnvelope c a) (ns i) ∧
      A (ns i) / combinedEnvelope A (crossingEnvelope c a) (ns i) ≤ 1

/-- Producing step **SV-07.15**, Lemma 7.5 / (7.7), text lines 1611–1636:
"For compact `V₀` compactly inside `B₂`, deterministic `x,y` have
`E[(D_n(x,y;B₂)/B_n)^p] ≤ M |x-y|^β` uniformly `n`." Here `U` is the open
domain `B₂`; the finite-cutoff `p`-th powers are integrable. -/
def S07ShortBridgeInput {E : Type*} [NormedAddCommGroup E] {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) (D : ℕ → Ω → E → E → ℝ) (B : ℕ → ℝ)
    (U : Set E) (p : ℝ) : Prop :=
  ∀ V₀ : Set E, IsCompact V₀ → V₀ ⊆ U → ∃ M β : ℝ, 0 ≤ M ∧ 0 < β ∧
    ∀ n : ℕ, ∀ x ∈ V₀, ∀ y ∈ V₀,
      Integrable (fun ω => (D n ω x y / B n) ^ p) μ ∧
      (∫ ω, (D n ω x y / B n) ^ p ∂μ) ≤ M * ‖x - y‖ ^ β

/-- Producing steps **SV-05.4–05.5**, Lemma 5.2 / (5.5), text lines
1221–1226: "For every fixed nondegenerate annulus A,
`P[D_n(across A) < e^{-t} C_n] ≤ C_A exp(-c_A t²/log(t+2))` for sufficiently
large t, uniformly in n." This is the exact conclusion shape of
`crossing_inverse_tail` (`S05/CrossingTail.lean`), whose own inputs remain
explicit there. `T n` is the crossing of the fixed annulus at cutoff `n`. -/
def S05InverseCrossingTailInput {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : ℕ → Ω → ℝ) (C : ℕ → ℝ) : Prop :=
  ∃ CA : ℝ, 0 < CA ∧ ∃ cA : ℝ, 0 < cA ∧ ∃ tA : ℝ, 2 ≤ tA ∧
    ∀ n : ℕ, ∀ t : ℝ, tA ≤ t →
      P.real {ω | T n ω < Real.exp (-t) * C n} ≤
        CA * Real.exp (-cA * t ^ 2 / Real.log (t + 2))

section FieldInputs

/-! ### Field-level inputs (Lemma 2.4–2.5 and (7.4) in the vocabulary of the
stationary convolution field `X : ℝ≥0 → Ω → C(Space d, ℝ)`) -/

open HigherDimLFPP
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ
open scoped NNReal

variable {d : ℕ}

/-- Producing step **SV-02.3–02.6 / E-21**, Lemma 2.5(1), text lines 421–425: "For
`m ≥ 0` and `u > 0`, `E exp{u sup |H_m|} ≤ e^{C_u (m+1)}`" on every fixed bounded
working region. Stated for the sharp field `H_t` at every real depth `t ≥ 0` on the cubes
`cbox(0,r)`, in two-sided form (`|H|`; equivalent by the symmetry `H ↦ -H` of the
centered Gaussian field). -/
def E21RealDepthSupMomentInput {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (H : ℝ≥0 → Ω → C(Space d, ℝ)) : Prop :=
  ∀ u r : ℝ, 0 < u → 0 < r → ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ≥0,
    Integrable (fun ω => Real.exp (u * ⨆ x : cbox (0 : Space d) r, |H t ω x|)) P ∧
    (∫ ω, Real.exp (u * ⨆ x : cbox (0 : Space d) r, |H t ω x|) ∂P) ≤
      Real.exp (C * ((t : ℝ) + 1))

/-- Producing step **SV-07.7**, (7.4), text lines 1560–1575: "Uniform
`E[(D_n(x,y;V)/B_n)^u] ≤ K_{u,V}` for `u = p,2p,4p` in compact buffered
deterministic point geometries", specialized to the compact family of dilated
reference geometries `(0, 2^θ e₁; 2^θ B₂)`, `θ ∈ [0,1]`, at order `u = p`. -/
def S07DilatedReferenceMomentInput {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → C(Space d, ℝ)) (ξ : ℝ) (B : ℕ → ℝ) (p : ℝ) : Prop :=
  ∃ K : ℝ, ∀ (n : ℕ) (θ : ℝ≥0), θ ≤ 1 →
    Integrable (fun ω => (lfppDistOn ξ (X n ω) (obox (0 : Rd d) (2 * (2 : ℝ) ^ (θ : ℝ))) 0
      (((2 : ℝ) ^ (θ : ℝ)) • e₁ d) / B n) ^ p) P ∧
    (∫ ω, (lfppDistOn ξ (X n ω) (obox (0 : Rd d) (2 * (2 : ℝ) ^ (θ : ℝ))) 0
      (((2 : ℝ) ^ (θ : ℝ)) • e₁ d) / B n) ^ p ∂P) ≤ K

/-- Producing step **SV-02.3–02.6 / E-21**: Lemma 2.4, (2.11) (text lines 393–397),
applied to the bounded-depth supremum, whose mean is bounded by Lemma 2.5(1) (text
lines 421–425). Blueprint SV-10.11 (line 248): "the bounded-depth coarse infimum
… has the stronger Gaussian `exp(-c(log T)²)` tail". Stated for the sharp field
`H_t` (`t ≤ 1`) on the cubes `cbox(0,r)`, constants uniform in `t`. -/
def E21RealDepthSupGaussianInput {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (H : ℝ≥0 → Ω → C(Space d, ℝ)) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ Cg cg : ℝ, 0 < Cg ∧ 0 < cg ∧ ∀ t : ℝ≥0, t ≤ 1 → ∀ x : ℝ, 0 ≤ x →
    P.real {ω | x < ⨆ z : cbox (0 : Space d) r, |H t ω z|} ≤ Cg * Real.exp (-cg * x ^ 2)

/-- Producing step **SV-07.7**, (7.4), text lines 1560–1575: "Uniform
`E[(D_n(x,y;V)/B_n)^u] ≤ K_{u,V}` for `u = p,2p,4p` in compact buffered
deterministic point geometries", for the compact family `Γ` of geometries
`(x_g, y_g; V_g)` together with its dilates by `2^θ ∈ [1,2]` (again a compact
buffered family), at order `u = 4p`. -/
def S07DilatedFamilyMomentInput {Ω Γ : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → C(Space d, ℝ)) (ξ : ℝ) (B : ℕ → ℝ) (p : ℝ)
    (x y : Γ → Rd d) (V : Γ → Set (Rd d)) : Prop :=
  ∃ K : ℝ, ∀ (n : ℕ) (θ : ℝ≥0), θ ≤ 1 → ∀ g : Γ,
    Integrable (fun ω => (lfppDistOn ξ (X n ω) ((fun z => ((2 : ℝ) ^ (θ : ℝ)) • z) '' V g)
      (((2 : ℝ) ^ (θ : ℝ)) • x g) (((2 : ℝ) ^ (θ : ℝ)) • y g) / B n) ^ (2 * (2 * p))) P ∧
    (∫ ω, (lfppDistOn ξ (X n ω) ((fun z => ((2 : ℝ) ^ (θ : ℝ)) • z) '' V g)
      (((2 : ℝ) ^ (θ : ℝ)) • x g) (((2 : ℝ) ^ (θ : ℝ)) • y g) / B n) ^ (2 * (2 * p)) ∂P) ≤ K

end FieldInputs

end PositiveQMetric
