import PositiveQMetric.Metric.Weighted
import HigherDimLFPP.Frozen.Rd
import PositiveQMetric.S12.B_21_Buffered
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import PositiveQMetric.S14.DenseBlocks
import PositiveQMetric.S14.ProfileDichotomy

/-!
# Exact inputs of SV-14 from other parts of the paper

`FineBufferBlocksInput` (SV-12.16), `DInverseCrossingInput` (Theorem 11.1 / §12,
Lemma 13.2), `CoarseOscillationInput` (Lemma 2.5) and
`AnnularMixedDensityInput` (Lemma 2.9 applied to the SV-14.17 labels).
The scalar Gaussian input `CoarseSphereAverageIncrementInput` is in
`CoreInputs.lean`; the PR-SV-14-B interfaces are in `B_Inputs.lean`.

## Upper mesh

SV-14.11 consumes the complete fine-buffer independence conclusion of
SV-12.16 (paper Proposition 12.17). The code `S` includes the complete local
fine metric block and its white-noise restriction. It is not a field-only
measurability assertion. Buffered distances below are the actual weighted
internal distances of the shared metric vocabulary.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open HigherDimLFPP
open scoped ENNReal

namespace PositiveQMetric.S14

/-- Producing step SV-12.16, Proposition 12.17: for arbitrary finitely many
separated compact buffers, the complete fine blocks and complementary
noise are mutually independent. Every smaller-open-buffer metric coordinate
is a measurable function of its complete block and is the actual intrinsic
coordinate of `e^{-ξg_s} · E`. The footprint uses Euclidean distance on `Rd d`.
No finite-range label conclusion or upper-mesh conclusion is an assumption.

`noise` is the existing whole-white-noise restriction map. `blockNoise` reads
that same restriction from the complete block code. The finite family and
its buffer sizes are quantified after the deterministic support radius.
-/
def FineBufferBlocksInput {d : ℕ} {Ω S N : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] [StandardBorelSpace S]
    [MeasurableSpace N] [StandardBorelSpace N]
    (P : Measure Ω) (E : Ω → ExtMetric (Rd d))
    (ξ R_K : ℝ) (g : ℝ → Ω → Rd d → ℝ)
    (noise : Set (Rd d × ℝ) → Ω → N)
    (block : Set (Rd d) → ℝ → ℝ → Ω → S) (blockNoise : S → N) : Prop :=
  Measurable blockNoise ∧
  ∀ (ι : Type) [Fintype ι] (K U : ι → Set (Rd d)) (Δ s δ : ℝ),
    (∀ i, IsCompact (K i)) → (∀ i, IsOpen (U i)) → (∀ i, U i ⊆ K i) →
    0 < Δ → 0 < s → s < 1 → 0 < δ → 2 * (R_K * s + δ) < Δ →
    (∀ i j, i ≠ j → ∀ x ∈ K i, ∀ y ∈ K j, Δ ≤ dist x y) →
    let A : ι → Set (Rd d × ℝ) := fun i =>
      {p | 0 < p.2 ∧ p.2 < s ∧
        Metric.infEDist p.1 (K i) < ENNReal.ofReal (R_K * s + δ)}
    (∀ i, Measurable (block (K i) s δ)) ∧
    iIndepFun (fun k : Sum ι Unit => fun ω =>
      match k with
      | Sum.inl i => Sum.inl (block (K i) s δ ω)
      | Sum.inr _ => Sum.inr (noise (⋃ i, A i)ᶜ ω)) P ∧
    (∀ i, blockNoise ∘ block (K i) s δ =ᵐ[P] noise (A i)) ∧
    ∀ i : ι, ∃ coordinate : S → S12.RationalPairArray d,
      Measurable coordinate ∧ ∀ᵐ ω ∂P,
        (∀ q : S12.Backward.RationalPairsIn (U i),
          coordinate (block (K i) s δ ω) q.1 =
            (E ω).weightedDistOn (fun z => Real.exp (-ξ * g s ω z)) (U i)
              (HigherDimLFPP.ratPt q.1.1, HigherDimLFPP.ratPt q.1.2)) ∧
        ∀ p : U i × U i,
          S12.Backward.localRationalEnvelope (U i) (coordinate (block (K i) s δ ω))
              (p.1, p.2) =
            (E ω).weightedDistOn (fun z => Real.exp (-ξ * g s ω z)) (U i) (p.1, p.2)


open Filter in
/-- The actual crossing of the closed cubical annulus `A(z,r)`: the infimum of
`D(x,y)` over its two boundary components. -/
def annulusCross {d : ℕ} (D : ExtMetric (Fin d → ℝ)) (z : Fin d → ℝ) (r : ℝ) : ℝ≥0∞ :=
  ⨅ (x : Fin d → ℝ) (_ : ‖x - z‖ = r) (y : Fin d → ℝ) (_ : ‖y - z‖ = 2 * r), D (x, y)

open Filter in
/-- Producing steps Theorem 11.1 (transferred through §12, SV-13.3) for a
canonical D, Lemma 13.2 (SV-13.12–16) for a strong D: a uniform first inverse
moment of the actual annulus crossing in the unit `sᴰ_r(z) = cᴰ_r e^{ξh_r(z)}`. -/
def DInverseCrossingInput {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (D : Ω → LSCMetric (Fin d → ℝ)) (sD : (Fin d → ℝ) → ℝ → Ω → ℝ) : Prop :=
  ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (z : Fin d → ℝ) (r : ℝ), 0 < r →
    AEMeasurable (fun ω => ENNReal.ofReal (sD z r ω) / annulusCross (D ω).toExtMetric z r) P ∧
    ∫⁻ ω, ENNReal.ofReal (sD z r ω) / annulusCross (D ω).toExtMetric z r ∂P ≤ C

open Filter in
/-- Producing step Lemma 2.5 (SV-02.3–.6 / E-21), rescaled: the coarse field
`G_r` deleted at scale `γ r` has uniformly small oscillation on the fixed
working annulus. For every `p > 0` one deterministic `M`, uniform in `z, r`. -/
def CoarseOscillationInput {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (G : ℝ → Ω → (Fin d → ℝ) → ℝ) : Prop :=
  ∀ p : ℝ, 0 < p → ∃ M : ℝ, 0 ≤ M ∧ ∀ (z : Fin d → ℝ) (r : ℝ), 0 < r →
    P {ω | ∀ x ∈ workingAnnulus z r, |G r ω x - G r ω z| ≤ M}ᶜ ≤ ENNReal.ofReal p

open Classical Filter in
/-- Producing steps: Lemma 2.9 every-point density with a prescribed success
fraction (E-24, `PositiveQMetric.e24_many_good_annuli_every_point_prescribed`)
applied to the high-probability local mixed success labels of SV-14.17
(Proposition 13.8 and its fine-block restoration, (13.10)). Geometric
constants `L, a` come first; for each `ε, q > 0` there are deterministic
`K > 0, C ≥ 0` and one probability-one event on which, in every integer box
and at all large stages `s`, every point `x` has a common center `z` deep in
the holes of the candidate annuli of radii `2^-(s+Li)`, `i ≤ s/L`, and a
fraction `≥ 1-q` of them have mixed success with coefficients
`(ε, K·R_(2^-(s+Li)))` and seed range `C`. -/
def AnnularMixedDensityInput {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (D E : Ω → ExtMetric (Fin d → ℝ)) (cD cE : ℝ → ℝ) : Prop :=
  ∃ (L : ℕ) (a : ℝ), 1 ≤ L ∧ 0 ≤ a ∧ a < 1 ∧
    ∀ ε : ℝ, 0 < ε → ∀ q : ℝ, 0 < q → ∃ K C : ℝ, 0 < K ∧ 0 ≤ C ∧
      ∀ᵐ ω ∂μ, ∀ R : ℕ, ∀ᶠ s in atTop, ∀ x : Fin d → ℝ, ‖x‖ ≤ R →
        ∃ z : Fin d → ℝ,
          (∀ i : Fin (s / L + 1), ‖x - z‖ < a * (2⁻¹ : ℝ) ^ (s + L * i.val)) ∧
          (1 - q) * ((s / L + 1 : ℕ) : ℝ) ≤
            ((Finset.univ.filter (fun i : Fin (s / L + 1) =>
              MixedSuccess (D ω) (E ω) ε (K * dyadicProfileRatio cD cE (s + L * i.val)) C z
                ((2⁻¹ : ℝ) ^ (s + L * i.val)))).card : ℝ)


end PositiveQMetric.S14
