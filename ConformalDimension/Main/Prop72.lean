import ConformalDimension.Graph.Weights
import LBMHigherDim.Frozen.CanonGMC
import HigherDimLQGMetric.Frozen.IsWholeSpaceLGF
import HigherDimLQGMetric.Frozen.SphereAvg
import HigherDimLQGMetric.Frozen.AddConst

/-!
# Proposition 7.2: the exact statement consumed by the assembly of Theorem 1.2 (packet ASM-pre, item 1)

`Prop72Statement d γ ξ D` is Proposition 7.2 of the paper (blueprint C §C.7.3.5, blueprint A §A9.6 (I3), `m = 1`) for
the objects of the frozen `theorem12` (`d ≥ 2`, `0 < γ < √(2d)`, `ξ > 0`, `D` strong at `(ξ, d/γ + γ/2)`; these
hypotheses are NOT part of the statement: they are the hypotheses under which packet PC7 proves it), written in exactly
the shape of the hypothesis of `ConformalDimension.Graph.productDecay_of_tsum_ne_top`:

for every `p > d` there are parameters `α, ζ, η` satisfying the constraints `ParamsA α ζ η` of part A and an exponent
`q > γ/ξ` such that for every `q₀ ∈ (γ/ξ, q)`, every probability space `(Ω, P)` (`Ω : Type`) and every whole-space
log-correlated field `h` on it, almost surely, for every compact `K ⊆ ℝ^d`,
`Σ_{n ≥ 0} α^{−q₀ (n+1)} ∫⁻_K (∏_{j=1}^{n+1} v_j(x))^p dµ(x) < ∞`,
where `h̄ = h − h₁(0)` is the normalized field (`addConst (h ω) (-sphereAvg (h ω) 1 0)`), `µ = canonGMC γ h̄` (the same
measure as in `ConformalDimension.BallMass.prop62`) and `v_j = vWeight (D h̄) α ζ η 1 1 j` (blueprint A Node A8.L82 for
the metric `D_{h̄}`, scales `r_j = α^j`, `u_j = α^{j−1+ζ}`).

**Why the weights of `D_{h̄}` (not `D_h`).** `IsWholeSpaceLGF` allows an arbitrary, possibly random, additive constant,
and `D_h = e^{ξ h₁(0)} D_{h̄}` rescales every hull radius by a random factor, so the weights of `D_h` at the fixed
scales `α^j` are those of `D_{h̄}` at the random initial scale `e^{−ξ h₁(0)}`. With `D_{h̄}` the event is a function of
the normalized field alone (unique law), as in the blueprint's proof (C.7.3.5 roots `h̄`), and the passage from `D_{h̄}`
to `D_h` is done once, deterministically, in the assembly (`ConformalDimension.Main.Theorem12Assembly`: Theorem A is
applied to `D_{h̄}`, and the conclusion of Theorem 1.2 is invariant under multiplying the metric by a positive constant).
The form with the weights of `D_h` (the packet's first wording) implies this one:
`ConformalDimension.prop72Statement_of_unnormalized`.

`prop72Statement_of_closedBall` reduces the statement to the closed Euclidean balls `B̄(0, k)`, `k ∈ ℕ`, with the
almost-sure quantifier inside `∀ k` (the form the blueprint's proof produces: one expectation bound per ball).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ConformalDimension

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open LBMHigherDim (canonGMC)
open ConformalDimension.Graph (ParamsA vWeight)

/-- **Proposition 7.2** (blueprint C §C.7.3.5; blueprint A §A9.6 (I3), `m = 1`), in the shape consumed by
`Graph.productDecay_of_tsum_ne_top`: for every `p > d` there are `α ζ η` with `ParamsA α ζ η` and `q > γ/ξ` such that
for every `q₀ ∈ (γ/ξ, q)`, every probability space and every whole-space LGF `h`, almost surely, for every compact `K`,
`Σ_n α^{−q₀(n+1)} ∫⁻_K (∏_{j=1}^{n+1} v_j)^p d(canonGMC γ h̄) ≠ ∞`, with `h̄ = h − h₁(0)` and
`v_j = vWeight (D h̄) α ζ η 1 1 j`. The target of packet PC7 (under the hypotheses of the frozen `theorem12`). -/
def Prop72Statement (d : ℕ) (γ ξ : ℝ) (D : DistRd d → ContMetric d) : Prop :=
  ∀ p : ℝ, (d : ℝ) < p → ∃ α ζ η : ℝ, ParamsA α ζ η ∧ ∃ q : ℝ, γ / ξ < q ∧
    ∀ q₀ : ℝ, γ / ξ < q₀ → q₀ < q →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistRd d), IsWholeSpaceLGF h P →
      ∀ᵐ ω ∂P, ∀ K : Set (Rd d), IsCompact K →
        ∑' n : ℕ, ENNReal.ofReal (α ^ (-(q₀ * ((n + 1 : ℕ) : ℝ)))) *
          ∫⁻ x in K, ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 (n + 1),
            vWeight (D (addConst (h ω) (-sphereAvg (h ω) 1 0))) α ζ η 1 1 (j : ℤ) x) ^ p)
            ∂(canonGMC γ (addConst (h ω) (-sphereAvg (h ω) 1 0))) ≠ ∞

/-- Monotonicity in the set: if the series of Proposition 7.2 is finite for every closed ball `B̄(0, k)`, `k ∈ ℕ`, it is
finite for every compact set (deterministic; any metric `D` and measure `μ`). -/
theorem tsum_ne_top_of_closedBall {d : ℕ} {D : ContMetric d} {μ : Measure (Rd d)} {α ζ η q₀ p : ℝ}
    (h : ∀ k : ℕ, ∑' n : ℕ, ENNReal.ofReal (α ^ (-(q₀ * ((n + 1 : ℕ) : ℝ)))) *
      ∫⁻ x in Metric.closedBall (0 : Rd d) k,
        ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 (n + 1), vWeight D α ζ η 1 1 (j : ℤ) x) ^ p) ∂μ ≠ ∞) :
    ∀ K : Set (Rd d), IsCompact K →
      ∑' n : ℕ, ENNReal.ofReal (α ^ (-(q₀ * ((n + 1 : ℕ) : ℝ)))) *
        ∫⁻ x in K, ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 (n + 1), vWeight D α ζ η 1 1 (j : ℤ) x) ^ p) ∂μ ≠ ∞ := by
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Rd d)
  obtain ⟨k, hk⟩ := exists_nat_ge R
  refine ne_top_of_le_ne_top (h k) (ENNReal.tsum_le_tsum fun n => ?_)
  exact mul_le_mul_right (lintegral_mono_set fun x hx => Metric.closedBall_subset_closedBall hk (hR hx)) _

/-- **Reduction of Proposition 7.2 to balls** (blueprint C §C.7.3.5, first line of the proof): it suffices that, for every
`k ∈ ℕ`, almost surely the series is finite for `K = B̄(0, k)` (countably many balls, `ae_all_iff`; monotonicity in
`K`, `tsum_ne_top_of_closedBall`). -/
theorem prop72Statement_of_closedBall {d : ℕ} {γ ξ : ℝ} {D : DistRd d → ContMetric d}
    (H : ∀ p : ℝ, (d : ℝ) < p → ∃ α ζ η : ℝ, ParamsA α ζ η ∧ ∃ q : ℝ, γ / ξ < q ∧
      ∀ q₀ : ℝ, γ / ξ < q₀ → q₀ < q →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → DistRd d), IsWholeSpaceLGF h P →
        ∀ k : ℕ, ∀ᵐ ω ∂P,
          ∑' n : ℕ, ENNReal.ofReal (α ^ (-(q₀ * ((n + 1 : ℕ) : ℝ)))) *
            ∫⁻ x in Metric.closedBall (0 : Rd d) k, ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 (n + 1),
              vWeight (D (addConst (h ω) (-sphereAvg (h ω) 1 0))) α ζ η 1 1 (j : ℤ) x) ^ p)
              ∂(canonGMC γ (addConst (h ω) (-sphereAvg (h ω) 1 0))) ≠ ∞) :
    Prop72Statement d γ ξ D := by
  intro p hp
  obtain ⟨α, ζ, η, hP, q, hq, hH⟩ := H p hp
  refine ⟨α, ζ, η, hP, q, hq, fun q₀ hq₀ hq₀q Ω _ P _ h hh => ?_⟩
  filter_upwards [ae_all_iff.2 (hH q₀ hq₀ hq₀q P h hh)] with ω hω
  exact tsum_ne_top_of_closedBall hω

end ConformalDimension
