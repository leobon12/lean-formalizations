import ParameterizedWalk.Paper.S6
import ParameterizedWalk.Revised.R63Reduction

/-!
# Remark 6.3 of the revised paper (packet PW2-R63)

Revised paper of 7 Dec 2026 (`source/parameterized-walk-2026-12-07.pdf`), Remark 6.3, PDF p. 39 (text lines 2416–2423).
Rulings W36, W41: claim (i) ("it is possible that `X^n_{T^n} = ∞` with positive probability") is a target; one bounded
attempt by the deterministic route; if it is BLOCKED, `remark_6_3` is the proved claims with claim (i) stated and marked
unproved in its doc comment.

* `remark_6_3_claim_i_deterministic`: claim (i) as a statement on minimisers of the Dirichlet energy
  `E₀(f) = ∑_e a(e) ∇f(e)²` of one reference graph `(V̄_n[U], Ē_n[U])`: an instance of the setting of §6, an index `n` with a
  walk, a start `v ∈ V_n[B_1(0)]` and `δ > 0` such that for every finite `F ⊆ ∂V_n[B_1(0)]` some non-empty finite
  `G' ⊆ ∂V_n[B_1(0)] \ F` has `u(v) ≥ δ` for the minimiser `u` with `u = 1` on `G'`, `u = 0` on `F`
  (`Revised.R63.InftyMeasureGE`);
* `remark_6_3_claim_i_target_iff_deterministic`: **claim (i) (`remark_6_3_claim_i_target`, PW2-S6) is equivalent to it**
  (`Revised.R63.measure_pos_iff_exists_inftyMeasureGE`, from property (vi) of the walk);
* `remark_6_3`: the entry, in the form of ruling W41 (claims (ii), (iii), (iv) proved; claim (i) stated and unproved).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

open BouRabeeGwynne ReflectedWalk

namespace ParameterizedWalk.Paper

open Revised.S6

variable {d : ℕ}

/-- **Claim (i) of Remark 6.3 as a statement on energy minimisers** (the remaining statement of packet PW2-R63): there are
an instance of the setting of §6 (domains `B_1(0) ⋐ U ⋐ D`, an admissible `µ`, tilings with the conditions of Theorems 1.8,
1.9, 1.11), an index `n` for which the walk on `(V̄_n[U], Ē_n[U])` exists, a start `v ∈ V_n[B_1(0)]` and `δ > 0` such that
the harmonic measure of `∞` seen from `v` is at least `δ` (`Revised.R63.InftyMeasureGE` for the reference graph and
`∂V_n[B_1(0)]`): for every finite `F ⊆ ∂V_n[B_1(0)]` there is a non-empty finite `G' ⊆ ∂V_n[B_1(0)]` disjoint from `F` such
that the minimiser `u` of `∑_{e ∈ Ē_n[U]} a(e) ∇f(e)²` subject to `f = 1` on `G'`, `f = 0` on `F` has `u(v) ≥ δ`. -/
def remark_6_3_claim_i_deterministic : Prop :=
  ∃ (U D : Set (Euc d)) (μ : Measure (Euc d)) (G : ℕ → OrthogonalTiling d) (hG : IsTilingSequenceFor G D),
    Setup d 0 1 U D ∧ definition_1_3 D μ ∧ Section7Conditions G D μ ∧
    ∃ (n : ℕ) (v : closedCellsMeeting (G n) U) (δ : ℝ), 0 < δ ∧ v ∈ ballCells (G n) U (ball 0 1) ∧
      (∃ 𝓧 : ProcessFamily (closedCellsMeeting (G n) U), IsParamWalk (G n) (hG.locallyFinite n) U μ 𝓧) ∧
      Revised.R63.InftyMeasureGE (refGraph (G n) (hG.locallyFinite n) U) (ballBoundary (G n) U (ball 0 1)) v δ

/-- **Claim (i) of Remark 6.3 is equivalent to the deterministic statement** `remark_6_3_claim_i_deterministic`: for a walk
on the (connected) reference graph, `P_v[T^n < ∞, X^n_{T^n} = ∞] > 0` iff the criterion `Revised.R63.InftyMeasureGE` holds at
`v` with some `δ > 0` (`Revised.R63.measure_pos_iff_exists_inftyMeasureGE`: property (vi) of [GS25, Theorem 1.6] turns the
probabilities of visiting `G'` before `F` into values of energy minimisers). -/
theorem remark_6_3_claim_i_target_iff_deterministic :
    remark_6_3_claim_i_target (d := d) ↔ remark_6_3_claim_i_deterministic (d := d) := by
  constructor
  · rintro ⟨U, D, μ, G, hG, hS, hμ, hcond, n, 𝓧, v, h𝓧, hv, hpos⟩
    have hconn := hG.connected_refGraph hS.two_le hS.isOpen_U hS.isConnected_U hS.U_subset_D n
    obtain ⟨δ, hδ, hcrit⟩ := (Revised.R63.measure_pos_iff_exists_inftyMeasureGE h𝓧 hconn v).1 hpos
    exact ⟨U, D, μ, G, hG, hS, hμ, hcond, n, v, δ, hδ, hv, ⟨𝓧, h𝓧⟩, hcrit⟩
  · rintro ⟨U, D, μ, G, hG, hS, hμ, hcond, n, v, δ, hδ, hv, ⟨𝓧, h𝓧⟩, hcrit⟩
    have hconn := hG.connected_refGraph hS.two_le hS.isOpen_U hS.isConnected_U hS.U_subset_D n
    exact ⟨U, D, μ, G, hG, hS, hμ, hcond, n, 𝓧, v, h𝓧, hv,
      Revised.R63.measure_pos_of_inftyMeasureGE h𝓧 hconn hδ hcrit⟩

/-- **Remark 6.3**. Revised paper, PDF p. 39.
Printed: "In Proposition 6.2 we don't ask for `(X^n_{T^n}, T^n)` to converge in distribution to `(B_T, A_T)` because it is
possible that `X^n_{T^n} = ∞` with positive probability [(i)]. Even if it is possible to assign a value to `X^n` at the
infinite times (as is the case when the singular set of `V_n` is totally disconnected) [(iv)], it is not clear if it is
possible to extend the Markov property of the random walk reflected off of `∞` to infinite times. … Because `S^n` is an
integer multiple of `δ_n`, `X^n_{S^n}` almost surely lies in `V_n` [(ii)], allowing us to apply the Markov property at the
times `S^n` [(iii)]."
Lean: rulings W41, W43 (fallback after the bounded attempt PW2-R63): the proved claims (ii), (iii), (iv), exactly as in
`remark_6_3_proved_part` (setting of §6, any `µ`, any walk on `(V̄_n[U], Ē_n[U])`, any `δ > 0`, `S = δ⌈T/δ⌉`).
**Claim (i) is stated and NOT proved**: it is the proposition `remark_6_3_claim_i_target` (an instance of the setting of §6,
a walk and a start `v ∈ V_n[B_1(0)]` with `P_v[T^n < ∞, X^n_{T^n} = ∞] > 0`), which is equivalent
(`remark_6_3_claim_i_target_iff_deterministic`) to the statement on energy minimisers `remark_6_3_claim_i_deterministic`. No
example is known; report PW2-R63 explains why tilings of bounded geometry near the singular set (in particular the route
suggested in ruling W41) give probability `0`. "It is not clear if…" is not a claim.
Proof: `remark_6_3_proved_part`. -/
theorem remark_6_3 {U D : Set (Euc d)} (hS : Setup d 0 1 U D) {G : ℕ → OrthogonalTiling d}
    (hG : IsTilingSequenceFor G D) {μ : Measure (Euc d)} (n : ℕ)
    (𝓧 : ProcessFamily (closedCellsMeeting (G n) U)) (h𝓧 : IsParamWalk (G n) (hG.locallyFinite n) U μ 𝓧)
    (δ : ℝ≥0) (hδ : 0 < δ) :
    -- (ii)
    (∀ (γ : Trajectory (closedCellsMeeting (G n) U)) (s : ℝ≥0),
        samplingTime (ballBoundary (G n) U (ball 0 1)) δ γ = s → ∃ k : ℕ, s = (k : ℝ≥0) * δ) ∧
    (∀ v, ∀ᵐ ζ ∂𝓧.P v, ∀ s : ℝ≥0, samplingTime (ballBoundary (G n) U (ball 0 1)) δ (𝓧.trajectory ζ) = s →
        ∃ y, 𝓧.trajectory ζ s = some y) ∧
    -- (iii)
    (∀ v ∈ ballCells (G n) U (ball 0 1), ∀ {F : Set 𝓧.Ω},
      (∀ k : ℕ, ∃ E, MeasurableSet[Theorem16.pastSigma 𝓧.X ((k : ℝ≥0) * δ)] E ∧
        F ∩ {ξ | samplingTime (ballBoundary (G n) U (ball 0 1)) δ (𝓧.trajectory ξ) ≤
          (((k : ℝ≥0) * δ : ℝ≥0) : WithTop ℝ≥0)} =ᵐ[𝓧.P v] E) →
      ∀ (x : closedCellsMeeting (G n) U) {B : Set (Trajectory (closedCellsMeeting (G n) U))}, MeasurableSet B →
        𝓧.P v (F ∩ Theorem16.stopEvent 𝓧.X (fun ξ => samplingTime (ballBoundary (G n) U (ball 0 1)) δ
            (𝓧.trajectory ξ)) x ∩
          Theorem16.futureAt 𝓧.X (fun ξ => samplingTime (ballBoundary (G n) U (ball 0 1)) δ (𝓧.trajectory ξ)) ⁻¹' B) =
        𝓧.P v (F ∩ Theorem16.stopEvent 𝓧.X (fun ξ => samplingTime (ballBoundary (G n) U (ball 0 1)) δ
            (𝓧.trajectory ξ)) x) * 𝓧.law x B) ∧
    -- (iv)
    (IsTotallyDisconnected (definition_1_1_singularitySet (G n)) →
      ∀ v, ∃ Y : 𝓧.Ω → C(ℝ≥0, Euc d), IsInterpolatedWalkVersion (G n) (hG.locallyFinite n) U μ v 𝓧 Y) :=
  remark_6_3_proved_part hS hG n 𝓧 h𝓧 δ hδ

end ParameterizedWalk.Paper
