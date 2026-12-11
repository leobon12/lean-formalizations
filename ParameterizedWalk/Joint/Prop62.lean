import ParameterizedWalk.Joint.SampledExitLaw
import ParameterizedWalk.Coupling.TheoremSevenOne
import ParameterizedWalk.NonVacuity.Hypotheses

/-!
# `Prop62Input` from the inputs of §6

`ParameterizedWalk/Coupling/TheoremSevenOne.lean` takes Paper Prop 6.2 ((6.1) and (6.2′)) as the named input
`Prop62Input`, and `Coupling/FinalTheorems.lean` deduces Theorems 1.8–1.10 from it (with Cors 9.12, 9.13 and Lemma 2.22).
This file proves `Prop62Input` from the results of other work packages that §6 uses, stated globally (for every setting
`JointHypotheses` of blueprint §6, and every decay exponent `δ̄ ∈ (0,1)` of `μ`):

* `LInftyInput`: blueprint (L) (Paper Thms 5.4, 5.5, Prop 5.2 on balls; PW-WP7B), with Hölder exponent `1 - δ̄`;
* `BallExitInputs`: blueprint (C1) (Paper Lemma 9.10), (C2) (Paper Lemma 9.14), (C3) (Paper Lemmas 9.3, 9.4);
* `Cor912Input` (blueprint (C4), Paper Cor 9.12): PW-WP9's input, reused.

* `prop62Input_of_inputs`: **Paper Prop 6.2**, `Prop62Input`, from `LInftyInput`, `BallExitInputs` and `Cor912Input`.
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace ParameterizedWalk

open BouRabeeGwynne ReflectedWalk

/-- **Blueprint (L), global form** (Paper Thm 5.4 under (A3), (B), Thm 5.5 under (A2), Prop 5.2 under (A1), on balls;
PW-WP7B): in every setting (S) with (A) or (B) of blueprint §6, for every decay exponent `δ̄ ∈ (0,1)` of `μ`, the input
`LInftyOnBalls` holds with Hölder exponent `1 - δ̄`. -/
def LInftyInput : Prop :=
  ∀ (d : ℕ) (U₀ D : Set (Euc d)) (μ : Measure (Euc d)) (G : ℕ → OrthogonalTiling d) (A : BrownianPath d → ℝ≥0 → ℝ≥0)
    (hJ : JointHypotheses U₀ D μ G A) (δd Cd : ℝ), 0 < δd → DecayCondition D μ δd Cd →
      LInftyOnBalls G hJ.tilings.locallyFinite U₀ μ (1 - δd).toNNReal

/-- **Blueprint (C1)–(C3), global form** (Paper Lemma 9.10 on balls, Lemma 9.14, Lemmas 9.3/9.4; PW-WP6B/PW-WP6C): for an
admissible `μ` on a bounded open `D`, a strict PCAF `A` of `μ` with full support and a decay exponent `δ̄ ∈ (0,1)` of `μ`,
the exit functionals of balls are `C^{1,1-δ̄}_loc` weak solutions (C1), stable under enlarging the ball (C2), and the clock
at the exit is bounded in expectation (C3). -/
def BallExitInputs : Prop :=
  ∀ (d : ℕ) (D : Set (Euc d)) (μ : Measure (Euc d)) (A : BrownianPath d → ℝ≥0 → ℝ≥0), 2 ≤ d → IsOpen D →
    Bornology.IsBounded D → IsAdmissible D μ → IsRevuzPCAF D μ A → HasFullSupport D A → ∀ δd Cd : ℝ, 0 < δd →
      DecayCondition D μ δd Cd →
        FeynmanKacOnBalls D μ A (1 - δd).toNNReal ∧ ExitLaplaceStability D A ∧ ExitClockBounded D A

/-- **Paper Prop 6.2**, (6.1) and (6.2′), in the form `Prop62Input` of `Coupling/TheoremSevenOne.lean`, from the inputs
(L), (C1)–(C3), (C4). Under (A) the window bound comes from Paper Lemma 6.10 (with the inputs for the Lebesgue PCAF, an
instance of `BallExitInputs`), under (B) from PW-WP8A's Lemma 6.E. -/
theorem prop62Input_of_inputs (hL : LInftyInput) (hFK : BallExitInputs) (h912 : Cor912Input) : Prop62Input := by
  intro d U₀ D μ G A hJ 𝓧 h𝓧 𝔅 h𝔅
  -- a decay exponent in `(0,1)`
  obtain ⟨hμD, ⟨δ₀, C₀, hdec₀⟩, -⟩ := hJ.admissible
  have hδd1 : max δ₀ (1 / 2) < 1 := max_lt hdec₀.2.1 (by norm_num)
  have hdec : DecayCondition D μ (max δ₀ (1 / 2)) C₀ := DecayCondition.mono_delta hdec₀ (le_max_left _ _) hδd1
  have hδd : 0 < max δ₀ (1 / 2) := lt_max_of_lt_right (by norm_num)
  have hL' := hL d U₀ D μ G A hJ _ C₀ hδd hdec
  obtain ⟨hC1, hC2, hC3⟩ := hFK d D μ A hJ.two_le hJ.isOpen_D hJ.bounded_D hJ.admissible hJ.pcaf hJ.fullSupport _ C₀
    hδd hdec
  -- (C4) for the balls of `𝔅`
  have hC4 : ∀ b : 𝔅, ExitLawContinuous A b.1.1 b.1.2 := fun b => by
    have hb := h𝔅 b.1 b.2
    have hcl : closedBall b.1.1 b.1.2 ⊆ D := by
      rw [← closure_ball b.1.1 hb.1.ne']
      exact hb.2.trans (subset_closure.trans hJ.closure_subset)
    intro zs z hzs hz
    exact h912 d D μ A hJ.two_le hJ.isOpen_D hJ.bounded_D hJ.admissible hJ.pcaf hJ.fullSupport b.1.1 b.1.2 hb.1 hcl
      b.1.1 rfl zs z hzs hz
  -- the case split of ruling W11
  have hcase : (μ = volume.restrict D ∧ FeynmanKacOnBalls D (volume.restrict D) (lebesguePCAF D)
      (1 - max δ₀ (1 / 2)).toNNReal ∧ ExitLaplaceStability D (lebesguePCAF D) ∧
        ExitClockBounded D (lebesguePCAF D)) ∨ (∀ n, Finite (G n).V) := by
    rcases hJ.case with ⟨hμ, -⟩ | ⟨hfin, -⟩
    · left
      refine ⟨hμ, ?_⟩
      have hdec' : DecayCondition D (volume.restrict D) (max δ₀ (1 / 2)) C₀ := hμ ▸ hdec
      exact hFK d D (volume.restrict D) (lebesguePCAF D) hJ.two_le hJ.isOpen_D hJ.bounded_D
        (isAdmissible_volume_restrict hJ.isOpen_D) (isRevuzPCAF_lebesguePCAF hJ.isOpen_D)
        (hasFullSupport_lebesguePCAF hJ.isOpen_D) _ C₀ hδd hdec'
    · exact Or.inr hfin
  obtain ⟨δ, w, hδpos, hδ, hwpos, hw, hall⟩ := exists_jointConvergence hJ.tilings hJ.two_le hJ.isOpen_D hJ.bounded_D
    hJ.isOpen_outer hJ.isConnected_outer hJ.bounded_outer hJ.closure_subset hμD hdec hJ.pcaf hL' hC1 hC2 hC3 𝓧 h𝓧
    (ι := 𝔅) (fun b => b.1.1) (fun b => b.1.2) (fun b => (h𝔅 b.1 b.2).1) (fun b => (h𝔅 b.1 b.2).2) hC4 hcase
  refine ⟨δ, w, hδpos, hδ, fun n => (hwpos n).le, hw, fun b hb η hη => ?_⟩
  obtain ⟨h61, -, h62'⟩ := hall ⟨b, hb⟩
  filter_upwards [h61 η hη, h62' (ENNReal.ofReal η) (ENNReal.ofReal_pos.2 hη)] with n hn1 hn2 v hv
  exact ⟨hn1 v hv, hn2 v hv⟩

end ParameterizedWalk
