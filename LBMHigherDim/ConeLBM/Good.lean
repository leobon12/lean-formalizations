import LBMHigherDim.ConeLBM.Deterministic
import LBMHigherDim.Brownian.Basic
import GMCTilings.Clock.Markov

/-!
# The good set `𝒢_cl` of the cone clock (blueprint L6, Lemma L6.8a (ii) and (a))

`coneGoodSet d` is the set `𝒢_cl` of Lemma L6.8a: measures `ν ∈ 𝒦_pb` with `ν{0} = 0` whose clock leaves `0` immediately for
almost every start (`refLaw d`-a.e. start, the Gaussian law of `B_1` under `P_0`, which has the same null sets as Lebesgue
measure) and diverges from the start `0`. These are conditions at countably many times, so (unlike "for every start") they
are measurable in `ν` (proved in `ConeLBM/GoodMeas.lean`).

* `isTCMeasure_of_mem_coneGoodSet` (Lemma L6.8a (a)): every `ν ∈ 𝒢_cl` satisfies Hypothesis L2A.1, i.e. for EVERY start the
  clock is strictly increasing and divergent (GMCTilings' Markov-property lemmas `strictMono_clock_of_ae_refLaw`,
  `tendsto_clock_of_ae_zero`); hence `ConeClockBody ν` (`coneClockBody_of_mem_coneGoodSet`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

/-- **The good set `𝒢_cl`** (blueprint L6, Lemma L6.8a (ii)): `ν ∈ 𝒦_pb`, `ν{0} = 0`, for a.e. start the clock is positive at
every time `1/(n+1)`, and from the start `0` it diverges. -/
def coneGoodSet (d : ℕ) : Set (Measure (Euc d)) :=
  {ν | IsKatoPB ν ∧ ν {0} = 0 ∧
    (∀ᵐ y ∂(GMCTilings.refLaw d), ∀ᵐ b ∂(bm y), ∀ n : ℕ, pcafClock ν b (1 / ((n : ℝ≥0) + 1)) ≠ 0) ∧
    ∀ᵐ b ∂(bm 0), Tendsto (pcafClock ν b) atTop (𝓝 ⊤)}

/-- On `ClockExists`, positivity of `F` at the times `1/(n+1)` is positivity at every positive rational. -/
theorem clock_pos_of_pcafClock_ne_zero {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] {b : BrownianPath d}
    (hcl : GMCTilings.ClockExists ν b) (hb : ∀ n : ℕ, pcafClock ν b (1 / ((n : ℝ≥0) + 1)) ≠ 0) (q : ℚ) (hq : 0 < q) :
    0 < GMCTilings.clock ν b (q : ℝ).toNNReal := by
  have hq' : (0 : ℝ≥0) < (q : ℝ).toNNReal := Real.toNNReal_pos.2 (by exact_mod_cast hq)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hq'
  have h1 : 0 < pcafClock ν b (q : ℝ).toNNReal :=
    lt_of_lt_of_le (pos_iff_ne_zero.2 (hb n)) (PCAF.monotone_pcafClock _ hn.le)
  rw [← PCAF.coe_clock_eq_pcafClock hcl] at h1
  exact_mod_cast h1

/-- **Lemma L6.8a (a)**: every `ν ∈ 𝒢_cl` satisfies Hypothesis L2A.1 (strict increase and divergence from EVERY start). -/
theorem isTCMeasure_of_mem_coneGoodSet (hd : 2 ≤ d) {ν : Measure (Euc d)} (hν : ν ∈ coneGoodSet d) :
    IsTCMeasure ν := by
  obtain ⟨hK, -, hpos0, hdiv0⟩ := hν
  have := hK.1
  have hex : ∀ x, ∀ᵐ ω ∂euclideanWienerLaw d, GMCTilings.ClockExists ν (GMCTilings.pathFrom x ω) := fun x => by
    have h := PCAF.ae_clockExists hd (bmMarkovPlus d) (bmOccupation hd) (greenBallFacts hd) hK x
    rw [bm_eq_map_pathFrom'] at h
    exact ae_of_ae_map (GMCTilings.measurable_pathFrom x).aemeasurable h
  have hpos : ∀ᵐ y ∂GMCTilings.refLaw d, ∀ᵐ ω ∂euclideanWienerLaw d, ∀ q : ℚ, 0 < q →
      0 < GMCTilings.clock ν (GMCTilings.pathFrom y ω) (q : ℝ).toNNReal := by
    filter_upwards [hpos0] with y hy
    rw [bm_eq_map_pathFrom'] at hy
    filter_upwards [ae_of_ae_map (GMCTilings.measurable_pathFrom y).aemeasurable hy, hex y] with ω hω hcl q hq
    exact clock_pos_of_pcafClock_ne_zero hcl hω q hq
  have h0 : ∀ᵐ ω ∂euclideanWienerLaw d, Tendsto (GMCTilings.clock ν (GMCTilings.pathFrom 0 ω)) atTop atTop := by
    rw [bm_eq_map_pathFrom'] at hdiv0
    filter_upwards [ae_of_ae_map (GMCTilings.measurable_pathFrom 0).aemeasurable hdiv0, hex 0] with ω hω hcl
    rw [pcafClock_eq_coe_clock hcl] at hω
    exact ENNReal.tendsto_coe_nhds_top.1 hω
  refine ⟨hK, fun x => ?_⟩
  have hsm := GMCTilings.strictMono_clock_of_ae_refLaw hex hpos x
  have htd := GMCTilings.tendsto_clock_of_ae_zero hex h0 x
  have hG : ∀ᵐ b ∂(bm x), b ∈ tcGoodSet ν := by
    rw [bm_eq_map_pathFrom']
    refine (ae_map_iff (GMCTilings.measurable_pathFrom x).aemeasurable measurableSet_tcGoodSet).2 ?_
    filter_upwards [hsm, htd, hex x] with ω h1 h2 hcl
    refine ⟨hcl, ?_, ?_⟩
    · rw [pcafClock_eq_coe_clock hcl]
      exact ENNReal.coe_strictMono.comp h1
    · rw [pcafClock_eq_coe_clock hcl]
      exact ENNReal.tendsto_coe_nhds_top.2 h2
  filter_upwards [hG] with b hb
  exact ⟨hb.2.1, hb.2.2⟩

/-- Every `ν ∈ 𝒢_cl` satisfies every conclusion of Proposition L6.8 (blueprint L6, Lemma L6.8a, "Consequently"). -/
theorem coneClockBody_of_mem_coneGoodSet (hd : 2 ≤ d) {ν : Measure (Euc d)} (hν : ν ∈ coneGoodSet d) :
    ConeClockBody ν :=
  coneClockBody_of_isTCMeasure hd (isTCMeasure_of_mem_coneGoodSet hd hν)

end LBMHigherDim
