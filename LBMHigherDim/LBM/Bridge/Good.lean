import LBMHigherDim.LBM.Bridge.Path
import LBMHigherDim.Brownian.PCAFFacts

/-!
# Theorem 5.15 (D2): the clock along Brownian bridges (blueprint L2, §Brownian bridges)

`halfGood ν u = {CauchyOn ν u} ∩ {StrictRatOn ν u}` is an `𝓕⁰_u`-event of full `P_x`-measure for every `x` (Theorem L2.10(b),
Hypothesis L2A.1); by (AC) at `u = t/2` and (Rev), `P_{x,y,t}`-a.s. both `ω` and `ω̂^t` lie in it (`ae_bridge_good`). On that
event the gluing lemmas of `Bridge/Path.lean` give (D2) (`bridge_D2`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim.BridgeClock

open BouRabeeGwynne ParameterizedWalk GMCTilings

variable {d : ℕ} {ν : Measure (Euc d)}

/-- A Borel event that depends only on `ω|[0,u]` is in `𝓕⁰_u`. -/
theorem measurableSet_pathSigma_of_stop {u : ℝ≥0} {S : Set (BrownianPath d)} (hS : MeasurableSet S)
    (h : ∀ ω, stopPath u ω ∈ S ↔ ω ∈ S) : MeasurableSet[pathSigma d u] S := by
  have e : stopPath u ⁻¹' S = S := by ext ω; exact h ω
  rw [← e]
  exact PCAF.measurable_stopPath_pathSigma u hS

theorem nnreal_half_le (t : ℝ≥0) : t / 2 ≤ t := by simpa using half_le_self (zero_le : (0 : ℝ≥0) ≤ t)

theorem nnreal_sub_half (t : ℝ≥0) : t - t / 2 = t / 2 := by
  rw [tsub_eq_iff_eq_add_of_le (nnreal_half_le t)]
  exact (add_halves t).symm

/-- The event `{A^k uniformly Cauchy on [0,u]} ∩ {F strictly increasing at rational times of [0,u]}`. -/
def halfGood (ν : Measure (Euc d)) (u : ℝ≥0) : Set (BrownianPath d) := {ω | CauchyOn ν u ω ∧ StrictRatOn ν u ω}

theorem measurableSet_halfGood [IsLocallyFiniteMeasure ν] (u : ℝ≥0) : MeasurableSet (halfGood ν u) :=
  (measurableSet_cauchyOn u).inter (measurableSet_strictRatOn u)

theorem measurableSet_pathSigma_halfGood [IsLocallyFiniteMeasure ν] (u : ℝ≥0) :
    MeasurableSet[pathSigma d u] (halfGood ν u) :=
  measurableSet_pathSigma_of_stop (measurableSet_halfGood u) fun ω =>
    and_congr (cauchyOn_stopPath u ω) (strictRatOn_stopPath u ω)

/-- Under Hypothesis L2A.1, `halfGood ν u` has full `P_x`-measure for every `x`. -/
theorem bm_halfGood_compl (hd : 2 ≤ d) (hν : IsTCMeasure ν) (u : ℝ≥0) (x : Euc d) : bm x (halfGood ν u)ᶜ = 0 := by
  have := hν.1.1
  obtain ⟨hMk, hOcc, hG, -, -⟩ := pcafBMFacts hd
  have h1 := PCAF.ae_clockExists hd hMk hOcc hG hν.1 x
  have h2 := hν.2 x
  refine measure_eq_zero_iff_ae_notMem.mpr ?_
  filter_upwards [h1, h2] with ω hω hs
  exact not_not.mpr ⟨cauchyOn_of_cauchyRatOn (PCAF.ClockExists.cauchyRatOn hω u), strictRatOn_of_strictMono hs.1⟩

/-- `P_{x,y,t}`-a.s., `ω` and `ω̂^t` lie in `halfGood ν (t/2)`. -/
theorem ae_bridge_good (hd : 2 ≤ d) (hν : IsTCMeasure ν) {t : ℝ≥0} (ht : 0 < t) (x y : Euc d) :
    ∀ᵐ ω ∂(bridge x y t), ω ∈ halfGood ν (t / 2) ∧ revPath t ω ∈ halfGood ν (t / 2) := by
  have := hν.1.1
  have hm := measurableSet_pathSigma_halfGood (ν := ν) (t / 2)
  have h1 : bridge x y t (halfGood ν (t / 2))ᶜ = 0 :=
    bridge_null x y (half_lt_self ht) hm.compl (bm_halfGood_compl hd hν _ x)
  have h2 : bridge x y t (revPath t ⁻¹' (halfGood ν (t / 2))ᶜ) = 0 := by
    rw [bridge_revPath_preimage x y ht (measurableSet_halfGood _).compl]
    exact bridge_null y x (half_lt_self ht) hm.compl (bm_halfGood_compl hd hν _ y)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp h1, measure_eq_zero_iff_ae_notMem.mp h2] with ω hω1 hω2
  exact ⟨not_not.mp hω1, not_not.mp hω2⟩

theorem cauchyOn_of_good [IsLocallyFiniteMeasure ν] {t : ℝ≥0} {ω : BrownianPath d}
    (h : ω ∈ halfGood ν (t / 2) ∧ revPath t ω ∈ halfGood ν (t / 2)) : CauchyOn ν t ω := by
  refine cauchyOn_glue (nnreal_half_le t) h.1.1 ?_
  rw [nnreal_sub_half]; exact h.2.1

theorem strictMonoOn_of_good [IsLocallyFiniteMeasure ν] {t : ℝ≥0} {ω : BrownianPath d}
    (h : ω ∈ halfGood ν (t / 2) ∧ revPath t ω ∈ halfGood ν (t / 2)) : StrictMonoOn (pcafClock ν ω) (Icc 0 t) := by
  refine strictMonoOn_glue (nnreal_half_le t) (cauchyOn_of_good h) h.1.2.strictMonoOn ?_
  rw [nnreal_sub_half]; exact h.2.2.strictMonoOn

/-- `P_{x,y,t}`-a.s. the dyadic approximations are uniformly Cauchy on `[0,t]`. -/
theorem ae_bridge_cauchyOn (hd : 2 ≤ d) (hν : IsTCMeasure ν) {t : ℝ≥0} (ht : 0 < t) (x y : Euc d) :
    ∀ᵐ ω ∂(bridge x y t), CauchyOn ν t ω := by
  have := hν.1.1
  filter_upwards [ae_bridge_good hd hν ht x y] with ω hω
  exact cauchyOn_of_good hω

/-- **Theorem 5.15 (D2)** (blueprint L2): `P_{x,y,t}`-a.s., `(A^{2^{−k}})_k` converges uniformly on `[0,t]` and the limsup
clock is finite, continuous and strictly increasing on `[0,t]`. -/
theorem bridge_D2 (hd : 2 ≤ d) (hν : IsTCMeasure ν) {t : ℝ≥0} (ht : 0 < t) (x y : Euc d) :
    ∀ᵐ b ∂(bridge x y t),
      (∃ F : ℝ≥0 → ℝ, TendstoUniformlyOn
        (fun (k : ℕ) s => GMCTilings.clockApprox ν ((1 / 2) ^ k) b s) F atTop (Set.Icc 0 t)) ∧
      (∀ s ≤ t, pcafClock ν b s ≠ ⊤) ∧
      ContinuousOn (pcafClock ν b) (Set.Icc 0 t) ∧
      StrictMonoOn (pcafClock ν b) (Set.Icc 0 t) := by
  have := hν.1.1
  filter_upwards [ae_bridge_good hd hν ht x y] with b hb
  have hc := cauchyOn_of_good hb
  exact ⟨⟨_, hc.tendstoUniformlyOn⟩, fun s hs => hc.pcafClock_ne_top hs, hc.continuousOn_pcafClock,
    strictMonoOn_of_good hb⟩

end LBMHigherDim.BridgeClock
