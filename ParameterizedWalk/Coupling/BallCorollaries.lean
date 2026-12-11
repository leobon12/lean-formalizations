import ParameterizedWalk.Brownian.FeynmanKacCorollaries
import ParameterizedWalk.Coupling.TheoremSevenOne

/-!
# Blueprint (C4), (C5) in the form of the chains

`Cor912Input` and `Cor913Input` are the corollaries of PW-WP6B (`tendsto_levyProkhorovEDist_exitLaw`, `exists_measure_exit_le`), for the exit law `exitLaw A W z = (bmLaw z).map (ballVal A W)` of the chains, which
agrees with `pcafExitLaw A W z` for `z ∈ D`, as the clock is continuous almost surely.

* `exitLaw_eq_pcafExitLaw`;
* `cor912Input`, `cor913Input`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

open BouRabeeGwynne

namespace ParameterizedWalk

variable {d : ℕ}

/-- The two forms of the exit law. -/
theorem exitLaw_eq_pcafExitLaw {D W : Set (Euc d)} {μ : Measure (Euc d)} {A : BrownianPath d → ℝ≥0 → ℝ≥0} (hA : IsRevuzPCAF D μ A) (hW : IsOpen W)
    {z : Euc d} (hz : z ∈ D) : exitLaw A W z = pcafExitLaw A W z := by
  rw [exitLaw, bmLaw, Measure.map_map (measurable_ballVal hA.measurable hW) (measurable_startAt z), pcafExitLaw]
  refine Measure.map_congr ?_
  filter_upwards [hA.pathwise z hz] with ω hω
  simp only [Function.comp_apply, ballVal, exitNN]
  rw [clockAt_eq_of_continuous hω.2.2.1]

/-- **Blueprint (C4), Paper Cor 9.12**, from PW-WP6B. -/
theorem cor912Input : Cor912Input := by
  intro d D μ A hd hDo hDb hadm hA _ c ρ hρ hball γ hγ zs z hzs hlim
  obtain rfl : γ = c := hγ
  obtain ⟨hμD, ⟨δ, C, hdec⟩, -⟩ := hadm
  obtain ⟨N, hN⟩ := eventually_atTop.1 hzs
  have hz : z ∈ closedBall γ ρ := isClosed_closedBall.mem_of_tendsto hlim (eventually_atTop.2 ⟨N, hN⟩)
  have hprob : ∀ y, IsProbabilityMeasure (exitLaw A (ball γ ρ) y) := fun y => isProbabilityMeasure_exitLaw hA.measurable isOpen_ball y
  have hshift : Tendsto (fun k => zs (k + N)) atTop (𝓝 z) := hlim.comp (tendsto_add_atTop_nat N)
  have hLP := tendsto_levyProkhorovEDist_exitLaw hd hDo hDb hμD hdec hρ hball hA (zs := fun k => zs (k + N)) (fun k => hN _ (by omega)) hz hshift
  have heq : ∀ y ∈ closedBall γ ρ, pcafExitLaw A (ball γ ρ) y = exitLaw A (ball γ ρ) y := fun y hy =>
    (exitLaw_eq_pcafExitLaw hA isOpen_ball (hball hy)).symm
  have hLP' : Tendsto (fun k => levyProkhorovEDist (exitLaw A (ball γ ρ) (zs (k + N))) (exitLaw A (ball γ ρ) z)) atTop (𝓝 0) := by
    refine hLP.congr fun k => ?_
    rw [heq _ (hN _ (by omega)), heq _ hz]
  have hweak := weakTendsto_of_tendsto_levyProkhorovEDist hLP'
  intro g
  exact (tendsto_add_atTop_iff_nat N).1 (hweak g)

/-- **Blueprint (C5), Paper Cor 9.13**, from PW-WP6B. -/
theorem cor913Input : Cor913Input := by
  intro d D μ A hd hDo hDb hadm hA hF c ρ hρ hball ε hε
  obtain ⟨hμD, ⟨δ, C, hdec⟩, -⟩ := hadm
  obtain ⟨η, hη, hηε⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal η ≤ ε := by
    by_cases htop : ε = ⊤
    · exact ⟨1, one_pos, by simp [htop]⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' htop, (ENNReal.ofReal_toReal htop).le⟩
  have hKB : closedBall c (ρ / 2) ⊆ ball c ρ := closedBall_subset_ball (by linarith)
  obtain ⟨r, hr, hbound⟩ := exists_measure_exit_le hd hDo hDb hμD hdec hρ hball hA hF (isCompact_closedBall c (ρ / 2)) hKB hη
  refine ⟨r.toNNReal, Real.toNNReal_pos.2 hr, fun x hx => le_trans ?_ ((hbound x hx).trans hηε)⟩
  have hxD : x ∈ D := hball (ball_subset_closedBall (hKB hx))
  rw [exitLaw_eq_pcafExitLaw hA isOpen_ball hxD, pcafExitLaw]
  have hae := aemeasurable_exitLaw_map (μ := μ) hA (W := ball c ρ) isOpen_ball hxD
  have hmS : MeasurableSet {y : ChainState d | y.2 ≤ r.toNNReal} := measurableSet_le measurable_snd measurable_const
  rw [Measure.map_apply_of_aemeasurable hae hmS]
  refine measure_mono fun ω hω => ?_
  have hω' : A (startAt x ω) (pathExitTime (ball c ρ) (startAt x ω)).toNNReal ≤ r.toNNReal := hω
  have hle := NNReal.coe_le_coe.2 hω'
  rwa [Real.coe_toNNReal r hr.le] at hle

end ParameterizedWalk
