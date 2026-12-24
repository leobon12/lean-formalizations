import AlmostSureLFPP.PrtMain
import AlmostSureLFPP.LimMain

/-!
# Step C11: contact of the cutoff metrics in small shells, from MANY

`shell_bound`: with probability `≥ 1 - c R² 2^{-m}` the metric `T` of a cutoff of depth `v ≥ m + v₀ k(ρ)` has contact in many of the shells of the levels `m/2, …, m` around every point of the mesh.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge AlmostSureLFPP.Skel
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Bor

theorem shell_bound (hM : StMANY 2) : ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ ψ : ℝ, 0 < ψ → ∀ Λ : ℝ, 1 ≤ Λ → ∃ Cs c₀ v₀ : ℝ, 0 ≤ Cs ∧ 1 ≤ v₀ ∧
    ∀ (q : ℝ) (D : Distribution 2 → LSCMetric (Space 2)), IsLQGMetric ψ q D → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : World (d := 2) P), W.ker = none →
      ∀ (o : Option (Mollifier 2)) (ρ : ℝ) (a : Scale → ℝ) (v : ℝ), W.Fam o ψ a D ρ Λ p₀ v → ∀ R m : ℕ, 2 ≤ m → v₀ * vk ρ + m ≤ v →
        P {ω | ¬ Prt.Shells (W.T o ψ a v ω) m R Cs} ≤ ENNReal.ofReal (c₀ * ((R : ℝ) + 1) ^ 2 * rad m) := by
  obtain ⟨p₀, hp₀, hM⟩ := Prt.manyPkg_of hM le_rfl none (1 / 2) (1 / 8) 1 (by norm_num) (by norm_num)
  refine ⟨p₀, hp₀, fun ψ hψ Λ hΛ => ?_⟩
  obtain ⟨b, hM⟩ := hM ψ hψ
  obtain ⟨v₀, C, hv₀, hC, hM⟩ := hM Λ hΛ
  refine ⟨Λ * Real.exp b, C, v₀, by positivity, hv₀, fun q D hD Ω _ P _ W hW o ρ a v hf R m hm hv => ?_⟩
  have hR : (0 : ℝ) ≤ R := R.cast_nonneg
  have h4 := Skel.four_le_vk ρ
  refine (measure_mono fun ω hω => ?_).trans ((hM q D trivial hD P W hW o ρ hf.adm a hf.nrm v ((R : ℝ) + 1) m (Prt.evens m) (by linarith) (fun j hj => ?_) (Prt.card_evens hm)).trans (le_of_eq ?_))
  · by_contra hcon
    refine hω fun z hz => ?_
    exact Prt.shells_of hm hcon z ⟨hz.1, fun i => (hz.2 i).trans (by linarith)⟩
  · have h1 := (Prt.mem_evens.1 hj).1
    have h2 : (j : ℝ) ≤ m := by exact_mod_cast h1
    have h3 : vk ρ ≤ v₀ * vk ρ := le_mul_of_one_le_left (by linarith) hv₀
    exact ⟨h1, by linarith, hf.pkg _ ⟨by linarith, by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]⟩⟩
  · rw [one_mul]; rfl

end AlmostSureLFPP.Bor
