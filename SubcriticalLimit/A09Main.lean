import SubcriticalLimit.A09Meas
import SubcriticalLimit.A09Tail
import SubcriticalLimit.A03Main

/-!
# All exponential moments of `Er`, and independence of the coarse field

This takes the place of Proposition 3.2 and of the conditional tail (3.4); exponential tails of every order are enough.

* `main_of`: `StA03 d → StA09 d`, for `3 ≤ d`. `StA02` enters through `A02.locality`.
* `main`: `StA09 d`.
* `main_strong`: the same with the measurable version of `Er` (scales `≤ e^{-n}`), from which independence of all of `(H_t)_{0 ≤ t ≤ n}` follows (`A02.indep_fine_height`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric NonposCharge
open SubcriticalLimit.Skel
open scoped NNReal ENNReal

namespace SubcriticalLimit.A09

variable {d : ℕ} [NeZero d]

/-- **`StA09`** from `StA03`. The number `p₀` is that of `StA03`. -/
theorem main_of (hd : 3 ≤ d) (hA03 : StA03 d) : StA09 d := by
  intro K
  obtain ⟨p₀, c, C₀, hp₀, hc, hC₀, hJ⟩ := hA03 K
  refine ⟨p₀, hp₀, fun κ K' hκ hK' => ?_⟩
  obtain ⟨C, hC, h⟩ := er_tail K hc hC₀ hκ hK'
  exact ⟨C, hC, fun {Ω _ P} S Λ D hD A hA n z => ⟨h S Λ D A n z (hJ S Λ D hD A hA n z), er_indep hd S hD A n z⟩⟩

/-- **`StA09` with the measurable version**: one version `Y` of `Er n z`, measurable for the noise of the scales `≤ e^{-n}`, with all exponential tails. -/
theorem main_strong (hd : 3 ≤ d) (hA03 : StA03 d) (K : NoiseKernel d) : ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ κ K' : ℝ, 0 < κ → 0 < K' → ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (Λ : Set ℝ) (D : ℝ → Distribution d → LSCMetric (Space d)), IsFam Λ D →
      ∀ A : ℝ, pE S D Λ A ≤ ENNReal.ofReal p₀ → ∀ (n : ℕ) (z : Space d), ∃ Y : Ω → ℝ≥0∞, Measurable[A02.fineSig S (Real.exp (-n))] Y ∧ Er S D Λ A n z =ᵐ[P] Y ∧
        ∀ v : ℝ, 0 ≤ v → P {ω | ENNReal.ofReal (κ * v) < Y ω} ≤ ENNReal.ofReal (C * Real.exp (-(K' * v))) := by
  obtain ⟨p₀, hp₀, H⟩ := main_of hd hA03 K
  refine ⟨p₀, hp₀, fun κ K' hκ hK' => ?_⟩
  obtain ⟨C, hC, h⟩ := H κ K' hκ hK'
  refine ⟨C, hC, fun {Ω _ P} S Λ D hD A hA n z => ?_⟩
  obtain ⟨Y, hY, hYe⟩ := er_measurable hd S hD A n z
  refine ⟨Y, hY, hYe, fun v hv => (measure_mono_ae ?_).trans ((h S Λ D hD A hA n z).1 v hv)⟩
  filter_upwards [hYe] with ω hω h1
  rw [hω]
  exact h1

/-- **`StA09`.** -/
theorem main (hd : 3 ≤ d) : StA09 d := main_of hd (A03.main hd)

end SubcriticalLimit.A09
