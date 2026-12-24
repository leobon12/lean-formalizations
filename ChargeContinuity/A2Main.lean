import ChargeContinuity.A2Depth
import ChargeContinuity.A2Sup
import ChargeContinuity.A2Tight

/-!
# Noise, stripped fields, pins, oscillation

Import this file. All statements are for every set-up `S : Setup K P` on every probability space (any universe); the constants depend on `K`, the densities, the bounded region `F`, the polynomial, `A`, `ε` only. No metric occurs.

| part | names |
|---|---|
| (a) | `exists_noise`, `isSpherePinnedField_h`, `h_eq`, `measurable_G`, `G_tail` |
| (b) | `Hfine_eq`, `Xk_eq`, `measurable_Xk`, `isAdmissible_Xk`, `exists_zoom`, `map_Hfine_eq`, `map_similarO_Xk`, `measurable_restr_Xk`, `iIndep_region` |
| (c) | `H_sup_tail`, `avg_sub_tail`, `H_osc_tail`; for a shifted level `Hband_sup_tail`, `band_cells_tail`; two depths `depth_tail` |
| (d) | `H_slope_tail` |
| (e) | `mean_sub_law`, `mean_sub_tail`, `isPinnedField_pinO`; for `X` with a radial density `similarO_Hfine`, `corr_tail` |
| measurability of the events | `measurableSet_exists_lt`, `measurableSet_H`, `measurableSet_avg`, `measurableSet_osc` |
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup)
open scoped ENNReal NNReal

namespace ChargeContinuity.A2

variable {d : ℕ} [NeZero d]

theorem continuous_smoothAvg (φ : PinDensity (Space d)) (g : Distr d) (k : ℕ) : Continuous (smoothAvg φ g k) := continuous_mean φ (NeZero.pos d) _ g

section
variable {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem measurable_h (S : Setup K P) : Measurable S.h := S.fine.measurable.add (HigherDimLQGMetric.Measurable.ofCont (measurable_G S))

theorem measurable_smoothAvg (φ : PinDensity (Space d)) (S : Setup K P) (k : ℕ) (x : Space d) : Measurable fun ω => smoothAvg φ (S.h ω) k x :=
  (measurable_mean φ (NeZero.pos d) (r := (2 : ℝ)⁻¹ ^ k) (by positivity) x).comp (measurable_h S)

/-- the event of `avg_sub_tail` is measurable, for every set `F` -/
theorem measurableSet_avg (φ : PinDensity (Space d)) (S : Setup K P) (k : ℕ) (F : Set (Space d)) (u : ℝ) : MeasurableSet {ω | ∃ x ∈ F, u < |smoothAvg φ (S.h ω) k x - S.H 0 k x ω|} :=
  measurableSet_exists_lt F (f := fun ω x => |smoothAvg φ (S.h ω) k x - S.H 0 k x ω|) (fun ω => ((continuous_smoothAvg φ _ k).sub (S.continuous_H k.cast_nonneg ω)).abs)
    (fun x => ((measurable_smoothAvg φ S k x).sub (S.measurable_H k.cast_nonneg x)).abs) u

/-- the event of `H_osc_tail` is measurable, for every set `F` -/
theorem measurableSet_osc (φ : PinDensity (Space d)) (S : Setup K P) (k : ℕ) (F : Set (Space d)) (a u : ℝ) :
    MeasurableSet {ω | ∃ x ∈ F, ∃ y : Space d, ‖x - y‖ ≤ a ∧ u < |S.H 0 k x ω - S.H 0 k y ω| + |smoothAvg φ (S.h ω) k x - S.H 0 k x ω|} := by
  have hc := fun ω => S.continuous_H (s := 0) (t := k) k.cast_nonneg ω
  have hm := fun x => S.measurable_H (s := 0) (t := k) k.cast_nonneg x
  have h := measurableSet_exists_lt {p : Space d × Space d | p.1 ∈ F ∧ ‖p.1 - p.2‖ ≤ a} (f := fun ω p => |S.H 0 k p.1 ω - S.H 0 k p.2 ω| + |smoothAvg φ (S.h ω) k p.1 - S.H 0 k p.1 ω|)
    (fun ω => (((hc ω).comp continuous_fst).sub ((hc ω).comp continuous_snd)).abs.add (((continuous_smoothAvg φ (S.h ω) k).comp continuous_fst).sub ((hc ω).comp continuous_fst)).abs)
    (fun p => ((hm p.1).sub (hm p.2)).abs.add ((measurable_smoothAvg φ S k p.1).sub (hm p.1)).abs) u
  convert h using 1
  ext ω
  simp only [mem_ofPred_eq, Prod.exists, and_assoc, exists_and_left]

end

/-- **(c) for the bands `H_{k,k+n}`** of `X_k`: on a region of size `2^{-k}` they are as `H_n` on a fixed region, with the same constants for all `k` and all centres `z`. -/
theorem Hband_sup_tail (K : NoiseKernel d) {F : Set (Space d)} (hF : Bornology.IsBounded F) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (k n : ℕ) (z : Space d) (u : ℝ), 0 ≤ u →
      P {ω | ∃ x ∈ F, C * (n + 1) + u < |S.H k (k + n) (z + (2 : ℝ)⁻¹ ^ k • x) ω|} ≤ ENNReal.ofReal (C * Real.exp (-c * u ^ 2 / (n + 1))) := by
  obtain ⟨c, C, hc, hC, h⟩ := H_sup_tail K hF
  refine ⟨c, C, hc, hC, fun {Ω _ P} S k n z u hu => ?_⟩
  obtain ⟨S', -, hS', -⟩ := exists_zoom S k z
  have := h S' n u hu
  simp only [hS', add_zero] at this
  exact this

end ChargeContinuity.A2
