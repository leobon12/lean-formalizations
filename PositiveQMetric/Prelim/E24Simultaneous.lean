import PositiveQMetric.Prelim.E24Eventual
import PositiveQMetric.Prelim.E24Stages

/-!
# E-24: the concrete spatial net and every-point conclusion

This composes the actual dyadic candidates and finite coordinate grids with
the Borel–Cantelli step. The single-configuration probability estimate is an
explicit predecessor, supplied by `e24_uniform_annular_density` once the
source field bridges have been established.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Classical Filter HigherDimLFPP

namespace PositiveQMetric

/-- In a fixed coordinate box, one probability-one event gives successful
annuli of a positive density around every point at every sufficiently large
integer stage `[a,2a]`. Centers are actual points of the explicit finite net.
Their displacement from the surrounded point is controlled at every radius. -/
theorem e24_every_point_in_box {Ω : Type*} [MeasurableSpace Ω] {d L : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (hL : 0 < L)
    (x₀ : Rd d) {R C B : ℝ} (hR : 0 ≤ R) (hC : 0 < C) (hB : 0 ≤ B)
    (hgap : 2 * d * Real.log 2 < B * (1 / (L : ℝ)))
    (full : ∀ a, Rd d → Fin (a / L + 1) → Set Ω)
    (htail : ∀ a z,
      P.real {ω | ((Finset.univ.filter (fun i => ω ∈ full a z i)).card : ℝ) <
        ((a / L + 1 : ℕ) : ℝ) / 2} ≤ 2 * Real.exp (-B * (a / L + 1 : ℕ))) :
    ∀ᵐ ω ∂P, ∀ᶠ a in atTop, ∀ x ∈ Osc.box x₀ R,
      ∃ z ∈ Osc.grid x₀ R ((1 / 2 : ℝ) ^ (2 * a) / C),
        (∀ i : Fin (a / L + 1),
          ‖x - z‖ ≤ (Real.sqrt d / C) * (1 / 2 : ℝ) ^ (a + L * i.val)) ∧
        ((a / L + 1 : ℕ) : ℝ) / 2 ≤
          ((Finset.univ.filter (fun i => ω ∈ full a z i)).card : ℝ) := by
  exact e24_eventually_every_point P
    (fun a => Osc.grid x₀ R ((1 / 2 : ℝ) ^ (2 * a) / C))
    (fun a => a / L + 1) full (Osc.box x₀ R)
    (fun a z i x => ‖x - z‖ ≤
      (Real.sqrt d / C) * (1 / 2 : ℝ) ^ (a + L * i.val))
    (fun a x hx => e24_grid_covers_candidates x₀ hC a hx)
    (D := (2 * R * C + 1) ^ d) (k := 2 * d * Real.log 2)
    (by positivity) hB hgap (e24_grid_card x₀ hR hC)
    (fun a => (e24_logarithmic_candidates hL a).1) (fun a z _ => htail a z)

/-- Countable exhaustion gives the same event for all integer-radius boxes.
The label parameters, scale separation, and rate remain fixed. The eventual
stage threshold may depend on the box and on the sample, as in the paper. -/
theorem e24_every_point_all_boxes {Ω : Type*} [MeasurableSpace Ω] {d L : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (hL : 0 < L)
    {C B : ℝ} (hC : 0 < C) (hB : 0 ≤ B)
    (hgap : 2 * d * Real.log 2 < B * (1 / (L : ℝ)))
    (full : ∀ a, Rd d → Fin (a / L + 1) → Set Ω)
    (htail : ∀ a z,
      P.real {ω | ((Finset.univ.filter (fun i => ω ∈ full a z i)).card : ℝ) <
        ((a / L + 1 : ℕ) : ℝ) / 2} ≤ 2 * Real.exp (-B * (a / L + 1 : ℕ))) :
    ∀ᵐ ω ∂P, ∀ R : ℕ, ∀ᶠ a in atTop, ∀ x ∈ Osc.box (0 : Rd d) R,
      ∃ z ∈ Osc.grid 0 R ((1 / 2 : ℝ) ^ (2 * a) / C),
        (∀ i : Fin (a / L + 1),
          ‖x - z‖ ≤ (Real.sqrt d / C) * (1 / 2 : ℝ) ^ (a + L * i.val)) ∧
        ((a / L + 1 : ℕ) : ℝ) / 2 ≤
          ((Finset.univ.filter (fun i => ω ∈ full a z i)).card : ℝ) := by
  exact ae_all_iff.2 fun R =>
    e24_every_point_in_box P hL 0 (Nat.cast_nonneg R) hC hB hgap full htail

#print axioms e24_every_point_in_box
#print axioms e24_every_point_all_boxes

end PositiveQMetric
