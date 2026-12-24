import ChargeContinuity.B3Law
import ChargeContinuity.B3Loc

/-!
# Edge laws, good points, open sites

`main : Skel.StB3 d K`. `C₀ = L₀ + 1`, `c_d = 1/(100 N)`, `N` the number of the edges of a site (`2d` neighbours and the child).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open HigherDimLFPP.Perc (Zd LAdj)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.B3
open Skel

variable {d : ℕ} [NeZero d]

/-- **`StB3`.** -/
theorem main (K : NoiseKernel d) : Skel.StB3 d K := fun _ => by
  have hN : (0 : ℝ) < Fintype.card (Dir d) := by exact_mod_cast Fintype.card_pos
  refine ⟨⟨L0 d + 1, by linarith [L0_ge d], fun χ D β T R hD h0 h1 hT hT0 _ => ⟨fun S c hc k i => openSite_loc hD h0 h1 hT hT0 R S hc k i, fun S S' k k' i i' => prob_open_eq hD h0 h1 hT hT0 R S S' k k' i i'⟩⟩,
    ⟨1 / (100 * Fintype.card (Dir d)), by positivity, fun χ D β T R p p₁ hD h0 h1 hT hT0 _ hp hp₁ hU {Ω _ P} S k i => ?_⟩, fun χ D β T R hR {Ω _ P} S ω k i z hO hz => ?_⟩
  · refine (not_open_le hD h0 h1 hT hT0 hU S k i).trans ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_ofNat 100, ← ENNReal.ofReal_mul hN.le, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at hp₁
    linarith
  · exact ⟨fun z' hz' t ht => (ecost_mono' (L0_le_two d)).trans (cost_same hR hO hz hz' t ht), fun i' z' ha hO' hz' t ht => cost_nbr hR hz ha hO' hz' t ht, fun z' hO' hz' => cost_child hR hz hO' hz'⟩

end ChargeContinuity.B3
