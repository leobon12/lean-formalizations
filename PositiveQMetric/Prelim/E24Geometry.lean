import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic

/-!
# E-24: buffered annular footprints

These normed-space statements apply in particular to the maximum norm on
`Fin d → ℝ`. They distinguish spatial disjointness from disjoint scale bands.
-/

namespace PositiveQMetric

/-- The buffered footprint of a translated scaled annulus lies in the
expanded shell about any nearby center. In the source, δ = R_K γ. -/
theorem e24_buffered_shell {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b δ κ r : ℝ} (hr : 0 < r) {x z u v : E}
    (hu : a < ‖u‖ ∧ ‖u‖ < b)
    (hz : ‖z - x‖ ≤ κ * r) (hv : ‖v‖ ≤ δ * r) :
    (a - δ - κ) * r < ‖z + r • u + v - x‖ ∧
      ‖z + r • u + v - x‖ < (b + δ + κ) * r := by
  have he : z + r • u + v - x = (z - x) + r • u + v := by abel
  have hn : ‖r • u‖ = r * ‖u‖ := by rw [norm_smul, Real.norm_of_nonneg hr.le]
  have hlo := norm_sub_le (z + r • u + v - x) ((z - x) + v)
  have hre : z + r • u + v - x - ((z - x) + v) = r • u := by abel
  rw [hre, hn] at hlo
  have hshift : ‖(z - x) + v‖ ≤ κ * r + δ * r :=
    (norm_add_le _ _).trans (add_le_add hz hv)
  have hupper : ‖z + r • u + v - x‖ ≤ κ * r + r * ‖u‖ + δ * r := by
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add hz hn.le)) hv)
  have ha := mul_lt_mul_of_pos_left hu.1 hr
  have hb := mul_lt_mul_of_pos_left hu.2 hr
  constructor <;> nlinarith

/-- Radial separation makes the whole noise regions disjoint even if their
scale intervals overlap. The second coordinate may be any noise scale space. -/
theorem e24_disjoint_noise_regions {E S : Type*} [NormedAddCommGroup E]
    {x : E} {A B r s : ℝ} (hsep : B * s ≤ A * r)
    {U V : Set E} (hU : ∀ y ∈ U, A * r < ‖y - x‖)
    (hV : ∀ y ∈ V, ‖y - x‖ < B * s) (I J : Set S) :
    Disjoint (U ×ˢ I) (V ×ˢ J) := by
  apply Set.disjoint_left.2
  intro p hp hq
  have h₁ := hU p.1 hp.1
  have h₂ := hV p.1 hq.1
  linarith

/-- A deterministic integer dyadic separation exists for every fixed pair
of positive shell radii. -/
theorem e24_exists_scale_separation {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ∃ L : ℕ, 1 ≤ L ∧ B * (1 / 2 : ℝ) ^ L < A := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hA hB)
    (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨n + 1, by omega, ?_⟩
  have hp : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ n := by
    rw [pow_succ]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
  have ht := (hp.trans_lt hn)
  simpa only [mul_comm] using (lt_div_iff₀ hB).1 ht

#print axioms e24_buffered_shell
#print axioms e24_disjoint_noise_regions
#print axioms e24_exists_scale_separation

end PositiveQMetric
