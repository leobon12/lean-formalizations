import ChargeContinuity.Q4Path
import ChargeContinuity.SkelDDef

/-!
# `StQ4`, part 2: the cones of `StD3`(a) at the entrance point (deterministic)
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (intDist)
open ChargeContinuity.Skel
open scoped ENNReal

namespace ChargeContinuity.Q4

variable {d : ℕ} {M : ExtMetric (Space d)} {g : Space d}

/-- the output of `StD3`(a) at the vertex `g`: for every direction, good points `y_j`, `j ≥ J`, near `g + 2^{-j}e` with connections in the cone -/
def Cones (M : ExtMetric (Space d)) (Good : Space d → Prop) (g : Space d) (J : ℕ) (a : ℕ → ℝ) : Prop :=
  ∀ e : Space d, ‖e‖ = 1 → ∃ y : ℕ → Space d, ∀ j, J ≤ j → ‖y j - (g + msh j • e)‖ ≤ 1 / 256 * msh j ∧ Good (y j) ∧
    intDist M (Cone g e (1 / 256) ∩ {z | msh (j + 1) / 4 ≤ ‖z - g‖ ∧ ‖z - g‖ ≤ 2 * msh j}) (y j) (y (j + 1)) ≤ ENNReal.ofReal (a j)

theorem tendsto_of_near {y : ℕ → Space d} {e : Space d} {J : ℕ} (he : ‖e‖ = 1) (h : ∀ j, J ≤ j → ‖y j - (g + msh j • e)‖ ≤ 1 / 256 * msh j) : (∀ j, J ≤ j → ‖y j - g‖ ≤ 5 / 4 * msh j) ∧ Tendsto (fun n => y (J + n)) atTop (𝓝 g) := by
  have h1 : ∀ j, J ≤ j → ‖y j - g‖ ≤ 5 / 4 * msh j := fun j hj => by
    have h2 := norm_add_le (y j - (g + msh j • e)) (msh j • e)
    rw [show y j - (g + msh j • e) + msh j • e = y j - g by abel, norm_smul, he, mul_one, Real.norm_of_nonneg (msh_pos j).le] at h2
    linarith [h j hj, msh_pos j]
  refine ⟨h1, tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => h1 (J + n) (Nat.le_add_right _ _)) ?_)⟩
  simpa using ((msh_tendsto.comp (tendsto_add_atTop_nat J)).congr fun l => by rw [Function.comp, add_comm]).const_mul (5 / 4)

/-- the coordinate along the axis of a point of a thin cone -/
theorem cone_coord {z e : Space d} {κ t : ℝ} (he : ‖e‖ = 1) (hκ : κ ≤ 1 / 256) (hz : z ∈ Cone g e κ) (ht : ‖z - g‖ ≤ 2 * t) : ∃ s, 0 ≤ s ∧ s ≤ 21 / 10 * t ∧ ‖z - (g + s • e)‖ ≤ 1 / 256 * s := by
  obtain ⟨s, hs, h⟩ := hz
  have h0 : ‖z - g - s • e‖ ≤ 1 / 256 * s := h.trans (mul_le_mul_of_nonneg_right hκ hs)
  have h1 := norm_sub_norm_le (s • e) (z - g)
  rw [norm_smul, he, mul_one, Real.norm_of_nonneg hs, norm_sub_rev (s • e)] at h1
  exact ⟨s, hs, by linarith, by rwa [← sub_sub]⟩

end ChargeContinuity.Q4
