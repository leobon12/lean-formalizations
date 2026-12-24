import SubcriticalLimit.A11Main
import SubcriticalLimit.SkelDef

/-! # `A11Main` for the rounding `Skel.near` of `SkelDef.lean`: boxes `cbox 0 r`, mesh points in `cbox 0 (r + 1)` -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric NonposCharge SubcriticalLimit.Mx
open HigherDimLFPP.DGZ (cbox)
open SubcriticalLimit.Br (OscBound LowerBound)

namespace SubcriticalLimit.A11

universe u

variable {d : ℕ}

theorem isBounded_cbox (r : ℝ) : Bornology.IsBounded (cbox (0 : Space d) r) := by
  refine (Metric.isBounded_closedBall (x := (0 : Space d)) (r := √(d : ℝ) * max r 0)).subset fun x hx => ?_
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact HigherDimLFPP.Osc.norm_sub_le_of_mem_box (le_max_right _ _) fun i => (hx i).trans (le_max_left _ _)

theorem mem_cbox_near (n : ℕ) (x : Space d) : x ∈ cbox (Skel.near n x) (6 * Real.exp (-n)) := fun i => by
  rw [abs_sub_comm]
  exact (Skel.abs_near_sub_le n x i).trans (by linarith [Real.exp_pos (-(n : ℝ))])

variable [NeZero d] {K : NoiseKernel d} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}

/-- **`A11Main`** for `Skel.near` -/
theorem field_event_near (S : Setup K P) (r : ℝ) :
    ∀ᵐ ω ∂P,
      (∀ᶠ n : ℕ in atTop, ∀ z ∈ mesh 1 n (cbox 0 (r + 1)), ∀ k ≤ n, ∀ w ∈ cbox z (6 * Real.exp (-n)),
        |Ht S k w ω - Ht S k z ω| ≤ V S n z ω ^ (3 / 4 : ℝ)) ∧
      (∀ a : ℝ, a < 1 / (2 * qd d) → ∀ᶠ n : ℕ in atTop, ∀ z ∈ mesh 1 n (cbox 0 (r + 1)), a * Real.log n ≤ V S n z ω) ∧
      OscBound (qd d) (3 / 4) (cbox 0 r) Skel.near (fun k x => Ht S k x ω) ∧
      ∀ a : ℝ, a < 1 / (2 * qd d) → LowerBound (qd d) a (cbox 0 r) fun k x => Ht S k x ω := by
  have hJ' := isBounded_cbox (d := d) (r + 1)
  filter_upwards [osc_height S (p := 3 / 4) (by norm_num) one_pos (by norm_num : (0 : ℝ) < 6) hJ', height_all S one_pos hJ'] with ω h1 h2
  have h3 : OscBound (qd d) (3 / 4) (cbox 0 r) Skel.near (fun k x => Ht S k x ω) :=
    oscBound_of_mesh h1 (Eventually.of_forall fun n x hx => ⟨Skel.near_mem_mesh n hx, mem_cbox_near n x⟩)
  exact ⟨h1, h2, h3, fun a ha => lowerBound_of_mesh (by norm_num) (by norm_num) h2 (Eventually.of_forall fun n x hx => Skel.near_mem_mesh n hx) h3 ha⟩

end SubcriticalLimit.A11
