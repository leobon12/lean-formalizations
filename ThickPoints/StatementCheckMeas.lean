import ThickPoints.StatementCheckHeight
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-!
# Checks of `StatementDefs.lean`: `A_n` is a random variable

* `continuous_annularHeight`, `measurable_annularHeight`: "The path optimizations below are measurable functionals of continuous fields", page 4.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric

namespace ThickPoints.ST

variable {d : ℕ}

theorem abs_annularHeight_sub_le (hd : 0 < d) {f g : Space d → ℝ} (hf : Continuous f) (hg : Continuous g) {c : ℝ} (h : ∀ x ∈ cube 2, |f x - g x| ≤ c) : |annularHeight f - annularHeight g| ≤ c := by
  have h3 := annularHeight_sub_le hd hf hg (c := c) fun x hx => by have := (abs_le.1 (h x hx)).2; linarith
  have h4 := annularHeight_sub_le hd hg hf (c := c) fun x hx => by have := (abs_le.1 (h x hx)).1; linarith
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- `f ↦ sup_{P ∈ 𝒜} min_P f` is continuous on the space of continuous functions, with uniform convergence on compact sets. -/
theorem continuous_annularHeight (hd : 0 < d) : Continuous (fun f : C(Space d, ℝ) => annularHeight (f : Space d → ℝ)) := by
  rw [continuous_iff_continuousAt]
  intro f
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have h0 : Tendsto (fun g : C(Space d, ℝ) => g) (𝓝 f) (𝓝 f) := tendsto_id
  rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn] at h0
  have h1 := Metric.tendstoUniformlyOn_iff.1 (h0 (cube 2) (isCompact_cube 2)) (ε / 2) (half_pos hε)
  refine h1.mono fun g hg => ?_
  rw [Real.dist_eq]
  refine (abs_annularHeight_sub_le hd g.continuous f.continuous (c := ε / 2) fun x hx => ?_).trans_lt (half_lt_self hε)
  have h2 := hg x hx
  rw [Real.dist_eq, abs_sub_comm] at h2
  exact h2.le

theorem measurable_annular (hd : 0 < d) : Measurable (fun f : C(Space d, ℝ) => annularHeight (f : Space d → ℝ)) := (continuous_annularHeight hd).measurable

/-- **`A_n` is a random variable.** -/
theorem measurable_annularHeight (hd : 0 < d) {Ω : Type*} [MeasurableSpace Ω] {H : Space d → Ω → ℝ} (hc : ∀ ω, Continuous fun x => H x ω) (hm : ∀ x, Measurable (H x)) :
    Measurable fun ω => annularHeight fun x => H x ω := by
  have h1 : Measurable fun ω => (⟨fun x => H x ω, hc ω⟩ : C(Space d, ℝ)) := ContinuousMap.measurable_iff_eval.2 hm
  exact Measurable.comp (g := fun f : C(Space d, ℝ) => annularHeight (f : Space d → ℝ)) (f := fun ω => ⟨fun x => H x ω, hc ω⟩) (measurable_annular hd) h1

end ThickPoints.ST
