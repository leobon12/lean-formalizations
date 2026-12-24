import SubcriticalLimit.MxHeight

/-! # A point of the mesh next to every point -/

set_option autoImplicit false
noncomputable section
open Filter Topology Set
open PositiveQMetric NonposCharge SubcriticalLimit.Mx
open HigherDimLFPP.DGZ (cbox)

namespace SubcriticalLimit.A11

variable {d : ℕ}

/-- rounding of `x` to `κ e^{-n} ℤ^d` -/
def rnd (κ : ℝ) (n : ℕ) (x : Space d) : Space d := WithLp.toLp 2 fun i => κ * Real.exp (-n) * round (x i / (κ * Real.exp (-n)))

theorem abs_sub_rnd {κ : ℝ} (hκ : 0 < κ) (n : ℕ) (x : Space d) (i : Fin d) : |x i - rnd κ n x i| ≤ κ * Real.exp (-n) / 2 := by
  have hs : 0 < κ * Real.exp (-(n : ℝ)) := by positivity
  change |x i - κ * Real.exp (-n) * round (x i / (κ * Real.exp (-n)))| ≤ _
  set s := κ * Real.exp (-(n : ℝ))
  have e : x i - s * round (x i / s) = s * (x i / s - round (x i / s)) := by field_simp
  rw [e, abs_mul, abs_of_pos hs]
  have := mul_le_mul_of_nonneg_left (abs_sub_round (x i / s)) hs.le
  linarith

theorem mem_cbox_rnd {κ R : ℝ} (hκ : 0 < κ) (hR : κ / 2 ≤ R) (n : ℕ) (x : Space d) : x ∈ cbox (rnd κ n x) (R * Real.exp (-n)) := fun i =>
  (abs_sub_rnd hκ n x i).trans (by nlinarith [Real.exp_pos (-(n : ℝ))])

/-- the sup-norm neighbourhood of radius `r` -/
def nbhd (r : ℝ) (J : Set (Space d)) : Set (Space d) := {y | ∃ x ∈ J, y ∈ cbox x r}

theorem subset_nbhd {r : ℝ} (hr : 0 ≤ r) (J : Set (Space d)) : J ⊆ nbhd r J := fun x hx => ⟨x, hx, fun i => by simpa using hr⟩

theorem isBounded_nbhd {r : ℝ} (hr : 0 ≤ r) {J : Set (Space d)} (hJ : Bornology.IsBounded J) : Bornology.IsBounded (nbhd r J) := by
  obtain ⟨ρ, -, hρ⟩ := exists_radius hJ
  refine (Metric.isBounded_closedBall (x := (0 : Space d)) (r := √(d : ℝ) * r + ρ)).subset ?_
  rintro y ⟨x, hx, hy⟩
  rw [mem_closedBall_zero_iff]
  have h1 : ‖y - x‖ ≤ √(d : ℝ) * r := HigherDimLFPP.Osc.norm_sub_le_of_mem_box hr hy
  have h2 := norm_le_norm_sub_add y x
  linarith [hρ x hx]

theorem rnd_mem_mesh {κ : ℝ} (hκ : 0 < κ) {J : Set (Space d)} (n : ℕ) {x : Space d} (hx : x ∈ J) : rnd κ n x ∈ mesh κ n (nbhd κ J) := by
  refine ⟨⟨x, hx, fun i => ?_⟩, fun i => round (x i / (κ * Real.exp (-n))), fun i => rfl⟩
  rw [abs_sub_comm]
  refine (abs_sub_rnd hκ n x i).trans ?_
  have : Real.exp (-(n : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 n.cast_nonneg)
  nlinarith

end SubcriticalLimit.A11
