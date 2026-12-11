import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

/-!
# The geometric smallness choice in the endpoint contradiction

SV-10.6–SV-10.7, paper (10.4), text lines 2027–2039, PDF p. 38.
The radius is chosen after the endpoint moment constants and before the
network concentration constants. Dimension factors belong in `M` already.
-/

noncomputable section
open Filter Topology

namespace PositiveQMetric

/-- The choice (10.4), with any previously fixed positive geometric ceiling. -/
theorem s10_exists_small_radius {M beta cstar p delta₀ : ℝ}
    (hbeta : 0 < beta) (hcstar : 0 < cstar) (hdelta₀ : 0 < delta₀) :
    ∃ delta : ℝ, 0 < delta ∧ delta < delta₀ ∧
      2 * M * delta ^ beta < cstar ^ p / 2 := by
  have hcont : Continuous (fun x : ℝ => 2 * M * x ^ beta) :=
    continuous_const.mul (Real.continuous_rpow_const hbeta.le)
  have ht : ∀ᶠ x : ℝ in 𝓝 0, 2 * M * x ^ beta < cstar ^ p / 2 := by
    apply (hcont.tendsto 0).eventually_lt_const
    simp only [Real.zero_rpow hbeta.ne', mul_zero]
    positivity
  have hneigh : Set.Ioo (0 : ℝ) delta₀ ∈ 𝓝[>] (0 : ℝ) :=
    Ioo_mem_nhdsGT hdelta₀
  obtain ⟨delta, hdelta, hbound⟩ :=
    Filter.nonempty_of_mem (inter_mem hneigh (mem_nhdsWithin_of_mem_nhds ht))
  exact ⟨delta, hdelta.1, hdelta.2, hbound⟩

/-- The explicit floor estimate needed for the section penalties in
SV-10.6. Small graph mass by itself would not give this assertion. -/
theorem s10_penalty_le_of_floor {u s lam tau : ℝ} {m : ℕ}
    (hlam : 0 < lam) (htau : 0 ≤ tau) (hm : 1 ≤ m)
    (hfloor : s / lam < (m : ℝ) + 1) (hbudget : lam * u ≤ tau / 2 * s) :
    u ≤ tau * m := by
  have hdiv : u ≤ tau / 2 * (s / lam) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hlam).mpr
    simpa only [mul_comm u lam] using hbudget
  calc
    u ≤ tau / 2 * (s / lam) := hdiv
    _ ≤ tau / 2 * ((m : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hfloor.le (by positivity)
    _ ≤ tau * m := by
      have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith

/-- The graph-mass normalization in SV-10.6, retaining the additive
one in `s = 1 + log R`. `total` is the near-minimizer budget `F+C`. -/
theorem s10_objective_over_envelope_le_exp {total C R B s a : ℝ}
    (htotal : 0 < total) (hC : 0 < C) (hR : 0 < R)
    (hB : B = R * C) (hs : s = 1 + Real.log R)
    (hlog : Real.log (total / C) ≤ a * s) :
    total / B ≤ Real.exp (1 - (1 - a) * s) := by
  calc
    total / B = (total / C) / R := by rw [hB]; ring
    _ = Real.exp (Real.log (total / C) - Real.log R) := by
      rw [Real.exp_sub, Real.exp_log (div_pos htotal hC), Real.exp_log hR]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      linarith

end PositiveQMetric

#print axioms PositiveQMetric.s10_exists_small_radius
#print axioms PositiveQMetric.s10_penalty_le_of_floor
#print axioms PositiveQMetric.s10_objective_over_envelope_le_exp
