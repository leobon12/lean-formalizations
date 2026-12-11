import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Cheap detours at random geodesic points: the grid Borel–Cantelli skeleton (SV-20.9)

SV-20.9 (first paragraph of the proof of Proposition 13.40, paper pp. 90–91, text lines
4784–4803). Three parts of its proof are proved here.

* **The two summable union bounds** (paragraphs 1–2). Stage `n` uses `O(4^(dn))` grid
  centers (mesh `2^(-2n)/16` in a fixed cube) and the `n+1` radii `2^(-m)`, `n ≤ m ≤ 2n`.
  Block failure at one center has probability `≤ exp(-A n)` with `A > 2d log 2`, and the
  negative-moment failure at one center/radius pair has probability `≤ C_p (2^(-n))^(ηp)`
  with `ηp > 2d`. Both union bounds are summable: `s20_block_union_summable`,
  `s20_moment_union_summable` (through `s20_summable_poly_geometric`).
* **Borel–Cantelli over finite stages** (paragraph 2): if every event of stage `n` has
  probability `≤ b n` and `∑ (#stage n) b n < ∞`, then almost surely, from some stage on, no
  event of the stage occurs. `s20_grid_borel_cantelli`. Countably many cubes and rational
  `η` are then joined by `ae_all_iff`.
* **The deterministic decay** (paragraph 3): `r^η s_r ≤ X_r ≤ A r^β` with `η < β` gives
  detour cost `K s_r ≤ K A r^(β-η)`, which tends to zero. `s20_detour_cost_le`,
  `s20_detour_cost_tendsto`.

The annular block inequality itself (independence across scales, 2.3/12.1), the
negative-moment input and the geometric template that matches a crossed test shell to a
grid center are not formalized here.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

/-- `∑ c (n+1) rⁿ < ∞` for `0 ≤ r < 1`. -/
theorem s20_summable_poly_geometric {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (c : ℝ) :
    Summable (fun n : ℕ => c * ((n + 1) * r ^ n)) := by
  have hn : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  have h := (summable_pow_mul_geometric_of_norm_lt_one 1 hn).add
    (summable_geometric_of_lt_one h0 h1)
  refine (h.mul_left c).congr fun n => ?_
  simp only [pow_one]
  ring

/-- SV-20.9, block union bound: with `A > 2d log 2`, `∑ c (n+1) 4^(dn) e^(-An) < ∞`. -/
theorem s20_block_union_summable (d : ℕ) {A : ℝ} (hA : 2 * d * Real.log 2 < A) (c : ℝ) :
    Summable (fun n : ℕ => c * ((n + 1) * ((4 : ℝ) ^ d) ^ n * Real.exp (-A * n))) := by
  set r : ℝ := (4 : ℝ) ^ d * Real.exp (-A) with hr
  have hr0 : 0 ≤ r := by positivity
  have h4 : (4 : ℝ) ^ d = Real.exp (2 * d * Real.log 2) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← Real.exp_log (by positivity :
      (0 : ℝ) < 2 ^ (2 * d)), Real.log_pow]
    push_cast
    ring_nf
  have hr1 : r < 1 := by
    rw [hr, h4, ← Real.exp_add]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  refine (s20_summable_poly_geometric hr0 hr1 c).congr fun n => ?_
  rw [hr, mul_pow, ← Real.exp_nat_mul]
  ring_nf

/-- SV-20.9, negative-moment union bound: with `ηp > 2d`,
`∑ c (n+1) 4^(dn) (2^(-ηp))ⁿ < ∞`. -/
theorem s20_moment_union_summable (d : ℕ) {η p : ℝ} (hηp : 2 * (d : ℝ) < η * p) (c : ℝ) :
    Summable (fun n : ℕ => c * ((n + 1) * ((4 : ℝ) ^ d) ^ n *
      ((2 : ℝ) ^ (-(η * p))) ^ n)) := by
  set r : ℝ := (4 : ℝ) ^ d * (2 : ℝ) ^ (-(η * p)) with hr
  have hr0 : 0 ≤ r := by positivity
  have h4 : (4 : ℝ) ^ d = (2 : ℝ) ^ (2 * (d : ℝ)) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← Real.rpow_natCast]
    push_cast
    rfl
  have hr1 : r < 1 := by
    rw [hr, h4, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine (s20_summable_poly_geometric hr0 hr1 c).congr fun n => ?_
  rw [hr, mul_pow]
  ring

/-- SV-20.9, Borel–Cantelli over finite stages: if every event of stage `n` has probability
at most `b n` and the union bounds `#(stage n) · b n` are summable, then almost surely no
event of the stage occurs from some stage on. -/
theorem s20_grid_borel_cantelli {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (I : ℕ → Finset ι) (F : ℕ → ι → Set Ω) (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n)
    (hF : ∀ n, ∀ i ∈ I n, P (F n i) ≤ ENNReal.ofReal (b n))
    (hsum : Summable (fun n => ((I n).card : ℝ) * b n)) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ i ∈ I n, ω ∉ F n i := by
  let s : ℕ → Set Ω := fun n => ⋃ i ∈ I n, F n i
  have hs : ∀ n, P (s n) ≤ ENNReal.ofReal (((I n).card : ℝ) * b n) := by
    intro n
    calc P (s n) ≤ ∑ i ∈ I n, P (F n i) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _i ∈ I n, ENNReal.ofReal (b n) := Finset.sum_le_sum (hF n)
      _ = ENNReal.ofReal (((I n).card : ℝ) * b n) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast]
  have htsum : (∑' n, P (s n)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hs)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by have := hb n; positivity) hsum]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem htsum] with ω hω
  filter_upwards [hω] with n hn i hi hωi
  exact hn (mem_biUnion hi hωi)

/-- SV-20.9, the deterministic bound at a successful radius:
`r^η s ≤ X ≤ A r^β` and cost `≤ K s` give cost `≤ K A r^(β-η)`. -/
theorem s20_detour_cost_le {r η β s X A K cost : ℝ} (hr : 0 < r) (hK : 0 ≤ K)
    (hlow : r ^ η * s ≤ X) (hup : X ≤ A * r ^ β) (hcost : cost ≤ K * s) :
    cost ≤ K * A * r ^ (β - η) := by
  have hrη : 0 < r ^ η := Real.rpow_pos_of_pos hr η
  have hs : s ≤ A * r ^ (β - η) := by
    rw [Real.rpow_sub hr]
    rw [mul_div_assoc', le_div_iff₀ hrη]
    linarith [mul_comm s (r ^ η)]
  calc cost ≤ K * s := hcost
    _ ≤ K * (A * r ^ (β - η)) := mul_le_mul_of_nonneg_left hs hK
    _ = K * A * r ^ (β - η) := by ring

/-- SV-20.9, the decay: for `η < β` the bound `K A r^(β-η)` tends to zero as `r → 0⁺`. -/
theorem s20_detour_cost_tendsto {η β K A : ℝ} (hηβ : η < β) :
    Tendsto (fun r : ℝ => K * A * r ^ (β - η)) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun r : ℝ => r ^ (β - η)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousWithinAt (fun r : ℝ => r ^ (β - η)) (Ici 0) 0 :=
      (Real.continuousAt_rpow_const 0 (β - η) (Or.inr (by linarith))).continuousWithinAt
    have := hc.tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    simpa [Real.zero_rpow (by linarith : β - η ≠ 0)] using this
  simpa using h.const_mul (K * A)

#print axioms s20_block_union_summable
#print axioms s20_moment_union_summable
#print axioms s20_grid_borel_cantelli
#print axioms s20_detour_cost_le
#print axioms s20_detour_cost_tendsto

end PositiveQMetric
