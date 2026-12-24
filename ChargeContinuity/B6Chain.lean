import ChargeContinuity.SkelB

/-!
# `StB6`, part 1: chains of links, deterministic

`E = E t` a locally regular metric, `Linked` as in `StB5`.
* `fin_to_point`: a representative of a deep level near `z` is joined inside `U` to `z`, if the costs of the links at `z` are summable.
* `fin_along_path`: two representatives of one level, near the ends of a path in `U`, are joined inside `U`.
* `summable_cost`: at a thin point the costs `R e^{εk} u_k(t,z)` are summable for small `ε`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist)
open ChargeContinuity.Skel
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.B6

variable {d : ℕ}

theorem tendsto_rad (A : ℝ) : Tendsto (fun k : ℕ => A * ((k : ℝ) + 1) ^ 2 * msh k) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 (r := (2 : ℝ)⁻¹) (by norm_num [abs_of_pos])).comp (tendsto_add_atTop_nat 1)
  have h2 := h.const_mul (2 * A)
  rw [mul_zero] at h2
  refine h2.congr fun k => ?_
  simp only [Function.comp, msh, Nat.cast_add, Nat.cast_one, pow_succ]; ring

/-- the balls `nr Λ k z` are finally in every neighbourhood -/
theorem eventually_nr {Λ δ : ℝ} (hδ : 0 < δ) : ∀ᶠ k : ℕ in atTop, ∀ z : Space d, nr Λ k z ⊆ Metric.ball z δ :=
  ((tendsto_rad Λ).eventually (gt_mem_nhds hδ)).mono fun _ hk _ => Metric.closedBall_subset_ball hk

variable {E : ℝ → ExtMetric (Space d)} {Rep : ℕ → Set (Space d)} {A Λ t : ℝ} {U : Set (Space d)} {z v : Space d}

/-- **From a representative to the point.** -/
theorem fin_to_point (hE : Tkt.Reg (E t)) {c : ℕ → ℝ → ℝ} {k₀ : ℕ} (hL : ∀ k, k₀ ≤ k → Linked E {t} Rep A Λ (c k) k z) (hU : ∀ k, k₀ ≤ k → nr Λ k z ⊆ U) (hz : z ∈ U)
    (hc : ∑' j, ENNReal.ofReal (c (k₀ + j) t) ≠ ∞) (hv : v ∈ Rep k₀) (hv' : v ∈ nr A k₀ z) : intDist (E t) U v z < ∞ := by
  choose q hq hq' using fun j : ℕ => (hL (k₀ + j) (Nat.le_add_right _ _)).rep
  let p : ℕ → Space d := fun j => if j = 0 then v else q j
  have hp : ∀ j, p j ∈ Rep (k₀ + j) ∧ p j ∈ nr A (k₀ + j) z := fun j => by
    by_cases h : j = 0
    · subst h; simpa [p] using ⟨hv, hv'⟩
    · simpa only [p, ite_eq_right h] using ⟨hq j, hq' j⟩
  have hlim : Tendsto p atTop (𝓝 z) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun j => (hp j).2) ?_
    refine ((tendsto_rad A).comp (tendsto_add_atTop_nat k₀)).congr fun j => ?_
    rw [Function.comp, add_comm j]
  have h := A7.intDist_le_tsum hE hz hlim
  refine (h.trans (ENNReal.tsum_le_tsum fun j => ?_)).trans_lt hc.lt_top
  exact (Tkt.intDist_anti (hU _ (Nat.le_add_right k₀ j)) _ _).trans
    ((hL (k₀ + j) (Nat.le_add_right _ _)).link _ (hp j).1 _ (hp (j + 1)).1 (hp j).2 (hp (j + 1)).2 t rfl)

/-- **Along a path at one level.** The costs may depend on the point; only finiteness matters. -/
theorem fin_along_path (hA : 0 < A) {k : ℕ} {γ : ℝ → Space d} (hγ : ContinuousOn γ (Icc 0 1)) (hL : ∀ s ∈ Icc (0 : ℝ) 1, ∃ c, Linked E {t} Rep A Λ c k (γ s)) (hU : ∀ s ∈ Icc (0 : ℝ) 1, nr Λ k (γ s) ⊆ U)
    {w : Space d} (hv : v ∈ Rep k) (hv' : v ∈ nr A k (γ 0)) (hw : w ∈ Rep k) (hw' : w ∈ nr A k (γ 1)) : intDist (E t) U v w < ∞ := by
  have hrad : 0 < A * ((k : ℝ) + 1) ^ 2 * msh k := by have := msh_pos k; positivity
  have huc : UniformContinuousOn γ (Icc 0 1) := isCompact_Icc.uniformContinuousOn_of_continuous hγ
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.1 huc _ hrad
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  have hN0 : (0 : ℝ) < N + 1 := by positivity
  have hmem : ∀ i : ℕ, i ≤ N + 1 → (i : ℝ) / (N + 1) ∈ Icc (0 : ℝ) 1 := fun i hi => ⟨by positivity, by
    rw [div_le_one hN0]; exact_mod_cast hi⟩
  have key : ∀ i : ℕ, i ≤ N + 1 → ∀ w ∈ Rep k, w ∈ nr A k (γ (i / (N + 1))) → intDist (E t) U v w < ∞ := by
    intro i
    induction i with
    | zero =>
      intro _ w hw hw'
      have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      rw [Nat.cast_zero, zero_div] at hw'
      obtain ⟨c, hc⟩ := hL 0 h0
      exact ((Tkt.intDist_anti (hU 0 h0) _ _).trans (hc.join _ (Metric.mem_closedBall_self hrad.le) v hv w hw hv' hw' t rfl)).trans_lt ENNReal.ofReal_lt_top
    | succ i ih =>
      intro hi w hw hw'
      have hi' : i ≤ N + 1 := by omega
      obtain ⟨c, hc⟩ := hL _ (hmem i hi')
      obtain ⟨u, hu, hu'⟩ := hc.rep
      refine (Tkt.intDist_triangle v u w).trans_lt (ENNReal.add_lt_top.2 ⟨ih hi' u hu hu', ?_⟩)
      refine ((Tkt.intDist_anti (hU _ (hmem i hi')) _ _).trans (hc.join _ ?_ u hu w hw hu' hw' t rfl)).trans_lt ENNReal.ofReal_lt_top
      refine (huc _ (hmem _ hi) _ (hmem i hi') ?_).le
      rw [Real.dist_eq, ← sub_div, Nat.cast_succ, add_sub_cancel_left, abs_of_pos (by positivity)]; exact hN
  refine key (N + 1) le_rfl w hw ?_
  rwa [Nat.cast_succ, div_self hN0.ne']

/-- **Costs at a thin point are summable.** -/
theorem summable_cost {Hz : ℕ → ℝ} {χ R : ℝ} (ht : 0 < t) (hR : 0 ≤ R) (hthin : IsThin Hz (χ / t)) :
    ∃ m : ℕ, Summable fun k : ℕ => R * Real.exp (1 / ((m : ℝ) + 1) * k) * (msh k ^ χ * Real.exp (t * Hz k)) := by
  obtain ⟨r, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 hthin
  have h2 : r < χ / t := EReal.coe_lt_coe_iff.1 h2
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hη : 0 < (χ - t * r) * Real.log 2 := mul_pos (by rw [lt_div_iff₀ ht] at h2; linarith) hl
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hη
  set η := (χ - t * r) * Real.log 2
  refine ⟨m, ?_⟩
  have hs : Summable fun k : ℕ => R * Real.exp (-(η - 1 / ((m : ℝ) + 1))) ^ k :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by linarith))).mul_left R
  refine hs.of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_lt_of_limsup_lt h1, eventually_gt_atTop 0] with k hk hk0
  have hk0' : (0 : ℝ) < k * Real.log 2 := by positivity
  have hk : Hz k ≤ r * (k * Real.log 2) := ((div_lt_iff₀ hk0').1 (EReal.coe_lt_coe_iff.1 hk)).le
  have e1 : msh k ^ χ = Real.exp (-(k * Real.log 2) * χ) := by
    rw [msh, inv_pow, Real.rpow_def_of_pos (by positivity), Real.log_inv, Real.log_pow]
  rw [Real.norm_of_nonneg (by have := msh_pos k; positivity), mul_assoc, e1, ← Real.exp_add, ← Real.exp_add, ← Real.exp_nat_mul]
  gcongr
  have := mul_le_mul_of_nonneg_left hk ht.le
  simp only [η]
  nlinarith

end ChargeContinuity.B6
