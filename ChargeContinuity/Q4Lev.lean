import ChargeContinuity.Q4Cone
import ChargeContinuity.SkelD

/-!
# `StQ4`, part 5: one good level of `|z|` for both contacts; numbers

* `levels`: `3/4 + 3/4 > 1`: a common level `σ` of `|z|` near `s` with good points near `sx` and near `sy`.
* `exists_pt`: a good point near any point.
* `exists_N`, `exists_J`: the choice of `N` and of the scale `ρ = 2^{-J}`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open ChargeContinuity.Skel
open scoped ENNReal

namespace ChargeContinuity.Q4

variable {d : ℕ}

/-- **One radius for both contacts** -/
theorem levels {Q : Space d → Prop} {x y : Space d} {s : ℝ} {k : ℕ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hs : 0 ≤ s) (h1 : volume (badLev (fun z => ‖z‖) (s • x) k Q) ≤ ENNReal.ofReal (msh k / 4))
    (h2 : volume (badLev (fun z => ‖z‖) (s • y) k Q) ≤ ENNReal.ofReal (msh k / 4)) :
    ∃ σ : ℝ, |σ - s| ≤ msh k / 2 ∧ (∃ v, ‖v - s • x‖ ≤ msh k ∧ ‖v‖ = σ ∧ Q v) ∧ ∃ v, ‖v - s • y‖ ≤ msh k ∧ ‖v‖ = σ ∧ Q v := by
  have hk := msh_pos k
  have nx : ‖s • x‖ = s := by rw [norm_smul, hx, mul_one, Real.norm_of_nonneg hs]
  have ny : ‖s • y‖ = s := by rw [norm_smul, hy, mul_one, Real.norm_of_nonneg hs]
  have hne : ¬ Icc (s - msh k / 2) (s + msh k / 2) ⊆ badLev (fun z => ‖z‖) (s • x) k Q ∪ badLev (fun z => ‖z‖) (s • y) k Q := fun h => by
    have h3 := ((measure_mono h).trans (measure_union_le _ _)).trans (add_le_add h1 h2)
    rw [Real.volume_Icc, ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
    linarith
  obtain ⟨σ, hσ, hn⟩ := not_subset.1 hne
  rw [mem_union, not_or] at hn
  have key : ∀ w : Space d, ‖w‖ = s → σ ∉ badLev (fun z => ‖z‖) w k Q → ∃ v, ‖v - w‖ ≤ msh k ∧ ‖v‖ = σ ∧ Q v := fun w hw hn => by
    by_contra hc
    refine hn ⟨by change σ ∈ Icc (‖w‖ - _) (‖w‖ + _); rw [hw]; exact hσ, fun ⟨v, h4, h5, h6⟩ => hc ⟨v, (mem_ball_iff_norm.1 h4).le, h5, h6⟩⟩
  exact ⟨σ, abs_le.2 ⟨by linarith [hσ.1], by linarith [hσ.2]⟩, key _ nx hn.1, key _ ny hn.2⟩

/-- a good point near `y` -/
theorem exists_pt {ϑ : Space d → ℝ} {y : Space d} {k : ℕ} {Q : Space d → Prop} (h : volume (badLev ϑ y k Q) ≤ ENNReal.ofReal (msh k / 4)) : ∃ v, ‖v - y‖ ≤ msh k ∧ Q v := by
  have hk := msh_pos k
  have hne : ¬ Icc (ϑ y - msh k / 2) (ϑ y + msh k / 2) ⊆ badLev ϑ y k Q := fun h' => by
    have h3 := (measure_mono h').trans h
    rw [Real.volume_Icc, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
    linarith
  obtain ⟨σ, hσ, hn⟩ := not_subset.1 hne
  by_contra hc
  exact hn ⟨hσ, fun ⟨v, h4, _, h6⟩ => hc ⟨v, (mem_ball_iff_norm.1 h4).le, h6⟩⟩

theorem exp_tendsto {r : ℝ} (hr : 0 < r) (A : ℝ) : Tendsto (fun j : ℕ => A * Real.exp (-(r * j))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun j : ℕ => r * (j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop hr
  simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul A

theorem exists_N {C c q : ℝ} (hC : 0 < C) (hc : 0 < c) (hq : 0 < q) : ∃ N₀ : ℝ, ∀ N, N₀ ≤ N → C * Real.exp (-(c * N)) ≤ q := by
  obtain ⟨n, hn⟩ := ((exp_tendsto hc C).eventually (ge_mem_nhds hq)).exists
  exact ⟨n, fun N hN => (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hN hc.le))) hC.le).trans hn⟩

/-- the pieces in the cone: `∑_n A e^{-r(j+n)} = e^{-rj} · A ∑_n e^{-rn}` -/
theorem tail {A r : ℝ} (hr : 0 < r) (j : ℕ) : Summable (fun n : ℕ => A * Real.exp (-(r * ((j + n : ℕ) : ℝ)))) ∧
    ∑' n : ℕ, A * Real.exp (-(r * ((j + n : ℕ) : ℝ))) = A * (∑' n : ℕ, Real.exp (-(r * n))) * Real.exp (-(r * j)) := by
  have h1 : Summable fun n : ℕ => Real.exp (-(r * n)) := (Real.summable_exp_nat_mul_iff.2 (neg_neg_iff_pos.2 hr)).congr fun n => by rw [mul_comm, neg_mul]
  have h2 : ∀ n : ℕ, A * Real.exp (-(r * ((j + n : ℕ) : ℝ))) = A * Real.exp (-(r * j)) * Real.exp (-(r * n)) := fun n => by
    rw [mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
  exact ⟨(h1.mul_left (A * Real.exp (-(r * j)))).congr fun n => (h2 n).symm, by rw [tsum_congr h2, tsum_mul_left]; ring⟩

/-- **the choice of `ρ = 2^{-J}`** -/
theorem exists_J {m₀ B r r' A A' c : ℝ} (hm : 0 < m₀) (hr : 0 < r) (hr' : 0 < r') (hc : 0 < c) : ∃ J : ℕ, B ≤ J ∧ msh J ≤ m₀ ∧ 1301 * (A * Real.exp (-(r * J))) + A' * Real.exp (-(r' * J)) < c := by
  have h1 : Tendsto (fun J : ℕ => 1301 * (A * Real.exp (-(r * J))) + A' * Real.exp (-(r' * J))) atTop (𝓝 0) := by
    simpa using ((exp_tendsto hr A).const_mul 1301).add (exp_tendsto hr' A')
  exact ((tendsto_natCast_atTop_atTop.eventually_ge_atTop B).and ((msh_tendsto.eventually (ge_mem_nhds hm)).and (h1.eventually (gt_mem_nhds hc)))).exists

end ChargeContinuity.Q4
