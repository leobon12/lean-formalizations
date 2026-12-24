import AllChargeCovariance.ChaFinal
import AllChargeCovariance.CloPush

/-!
# The charts `ψ_p` tend to the identity as `p → ∞`

`confTo_chart`, `confTo_chart_symm`: the charts `ψ_p` with poles `p_k → ∞` and their inverses satisfy `ConfTo`, so the convergence of the pushed fields (`push_L2`, `push_prob`) and of the internal metrics (`exists_swLim_of_chart`, through
`chartTo_psi`) apply to them.
-/

set_option autoImplicit false
noncomputable section
open TopologicalSpace Set Filter Topology
open PositiveQMetric

namespace AllChargeCovariance.Clo

variable {d : ℕ} {U V : ℕ → Opens (Space d)}

theorem confTo_of_psi {φ : ∀ k, ConformalDiffeo (U k) (V k)} {p : ℕ → Space d} (hp : ∀ k, p k ≠ 0) (hlim : Tendsto (fun k => ‖p k‖) atTop atTop)
    (hU : ∀ k x, x ≠ p k → x ∈ U k) (hφ : ∀ k, (φ k).toFun = Cha.psi (p k)) (hl : ∀ k x, x ≠ p k → (φ k).lam x = Cha.lamP (p k) x) : ConfTo φ := by
  have far : ∀ K : Set (Space d), IsCompact K → ∃ R : ℝ, 0 ≤ R ∧ (∀ x ∈ K, ‖x‖ ≤ R) ∧ ∀ᶠ k in atTop, 16 * R ≤ ‖p k‖ := fun K hK => by
    obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    exact ⟨max R 0, le_max_right _ _, fun x hx => (hR x hx).trans (le_max_left _ _), hlim.eventually_ge_atTop _⟩
  refine ⟨fun K hK => ?_, fun K hK => ?_, fun K hK => ?_⟩ <;> obtain ⟨R, hR0, hR, hev⟩ := far K hK
  · filter_upwards [hev] with k hk x hx
    exact hU k x (Cha.near_ne (hp k) ((mul_le_mul_of_nonneg_left (hR x hx) (by norm_num)).trans hk))
  · refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    filter_upwards [hev, hlim.eventually_gt_atTop (4 * R ^ 2 / ε)] with k hk hk' x hx
    have h0 := norm_pos_iff.2 (hp k)
    rw [id, dist_comm, dist_eq_norm, hφ]
    refine (Cha.norm_psi_sub_le (hp k) ((mul_le_mul_of_nonneg_left (hR x hx) (by norm_num)).trans hk)).trans_lt ?_
    rw [div_lt_iff₀ hε] at hk'
    rw [div_lt_iff₀ h0]
    have : ‖x‖ ^ 2 ≤ R ^ 2 := by gcongr; exact hR x hx
    linarith
  · refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    filter_upwards [hev, hlim.eventually_gt_atTop (4 * R / ε)] with k hk hk' x hx
    have h0 := norm_pos_iff.2 (hp k)
    have h1 := (mul_le_mul_of_nonneg_left (hR x hx) (by norm_num)).trans hk
    rw [dist_comm, Real.dist_eq, hl k x (Cha.near_ne (hp k) h1)]
    refine (Cha.abs_lamP_sub_one_le (hp k) h1).trans_lt ?_
    rw [div_lt_iff₀ hε] at hk'
    rw [← mul_div_assoc, div_lt_iff₀ h0]
    linarith [hR x hx]

theorem confTo_chart (hd : 0 < d) {p : ℕ → Space d} (hp : ∀ k, p k ≠ 0) (hlim : Tendsto (fun k => ‖p k‖) atTop atTop) : ConfTo fun k => Cha.chart (hp k) :=
  confTo_of_psi hp hlim (fun _ _ h => h) (fun _ => rfl) fun k _ h => Cha.chart_lam hd (hp k) h

theorem confTo_chart_symm (hd : 0 < d) {p : ℕ → Space d} (hp : ∀ k, p k ≠ 0) (hlim : Tendsto (fun k => ‖p k‖) atTop atTop) :
    ConfTo fun k => (Cha.chart (hp k)).symm :=
  confTo_of_psi (p := fun k => -p k) (fun k => neg_ne_zero.2 (hp k)) (by simpa using hlim) (fun _ _ h => h) (fun _ => rfl) fun k _ h => Cha.chart_symm_lam hd (hp k) h

theorem chartTo_psi (hd : 0 < d) {p : ℕ → Space d} (hp : ∀ k, p k ≠ 0) (hlim : Tendsto (fun k => ‖p k‖) atTop atTop) : ChartTo fun k => Cha.psi (p k) :=
  (confTo_chart hd hp hlim).chartTo (confTo_chart_symm hd hp hlim)

end AllChargeCovariance.Clo
