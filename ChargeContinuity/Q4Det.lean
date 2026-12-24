import ChargeContinuity.Q4Out
import ChargeContinuity.Q4Lead
import ChargeContinuity.Q4Lev

/-!
# `StQ4`, part 6: the whole statement for one realization

`V`: quality of the points of `StD2` near a contact; `Good`: quality of all points used; `R2`: "regular at `t` and `s` with data `≤ T`"; `Rx`: quality of the contacts; `Rp`: quality of the ends `p_±`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (intDist)
open ChargeContinuity.Skel
open scoped ENNReal

namespace ChargeContinuity.Q4

variable {d : ℕ} [NeZero d] {M : ExtMetric (Space d)}

theorem det (hM : Tkt.Reg M) {Rx Rp V Good R2 : Space d → Prop} {J : ℕ} {a₁ Λ c cE cT T : ℝ} {a : ℕ → ℝ} (hJ : msh J ≤ 1 / 100)
    (hpts : ∀ x, ‖x‖ = 1 → Rx x → ∀ q, ‖q‖ ≤ 2 → ‖q - x‖ ≤ 11 * msh J → ∀ ϑ, LevFn q (J + 8) ϑ → volume (badLev ϑ q (J + 8) V) ≤ ENNReal.ofReal (msh (J + 8) / 4))
    (hx : ∀ v, Rx v → Good v) (hV : ∀ v, V v → Good v) (hG : ∀ v, Good v → R2 v)
    (hjoin : ∀ p q, ‖p‖ ≤ 2 → ‖q‖ ≤ 2 → Good p → Good q → ‖p - q‖ ≤ msh (J + 6) → intDist M (Metric.ball p (5 * msh (J + 6))) p q ≤ ENNReal.ofReal c)
    (hcone : ∀ v, ‖v‖ ≤ 2 → V v → Cones M Good v J a)
    (htube : ∀ p, Rp p → ∀ σ : ℝ → Space d, (∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, ‖σ s - σ s'‖ ≤ 12 * |s - s'|) → MapsTo σ (Icc 0 1) (Metric.closedBall 0 2) → Good (σ 0) → σ 1 = p →
      intDist M (Metric.cthickening (Q3.width Λ⁻¹ Λ⁻¹ (msh J) / 16) (σ '' Icc 0 1)) (σ 0) (σ 1) ≤ ENNReal.ofReal cT)
    (hc : 0 ≤ c) (hcT : 0 ≤ cT) (ha : ∀ n, 0 ≤ a n) (has : ∀ j, Summable fun n => a (j + n)) (hcE : 1301 * c + ∑' n, a (J + n) < cE) (hT : cT + ∑' n, a (J + 5 + n) + 1 ≤ T) (hT0 : 0 < T) (hTJ : T⁻¹ ≤ msh (J + 5)) :
    ∀ x y : Space d, IsCtc Rx a₁ x y → ∃ (s₀ : ℝ) (gm gp : Space d) (αm αp : ℝ → Space d),
      1 - 10 * msh J ≤ s₀ ∧ s₀ ≤ 1 - 9 * msh J ∧ ‖gm‖ = s₀ ∧ ‖gp‖ = s₀ ∧ ‖gm - s₀ • x‖ ≤ msh J / 100 ∧ ‖gp - s₀ • y‖ ≤ msh J / 100 ∧
      ExtPath M R2 x gm s₀ (msh J) cE T αm ∧ ExtPath M R2 y gp s₀ (msh J) cE T αp ∧
      ∀ (e₁ e₂ o pm pp : Space d) (r' : ℝ), Q3.Config e₁ e₂ a₁ (msh J) s₀ x y gm gp o pm pp r' Λ⁻¹ Λ⁻¹ → Rp pm → Rp pp →
        ∃ βm βp : ℝ → Space d, LeadPath M R2 e₁ gm pm s₀ (msh J) Λ T βm ∧ LeadPath M R2 (-e₁) gp pp s₀ (msh J) Λ T βp := by
  intro x y hxy
  have hρ := msh_pos J
  have e8 : msh (J + 8) = msh J / 256 := by rw [msh_add]; norm_num [msh]; ring
  set s : ℝ := 1 - 19 / 2 * msh J with hs
  have hs0 : 9 / 10 ≤ s := by linarith
  have hsn : ∀ z : Space d, ‖z‖ = 1 → ‖s • z‖ = s ∧ ‖s • z - z‖ = 19 / 2 * msh J := fun z hz => by
    refine ⟨by rw [norm_smul, hz, mul_one, Real.norm_of_nonneg (by linarith)], ?_⟩
    have : s • z - z = -((19 / 2 * msh J) • z) := by rw [hs]; module
    rw [this, norm_neg, norm_smul, hz, mul_one, Real.norm_of_nonneg (by positivity)]
  have hbad : ∀ z : Space d, ‖z‖ = 1 → Rx z → volume (badLev (fun z => ‖z‖) (s • z) (J + 8) V) ≤ ENNReal.ofReal (msh (J + 8) / 4) := fun z hz hz' =>
    hpts z hz hz' _ (by rw [(hsn z hz).1]; linarith) (by rw [(hsn z hz).2]; linarith) _ (Or.inr ⟨rfl, by rw [(hsn z hz).1, e8]; linarith⟩)
  obtain ⟨s₀, h1, ⟨gm, m1, m2, m3⟩, gp, p1, p2, p3⟩ := levels hxy.norm_x hxy.norm_y (by linarith) (hbad x hxy.norm_x hxy.reg_x) (hbad y hxy.norm_y hxy.reg_y)
  rw [e8] at h1 m1 p1
  obtain ⟨h1a, h1b⟩ := abs_le.1 h1
  have hnear : ∀ z v : Space d, ‖z‖ = 1 → ‖v - s • z‖ ≤ msh J / 256 → ‖v - s₀ • z‖ ≤ msh J / 100 := fun z v hz hv => by
    have h2 : v - s₀ • z = (v - s • z) - (s₀ - s) • z := by module
    rw [h2]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, hz, mul_one, Real.norm_eq_abs]; linarith
  have E : ∀ z v : Space d, ‖z‖ = 1 → ‖v - s • z‖ ≤ msh J / 256 → ‖v‖ = s₀ → Ent z v s₀ (msh J) := fun z v hz hv hv' => ⟨hρ, hJ, hz, by linarith, by linarith, hv', hnear z v hz hv⟩
  have hext : ∀ z v : Space d, Ent z v s₀ (msh J) → Rx z → V v → ∃ α, ExtPath M R2 z v s₀ (msh J) cE T α := fun z v H hz hv => by
    obtain ⟨α, hα⟩ := ext_path hM H (hx z hz) (fun q hq => by
      obtain ⟨w, hw, hw'⟩ := exists_pt (hpts z H.norm_x hz q (by
        have := norm_sub_norm_le q z
        rw [H.norm_x] at this; linarith) hq _ (Or.inl ⟨0, rfl⟩))
      exact ⟨w, hw, hV w hw'⟩) hjoin (hcone v (by rw [H.norm_g]; linarith) hv) hc (fun n => ha _) (has J) hcE hT0 (hTJ.trans (msh_anti (by omega)))
    exact ⟨α, hα.imp hG⟩
  obtain ⟨αm, hαm⟩ := hext x gm (E x gm hxy.norm_x m1 m2) hxy.reg_x m3
  obtain ⟨αp, hαp⟩ := hext y gp (E y gp hxy.norm_y p1 p2) hxy.reg_y p3
  refine ⟨s₀, gm, gp, αm, αp, by linarith, by linarith, m2, p2, hnear x gm hxy.norm_x m1, hnear y gp hxy.norm_y p1, hαm, hαp, fun e₁ e₂ o pm pp r' H hpm hpp => ?_⟩
  obtain ⟨βm, hβm⟩ := lead_path hM H (hcone gm (by rw [m2]; linarith) m3) hcT (htube pm hpm) (fun n => ha _) (has (J + 5)) hT hT0 hTJ
  obtain ⟨βp, hβp⟩ := lead_path hM H.symm (hcone gp (by rw [p2]; linarith) p3) hcT (htube pp hpp) (fun n => ha _) (has (J + 5)) hT hT0 hTJ
  exact ⟨βm, βp, hβm.imp hG, hβp.imp hG⟩

end ChargeContinuity.Q4
