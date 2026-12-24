import ChargeContinuity.A6Log
import ChargeContinuity.A6Ex

/-!
# `StP7`(b), the weight in the tube about a path with clearance

`tube_weight`: if every point of a compact set `S` has clearance `≥ e^{-ηn}`, then in the closed tube of radius `e^{-τn}` about `S` the weight satisfies the hypotheses of `StP2`: `|log w| ≤ τn`, `log w` is Lipschitz with constant `e^{τn}` at distances `≤ e^{-τn}`. `η` is much smaller than `τ`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology PositiveQMetric StrongConfluence
open ChargeContinuity.Skel (IsPen IsBdyWeight)

namespace ChargeContinuity.P7
variable {d : ℕ}

theorem tube_weight {U Pl Kc : Set (Space d)} {w : Space d → ℝ} {p : ℝ} (hU : IsPen U w p Pl Kc) (hp : 0 < p) {τ : ℝ} (hτ : 0 < τ) : ∃ (η : ℝ) (n₀ : ℕ), 0 < η ∧ ∀ n : ℕ, n₀ ≤ n → ∀ S : Set (Space d), IsCompact S → (∀ z ∈ S, Real.exp (-(η * n)) ≤ Metric.infDist z Uᶜ) →
    Metric.cthickening (Real.exp (-(τ * n))) S ⊆ U ∧ (∀ x ∈ Metric.cthickening (Real.exp (-(τ * n))) S, 0 < w x ∧ |Real.log (w x)| ≤ τ * n) ∧
      ∀ x ∈ Metric.cthickening (Real.exp (-(τ * n))) S, ∀ y ∈ Metric.cthickening (Real.exp (-(τ * n))) S, ‖x - y‖ ≤ Real.exp (-(τ * n)) → |Real.log (w x) - Real.log (w y)| ≤ Real.exp (τ * n) * ‖x - y‖ := by
  obtain ⟨hUo, hUb⟩ := A6.isDom_isOpen hU.dom
  obtain ⟨Cw, hCw, hw⟩ := A6.weight_le hUo hUb hU.weight hp
  obtain ⟨Cl, hCl, hl⟩ := A6.log_weight_lip hUo hUb hU.weight hp
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge ((8 + 2 * Cw + 2 * p + 4 * Cl) / τ)
  refine ⟨τ / (8 * (p + 1)), n₀, by positivity, fun n hn S hS hclr => ?_⟩
  set η := τ / (8 * (p + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hτn : 8 + 2 * Cw + 2 * p + 4 * Cl ≤ τ * n := by
    rw [div_le_iff₀ hτ] at hn₀
    have : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hηp : 8 * (p * η) + 8 * η = τ := by rw [hη]; field_simp
  have h1 : 8 * (p * (η * n)) + 8 * (η * n) = τ * n := by rw [← hηp]; ring
  have hηn : 0 ≤ η * n := by positivity
  have hpn : 0 ≤ p * (η * n) := by positivity
  have ht := Real.exp_pos (-(η * n))
  have hsmall : Real.exp (-(τ * n)) ≤ Real.exp (-(η * n)) / 8 := by
    have h2 : (8 : ℝ) ≤ Real.exp 3 := by
      have := Real.exp_one_gt_d9
      have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h3]
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ _ := by gcongr; linarith
    rw [le_div_iff₀ (by norm_num)]
    calc Real.exp (-(τ * n)) * 8 ≤ Real.exp (-(τ * n)) * Real.exp 3 := by gcongr
      _ = Real.exp (-(τ * n) + 3) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  have hclr' : ∀ x ∈ Metric.cthickening (Real.exp (-(τ * n))) S, Real.exp (-(η * n)) / 2 ≤ A6.clr U x := fun x hx => by
    rw [hS.cthickening_eq_biUnion_closedBall (Real.exp_pos _).le] at hx
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 hx
    rw [mem_closedBall_iff_norm, norm_sub_rev] at hxz
    have h2 : Real.exp (-(η * n)) ≤ A6.clr U z := hclr z hz
    linarith [A6.clr_le_add U z x]
  have hmem : Metric.cthickening (Real.exp (-(τ * n))) S ⊆ U := fun x hx => A6.mem_of_clr_pos ((half_pos ht).trans_le (hclr' x hx))
  refine ⟨hmem, fun x hx => ?_, fun x hx y hy hxy => ?_⟩
  · have h2 := hU.weight.one_le x (hmem hx)
    refine ⟨by linarith, ?_⟩
    rw [abs_of_nonneg (Real.log_nonneg h2), Real.log_le_iff_le_exp (by linarith)]
    have h3 : A6.clr U x ^ (-p) ≤ (Real.exp (-(η * n)) / 2) ^ (-p) := Real.rpow_le_rpow_of_nonpos (by positivity) (hclr' x hx) (by linarith)
    have h4 : (Real.exp (-(η * n)) / 2) ^ (-p) ≤ Real.exp (p * (η * n) + p) := by
      have h5 : Real.exp (-(η * n + 1)) ≤ Real.exp (-(η * n)) / 2 := by
        rw [le_div_iff₀ two_pos, neg_add, Real.exp_add]
        have h6 : Real.exp (-1) * 2 ≤ 1 := by
          rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
          linarith [Real.exp_one_gt_d9]
        nlinarith
      refine (Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) h5 (by linarith)).trans_eq ?_
      rw [← Real.exp_mul]; congr 1; ring
    calc w x ≤ Cw * A6.clr U x ^ (-p) := hw x (hmem hx)
      _ ≤ Real.exp Cw * Real.exp (p * (η * n) + p) := mul_le_mul (by linarith [Real.add_one_le_exp Cw]) (h3.trans h4) (Real.rpow_nonneg (A6.clr_nonneg U x) _) (Real.exp_pos _).le
      _ = Real.exp (Cw + (p * (η * n) + p)) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  · have h2 := hclr' x hx
    refine (hl x (hmem hx) y (by linarith)).trans ?_
    have h0 : 0 < A6.clr U x := (half_pos ht).trans_le h2
    rw [div_le_iff₀ h0, mul_comm (Real.exp (τ * n)), mul_assoc, mul_comm Cl]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc Cl ≤ Real.exp (2 * Cl) / 2 := by linarith [Real.add_one_le_exp (2 * Cl)]
      _ ≤ Real.exp (τ * n + -(η * n)) / 2 := by gcongr; linarith
      _ = Real.exp (τ * n) * (Real.exp (-(η * n)) / 2) := by rw [Real.exp_add]; ring
      _ ≤ _ := by gcongr

end ChargeContinuity.P7
