import ChargeContinuity.R3Det
import ChargeContinuity.SkelD
import ChargeContinuity.D4All
import ChargeContinuity.P4

/-!
# Separated subsets

`main : 2 ≤ d → StD4 d → StR3 d`; `closed : 2 ≤ d → StR3 d` (with `D4.closed`). Only part (a) of `StD4` is used, with `K' = 8`, `u = 1/10`, `r₁ = 3ρ_n`, `r₂ = 1/10`.

A site has at most `2U₀(30ρ_n)^σ/(a₀u)` other sites within `2ρ_n` (`card_near`, `StD4`(a)) and at most `6A₀/a₀` sites which are visited between two visits to it (`card_order`). Both numbers are small against `|𝒩| ≥ c₁/((1+n)²u)`, even after multiplication by `2k²` (`numbers`); `half_good` does the rest.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory PositiveQMetric NonposCharge.Proofs StrongConfluence
open NonposCharge (Setup)
open StrongConfluence.Tkt (Reg)
open ChargeContinuity.Skel
open scoped ENNReal

namespace ChargeContinuity.R3
variable {d : ℕ}

theorem rad_le_rho {A : ℝ} (hA : 2 ≤ A) {n i : ℕ} (h : n ≤ i) : Skel.rad A i ≤ Skel.rho A n :=
  zpow_le_zpow_right₀ (by linarith) (by have : n / 2 ≤ i := (Nat.div_le_self n 2).trans h
                                        omega)

theorem rho_le {A : ℝ} (hA : 2 ≤ A) (n : ℕ) : Skel.rho A n ≤ 2 * (2 : ℝ) ^ (-(1 / 2 * n : ℝ)) := by
  have h1 : Skel.rho A n ≤ (2 : ℝ) ^ (-((n / 2 : ℕ) : ℤ)) := by
    unfold Skel.rho Skel.rad
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hA _)
  refine h1.trans ?_
  have h2 : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : n ≤ 2 * (n / 2) + 1)
  rw [← Real.rpow_intCast]
  calc (2 : ℝ) ^ (((-((n / 2 : ℕ) : ℤ) : ℤ) : ℝ)) ≤ (2 : ℝ) ^ (1 + -(1 / 2 * n : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [Int.cast_neg, Int.cast_natCast]; linarith)
    _ = _ := by rw [Real.rpow_add (by norm_num), Real.rpow_one]

/-- **The numbers.** `x = 30ρ_n`, `m` the bound for the bad partners -/
theorem numbers {U₀ A₀ a₀ c₁ σ θ' u x : ℝ} {k n : ℕ} {N : ℝ} (hU : 0 ≤ U₀) (hA₀ : 0 < A₀) (ha₀ : 0 < a₀) (hc₁ : 0 < c₁) (hσ : 0 < σ) (hk : 1 ≤ k) (hu : 0 < u) (hu' : u ≤ (2 : ℝ) ^ (-(θ' * n))) (hx : 0 ≤ x) (hx' : x ≤ 60 * (2 : ℝ) ^ (-(1 / 2 * n : ℝ)))
    (h1 : 8 * U₀ * 60 ^ σ / (a₀ * c₁) * (k : ℝ) ^ 2 * (1 + n) ^ 2 * (2 : ℝ) ^ (-(σ / 2 * n)) ≤ 1) (h2 : 2 * (12 * A₀ / a₀ + 2) / c₁ * (k : ℝ) ^ 2 * (1 + n) ^ 2 * (2 : ℝ) ^ (-(θ' * n)) ≤ 1)
    (hN : c₁ / (1 + n) ^ 2 ≤ N * u) : 2 * (k : ℝ) ≤ N ∧ 2 * (k : ℝ) ^ 2 * (x ^ σ * (2 * U₀) / (a₀ * u) + 6 * A₀ / a₀) ≤ N - 1 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk2 : (k : ℝ) ≤ k ^ 2 := le_self_pow₀ hk1 (by norm_num)
  have hn : (0 : ℝ) < (1 + n) ^ 2 := by positivity
  have h3 : x ^ σ ≤ 60 ^ σ * (2 : ℝ) ^ (-(σ / 2 * n)) := by
    refine (Real.rpow_le_rpow hx hx' hσ.le).trans_eq ?_
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by norm_num)]; congr 2; ring
  -- the near sites
  have e1 : 8 * U₀ * x ^ σ * (k : ℝ) ^ 2 * (1 + n) ^ 2 ≤ a₀ * c₁ := by
    have h4 : 8 * U₀ * 60 ^ σ / (a₀ * c₁) * (k : ℝ) ^ 2 * (1 + n) ^ 2 * (2 : ℝ) ^ (-(σ / 2 * n)) = 8 * U₀ * (60 ^ σ * (2 : ℝ) ^ (-(σ / 2 * n))) * k ^ 2 * (1 + n) ^ 2 / (a₀ * c₁) := by ring
    rw [h4, div_le_one (by positivity)] at h1
    exact le_trans (by gcongr) h1
  have e2 : 2 * (12 * A₀ / a₀ + 2) * (k : ℝ) ^ 2 * (1 + n) ^ 2 * u ≤ c₁ := by
    have h4 : 2 * (12 * A₀ / a₀ + 2) / c₁ * (k : ℝ) ^ 2 * (1 + n) ^ 2 * (2 : ℝ) ^ (-(θ' * n)) = 2 * (12 * A₀ / a₀ + 2) * k ^ 2 * (1 + n) ^ 2 * (2 : ℝ) ^ (-(θ' * n)) / c₁ := by ring
    rw [h4, div_le_one hc₁] at h2
    exact le_trans (by gcongr) h2
  rw [div_le_iff₀ hn] at hN
  have f1 : 2 * (k : ℝ) ^ 2 * (x ^ σ * (2 * U₀) / (a₀ * u)) ≤ N / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    refine le_of_mul_le_mul_right ?_ hn
    nlinarith [mul_le_mul_of_nonneg_left hN ha₀.le]
  have f2 : (12 * A₀ / a₀ + 2) * (k : ℝ) ^ 2 ≤ N / 2 := by
    refine le_of_mul_le_mul_right ?_ (mul_pos hu hn)
    linarith
  have f3 : 0 ≤ 12 * A₀ / a₀ * (k : ℝ) ^ 2 := by positivity
  have f4 : 2 * (k : ℝ) ^ 2 * (6 * A₀ / a₀) = 12 * A₀ / a₀ * (k : ℝ) ^ 2 := by ring
  constructor <;> [skip; rw [mul_add, f4]] <;> linarith

open Classical in
/-- **`StR3` for one realization**, from `StD4`(a) at the radii `3ρ` and `1/10` (`h4`) -/
theorem one {M : ExtMetric (Space d)} {w₀ : Space d → ℝ} {pw σ : ℝ} (hM : Reg M) (hw : IsBdyWeight (annA d) w₀ pw (platA d)) {F : Fix} {A θ' c₁ : ℝ} (hU : 1 ≤ F.U₀) (hA₀ : 0 < F.A₀) (ha₀ : 0 < F.a₀) (hA : 2 ≤ A) (hc₁ : 0 < c₁) (hσ : 0 < σ)
    {k n : ℕ} (hk : 1 ≤ k) (hρ : Skel.rho A n ≤ 1 / 300)
    (h1 : 8 * F.U₀ * 60 ^ σ / (F.a₀ * c₁) * (k : ℝ) ^ 2 * (1 + n) ^ 2 * (2 : ℝ) ^ (-(σ / 2 * n)) ≤ 1) (h2 : 2 * (12 * F.A₀ / F.a₀ + 2) / c₁ * (k : ℝ) ^ 2 * (1 + n) ^ 2 * (2 : ℝ) ^ (-(θ' * n)) ≤ 1)
    (h4 : ∀ x ∈ Metric.closedBall (0 : Space d) 2, ∀ (γ : ℝ → Space d) (ℓ : ℝ → ℝ) (s₀ s₁ : ℝ), IsRun M (Metric.ball x (1 / 10)) (Metric.ball x (1 / 10)) 8 γ ℓ s₀ s₁ → 1 / 10 ≤ ‖γ s₀ - x‖ → 1 / 10 ≤ ‖γ s₁ - x‖ →
      rspan γ ℓ s₀ s₁ (Metric.closedBall x (3 * Skel.rho A n)) ≤ (3 * Skel.rho A n / (1 / 10)) ^ σ * rspan γ ℓ s₀ s₁ (Metric.closedBall x (1 / 10)))
    {P : ℝ → Space d} {u₁ u₂ : ℝ} (hP : IsMin M w₀ (annA d) P u₁ u₂) (hc : Collars (P u₁) (P u₂)) (hL : wlen M w₀ P u₁ u₂ ≤ ENNReal.ofReal F.U₀) {i : ℕ} {u : ℝ} {𝒩 : Finset (Space d)} (hi : n ≤ i) (hu : 0 < u) (hu' : u ≤ (2 : ℝ) ^ (-(θ' * n)))
    (h : IsCnd M F (Skel.rad A i) u P u₁ u₂ 𝒩) (hN : c₁ / (1 + n) ^ 2 ≤ 𝒩.card * u) :
    2 * k ≤ 𝒩.card ∧ 𝒩.card.choose k ≤ 2 * ((𝒩.powersetCard k).filter fun 𝒮 => Legal (Skel.rho A n) (Skel.rad A i) P u₁ u₂ 𝒮).card := by
  have hr : 0 < Skel.rad A i := Skel.rad_pos (by linarith) i
  have hrρ : Skel.rad A i ≤ Skel.rho A n := rad_le_rho hA hi
  have hρ0 : 0 < Skel.rho A n := hr.trans_le hrρ
  have hU0 : 0 ≤ F.U₀ := by linarith
  have hau : 0 < F.a₀ * u := by positivity
  obtain ⟨hN1, hN2⟩ := numbers hU0 hA₀ ha₀ hc₁ hσ hk hu hu' (x := 30 * Skel.rho A n) (by positivity) (by linarith [rho_le hA n]) h1 h2 hN
  have hN3 : 2 * k ≤ 𝒩.card := by exact_mod_cast hN1
  refine ⟨hN3, half_good (fun _ => legal_iff) (fun z hz => ?_) (by omega) hN2⟩
  obtain ⟨α, β, hArc⟩ := exists_arms hM hP.toIsPath hc hr (by linarith) h
  have c1 := card_order hP.toIsPath hr hA₀ hu h hArc hz
  obtain ⟨ℓ, hrun, hℓ⟩ := run_at hM hw hP hU0 hL (h.shell z hz)
  have hz2 : z ∈ Metric.closedBall (0 : Space d) 2 := by rw [mem_closedBall_zero_iff]; linarith [(h.shell z hz).2]
  obtain ⟨e1, e2⟩ := ends_far hc (h.shell z hz)
  have c2 := (card_near hr hrρ (by linarith) h hArc hrun).trans (h4 z hz2 P ℓ u₁ u₂ hrun e1 e2)
  have c3 : (3 * Skel.rho A n / (1 / 10)) ^ σ * rspan P ℓ u₁ u₂ (Metric.closedBall z (1 / 10)) ≤ (30 * Skel.rho A n) ^ σ * (2 * F.U₀) := by
    rw [show 3 * Skel.rho A n / (1 / 10) = 30 * Skel.rho A n by ring]
    exact mul_le_mul_of_nonneg_left ((rspan_le hrun.le hrun.mono _).trans hℓ) (by positivity)
  have c4 : ((𝒩.filter fun z' => z ≠ z' ∧ (‖z - z'‖ < 2 * Skel.rho A n ∨ Mixed (Skel.rad A i) P u₁ u₂ z z')).card : ℝ) ≤
      ((𝒩.filter fun z' => z ≠ z' ∧ ‖z - z'‖ < 2 * Skel.rho A n).card : ℝ) + (𝒩.filter fun z' => z ≠ z' ∧ Mixed (Skel.rad A i) P u₁ u₂ z z').card := by
    rw [← Nat.cast_add, Nat.cast_le]
    refine (Finset.card_le_card fun z' hz' => ?_).trans (Finset.card_union_le _ _)
    obtain ⟨g1, g2, g3⟩ := Finset.mem_filter.1 hz'
    exact Finset.mem_union.2 (g3.imp (fun g => Finset.mem_filter.2 ⟨g1, g2, g⟩) fun g => Finset.mem_filter.2 ⟨g1, g2, g⟩)
  have c5 : ((𝒩.filter fun z' => z ≠ z' ∧ Mixed (rad A i) P u₁ u₂ z z').card : ℝ) ≤ 6 * F.A₀ / F.a₀ := by
    rw [le_div_iff₀ ha₀]
    exact le_of_mul_le_mul_right (by linarith) hu
  have c6 := c4.trans (add_le_add ((le_div_iff₀ hau).2 (c2.trans c3)) c5)
  convert c6
  rfl

/-- **`StR3`.** Uses: `StD4 d`, only part (a). -/
theorem main [NeZero d] (hd : 2 ≤ d) (hD4 : StD4 d) : StR3 d := by
  intro K
  obtain ⟨p₀, p₁, hp₀, hp₁, h⟩ := hD4 K
  refine ⟨p₀, p₁, hp₀, hp₁, fun χ a b => ⟨0, fun D β θ R hW _ _ _ η _ _ φ => ⟨0, fun w₀ pw _ hw => ?_⟩⟩⟩
  obtain ⟨c', hc', -, h⟩ := h χ D a b β θ R hW
  obtain ⟨C, c, _, hC, hc, -, h⟩ := h (.pin (pinA d)) φ 2 two_pos
  intro F A θ' c₁ p hU hA₀ ha₀ hA hθ' hc₁ hp
  set σ := c' / 8 with hσ
  have hσ0 : 0 < σ := by positivity
  set N : ℝ := 1 + C / (c * p) with hN
  have hN1 : 1 ≤ N := by
    have : 0 < C / (c * p) := by positivity
    linarith
  have hNp : C * Real.exp (-(c * N)) ≤ p := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have h1 : C / p ≤ c * N := by rw [hN, mul_add, show c * (C / (c * p)) = C / p by field_simp]; linarith
    have h2 := (h1.trans (by linarith : c * N ≤ c * N + 1)).trans (Real.add_one_le_exp (c * N))
    rwa [div_le_iff₀ hp, mul_comm] at h2
  set δ : ℝ := min (1 / 300) (Real.exp (-(C * N)) / 3) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨Φ₁, hΦ₁, h1⟩ := exists_inT (H := 8 * F.U₀ * 60 ^ σ / (F.a₀ * c₁)) (κ := σ / 2) (by have : 0 ≤ F.U₀ := by linarith
                                                                                             positivity) (by positivity)
  obtain ⟨Φ₂, hΦ₂, h2⟩ := exists_inT (H := 2 * (12 * F.A₀ / F.a₀ + 2) / c₁) (κ := θ') (by positivity) hθ'
  refine ⟨fun x => Φ₁ x + Φ₂ x + (1 + 8 / δ), (hΦ₁.add hΦ₂).add (A1.InT.const (by have : 0 < 8 / δ := by positivity
                                                                                  linarith)), fun k n hk hn t ht {Ω _ μ} S => ?_⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have g1 := hΦ₁.one_le _ hk1
  have g2 := hΦ₂.one_le _ hk1
  have g3 : 0 < 8 / δ := by positivity
  have hn' : Φ₁ k + Φ₂ k + (1 + 8 / δ) ≤ n := hn
  have h1 := h1 k n hk (by linarith)
  have h2 := h2 k n hk (by linarith)
  have hρδ : Skel.rho A n ≤ δ := by
    refine (rho_le hA n).trans ?_
    have h5 := SkelR.Num.small (H := 2 / δ) (c := 1 / 2) (n := n) (by norm_num) (by rw [show 2 * (2 / δ) / (1 / 2) = 8 / δ by ring]; linarith)
    rwa [div_mul_eq_mul_div, div_le_one hδ0] at h5
  have hρ1 : Skel.rho A n ≤ 1 / 300 := hρδ.trans (min_le_left _ _)
  have hρ2 : 3 * Skel.rho A n ≤ Real.exp (-(C * N)) := by linarith [hρδ.trans (min_le_right _ _)]
  have hρ0 : 0 < Skel.rho A n := Skel.rad_pos (by linarith) _
  have hρ3 : (3 * Skel.rho A n) ^ (7 / 8 : ℝ) ≤ 1 / 10 := by
    calc (3 * Skel.rho A n) ^ (7 / 8 : ℝ) ≤ (1 / 100) ^ (7 / 8 : ℝ) := Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      _ ≤ (1 / 100) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      _ = 1 / 10 := by rw [← Real.sqrt_eq_rpow, show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have := S.isProbabilityMeasure
  refine ((h S t ht N hN1).of_ae ?_).le hNp
  filter_upwards [A7.ae_reg (hW.fam t (hW.pos_of_mem ht)) μ _ (P4.isAdmissible_nf hd S (.pin (pinA d)))] with ω hM h4
  intro P u₁ u₂ hP hc hL i u 𝒩 hi _ hu hu' hcnd hcard
  exact one hM hw hU hA₀ ha₀ hA hc₁ hσ0 hk hρ1 h1 h2 (fun x hx γ ℓ s₀ s₁ hrun e0 e1 =>
    (h4 8 (by norm_num) x hx (1 / 10) (by norm_num) (by norm_num) γ ℓ s₀ s₁ hrun e0 e1).1 (3 * Skel.rho A n) (1 / 10) (by positivity) hρ2 hρ3 le_rfl) hP hc hL hi hu hu' hcnd hcard

/-- **`StR3`**, no hypotheses but `2 ≤ d` -/
theorem closed [NeZero d] (hd : 2 ≤ d) : StR3 d := main hd (D4.closed hd)

end ChargeContinuity.R3
