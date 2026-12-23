import NonposCharge.Proofs.S07GapSeq
import NonposCharge.Proofs.S07GapMom

/-!
# Lemma 7.8 (`lem:nogap`): no exponential gap
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

namespace S07Gap

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem envR_eq (S : Setup K P) (ξ η : ℝ) (n : ℕ) : S.envR ξ η n = 1 ∨ ∃ j ≤ n, S.envR ξ η n = (S.A ξ j).toReal / S.envC ξ η j := by
  obtain ⟨j, hj, h⟩ := Finset.exists_mem_eq_sup' (Finset.nonempty_range_add_one (n := n)) fun j : ℕ => (S.A ξ j).toReal / S.envC ξ η j
  rcases max_choice (1 : ℝ) ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun j : ℕ => (S.A ξ j).toReal / S.envC ξ η j) with h1 | h1
  · exact Or.inl h1
  · exact Or.inr ⟨j, Nat.le_of_lt_succ (Finset.mem_range.1 hj), h1.trans h⟩

/-- A lower bound for a `p`-norm gives a lower bound for the normalized `p`-th moment. -/
theorem le_moment {p c A B D : ℝ} (hp : 0 < p) (hc : 0 ≤ c) (hA : 0 ≤ A) (hB : 0 < B) (hD : 0 ≤ D) {X : Ω → ℝ≥0∞}
    (h : ENNReal.ofReal c * ENNReal.ofReal A ≤ momNorm P p X) (h' : ∫⁻ ω, (X ω / ENNReal.ofReal B) ^ p ∂P ≤ ENNReal.ofReal D) :
    (c * (A / B)) ^ p ≤ D := by
  have hBp : ENNReal.ofReal B ^ p ≠ 0 := by rw [ENNReal.ofReal_rpow_of_pos hB]; exact (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hB _)).ne'
  have h1 : (ENNReal.ofReal c * ENNReal.ofReal A) ^ p ≤ ∫⁻ ω, X ω ^ p ∂P := by
    refine (ENNReal.rpow_le_rpow h hp.le).trans_eq ?_
    rw [momNorm, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one]
  have h2 : ∫⁻ ω, (X ω / ENNReal.ofReal B) ^ p ∂P = (∫⁻ ω, X ω ^ p ∂P) / ENNReal.ofReal B ^ p := by
    simp only [div_eq_mul_inv, ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.inv_rpow]
    exact lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hBp)
  rw [h2] at h'
  have h3 := (ENNReal.div_le_div_right h1 (ENNReal.ofReal B ^ p)).trans h'
  rw [← ENNReal.div_rpow_of_nonneg _ _ hp.le, ← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_div_of_pos hB, ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le,
    mul_div_assoc] at h3
  exact (ENNReal.ofReal_le_ofReal_iff hD).1 h3

/-- For every `g > 0` there is `η` such that `A_N ≥ 2^{gN} 𝒞_N` holds for finitely many `N` only. -/
theorem not_gap (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (S : Setup K P) {g : ℝ} (hg : 0 < g) :
    ∃ η ∈ Ioc (0 : ℝ) (1 / 200), ¬ ∃ᶠ N : ℕ in atTop, (2 : ℝ) ^ (g * N) ≤ (S.A ξ N).toReal / S.envC ξ η N := by
  obtain ⟨η, hη, c, C, j₀, hc, hC, hdec⟩ := exists_moment_decay hd K hξ hq hg
  obtain ⟨hAadd, ⟨c₀, hc₀, hAlow⟩, -, cA, hcA, hAcomp⟩ := inserted_distance_comparison.{_, _, 0, _} hd K hξ hq
  obtain ⟨K₀, -, henv⟩ := envelope_properties hd K hξ hq
  have hE := henv η hη S
  have hp := pPar_pos hξ
  have hχ : 1 ≤ chi K ξ := by
    have : ξ * charge K ξ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hξ.le hq
    simp only [chi]; linarith
  have hApos : ∀ n : ℕ, 0 < (S.A ξ n).toReal := fun n =>
    ENNReal.toReal_pos ((ENNReal.ofReal_pos.2 (mul_pos hc₀ (S.a_pos hξ _))).trans_le (hAlow S n)).ne' (hAadd S n 0).1.ne
  refine ⟨η, hη, fun hgap => ?_⟩
  have hfreq := exists_contact (κ := ξ ^ 2 / 2) (δ := c / (2 * pPar ξ)) hη.1 (by linarith [hη.2] : η ≤ chi K ξ) (by positivity) hg
    (fun n : ℕ => S.a_pos hξ n) (fun n => S.envC_pos hξ η n) (fun n => S.one_le_envR ξ η n) (fun n j h => div_le_envR S ξ η h) (fun m n h => envR_mono S ξ η h)
    (envR_eq S ξ η) (fun n => by
      obtain ⟨j, hj, h⟩ := exists_envC_eq S ξ η n
      exact ⟨j, hj, h, hE.2.2.2 n j hj h.symm⟩)
    (tendsto_log_a_nat hd K hξ S) hE.1.2.2 (fun j k => by
      have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hAadd S j 0).1.ne) (hAadd S j k).2
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_pos_of_pos two_pos _).le, NNReal.coe_natCast] at h
      rw [Nat.cast_add, show ξ ^ 2 / 2 * (k : ℝ) = ξ ^ 2 * k / 2 by ring]
      exact h) hgap (by positivity)
  -- a large contact index
  have hlim : Tendsto (fun j : ℕ => cA ^ pPar ξ * Real.exp (c / 2 * j)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))).const_mul_atTop (Real.rpow_pos_of_pos hcA _)
  obtain ⟨j, ⟨hCa, hR, hAj⟩, hj0, hbig⟩ := (hfreq.and_eventually ((eventually_ge_atTop j₀).and (hlim.eventually_gt_atTop C))).exists
  obtain ⟨z₀, hz₀, z₁, hz₁, h1, h2, hint⟩ := hdec S j hj0 hCa hR
  have hB := S.envB_pos hξ η j
  have hlow := hAcomp S j z₀ z₁ hz₀ hz₁ h1 h2
  rw [← ENNReal.ofReal_toReal (hAadd S j 0).1.ne] at hlow
  have h3 := le_moment hp hcA.le (hApos j).le hB (by positivity) hlow hint
  have h4 : (2 : ℝ) ^ (-(c / (2 * pPar ξ)) * j) ≤ (S.A ξ j).toReal / S.envB ξ η j := (le_div_iff₀ hB).2 hAj
  have h5 : cA ^ pPar ξ * Real.exp (-(c / 2) * j) ≤ C * Real.exp (-c * j) := by
    refine le_trans ?_ h3
    rw [Real.mul_rpow hcA.le (div_nonneg (hApos j).le hB.le)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hcA.le _)
    refine le_trans ?_ (Real.rpow_le_rpow (Real.rpow_pos_of_pos two_pos _).le h4 hp.le)
    rw [← Real.rpow_mul zero_le_two, Real.rpow_def_of_pos two_pos]
    refine Real.exp_le_exp.2 ?_
    have e1 : -(c / (2 * pPar ξ)) * j * pPar ξ = -(c / 2 * j) := by field_simp
    have e2 : Real.log 2 * (c / 2 * j) ≤ 1 * (c / 2 * j) := mul_le_mul_of_nonneg_right (by linarith [Real.log_two_lt_d9]) (by positivity)
    rw [e1]; linarith
  have h6 : cA ^ pPar ξ * Real.exp (c / 2 * j) ≤ C := by
    have e1 : Real.exp (c / 2 * j) = Real.exp (-(c / 2) * j) * Real.exp (c * j) := by rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (-c * j) * Real.exp (c * j) = 1 := by rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
    calc _ = cA ^ pPar ξ * Real.exp (-(c / 2) * j) * Real.exp (c * j) := by rw [e1]; ring
      _ ≤ C * Real.exp (-c * j) * Real.exp (c * j) := mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
      _ = C := by rw [mul_assoc, e2, mul_one]
  exact absurd h6 (not_le.2 hbig)

/-- `A_n = 2^{-χn+o(n)}`. -/
theorem tendsto_logb_A (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (S : Setup K P)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hAlow : ∀ n : ℕ, c₀ * S.a ξ n ≤ (S.A ξ n).toReal) :
    Tendsto (fun n : ℕ => Real.logb 2 (S.A ξ n).toReal / n) atTop (𝓝 (-chi K ξ)) := by
  have hApos : ∀ n : ℕ, 0 < (S.A ξ n).toReal := fun n => (mul_pos hc₀ (S.a_pos hξ _)).trans_le (hAlow n)
  refine tendsto_order.2 ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have hlim : Tendsto (fun n : ℕ => Real.logb 2 c₀ / n + Real.logb 2 (S.a ξ n) / n) atTop (𝓝 (0 + -chi K ξ)) :=
      (tendsto_const_div_atTop_nhds_zero_nat _).add (tendsto_log_a_nat hd K hξ S)
    rw [zero_add] at hlim
    filter_upwards [hlim.eventually_const_lt hx] with n hn
    refine hn.trans_le ?_
    rw [← add_div, ← Real.logb_mul hc₀.ne' (S.a_pos hξ _).ne']
    exact div_le_div_of_nonneg_right (Real.logb_le_logb_of_le one_lt_two (mul_pos hc₀ (S.a_pos hξ _)) (hAlow n)) n.cast_nonneg
  · set g : ℝ := (x + chi K ξ) / 2 with hgdef
    have hg : 0 < g := by rw [hgdef]; linarith
    obtain ⟨η, hη, hno⟩ := not_gap hd K hξ hq S hg
    have hlC := tendsto_logb_envC (K := K) hd hξ hη.1 S
    filter_upwards [not_frequently.1 hno, hlC.eventually_lt_const (show -chi K ξ < -chi K ξ + g by linarith), eventually_gt_atTop 0] with n h1 h2 hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hC := S.envC_pos hξ η n
    have h3 := (Real.logb_lt_iff_lt_rpow one_lt_two (div_pos (hApos n) hC)).2 (not_le.1 h1)
    rw [Real.logb_div (hApos n).ne' hC.ne'] at h3
    rw [div_lt_iff₀ hn'] at h2 ⊢
    have h4 : x * n = (-chi K ξ + g) * n + g * n := by rw [hgdef]; ring
    linarith

end S07Gap

open S07Gap

variable {d : ℕ} [NeZero d]

/-- **Lemma 7.8** (`lem:nogap`). -/
theorem no_exponential_gap (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) :
    Tendsto (fun n : ℕ => Real.logb 2 (S.A ξ n).toReal / n) atTop (𝓝 (-chi K ξ)) ∧
    ∀ η ∈ Ioc (0 : ℝ) (1 / 200), Tendsto (fun n : ℕ => Real.logb 2 (S.envR ξ η n) / n) atTop (𝓝 0) := by
  obtain ⟨hAadd, ⟨c₀, hc₀, hAlow⟩, -⟩ := inserted_distance_comparison.{_, _, 0, 0} hd K hξ hq
  have hlow : ∀ n : ℕ, c₀ * S.a ξ n ≤ (S.A ξ n).toReal := fun n => (ENNReal.ofReal_le_iff_le_toReal (hAadd S n 0).1.ne).1 (hAlow S n)
  have hA := tendsto_logb_A hd K hξ hq S hc₀ hlow
  exact ⟨hA, fun η hη => tendsto_logb_R (fun n => (mul_pos hc₀ (S.a_pos hξ _)).trans_le (hlow n)) (fun n => S.envC_pos hξ η n) (S.one_le_envR ξ η) (envR_eq S ξ η) hA
    (tendsto_logb_envC hd hξ hη.1 S)⟩

end NonposCharge.Proofs
