import NonposCharge.Proofs.S03LowEvt
import NonposCharge.Proofs.S03Che

/-!
# Step 1 of the proof of Lemma 3.6 (`lem:lowratio`)

`a_{s+m} ≥ 2^{-δm} a_s a_m` for all large integers `m`, uniformly in the real number `s ≥ 0`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLQGMetric.DGZ
open HigherDimLFPP.Perc
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ} [NeZero d]

/-- A lower bound `T_t ≥ κ T_u` outside a small event gives `a_t ≥ κ a_u / 2`. -/
theorem a_ge_of_event {K : NoiseKernel d} {ξ : ℝ} (hξ : 0 < ξ) {C : ℝ} (hC : 0 < C) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (S : Setup K P) (t u : ℝ≥0) (hmom : ∫⁻ ω, (S.T ξ t ω / ENNReal.ofReal (S.a ξ t)) ^ (-(2 : ℝ)) ∂P ≤ ENNReal.ofReal C) {E : Set Ω}
    (hE : P E ≤ ENNReal.ofReal (1 / (4 * C))) {κ : ℝ} (hκ : 0 < κ)
    (h : ∀ᵐ ω ∂P, ω ∉ E → ENNReal.ofReal κ * S.T ξ u ω ≤ S.T ξ t ω) : κ * S.a ξ u ≤ 2 * S.a ξ t := by
  have := S.isProbabilityMeasure
  have ha := S.a_pos hξ t
  have hau := S.a_pos hξ u
  set A : Set Ω := toMeasurable P E with hA
  have hAm : MeasurableSet A := measurableSet_toMeasurable _ _
  set Y : Ω → ℝ≥0∞ := fun ω => (S.T ξ t ω / ENNReal.ofReal (S.a ξ t)) ^ (-(2 : ℝ)) with hY
  have hYm : Measurable Y := ((S.measurable_T ξ t).div_const _).pow_const _
  have hpt : ∀ᵐ ω ∂P, ENNReal.ofReal (S.a ξ t) * (S.T ξ t ω)⁻¹ ≤
      ENNReal.ofReal (S.a ξ t / κ) * (S.T ξ u ω)⁻¹ + (ENNReal.ofReal (1 / (4 * C)) * Y ω + A.indicator (fun _ => ENNReal.ofReal C) ω) := by
    filter_upwards [h] with ω hω
    by_cases hωA : ω ∈ A
    · refine le_trans ?_ le_add_self
      have hτ : 0 < (S.T ξ t ω).toReal := ENNReal.toReal_pos (S.T_pos ξ t ω).ne' (S.T_lt_top ξ t ω).ne
      have hT : S.T ξ t ω = ENNReal.ofReal (S.T ξ t ω).toReal := (ENNReal.ofReal_toReal (S.T_lt_top ξ t ω).ne).symm
      set τ := (S.T ξ t ω).toReal
      set x := S.a ξ t / τ with hx
      have hx0 : 0 < x := div_pos ha hτ
      have hX : ENNReal.ofReal (S.a ξ t) * (S.T ξ t ω)⁻¹ = ENNReal.ofReal x := by
        rw [hT, ← ENNReal.ofReal_inv_of_pos hτ, ← ENNReal.ofReal_mul ha.le, hx, div_eq_mul_inv]
      have hYx : Y ω = ENNReal.ofReal (x ^ 2) := by
        simp only [hY]
        rw [hT, ← ENNReal.ofReal_div_of_pos ha, ENNReal.ofReal_rpow_of_pos (div_pos hτ ha), Real.rpow_neg (div_pos hτ ha).le,
          ← Real.inv_rpow (div_pos hτ ha).le, inv_div, Real.rpow_two]
      rw [hX, hYx, indicator_of_mem hωA, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) hC.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : 1 / (4 * C) * x ^ 2 + C - x = (x - 2 * C) ^ 2 / (4 * C) := by field_simp; ring
      have h2 : 0 ≤ (x - 2 * C) ^ 2 / (4 * C) := by positivity
      linarith
    · refine le_trans ?_ le_self_add
      have h1 := ENNReal.inv_le_inv.2 (hω fun hE => hωA (subset_toMeasurable P E hE))
      rw [ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.2 hκ).ne') (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_inv_of_pos hκ] at h1
      refine (mul_le_mul_right h1 _).trans (le_of_eq ?_)
      rw [← mul_assoc, ← ENNReal.ofReal_mul ha.le, div_eq_mul_inv]
  have hUm : Measurable fun ω => ENNReal.ofReal (S.a ξ t / κ) * (S.T ξ u ω)⁻¹ := (S.measurable_T ξ u).inv.const_mul _
  have hint := lintegral_mono_ae hpt
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← S.ofReal_inv_a hξ t, ← ENNReal.ofReal_mul ha.le, mul_inv_cancel₀ ha.ne',
    lintegral_add_left hUm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← S.ofReal_inv_a hξ u,
    lintegral_add_left (hYm.const_mul _), lintegral_const_mul _ hYm, lintegral_indicator_const hAm, hA, measure_toMeasurable] at hint
  have h3 : ENNReal.ofReal 1 ≤ ENNReal.ofReal (S.a ξ t / κ) * ENNReal.ofReal (S.a ξ u)⁻¹ +
      (ENNReal.ofReal (1 / (4 * C)) * ENNReal.ofReal C + ENNReal.ofReal C * ENNReal.ofReal (1 / (4 * C))) := hint.trans (by gcongr)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC.le,
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  have e1 : 1 / (4 * C) * C = 1 / 4 := by field_simp
  have e2 : S.a ξ t / κ * (S.a ξ u)⁻¹ = S.a ξ t / (κ * S.a ξ u) := by field_simp
  rw [mul_comm C, e1, e2] at h3
  have h4 : 1 / 2 ≤ S.a ξ t / (κ * S.a ξ u) := by linarith
  rw [le_div_iff₀ (by positivity)] at h4
  linarith

/-- **Step 1**: `a_{s+m} ≥ 2^{-δm} a_s a_m` for `m ≥ m₁(δ)`. -/
theorem lower_claim (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (s : ℝ≥0),
      (2 : ℝ) ^ (-δ * m) * S.a ξ s * S.a ξ m ≤ S.a ξ (s + m) := by
  have hd0 : 0 < d := by omega
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.2 (by exact_mod_cast hd0)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨θ, A, hθ, hcl⟩ := cluster_event hd K hξ
  obtain ⟨C, hC, hmom⟩ := inverse_moments hd K hξ 2 two_pos
  set G : ℝ := 2 * (2 * (A : ℝ) + 1) ^ d with hG
  have hG0 : 0 < G := by positivity
  set η : ℝ := δ * Real.log 2 / (4 * ξ) with hη
  have hη0 : 0 < η := by positivity
  set q : ℝ := (2 : ℝ) ^ (-(δ / 2)) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos two_pos _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  filter_upwards [hcl (1 / (8 * C)) (by positivity),
    oscillation_event K (B := 8 * Real.sqrt d * G) (δ := η) (ε := 1 / (8 * C)) (by positivity) hη0 (by positivity),
    eventually_pow_mul_le d (24 * Real.sqrt d * G) hq0.le hq1 hθ,
    eventually_pow_mul_le d (6 * G) (r := 2⁻¹) (by norm_num) (by norm_num) one_pos, eventually_ge_atTop 1] with m hE1 hE2 hm1 hm2 hm Ω _ P S s
  have hmt : (m : ℝ≥0) ≤ s + m := le_add_self
  have has := S.a_pos hξ s
  have ham := S.a_pos hξ m
  have hr : (2 : ℝ) ^ (-(m : ℝ)) = (2 : ℝ)⁻¹ ^ m := by rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, inv_pow]
  have hr0 : 0 < (2 : ℝ) ^ (-(m : ℝ)) := Real.rpow_pos_of_pos two_pos _
  set L : ℕ := (2 * (A * m) + 1) ^ d with hL
  have hLG : (L : ℝ) + 1 ≤ G * (m : ℝ) ^ d := card_bound d A hm
  set κ : ℝ := θ * S.a ξ s * Real.exp (-2 * ξ * (η * m)) / (12 * Real.sqrt d * (L + 1)) with hκ
  have hκ0 : 0 < κ := by positivity
  have hE := (measure_union_le (μ := P) _ _).trans (add_le_add (hE1 S s) (hE2 S))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), show 1 / (8 * C) + 1 / (8 * C) = 1 / (4 * C) by field_simp; norm_num] at hE
  have key := a_ge_of_event hξ hC S (s + m) m (hmom S _) hE hκ0 (by
    filter_upwards [ae_band_add S (r := 0) (s := m) (t := (s + m : ℝ≥0)) m.cast_nonneg (by exact_mod_cast hmt)] with ω hadd hω
    simp only [mem_union, not_or] at hω
    obtain ⟨h1, h2⟩ := hω
    have hf : Continuous fun x => S.H 0 (m : ℝ) x ω := S.continuous_H m.cast_nonneg ω
    have hg : Continuous fun x => S.H m (s + m : ℝ≥0) x ω := S.continuous_H (by exact_mod_cast hmt) ω
    have h3 := crossing_add_ge hd0 hξ hf hg (m := m) (a := θ * S.a ξ s) (osc := η * m) (by positivity) (by positivity)
      (badComponentsSmall_of_notMem h1) (fun z hz hzg => ?_) (fun x hx y hy hxy => ?_) ?_
    · have e1 : S.T ξ (s + m) ω = crossing ξ fun x => S.H 0 m x ω + S.H m (s + m : ℝ≥0) x ω := congrArg (crossing ξ) (funext hadd)
      have e2 : S.T ξ m ω = crossing ξ fun x => S.H 0 (m : ℝ) x ω := rfl
      rw [e1, e2]
      exact h3
    · have hzb : z ∈ boxF 0 (3 * 2 ^ m) := relevant_center_mem_boxF m (hr ▸ hz)
      have h4 : ω ∉ shellBad S ξ θ m (s + m) z := fun h => hzg ⟨h, hzb⟩
      have h5 : ENNReal.ofReal (θ * (2 : ℝ) ^ (-(m : ℝ)) * S.a ξ (s + m - m)) ≤
          shellCross ξ (fun x => S.H m (s + m : ℝ≥0) x ω) m (latPt ((2 : ℝ) ^ (-(m : ℝ))) z) := not_lt.1 h4
      rw [add_tsub_cancel_right] at h5
      refine le_trans (le_of_eq ?_) h5
      congr 1
      ring
    · by_contra hno
      refine h2 ⟨x, hx, y, hy, hxy.trans ?_, not_le.1 hno⟩
      calc 8 * Real.sqrt d * ((L : ℝ) + 1) * (2 : ℝ) ^ (-(m : ℝ)) ≤ 8 * Real.sqrt d * (G * (m : ℝ) ^ d) * (2 : ℝ) ^ (-(m : ℝ)) := by gcongr
        _ = _ := by ring
    · rw [hr]
      refine lt_of_le_of_lt ?_ hm2
      calc 6 * ((L : ℝ) + 1) * (2 : ℝ)⁻¹ ^ m ≤ 6 * (G * (m : ℝ) ^ d) * (2 : ℝ)⁻¹ ^ m := by gcongr
        _ = _ := by ring)
  have hqm : Real.exp (-2 * ξ * (η * m)) = q ^ m := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, Real.rpow_def_of_pos two_pos, hη]
    congr 1
    field_simp
    ring
  have hqm2 : (2 : ℝ) ^ (-δ * m) = q ^ m * q ^ m := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
    congr 1
    ring
  have hqm0 : 0 < q ^ m := pow_pos hq0 m
  have h6 : q ^ m * (24 * Real.sqrt d * ((L : ℝ) + 1)) ≤ θ := by
    refine le_trans ?_ hm1.le
    calc q ^ m * (24 * Real.sqrt d * ((L : ℝ) + 1)) ≤ q ^ m * (24 * Real.sqrt d * (G * (m : ℝ) ^ d)) := by gcongr
      _ = _ := by ring
  have h7 : 2 * ((2 : ℝ) ^ (-δ * m) * S.a ξ s) ≤ κ := by
    rw [hκ, hqm, hqm2, le_div_iff₀ (by positivity)]
    calc 2 * (q ^ m * q ^ m * S.a ξ s) * (12 * Real.sqrt d * ((L : ℝ) + 1))
        = q ^ m * (24 * Real.sqrt d * ((L : ℝ) + 1)) * (S.a ξ s * q ^ m) := by ring
      _ ≤ θ * (S.a ξ s * q ^ m) := by gcongr
      _ = _ := by ring
  have h8 := mul_le_mul_of_nonneg_right h7 ham.le
  linarith

end NonposCharge.Proofs
