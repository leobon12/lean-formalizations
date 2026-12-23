import NonposCharge.Proofs.S07Gap
import NonposCharge.Proofs.S08Mean

/-!
# Theorem 8.6 (`thm:closure`), part 1: the lower bound for `E g` at a record (Step 3)

If `F ≤ 𝒞_n e^{λτm}` had probability close to one at a record `n` with large `R_n`, then the `p`-th moment of `D(z₀,z₁)/B_n` would be small. So `E g ≥ κ λτm` with `κ > 0` independent of `η` and `m`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Clo

variable {d : ℕ} [NeZero d]

/-- The probability that `F` is large at a record. -/
theorem prob_lower (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {Cpp : ℝ} (hCpp : IsFloorConst K Cpp) :
    ∃ (κ τ : ℝ) (m₄ : ℕ), 0 < κ ∧ 0 < τ ∧ τ ≤ 1 ∧ ∀ η ∈ Ioc (0 : ℝ) (1 / 200), ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      (S : Setup K P) (M : MarkData d), M.Valid → S.IsRecord ξ η M.n → m₄ ≤ M.m →
        2 * Real.exp (M.lam * τ * M.m) ≤ (2 : ℝ) ^ (-((M.m : ℝ) / 10)) * S.envR ξ η M.n →
        ENNReal.ofReal κ < P {ω | ¬ S.markF ξ η (expA ξ Cpp) M (S.levels ω) ≤ ENNReal.ofReal (S.envC ξ η M.n * Real.exp (M.lam * τ * M.m))} := by
  have hl0 := Real.log_pos one_lt_two
  have hp := pPar_pos hξ
  set p := pPar ξ with hpd
  set τ : ℝ := min 1 (Real.log 2 / (20 * ξ)) with hτdef
  have hτ : 0 < τ := lt_min one_pos (by positivity)
  obtain ⟨c₃, C₃, m₃, hc₃, hC₃, hins⟩ := marked_to_inserted hd K hξ hq hCpp
  obtain ⟨K₀, -, henv⟩ := envelope_properties hd K hξ hq
  obtain ⟨C₄, hC₄, hmom⟩ := inserted_distance_moments hd K hξ hq K₀
  obtain ⟨-, -, -, cA, hcA, hAcomp⟩ := inserted_distance_comparison.{0, 0, 0, _} hd K hξ hq
  set v : ℝ := cA ^ p with hv
  have hv0 : 0 < v := Real.rpow_pos_of_pos hcA _
  -- the level `s`
  obtain ⟨s, hs, hsC⟩ : ∃ s : ℝ, 0 < s ∧ s ^ (-(3 * p)) * C₄ ≤ v / 4 := by
    have h1 : Tendsto (fun s : ℝ => s ^ (-(3 * p)) * C₄) atTop (𝓝 (0 * C₄)) := (tendsto_rpow_neg_atTop (by positivity)).mul_const _
    rw [zero_mul] at h1
    obtain ⟨s, h2, h3⟩ := ((h1.eventually_le_const (show 0 < v / 4 by positivity)).and (eventually_gt_atTop 0)).exists
    exact ⟨s, h3, h2⟩
  have hsp : 0 < s ^ p := Real.rpow_pos_of_pos hs _
  set κ : ℝ := v / (8 * s ^ p) with hκ
  have hκ0 : 0 < κ := by positivity
  have hsκ : s ^ p * (κ + κ) = v / 4 := by rw [hκ]; field_simp; norm_num
  -- large `m`
  have t1 : Tendsto (fun m : ℕ => C₃ * Real.exp (-c₃ * m)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => -c₃ * (m : ℝ)) atTop atBot := tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul C₃
  have t2 : Tendsto (fun m : ℕ => ((1 + C₃) * (2 : ℝ) ^ (-((m : ℝ) / 10))) ^ p) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => (2 : ℝ) ^ (-((m : ℝ) / 10))) atTop (𝓝 0) := by
      have h2 : Tendsto (fun m : ℕ => Real.log 2 * (-((m : ℝ) / 10))) atTop atBot :=
        (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num))).const_mul_atBot hl0
      refine (Real.tendsto_exp_atBot.comp h2).congr fun m => ?_
      rw [Function.comp_apply, Real.rpow_def_of_pos two_pos]
    have h3 := (h1.const_mul (1 + C₃)).rpow_const (p := p) (Or.inr hp.le)
    rwa [mul_zero, Real.zero_rpow hp.ne'] at h3
  obtain ⟨m₄, hm₄⟩ := eventually_atTop.1 ((t1.eventually_le_const hκ0).and (t2.eventually_le_const (show 0 < v / 4 by positivity)))
  refine ⟨κ, τ, max m₄ m₃, hκ0, hτ, min_le_left _ _, fun η hη {Ω _ P} S M hM hrec hm hR => ?_⟩
  obtain ⟨g1, g2⟩ := hm₄ M.m ((le_max_left _ _).trans hm)
  by_contra hcon
  rw [not_lt] at hcon
  have h7 := hins η hη S M hM ((le_max_right _ _).trans hm)
  have hB := S.envB_pos hξ η M.n
  have hC := S.envC_pos hξ η M.n
  have hRpos : 0 < S.envR ξ η M.n := one_pos.trans_le (S.one_le_envR ξ η M.n)
  have := S.isProbabilityMeasure
  have hw := hM.pair
  have h4 := hmom S _ _ (henv η hη S).2.1.1 (M.n : ℝ≥0) ⟨M.n, rfl⟩ M.w₀.center M.w₁.center (cbox 0 8)
    (Or.inr ⟨S07Gap.center_mem M.w₀, S07Gap.center_mem M.w₁, hw.1, hw.2, rfl⟩)
  rw [envProfile_nat] at h4
  set Y : ℝ := 2 * S.envC ξ η M.n * Real.exp (M.lam * τ * M.m) + C₃ * (2 : ℝ) ^ (-((M.m : ℝ) / 10)) * S.envB ξ η M.n with hY
  have hY0 : 0 ≤ Y := by positivity
  have hYle : Y / S.envB ξ η M.n ≤ (1 + C₃) * (2 : ℝ) ^ (-((M.m : ℝ) / 10)) := by
    rw [div_le_iff₀ hB, hY, Setup.envB]
    have := mul_le_mul_of_nonneg_right hR hC.le
    linarith
  have hx := S07Gap.moment_split (P := P) (s := s) hp (div_nonneg hY0 hB.le) hs (add_pos hκ0 hκ0).le hC₄.le
    (A := {ω | ¬ S.markF ξ η (expA ξ Cpp) M (S.levels ω) ≤ ENNReal.ofReal (S.envC ξ η M.n * Real.exp (M.lam * τ * M.m))} ∪ _) (fun ω hω => ?_)
    ((measure_union_le _ _).trans ((add_le_add hcon (h7.trans (ENNReal.ofReal_le_ofReal g1))).trans_eq (ENNReal.ofReal_add hκ0.le hκ0.le).symm)) h4
  · have hlow := hAcomp S M.n M.w₀.center M.w₁.center (S07Gap.center_mem _) (S07Gap.center_mem _) hw.1 hw.2
    rw [hrec.1] at hlow
    have h5 : (Y / S.envB ξ η M.n) ^ p ≤ v / 4 := (Real.rpow_le_rpow (div_nonneg hY0 hB.le) hYle hp.le).trans g2
    have h6 : (Y / S.envB ξ η M.n) ^ p + s ^ p * (κ + κ) + s ^ (-(3 * p)) * C₄ ≤ 3 / 4 * v := by rw [hsκ]; linarith
    have h8 := S07Gap.le_moment hp hcA.le hB.le hB (by positivity) hlow (hx.trans (ENNReal.ofReal_le_ofReal h6))
    rw [div_self hB.ne', mul_one] at h8
    linarith
  · rw [mem_union, not_or] at hω
    have h1 := not_not.1 hω.1
    have h2 := not_not.1 hω.2 τ ⟨hτ, le_rfl⟩ h1
    rw [ENNReal.ofReal_div_of_pos hB]
    exact ENNReal.div_le_div_right h2 _

/-- **Step 3**, `E g ≥ κ λτm`. -/
theorem mean_lower (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {Cpp : ℝ} (hCpp : IsFloorConst K Cpp) :
    ∃ (κ τ : ℝ) (m₄ : ℕ), 0 < κ ∧ 0 < τ ∧ τ ≤ 1 ∧ ∀ η ∈ Ioc (0 : ℝ) (1 / 200), ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      (S : Setup K P) (M : MarkData d), M.Valid → S.IsRecord ξ η M.n → m₄ ≤ M.m →
        2 * Real.exp (M.lam * τ * M.m) ≤ (2 : ℝ) ^ (-((M.m : ℝ) / 10)) * S.envR ξ η M.n →
        M.lam * τ * M.m ≤ Real.log 2 + S.sN ξ η M.n / 2 →
        κ * (M.lam * τ * M.m) ≤ ∫ ω, S.gCap ξ η (expA ξ Cpp) M (S.levels ω) ∂P := by
  obtain ⟨κ, τ, m₄, hκ, hτ, hτ1, h⟩ := prob_lower hd K hξ hq hCpp
  refine ⟨κ, τ, m₄, hκ, hτ, hτ1, fun η hη {Ω _ P} S M hM hrec hm hR hcap => ?_⟩
  have hprob := h η hη S M hM hrec hm hR
  have := S.isProbabilityMeasure
  have hC := S.envC_pos hξ η M.n
  have hl : 0 ≤ M.lam := zero_le_one.trans hM.one_le
  set x := M.lam * τ * M.m with hx
  have hx0 : 0 ≤ x := by positivity
  set a := expA ξ Cpp
  have e1 : ∀ ω, S.gCap ξ η a M (S.levels ω) = Mean.gC S ξ η a M (Mean.lev S ω) := fun ω => by rw [Mean.gC, Mean.co_lev]
  have h0 : ∀ ω, 0 ≤ S.gCap ξ η a M (S.levels ω) := fun ω => by rw [e1]; exact Mean.gC_nonneg hξ hM _
  have hint : Integrable (fun ω => S.gCap ξ η a M (S.levels ω)) P := by
    simp only [e1]
    exact Integrable.of_bound ((Mean.measurable_gC hξ hM).comp (Mean.measurable_lev S)).aestronglyMeasurable _ (ae_of_all _ fun ω => Mean.abs_gC_le hξ hM _)
  have hsub : {ω | ¬ S.markF ξ η a M (S.levels ω) ≤ ENNReal.ofReal (S.envC ξ η M.n * Real.exp x)} ⊆ {ω | x ≤ S.gCap ξ η a M (S.levels ω)} := by
    intro ω hω
    have h1 : ENNReal.ofReal (S.envC ξ η M.n * Real.exp x) < S.markF ξ η a M (S.levels ω) := not_le.1 hω
    have hfin := (markF_lt_top S ξ η a M (S.levels ω)).ne
    have h2 := (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hfin).1 h1
    refine le_min ?_ hcap
    rw [Real.le_log_iff_exp_le (div_pos (lt_trans (by positivity) h2) hC), le_div_iff₀ hC, mul_comm]
    exact h2.le
  have h3 : κ ≤ P.real {ω | x ≤ S.gCap ξ η a M (S.levels ω)} :=
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 (hprob.le.trans (measure_mono hsub))
  have h4 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ h0) hint x
  calc κ * x = x * κ := mul_comm _ _
    _ ≤ _ := (mul_le_mul_of_nonneg_left h3 hx0).trans h4

end NonposCharge.Proofs.Clo
