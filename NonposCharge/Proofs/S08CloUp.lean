import NonposCharge.Proofs.S08CloLow
import NonposCharge.Proofs.S08OccRes
import NonposCharge.Proofs.S08OccSca
import NonposCharge.Proofs.S08Rec

/-!
# Theorem 8.6 (`thm:closure`), part 2: the upper bound for `E g` (Step 2)

`gBar_le`: on the event of Proposition 7.6, `ḡ ≤ λεm + log(3Λ+2)`. `measurable_lev_noise`: the fields are functions of the noise. `mean_upper`: Proposition 8.5 for the event `{ḡ ≤ λεm + log(3Λ+2)}`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Clo

variable {d : ℕ}

theorem phiW_le_one (a : ℕ) {x : Space d} (hx : x ∈ cbox (0 : Space d) 3) : phiW a x ≤ 1 := by
  have h : ‖WithLp.ofLp x‖ ≤ 3 := (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => by
    have := hx i
    rwa [PiLp.zero_apply, sub_zero] at this
  exact max_le le_rfl (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith)))

/-- A shifted path as a graph, in the shifted field. -/
theorem shifted_graph {ξ : ℝ} (hξ : 0 < ξ) (a : ℕ) {f : Space d → ℝ} (hf : Continuous f) {Q : ℝ → Space d} {x y : Space d} (hQ : IsPolygonal Q x y)
    (h2 : MapsTo Q (Icc 0 1) (cbox 0 2)) {u : Space d} (hu : u ∈ cbox (0 : Space d) 1) :
    (fun x => x - u) '' (Q '' Icc 0 1) ∈ segGraphs d ∧ graphLen ξ a (fun x => f (x + u)) ((fun x => x - u) '' (Q '' Icc 0 1)) ≤ weightedLength ξ f Q := by
  obtain ⟨N, p, -, -, rfl⟩ := hQ
  obtain ⟨hF, hlen⟩ := Occ.poly_image ξ hf N p
  set A := HigherDimLFPP.polygonPath p N '' Icc 0 1 with hA
  have e : (fun x => x - u) = Occ.aff (-u) 1 := by funext v; simp [Occ.aff, sub_eq_neg_add]
  have hAc : IsConnected A := (isConnected_Icc zero_le_one).image _ (HigherDimLFPP.isPcwC1Path_polygonPath p N).continuousOn
  have h3 : (fun x => x - u) '' A ⊆ cbox 0 3 := by
    rintro _ ⟨v, hv, rfl⟩ i
    have h4 := h2.image_subset hv i
    have h5 := hu i
    simp only [PiLp.zero_apply, sub_zero, PiLp.sub_apply] at h4 h5 ⊢
    exact (abs_sub _ _).trans (by linarith)
  have hS := Occ.segU_aff (-u) 1 hF
  rw [← e] at hS
  refine ⟨⟨hAc.image _ (continuous_id.sub continuous_const).continuousOn, h3.trans fun x hx i => (hx i).trans_lt (by norm_num), hS⟩, ?_⟩
  refine (Occ.graphLen_le_eLen ξ a _ hS.isCompact.measurableSet zero_le_one fun x hx => phiW_le_one a (h3 hx)).trans ?_
  rw [ENNReal.ofReal_one, one_mul, e]
  refine (Occ.eLen_aff hξ (f := f) (M := 0) (-u) one_pos hF.isCompact.measurableSet fun v _ => ?_).trans ?_
  · simp [Occ.aff]
  · simpa using hlen

variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `F(τ_uW) ≤ (3Λ+2) 𝒞_n e^{λεm}` on the event of Proposition 7.6. -/
theorem markF_shift_le (S : Setup K P) {ξ η : ℝ} (hξ : 0 < ξ) (a : ℕ) (M : MarkData d) (hM : 0 ≤ M.lam) {ε Λ : ℝ} (hε : 0 ≤ ε) (hΛ : 0 ≤ Λ)
    (ha : S.a ξ M.n ≤ Λ * S.envC ξ η M.n) {ω : Ω} {Q : ℝ → Space d} {x y : Space d} (hQ : IsPolygonal Q x y) (h2 : MapsTo Q (Icc 0 1) (cbox 0 2))
    (hlen : weightedLength ξ (S.sharp M.n ω) Q ≤ ENNReal.ofReal (3 * S.a ξ M.n)) {u : Space d} (hu : u ∈ cbox (0 : Space d) 1)
    (hU : ∀ w : Target d M.m, w = M.w₀ ∨ w = M.w₁ →
      w.mark (alphaPar K ξ) (M.m + S.sN ξ η M.n + 10) (shiftLevels u (S.levels ω)) M.n ((fun x => x - u) '' (Q '' Icc 0 1)) ≤ ε * M.m) :
    S.markF ξ η a M (shiftLevels u (S.levels ω)) ≤ ENNReal.ofReal ((3 * Λ + 2) * S.envC ξ η M.n * Real.exp (M.lam * ε * M.m)) := by
  obtain ⟨hG, hl⟩ := shifted_graph hξ a (S.sharp M.n ω).continuous hQ h2 hu
  have hC := S.envC_pos hξ η M.n
  have he : 1 ≤ Real.exp (M.lam * ε * M.m) := Real.one_le_exp (by positivity)
  have hw : ∀ w : Target d M.m, w = M.w₀ ∨ w = M.w₁ →
      ENNReal.ofReal (S.envC ξ η M.n * Real.exp (M.lam * w.mark (alphaPar K ξ) (S.kHat ξ η M) (shiftLevels u (S.levels ω)) M.n ((fun x => x - u) '' (Q '' Icc 0 1)))) ≤
        ENNReal.ofReal (S.envC ξ η M.n * Real.exp (M.lam * ε * M.m)) := fun w h => by
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC.le)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hU w h) hM
  refine (iInf₂_le _ hG).trans ((add_le_add (add_le_add (hl.trans hlen) (hw _ (Or.inl rfl))) (hw _ (Or.inr rfl))).trans ?_)
  have ha0 := S.a_pos hξ M.n
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h5 : Λ * S.envC ξ η M.n ≤ Λ * S.envC ξ η M.n * Real.exp (M.lam * ε * M.m) := le_mul_of_one_le_right (by positivity) he
  linarith

/-- `ḡ ≤ λεm + log(3Λ+2)` on the event of Proposition 7.6. -/
theorem gBar_le (S : Setup K P) {ξ η : ℝ} (hξ : 0 < ξ) (a : ℕ) {M : MarkData d} (hM : M.Valid) {ε Λ : ℝ} (hε : 0 ≤ ε) (hΛ : 0 ≤ Λ)
    (ha : S.a ξ M.n ≤ Λ * S.envC ξ η M.n) {ω : Ω} {Q : ℝ → Space d} {x y : Space d} (hQ : IsPolygonal Q x y) (h2 : MapsTo Q (Icc 0 1) (cbox 0 2))
    (hlen : weightedLength ξ (S.sharp M.n ω) Q ≤ ENNReal.ofReal (3 * S.a ξ M.n))
    (hU : ∀ w : Target d M.m, w = M.w₀ ∨ w = M.w₁ → ∀ u ∈ cbox (0 : Space d) ((2 : ℝ) ^ (-(M.m : ℝ)) / 16),
      w.mark (alphaPar K ξ) (M.m + S.sN ξ η M.n + 10) (shiftLevels u (S.levels ω)) M.n ((fun x => x - u) '' (Q '' Icc 0 1)) ≤ ε * M.m) :
    S.gBar ξ η a M (S.levels ω) ≤ M.lam * ε * M.m + Real.log (3 * Λ + 2) := by
  have hl : 0 ≤ M.lam := zero_le_one.trans hM.one_le
  have hC := S.envC_pos hξ η M.n
  have hr : (2 : ℝ) ^ (-(M.m : ℝ)) / 16 ≤ 1 := by
    have : (2 : ℝ) ^ (-(M.m : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.2 M.m.cast_nonneg)
    linarith
  have h1 : MeasurableSet (cbox (0 : Space d) ((2 : ℝ) ^ (-(M.m : ℝ)) / 16)) := (HigherDimLFPP.DGZ.isClosed_cbox _ _).measurableSet
  have h3 : ∀ᵐ u ∂(Mean.uni d M.m), S.gCap ξ η a M (shiftLevels u (S.levels ω)) ≤ M.lam * ε * M.m + Real.log (3 * Λ + 2) := by
    refine Measure.ae_smul_measure ?_ _
    filter_upwards [ae_restrict_mem h1] with u hu
    have h4 := markF_shift_le S hξ a M hl hε hΛ ha hQ h2 hlen (Con.cbox_le hr hu) fun w hw => hU w hw u hu
    refine (min_le_left _ _).trans ?_
    have h5 : 0 < (S.markF ξ η a M (shiftLevels u (S.levels ω))).toReal :=
      ENNReal.toReal_pos ((ENNReal.ofReal_pos.2 (mul_pos two_pos hC)).trans_le (le_markF S hξ η a M hl _)).ne' (markF_lt_top S ξ η a M _).ne
    have h6 := ENNReal.toReal_le_of_le_ofReal (by positivity) h4
    have h7 : (S.markF ξ η a M (shiftLevels u (S.levels ω))).toReal / S.envC ξ η M.n ≤ (3 * Λ + 2) * Real.exp (M.lam * ε * M.m) := by
      rw [div_le_iff₀ hC]; linarith
    refine (Real.log_le_log (div_pos h5 hC) h7).trans (le_of_eq ?_)
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, add_comm]
  have h0 : ∀ u, 0 ≤ S.gCap ξ η a M (shiftLevels u (S.levels ω)) := fun u => by
    have := Mean.gC_nonneg (S := S) (η := η) (a := a) hξ hM (Mean.sh u (Mean.lev S ω))
    rwa [Mean.gC, Mean.co_sh, Mean.co_lev] at this
  refine (integral_mono_of_nonneg (ae_of_all _ h0) (integrable_const _) h3).trans (le_of_eq ?_)
  simp

omit [NeZero d] [MeasurableSpace Ω] in
theorem meas_fld {T : Type*} [MeasurableSpace T] {F : T → Mean.Fld d} (h : ∀ (j : ℕ) (x : Space d), Measurable fun t => F t j x) : Measurable F :=
  measurable_pi_iff.2 fun j => ContinuousMap.measurable_iff_eval.2 (h j)

/-- The fields are functions of the noise. -/
theorem measurable_lev_noise (S : Setup K P) : Measurable[noiseBlockSigma P S.W univ] (Mean.lev S) := by
  refine @meas_fld d Ω (noiseBlockSigma P S.W univ) _ fun j x => ?_
  have h : (fun ω => Mean.lev S ω j x) = S.H 0 j x := funext fun ω => S.bandC_apply j.cast_nonneg ω x
  rw [h]
  exact measurable_noiseBlockSigma (S.measurable_H j.cast_nonneg x) (ae_of_all _ fun p hp => absurd (mem_univ p) hp) ((S.band_le j.cast_nonneg).ae_eq x)

theorem measurable_gB (S : Setup K P) {ξ η : ℝ} (hξ : 0 < ξ) (a : ℕ) {M : MarkData d} (hM : M.Valid) : Measurable (Mean.gB S ξ η a M) := by
  have h : Measurable fun p : Space d × Mean.Fld d => Mean.gC S ξ η a M (Mean.sh p.1 p.2) := (Mean.measurable_gC hξ hM).comp Mean.measurable_shp
  exact h.stronglyMeasurable.integral_prod_left'.measurable

/-- **Step 2.** -/
theorem mean_upper (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {Cpp : ℝ} (hCpp : IsFloorConst K Cpp) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ ηε : ℝ, 0 < ηε ∧ ∀ η ∈ Ioc (0 : ℝ) (1 / 200), η ≤ ηε → ∀ Λ : ℝ, 0 ≤ Λ → ∃ m₂ : ℕ,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (m n : ℕ) (lam : ℝ), m₂ ≤ m → 2 * m ≤ n → S.a ξ n ≤ Λ * S.envC ξ η n →
        (m : ℝ) ≤ S.sN ξ η n → 1 ≤ lam → lam ≤ S.sN ξ η n → ∃ w₀ w₁ : Target d m, (⟨n, m, lam, w₀, w₁⟩ : MarkData d).Valid ∧
          ∫ ω, S.gCap ξ η (expA ξ Cpp) ⟨n, m, lam, w₀, w₁⟩ (S.levels ω) ∂P ≤ lam * ε * m + Real.log (3 * Λ + 2) +
            C * lam * √(1 + (2 * (d : ℝ) + 1) * m) + C * √((S.sN ξ η n + 1) * (2 : ℝ) ^ ((2 * (d : ℝ) + 1) * m)) := by
  obtain ⟨C, hC, hmean⟩ := low_event_mean hd K hξ hq hCpp
  refine ⟨C, hC, fun ε hε => ?_⟩
  obtain ⟨ηε, hηε, hcheap⟩ := cheap_marked_graphs hd K hξ hq ε hε
  refine ⟨ηε, hηε, fun η hη hηη Λ hΛ => ?_⟩
  obtain ⟨m₂, hm₂⟩ := hcheap η hη hηη Λ
  refine ⟨max m₂ (mStar d), fun {Ω _ P} S m n lam hm hmn ha hms hl1 hls => ?_⟩
  obtain ⟨w₀, w₁, hw, hP⟩ := hm₂ S m n ((le_max_left _ _).trans hm) hmn ha
  set c₁ : ℝ := 2 * (d : ℝ) + 1 with hc₁
  set a := expA ξ Cpp
  refine ⟨w₀, w₁, ⟨(le_max_right _ _).trans hm, by change m ≤ n; omega, hl1, hw⟩, ?_⟩
  set M : MarkData d := ⟨n, m, lam, w₀, w₁⟩ with hMd
  have hM : M.Valid := ⟨(le_max_right _ _).trans hm, by change m ≤ n; omega, hl1, hw⟩
  have := S.isProbabilityMeasure
  have hl0 : 0 ≤ lam := by linarith
  set b : ℝ := lam * ε * m + Real.log (3 * Λ + 2) with hb
  have hb0 : 0 ≤ b := add_nonneg (by have := hε.1; positivity) (Real.log_nonneg (by linarith))
  set E : Set Ω := {ω | S.gBar ξ η a M (S.levels ω) ≤ b} with hE
  have e2 : ∀ ω, Mean.gB S ξ η a M (Mean.lev S ω) = S.gBar ξ η a M (S.levels ω) := fun ω => by rw [Mean.gB, Mean.co_lev]
  have hEn : MeasurableSet[noiseBlockSigma P S.W univ] E := by
    have h1 : E = Mean.lev S ⁻¹' {f | Mean.gB S ξ η a M f ≤ b} := by ext ω; simp only [hE, mem_ofPred_eq, mem_preimage, e2]
    rw [h1]
    exact measurable_lev_noise S (measurableSet_le (measurable_gB S hξ a hM) measurable_const)
  have hEm : MeasurableSet E := hEn.1
  have hPE : ENNReal.ofReal ((2 : ℝ) ^ (-(c₁ * m))) ≤ P E := hP.trans (measure_mono fun ω => by
    rintro ⟨Q, x, y, hQ, h2, hlen, hU⟩
    exact gBar_le S hξ a hM hε.1.le hΛ ha hQ h2 hlen hU)
  set π := (P E).toReal with hπ
  have hπl : (2 : ℝ) ^ (-(c₁ * m)) ≤ π := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 hPE
  have hT : 0 < (2 : ℝ) ^ (-(c₁ * m)) := Real.rpow_pos_of_pos two_pos _
  have hπ0 : 0 < π := hT.trans_le hπl
  have hinv : π⁻¹ ≤ (2 : ℝ) ^ (c₁ * m) := by
    rw [inv_le_comm₀ hπ0 (Real.rpow_pos_of_pos two_pos _), ← Real.rpow_neg zero_le_two]; exact hπl
  have h := hmean η hη S M hM hms hls E hEn ((ENNReal.ofReal_pos.2 hT).trans_le hPE)
  refine h.trans (add_le_add (add_le_add ?_ ?_) ?_)
  · have h1 : ∫ ω in E, S.gBar ξ η a M (S.levels ω) ∂P ≤ b * π := by
      have h0 : ∀ ω, 0 ≤ S.gBar ξ η a M (S.levels ω) := fun ω => by
        rw [← e2, Mean.gB_eq]; exact integral_nonneg fun u => Mean.gC_nonneg hξ hM _
      refine (integral_mono_of_nonneg (ae_of_all _ h0) (integrable_const b) ((ae_restrict_iff' hEm).2 (ae_of_all _ fun ω hω => hω))).trans (le_of_eq ?_)
      rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
    rw [inv_mul_le_iff₀ hπ0, mul_comm π]
    exact h1
  · refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by change 0 ≤ C * lam; positivity)
    rw [div_eq_mul_inv, Real.log_mul (Real.exp_pos 1).ne' (inv_pos.2 hπ0).ne', Real.log_exp]
    have h1 := Real.log_le_log (inv_pos.2 hπ0) hinv
    rw [Real.log_rpow two_pos] at h1
    have h2 : c₁ * m * Real.log 2 ≤ c₁ * m * 1 := mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) (by positivity)
    linarith
  · refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hC.le
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hinv (by linarith [S.one_le_sN ξ η n])

end NonposCharge.Proofs.Clo
