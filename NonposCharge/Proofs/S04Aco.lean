import NonposCharge.Proofs.S04AcoStep
import NonposCharge.Proofs.S02LipMargins
import NonposCharge.Proofs.S02PathArm
import NonposCharge.Proofs.S03InvLab
import NonposCharge.Proofs.S06InsArm

/-!
# Lemma 4.2 (`lem:Acomp`): comparison of inserted distances

(a) is `momNorm_insDist_le`. (b): an arm across `C_2 \ C_1°`, where the insertions are bounded. (c), (d): a similarity `S` with `S 0 = x`, `S(ℓ₀e₁) = y` and
ratio `2^{-c} = |x-y|/ℓ₀`, scales are removed with `le_momNorm_insDist`. In (d) the scales in `(0, min(c,t))` are removed before the similarity is used, so
no field with a scale larger than one is needed.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ
open HigherDimLFPP (e₁)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

theorem mem_cbox_of_norm_le {x w : Space d} {s : ℝ} (hw : ‖w - x‖ ≤ s) : w ∈ cbox x s := fun i => by
  have h1 : ‖(w - x) i‖ ≤ ‖w - x‖ := PiLp.norm_apply_le _ i
  rw [PiLp.sub_apply, Real.norm_eq_abs] at h1
  exact h1.trans hw

theorem norm_le_of_mem_cbox_S04Aco {x w : Space d} {s : ℝ} (hw : w ∈ cbox x s) : ‖w - x‖ ≤ Real.sqrt d * s :=
  norm_sub_le_of_forall_abs_le fun i => hw i

theorem openOrConvex_cbox (z : Space d) {r : ℝ} (hr : 0 < r) : OpenOrConvex (cbox z r) := by
  refine Or.inr ⟨HigherDimLFPP.DGZ.isClosed_cbox _ _, PositiveQMetric.convex_cbox' _ _, z,
    interior_maximal (fun y hy i => (hy i).le) (HigherDimLFPP.DGZ.isOpen_obox z _) fun i => ?_⟩
  simpa using hr

/-- Similar images of cubes. -/
theorem openOrConvex_image (x : Space d) (O : Space d ≃ₗᵢ[ℝ] Space d) {s : ℝ} (hs : 0 < s) {r : ℝ} (hr : 0 < r) :
    OpenOrConvex ((fun u => x + s • O u) '' cbox 0 r) := by
  let h : Space d ≃ₜ Space d := O.toHomeomorph.trans ((Homeomorph.smulOfNeZero s hs.ne').trans (Homeomorph.addLeft x))
  have he : (fun u => x + s • O u) = h := rfl
  rcases openOrConvex_cbox (0 : Space d) hr with h1 | ⟨h1, h2, h3⟩
  · rw [he]; exact Or.inl (h.isOpenMap _ h1)
  · refine Or.inr ⟨by rw [he]; exact h.isClosedMap _ h1, convex_sim_image O x s h2, ?_⟩
    rw [he, ← h.image_interior]; exact h3.image _

theorem norm_ellZero_smul (hd : 3 ≤ d) : ‖ellZero d • e₁ d‖ = ellZero d := by
  rw [norm_smul, HigherDimLFPP.Lower.norm_e₁ (by omega), mul_one, Real.norm_eq_abs, abs_of_nonneg (by unfold ellZero; positivity)]

theorem rZero_pos (hd : 3 ≤ d) : 0 < rZero d := by
  have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  unfold rZero; positivity

theorem ellZero_pos (hd : 3 ≤ d) : 0 < ellZero d := by
  have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  unfold ellZero; positivity

theorem zero_mem_Q (hd : 3 ≤ d) : (0 : Space d) ∈ cbox (0 : Space d) (rZero d) :=
  mem_cbox_of_norm_le (by simpa using (rZero_pos hd).le)

theorem smul_mem_Q (hd : 3 ≤ d) : ellZero d • e₁ d ∈ cbox (0 : Space d) (rZero d) := by
  refine mem_cbox_of_norm_le ?_
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  rw [sub_zero, norm_ellZero_smul hd]; unfold ellZero rZero; nlinarith

/-- The similarity `S(u) = x + 2^{-c} O u` with `S(0) = x`, `S(ℓ₀e₁) = y`. -/
theorem exists_similarity (hd : 3 ≤ d) {x y : Space d} (hxy : 0 < ‖x - y‖) :
    ∃ (c : ℝ) (O : Space d ≃ₗᵢ[ℝ] Space d), (2 : ℝ) ^ (-c) = ‖x - y‖ / ellZero d ∧
      x + (2 : ℝ) ^ (-c) • O 0 = x ∧ x + (2 : ℝ) ^ (-c) • O (ellZero d • e₁ d) = y := by
  have hl := ellZero_pos hd
  set s := ‖x - y‖ / ellZero d with hs
  have hs0 : 0 < s := div_pos hxy hl
  obtain ⟨O, hO⟩ := exists_isometry_map (v := ellZero d • e₁ d) (w := s⁻¹ • (y - x)) (by
    rw [norm_ellZero_smul hd, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hs0, norm_sub_rev, hs]; field_simp)
  have h2 : (2 : ℝ) ^ (-(-Real.logb 2 s)) = s := by
    rw [neg_neg, Real.rpow_logb two_pos (by norm_num) hs0]
  refine ⟨-Real.logb 2 s, O, h2, by simp, ?_⟩
  rw [h2, hO, smul_smul, mul_inv_cancel₀ hs0.ne', one_smul, add_sub_cancel]

/-- An insertion which is at most `M` on the shell costs at most the factor `e^{-ξM}` in the comparison with the crossing `T`. -/
theorem crossing_le_dist (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {f m : Space d → ℝ} (hf : Continuous f) {M : ℝ}
    (hm : ∀ z ∈ cbox (0 : Space d) 2 \ obox 0 1, m z ≤ M) (U : Set (Space d)) :
    ENNReal.ofReal (Real.exp (-(ξ * M))) * crossing ξ f ≤ weightedDistanceIn ξ (fun z => f z - m z) U 0 (ellZero d • e₁ d) := by
  refine le_iInf fun γ => ?_
  have hP := γ.2.1
  obtain ⟨a, ha, b, hb, hab⟩ := exists_arm hP.continuousOn (0 : Space d) one_pos one_lt_two
    ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [hP.source]; exact mem_cbox_of_norm_le (by simp)⟩
    ⟨1, ⟨zero_le_one, le_rfl⟩, fun h => by
      rw [hP.target] at h
      have h1 := h ⟨0, by omega⟩
      have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
      simp only [e₁, PiLp.smul_apply, PiLp.zero_apply, sub_zero, smul_eq_mul, ite_true, mul_one] at h1
      have h2 := (le_abs_self _).trans_lt h1
      unfold ellZero at h2; linarith⟩
  have h1 := setDistance_le_arm ξ hf hP ha.1 hb.2 hab
  calc _ ≤ ENNReal.ofReal (Real.exp (-(ξ * M))) * ∫⁻ s in Icc a b, lenDensity ξ f γ.1 s := by gcongr; exact h1
    _ = ∫⁻ s in Icc a b, ENNReal.ofReal (Real.exp (-(ξ * M))) * lenDensity ξ f γ.1 s :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ s in Icc a b, lenDensity ξ (fun z => f z - m z) γ.1 s := by
        refine setLIntegral_mono' measurableSet_Icc fun s hs => ?_
        unfold lenDensity
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _))
        have := mul_le_mul_of_nonneg_left (hm _ (hab.2.1 s hs)) hξ.le
        linarith
    _ ≤ ∫⁻ s in Icc (0 : ℝ) 1, lenDensity ξ (fun z => f z - m z) γ.1 s :=
        lintegral_mono_set (Icc_subset_Icc ha.1 hb.2)

variable [NeZero d]

section
variable {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **(a)**, the inequality. -/
theorem A_add_le (hd : 3 ≤ d) (S : Setup K P) {ξ : ℝ} (hξ : 0 < ξ) (hβ : 0 ≤ betaPar d ξ) (t u : ℝ≥0) :
    S.A ξ (t + u) ≤ ENNReal.ofReal ((2 : ℝ) ^ (ξ ^ 2 * u / 2)) * S.A ξ t := by
  have h := momNorm_insDist_le hd S hξ hβ t.coe_nonneg (le_add_of_nonneg_right u.coe_nonneg : (t : ℝ) ≤ t + u)
    (openOrConvex_cbox 0 (rZero_pos hd)) (zero_mem_Q hd) (smul_mem_Q hd)
  rw [add_sub_cancel_left] at h
  rw [A_eq_momNorm, A_eq_momNorm, NNReal.coe_add]
  exact h

theorem momNorm_self (S : Setup K P) {ξ : ℝ} (hξ : 0 < ξ) (s : ℝ) (U : Set (Space d)) (x y : Space d) :
    momNorm P (pPar ξ) (insDist S ξ s s U x y) = weightedDistanceIn ξ (fun _ => 0) U x y := by
  have := S.isProbabilityMeasure
  simp only [momNorm, insDist_self, lintegral_const, measure_univ, mul_one]
  rw [← ENNReal.rpow_mul, mul_one_div_cancel (pPar_pos hξ).ne', ENNReal.rpow_one]

/-- **(a)**, finiteness. -/
theorem A_lt_top (hd : 3 ≤ d) (S : Setup K P) {ξ : ℝ} (hξ : 0 < ξ) (hβ : 0 ≤ betaPar d ξ) (t : ℝ≥0) : S.A ξ t < ∞ := by
  have h0 : S.A ξ 0 < ∞ := by
    rw [A_eq_momNorm, NNReal.coe_zero, momNorm_self S hξ, weightedDistanceIn_eq_ofReal ξ continuous_const
      (HigherDimLFPP.PcwJoined.of_convex (PositiveQMetric.convex_cbox' _ _) (zero_mem_Q hd) (smul_mem_Q hd))]
    exact ENNReal.ofReal_lt_top
  have h := A_add_le hd S hξ hβ 0 t
  rw [zero_add] at h
  exact h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h0)

/-- `C_t(z,w)` is bounded for `|z - w| ≥ 1`. -/
theorem bandCov_far_le (S : Setup K P) {R : ℝ} (hR : IsKernelRadius K R) (t : ℝ≥0) {z w : Space d} (h : 1 ≤ ‖z - w‖) :
    S.bandCov 0 t z w ≤ Real.log (2 * R) := by
  have h1 : (2 : ℝ) ^ (-(t : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by simp)
  rw [bandCov_eq_covInt S t.coe_nonneg, neg_zero, Real.rpow_zero]
  have h2 := covInt_add K (z - w) (scale_pos (-(t : ℝ))) h1 h
  have h3 := covInt_nonneg K (z - w) one_pos h
  have h4 := covInt_below_le hR (scale_pos (-(t : ℝ))) (h1.trans h)
  linarith

end

/-- **(b)**. -/
theorem exists_le_A (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hβ : 0 ≤ betaPar d ξ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (t : ℝ≥0),
      ENNReal.ofReal (c * S.a ξ t) ≤ S.A ξ t := by
  obtain ⟨R, hR⟩ := exists_isKernelRadius K
  have hp := pPar_pos hξ
  set M := 2 * betaPar d ξ * Real.log (2 * R) with hM
  refine ⟨(1 / 2) ^ (1 / pPar ξ) * (Real.exp (-(ξ * M)) * (1 / 2)), by positivity, fun {Ω _ P} S t => ?_⟩
  have := S.isProbabilityMeasure
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hins : ∀ z ∈ cbox (0 : Space d) 2 \ obox 0 1, insertion S ξ 0 t 0 (ellZero d • e₁ d) z ≤ M := fun z hz => by
    have h1 : 1 ≤ ‖z - 0‖ := by
      by_contra hlt
      refine hz.2 fun i => ?_
      have h1 : ‖(z - 0) i‖ ≤ ‖z - 0‖ := PiLp.norm_apply_le _ i
      rw [PiLp.sub_apply, Real.norm_eq_abs] at h1
      exact h1.trans_lt (not_le.1 hlt)
    have h2 : 1 ≤ ‖z - ellZero d • e₁ d‖ := by
      have h3 : ‖(z - ellZero d • e₁ d) ⟨0, by omega⟩‖ ≤ ‖z - ellZero d • e₁ d‖ := PiLp.norm_apply_le _ _
      have h4 := hz.1 ⟨0, by omega⟩
      generalize ‖z - ellZero d • e₁ d‖ = N at h3 ⊢
      simp only [e₁, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, sub_zero, smul_eq_mul, ite_true, mul_one,
        Real.norm_eq_abs] at h3 h4
      have h5 := (abs_le.1 h4).2
      have h6 := neg_abs_le (z ⟨0, by omega⟩ - ellZero d)
      have h7 : ellZero d = 8 * d := rfl
      linarith
    have h3 := mul_le_mul_of_nonneg_left (bandCov_far_le S hR t h1) hβ
    have h4 := mul_le_mul_of_nonneg_left (bandCov_far_le S hR t h2) hβ
    unfold insertion; linarith
  let E : Set Ω := {ω | S.T ξ t ω < ENNReal.ofReal (1 / 2 * S.a ξ t)}
  have hE : MeasurableSet E := measurableSet_lt (S.measurable_T ξ t) measurable_const
  have hPE : ENNReal.ofReal (1 / 2) ≤ P Eᶜ := by
    rw [prob_compl_eq_one_sub hE]
    refine le_trans (le_of_eq ?_) (tsub_le_tsub_left (measure_T_lt_le S hξ t (by norm_num : (0 : ℝ) < 1 / 2)) 1)
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]; norm_num
  have h := le_momNorm_of_event (X := insDist S ξ 0 t (cbox 0 (rZero d)) 0 (ellZero d • e₁ d)) hp hE.compl hPE
    (c := ENNReal.ofReal (Real.exp (-(ξ * M))) * ENNReal.ofReal (1 / 2 * S.a ξ t)) fun ω hω => by
      refine le_trans ?_ (crossing_le_dist hd hξ (S.continuous_H t.coe_nonneg ω) hins _)
      gcongr
      exact not_lt.1 hω
  rw [A_eq_momNorm]
  refine le_trans (le_of_eq ?_) h
  rw [ENNReal.ofReal_rpow_of_pos (by norm_num), ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

/-- Removal of the scales `(0,s)`, `s ≤ T`, for sets in a cube of radius `R`, with a uniform constant. -/
theorem exists_remove (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hβ : 0 ≤ betaPar d ξ) (T : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ D : ℝ, 0 < D ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (s t : ℝ), 0 ≤ s → s ≤ T → s ≤ t →
      ∀ (x₀ : Space d) (U : Set (Space d)), OpenOrConvex U → U ⊆ cbox x₀ R → ∀ x ∈ U, ∀ y ∈ U,
        momNorm P (pPar ξ) (insDist S ξ s t U x y) ≤ ENNReal.ofReal D * momNorm P (pPar ξ) (insDist S ξ 0 t U x y) := by
  obtain ⟨M, -, hM⟩ := exists_sup_bound K (T := T) hR
  have hh : (0 : ℝ) < (1 / 2) ^ (1 / pPar ξ) := by positivity
  refine ⟨((1 / 2) ^ (1 / pPar ξ))⁻¹ * Real.exp (ξ * (M + 2 * betaPar d ξ * (T * Real.log 2))), by positivity,
    fun {Ω _ P} S s t hs hsT hst x₀ U hU hUR x hx y hy => ?_⟩
  have h := le_momNorm_insDist hd S hξ hβ hs hst hU hx hy
    ((hM S s hs hsT x₀).trans (measure_mono fun ω hω z hz => hω z (hUR hz)))
  rw [ENNReal.ofReal_rpow_of_pos (by norm_num)] at h
  have hl2 := Real.log_pos one_lt_two
  have he : Real.exp (ξ * (M + 2 * betaPar d ξ * ((s - 0) * Real.log 2))) ≤
      Real.exp (ξ * (M + 2 * betaPar d ξ * (T * Real.log 2))) := by
    rw [sub_zero]; gcongr
  set N := momNorm P (pPar ξ) (insDist S ξ s t U x y)
  calc N = ENNReal.ofReal ((1 / 2) ^ (1 / pPar ξ))⁻¹ * (ENNReal.ofReal ((1 / 2) ^ (1 / pPar ξ)) * N) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hh.ne', ENNReal.ofReal_one, one_mul]
    _ ≤ _ := by
        rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
        exact mul_le_mul' le_rfl (h.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal he) le_rfl))

/-- **(c)**. -/
theorem exists_upper (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hβ : 0 ≤ betaPar d ξ) (l : ℝ) (hl : ellZero d ≤ l) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (t : ℝ≥0) (x y : Space d) (U : Set (Space d)),
        ellZero d ≤ ‖x - y‖ → ‖x - y‖ ≤ l → cbox x (l / ellZero d * Real.sqrt d * rZero d) ⊆ U →
          momNorm P (pPar ξ) (fun ω => weightedDistanceIn ξ (fun z => S.inserted ξ t x y z ω) U x y) ≤
            ENNReal.ofReal C * S.A ξ t := by
  have hl0 := ellZero_pos hd
  have hr := rZero_pos hd
  have hq1 : 1 ≤ l / ellZero d := (one_le_div hl0).2 hl
  set T := Real.logb 2 (l / ellZero d) with hT
  obtain ⟨D, hD, h⟩ := exists_remove hd K hξ hβ T hr.le
  refine ⟨l / ellZero d * (D * (2 : ℝ) ^ (ξ ^ 2 * T / 2)), by positivity, fun {Ω _ P} S t x y U h1 h2 hU => ?_⟩
  obtain ⟨c, O, hc, hx, hy⟩ := exists_similarity hd (hl0.trans_le h1)
  have hs1 : 1 ≤ (2 : ℝ) ^ (-c) := by rw [hc]; exact (one_le_div hl0).2 h1
  have hs2 : (2 : ℝ) ^ (-c) ≤ l / ellZero d := by rw [hc]; gcongr
  have hc0 : 0 ≤ -c := by
    by_contra hneg
    exact absurd hs1 (not_le.2 (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (not_le.1 hneg)))
  have hcT : -c ≤ T := by
    rw [hT, Real.le_logb_iff_rpow_le one_lt_two (by positivity)]; exact hs2
  have hsub : (fun u => x + (2 : ℝ) ^ (-c) • O u) '' cbox 0 (rZero d) ⊆ U := by
    refine Subset.trans ?_ hU
    rintro _ ⟨u, hu, rfl⟩
    refine mem_cbox_of_norm_le ?_
    have h3 := norm_le_of_mem_cbox_S04Aco hu
    rw [sub_zero] at h3
    rw [add_sub_cancel_left, norm_smul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs, abs_of_pos (scale_pos _), mul_assoc]
    gcongr
  have h3 := momNorm_sim hd S hξ c x O t.coe_nonneg (openOrConvex_cbox 0 hr) (zero_mem_Q hd) (smul_mem_Q hd)
  rw [hx, hy, zero_sub] at h3
  have h4 := h S (-c) (t - c) hc0 hcT (by linarith [t.coe_nonneg]) 0 _ (openOrConvex_cbox 0 hr) Subset.rfl _ (zero_mem_Q hd) _
    (smul_mem_Q hd)
  have hk : ((t + (-c).toNNReal : ℝ≥0) : ℝ) = t - c := by rw [NNReal.coe_add, Real.coe_toNNReal _ hc0]; ring
  rw [← hk, ← A_eq_momNorm, hk] at h4
  have h5 := A_add_le hd S hξ hβ t (-c).toNNReal
  rw [Real.coe_toNNReal _ hc0] at h5
  rw [inserted_eq]
  calc _ ≤ momNorm P (pPar ξ) (insDist S ξ 0 t ((fun u => x + (2 : ℝ) ^ (-c) • O u) '' cbox 0 (rZero d)) x y) :=
        momNorm_mono (pPar_pos hξ) fun ω => weightedDistanceIn_anti ξ _ hsub x y
    _ ≤ ENNReal.ofReal (l / ellZero d) * (ENNReal.ofReal D * (ENNReal.ofReal ((2 : ℝ) ^ (ξ ^ 2 * T / 2)) * S.A ξ t)) := by
        rw [h3]
        gcongr
        refine h4.trans ?_
        gcongr
        refine h5.trans ?_
        gcongr
        exact one_le_two
    _ = _ := by rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hD.le]; ring

/-- **(d)**. -/
theorem exists_lower (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hβ : 0 ≤ betaPar d ξ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (t : ℝ≥0) (x y : Space d),
        x ∈ cbox (0 : Space d) 3 → y ∈ cbox (0 : Space d) 3 → 1 / 4 ≤ ‖x - y‖ → ‖x - y‖ ≤ 1 / 2 * ellZero d →
          ENNReal.ofReal c * S.A ξ t ≤
            momNorm P (pPar ξ) (fun ω => weightedDistanceIn ξ (fun z => S.inserted ξ t x y z ω) (cbox 0 8) x y) := by
  have hl0 := ellZero_pos hd
  have hr := rZero_pos hd
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  set T := Real.logb 2 (32 * d) with hT
  obtain ⟨D, hD, h⟩ := exists_remove hd K hξ hβ T (R := Real.sqrt d * rZero d) (by positivity)
  set e := (2 : ℝ) ^ (ξ ^ 2 * T / 2) with he
  have he0 : 0 < e := scale_pos _
  have hB : 0 < e * (32 * d) * D := by positivity
  refine ⟨(e * (32 * d) * D)⁻¹, by positivity, fun {Ω _ P} S t x y hx3 _ h1 h2 => ?_⟩
  obtain ⟨c, O, hc, hx, hy⟩ := exists_similarity hd (lt_of_lt_of_le (by norm_num) h1)
  have hs1 : (32 * d : ℝ)⁻¹ ≤ (2 : ℝ) ^ (-c) := by
    rw [hc, le_div_iff₀ hl0]; refine le_trans (le_of_eq ?_) h1; unfold ellZero; field_simp; norm_num
  have hs2 : (2 : ℝ) ^ (-c) ≤ 1 := by rw [hc, div_le_one hl0]; linarith
  have hc0 : 0 ≤ c := by
    by_contra hneg
    exact absurd hs2 (not_le.2 (Real.one_lt_rpow one_lt_two (by linarith [not_le.1 hneg])))
  have hcT : c ≤ T := by
    rw [hT, Real.le_logb_iff_rpow_le one_lt_two (by positivity)]
    rw [Real.rpow_neg two_pos.le] at hs1
    exact (inv_le_inv₀ (by positivity) (scale_pos _)).1 hs1
  set V := (fun u => x + (2 : ℝ) ^ (-c) • O u) '' cbox 0 (rZero d) with hV
  have hVo : OpenOrConvex V := openOrConvex_image x O (scale_pos _) hr
  have hVR : V ⊆ cbox x (Real.sqrt d * rZero d) := by
    rintro _ ⟨u, hu, rfl⟩
    refine mem_cbox_of_norm_le ?_
    have h3 := norm_le_of_mem_cbox_S04Aco hu
    rw [sub_zero] at h3
    rw [add_sub_cancel_left, norm_smul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs, abs_of_pos (scale_pos _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs2).trans h3
  have h8 : cbox (0 : Space d) 8 ⊆ V := fun v hv => by
    refine ⟨O.symm (((2 : ℝ) ^ (-c))⁻¹ • (v - x)), mem_cbox_of_norm_le ?_, ?_⟩
    · have h3 : ‖v - x‖ ≤ Real.sqrt d * 11 := norm_le_of_mem_cbox_S04Aco fun i => by
        have h4 := abs_le.1 (hv i)
        have h5 := abs_le.1 (hx3 i)
        rw [PiLp.zero_apply, sub_zero] at h4 h5
        rw [abs_le]; constructor <;> linarith
      have h4 : Real.sqrt d ≤ d := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
      have h5 : ((2 : ℝ) ^ (-c))⁻¹ ≤ 32 * d := inv_le_of_inv_le₀ (by positivity) hs1
      rw [sub_zero, LinearIsometryEquiv.norm_map, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (scale_pos _)]
      calc _ ≤ 32 * (d : ℝ) * (Real.sqrt d * 11) := by gcongr
        _ ≤ 32 * (d : ℝ) * (d * 11) := by gcongr
        _ ≤ rZero d := by unfold rZero; nlinarith
    · simp only [LinearIsometryEquiv.apply_symm_apply, smul_smul, mul_inv_cancel₀ (scale_pos (-c)).ne', one_smul, add_sub_cancel]
  have hxV : x ∈ V := ⟨0, zero_mem_Q hd, hx⟩
  have hyV : y ∈ V := ⟨_, smul_mem_Q hd, hy⟩
  -- the scales below `s = min(c,t)` are removed
  have hpow : ∀ u : ℝ, u ≤ T → ENNReal.ofReal ((2 : ℝ) ^ (ξ ^ 2 * u / 2)) ≤ ENNReal.ofReal e := fun u hu =>
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le one_le_two (by gcongr))
  have key : ∃ s : ℝ, 0 ≤ s ∧ s ≤ T ∧ s ≤ t ∧
      S.A ξ t ≤ ENNReal.ofReal e * momNorm P (pPar ξ) (insDist S ξ (s - c) (t - c) (cbox 0 (rZero d)) 0 (ellZero d • e₁ d)) := by
    rcases le_total c t with hct | htc
    · refine ⟨c, hc0, hcT, hct, ?_⟩
      have hk : (((t : ℝ) - c).toNNReal : ℝ) = t - c := Real.coe_toNNReal ((t : ℝ) - c) (by linarith)
      have hk' : (((t : ℝ) - c).toNNReal + c.toNNReal : ℝ≥0) = t := by
        apply NNReal.eq; rw [NNReal.coe_add, hk, Real.coe_toNNReal _ hc0]; ring
      have h3 := A_add_le hd S hξ hβ ((t : ℝ) - c).toNNReal c.toNNReal
      rw [hk', Real.coe_toNNReal _ hc0] at h3
      rw [sub_self, ← hk, ← A_eq_momNorm]
      exact h3.trans (mul_le_mul' (hpow c hcT) le_rfl)
    · refine ⟨t, t.coe_nonneg, htc.trans hcT, le_rfl, ?_⟩
      have h3 := A_add_le hd S hξ hβ 0 t
      rw [zero_add, A_eq_momNorm S ξ 0, NNReal.coe_zero, momNorm_self S hξ] at h3
      rw [momNorm_self S hξ]
      exact h3.trans (mul_le_mul' (hpow t (htc.trans hcT)) le_rfl)
  obtain ⟨s, hs0, hsT, hst, hA⟩ := key
  have h3 := momNorm_sim hd S hξ c x O hst (openOrConvex_cbox 0 hr) (zero_mem_Q hd) (smul_mem_Q hd)
  rw [hx, hy, ← hV] at h3
  have h4 := h S s t hs0 hsT hst x V hVo hVR x hxV y hyV
  rw [h3] at h4
  rw [inserted_eq]
  set N := momNorm P (pPar ξ) (insDist S ξ (s - c) (t - c) (cbox 0 (rZero d)) 0 (ellZero d • e₁ d))
  set X := momNorm P (pPar ξ) (insDist S ξ 0 t (cbox 0 8) x y)
  have h5 : momNorm P (pPar ξ) (insDist S ξ 0 t V x y) ≤ X :=
    momNorm_mono (pPar_pos hξ) fun ω => weightedDistanceIn_anti ξ _ h8 x y
  have h6 : S.A ξ t ≤ ENNReal.ofReal (e * (32 * d) * D) * X := calc
    S.A ξ t ≤ ENNReal.ofReal e * N := hA
    _ = ENNReal.ofReal e * (ENNReal.ofReal (32 * d) * (ENNReal.ofReal (32 * d : ℝ)⁻¹ * N)) := by
        rw [← mul_assoc (ENNReal.ofReal (32 * d)), ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity),
          ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal e * (ENNReal.ofReal (32 * d) * (ENNReal.ofReal D * X)) := by
        refine mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_)
        exact (mul_le_mul' (ENNReal.ofReal_le_ofReal hs1) le_rfl).trans (h4.trans (mul_le_mul' le_rfl h5))
    _ = _ := by
        rw [ENNReal.ofReal_mul (p := e * (32 * d)) (by positivity), ENNReal.ofReal_mul (p := e) (q := 32 * d) he0.le]; ring
  calc _ ≤ ENNReal.ofReal (e * (32 * d) * D)⁻¹ * (ENNReal.ofReal (e * (32 * d) * D) * X) := by gcongr
    _ = X := by rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hB.ne', ENNReal.ofReal_one, one_mul]

/-- **Lemma 4.2** (`lem:Acomp`). -/
theorem inserted_distance_comparison (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) :
    (∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (t u : ℝ≥0),
      S.A ξ t < ∞ ∧ S.A ξ (t + u) ≤ ENNReal.ofReal ((2 : ℝ) ^ (ξ ^ 2 * u / 2)) * S.A ξ t) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (t : ℝ≥0),
      ENNReal.ofReal (c * S.a ξ t) ≤ S.A ξ t) ∧
    (∀ l : ℝ, ellZero d ≤ l → ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (t : ℝ≥0) (x y : Space d) (U : Set (Space d)),
        ellZero d ≤ ‖x - y‖ → ‖x - y‖ ≤ l → cbox x (l / ellZero d * Real.sqrt d * rZero d) ⊆ U →
          momNorm P (pPar ξ) (fun ω => weightedDistanceIn ξ (fun z => S.inserted ξ t x y z ω) U x y) ≤
            ENNReal.ofReal C * S.A ξ t) ∧
    ∃ c : ℝ, 0 < c ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (t : ℝ≥0) (x y : Space d),
        x ∈ cbox (0 : Space d) 3 → y ∈ cbox (0 : Space d) 3 → 1 / 4 ≤ ‖x - y‖ → ‖x - y‖ ≤ 1 / 2 * ellZero d →
          ENNReal.ofReal c * S.A ξ t ≤
            momNorm P (pPar ξ) (fun ω => weightedDistanceIn ξ (fun z => S.inserted ξ t x y z ω) (cbox 0 8) x y) := by
  have hβ : 0 ≤ betaPar d ξ := (parameter_margins hd K hξ hq).2.2.1.1.le
  exact ⟨fun S t u => ⟨A_lt_top hd S hξ hβ t, A_add_le hd S hξ hβ t u⟩, exists_le_A hd K hξ hβ, exists_upper hd K hξ hβ,
    exists_lower hd K hξ hβ⟩

end NonposCharge.Proofs
