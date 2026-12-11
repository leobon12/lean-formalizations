import PositiveQMetric.S08.ClipT131MSrc
import PositiveQMetric.S13.Unconditional
import PositiveQMetric.Prelim.E21TailMoment

/-!
# (7.4) in pinned units on the source model, and the clipped cores from Theorem 11.1 alone
(PR-SV-08, round 5)

* `s08_supAbs_le_max`: `sup_K |f| ≤ max (sup_K f) (−inf_K f)`;
* `s08_ZR_expMoment`: every exponential moment of `Z_R = sup_{cbox 0 (R+Rρ)} |corr|` is finite. The upper
  side is `srcCorr_momentInput`, the lower side `srcCorr_gaussianInput` at depth `0` through
  `exp_moment_of_gaussian_upper_tail`;
* `s08_srcA_pinned`: (7.4) in pinned units, `s08SrcA_n ≤ K_A a_{2^{-n}}`, for every moment order up to
  Theorem 11.1(3)'s `q₃`. Fine ≤ `e^{ξZ₂}` pinned on the cube, then Cauchy–Schwarz, the law transfer
  `srcField_* srcP = normLGFLaw` and Theorem 11.1(3);
* **`s08_clip_srcModel_pinned`**: round 5's clipped cores in pinned units on the source model from
  `0 < Q p` and `UniformEstimates p` alone (off the near-face clips, eventually in `j`, dyadic cutoffs, fine
  field).
-/

noncomputable section
open Set Filter Topology MeasureTheory Metric
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric.S11

open Assembly Interfaces HigherDimLQGMetric S15

variable {p : Parameters}

/-- `sup |f| ≤ max (sup f) (−inf f)` on a compact nonempty set. -/
theorem s08_supAbs_le_max {d : ℕ} {K : Set (Space d)} (hK : IsCompact K) (hne : K.Nonempty)
    (f : C(Space d, ℝ)) :
    ConformalDimension.Field.supAbs K f ≤ max (sSup (f '' K)) (-sInf (f '' K)) := by
  have := hne.to_subtype
  unfold ConformalDimension.Field.supAbs
  refine ciSup_le fun x => ?_
  have hb := hK.bddAbove_image f.continuous.continuousOn
  have hb' := hK.bddBelow_image f.continuous.continuousOn
  have h1 : f x ≤ sSup (f '' K) := le_csSup hb (mem_image_of_mem f x.2)
  have h2 : sInf (f '' K) ≤ f x := csInf_le hb' (mem_image_of_mem f x.2)
  rcases le_total 0 (f x) with h | h
  · rw [abs_of_nonneg h]
    exact le_max_of_le_left h1
  · rw [abs_of_nonpos h]
    exact le_max_of_le_right (by linarith)

theorem s08_srcCorrAt_eq :
    srcCorrAt p.d stdUnit = S13.srcCorr (srcH p.d) (srcY p.d) (fun b ω => srcY_continuous p.d b ω)
      ⟨1, one_pos⟩ := by
  rw [srcCorrAt, stdUnit_eq]

/-- **Every exponential moment of the smooth correction's supremum is finite.** -/
theorem s08_ZR_expMoment {R Rρ : ℝ} (hR : 0 < R + Rρ) {t : ℝ} (ht : 0 < t) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (t * s10mZR p R Rρ ω)) ∂srcP < ⊤ := by
  have hd2 : 2 ≤ p.d := by have := p.dimension; omega
  set G : SrcΩ → C(Space p.d, ℝ) := srcCorrAt p.d stdUnit with hG
  set K : Set (Space p.d) := cbox 0 (R + Rρ) with hKdef
  have hKc : IsCompact K := HigherDimLQGMetric.DGZ.isCompact_cbox _ _
  have hKne : K.Nonempty := ⟨0, fun i => by simp; linarith⟩
  have hGx : ∀ x, Measurable fun ω => G ω x := fun x =>
    (continuous_eval_const x).measurable.comp (s10m_measurable_corr p)
  -- upper side
  have hmom := (S13.srcCorr_momentInput hd2 (srcW_spec p.d) (srcKernel p.d)
    (S11.srcH_measurable p.d) (S11.srcH_pairing p.d) (fun b ω => srcY_continuous p.d b ω)
    (srcY_measurable p.d) (srcY_ae p.d)) (R + Rρ) hR
  have hup : ∫⁻ ω, ENNReal.ofReal (Real.exp (t * sSup ((G ω) '' K))) ∂srcP < ⊤ := by
    have h := hmom.2 t ht
    rw [hG, s08_srcCorrAt_eq]
    exact h
  have hupm : Measurable fun ω => ENNReal.ofReal (Real.exp (t * sSup ((G ω) '' K))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((S13.measurable_sSup_image_compact G hGx hKc).const_mul t))
  -- lower side
  obtain ⟨C₀, C₂, hC₀, hC₂, hg⟩ := (S13.srcCorr_gaussianInput hd2 (srcW_spec p.d) (srcKernel p.d)
    (S11.srcH_measurable p.d) (S11.srcH_pairing p.d) (fun b ω => srcY_continuous p.d b ω)
    (srcY_measurable p.d) (srcY_ae p.d)) (R + Rρ) hR
  have hscale : (⟨(2 : ℝ) ^ (-((0 : ℕ) : ℝ)), Real.rpow_pos_of_pos two_pos _⟩ : Scale) =
      ⟨1, one_pos⟩ := Subtype.ext (by simp)
  have hneg : ∀ ω, sInf ((G ω) '' K) = -sSup ((-G ω) '' K) := by
    intro ω
    rw [Real.sInf_def]
    congr 2
    ext y
    simp only [Set.mem_neg, Set.mem_image, ContinuousMap.neg_apply]
    constructor
    · rintro ⟨x, hx, hxy⟩
      exact ⟨x, hx, by linarith⟩
    · rintro ⟨x, hx, hxy⟩
      exact ⟨x, hx, by linarith⟩
  set Sm : SrcΩ → ℝ := fun ω => max 0 (-sInf ((G ω) '' K)) with hSmdef
  have hSmm : Measurable Sm := by
    have h1 : Measurable fun ω => sSup ((-G ω) '' K) :=
      S13.measurable_sSup_image_compact (fun ω => -G ω) (fun x => (hGx x).neg) hKc
    exact measurable_const.max (by simp only [hneg, neg_neg]; exact h1)
  have hSm0 : ∀ ω, 0 ≤ Sm ω := fun ω => le_max_left _ _
  have htail : ∀ u : ℝ, 0 ≤ u →
      srcP.real {ω | (C₀ + 1) + u ≤ Sm ω} ≤ 2 * Real.exp (-u ^ 2 / (2 * (C₂ / 2))) := by
    intro u hu
    have hsub : {ω | (C₀ + 1) + u ≤ Sm ω} ⊆
        {ω | sInf ((S13.srcCorr (srcH p.d) (srcY p.d) (fun b ω => srcY_continuous p.d b ω)
          ⟨(2 : ℝ) ^ (-((0 : ℕ) : ℝ)), Real.rpow_pos_of_pos two_pos _⟩ ω) ''
            HigherDimLFPP.DGZ.cbox 0 (R + Rρ)) < -C₀ * (((0 : ℕ) : ℝ) + 1) - u} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [hscale, ← s08_srcCorrAt_eq]
      rcases le_max_iff.mp hω with h | h
      · linarith
      · push_cast
        linarith
    have hP := (measure_mono hsub).trans (hg 0 u hu)
    have h2 : -u ^ 2 / (C₂ * (((0 : ℕ) : ℝ) + 1)) = -u ^ 2 / (2 * (C₂ / 2)) := by
      push_cast
      congr 1
      ring
    rw [h2] at hP
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hP
  obtain ⟨hint, -⟩ := exp_moment_of_gaussian_upper_tail hSm0 hSmm.aemeasurable
    (by linarith : (0 : ℝ) ≤ C₀ + 1) (by positivity : 0 < C₂ / 2) ht htail
  have hlow := hint.lintegral_lt_top
  -- combine
  have hpt : ∀ ω, ENNReal.ofReal (Real.exp (t * s10mZR p R Rρ ω)) ≤
      ENNReal.ofReal (Real.exp (t * sSup ((G ω) '' K))) + ENNReal.ofReal (Real.exp (t * Sm ω)) := by
    intro ω
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    have hZ : s10mZR p R Rρ ω ≤ max (sSup ((G ω) '' K)) (Sm ω) :=
      (s08_supAbs_le_max hKc hKne (G ω)).trans (max_le_max le_rfl (le_max_right _ _))
    rcases le_total (sSup ((G ω) '' K)) (Sm ω) with h | h
    · rw [max_eq_right h] at hZ
      have := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hZ ht.le)
      linarith [Real.exp_pos (t * sSup ((G ω) '' K))]
    · rw [max_eq_left h] at hZ
      have := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hZ ht.le)
      linarith [Real.exp_pos (t * Sm ω)]
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (t * s10mZR p R Rρ ω)) ∂srcP
      ≤ ∫⁻ ω, (ENNReal.ofReal (Real.exp (t * sSup ((G ω) '' K))) +
          ENNReal.ofReal (Real.exp (t * Sm ω))) ∂srcP := lintegral_mono hpt
    _ = (∫⁻ ω, ENNReal.ofReal (Real.exp (t * sSup ((G ω) '' K))) ∂srcP) +
          ∫⁻ ω, ENNReal.ofReal (Real.exp (t * Sm ω)) ∂srcP := lintegral_add_left hupm _
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hup, hlow⟩

/-- **(7.4) in pinned units on the source model.** For every moment order `pm ≤ q₃` (Theorem 11.1(3)'s
order), `s08SrcA_n ≤ K_A a_{2^{-n}}`. On the cube the fine field is within `Z₂` of the pinned field
mollified at scale `2^{-n}`; `xy ≤ x² + y²`, Theorem 11.1(3) through the law transfer, and the
exponential moment of `Z₂`. -/
theorem s08_srcA_pinned (est : UniformEstimates p) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ pm : ℝ, 0 < pm → pm ≤ q₀ → ∃ KA : ℝ, ∀ n : ℕ,
      s08SrcA srcP p.ξ.1 pm p.ρ (srcFineAt p.d stdUnit) n ≤ KA * i07cNormalizer p n := by
  have hξ : 0 < p.ξ.1 := p.ξ.2
  have hF : IsFineVersion srcP (srcW p.d) (srcKernel p.d) ⟨1, zero_lt_one⟩
      (srcFineAt p.d stdUnit) := by
    have h := S11UnitProp112Small.srcFine_isFine (p := p) stdUnit
    rw [stdUnit_eq] at h ⊢
    exact h
  obtain ⟨Rρ, hRρ0, hRρv⟩ := s10br_mollifier_support p.ρ
  obtain ⟨q₃, β, hq₃, hβ, hpt, -⟩ := est.2.2
  have hcubeo : IsOpen (HigherDimLFPP.cube p.d) := HigherDimLFPP.isOpen_cube p.d
  set U : TopologicalSpace.Opens (Space p.d) := ⟨HigherDimLFPP.cube p.d, hcubeo⟩ with hUdef
  obtain ⟨C, hC, hCb⟩ := hpt U
    ((HigherDimLFPP.convex_cube p.d).isConnected ⟨0, HigherDimLFPP.zero_mem_cube p.d⟩)
    0 (HigherDimLFPP.e₁ p.d) (HigherDimLFPP.zero_mem_cube p.d) (HigherDimLFPP.e₁_mem_cube p.d)
  refine ⟨q₃, hq₃, fun pm hpm hpmq => ?_⟩
  set Z : SrcΩ → ℝ := s10mZR p 2 Rρ with hZdef
  have hZm : Measurable Z := s10m_measurable_ZR p 2 Rρ
  have hMZ := s08_ZR_expMoment (p := p) (R := 2) (Rρ := Rρ) (by linarith)
    (t := 2 * pm * p.ξ.1) (by positivity)
  set MZ : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * pm * p.ξ.1 * Z ω)) ∂srcP with hMZdef
  set B : ℝ≥0∞ := MZ + (1 + ENNReal.ofReal C) with hBdef
  have hBtop : B ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hMZ.ne, ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩⟩
  refine ⟨B.toReal ^ (1 / pm), fun n => ?_⟩
  rw [t08vx_normalizer_eq]
  set ε : Scale := dyadicScale (n : ℝ≥0) with hεdef
  have hε1 : ε.1 ≤ 1 := t08vu_dyadic_le_one n
  have han : 0 < a p ε := a_pos p ε
  set D : SrcΩ → ℝ := fun ω => HigherDimLFPP.lfppDistOn p.ξ.1
    (sourceStationary p.ρ (srcFineAt p.d stdUnit) (n : ℝ≥0) ω) (HigherDimLFPP.cube p.d) 0
    (HigherDimLFPP.e₁ p.d) with hDdef
  have hDm : Measurable D :=
    (HigherDimLFPP.measurable_lfppDistOn_continuousMap hcubeo p.ξ.1 0 (HigherDimLFPP.e₁ p.d)).comp
      (measurable_sourceStationary p.ρ hF.measurable _)
  have hD0 : ∀ ω, 0 ≤ D ω := fun ω => HigherDimLFPP.lfppDistOn_nonneg _ _ _ _ _
  have hA_eq : s08SrcA srcP p.ξ.1 pm p.ρ (srcFineAt p.d stdUnit) n =
      (∫ ω, D ω ^ pm ∂srcP) ^ (1 / pm) := by
    unfold s08SrcA referencePointMoment
    simp_rw [HigherDimLFPP.lfppDistance_eq_lfppDistOn]
    rfl
  -- the fine field against the pinned field, pathwise
  have hcmp : ∀ ω, D ω ≤ Real.exp (p.ξ.1 * Z ω) *
      HigherDimLFPP.lfppDistOn p.ξ.1 (mollify p.ρ ε (srcField p.d ω)) (HigherDimLFPP.cube p.d)
        0 (HigherDimLFPP.e₁ p.d) := by
    intro ω
    have h := HigherDimLFPP.lfppDistOn_le_exp_mul (ζ := p.ξ.1) (V := HigherDimLFPP.cube p.d)
      (x := 0) (y := HigherDimLFPP.e₁ p.d)
      (sourceStationary p.ρ (srcFineAt p.d stdUnit) (n : ℝ≥0) ω).continuous
      (continuous_mollify p.ρ ε (srcField p.d ω)) (M := Z ω) fun z hz => by
        rw [abs_sub_comm]
        exact t08vu_close hRρ0.le hRρv n ω z fun i => le_of_lt (hz i)
    rwa [abs_of_pos hξ] at h
  set Din : Distribution p.d → ℝ≥0∞ := fun h =>
    lfppDistanceIn p.ξ.1 p.ρ ε h (HigherDimLFPP.cube p.d) 0 (HigherDimLFPP.e₁ p.d) with hDindef
  have hDinm : Measurable Din := measurable_lfppDistanceIn p.ξ.1 p.ρ ε hcubeo 0 _
  set W : Distribution p.d → ℝ≥0∞ := fun h => ENNReal.ofReal (a p ε)⁻¹ * Din h with hWdef
  have hWm : Measurable W := measurable_const.mul hDinm
  have hWint : ∫⁻ h, W h ^ (2 * q₃) ∂HigherDimLQGMetric.normLGFLaw p.d ≤ ENNReal.ofReal C :=
    hCb ε hε1
  have hlaw : srcP.map (srcField p.d) = HigherDimLQGMetric.normLGFLaw p.d := srcField_law p
  have hW2 : ∫⁻ ω, W (srcField p.d ω) ^ (2 * pm) ∂srcP ≤ 1 + ENNReal.ofReal C := by
    calc ∫⁻ ω, W (srcField p.d ω) ^ (2 * pm) ∂srcP
        = ∫⁻ h, W h ^ (2 * pm) ∂(srcP.map (srcField p.d)) :=
          (lintegral_map (hWm.pow_const _) (srcField_measurable p.d)).symm
      _ ≤ ∫⁻ h, (1 + W h ^ (2 * q₃)) ∂(srcP.map (srcField p.d)) :=
          lintegral_mono fun h => s08_rpow_le_one_add_rpow (by positivity) (by linarith)
      _ = 1 + ∫⁻ h, W h ^ (2 * q₃) ∂(srcP.map (srcField p.d)) := by
          rw [lintegral_add_left measurable_const, lintegral_const,
            Measure.map_apply (srcField_measurable p.d) MeasurableSet.univ, preimage_univ,
            measure_univ, one_mul]
      _ ≤ 1 + ENNReal.ofReal C := by rw [hlaw]; exact add_le_add le_rfl hWint
  -- pathwise: `D^pm ≤ a^pm (e^{2 pm ξ Z} + W^{2pm})`
  have hpath : ∀ ω, ENNReal.ofReal (D ω ^ pm) ≤ ENNReal.ofReal (a p ε ^ pm) *
      (ENNReal.ofReal (Real.exp (2 * pm * p.ξ.1 * Z ω)) + W (srcField p.d ω) ^ (2 * pm)) := by
    intro ω
    set dp : ℝ := HigherDimLFPP.lfppDistOn p.ξ.1 (mollify p.ρ ε (srcField p.d ω))
      (HigherDimLFPP.cube p.d) 0 (HigherDimLFPP.e₁ p.d) with hdpdef
    have hdp0 : 0 ≤ dp := HigherDimLFPP.lfppDistOn_nonneg _ _ _ _ _
    have hDin : Din (srcField p.d ω) = ENNReal.ofReal dp :=
      weightedDistanceIn_eq_ofReal p.ξ.1 (continuous_mollify _ _ _)
        (HigherDimLFPP.pcwJoined_cube p.d)
    set y : ℝ := (a p ε)⁻¹ * dp with hydef
    have hy0 : 0 ≤ y := by positivity
    have hWy : W (srcField p.d ω) = ENNReal.ofReal y := by
      show ENNReal.ofReal (a p ε)⁻¹ * Din (srcField p.d ω) = _
      rw [hDin, ← ENNReal.ofReal_mul (by positivity)]
    set e : ℝ := Real.exp (p.ξ.1 * Z ω) ^ pm with hedef
    have he0 : 0 ≤ e := by positivity
    have hee : e * e = Real.exp (2 * pm * p.ξ.1 * Z ω) := by
      rw [hedef, ← Real.exp_mul, ← Real.exp_add]
      congr 1
      ring
    have hyy : y ^ pm * y ^ pm = y ^ (2 * pm) := by
      rw [← Real.rpow_add' hy0 (by positivity)]
      congr 1
      ring
    have hreal : D ω ^ pm ≤ a p ε ^ pm * (Real.exp (2 * pm * p.ξ.1 * Z ω) + y ^ (2 * pm)) := by
      have h1 : D ω ^ pm ≤ (Real.exp (p.ξ.1 * Z ω) * dp) ^ pm :=
        Real.rpow_le_rpow (hD0 ω) (hcmp ω) hpm.le
      have hdpa : dp = a p ε * y := by
        rw [hydef, ← mul_assoc, mul_inv_cancel₀ han.ne', one_mul]
      have h2 : (Real.exp (p.ξ.1 * Z ω) * dp) ^ pm = a p ε ^ pm * (e * y ^ pm) := by
        rw [hdpa, Real.mul_rpow (Real.exp_pos _).le (by positivity), Real.mul_rpow han.le hy0, hedef]
        ring
      have hyp0 : 0 ≤ y ^ pm := Real.rpow_nonneg hy0 _
      have h3 : e * y ^ pm ≤ e * e + y ^ pm * y ^ pm := by
        nlinarith [sq_nonneg (e - y ^ pm), mul_nonneg he0 hyp0]
      rw [← hee, ← hyy]
      calc D ω ^ pm ≤ _ := h1
        _ = _ := h2
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg han.le _)
    rw [hWy, ENNReal.ofReal_rpow_of_nonneg hy0 (by positivity),
      ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.rpow_nonneg hy0 _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg han.le _)]
    exact ENNReal.ofReal_le_ofReal hreal
  have hem : Measurable fun ω => ENNReal.ofReal (Real.exp (2 * pm * p.ξ.1 * Z ω)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hZm.const_mul _))
  have hlint : ∫⁻ ω, ENNReal.ofReal (D ω ^ pm) ∂srcP ≤ ENNReal.ofReal (a p ε ^ pm) * B := by
    have hsm : Measurable fun ω => ENNReal.ofReal (Real.exp (2 * pm * p.ξ.1 * Z ω)) +
        W (srcField p.d ω) ^ (2 * pm) :=
      hem.add ((hWm.pow_const _).comp (srcField_measurable p.d))
    calc ∫⁻ ω, ENNReal.ofReal (D ω ^ pm) ∂srcP
        ≤ ∫⁻ ω, ENNReal.ofReal (a p ε ^ pm) * (ENNReal.ofReal (Real.exp (2 * pm * p.ξ.1 * Z ω)) +
            W (srcField p.d ω) ^ (2 * pm)) ∂srcP := lintegral_mono hpath
      _ = ENNReal.ofReal (a p ε ^ pm) * (MZ + ∫⁻ ω, W (srcField p.d ω) ^ (2 * pm) ∂srcP) := by
          rw [lintegral_const_mul _ hsm, lintegral_add_left hem]
      _ ≤ ENNReal.ofReal (a p ε ^ pm) * B := by
          gcongr
          exact add_le_add le_rfl hW2
  have hint_eq : ∫ ω, D ω ^ pm ∂srcP = (∫⁻ ω, ENNReal.ofReal (D ω ^ pm) ∂srcP).toReal :=
    integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun ω => Real.rpow_nonneg (hD0 ω) _)
      (hDm.pow_const pm).aestronglyMeasurable
  have hint_le : ∫ ω, D ω ^ pm ∂srcP ≤ a p ε ^ pm * B.toReal := by
    rw [hint_eq]
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBtop) hlint
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg han.le _)] at h
  have hint0 : 0 ≤ ∫ ω, D ω ^ pm ∂srcP := integral_nonneg fun ω => Real.rpow_nonneg (hD0 ω) _
  rw [hA_eq]
  calc (∫ ω, D ω ^ pm ∂srcP) ^ (1 / pm) ≤ (a p ε ^ pm * B.toReal) ^ (1 / pm) :=
        Real.rpow_le_rpow hint0 hint_le (by positivity)
    _ = B.toReal ^ (1 / pm) * a p ε := by
        rw [Real.mul_rpow (Real.rpow_nonneg han.le _) ENNReal.toReal_nonneg, ← Real.rpow_mul han.le,
          mul_one_div_cancel hpm.ne', Real.rpow_one, mul_comm]

/-- **Round 5's clipped cores in pinned units on the source model, from `0 < Q p` and Theorem 11.1
alone.** Every clip with `8R ≥ 63` off the near-face clips, eventually in the buffer level, every dyadic
cutoff `2^{-N}`, the fine field: the buffered core is at most `a_{2^{-N}}` times a variable with
uniformly bounded moments of every order. The moment order of (7.4) is
`pm = min (min q₀ (1/16)) (Q/(4ξ))`. -/
theorem s08_clip_srcModel_pinned (hQ : 0 < Q p) (est : UniformEstimates p) {ε : ℝ} (hε : 0 < ε) :
    ∃ Yh : ℕ → SrcΩ → ℝ≥0∞, (∀ N, Measurable (Yh N)) ∧
      (∀ q : ℝ, 0 < q → ∃ Mq : ℝ≥0∞, Mq < ⊤ ∧ ∀ N, ∫⁻ ω, Yh N ω ^ q ∂srcP ≤ Mq) ∧
      ∀ (z : Space p.d) (Rc : ℝ), 63 ≤ 8 * Rc →
        ¬ (4 * Rc - 11 / 4 < cubicalRadius z ∧ cubicalRadius z ≤ 4 * Rc + 1) →
        ¬ (Rc / 4 - 1 ≤ cubicalRadius z ∧ cubicalRadius z < Rc / 4 + 11 / 4 ∧
            247 / 4 < cubicalRadius z + Rc / 4) →
        ∀ᶠ j in atTop, ∀ (N : ℕ) (ω : SrcΩ),
          t131mBufCore (s08PrelimitMetric p.ξ.1 p.ρ (srcFineAt p.d stdUnit) N ω)
              (t21r4UnitRegion z Rc) (cbox (0 : Space p.d) 1) (obox (0 : Space p.d) 64) ε j ≤
            ENNReal.ofReal (i07cNormalizer p N) * Yh N ω := by
  obtain ⟨q₀, hq₀, hA⟩ := s08_srcA_pinned est
  have hξ : 0 < p.ξ.1 := p.ξ.2
  set pm : ℝ := min (min q₀ (1 / 16)) (Q p / (4 * p.ξ.1)) with hpmdef
  have hpm : 0 < pm := lt_min (lt_min hq₀ (by norm_num)) (by positivity)
  have hpm1 : pm ≤ q₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hpm8 : pm < 1 / 8 :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num)
  have hpmQ : 2 * pm * p.ξ.1 < Q p := by
    have h : pm ≤ Q p / (4 * p.ξ.1) := min_le_right _ _
    have h' : pm * (4 * p.ξ.1) ≤ Q p := (le_div_iff₀ (by positivity)).mp h
    nlinarith [mul_pos hpm hξ]
  exact s08_clip_srcModel_pinnedUnits' hQ est hpm hpm8 hpmQ (hA pm hpm hpm1) hε

end PositiveQMetric.S11

#print axioms PositiveQMetric.S11.s08_ZR_expMoment
#print axioms PositiveQMetric.S11.s08_srcA_pinned
#print axioms PositiveQMetric.S11.s08_clip_srcModel_pinned
