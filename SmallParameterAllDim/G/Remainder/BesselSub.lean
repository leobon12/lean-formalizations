import HigherDimLQGContinuity.Frame.Exists

/-!
# G: Bessel's inequality for a difference of measures (packet PG-BS of PLAN-G)

G (2.5) in the form used in the proof of Lemma 4.3 (G1-P06, G1-F8): for the Cameron–Martin frame vectors
`e_j = frameE d j` of HigherDimLQGContinuity's construction and two compactly supported probability measures `ν, μ`
with a Hölder ball bound,
`Σ_{j<n} (∫ e_j dν − ∫ e_j dμ)² ≤ logCov ν μ ν μ = ‖ν − μ‖²_{H*}`.

Proof. Let `w_j = gramVec ψ_j = bandVecM κ₀ (0, ∞) ψ_j⁺ ψ_j⁻` (HDC `Frame/Bessel.lean`) and
`w = bandVecM κ₀ (0, ∞) ν μ`. By HigherDimLFPP's isometry `scaleCov_eq_logCov` (with `LogPairable` facts obtained from
HDC's `frame_logPairable_of_bounds`), `⟪w_j, w⟫ = logCov(ψ_j⁺, ψ_j⁻, ν, μ)` and `‖w‖² = logCov(ν, μ, ν, μ)`. The
four-term definition of `logCov` gives the purely algebraic identity
`logCov(a, b, ν, μ) = logCov(a, b, ν, σ₁) − logCov(a, b, μ, σ₁)`, and `integral_framePot_eq_logCov` identifies the right
side with `∫ e_j dν − ∫ e_j dμ`. Bessel's inequality for the orthonormal subfamily `(w_j)_{c_j = 1}` (the vectors with
`c_j = 0` vanish) concludes.

The plan's statement for an *arbitrary* `F : PairingFrame d` is not provable from the structure's fields (its `bessel`
field is a one-measure upper bound with an unrelated constant; orthonormality of the `F.e j` in the Cameron–Martin space
would need Cameron–Martin uniqueness for the shift structure). It is therefore stated for the frames whose vectors are
`frameE d` (`frame_bessel_sub_frameE`), with the existence of such a frame in every `d ≥ 2`
(`exists_pairingFrame_frameE`, the construction of PG-FR's `exists_pairingFrame_two_le` keeping the vectors) and the
consumer-facing packaging `exists_pairingFrame_bessel_sub`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Metric
open scoped RealInnerProductSpace ENNReal

namespace SmallParameterAllDim.G

open HigherDimLQGMetric HigherDimLQGContinuity
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- Purely algebraic: `logCov(a, b, ν, μ) = logCov(a, b, ν, σ) − logCov(a, b, μ, σ)` (four-term definition). -/
theorem logCov_sub_right (a b ν μ σ : Measure (Rd d)) :
    HigherDimLFPP.logCov a b ν μ = HigherDimLFPP.logCov a b ν σ - HigherDimLFPP.logCov a b μ σ := by
  unfold HigherDimLFPP.logCov
  ring

/-- `ν, μ, ν, μ` are `LogPairable` for two ball-bounded, boundedly supported probability measures. -/
theorem logPairable_pair (ν μ : Measure (Rd d)) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {S B σ : ℝ} (hσ : 0 < σ) (hB : 0 ≤ B)
    (hνS : ν (closedBall (0 : Rd d) S)ᶜ = 0) (hμS : μ (closedBall (0 : Rd d) S)ᶜ = 0)
    (hνB : ∀ z : Rd d, ∀ r : ℝ, 0 < r → r ≤ 1 / 2 → (ν (closedBall z r)).toReal ≤ B * r ^ σ)
    (hμB : ∀ z : Rd d, ∀ r : ℝ, 0 < r → r ≤ 1 / 2 → (μ (closedBall z r)).toReal ≤ B * r ^ σ) :
    HigherDimLFPP.LogPairable ν μ ν μ :=
  frame_logPairable_of_bounds (frame_nullSingletonClass_of_ballBound hσ hνB)
    (frame_nullSingletonClass_of_ballBound hσ hμB) (frame_nullSingletonClass_of_ballBound hσ hνB)
    (frame_nullSingletonClass_of_ballBound hσ hμB)
    (frame_ballBound_const_nonneg hσ hB) (frame_ballBound_const_nonneg hσ hB)
    (frame_ballBound_const_nonneg hσ hB) (frame_ballBound_const_nonneg hσ hB)
    (frame_lintegral_log_inv_le_of_ballBound hσ hB hνB)
    (frame_lintegral_log_inv_le_of_ballBound hσ hB hμB)
    (frame_lintegral_log_inv_le_of_ballBound hσ hB hνB)
    (frame_lintegral_log_inv_le_of_ballBound hσ hB hμB)
    (frame_ae_norm_le_of_compl hνS) (frame_ae_norm_le_of_compl hμS)
    (frame_ae_norm_le_of_compl hνS) (frame_ae_norm_le_of_compl hμS)

/-- `ψ⁺ dx, ψ⁻ dx, ν, μ` are `LogPairable` for a test function `ψ` and two ball-bounded, boundedly supported
probability measures. -/
theorem logPairable_posM_pair [NeZero d] (ψ : TestRd d) (ν μ : Measure (Rd d)) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ] {S B σ : ℝ} (hσ : 0 < σ) (hB : 0 ≤ B)
    (hνS : ν (closedBall (0 : Rd d) S)ᶜ = 0) (hμS : μ (closedBall (0 : Rd d) S)ᶜ = 0)
    (hνB : ∀ z : Rd d, ∀ r : ℝ, 0 < r → r ≤ 1 / 2 → (ν (closedBall z r)).toReal ≤ B * r ^ σ)
    (hμB : ∀ z : Rd d, ∀ r : ℝ, 0 < r → r ≤ 1 / 2 → (μ (closedBall z r)).toReal ≤ B * r ^ σ) :
    HigherDimLFPP.LogPairable (posM ⇑ψ) (posM (-⇑ψ)) ν μ := by
  obtain ⟨M, D, hψ⟩ := exists_isBddSupp_testOn ψ
  have := isFiniteMeasure_posM hψ
  have := isFiniteMeasure_posM hψ.neg
  have hD1 : D ≤ |D| + |S| + 1 := by linarith [le_abs_self D, abs_nonneg S]
  have hS1 : S ≤ |D| + |S| + 1 := by linarith [le_abs_self S, abs_nonneg D]
  exact frame_logPairable_of_bounds (nullSingletonClass_posM _) (nullSingletonClass_posM _)
    (frame_nullSingletonClass_of_ballBound hσ hνB) (frame_nullSingletonClass_of_ballBound hσ hμB)
    (frame_smallBall_const_nonneg hψ) (frame_smallBall_const_nonneg hψ.neg)
    (frame_ballBound_const_nonneg hσ hB) (frame_ballBound_const_nonneg hσ hB)
    (fun x => HigherDimLFPP.FieldAux.lintegral_log_inv_le (frame_smallBall_const_nonneg hψ)
      (fun z s hs => posM_real_closedBall_le hψ z hs) x)
    (fun x => HigherDimLFPP.FieldAux.lintegral_log_inv_le (frame_smallBall_const_nonneg hψ.neg)
      (fun z s hs => posM_real_closedBall_le hψ.neg z hs) x)
    (frame_lintegral_log_inv_le_of_ballBound hσ hB hνB)
    (frame_lintegral_log_inv_le_of_ballBound hσ hB hμB)
    (frame_ae_mono_norm (ae_posM_norm_le hψ) hD1) (frame_ae_mono_norm (ae_posM_norm_le hψ.neg) hD1)
    (frame_ae_mono_norm (frame_ae_norm_le_of_compl hνS) hS1)
    (frame_ae_mono_norm (frame_ae_norm_le_of_compl hμS) hS1)

/-- The white-noise vector of `ν − μ`: `bandVecM κ₀ (0, ∞) ν μ`. -/
def frameDiffVec (d : ℕ) (ν μ : Measure (Rd d)) : HigherDimLFPP.WN d :=
  HigherDimLFPP.bandVecM (kappa0 d) (Ioi 0) ν μ

/-- `‖w_{ν−μ}‖² = logCov(ν, μ, ν, μ)`. -/
theorem norm_frameDiffVec_sq (ν μ : Measure (Rd d)) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ] {S B σ : ℝ} (hσ : 0 < σ) (hB : 0 ≤ B)
    (hνS : ν (closedBall (0 : Rd d) S)ᶜ = 0) (hμS : μ (closedBall (0 : Rd d) S)ᶜ = 0)
    (hνB : ∀ z : Rd d, ∀ r : ℝ, 0 < r → r ≤ 1 / 2 → (ν (closedBall z r)).toReal ≤ B * r ^ σ)
    (hμB : ∀ z : Rd d, ∀ r : ℝ, 0 < r → r ≤ 1 / 2 → (μ (closedBall z r)).toReal ≤ B * r ^ σ) :
    ‖frameDiffVec d ν μ‖ ^ 2 = HigherDimLFPP.logCov ν μ ν μ := by
  have hP := logPairable_pair ν μ hσ hB hνS hμS hνB hμB
  obtain ⟨-, -, h⟩ := HigherDimLFPP.scaleCov_eq_logCov (HigherDimLFPP.isLFPPKernel_bumpKernel d)
    (by rw [probReal_univ, probReal_univ]) (by rw [probReal_univ, probReal_univ]) hP
  rw [← real_inner_self_eq_norm_sq, ← h]
  rfl

/-- `∫ e_j dν − ∫ e_j dμ = ⟪w_j, w_{ν−μ}⟫`. -/
theorem integral_frameE_sub_eq_inner (hd : 2 ≤ d) [NeZero d] (ν μ : Measure (Rd d))
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] {S B σ : ℝ} (hσ : 0 < σ) (hB : 0 ≤ B)
    (hνS : ν (closedBall (0 : Rd d) S)ᶜ = 0) (hμS : μ (closedBall (0 : Rd d) S)ᶜ = 0)
    (hνB : ∀ z : Rd d, ∀ r : ℝ, 0 < r → r ≤ 1 / 2 → (ν (closedBall z r)).toReal ≤ B * r ^ σ)
    (hμB : ∀ z : Rd d, ∀ r : ℝ, 0 < r → r ≤ 1 / 2 → (μ (closedBall z r)).toReal ≤ B * r ^ σ)
    (j : ℕ) :
    ∫ x, frameE d j x ∂ν - ∫ x, frameE d j x ∂μ =
      ⟪gramVec ⇑(frameGS d j), frameDiffVec d ν μ⟫ := by
  have hPν := frame_logPairable_posM hd (frameGS d j) ν hσ hB hνS hνB
  have hPμ := frame_logPairable_posM hd (frameGS d j) μ hσ hB hμS hμB
  have hP := logPairable_posM_pair (frameGS d j) ν μ hσ hB hνS hμS hνB hμB
  obtain ⟨M, D, hψ⟩ := exists_isBddSupp_testOn (frameGS d j)
  have := isFiniteMeasure_posM hψ
  have := isFiniteMeasure_posM hψ.neg
  obtain ⟨-, -, h⟩ := HigherDimLFPP.scaleCov_eq_logCov (HigherDimLFPP.isLFPPKernel_bumpKernel d)
    (posM_real_univ_eq hψ (integral_frameGS j)) (by rw [probReal_univ, probReal_univ]) hP
  rw [frameE, integral_framePot_eq_logCov _ ν hPν, integral_framePot_eq_logCov _ μ hPμ,
    ← logCov_sub_right, ← h]
  rfl

/-- **Bessel's inequality for a difference of measures** (G (2.5) as used in Lemma 4.3; the corrected form of PLAN-G's
`frame_bessel_sub`, stated for the frame vectors `frameE d` of HigherDimLQGContinuity's construction): for two
probability measures supported in a ball with a common Hölder ball bound,
`Σ_{j<n} (∫ e_j dν − ∫ e_j dμ)² ≤ logCov ν μ ν μ`. -/
theorem frame_bessel_sub_frameE (hd : 2 ≤ d) [NeZero d] (ν μ : Measure (Rd d)) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ] {S B σ : ℝ} (hσ : 0 < σ) (hB : 0 ≤ B)
    (hνS : ν (closedBall (0 : Rd d) S)ᶜ = 0) (hμS : μ (closedBall (0 : Rd d) S)ᶜ = 0)
    (hνB : ∀ z : Rd d, ∀ r : ℝ, 0 < r → r ≤ 1 / 2 → (ν (closedBall z r)).toReal ≤ B * r ^ σ)
    (hμB : ∀ z : Rd d, ∀ r : ℝ, 0 < r → r ≤ 1 / 2 → (μ (closedBall z r)).toReal ≤ B * r ^ σ)
    (n : ℕ) :
    ∑ j ∈ Finset.range n, (∫ x, frameE d j x ∂ν - ∫ x, frameE d j x ∂μ) ^ 2 ≤
      HigherDimLFPP.logCov ν μ ν μ := by
  classical
  set wν := frameDiffVec d ν μ with hwν
  let w : ℕ → HigherDimLFPP.WN d := fun j => gramVec ⇑(frameGS d j)
  have hinner : ∀ j, ∫ x, frameE d j x ∂ν - ∫ x, frameE d j x ∂μ = ⟪w j, wν⟫ := fun j =>
    integral_frameE_sub_eq_inner hd ν μ hσ hB hνS hμS hνB hμB j
  -- vectors with `c_j = 0` vanish
  have hzero : ∀ j, frameC d j ≠ 1 → w j = 0 := by
    intro j hj
    have hc : frameC d j = 0 := (frameC_mem j).resolve_right hj
    have h := inner_gramVec_frameGS (d := d) j j
    rw [ite_eq_left rfl, hc] at h
    exact inner_self_eq_zero.1 h
  -- Bessel's inequality for the orthonormal subfamily
  let J := {j : ℕ // frameC d j = 1}
  have hON : Orthonormal ℝ fun j : J => w j.1 := by
    rw [orthonormal_iff_ite]
    intro i j
    have h := inner_gramVec_frameGS (d := d) i.1 j.1
    by_cases hij : i = j
    · rw [ite_eq_left hij, hij]
      have h' := inner_gramVec_frameGS (d := d) j.1 j.1
      rw [ite_eq_left rfl, j.2] at h'
      exact h'
    · have hne : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
      rw [ite_eq_right hij]
      rw [ite_eq_right hne] at h
      exact h
  have hbes := hON.sum_inner_products_le wν (s := (Finset.range n).subtype fun j => frameC d j = 1)
  have hsum : ∑ j ∈ Finset.range n, (∫ x, frameE d j x ∂ν - ∫ x, frameE d j x ∂μ) ^ 2 =
      ∑ j ∈ (Finset.range n).subtype (fun j => frameC d j = 1), ‖⟪w j.1, wν⟫‖ ^ 2 := by
    rw [Finset.sum_subtype_eq_sum_filter (fun j => ‖⟪w j, wν⟫‖ ^ 2)]
    rw [Finset.sum_filter_of_ne]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [hinner, Real.norm_eq_abs, sq_abs]
    · intro j _ hj
      by_contra hc
      exact hj (by rw [hzero j hc, inner_zero_left, norm_zero, sq, mul_zero])
  rw [hsum]
  refine hbes.trans (le_of_eq ?_)
  exact norm_frameDiffVec_sq ν μ hσ hB hνS hμS hνB hμB

/-- **PLAN-G's `frame_bessel_sub`, for the frames with vectors `frameE d`** (the frame of
`exists_pairingFrame_frameE`); the plan's hypotheses are kept verbatim (`1 ≤ S`, `σ < 1` are not needed). -/
theorem frame_bessel_sub_of_e_eq (hd : 2 ≤ d) [NeZero d] (F : PairingFrame d) (hF : F.e = frameE d)
    (ν μ : Measure (Rd d)) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] {S B σ : ℝ} (hS : 1 ≤ S)
    (hB : 1 ≤ B) (hσ : 0 < σ) (hσ1 : σ < 1)
    (hνS : ν (Metric.closedBall 0 S)ᶜ = 0) (hμS : μ (Metric.closedBall 0 S)ᶜ = 0)
    (hνB : ∀ z r, 0 < r → r ≤ 1 / 2 → (ν (Metric.closedBall z r)).toReal ≤ B * r ^ σ)
    (hμB : ∀ z r, 0 < r → r ≤ 1 / 2 → (μ (Metric.closedBall z r)).toReal ≤ B * r ^ σ) (n : ℕ) :
    ∑ j ∈ Finset.range n, (∫ x, F.e j x ∂ν - ∫ x, F.e j x ∂μ) ^ 2 ≤ HigherDimLFPP.logCov ν μ ν μ := by
  have _ := hS
  have _ := hσ1
  rw [hF]
  exact frame_bessel_sub_frameE hd ν μ hσ (by linarith) hνS hμS hνB hμB n

/-- **A pairing frame with vectors `frameE d` exists in every `d ≥ 2`** (PG-FR's `exists_pairingFrame_two_le`, i.e. the
proof of HDC's `exists_pairingFrame` with `2 ≤ d`, keeping the frame vectors). -/
theorem exists_pairingFrame_frameE (hd : 2 ≤ d) [NeZero d] : ∃ F : PairingFrame d, F.e = frameE d := by
  have hd1 : 1 ≤ d := by omega
  have hspec := normLGFLaw_spec d hd
  have := hspec.1
  obtain ⟨hGm, T₀, hT₀m, hT₀⟩ := exists_frameInv (d := d) hd1
  set good : Set GaussianLQG.Coord := frameProj d ⁻¹' (frameCoord d '' frameGood d) with hgood_def
  set T : GaussianLQG.Coord → DistRd d := fun ω => T₀ (frameProj d ω) with hT_def
  have hTm : Measurable T := hT₀m.comp measurable_frameProj
  have hlaw : GaussianLQG.stdP.map T = (normLGFLaw d).map id := by
    rw [show T = T₀ ∘ frameProj d from rfl, ← Measure.map_map hT₀m measurable_frameProj,
      ← map_frameCoord_normLGFLaw hd, Measure.map_map hT₀m measurable_frameCoord]
    refine Measure.map_congr ?_
    filter_upwards [ae_mem_frameGood hd] with g hg
    exact hT₀ g hg
  have hgood_meas : MeasurableSet good := measurable_frameProj hGm
  have hgood : GaussianLQG.stdP good = 1 := by
    have e1 : GaussianLQG.stdP good =
        (GaussianLQG.stdP.map (frameProj d)) (frameCoord d '' frameGood d) :=
      (Measure.map_apply measurable_frameProj hGm).symm
    rw [e1, ← map_frameCoord_normLGFLaw hd, Measure.map_apply measurable_frameCoord hGm]
    refine le_antisymm prob_le_one ?_
    rw [← normLGFLaw_frameGood hd]
    exact measure_mono (subset_preimage_image _ _)
  have hshift : ∀ ω ∈ good, ∀ v : ℕ →₀ ℝ, GaussianLQG.shiftBy ω v ∈ good ∧
      T (GaussianLQG.shiftBy ω v) = addFun (T ω) (frameFunRd (frameE d) v) := by
    intro ω hω v
    obtain ⟨g, hg, hgω⟩ := hω
    have hTω : T ω = g := by
      show T₀ (frameProj d ω) = g
      rw [← hgω, hT₀ g hg]
    have hg' := addFun_frameE_mem_frameGood hg v
    have hc : frameCoord d (addFun g (frameFunRd (frameE d) v)) =
        frameProj d (GaussianLQG.shiftBy ω v) := by
      rw [frameCoord_addFun_frameE, hgω, GaussianLQG.shiftBy, frameProj_add]
    refine ⟨⟨_, hg', hc⟩, ?_⟩
    show T₀ (frameProj d (GaussianLQG.shiftBy ω v)) = _
    rw [← hc, hT₀ _ hg', hTω]
  exact ⟨{ e := frameE d
           bdd := fun j => exists_abs_framePot_le (frameGS d j) (integral_frameGS j)
           T := T
           measurable_T := hTm
           normalized := frame_isNormalizedLGF_of_map_eq hTm hspec.2.1 hlaw
           good := good
           measurableSet_good := hgood_meas
           ae_good := (prob_compl_eq_zero_iff hgood_meas).2 hgood
           shift_mem := fun ω hω v => (hshift ω hω v).1
           shift := fun ω hω v => (hshift ω hω v).2
           Cb := frameCb d
           one_le_Cb := one_le_frameCb d
           bessel := fun ν _ S B σ hS hB hσ _ hsupp hball n =>
             frame_bessel hd ν hS hB hσ hsupp hball n }, rfl⟩

/-- **Consumer form (every `d ≥ 2`)**: a pairing frame exists whose vectors satisfy Bessel's inequality for differences
of compactly supported, Hölder ball-bounded probability measures, with constant one against `logCov ν μ ν μ`. -/
theorem exists_pairingFrame_bessel_sub (hd : 2 ≤ d) : ∃ F : PairingFrame d,
    ∀ (ν μ : Measure (Rd d)) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] {S B σ : ℝ}, 0 < σ → 0 ≤ B →
      ν (Metric.closedBall 0 S)ᶜ = 0 → μ (Metric.closedBall 0 S)ᶜ = 0 →
      (∀ z r, 0 < r → r ≤ 1 / 2 → (ν (Metric.closedBall z r)).toReal ≤ B * r ^ σ) →
      (∀ z r, 0 < r → r ≤ 1 / 2 → (μ (Metric.closedBall z r)).toReal ≤ B * r ^ σ) → ∀ n : ℕ,
      ∑ j ∈ Finset.range n, (∫ x, F.e j x ∂ν - ∫ x, F.e j x ∂μ) ^ 2 ≤ HigherDimLFPP.logCov ν μ ν μ := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨F, hF⟩ := exists_pairingFrame_frameE hd
  refine ⟨F, fun ν μ _ _ S B σ hσ hB hνS hμS hνB hμB n => ?_⟩
  rw [hF]
  exact frame_bessel_sub_frameE hd ν μ hσ hB hνS hμS hνB hμB n

end SmallParameterAllDim.G
