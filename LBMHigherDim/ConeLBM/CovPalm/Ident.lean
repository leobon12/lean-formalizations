import LBMHigherDim.ConeLBM.Covariant.Reduce

/-!
# Lemma L6.5 (b) for the covariant functional, deterministic part (blueprint L6, Lemma L6.5 (b))

LBM-CLBM4's `covLim μs` (`Covariant/LocGMC.lean`) averages the vague limits of the windowed sequences `winCut y j · μ_k` over
all windows. Here: **if `μ_k → ν` vaguely off the origin** (against every `ψ ∈ C_c` with `0 ∉ tsupport ψ`), `ν` locally finite
and without atoms, then **`covLim μs = ν`** (`covLim_of_tendsto_off`). No convergence at `0` is assumed:

* a window avoiding `0` converges, with limit `winCut · ν` (`isVagueLimitSeq_locSeq_off`);
* a convergent window through `0` has limit `winCut · ν` off `0` (`restrict_compl_of_isVagueLimitSeq_locSeq`, by Version's
  `eq_of_integral_originCut_eq`), so it can only add an atom at `0`;
* the window weight is positive and finite off `0`, so the glued limit is `ν` off `0`; the atom at `0`, if any, is removed by
  `atomFree`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

namespace LBMHigherDim

open HigherDimLQGMetric GMCTilings
open HigherDimLFPP (Rd)

variable {d : ℕ}

theorem tsupport_winCut_subset (y : Rd d) (j : ℕ) : tsupport (winCut y j) ⊆ closedBall y ((2 : ℝ)⁻¹ ^ j) := by
  refine closure_minimal (fun x hx => ?_) isClosed_closedBall
  rw [mem_closedBall, dist_eq_norm]
  by_contra h
  exact hx (winCut_eq_zero (le_of_lt (not_le.1 h)))

theorem tsupport_winCut_subset_compl {y : Rd d} {j : ℕ} (hy : (2 : ℝ)⁻¹ ^ j < ‖y‖) :
    tsupport (winCut y j) ⊆ {0}ᶜ := by
  refine (tsupport_winCut_subset y j).trans fun x hx => ?_
  rw [mem_compl_singleton_iff]
  rintro rfl
  rw [mem_closedBall, dist_eq_norm, zero_sub, norm_neg] at hx
  linarith

theorem lintegral_originCut_lt_top (μ : Measure (Rd d)) [IsLocallyFiniteMeasure μ] (j N : ℕ) :
    ∫⁻ x in ball 0 N, ENNReal.ofReal (originCut j x) ∂μ < ⊤ := by
  calc ∫⁻ x in ball 0 N, ENNReal.ofReal (originCut j x) ∂μ ≤ ∫⁻ _ in ball (0 : Rd d) N, 1 ∂μ :=
        lintegral_mono fun x => ENNReal.ofReal_le_one.2 (originCut_le_one j x)
    _ = μ (ball 0 N) := by rw [setLIntegral_const, one_mul]
    _ < ⊤ := measure_ball_lt_top

section Off

variable {μs : ℕ → Measure (Rd d)} {ν : Measure (Rd d)} [IsLocallyFiniteMeasure ν]
  (hconv : ∀ ψ : Rd d → ℝ, Continuous ψ → HasCompactSupport ψ → tsupport ψ ⊆ {0}ᶜ →
    Tendsto (fun k => ∫ x, ψ x ∂(μs k)) atTop (𝓝 (∫ x, ψ x ∂ν)))
include hconv

/-- A window avoiding the origin converges, with limit `winCut · ν`. -/
theorem isVagueLimitSeq_locSeq_off {y : Rd d} {j : ℕ} (hy : (2 : ℝ)⁻¹ ^ j < ‖y‖) :
    IsVagueLimitSeq (locSeq μs y j) (ν.withDensity fun x => ENNReal.ofReal (winCut y j x)) := by
  refine ⟨IsLocallyFiniteMeasure.withDensity_ofReal (continuous_winCut y j), fun ψ hψ hψc => ?_⟩
  have hsub : tsupport (fun x => winCut y j x * ψ x) ⊆ {0}ᶜ :=
    (tsupport_mul_subset_left).trans (tsupport_winCut_subset_compl hy)
  have h := hconv (fun x => winCut y j x * ψ x) ((continuous_winCut y j).mul hψ) hψc.mul_left hsub
  rw [integral_withDensity_ofReal_cont (continuous_winCut y j) (winCut_nonneg y j)]
  refine h.congr fun k => ?_
  rw [locSeq, integral_withDensity_ofReal_cont (continuous_winCut y j) (winCut_nonneg y j)]

/-- A convergent window has limit `winCut · ν` off the origin. -/
theorem restrict_compl_of_isVagueLimitSeq_locSeq (hν0 : ν {0} = 0) {y : Rd d} {j : ℕ} {lim : Measure (Rd d)}
    (hlim : IsVagueLimitSeq (locSeq μs y j) lim) :
    lim.restrict {0}ᶜ = ν.withDensity fun x => ENNReal.ofReal (winCut y j x) := by
  have := hlim.1
  have hW : IsLocallyFiniteMeasure (ν.withDensity fun x => ENNReal.ofReal (winCut y j x)) :=
    IsLocallyFiniteMeasure.withDensity_ofReal (continuous_winCut y j)
  refine eq_of_integral_originCut_eq ?_ ?_ (lintegral_originCut_lt_top _) (lintegral_originCut_lt_top _) ?_
  · rw [Measure.restrict_apply (measurableSet_singleton 0)]
    simp
  · rw [withDensity_apply _ (measurableSet_singleton 0), Measure.restrict_eq_zero.2 hν0, lintegral_zero_measure]
  · intro i n k
    set f : Rd d → ℝ := fun x => vagueFam d n k x * originCut i x with hf
    have hfc : Continuous f := (continuous_vagueFam n k).mul (continuous_originCut i)
    have hfs : HasCompactSupport f := (hasCompactSupport_vagueFam n k).mul_right
    have h0 : ∀ x ∉ ({0}ᶜ : Set (Rd d)), f x = 0 := by
      intro x hx
      rw [notMem_compl_iff, mem_singleton_iff] at hx
      subst hx
      simp [hf, originCut_zero]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero h0,
      integral_withDensity_ofReal_cont (continuous_winCut y j) (winCut_nonneg y j)]
    have hsub : tsupport (fun x => winCut y j x * f x) ⊆ {0}ᶜ :=
      (tsupport_mul_subset_right).trans ((tsupport_mul_subset_right).trans (tsupport_originCut_subset i))
    have h1 := hconv (fun x => winCut y j x * f x) ((continuous_winCut y j).mul hfc) hfs.mul_left hsub
    have h2 := hlim.2 f hfc hfs
    refine tendsto_nhds_unique h2 (h1.congr fun k' => ?_)
    rw [locSeq, integral_withDensity_ofReal_cont (continuous_winCut y j) (winCut_nonneg y j)]

end Off

section Main

variable {μs : ℕ → Measure (Rd d)}

theorem measurable_winWeight_of (hgood : ∀ j, MeasurableSet (winGood μs j)) : Measurable (winWeight μs) := by
  unfold winWeight
  refine Measurable.ennreal_tsum fun j => ?_
  have h : Measurable fun p : Rd d × Rd d => (winGood μs j).indicator (fun y => ENNReal.ofReal (winCut y j p.2)) p.1 := by
    have e : (fun p : Rd d × Rd d => (winGood μs j).indicator (fun y => ENNReal.ofReal (winCut y j p.2)) p.1) =
        (Prod.fst ⁻¹' winGood μs j).indicator fun p => ENNReal.ofReal (winCut p.1 j p.2) := by
      funext p
      by_cases hp : p.1 ∈ winGood μs j
      · rw [indicator_of_mem hp, indicator_of_mem (show p ∈ Prod.fst ⁻¹' winGood μs j from hp)]
      · rw [indicator_of_notMem hp, indicator_of_notMem (show p ∉ Prod.fst ⁻¹' winGood μs j from hp)]
    rw [e]
    exact ((continuous_winCut_uncurry j).measurable.ennreal_ofReal).indicator (measurable_fst (hgood j))
  exact h.lintegral_prod_left'

theorem winWeight_le (x : Rd d) : winWeight μs x ≤ winConst d := by
  unfold winWeight winConst
  refine ENNReal.tsum_le_tsum fun j => ?_
  rw [← lintegral_winCut j x]
  exact lintegral_mono fun y => indicator_le_self _ _ y

theorem winWeight_lt_top (x : Rd d) : winWeight μs x < ⊤ := (winWeight_le x).trans_lt winConst_lt_top

/-- Off the origin, the windows avoiding it have positive weight. -/
theorem winWeight_pos_of_off (hd : 1 ≤ d)
    (hoff : ∀ (y : Rd d) (j : ℕ), (2 : ℝ)⁻¹ ^ j < ‖y‖ → y ∈ winGood μs j) {x : Rd d} (hx : x ≠ 0) : 0 < winWeight μs x := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (show 0 < ‖x‖ / 4 by positivity) (show (2 : ℝ)⁻¹ < 1 by norm_num)
  set r : ℝ := (2 : ℝ)⁻¹ ^ j with hr
  have hr0 : 0 < r := by positivity
  refine lt_of_lt_of_le ?_ (ENNReal.le_tsum j)
  have hsub : (ball x (r / 2)).indicator (fun _ => ENNReal.ofReal (r / 2)) ≤
      (winGood μs j).indicator fun y => ENNReal.ofReal (winCut y j x) := by
    intro y
    by_cases hy : y ∈ ball x (r / 2)
    · rw [indicator_of_mem hy]
      rw [mem_ball, dist_eq_norm] at hy
      have hyn : r < ‖y‖ := by
        have := norm_sub_norm_le x y
        rw [norm_sub_rev] at hy
        have h2 : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := norm_sub_norm_le x y
        rw [norm_sub_rev] at h2
        linarith
      rw [indicator_of_mem (hoff y j hyn)]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [winCut]
      rw [norm_sub_rev] at hy
      exact le_max_of_le_left (by rw [← hr]; linarith)
    · rw [indicator_of_notMem hy]
      exact bot_le
  refine lt_of_lt_of_le ?_ (lintegral_mono hsub)
  rw [lintegral_indicator_const measurableSet_ball]
  exact ENNReal.mul_pos (by simpa using half_pos hr0) (measure_ball_pos _ _ (half_pos hr0)).ne'

/-- **Lemma L6.5 (b), deterministic part**: if `μ_k → ν` vaguely off the origin, `ν` is locally finite without atoms, and the
window limits are measurable, then `covLim μs = ν`. -/
theorem covLim_of_tendsto_off (hd : 1 ≤ d) (hmeas : ∀ j, Measurable fun y => locLim μs y j)
    (hgood : ∀ j, MeasurableSet (winGood μs j)) {ν : Measure (Rd d)} [IsLocallyFiniteMeasure ν]
    (hatom : ∀ x, ν {x} = 0)
    (hconv : ∀ ψ : Rd d → ℝ, Continuous ψ → HasCompactSupport ψ → tsupport ψ ⊆ {0}ᶜ →
      Tendsto (fun k => ∫ x, ψ x ∂(μs k)) atTop (𝓝 (∫ x, ψ x ∂ν))) :
    covLim μs = ν := by
  have hν0 : ν {0} = 0 := hatom 0
  have hoff : ∀ (y : Rd d) (j : ℕ), (2 : ℝ)⁻¹ ^ j < ‖y‖ → y ∈ winGood μs j := fun y j hy =>
    ⟨_, isVagueLimitSeq_locSeq_off hconv hy⟩
  -- the window limits off the origin
  have hloc : ∀ y j, (locLim μs y j).restrict {0}ᶜ =
      (winGood μs j).indicator (fun y => ν.withDensity fun x => ENNReal.ofReal (winCut y j x)) y := by
    intro y j
    by_cases hy : y ∈ winGood μs j
    · rw [indicator_of_mem hy, locLim]
      exact restrict_compl_of_isVagueLimitSeq_locSeq hconv hν0 (isVagueLimitSeq_vagueLim hy)
    · rw [indicator_of_notMem hy, locLim, vagueLim_of_not hy, Measure.restrict_zero]
  have hWm := measurable_winWeight_of hgood
  -- the window average off the origin
  have hF : ∀ j, Measurable fun p : Rd d × Rd d =>
      (winGood μs j).indicator (fun y => ENNReal.ofReal (winCut y j p.2)) p.1 := by
    intro j
    have e : (fun p : Rd d × Rd d => (winGood μs j).indicator (fun y => ENNReal.ofReal (winCut y j p.2)) p.1) =
        (Prod.fst ⁻¹' winGood μs j).indicator fun p => ENNReal.ofReal (winCut p.1 j p.2) := by
      funext p
      by_cases hp : p.1 ∈ winGood μs j
      · rw [indicator_of_mem hp, indicator_of_mem (show p ∈ Prod.fst ⁻¹' winGood μs j from hp)]
      · rw [indicator_of_notMem hp, indicator_of_notMem (show p ∉ Prod.fst ⁻¹' winGood μs j from hp)]
    rw [e]
    exact ((continuous_winCut_uncurry j).measurable.ennreal_ofReal).indicator (measurable_fst (hgood j))
  have hAvg : (winAvg μs).restrict {0}ᶜ = (ν.withDensity (winWeight μs)).restrict {0}ᶜ := by
    ext A hA
    have hA' : MeasurableSet (A ∩ {0}ᶜ) := hA.inter (measurableSet_singleton 0).compl
    rw [Measure.restrict_apply hA, Measure.restrict_apply hA, withDensity_apply _ hA', winAvg,
      Measure.sum_apply _ hA']
    have hterm : ∀ j, ((volume : Measure (Rd d)).bind fun y => locLim μs y j) (A ∩ {0}ᶜ) =
        ∫⁻ x in A ∩ {0}ᶜ, (∫⁻ y, (winGood μs j).indicator (fun y => ENNReal.ofReal (winCut y j x)) y) ∂ν := by
      intro j
      rw [Measure.bind_apply hA' (hmeas j).aemeasurable]
      have e : ∀ y, locLim μs y j (A ∩ {0}ᶜ) = ∫⁻ x in A ∩ {0}ᶜ,
          (winGood μs j).indicator (fun y => ENNReal.ofReal (winCut y j x)) y ∂ν := by
        intro y
        have h1 : locLim μs y j (A ∩ {0}ᶜ) = (locLim μs y j).restrict {0}ᶜ (A ∩ {0}ᶜ) := by
          rw [Measure.restrict_apply hA', inter_assoc, inter_self]
        rw [h1, hloc]
        by_cases hy : y ∈ winGood μs j
        · rw [indicator_of_mem hy, withDensity_apply _ hA']
          simp_rw [indicator_of_mem hy]
        · rw [indicator_of_notMem hy]
          simp_rw [indicator_of_notMem hy]
          simp
      simp_rw [e]
      exact lintegral_lintegral_swap (μ := volume) (ν := ν.restrict (A ∩ {0}ᶜ)) (f := fun y x =>
        (winGood μs j).indicator (fun y => ENNReal.ofReal (winCut y j x)) y) (hF j).aemeasurable
    simp_rw [hterm]
    rw [← lintegral_tsum fun j => ((hF j).lintegral_prod_left').aemeasurable]
    rfl
  have hpos : ∀ x : Rd d, x ≠ 0 → 0 < winWeight μs x := fun x hx => winWeight_pos_of_off hd hoff hx
  -- the glued limit off the origin
  have hglue : (locGlue μs).restrict {0}ᶜ = ν := by
    ext A hA
    have hA' : MeasurableSet (A ∩ {0}ᶜ) := hA.inter (measurableSet_singleton 0).compl
    rw [Measure.restrict_apply hA, locGlue, withDensity_apply _ hA', ← Measure.restrict_restrict hA, hAvg,
      Measure.restrict_restrict hA, setLIntegral_withDensity_eq_setLIntegral_mul _ hWm
        (g := fun x => (winWeight μs x)⁻¹) hWm.inv hA']
    have e : ∫⁻ x in A ∩ {0}ᶜ, (winWeight μs * fun x => (winWeight μs x)⁻¹) x ∂ν = ∫⁻ _ in A ∩ {0}ᶜ, 1 ∂ν := by
      refine setLIntegral_congr_fun hA' fun x hx => ?_
      exact ENNReal.mul_inv_cancel (hpos x hx.2).ne' (winWeight_lt_top x).ne
    rw [e, setLIntegral_const, one_mul, ← sdiff_eq, measure_sdiff_null hν0]
  have hat : ∀ x : Rd d, x ≠ 0 → locGlue μs {x} = 0 := by
    intro x hx
    have h : (locGlue μs).restrict {0}ᶜ {x} = 0 := by rw [hglue]; exact hatom x
    rwa [Measure.restrict_apply (measurableSet_singleton x),
      inter_eq_left.2 (singleton_subset_iff.2 (mem_compl_singleton_iff.2 hx))] at h
  have hfree : atomFree (locGlue μs) = ν := by
    ext A hA
    rw [atomFree, Measure.restrict_apply hA]
    set S : Set (Rd d) := {x | locGlue μs {x} = 0} with hSdef
    have hS : {0}ᶜ ⊆ S := fun x hx => hat x hx
    rw [← measure_inter_add_sdiff (A ∩ S) (measurableSet_singleton (0 : Rd d)).compl]
    have h1 : A ∩ S ∩ {0}ᶜ = A ∩ {0}ᶜ := by rw [inter_assoc, inter_eq_right.2 hS]
    have h2 : locGlue μs (A ∩ S ∩ ({0}ᶜ)ᶜ) = 0 := by
      by_cases h0 : (0 : Rd d) ∈ S
      · refine measure_mono_null (fun x hx => ?_) h0
        have h3 : x ∉ ({0}ᶜ : Set (Rd d)) := hx.2
        rw [notMem_compl_iff] at h3
        exact h3
      · refine measure_mono_null (fun x hx => ?_) (measure_empty (μ := locGlue μs))
        have h3 : x ∉ ({0}ᶜ : Set (Rd d)) := hx.2
        rw [notMem_compl_iff, mem_singleton_iff] at h3
        exact h0 (h3 ▸ hx.1.2)
    rw [h1, sdiff_eq, h2, add_zero]
    have h4 : (locGlue μs).restrict {0}ᶜ A = ν A := by rw [hglue]
    rwa [Measure.restrict_apply hA] at h4
  rw [covLim, hfree, locFinPart, if_pos fun m => measure_ball_lt_top]

end Main

end LBMHigherDim
