import LBMHigherDim.LBM.MollKato
import LBMHigherDim.LBM.Discharge

/-!
# Theorem L2.B, part 2: the regularized measures on the canonical field (Lemma L1.20)

`isKatoPB_of_halfBound` (half-radius bounds on every `B̄(0,R)` give `𝒦_pb`), `exists_halfBound_tail` (Lemma L1.20: the
half-radius bound fails with outer probability `≤ K' C^{-q}`, uniformly in `ε ∈ (0,1]`, also for `µ`), and
`ae_isKatoPB_mollMeasure` (for each `ε ∈ (0,1]`, `µ_ε ∈ 𝒦_pb` a.s.).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- Half-radius bounds on `B̄(0, R+1)` give bounds at radii `≤ 1` on `B̄(0,R)`. -/
theorem exists_ballBound_le_one_of_half {a : ℝ} (ha : 0 ≤ a) (R : ℝ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ C' : ℝ, ∀ ν : Measure (Euc d), HalfBound ν (R + 1) C a →
      ∀ x ∈ closedBall (0 : Euc d) R, ∀ r ∈ Ioc (0 : ℝ) 1, ν (ball x r) ≤ ENNReal.ofReal (C' * r ^ a) := by
  obtain ⟨N, hN⟩ := exists_card_cover (d := d) (R + 1)
  refine ⟨max C (N * C), fun ν hb x hx r hr => ?_⟩
  have hra : 0 ≤ r ^ a := by have := hr.1.le; positivity
  rcases le_or_gt r (1 / 2) with h1 | h1
  · refine (hb x (closedBall_subset_closedBall (by linarith) hx) r ⟨hr.1, h1⟩).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hra
  · have hsub : ball x r ⊆ closedBall (0 : Euc d) (R + 1) := by
      intro v hv
      rw [mem_ball] at hv
      rw [mem_closedBall] at hx ⊢
      linarith [dist_triangle v x 0, hr.2]
    refine (measure_mono hsub).trans ((hN ν C a fun y hy => hb y hy _ ⟨by norm_num, le_rfl⟩).trans ?_)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : (1 / 2 : ℝ) ^ a ≤ r ^ a := Real.rpow_le_rpow (by norm_num) h1.le ha
    have hNC : 0 ≤ (N : ℝ) * C := by positivity
    calc (N : ℝ) * (C * (1 / 2) ^ a) = N * C * (1 / 2) ^ a := by ring
      _ ≤ N * C * r ^ a := mul_le_mul_of_nonneg_left h2 hNC
      _ ≤ max C (N * C) * r ^ a := mul_le_mul_of_nonneg_right (le_max_right _ _) hra

/-- **Half-radius bounds on every ball give `𝒦_pb`.** -/
theorem isKatoPB_of_halfBound (hd : 2 ≤ d) {ν : Measure (Euc d)} {a : ℝ} (hda : (d : ℝ) - 2 < a)
    (h : ∀ R : ℕ, ∃ C : ℝ, 0 ≤ C ∧ HalfBound ν R C a) : IsKatoPB ν := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have ha : 0 ≤ a := by linarith
  have hlf : IsLocallyFiniteMeasure ν := by
    refine ⟨fun x => ⟨ball x (1 / 2), ball_mem_nhds x (by norm_num), ?_⟩⟩
    obtain ⟨C, -, hC⟩ := h ⌈‖x‖⌉₊
    refine lt_of_le_of_lt (hC x ?_ (1 / 2) ⟨by norm_num, le_rfl⟩) ENNReal.ofReal_lt_top
    rw [mem_closedBall, dist_zero_right]; exact Nat.le_ceil _
  refine ⟨hlf, a, hda, fun R hR => ?_⟩
  obtain ⟨C, hC0, hC⟩ := h (⌈R⌉₊ + 1)
  obtain ⟨C', hC'⟩ := exists_ballBound_le_one_of_half (d := d) ha (⌈R⌉₊ : ℝ) hC0
  refine ⟨C', fun x hx r hr => hC' ν (by exact_mod_cast hC) x (closedBall_subset_closedBall (Nat.le_ceil R) hx) r hr⟩

theorem not_halfBound_subset {ν : Measure (Euc d)} {R C a : ℝ} (h : ¬ HalfBound ν R C a) :
    ∃ x : Euc d, ‖x‖ ≤ R ∧ ∃ r, 0 < r ∧ r ≤ 1 / 2 ∧ ENNReal.ofReal (C * r ^ a) < ν (ball x r) := by
  unfold HalfBound at h
  push_neg at h
  obtain ⟨x, hx, r, hr, hlt⟩ := h
  exact ⟨x, by simpa [mem_closedBall, dist_zero_right] using hx, r, hr.1, hr.2, hlt⟩

/-- **Lemma L1.20** on the canonical field: tails of the half-radius bound, uniformly in `ε ∈ (0,1]`, and for `µ`. -/
theorem exists_halfBound_tail {γ : ℝ} (hγ : Subcritical d γ) {a : ℝ}
    (ha : a < d + GMCTilings.alpha d γ ^ 2 / 2 - Real.sqrt (2 * d) * GMCTilings.alpha d γ) (R : ℕ) :
    ∃ q K' : ℝ, 0 < q ∧ 0 ≤ K' ∧ ∀ C : ℝ, 0 < C →
      (∀ ε, 0 < ε → ε ≤ 1 → normLGFLaw d {g | ¬ HalfBound (mollMeasure (GMCTilings.alpha d γ) ε g) R C a} ≤
        ENNReal.ofReal (K' * C ^ (-q))) ∧
      normLGFLaw d {g | ¬ HalfBound (lbmGMC d γ g) R C a} ≤ ENNReal.ofReal (K' * C ^ (-q)) := by
  have hd := hγ.two_le
  have := isProbabilityMeasure_normLGFLaw hd
  have hn := isNormalizedLGF_normLGFLaw hd
  have hα := hγ.alpha_pos
  have hgmc := isGMCOf_canonGMC'' hd hα hγ.alpha_lt_sqrt hn
  have hX := isLogCorrFamily_sphereAvg (momFieldFacts hd) hn (GMCTilings.alpha d γ)
  have hμ := isGMCLimitOf_canonGMC hgmc
  have hβ : 0 < GMCTilings.alpha d γ ^ 2 := by positivity
  have heq : Real.sqrt (2 * d * GMCTilings.alpha d γ ^ 2) = Real.sqrt (2 * d) * GMCTilings.alpha d γ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hα.le]
  obtain ⟨q, K', hq, hK', h⟩ := hμ.uniformBallBound hX
    (fun g => isLocallyFiniteMeasure_canonGMC hd (GMCTilings.alpha d γ) (id g)) hβ hγ.alpha_sq_lt_two_mul
    (a := a) (by rw [heq]; exact ha) R
  refine ⟨q, K', hq, hK', fun C hC => ⟨fun ε hε hε1 => ?_, ?_⟩⟩
  · exact (measure_mono fun g hg => not_halfBound_subset hg).trans ((h C hC).1 ε hε hε1)
  · exact (measure_mono fun g hg => not_halfBound_subset hg).trans (h C hC).2

theorem tendsto_ofReal_rpow_neg {q K' : ℝ} (hq : 0 < q) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (K' * ((n : ℝ) + 1) ^ (-q))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have h2 := ((tendsto_rpow_neg_atTop hq).comp h1).const_mul K'
  rw [mul_zero] at h2
  simpa using ENNReal.tendsto_ofReal h2

/-- **For each `ε ∈ (0,1]`, a.s. `µ_ε ∈ 𝒦_pb`.** -/
theorem ae_isKatoPB_mollMeasure {γ : ℝ} (hγ : Subcritical d γ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ᵐ g ∂(normLGFLaw d), IsKatoPB (mollMeasure (GMCTilings.alpha d γ) ε g) := by
  have hd := hγ.two_le
  obtain ⟨a, ha1, ha2⟩ := exists_between hγ.sub_two_lt_aAlpha
  have hR : ∀ R : ℕ, ∀ᵐ g ∂(normLGFLaw d), ∃ C : ℝ, 0 ≤ C ∧ HalfBound (mollMeasure (GMCTilings.alpha d γ) ε g) R C a := by
    intro R
    obtain ⟨q, K', hq, -, h⟩ := exists_halfBound_tail hγ ha2 R
    rw [ae_iff]
    refine le_antisymm (ge_of_tendsto (tendsto_ofReal_rpow_neg (K' := K') hq) (Eventually.of_forall fun n => ?_)) bot_le
    refine (measure_mono fun g hg => ?_).trans ((h ((n : ℝ) + 1) (by positivity)).1 ε hε hε1)
    simp only [Set.mem_ofPred_eq, not_exists, not_and] at hg ⊢
    exact hg _ (by positivity)
  filter_upwards [ae_all_iff.2 hR] with g hg
  exact isKatoPB_of_halfBound hd ha1 hg

/-- `∫ ψ dµ_ε = ∫ ψ(x) ε^{α²/2} e^{α g_ε(x)} dx` (the integrand of Definition L0.5). -/
theorem integral_mollMeasure (α ε : ℝ) (hε : 0 ≤ ε) (g : DistRd d) (ψ : Euc d → ℝ) :
    ∫ x, ψ x ∂(mollMeasure α ε g) = ∫ x, ψ x * (ε ^ (α ^ 2 / 2) * Real.exp (α * sphereAvg g ε x)) := by
  unfold mollMeasure
  have hm : Measurable fun y : Euc d => ENNReal.ofReal (mollDensity α ε g y) :=
    (Measurable.comp (g := fun p : DistRd d × Euc d => mollDensity α ε p.1 p.2) (f := fun y => (g, y))
      (measurable_mollDensity_uncurry α ε) (measurable_const.prodMk measurable_id)).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (mollDensity_nonneg α ε hε x), mul_comm]
  rfl

/-- The integral of a kernel section over `B(0,R)` moves by at most `η'·ν(B̄(0,R))`. -/
theorem abs_integral_farKernel_sub_le {ν : Measure (Euc d)} {R δ : ℝ} (hfin : ν (closedBall (0 : Euc d) R) ≠ ⊤)
    (hc : Continuous fun p : Euc d × Euc d => PCAF.farKernel R δ p.1 p.2) {y y' : Euc d} {η' : ℝ} (hη' : 0 ≤ η')
    (hyy : ∀ z, |PCAF.farKernel R δ y z - PCAF.farKernel R δ y' z| ≤ η') :
    |∫ z, PCAF.farKernel R δ y z ∂ν - ∫ z, PCAF.farKernel R δ y' z ∂ν| ≤ η' * (ν (closedBall (0 : Euc d) R)).toReal := by
  obtain ⟨K, hK⟩ := (PCAF.hasCompactSupport_farKernel (d := d) R δ).exists_bound_of_continuous hc
  have hcs : ∀ w : Euc d, Continuous fun z => PCAF.farKernel R δ w z := fun w =>
    Continuous.comp (g := fun p : Euc d × Euc d => PCAF.farKernel R δ p.1 p.2) (f := fun z => (w, z)) hc
      (continuous_const.prodMk continuous_id)
  have hzero : ∀ w z, z ∉ closedBall (0 : Euc d) R → PCAF.farKernel R δ w z = 0 := fun w z hz =>
    PCAF.farKernel_eq_zero fun h => hz (ball_subset_closedBall h.2)
  have hIK : Integrable ((closedBall (0 : Euc d) R).indicator fun _ => K) ν :=
    (integrableOn_const (C := K) hfin).integrable_indicator measurableSet_closedBall
  have hint : ∀ w : Euc d, Integrable (fun z => PCAF.farKernel R δ w z) ν := by
    intro w
    refine Integrable.mono' hIK (hcs w).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ closedBall (0 : Euc d) R
    · rw [indicator_of_mem hz]; exact hK (w, z)
    · rw [indicator_of_notMem hz, hzero w z hz, norm_zero]
  rw [← integral_sub (hint y) (hint y')]
  have hIη : Integrable ((closedBall (0 : Euc d) R).indicator fun _ => η') ν :=
    (integrableOn_const (C := η') hfin).integrable_indicator measurableSet_closedBall
  calc |∫ z, (PCAF.farKernel R δ y z - PCAF.farKernel R δ y' z) ∂ν|
      ≤ ∫ z, (closedBall (0 : Euc d) R).indicator (fun _ => η') z ∂ν := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le hIη (Eventually.of_forall fun z => ?_)
        by_cases hz : z ∈ closedBall (0 : Euc d) R
        · rw [indicator_of_mem hz, Real.norm_eq_abs]; exact hyy z
        · rw [indicator_of_notMem hz, hzero y z hz, hzero y' z hz, sub_self, norm_zero]
    _ = η' * (ν (closedBall (0 : Euc d) R)).toReal := by
        rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, mul_comm, Measure.real]

/-- **The far parts are uniformly close in probability** (on the half-bound events), as `ε → 0`. -/
theorem tendsto_far_not_close {γ : ℝ} (hγ : Subcritical d γ) {R δ η : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hη : 0 < η)
    {C a : ℝ} (hC : 0 ≤ C) :
    Tendsto (fun ε => normLGFLaw d {g | HalfBound (mollMeasure (GMCTilings.alpha d γ) ε g) (R + 2) C a ∧
      HalfBound (lbmGMC d γ g) (R + 2) C a ∧
      ¬ ∀ y, |∫ z, PCAF.farKernel R δ y z ∂(mollMeasure (GMCTilings.alpha d γ) ε g) -
        ∫ z, PCAF.farKernel R δ y z ∂(lbmGMC d γ g)| ≤ η}) (𝓝[>] 0) (𝓝 0) := by
  have hd := hγ.two_le
  have := isProbabilityMeasure_normLGFLaw hd
  have hn := isNormalizedLGF_normLGFLaw hd
  have hG := greenBallFacts hd
  have hc := PCAF.continuous_farKernel hG hR hδ
  set k := PCAF.farKernel (d := d) R δ with hkdef
  have hcs : ∀ w : Euc d, Continuous fun z => k w z := fun w =>
    Continuous.comp (g := fun p : Euc d × Euc d => k p.1 p.2) (f := fun z => (w, z)) hc
      (continuous_const.prodMk continuous_id)
  have hzero : ∀ w z, ¬ (w ∈ ball (0 : Euc d) R ∧ z ∈ ball (0 : Euc d) R) → k w z = 0 := fun w z h =>
    PCAF.farKernel_eq_zero h
  have hcpt : ∀ w : Euc d, HasCompactSupport fun z => k w z := fun w =>
    HasCompactSupport.intro (isCompact_closedBall (0 : Euc d) R) fun z hz =>
      hzero w z fun h => hz (ball_subset_closedBall h.2)
  obtain ⟨N, hN⟩ := exists_card_cover (d := d) (R + 2)
  set m : ℝ := N * (C * (1 / 2) ^ a) with hm
  have hm0 : 0 ≤ m := by positivity
  have hmass : ∀ ν : Measure (Euc d), HalfBound ν (R + 2) C a →
      ν (closedBall (0 : Euc d) R) ≠ ⊤ ∧ (ν (closedBall (0 : Euc d) R)).toReal ≤ m := by
    intro ν hb
    have h1 : ν (closedBall (0 : Euc d) R) ≤ ENNReal.ofReal m := by
      refine (measure_mono (closedBall_subset_closedBall (by linarith))).trans
        ((hN ν C a fun x hx => hb x hx _ ⟨by norm_num, le_rfl⟩).trans (le_of_eq ?_))
      rw [hm, ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
    exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1, ENNReal.toReal_le_of_le_ofReal hm0 h1⟩
  set η' : ℝ := η / (3 * (m + 1)) with hη'def
  have hη' : 0 < η' := by positivity
  have hη'm : η' * m ≤ η / 3 := by
    rw [hη'def, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have huc : UniformContinuous fun p : Euc d × Euc d => k p.1 p.2 :=
    (PCAF.hasCompactSupport_farKernel R δ).uniformContinuous_of_continuous hc
  obtain ⟨δ', hδ', hδ'k⟩ := Metric.uniformContinuous_iff.1 huc η' hη'
  obtain ⟨t, hts, htf, hcov⟩ := finite_cover_balls_of_compact (isCompact_closedBall (0 : Euc d) R) hδ'
  have hgmc := isGMCOf_canonGMC'' hd hγ.alpha_pos hγ.alpha_lt_sqrt hn
  set S : Euc d → ℝ → Set (DistRd d) := fun y ε => {g | η / 3 ≤ |∫ z, k y z ∂(mollMeasure (GMCTilings.alpha d γ) ε g) -
    ∫ z, k y z ∂(lbmGMC d γ g)|} with hSdef
  have hpt : ∀ y, Tendsto (fun ε => normLGFLaw d (S y ε)) (𝓝[>] 0) (𝓝 0) := by
    intro y
    have hψ := hgmc (fun z => k y z) (hcs y) (hcpt y) (subset_univ _)
    rw [tendstoInMeasure_iff_dist] at hψ
    refine (hψ (η / 3) (by positivity)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    congr 1
    ext g
    simp only [hSdef, Set.mem_ofPred_eq, Real.dist_eq, integral_mollMeasure _ ε (le_of_lt hε), id]
    rfl
  have hsum : Tendsto (fun ε => ∑ y ∈ htf.toFinset, normLGFLaw d (S y ε)) (𝓝[>] 0) (𝓝 0) := by
    have := tendsto_finset_sum htf.toFinset fun y _ => hpt y
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le) fun ε => ?_
  refine (measure_mono ?_).trans (measure_biUnion_finset_le htf.toFinset fun y => S y ε)
  rintro g ⟨hb1, hb2, hnot⟩
  by_contra hcon
  simp only [mem_iUnion, Set.Finite.mem_toFinset, not_exists, not_and] at hcon
  apply hnot
  intro y
  by_cases hy : y ∈ closedBall (0 : Euc d) R
  · obtain ⟨yi, hyi, hdist⟩ : ∃ yi ∈ t, y ∈ ball yi δ' := by
      have := hcov hy; simpa only [mem_iUnion, exists_prop] using this
    have hclose : ∀ z, |k y z - k yi z| ≤ η' := by
      intro z
      have := hδ'k (a := (y, z)) (b := (yi, z)) (by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hdist)
      rw [Real.dist_eq] at this; exact this.le
    obtain ⟨hf1, hm1⟩ := hmass _ hb1
    obtain ⟨hf2, hm2⟩ := hmass _ hb2
    have e1 := abs_integral_farKernel_sub_le hf1 hc hη'.le hclose
    have e2 := abs_integral_farKernel_sub_le hf2 hc hη'.le hclose
    have e3 : |∫ z, k yi z ∂(mollMeasure (GMCTilings.alpha d γ) ε g) - ∫ z, k yi z ∂(lbmGMC d γ g)| < η / 3 := by
      have := hcon yi hyi
      simp only [hSdef, Set.mem_ofPred_eq, not_le] at this
      exact this
    have e1' : η' * (mollMeasure (GMCTilings.alpha d γ) ε g (closedBall (0 : Euc d) R)).toReal ≤ η / 3 :=
      (mul_le_mul_of_nonneg_left hm1 hη'.le).trans hη'm
    have e2' : η' * (lbmGMC d γ g (closedBall (0 : Euc d) R)).toReal ≤ η / 3 :=
      (mul_le_mul_of_nonneg_left hm2 hη'.le).trans hη'm
    rw [abs_le] at e1 e2 ⊢
    rw [abs_lt] at e3
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]
  · have h0 : ∀ z, k y z = 0 := fun z => hzero y z fun h => hy (ball_subset_closedBall h.1)
    simp only [h0, integral_zero, sub_self, abs_zero]
    exact hη.le

/-- **A deterministic bound on `g_R[µ]` with high probability** (Lemma 5.8: bounded potentials). -/
theorem exists_greenPot_bound {γ : ℝ} (hγ : Subcritical d γ) {R : ℝ} (hR : 0 < R) {e : ℝ≥0∞} (he : 0 < e) :
    ∃ M : ℕ, normLGFLaw d {g | ¬ ∀ y, greenPot R (lbmGMC d γ g) y ≤ M} ≤ e := by
  have hd := hγ.two_le
  have := isProbabilityMeasure_normLGFLaw hd
  have hn := isNormalizedLGF_normLGFLaw hd
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Euc d)
  have hDc' := hDc.to_subtype
  set A : ℕ → Set (DistRd d) := fun n => {g | ∃ y : D, (n : ℝ≥0∞) < greenPot R (lbmGMC d γ g) y} with hAdef
  have hAm : ∀ n, MeasurableSet (A n) := by
    intro n
    have e1 : A n = ⋃ y : D, {g | (n : ℝ≥0∞) < greenPot R (lbmGMC d γ g) y} := by ext g; simp [hAdef]
    rw [e1]
    exact MeasurableSet.iUnion fun y => measurableSet_lt measurable_const
      ((Measure.measurable_lintegral (PCAF.measurable_greenBall_right R (y : Euc d))).comp
        (measurable_canonGMC' (GMCTilings.alpha d γ)))
  have hanti : Antitone A := fun m n hmn g hg => by
    obtain ⟨y, hy⟩ := hg
    exact ⟨y, lt_of_le_of_lt (by exact_mod_cast hmn) hy⟩
  have hKato := ae_isKatoPB_lbmGMC hγ (momFieldFacts hd)
    (fun _ => canonL1PhaseInput hd hγ.alpha_pos hγ.alpha_sq_lt_two_mul) hn
  have hnull : normLGFLaw d {g | ¬ IsKatoPB (lbmGMC d γ g)} = 0 :=
    measure_eq_zero_iff_ae_notMem.2 (hKato.mono fun g hg (h : g ∈ {g | ¬ IsKatoPB (lbmGMC d γ g)}) => h hg)
  have hinter : normLGFLaw d (⋂ n, A n) = 0 := by
    refine measure_mono_null (t := {g | ¬ IsKatoPB (lbmGMC d γ g)}) (fun g hg => ?_) hnull
    show ¬ IsKatoPB (lbmGMC d γ g)
    intro hK
    obtain ⟨M, hM, -⟩ := PCAF.exists_greenPot_le hd (greenBallFacts hd) hK hR
    obtain ⟨y, hy⟩ := mem_iInter.1 hg ⌈(M : ℝ)⌉₊
    exact absurd (hy.trans_le (hM y)) (not_lt.2 (by exact_mod_cast Nat.le_ceil (M : ℝ)))
  have hlim := tendsto_measure_iInter_atTop (μ := normLGFLaw d) (fun n => (hAm n).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [hinter] at hlim
  obtain ⟨M, hM⟩ := (hlim.eventually (ge_mem_nhds he)).exists
  refine ⟨M, ?_⟩
  refine (measure_mono (t := A M ∪ {g | ¬ IsKatoPB (lbmGMC d γ g)}) fun g hg => ?_).trans
    ((measure_union_le _ _).trans ?_)
  swap
  · rw [hnull, add_zero]; exact hM
  by_cases hK : IsKatoPB (lbmGMC d γ g)
  · left
    simp only [Set.mem_ofPred_eq, not_forall, not_le] at hg
    obtain ⟨y, hy⟩ := hg
    obtain ⟨M', hM', -⟩ := PCAF.exists_greenPot_le hd (greenBallFacts hd) hK hR
    have hfin : ∀ z, greenPot R (lbmGMC d γ g) z ≠ ⊤ := fun z => ne_top_of_le_ne_top ENNReal.coe_ne_top (hM' z)
    have hopen : IsOpen {z : Euc d | (M : ℝ) < (greenPot R (lbmGMC d γ g) z).toReal} :=
      isOpen_lt continuous_const (continuous_greenPot hd hK hR)
    have hyo : y ∈ {z : Euc d | (M : ℝ) < (greenPot R (lbmGMC d γ g) z).toReal} := by
      show (M : ℝ) < (greenPot R (lbmGMC d γ g) y).toReal
      rw [← ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Nat.cast_nonneg M), ENNReal.ofReal_toReal (hfin y),
        ENNReal.ofReal_natCast]
      exact hy
    obtain ⟨z, hzo, hzD⟩ := hDd.inter_open_nonempty _ hopen ⟨y, hyo⟩
    refine ⟨⟨z, hzD⟩, ?_⟩
    show (M : ℝ≥0∞) < greenPot R (lbmGMC d γ g) z
    have := hzo
    simp only [Set.mem_ofPred_eq] at this
    rw [← ENNReal.ofReal_toReal (hfin z), ← ENNReal.ofReal_natCast]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Nat.cast_nonneg M)).2 this
  · exact Or.inr hK

end LBMHigherDim
