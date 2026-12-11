import LBMHigherDim.LBM.MollPath

/-!
# Theorem L2.B (target (a6)): the mollifier clock (2.5) — `mollClockInput`

For a measurable set `B` of fields containing every field that is not good (`µ, µ_ε ∈ 𝒦_pb`, `g_R[µ] ≤ M`, `g_R[µ_ε]`, `g_R[µ]`
`η`-close), `(P ⊗ P_x)(clockGap(τ_R) > η₀) ≤ P(B) + η(32M+18)/η₀²` (`prod_clockGap_le`). The good-field probability is controlled by
Lemma 5.8 (`exists_greenPot_bound`), Lemma L1.20 (`exists_halfBound_tail`, `exists_katoMod_le_of_halfBound`), the convergence of the far
parts in probability (`tendsto_far_not_close`, from Definition L0.5) and the splitting of Lemma L2.7 (`greenPot_close_of_split`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- A good field for the parameters `(ε, R, M, η)`. -/
def MollGood (d : ℕ) (γ ε R : ℝ) (M : ℝ≥0) (η : ℝ) (g : DistRd d) : Prop :=
  IsKatoPB (lbmGMC d γ g) ∧ IsKatoPB (mollMeasure (GMCTilings.alpha d γ) ε g) ∧
  (∀ y, greenPot R (lbmGMC d γ g) y ≤ M) ∧
  (∀ y, greenPot R (mollMeasure (GMCTilings.alpha d γ) ε g) y ≤ greenPot R (lbmGMC d γ g) y + ENNReal.ofReal η) ∧
  (∀ y, greenPot R (lbmGMC d γ g) y ≤ greenPot R (mollMeasure (GMCTilings.alpha d γ) ε g) y + ENNReal.ofReal η)

/-- **The annealed bound for one `ε`.** -/
theorem prod_clockGap_le (hd : 2 ≤ d) {γ ε R : ℝ} (hε : 0 ≤ ε) (hR : 0 < R) {M : ℝ≥0} {η : ℝ} (hη0 : 0 < η)
    (hη1 : η ≤ 1) {B : Set (DistRd d)} (hB : MeasurableSet B) (hgood : ∀ g, g ∉ B → MollGood d γ ε R M η g)
    {x : Euc d} (hx : x ∈ ball (0 : Euc d) R) {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ((normLGFLaw d).prod (bm x)) {q | ENNReal.ofReal η₀ < clockGap (mollDensity (GMCTilings.alpha d γ) ε q.1)
      (pcafClock (lbmGMC d γ q.1)) (exitBall R q.2) q.2} ≤
      normLGFLaw d B + ENNReal.ofReal (η * (32 * M + 18)) / ENNReal.ofReal (η₀ ^ 2) := by
  have := isProbabilityMeasure_normLGFLaw hd
  set μ := (normLGFLaw d).prod (bm x) with hμ
  set c := ENNReal.ofReal (η * (32 * M + 18)) / ENNReal.ofReal (η₀ ^ 2) with hc
  have hB1 : MeasurableSet {q : DistRd d × BrownianPath d | q.1 ∉ B} := measurable_fst hB.compl
  set S2 : Set (DistRd d × BrownianPath d) := {q | q.1 ∉ B} ∩ (mollGP d γ ε)ᶜ with hS2
  set S3 : Set (DistRd d × BrownianPath d) := {q | q.1 ∉ B} ∩ {q | ENNReal.ofReal (η₀ ^ 2) ≤ mollGq d γ ε R q}
    with hS3
  have hS2m : MeasurableSet S2 := hB1.inter (measurableSet_mollGP hd γ ε).compl
  have hS3m : MeasurableSet S3 := hB1.inter (measurableSet_le measurable_const (measurable_mollGq hd γ ε R))
  have hsub : {q : DistRd d × BrownianPath d | ENNReal.ofReal η₀ < clockGap (mollDensity (GMCTilings.alpha d γ) ε q.1)
      (pcafClock (lbmGMC d γ q.1)) (exitBall R q.2) q.2} ⊆ (B ×ˢ univ) ∪ S2 ∪ S3 := by
    intro q hq
    by_cases h1 : q.1 ∈ B
    · exact Or.inl (Or.inl ⟨h1, mem_univ _⟩)
    by_cases h2 : q ∈ mollGP d γ ε
    · refine Or.inr ⟨h1, ?_⟩
      show ENNReal.ofReal (η₀ ^ 2) ≤ mollGq d γ ε R q
      have hle := clockGap_sq_le_mollGq (γ := γ) hd R hε (g := q.1) (b := q.2) h2
      rw [ENNReal.ofReal_pow hη₀.le]
      exact (pow_le_pow_left₀ zero_le hq.le 2).trans hle
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
  have hm2 : μ S2 = 0 := by
    rw [hμ, Measure.prod_apply hS2m]
    refine (lintegral_congr fun g => ?_).trans lintegral_zero
    by_cases hg : g ∈ B
    · have e : Prod.mk g ⁻¹' S2 = ∅ := by ext b; simp [hS2, hg]
      rw [e, measure_empty]
    · have e : Prod.mk g ⁻¹' S2 = {b | (g, b) ∉ mollGP d γ ε} := by ext b; simp [hS2, hg]
      rw [e]
      exact bm_not_mollGP_eq_zero hd (hgood g hg).1 (hgood g hg).2.1 x
  have hm3 : μ S3 ≤ c := by
    rw [hμ, Measure.prod_apply hS3m]
    calc ∫⁻ g, bm x (Prod.mk g ⁻¹' S3) ∂(normLGFLaw d) ≤ ∫⁻ _g, c ∂(normLGFLaw d) := by
          refine lintegral_mono fun g => ?_
          by_cases hg : g ∈ B
          · have e : Prod.mk g ⁻¹' S3 = ∅ := by ext b; simp [hS3, hg]
            rw [e, measure_empty]; exact zero_le
          · have e : Prod.mk g ⁻¹' S3 = {b | ENNReal.ofReal (η₀ ^ 2) ≤ mollGq d γ ε R (g, b)} := by
              ext b; simp [hS3, hg]
            rw [e]
            obtain ⟨h1, h2, h3, h4, h5⟩ := hgood g hg
            exact bm_mollGq_ge_le hd hR h1 h2 h3 hη0 hη1 h4 h5 hx hη₀
      _ = c := by rw [lintegral_const, measure_univ, mul_one]
  have hm1 : μ (B ×ˢ univ) = normLGFLaw d B := by rw [hμ, Measure.prod_prod, measure_univ, mul_one]
  calc μ _ ≤ μ ((B ×ˢ univ) ∪ S2 ∪ S3) := measure_mono hsub
    _ ≤ μ (B ×ˢ univ) + μ S2 + μ S3 := (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ normLGFLaw d B + 0 + c := by rw [hm1, hm2]; exact add_le_add le_rfl hm3
    _ = _ := by rw [add_zero]

theorem exists_eta_small {e : ℝ≥0∞} (he : 0 < e) {A η₀ : ℝ} (hA : 0 ≤ A) (hη₀ : 0 < η₀) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ENNReal.ofReal (η * A) / ENNReal.ofReal (η₀ ^ 2) ≤ e := by
  rcases eq_or_ne e ⊤ with het | het
  · exact ⟨1, one_pos, le_rfl, het ▸ le_top⟩
  have he' : 0 < e.toReal := ENNReal.toReal_pos he.ne' het
  set η := min 1 (e.toReal * η₀ ^ 2 / (A + 1)) with hηdef
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  refine ⟨η, hη0, min_le_left _ _, ?_⟩
  rw [← ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_toReal het]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ (by positivity)]
  have h1 : η ≤ e.toReal * η₀ ^ 2 / (A + 1) := min_le_right _ _
  rw [le_div_iff₀ (by positivity)] at h1
  nlinarith [mul_le_mul_of_nonneg_left (show A ≤ A + 1 by linarith) hη0.le]

theorem exists_delta_small {c K η x : ℝ} (hc : 0 ≤ c) (hη : 0 < η) (hx : 0 < x) :
    ∃ δ : ℝ, 0 < δ ∧ 2 * δ ≤ 1 ∧ ENNReal.ofReal c * ENNReal.ofReal (K * (2 * δ) ^ x) ≤ ENNReal.ofReal (η / 3) := by
  have h1 : Tendsto (fun δ : ℝ => c * (K * (2 * δ) ^ x)) (𝓝[>] 0) (𝓝 (c * (K * (2 * 0) ^ x))) := by
    refine ((continuous_const.mul (continuous_const.mul ?_)).tendsto 0).mono_left nhdsWithin_le_nhds
    exact (Real.continuous_rpow_const hx.le).comp (continuous_const.mul continuous_id)
  rw [mul_zero, Real.zero_rpow hx.ne', mul_zero, mul_zero] at h1
  obtain ⟨δ, hδ1, hδ2⟩ := ((h1.eventually (gt_mem_nhds (show (0 : ℝ) < η / 3 by positivity))).and
    (Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).exists
  refine ⟨δ, hδ2.1, by linarith [hδ2.2], ?_⟩
  rw [← ENNReal.ofReal_mul hc]
  exact ENNReal.ofReal_le_ofReal hδ1.le

theorem halfBound_mono {ν : Measure (Euc d)} {R R' C a : ℝ} (h : R ≤ R') (hb : HalfBound ν R' C a) :
    HalfBound ν R C a := fun x hx r hr => hb x (closedBall_subset_closedBall h hx) r hr

/-- **Theorem L2.B, first part**: uniformly in `x ∈ B(0,R)`, up to `τ_R`. -/
theorem tendsto_mollClock_exitBall {γ : ℝ} (hγ : Subcritical d γ) {R η₀ : ℝ} (hR : 0 < R) (hη₀ : 0 < η₀) :
    Tendsto (fun ε => ⨆ x ∈ ball (0 : Euc d) R, ((normLGFLaw d).prod (bm x))
      {q | ENNReal.ofReal η₀ < clockGap (mollDensity (GMCTilings.alpha d γ) ε q.1)
        (pcafClock (lbmGMC d γ q.1)) (exitBall R q.2) q.2}) (𝓝[>] 0) (𝓝 0) := by
  have hd := hγ.two_le
  have := isProbabilityMeasure_normLGFLaw hd
  have hn := isNormalizedLGF_normLGFLaw hd
  rw [ENNReal.tendsto_nhds_zero]
  intro e he
  rcases eq_or_ne e ⊤ with het | het
  · exact Eventually.of_forall fun _ => het ▸ le_top
  set e6 : ℝ≥0∞ := e / 6 with he6def
  have he6 : 0 < e6 := ENNReal.div_pos he.ne' (by norm_num)
  have h6 : 6 * e6 = e := by rw [he6def, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
  obtain ⟨M, hM⟩ := exists_greenPot_bound hγ hR he6
  obtain ⟨η, hη0, hη1, hηc⟩ := exists_eta_small he6 (A := 32 * (M : ℝ) + 18) (by positivity) hη₀
  obtain ⟨a, ha1, ha2⟩ := exists_between hγ.sub_two_lt_aAlpha
  set R₂ : ℕ := ⌈R⌉₊ + 2 with hR₂
  have hR₂' : R + 2 ≤ (R₂ : ℝ) := by rw [hR₂]; push_cast; linarith [Nat.le_ceil R]
  obtain ⟨q, K', hq, -, htail⟩ := exists_halfBound_tail hγ ha2 R₂
  obtain ⟨n, hn6⟩ := ((tendsto_ofReal_rpow_neg (K' := K') hq).eventually (eventually_le_nhds he6)).exists
  set C : ℝ := (n : ℝ) + 1 with hCdef
  have hC : 0 < C := by positivity
  obtain ⟨K, hK⟩ := exists_katoMod_le_of_halfBound hd ha1 hR hC.le
  obtain ⟨CG, hCG⟩ := (greenBallFacts hd R hR).2.1
  obtain ⟨δ, hδ0, hδ1, hδK⟩ := exists_delta_small (c := max CG 0) (K := K) (le_max_right _ _) hη0
    (PCAF.katoExp_pos ha1)
  have hfar := tendsto_far_not_close hγ hR hδ0 (η := η / 3) (by positivity) (C := C) (a := a) hC.le
  filter_upwards [hfar.eventually (eventually_le_nhds he6), Ioc_mem_nhdsGT one_pos] with ε hεfar hε
  set Bad : Set (DistRd d) := {g | ¬ MollGood d γ ε R M η g} with hBaddef
  set A1 : Set (DistRd d) := {g | ¬ IsKatoPB (lbmGMC d γ g)}
  set A2 : Set (DistRd d) := {g | ¬ IsKatoPB (mollMeasure (GMCTilings.alpha d γ) ε g)}
  set A3 : Set (DistRd d) := {g | ¬ ∀ y, greenPot R (lbmGMC d γ g) y ≤ M}
  set A4 : Set (DistRd d) := {g | ¬ HalfBound (mollMeasure (GMCTilings.alpha d γ) ε g) R₂ C a}
  set A5 : Set (DistRd d) := {g | ¬ HalfBound (lbmGMC d γ g) R₂ C a}
  set A6 : Set (DistRd d) := {g | HalfBound (mollMeasure (GMCTilings.alpha d γ) ε g) (R + 2) C a ∧
      HalfBound (lbmGMC d γ g) (R + 2) C a ∧
      ¬ ∀ y, |∫ z, PCAF.farKernel R δ y z ∂(mollMeasure (GMCTilings.alpha d γ) ε g) -
        ∫ z, PCAF.farKernel R δ y z ∂(lbmGMC d γ g)| ≤ η / 3}
  have hA1 : normLGFLaw d A1 = 0 := measure_eq_zero_iff_ae_notMem.2
    ((ae_isKatoPB_lbmGMC hγ (momFieldFacts hd) (fun _ => canonL1PhaseInput hd hγ.alpha_pos hγ.alpha_sq_lt_two_mul)
      hn).mono fun g hg h => h hg)
  have hA2 : normLGFLaw d A2 = 0 := measure_eq_zero_iff_ae_notMem.2
    ((ae_isKatoPB_mollMeasure hγ hε.1 hε.2).mono fun g hg h => h hg)
  have hsub : Bad ⊆ A1 ∪ A2 ∪ A3 ∪ A4 ∪ A5 ∪ A6 := by
    intro g hg
    by_contra hcon
    simp only [mem_union, not_or] at hcon
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hcon
    simp only [A1, A2, A3, A4, A5, A6, Set.mem_ofPred_eq, not_not, not_and] at h1 h2 h3 h4 h5 h6
    apply hg
    have := h1.1
    have := h2.1
    have hb4 := halfBound_mono hR₂' h4
    have hb5 := halfBound_mono hR₂' h5
    have hfar' := h6 hb4 hb5
    have hk : ∀ ν : Measure (Euc d), HalfBound ν (R + 2) C a →
        ENNReal.ofReal (max CG 0) * katoMod R ν (2 * δ) ≤ ENNReal.ofReal (η / 3) := fun ν hb => by
      have h7 := hK ν hb (2 * δ) (by positivity) hδ1
      calc ENNReal.ofReal (max CG 0) * katoMod R ν (2 * δ)
          ≤ ENNReal.ofReal (max CG 0) * ENNReal.ofReal (K * (2 * δ) ^ PCAF.katoExp d a) := by gcongr
        _ ≤ _ := hδK
    have hcl := greenPot_close_of_split hd (PCAF.IsKatoPB.measure_singleton hd h1)
      (PCAF.IsKatoPB.measure_singleton hd h2) hR hδ0 hCG (η := η) (fun y => hfar' y) (hk _ hb5) (hk _ hb4)
    exact ⟨h1, h2, fun y => by exact_mod_cast h3 y, fun y => (hcl y).1, fun y => (hcl y).2⟩
  have hBad : normLGFLaw d (toMeasurable (normLGFLaw d) Bad) ≤ 4 * e6 := by
    rw [measure_toMeasurable]
    calc normLGFLaw d Bad ≤ normLGFLaw d (A1 ∪ A2 ∪ A3 ∪ A4 ∪ A5 ∪ A6) := measure_mono hsub
      _ ≤ normLGFLaw d A1 + normLGFLaw d A2 + normLGFLaw d A3 + normLGFLaw d A4 + normLGFLaw d A5 +
          normLGFLaw d A6 := by
          have hu : ∀ X Y : Set (DistRd d), normLGFLaw d (X ∪ Y) ≤ normLGFLaw d X + normLGFLaw d Y :=
            fun X Y => measure_union_le X Y
          calc normLGFLaw d (A1 ∪ A2 ∪ A3 ∪ A4 ∪ A5 ∪ A6)
              ≤ normLGFLaw d (A1 ∪ A2 ∪ A3 ∪ A4 ∪ A5) + normLGFLaw d A6 := hu _ _
            _ ≤ normLGFLaw d (A1 ∪ A2 ∪ A3 ∪ A4) + normLGFLaw d A5 + normLGFLaw d A6 := by
                gcongr; exact hu _ _
            _ ≤ normLGFLaw d (A1 ∪ A2 ∪ A3) + normLGFLaw d A4 + normLGFLaw d A5 + normLGFLaw d A6 := by
                gcongr; exact hu _ _
            _ ≤ normLGFLaw d (A1 ∪ A2) + normLGFLaw d A3 + normLGFLaw d A4 + normLGFLaw d A5 + normLGFLaw d A6 := by
                gcongr; exact hu _ _
            _ ≤ _ := by gcongr; exact hu _ _
      _ ≤ 0 + 0 + e6 + e6 + e6 + e6 :=
          add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hA1.le hA2.le) hM)
            (((htail C hC).1 ε hε.1 hε.2).trans hn6)) ((htail C hC).2.trans hn6)) hεfar
      _ = 4 * e6 := by ring
  refine iSup₂_le fun x hx => (prod_clockGap_le (M := (M : ℝ≥0)) (B := toMeasurable (normLGFLaw d) Bad)
    hd hε.1.le hR hη0 hη1 (measurableSet_toMeasurable _ _)
    (fun g hg => ?_) hx hη₀).trans ?_
  · by_contra h; exact hg (subset_toMeasurable _ _ h)
  · calc normLGFLaw d (toMeasurable (normLGFLaw d) Bad) + ENNReal.ofReal (η * (32 * ((M : ℝ≥0) : ℝ) + 18)) /
          ENNReal.ofReal (η₀ ^ 2) ≤ 4 * e6 + e6 := by
          gcongr
          simpa using hηc
      _ ≤ 6 * e6 := by
          calc 4 * e6 + e6 = 5 * e6 := by ring
            _ ≤ 6 * e6 := by gcongr; norm_num
      _ = e := h6

/-- **Theorem L2.B, second claim**: for a fixed start `x` and a fixed time `T`, the gap on `[0, T]` tends to `0` in
`P ⊗ P_x`-probability (from the first claim with `R > |x|` large, since `P_x(τ_R ≤ T) → 0`). -/
theorem tendsto_mollClock_fixed {γ : ℝ} (hγ : Subcritical d γ) (x : Euc d) (T : ℝ≥0) {η₀ : ℝ} (hη₀ : 0 < η₀) :
    Tendsto (fun ε => ((normLGFLaw d).prod (bm x))
      {q | ENNReal.ofReal η₀ < clockGap (mollDensity (GMCTilings.alpha d γ) ε q.1)
        (pcafClock (lbmGMC d γ q.1)) T q.2}) (𝓝[>] 0) (𝓝 0) := by
  have hd := hγ.two_le
  have := isProbabilityMeasure_normLGFLaw hd
  rw [ENNReal.tendsto_nhds_zero]
  intro e he
  have he2 : 0 < e / 2 := ENNReal.half_pos he.ne'
  have hev1 : ∀ᶠ n : ℕ in atTop, bm x {b | exitBall ((n : ℝ)) b ≤ T} ≤ e / 2 :=
    (tendsto_bm_exitBall_le x T).eventually (eventually_le_nhds he2)
  have hev2 : ∀ᶠ n : ℕ in atTop, ‖x‖ < (n : ℝ) := tendsto_natCast_atTop_atTop.eventually_gt_atTop ‖x‖
  obtain ⟨n, hn1, hn2⟩ := (hev1.and hev2).exists
  have hR : 0 < (n : ℝ) := lt_of_le_of_lt (norm_nonneg x) hn2
  have hx : x ∈ ball (0 : Euc d) (n : ℝ) := by rw [mem_ball, dist_zero_right]; exact hn2
  filter_upwards [(tendsto_mollClock_exitBall hγ hR hη₀).eventually (eventually_le_nhds he2)] with ε hε
  set μ := (normLGFLaw d).prod (bm x) with hμ
  set E : Set (BrownianPath d) := {b | exitBall ((n : ℝ)) b ≤ T} with hE
  set S : Set (DistRd d × BrownianPath d) := {q | ENNReal.ofReal η₀ < clockGap
    (mollDensity (GMCTilings.alpha d γ) ε q.1) (pcafClock (lbmGMC d γ q.1)) T q.2} with hS
  set S' : Set (DistRd d × BrownianPath d) := {q | ENNReal.ofReal η₀ < clockGap
    (mollDensity (GMCTilings.alpha d γ) ε q.1) (pcafClock (lbmGMC d γ q.1)) (exitBall (n : ℝ) q.2) q.2} with hS'
  have hsub : S ⊆ (univ ×ˢ E) ∪ S' := by
    intro q hq
    by_cases hT : exitBall ((n : ℝ)) q.2 ≤ T
    · exact Or.inl ⟨mem_univ _, hT⟩
    right
    push_neg at hT
    show ENNReal.ofReal η₀ < _
    refine lt_of_lt_of_le (show ENNReal.ofReal η₀ < clockGap (mollDensity (GMCTilings.alpha d γ) ε q.1)
      (pcafClock (lbmGMC d γ q.1)) T q.2 from hq) ?_
    exact iSup_mono fun t => iSup_mono' fun ht => ⟨ht.trans hT.le, le_rfl⟩
  calc μ S ≤ μ ((univ ×ˢ E) ∪ S') := measure_mono hsub
    _ ≤ μ (univ ×ˢ E) + μ S' := measure_union_le _ _
    _ ≤ e / 2 + e / 2 := by
        gcongr
        · rw [hμ, Measure.prod_prod, measure_univ, one_mul]; exact hn1
        · exact le_trans (le_iSup₂_of_le (f := fun x' (_ : x' ∈ ball (0 : Euc d) (n : ℝ)) =>
            ((normLGFLaw d).prod (bm x')) S') x hx le_rfl) hε
    _ = e := ENNReal.add_halves e

/-- **Theorem L2.B** (target (a6), the mollifier clock (2.5)): `MollClockInput` holds for every subcritical `γ`. -/
theorem mollClockInput {γ : ℝ} (hγ : Subcritical d γ) : MollClockInput d γ :=
  ⟨fun _ _ hR hη => tendsto_mollClock_exitBall hγ hR hη, fun x T _ hη => tendsto_mollClock_fixed hγ x T hη⟩

end LBMHigherDim
