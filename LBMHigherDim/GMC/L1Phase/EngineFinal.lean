import LBMHigherDim.GMC.L1Phase.EngineL1

/-!
# The good-points engine: the final `L¹` statement (packet LBM-GMC1; blueprint L1, Theorem L1.7 steps 1–4)

**`tendsto_lintegral_abs_regM_sub`**: for two regularizations `A`, `B` of a centred Gaussian process satisfying the
engine hypotheses with common limits `(κ, K, w)`, `E|M^A_ε(f) − M^B_δ(f)| → 0` along any countably generated filter `l`
converging to `(0⁺, 0⁺)` (given the covariance limits for the pairs `(A,B)`, `(A,A)`, `(B,B)` along `l`).
With `A = B` and `l = 𝓝[>]0 ×ˢ 𝓝[>]0` this is the `L¹` Cauchy property of one regularization (blueprint step 4); with
`l` the diagonal it compares two regularizations at the same scale.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open HigherDimLFPP (Rd)

variable {d : ℕ}

variable {Ω I : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : I → Ω → ℝ}

/-- The covariance bound `Cov(Z(A ε x), Z(B δ y)) ≤ −log max(ε, δ, |x−y|) + c` on `B̄(0,R)`. -/
def PairUpHyp (P : Measure Ω) (Z : I → Ω → ℝ) (A B : ℝ → Rd d → I) (R c : ℝ) : Prop :=
  ∀ ε, 0 < ε → ε ≤ 1 → ∀ δ, 0 < δ → δ ≤ 1 → ∀ x y : Rd d, ‖x‖ ≤ R → ‖y‖ ≤ R →
    cov[Z (A ε x), Z (B δ y); P] ≤ -Real.log (max (max ε δ) ‖x - y‖) + c

/-- `E[J^A_ε(f)] ≤ ∫ f n_A(ε,·)` (the Wick factor has mean one). -/
theorem lintegral_truncM_le (hZ : IsGaussianProcess Z P) (hZm : ∀ i, Measurable (Z i)) (hZc : ∀ i, P[Z i] = 0)
    {α gb : ℝ} {G : ℕ → Rd d → I} (n0 : ℕ) {A : ℝ → Rd d → I} {nA : ℝ → Rd d → ℝ} {f : Rd d → ℝ}
    (hf : Measurable f) {ε : ℝ} (hAm : Measurable fun q : Ω × Rd d => Z (A ε q.2) q.1)
    (hGm : ∀ k, Measurable fun q : Ω × Rd d => Z (G k q.2) q.1) (hnA : Measurable (nA ε)) :
    ∫⁻ ω, truncM P Z α gb G n0 A nA f ε ω ∂P ≤ ∫⁻ x, ENNReal.ofReal (f x * nA ε x) := by
  unfold truncM
  rw [lintegral_lintegral_swap]
  · refine lintegral_mono fun x => ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine mul_le_of_le_one_right' ?_
    have h1 := lintegral_mul_wick_one hZ hZm hZc (A ε x) α (Φ := fun _ => (1 : ℝ≥0∞)) measurable_const
    simp only [one_mul, lintegral_const, measure_univ] at h1
    calc ∫⁻ ω, ENNReal.ofReal (wickZ P Z α (A ε x) ω *
          goodW G gb (Finset.Icc n0 (scaleIdx ε)) x (fun k => Z k ω)) ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (α * Z (A ε x) ω - α ^ 2 * cov[Z (A ε x), Z (A ε x); P] / 2)) ∂P := by
          refine lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_
          unfold wickZ
          exact mul_le_of_le_one_right (Real.exp_pos _).le (goodW_le_one G gb _ x _)
      _ = 1 := by rw [h1]
  · exact (((hf.mul hnA).ennreal_ofReal.comp measurable_snd).mul
      ((measurable_wickZ_joint hAm (measurable_cov_diag hAm hZc)).mul
        (measurable_goodW_joint hGm gb _)).ennreal_ofReal).aemeasurable

/-- **The engine, final form**: `E|M^A_ε(f) − M^B_δ(f)| → 0` along `l`. -/
theorem tendsto_lintegral_abs_regM_sub (hd : 1 ≤ d) (hZ : IsGaussianProcess Z P) (hZm : ∀ i, Measurable (Z i))
    (hZc : ∀ i, P[Z i] = 0) {G : ℕ → Rd d → I} {A B : ℝ → Rd d → I} {κ : I → Rd d → ℝ}
    {nA nB : ℝ → Rd d → ℝ} {w : Rd d → ℝ} {K : Rd d → Rd d → ℝ} {R c Nb α gb : ℝ}
    (hGV : GoodVarHyp P Z G R c) (hA : GoodRegHyp P Z G A κ R c) (hB : GoodRegHyp P Z G B κ R c)
    (hnA : GoodWeightHyp nA w R Nb) (hnB : GoodWeightHyp nB w R Nb) (hR : 1 ≤ R) (hα : 0 ≤ α) (hb : α < gb)
    (hgb : gb < 2 * α) (he0 : eZero α gb < d) (hAB : PairUpHyp P Z A B R c) (hAA : PairUpHyp P Z A A R c)
    (hBB : PairUpHyp P Z B B R c) {l : Filter (ℝ × ℝ)} [l.IsCountablyGenerated] (hl : l ≤ 𝓝[>] 0 ×ˢ 𝓝[>] 0)
    (hKAB : ∀ x y : Rd d, x ≠ y → Tendsto (fun p : ℝ × ℝ => cov[Z (A p.1 x), Z (B p.2 y); P]) l (𝓝 (K x y)))
    (hKAA : ∀ x y : Rd d, x ≠ y → Tendsto (fun p : ℝ × ℝ => cov[Z (A p.1 x), Z (A p.1 y); P]) l (𝓝 (K x y)))
    (hKBB : ∀ x y : Rd d, x ≠ y → Tendsto (fun p : ℝ × ℝ => cov[Z (B p.2 x), Z (B p.2 y); P]) l (𝓝 (K x y)))
    {f : Rd d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hf0 : ∀ x, 0 ≤ f x)
    (hfR : ∀ x, R < ‖x‖ → f x = 0) :
    Tendsto (fun p : ℝ × ℝ => ∫⁻ ω, ENNReal.ofReal |(regM P Z α A nA f p.1 ω).toReal -
      (regM P Z α B nB f p.2 ω).toReal| ∂P) l (𝓝 0) := by
  have h1 : Tendsto (fun p : ℝ × ℝ => p.1) l (𝓝[>] 0) := tendsto_fst.mono_left hl
  have h2 : Tendsto (fun p : ℝ × ℝ => p.2) l (𝓝[>] 0) := tendsto_snd.mono_left hl
  have hev : ∀ᶠ p : ℝ × ℝ in l, (0 < p.1 ∧ p.1 ≤ 1) ∧ (0 < p.2 ∧ p.2 ≤ 1) :=
    (h1.eventually (Ioc_mem_nhdsGT one_pos)).and (h2.eventually (Ioc_mem_nhdsGT one_pos))
  -- the diagonal filters
  set lA := l.map fun p : ℝ × ℝ => (p.1, p.1) with hlA
  set lB := l.map fun p : ℝ × ℝ => (p.2, p.2) with hlB
  have hlA' : lA ≤ 𝓝[>] 0 ×ˢ 𝓝[>] 0 := h1.prodMk h1
  have hlB' : lB ≤ 𝓝[>] 0 ×ˢ 𝓝[>] 0 := h2.prodMk h2
  -- the bad parts
  set Cf : ℝ≥0∞ := ENNReal.ofReal Nb * ∫⁻ x, ENNReal.ofReal (f x) with hCfdef
  have hCfTop : Cf ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (hf.integrable_of_hasCompactSupport hfc).lintegral_lt_top.ne
  have hFn : ∀ (n : ℝ → Rd d → ℝ), GoodWeightHyp n w R Nb → ∀ ε, 0 < ε → ε ≤ 1 →
      ∫⁻ x, ENNReal.ofReal (f x * n ε x) ≤ Cf := by
    intro n hn ε hε hε1
    rw [hCfdef, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x => ?_
    by_cases hx : ‖x‖ ≤ R
    · rw [← ENNReal.ofReal_mul ((hn.nonneg ε x).trans (hn.bdd ε hε hε1 x hx)), mul_comm Nb]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hn.bdd ε hε hε1 x hx) (hf0 x))
    · simp [hfR x (not_le.1 hx)]
  have hbad : ∀ (B' : ℝ → Rd d → I) (n : ℝ → Rd d → ℝ), GoodRegHyp P Z G B' κ R c → GoodWeightHyp n w R Nb →
      ∀ n0 : ℕ, ∀ ε, 0 < ε → ε ≤ 1 →
        ∫⁻ ω, badM P Z α gb G n0 B' n f ε ω ∂P ≤ Cf * ENNReal.ofReal (pTail c α gb n0) := by
    intro B' n hB' hn n0 ε hε hε1
    refine (lintegral_badM_le hZ hZm hZc hα hb n0 hf.measurable hfR (hB'.meas ε hε)
      (measurable_cov_diag (hB'.meas ε hε) hZc) hGV.meas (hn.cont ε hε).measurable
      (fun k x hx => hGV.var k x hx) (fun k x hx => hB'.up ε hε hε1 k x x hx hx)).trans ?_
    exact mul_le_mul_of_nonneg_right (hFn n hn ε hε hε1) bot_le
  -- the three pair limits, for each `n₀`
  have hT : ∀ n0 : ℕ, Tendsto (fun p : ℝ × ℝ => ∫⁻ ω, ENNReal.ofReal
      (((truncM P Z α gb G n0 A nA f p.1 ω).toReal - (truncM P Z α gb G n0 B nB f p.2 ω).toReal) ^ 2) ∂P) l (𝓝 0) := by
    intro n0
    set Λ := ENNReal.ofReal (∫ q : Rd d × Rd d, f q.1 * f q.2 * limKer P Z α gb G n0 κ K w R q) with hΛ
    have tAB := tendsto_lintegral_truncM_mul hd hZ hZm hZc hGV hA hB hnA hnB hR hα hb hgb he0 hAB hl hKAB n0 hf hfc
      hf0 hfR
    have tAA' := tendsto_lintegral_truncM_mul hd hZ hZm hZc hGV hA hA hnA hnA hR hα hb hgb he0 hAA hlA'
      (fun x y hxy => tendsto_map'_iff.2 (hKAA x y hxy)) n0 hf hfc hf0 hfR
    have tBB' := tendsto_lintegral_truncM_mul hd hZ hZm hZc hGV hB hB hnB hnB hR hα hb hgb he0 hBB hlB'
      (fun x y hxy => tendsto_map'_iff.2 (hKBB x y hxy)) n0 hf hfc hf0 hfR
    have tAA := tendsto_map'_iff.1 tAA'
    have tBB := tendsto_map'_iff.1 tBB'
    have hΛ : Λ ≠ ⊤ := ENNReal.ofReal_ne_top
    have evAA : ∀ᶠ p : ℝ × ℝ in l, ∫⁻ ω, truncM P Z α gb G n0 A nA f p.1 ω * truncM P Z α gb G n0 A nA f p.1 ω ∂P ≠ ⊤ :=
      (tAA.eventually (gt_mem_nhds (lt_top_iff_ne_top.2 hΛ |> fun h => by
        exact ENNReal.lt_add_right hΛ one_ne_zero))).mono fun p hp => ne_top_of_lt
          (hp.trans (ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 hΛ, ENNReal.one_lt_top⟩))
    have evBB : ∀ᶠ p : ℝ × ℝ in l, ∫⁻ ω, truncM P Z α gb G n0 B nB f p.2 ω * truncM P Z α gb G n0 B nB f p.2 ω ∂P ≠ ⊤ :=
      (tBB.eventually (gt_mem_nhds (ENNReal.lt_add_right hΛ one_ne_zero))).mono fun p hp => ne_top_of_lt
          (hp.trans (ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 hΛ, ENNReal.one_lt_top⟩))
    have hreal : Tendsto (fun p : ℝ × ℝ => ENNReal.ofReal
        ((∫⁻ ω, truncM P Z α gb G n0 A nA f p.1 ω * truncM P Z α gb G n0 A nA f p.1 ω ∂P).toReal +
          (∫⁻ ω, truncM P Z α gb G n0 B nB f p.2 ω * truncM P Z α gb G n0 B nB f p.2 ω ∂P).toReal -
          2 * (∫⁻ ω, truncM P Z α gb G n0 A nA f p.1 ω * truncM P Z α gb G n0 B nB f p.2 ω ∂P).toReal)) l
        (𝓝 (ENNReal.ofReal (Λ.toReal + Λ.toReal - 2 * Λ.toReal))) := by
      refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
      exact (((ENNReal.tendsto_toReal hΛ).comp tAA).add ((ENNReal.tendsto_toReal hΛ).comp tBB)).sub
        (((ENNReal.tendsto_toReal hΛ).comp tAB).const_mul 2)
    rw [show Λ.toReal + Λ.toReal - 2 * Λ.toReal = 0 by ring, ENNReal.ofReal_zero] at hreal
    refine hreal.congr' ?_
    filter_upwards [hev, evAA, evBB] with p hp hAA' hBB'
    exact (lintegral_ofReal_sub_sq_eq
      (measurable_truncM hZc n0 hf.measurable (hA.meas p.1 hp.1.1) hGV.meas (hnA.cont p.1 hp.1.1).measurable).aemeasurable
      (measurable_truncM hZc n0 hf.measurable (hB.meas p.2 hp.2.1) hGV.meas (hnB.cont p.2 hp.2.1).measurable).aemeasurable
      hAA' hBB').symm
  -- from `L²` to `L¹` for the good parts
  have hT1 : ∀ n0 : ℕ, Tendsto (fun p : ℝ × ℝ => ∫⁻ ω, ENNReal.ofReal
      |(truncM P Z α gb G n0 A nA f p.1 ω).toReal - (truncM P Z α gb G n0 B nB f p.2 ω).toReal| ∂P) l (𝓝 0) := by
    intro n0
    have hsq := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp (hT n0)
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at hsq
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsq
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [hev] with p hp
    have hmA := measurable_truncM hZc (α := α) (gb := gb) n0 hf.measurable (hA.meas p.1 hp.1.1) hGV.meas
      (hnA.cont p.1 hp.1.1).measurable
    have hmB := measurable_truncM hZc (α := α) (gb := gb) n0 hf.measurable (hB.meas p.2 hp.2.1) hGV.meas
      (hnB.cont p.2 hp.2.1).measurable
    refine (lintegral_le_sqrt_lintegral_sq ((hmA.ennreal_toReal.sub hmB.ennreal_toReal).abs.ennreal_ofReal.aemeasurable)).trans
      (le_of_eq ?_)
    simp only [Function.comp_apply]
    congr 1
    refine lintegral_congr fun ω => ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), Real.rpow_two, sq_abs]
    rfl
  -- the final estimate
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  rcases eq_or_ne ε ⊤ with hεt | hεt
  · exact Eventually.of_forall fun _ => hεt ▸ le_top
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have hp0 : Tendsto (fun n0 : ℕ => 2 * (Cf * ENNReal.ofReal (pTail c α gb n0))) atTop (𝓝 0) := by
    have h0 := (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_pTail c α gb hb)
    rw [ENNReal.ofReal_zero] at h0
    have h3 := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul h0 (Or.inr hCfTop)) (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
    simpa using h3
  obtain ⟨n0, hn0⟩ := (hp0.eventually (Iic_mem_nhds hε2)).exists
  filter_upwards [hev, (hT1 n0).eventually (Iic_mem_nhds hε2)] with p hp hJ
  have hmA := measurable_truncM hZc (α := α) (gb := gb) n0 hf.measurable (hA.meas p.1 hp.1.1) hGV.meas
    (hnA.cont p.1 hp.1.1).measurable
  have hmB := measurable_truncM hZc (α := α) (gb := gb) n0 hf.measurable (hB.meas p.2 hp.2.1) hGV.meas
    (hnB.cont p.2 hp.2.1).measurable
  have hbA := measurable_badM hZc (α := α) (gb := gb) n0 hf.measurable (hA.meas p.1 hp.1.1) hGV.meas
    (hnA.cont p.1 hp.1.1).measurable
  have hbB := measurable_badM hZc (α := α) (gb := gb) n0 hf.measurable (hB.meas p.2 hp.2.1) hGV.meas
    (hnB.cont p.2 hp.2.1).measurable
  have eA := hbad A nA hA hnA n0 p.1 hp.1.1 hp.1.2
  have eB := hbad B nB hB hnB n0 p.2 hp.2.1 hp.2.2
  have hfinP : Cf * ENNReal.ofReal (pTail c α gb n0) ≠ ⊤ := ENNReal.mul_ne_top hCfTop ENNReal.ofReal_ne_top
  have fA : ∀ᵐ ω ∂P, truncM P Z α gb G n0 A nA f p.1 ω < ⊤ := ae_lt_top' hmA.aemeasurable
    (ne_top_of_le_ne_top hCfTop ((lintegral_truncM_le hZ hZm hZc n0 hf.measurable (hA.meas p.1 hp.1.1) hGV.meas
      (hnA.cont p.1 hp.1.1).measurable).trans (hFn nA hnA p.1 hp.1.1 hp.1.2)))
  have fB : ∀ᵐ ω ∂P, truncM P Z α gb G n0 B nB f p.2 ω < ⊤ := ae_lt_top' hmB.aemeasurable
    (ne_top_of_le_ne_top hCfTop ((lintegral_truncM_le hZ hZm hZc n0 hf.measurable (hB.meas p.2 hp.2.1) hGV.meas
      (hnB.cont p.2 hp.2.1).measurable).trans (hFn nB hnB p.2 hp.2.1 hp.2.2)))
  have gA : ∀ᵐ ω ∂P, badM P Z α gb G n0 A nA f p.1 ω < ⊤ := ae_lt_top' hbA.aemeasurable (ne_top_of_le_ne_top hfinP eA)
  have gB : ∀ᵐ ω ∂P, badM P Z α gb G n0 B nB f p.2 ω < ⊤ := ae_lt_top' hbB.aemeasurable (ne_top_of_le_ne_top hfinP eB)
  have hpt : ∀ᵐ ω ∂P, ENNReal.ofReal |(regM P Z α A nA f p.1 ω).toReal - (regM P Z α B nB f p.2 ω).toReal| ≤
      ENNReal.ofReal |(truncM P Z α gb G n0 A nA f p.1 ω).toReal - (truncM P Z α gb G n0 B nB f p.2 ω).toReal| +
        badM P Z α gb G n0 A nA f p.1 ω + badM P Z α gb G n0 B nB f p.2 ω := by
    filter_upwards [fA, fB, gA, gB] with ω h1 h2 h3 h4
    rw [regM_eq α gb G n0 A nA f p.1 ω ((measurable_goodW_joint hGV.meas gb _).comp
        (measurable_const.prodMk measurable_id))
        ((measurable_wickZ_joint (hA.meas p.1 hp.1.1) (measurable_cov_diag (hA.meas p.1 hp.1.1) hZc)).comp
          (measurable_const.prodMk measurable_id)) (hf.measurable.mul (hnA.cont p.1 hp.1.1).measurable),
      regM_eq α gb G n0 B nB f p.2 ω ((measurable_goodW_joint hGV.meas gb _).comp
        (measurable_const.prodMk measurable_id))
        ((measurable_wickZ_joint (hB.meas p.2 hp.2.1) (measurable_cov_diag (hB.meas p.2 hp.2.1) hZc)).comp
          (measurable_const.prodMk measurable_id)) (hf.measurable.mul (hnB.cont p.2 hp.2.1).measurable)]
    exact ofReal_abs_sub_le h1.ne h3.ne h2.ne h4.ne
  calc ∫⁻ ω, ENNReal.ofReal |(regM P Z α A nA f p.1 ω).toReal - (regM P Z α B nB f p.2 ω).toReal| ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal |(truncM P Z α gb G n0 A nA f p.1 ω).toReal -
          (truncM P Z α gb G n0 B nB f p.2 ω).toReal| + badM P Z α gb G n0 A nA f p.1 ω +
          badM P Z α gb G n0 B nB f p.2 ω) ∂P := lintegral_mono_ae hpt
    _ = ∫⁻ ω, ENNReal.ofReal |(truncM P Z α gb G n0 A nA f p.1 ω).toReal -
          (truncM P Z α gb G n0 B nB f p.2 ω).toReal| ∂P + ∫⁻ ω, badM P Z α gb G n0 A nA f p.1 ω ∂P +
          ∫⁻ ω, badM P Z α gb G n0 B nB f p.2 ω ∂P := by
        rw [lintegral_add_right _ hbB, lintegral_add_right _ hbA]
    _ ≤ ε / 2 + Cf * ENNReal.ofReal (pTail c α gb n0) + Cf * ENNReal.ofReal (pTail c α gb n0) := by
        gcongr
    _ = ε / 2 + 2 * (Cf * ENNReal.ofReal (pTail c α gb n0)) := by ring
    _ ≤ ε / 2 + ε / 2 := by gcongr
    _ = ε := ENNReal.add_halves ε

end LBMHigherDim
