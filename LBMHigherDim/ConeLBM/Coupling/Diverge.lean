import LBMHigherDim.ConeLBM.Coupling.Bounds

/-!
# Proposition L6.8 (d): the cone clock diverges from `0` (`ConeDivergeInput`)

The blueprint proves Step 1 by the exact scaling of the cone at the random radii `r_a` (Lemma L5.16(c), (L6.a)). Here the
coupled cone is compared at the deterministic radii `2^n` with the log-singular GMC `µ̄'' = µ_{h − β'' log|·|, α}`,
`β'' = β − 2ε`, `ε = (Q − β)/6`, whose scaling is SPEC1's Lemma L3.5:
* (domination, `exists_cplDens_ge`, `cplGMC_ge_restrict`) on `B̄(0, 2·2^n)`, `µ⋆ ≥ D_n µ̄''` with
  `D_n = e^{−α(4ε n log 2 + K)}`;
* (scaling, `ae_specCut_scale`) under `normLGFLaw ⊗ P_0`, `F^{µ̄''|B̄(0,2·2^n)}_{4^n} = λ_n Y∘T_n` with `λ_n = 2^{nϰ''} e^{α h_{2^n}(0)}`,
  `Y = F^{µ̄''|B̄(0,2)}_1`, and `T_n = (h^{0,2^n}, B^{(2^n)})` preserves the law (SPEC1 `map_zoom_prod_scalePath`);
* (`Y > 0`, `ae_specCut_clock_ne_zero`) the clock of `µ̄''` is strictly increasing from `0` (SPEC1 `ae_isAdmissible_specGMC`);
* (growth) `D_n λ_n ≥ e^{3αε n log 2 − 2αK} → ∞` pointwise, by the sublinearity of `S`, `S⋆` (`ϰ'' = α(Q − β'')`);
* hence `P ⊗ P_0(sup_n F^⋆_{4^n} < ∞) ≤ P_0 ⊗ normLGFLaw(Y < 1/(j+1))` for every `j`, which tends to `0`.
No `0`–`1` law, no Borel–Cantelli and no random dilation are needed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open HigherDimLQGMetric GMCTilings GMCTilings.Cone BouRabeeGwynne ParameterizedWalk
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- `µ̄|_{B̄(0,R)}` for `µ̄ = µ_{h − β log|·|, α}`. -/
def specCut (d : ℕ) (γ β R : ℝ) (g : DistRd d) : Measure (Euc d) := (specGMC d γ β g).restrict (closedBall 0 R)

theorem measurable_specCut (d : ℕ) (γ β R : ℝ) : Measurable (specCut d γ β R) :=
  measurable_restrict_comp (measurable_specGMC d γ β) _ measurableSet_closedBall

/-- `Y = F^{µ̄|B̄(0,2)}_1` (measurable form, through `locFinCut`). -/
def specY (d : ℕ) (γ β : ℝ) (q : DistRd d × BrownianPath d) : ℝ≥0∞ :=
  pcafClock (locFinCut (specCut d γ β 2) q.1) q.2 1

theorem measurable_specY (d : ℕ) (γ β : ℝ) : Measurable (specY d γ β) :=
  measurable_pcafClock_locFinCut (measurable_specCut d γ β 2) 1

/-- The scaling map `T_c = (h^{0,c}, B^{(c)})`. -/
def zoomPair (c : ℝ≥0) (q : DistRd d × BrownianPath d) : DistRd d × BrownianPath d :=
  (originZoom c q.1, GMCTilings.scalePath 0 c q.2)

theorem measurable_zoomPair (c : ℝ≥0) : Measurable (zoomPair (d := d) c) :=
  ((measurable_originZoom _).comp measurable_fst).prodMk ((measurable_scalePath 0 _).comp measurable_snd)

/-- **`Y > 0`**: under `normLGFLaw ⊗ P_0`, a.s. the clock of `µ̄|_{B̄(0,2)}` is positive at time `1`. -/
theorem ae_specY_ne_zero {γ : ℝ} (hγ : Subcritical d γ) {β : ℝ} (hβ : β < GMCTilings.coupling d γ) :
    ∀ᵐ q ∂((normLGFLaw d).prod (bm (0 : Euc d))), specY d γ β q ≠ 0 := by
  have hd := hγ.two_le
  have hL1 := canonL1PhaseInput_alpha hγ
  have hA4 := originBallBoundInput hd hL1 hγ.alpha_pos (alpha_lt_sqrt hγ)
  have hB3 := gmcStrictMonoInput hγ hL1
  have := isProbabilityMeasure_normLGFLaw hd
  have hm : MeasurableSet {q : DistRd d × BrownianPath d | specY d γ β q ≠ 0} :=
    (measurableSet_singleton 0).compl.preimage (measurable_specY d γ β)
  rw [Measure.ae_prod_iff_ae_ae hm]
  filter_upwards [ae_isAdmissible_specGMC hγ hL1 hA4 hB3 hβ] with g hg
  have hlf : IsLocallyFiniteMeasure (specGMC d γ β g) := hg.1.1
  filter_upwards [hg.2 0, ae_bm_eval_zero (0 : Euc d)] with b hb hb0
  have hpos : ∀ n : ℕ, pcafClock (specGMC d γ β g) b (1 / ((n : ℝ≥0) + 1)) ≠ 0 := fun n => by
    have h1 := hb (show (0 : ℝ≥0) < 1 / ((n : ℝ≥0) + 1) by positivity)
    rw [PCAF.pcafClock_zero] at h1
    exact h1.ne'
  have hcut : IsLocallyFiniteMeasure (specCut d γ β 2 g) := by unfold specCut; infer_instance
  have h := pcafClock_pos_of_dominates (μ := specGMC d γ β g) (ν := specCut d γ β 2 g) (y := 0) two_pos
    one_ne_zero ENNReal.one_ne_top (by rw [one_smul]; rfl) hb0 hpos 0
  simp only [specY, locFinCut_of_isLocallyFinite hcut]
  simpa using h

/-- **The scaling identity** (SPEC1's Lemma L3.5 (b), restricted to balls): under `normLGFLaw ⊗ P_0`, a.s.
`F^{µ̄|B̄(0, c·2)}_{c²} = λ_c · Y ∘ T_c`. -/
theorem ae_specCut_scale {γ : ℝ} (hγ : Subcritical d γ) {β : ℝ} (hβ : β < GMCTilings.coupling d γ) {c : ℝ≥0}
    (hc : 0 < c) :
    ∀ᵐ q ∂((normLGFLaw d).prod (bm (0 : Euc d))),
      pcafClock (locFinCut (specCut d γ β ((c : ℝ) * 2)) q.1) q.2 (c ^ 2 * 1) =
        ENNReal.ofReal (zoomFactor (GMCTilings.alpha d γ) β c q.1) * specY d γ β (zoomPair c q) := by
  have hd := hγ.two_le
  have hL1 := canonL1PhaseInput_alpha hγ
  have hA4 := originBallBoundInput hd hL1 hγ.alpha_pos (alpha_lt_sqrt hγ)
  have := isProbabilityMeasure_normLGFLaw hd
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hm : MeasurableSet {q : DistRd d × BrownianPath d |
      pcafClock (locFinCut (specCut d γ β ((c : ℝ) * 2)) q.1) q.2 (c ^ 2 * 1) =
        ENNReal.ofReal (zoomFactor (GMCTilings.alpha d γ) β c q.1) * specY d γ β (zoomPair c q)} :=
    measurableSet_eq_fun (measurable_pcafClock_locFinCut (measurable_specCut d γ β _) _)
      ((ENNReal.measurable_ofReal.comp ((measurable_zoomFactor _ β _).comp measurable_fst)).mul
        ((measurable_specY d γ β).comp (measurable_zoomPair c)))
  rw [Measure.ae_prod_iff_ae_ae hm]
  have hK := ae_isKatoPB_specGMC hγ hL1 hA4 hβ
  filter_upwards [hK, ae_originZoom hd hc' hK, ae_scaleMeasure_specGMC hγ hL1 β hc] with g hg hgZ hsc
  have hKcut : IsKatoPB (specCut d γ β ((c : ℝ) * 2) g) := hg.1.mono Measure.restrict_le_self
  have hlf1 : IsLocallyFiniteMeasure (specCut d γ β ((c : ℝ) * 2) g) := hKcut.1
  have hlf2 : IsLocallyFiniteMeasure (specCut d γ β 2 (originZoom c g)) :=
    (hgZ.1.mono Measure.restrict_le_self).1
  filter_upwards [kato_scale hd hKcut hc 0 0] with b hb
  simp only [specY, zoomPair, locFinCut_of_isLocallyFinite hlf1, locFinCut_of_isLocallyFinite hlf2]
  rw [hb 1, specCut, scaleMeasure_restrict_closedBall _ hc' 2, hsc, Measure.restrict_smul,
    pcafClock_smul ENNReal.ofReal_ne_top]
  rfl

/-- The projection `((h, S⋆), B) ↦ (h, B)` pushes `cplLaw ⊗ P_0` to `normLGFLaw ⊗ P_0`. -/
theorem map_cplLaw_prod_bm (hd : 2 ≤ d) {κ : ℝ} (hκ : 0 < κ) :
    ((cplLaw d κ).prod (bm (0 : Euc d))).map
        (fun q : (DistRd d × C(ℝ, ℝ)) × BrownianPath d => (q.1.1, q.2)) = (normLGFLaw d).prod (bm 0) := by
  have := isProbabilityMeasure_normLGFLaw hd
  have := (radialInput_lgfRadialLaw' hd).isProbabilityMeasure_coneRadialLaw hκ
  have hπ : Measurable fun q : (DistRd d × C(ℝ, ℝ)) × BrownianPath d => (q.1.1, q.2) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  refine (Measure.prod_eq fun A C hA hC => ?_).symm
  have e : (fun q : (DistRd d × C(ℝ, ℝ)) × BrownianPath d => (q.1.1, q.2)) ⁻¹' (A ×ˢ C) =
      (A ×ˢ (univ : Set C(ℝ, ℝ))) ×ˢ C := by ext q; simp
  rw [Measure.map_apply hπ (hA.prod hC), e, Measure.prod_prod, cplLaw, Measure.prod_prod, measure_univ, mul_one]

/-- `Q₀(Y < 1/(j+1)) → 0`. -/
theorem tendsto_measure_specY_lt {γ : ℝ} (hγ : Subcritical d γ) {β : ℝ} (hβ : β < GMCTilings.coupling d γ) :
    Tendsto (fun j : ℕ => ((normLGFLaw d).prod (bm (0 : Euc d))) {q | specY d γ β q < ENNReal.ofReal (1 / (j + 1))})
      atTop (𝓝 0) := by
  have hd := hγ.two_le
  have := isProbabilityMeasure_normLGFLaw hd
  set Q₀ := (normLGFLaw d).prod (bm (0 : Euc d))
  have hY := measurable_specY d γ β
  have hY0 : Q₀ {q | specY d γ β q = 0} = 0 := by
    have h := ae_specY_ne_zero hγ hβ
    simpa using ae_iff.1 h
  have hdec : Antitone fun j : ℕ => {q | specY d γ β q < ENNReal.ofReal (1 / ((j : ℝ) + 1))} := by
    intro i j hij q hq
    refine lt_of_lt_of_le hq (ENNReal.ofReal_le_ofReal ?_)
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    gcongr
  have hinter : (⋂ j : ℕ, {q | specY d γ β q < ENNReal.ofReal (1 / ((j : ℝ) + 1))}) ⊆ {q | specY d γ β q = 0} := by
    intro q hq
    simp only [mem_iInter, mem_ofPred_eq] at hq ⊢
    by_contra hne
    obtain ⟨m, hm⟩ := ENNReal.exists_inv_nat_lt hne
    have h1 := hq m
    have h2 : ENNReal.ofReal (1 / ((m : ℝ) + 1)) ≤ (m : ℝ≥0∞)⁻¹ := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
      refine ENNReal.inv_le_inv.2 ?_
      rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
      exact le_self_add
    exact absurd (h1.trans_le h2) (not_lt.2 hm.le)
  have hlimj := tendsto_measure_iInter_atTop (μ := Q₀)
    (fun j => (measurableSet_lt hY measurable_const).nullMeasurableSet) hdec ⟨0, measure_ne_top _ _⟩
  rwa [measure_mono_null hinter hY0] at hlimj

/-- **Growth of the prefactor**: on `CplGood`, `D_n λ_n ≥ e^{3αε n log 2 − 2αK}` (`Q − β = 6ε`, `αQ = 2 + α²/2`). -/
theorem exp_le_prefactor {α β ε Qc K : ℝ} (hα : 0 < α) (hQ : α * Qc = 2 + α ^ 2 / 2) (hε : Qc - β = 6 * ε)
    {ω : DistRd d × C(ℝ, ℝ)} (hω : CplGood ω)
    (hK : ∀ n : ℕ, -(ε * (n * Real.log 2)) - K ≤ radPathM ω.1 (-(n * Real.log 2))) (n : ℕ) :
    Real.exp (3 * α * ε * (n * Real.log 2) - 2 * α * K) ≤
      Real.exp (-(α * (4 * ε * (n * Real.log 2) + K))) * zoomFactor α (β - 2 * ε) ((2 : ℝ) ^ n) ω.1 := by
  have h2n : ((2 : ℝ) ^ n) ^ specKappa α (β - 2 * ε) = Real.exp (n * Real.log 2 * specKappa α (β - 2 * ε)) := by
    rw [Real.rpow_def_of_pos (by positivity), Real.log_pow]
  rw [zoomFactor, h2n, ← radPathM_neg_eq_sphereAvg hω n, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  unfold specKappa
  have h1 := mul_le_mul_of_nonneg_left (hK n) hα.le
  set t := (n : ℝ) * Real.log 2 with ht
  have hβ : β = Qc - 6 * ε := by linarith
  subst hβ
  have hκ : 2 + α ^ 2 / 2 - α * (Qc - 6 * ε - 2 * ε) = 8 * α * ε := by linarith
  rw [hκ]
  nlinarith

/-- **The pointwise step**: for a good pair `(ω, b)` whose cone clock stays bounded along `4^n`, for every `j` eventually
`Y ∘ T_{2^n} < 1/(j+1)`. -/
theorem eventually_specY_lt {γ : ℝ} (hγ : Subcritical d γ) {β ε : ℝ} (hε : 0 < ε)
    (hε6 : GMCTilings.coupling d γ - β = 6 * ε) {ω : DistRd d × C(ℝ, ℝ)} {b : BrownianPath d} (h1 : CplGood ω)
    (h2 : IsKatoPB (cplGMC (GMCTilings.alpha d γ) β ω)) (h3 : IsKatoPB (specGMC d γ (β - 2 * ε) ω.1))
    (h4 : ∀ n : ℕ, pcafClock (locFinCut (specCut d γ (β - 2 * ε) ((((2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) * 2)) ω.1) b
        (((2 : ℝ≥0) ^ n) ^ 2 * 1) = ENNReal.ofReal (zoomFactor (GMCTilings.alpha d γ) (β - 2 * ε)
          (((2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) ω.1) * specY d γ (β - 2 * ε) (zoomPair ((2 : ℝ≥0) ^ n) (ω.1, b)))
    (hfin : ⨆ n : ℕ, pcafClock (cplGMC (GMCTilings.alpha d γ) β ω) b (((2 : ℝ≥0) ^ n) ^ 2 * 1) ≠ ⊤) (j : ℕ) :
    ∃ N : ℕ, ∀ n, N ≤ n →
      specY d γ (β - 2 * ε) (zoomPair ((2 : ℝ≥0) ^ n) (ω.1, b)) < ENNReal.ofReal (1 / (j + 1)) := by
  set α := GMCTilings.alpha d γ with hαdef
  have hα : 0 < α := hγ.alpha_pos
  have hlf : IsLocallyFiniteMeasure (cplGMC α β ω) := h2.1
  obtain ⟨K, hKd, hKS⟩ := exists_cplDens_ge (β := β) hα hε h1
  obtain ⟨L, hL⟩ := ENNReal.exists_nat_gt hfin
  -- the prefactor tends to infinity
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have htend : Tendsto (fun n : ℕ => Real.exp (3 * α * ε * (n * Real.log 2) - 2 * α * K)) atTop atTop := by
    refine Real.tendsto_exp_atTop.comp (tendsto_atTop_add_const_right _ _ ?_)
    have : Tendsto (fun n : ℕ => (3 * α * ε * Real.log 2) * (n : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)
    exact this.congr fun n => by ring
  obtain ⟨N, hN⟩ := eventually_atTop.1 (htend.eventually_ge_atTop (((L : ℝ) + 1) * (j + 1)))
  refine ⟨N, fun n hn => ?_⟩
  by_contra hY
  push Not at hY
  have hc : ((((2 : ℝ≥0) ^ n : ℝ≥0)) : ℝ) = (2 : ℝ) ^ n := by push_cast; rfl
  set D := Real.exp (-(α * (4 * ε * (n * Real.log 2) + K))) with hD
  set lam := zoomFactor α (β - 2 * ε) ((2 : ℝ) ^ n) ω.1 with hlam
  have hD0 : 0 ≤ D := (Real.exp_pos _).le
  have hlam0 : 0 ≤ lam := (zoomFactor_pos α _ (by positivity) ω.1).le
  -- domination
  have hdom := cplGMC_ge_restrict (β := β) (β'' := β - 2 * ε) (ω := ω) (D := D) (R := (2 : ℝ) ^ n * 2)
    (fun y hy => hKd n y (by linarith))
  have hcut : specCut d γ (β - 2 * ε) ((2 : ℝ) ^ n * 2) ω.1 =
      ((canonGMC α ω.1).withDensity (logDensity α (β - 2 * ε))).restrict (closedBall 0 ((2 : ℝ) ^ n * 2)) := by
    rw [specCut, specGMC_eq]; rfl
  have hlfc : IsLocallyFiniteMeasure (specCut d γ (β - 2 * ε) ((2 : ℝ) ^ n * 2) ω.1) :=
    (h3.mono Measure.restrict_le_self).1
  have hF := h4 n
  rw [hc, locFinCut_of_isLocallyFinite hlfc] at hF
  have hge : ENNReal.ofReal D * (ENNReal.ofReal lam * specY d γ (β - 2 * ε) (zoomPair ((2 : ℝ≥0) ^ n) (ω.1, b))) ≤
      pcafClock (cplGMC α β ω) b (((2 : ℝ≥0) ^ n) ^ 2 * 1) := by
    rw [← hF, ← pcafClock_smul ENNReal.ofReal_ne_top, hcut]
    exact pcafClock_mono_measure hdom b _
  have hpre := exp_le_prefactor (β := β) hα hγ.alpha_mul_coupling' hε6 h1 hKS n
  rw [← hD] at hpre
  have hbig : ((L : ℝ) + 1) * (j + 1) ≤ D * lam := (hN n hn).trans hpre
  have hlow : ENNReal.ofReal (L + 1) ≤ ENNReal.ofReal D * (ENNReal.ofReal lam * ENNReal.ofReal (1 / (j + 1))) := by
    rw [← ENNReal.ofReal_mul hlam0, ← ENNReal.ofReal_mul hD0]
    refine ENNReal.ofReal_le_ofReal ?_
    have hj : (0 : ℝ) < j + 1 := by positivity
    rw [← mul_assoc, mul_one_div, le_div_iff₀ hj]
    exact hbig
  have hcon : (L : ℝ≥0∞) < pcafClock (cplGMC α β ω) b (((2 : ℝ≥0) ^ n) ^ 2 * 1) := by
    calc (L : ℝ≥0∞) < ENNReal.ofReal (L + 1) := by
          rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
          exact ENNReal.lt_add_right (ENNReal.natCast_ne_top L) one_ne_zero
      _ ≤ _ := hlow
      _ ≤ _ := by gcongr
      _ ≤ _ := hge
  exact absurd (lt_of_lt_of_le hcon (le_iSup (fun n : ℕ =>
    pcafClock (cplGMC α β ω) b (((2 : ℝ≥0) ^ n) ^ 2 * 1)) n)) (not_lt.2 hL.le)

/-- **Proposition L6.8 (d), Step 1, on the coupled cone**: a.s., `P_0`-a.s. the clock of `µ⋆` diverges. -/
theorem ae_tendsto_pcafClock_cplGMC {γ : ℝ} (hγ : Subcritical d γ) {β κ : ℝ} (hβ : β < GMCTilings.coupling d γ)
    (hκ : 0 < κ) :
    ∀ᵐ ω ∂(cplLaw d κ), ∀ᵐ b ∂(bm (0 : Euc d)),
      Tendsto (pcafClock (cplGMC (GMCTilings.alpha d γ) β ω) b) atTop (𝓝 ⊤) := by
  have hd := hγ.two_le
  have := isProbabilityMeasure_normLGFLaw hd
  have := isProbabilityMeasure_cplLaw hd hκ
  set α := GMCTilings.alpha d γ with hαdef
  have hα : 0 < α := hγ.alpha_pos
  set ε := (GMCTilings.coupling d γ - β) / 6 with hεdef
  have hε : 0 < ε := by rw [hεdef]; linarith
  have hε6 : GMCTilings.coupling d γ - β = 6 * ε := by rw [hεdef]; ring
  have hβ''Q : β - 2 * ε < GMCTilings.coupling d γ := by linarith
  set Q := (cplLaw d κ).prod (bm (0 : Euc d)) with hQdef
  set Q₀ := (normLGFLaw d).prod (bm (0 : Euc d)) with hQ₀def
  have hπ : Measurable fun q : (DistRd d × C(ℝ, ℝ)) × BrownianPath d => (q.1.1, q.2) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hQπ : Q.map (fun q : (DistRd d × C(ℝ, ℝ)) × BrownianPath d => (q.1.1, q.2)) = Q₀ :=
    map_cplLaw_prod_bm hd hκ
  have hY := measurable_specY d γ (β - 2 * ε)
  set S : ℕ → ℕ → Set ((DistRd d × C(ℝ, ℝ)) × BrownianPath d) := fun j n =>
    {q | specY d γ (β - 2 * ε) (zoomPair ((2 : ℝ≥0) ^ n) (q.1.1, q.2)) < ENNReal.ofReal (1 / (j + 1))} with hSdef
  -- (1) `Q(⋃_N ⋂_{n ≥ N} S_{j,n}) ≤ Q₀(Y < 1/(j+1))`
  have hA : ∀ j : ℕ, Q (⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n), S j n) ≤
      Q₀ {q | specY d γ (β - 2 * ε) q < ENNReal.ofReal (1 / (j + 1))} := by
    intro j
    have hmono : Monotone fun N : ℕ => ⋂ n : ℕ, ⋂ (_ : N ≤ n), S j n := fun N N' h q hq => by
      simp only [mem_iInter] at hq ⊢
      exact fun n hn => hq n (h.trans hn)
    rw [hmono.measure_iUnion]
    refine iSup_le fun N => (measure_mono (iInter₂_subset N le_rfl)).trans (le_of_eq ?_)
    have hm : MeasurableSet {q : DistRd d × BrownianPath d |
        specY d γ (β - 2 * ε) q < ENNReal.ofReal (1 / (j + 1))} := measurableSet_lt hY measurable_const
    have e : S j N = (fun q : (DistRd d × C(ℝ, ℝ)) × BrownianPath d => (q.1.1, q.2)) ⁻¹'
        (zoomPair ((2 : ℝ≥0) ^ N) ⁻¹' {q | specY d γ (β - 2 * ε) q < ENNReal.ofReal (1 / (j + 1))}) := rfl
    rw [e, ← Measure.map_apply hπ ((measurable_zoomPair _) hm), hQπ,
      ← Measure.map_apply (measurable_zoomPair _) hm]
    rw [show Q₀.map (zoomPair ((2 : ℝ≥0) ^ N)) = Q₀ from map_zoom_prod_scalePath hd (by positivity)]
  -- (2) the good set
  have hgood : ∀ᵐ q ∂Q, CplGood q.1 ∧ IsKatoPB (cplGMC α β q.1) ∧ IsKatoPB (specGMC d γ (β - 2 * ε) q.1.1) ∧
      ∀ n : ℕ, pcafClock (locFinCut (specCut d γ (β - 2 * ε) ((((2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) * 2)) q.1.1) q.2
        (((2 : ℝ≥0) ^ n) ^ 2 * 1) = ENNReal.ofReal (zoomFactor α (β - 2 * ε) (((2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) q.1.1) *
          specY d γ (β - 2 * ε) (zoomPair ((2 : ℝ≥0) ^ n) (q.1.1, q.2)) := by
    have e1 : Q.map Prod.fst = cplLaw d κ := by
      rw [hQdef, Measure.map_fst_prod (μ := cplLaw d κ) (ν := bm (0 : Euc d)), measure_univ, one_smul]
    have hP : ∀ᵐ ω ∂(cplLaw d κ), CplGood ω ∧ IsKatoPB (cplGMC α β ω) ∧
        IsKatoPB (specGMC d γ (β - 2 * ε) ω.1) := by
      have hL1 := canonL1PhaseInput_alpha hγ
      have hA4 := originBallBoundInput hd hL1 hα (alpha_lt_sqrt hγ)
      have hs := ae_comp_of_ae_normLGFLaw hd (isNormalizedLGF_cplLaw hd hκ) (ae_isKatoPB_specGMC hγ hL1 hA4 hβ''Q)
      filter_upwards [ae_cplGood hd hκ, ae_isKatoPB_cplGMC hγ hβ hκ, hs] with ω h1 h2 h3
      exact ⟨h1, h2, h3.1⟩
    rw [← e1] at hP
    have hP' := ae_of_ae_map measurable_fst.aemeasurable hP
    have hsc : ∀ᵐ q ∂Q, ∀ n : ℕ,
        pcafClock (locFinCut (specCut d γ (β - 2 * ε) ((((2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) * 2)) q.1.1) q.2
          (((2 : ℝ≥0) ^ n) ^ 2 * 1) = ENNReal.ofReal (zoomFactor α (β - 2 * ε) (((2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) q.1.1) *
            specY d γ (β - 2 * ε) (zoomPair ((2 : ℝ≥0) ^ n) (q.1.1, q.2)) := by
      rw [ae_all_iff]
      intro n
      have h := ae_specCut_scale hγ hβ''Q (c := (2 : ℝ≥0) ^ n) (by positivity)
      rw [← hQ₀def, ← hQπ] at h
      exact ae_of_ae_map hπ.aemeasurable h
    filter_upwards [hP', hsc] with q h1 h2
    exact ⟨h1.1, h1.2.1, h1.2.2, h2⟩
  -- (3) the bad event is in `⋃_N ⋂_{n ≥ N} S_{j,n}` for every `j`
  have hbad : ∀ j : ℕ, Q {q | ⨆ n : ℕ, pcafClock (cplGMC α β q.1) q.2 (((2 : ℝ≥0) ^ n) ^ 2 * 1) ≠ ⊤} ≤
      Q₀ {q | specY d γ (β - 2 * ε) q < ENNReal.ofReal (1 / (j + 1))} := by
    intro j
    refine le_trans (measure_mono_ae ?_) (hA j)
    filter_upwards [hgood] with q hq hfin
    obtain ⟨N, hN⟩ := eventually_specY_lt hγ hε hε6 hq.1 hq.2.1 hq.2.2.1 hq.2.2.2 hfin j
    simp only [mem_iUnion, mem_iInter]
    exact ⟨N, fun n hn => hN n hn⟩
  have hnull : Q {q | ⨆ n : ℕ, pcafClock (cplGMC α β q.1) q.2 (((2 : ℝ≥0) ^ n) ^ 2 * 1) ≠ ⊤} = 0 :=
    le_antisymm (ge_of_tendsto (tendsto_measure_specY_lt hγ hβ''Q) (Eventually.of_forall hbad)) zero_le
  have hae : ∀ᵐ q ∂Q, ⨆ n : ℕ, pcafClock (cplGMC α β q.1) q.2 (((2 : ℝ≥0) ^ n) ^ 2 * 1) = ⊤ := by
    rw [ae_iff]; simpa using hnull
  filter_upwards [Measure.ae_ae_of_ae_prod hae, ae_isKatoPB_cplGMC hγ hβ hκ] with ω hω hK
  have hlf : IsLocallyFiniteMeasure (cplGMC α β ω) := hK.1
  filter_upwards [hω] with b hb
  have ht := tendsto_atTop_iSup (PCAF.monotone_pcafClock (ν := cplGMC α β ω) b)
  have htop : ⨆ t, pcafClock (cplGMC α β ω) b t = ⊤ :=
    top_le_iff.1 (hb ▸ iSup_le fun n => le_iSup (fun t => pcafClock (cplGMC α β ω) b t) _)
  rwa [htop] at ht

/-- **`ConeDivergeInput` (Proposition L6.8 (d), Step 1)**, for every subcritical `γ` and every `β < Q`. -/
theorem coneDivergeInput {γ : ℝ} (hγ : Subcritical d γ) {β : ℝ} (hβ : β < GMCTilings.coupling d γ) :
    ConeDivergeInput d (GMCTilings.alpha d γ) β (GMCTilings.coupling d γ - β) := by
  have hd := hγ.two_le
  have hκ : 0 < GMCTilings.coupling d γ - β := by linarith
  intro m hm
  have hE : MeasurableSet {ν : Measure (Euc d) | bm 0 {b | (ν, b) ∈ clockBddSet d} = 0} := by
    have hf := measurable_bm_section (measurableSet_clockBddSet (d := d))
    exact measurableSet_eq_fun (hf.comp (measurable_id.prodMk measurable_const)) measurable_const
  have hiff : ∀ ν : Measure (Euc d), IsKatoPB ν →
      ((∀ᵐ b ∂(bm 0), Tendsto (pcafClock ν b) atTop (𝓝 ⊤)) ↔ bm 0 {b | (ν, b) ∈ clockBddSet d} = 0) := by
    intro ν hK
    have e : locFinCut id ν = ν := locFinCut_of_isLocallyFinite (M := id) hK.1
    have := hK.1
    rw [ae_iff]
    refine Iff.of_eq (congrArg (fun s => bm 0 s = 0) ?_)
    ext b; simp only [clockBddSet, mem_ofPred_eq, e, tendsto_pcafClock_iff]
  have h1 := ae_coneLaw_of_cplGMC hd hγ.alpha_pos (alpha_sq_lt_two_mul hγ) hκ hm
    (hE.inter (measurableSet_isKatoPB hd))
    (by
      filter_upwards [ae_tendsto_pcafClock_cplGMC hγ hβ hκ, ae_isKatoPB_cplGMC hγ hβ hκ] with ω h1 h2
      exact ⟨(hiff _ h2).1 h1, h2⟩)
  filter_upwards [h1] with g hg
  exact (hiff _ hg.2).2 hg.1

end LBMHigherDim
