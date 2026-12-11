import GMCTilings.Normalizer.Mixture

/-!
# Proposition 4.4: `0 < Z < ∞`, clause (a) of Theorem 1.1

`star_bound` is (4.1) with Proposition 4.2 and the Peyrière formula (4.b). `lintegral_phiZ_le`: its average over the levels. `coneW_le_liminf` and Fatou in `z` bound `𝔚` under the cone, for every truncation `A`
and every `R`. Monotone convergence in `A`, and Fatou in `R` with `rootL_eventually_eq`, give `Z < ∞`. `Z > 0` since the root ratio is positive on the good set.

**Named inputs.** `normalizer_pos_finite`: `MassBoundsInput`, `ConeMassInput`, `InsertionInput` (Lemma 4.D), `Input4H` (T4 Corollary 5.7(d)). `Discharge.lean` discharges all of them.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace GMCTilings.Normalizer

open HigherDimLQGMetric BouRabeeGwynne GMCTilings.Voronoi GMCTilings.Poisson
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-! ### (★): (4.1), Proposition 4.2, (4.b) -/

/-- **(4.1) + Proposition 4.2 + (4.f)**. -/
theorem star_bound {γ : ℝ} (hγ : InRange d γ) (hinsγ : InsertionInput d γ) (hinsα : InsertionInput d (alpha d γ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℝ, 1 ≤ m → ∀ A : ℝ≥0∞,
      ∫⁻ z in D0 d, ENNReal.ofReal (qDens (alpha d γ) z) * ∫⁻ g, rootFz d γ m A (g + insF (alpha d γ) z) z ∂normLGFLaw d ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC, h42⟩ := prop42 hγ hinsγ
  refine ⟨C, hC, fun m hm1 A => ?_⟩
  have hm : 0 < m := by linarith
  have hF : Measurable fun p : DistRd d × Euc d => rootFz d γ m A p.1 p.2 := measurable_rootFz γ A measurable_const measurable_fst measurable_snd
  rw [← hinsα.one (fun g z => rootFz d γ m A g z) hF]
  set c := ENNReal.ofReal (m ^ (-theta d γ)) with hc
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  -- the inner bound
  have hinner : ∀ g : DistRd d, ∫⁻ z in D0 d, rootFz d γ m A g z ∂gmc (alpha d γ) g ≤ c * ∫⁻ N, sumClip (D0 d) N ∂pppLaw (lamM γ m g) := by
    intro g
    have hν := isLocallyFiniteMeasure_gmc (alpha d γ) g
    have hp := (isPoissonLaw_pppLaw (lamM γ m g)).prob
    have hj : Measurable fun q : Euc d × Config (Euc d) => c * rootSum (D0 d) q.2 (gmc (alpha d γ) g) q.1 :=
      (measurable_rootSum measurableSet_D0 measurable_snd measurable_const measurable_fst).const_mul c
    calc ∫⁻ z in D0 d, rootFz d γ m A g z ∂gmc (alpha d γ) g
        ≤ ∫⁻ z in D0 d, ∫⁻ N, c * rootSum (D0 d) N (gmc (alpha d γ) g) z ∂pppLaw (lamM γ m g) ∂gmc (alpha d γ) g :=
          lintegral_mono fun z => lintegral_mono fun N => min_le_right _ _
      _ = ∫⁻ N, ∫⁻ z in D0 d, c * rootSum (D0 d) N (gmc (alpha d γ) g) z ∂gmc (alpha d γ) g ∂pppLaw (lamM γ m g) :=
          lintegral_lintegral_swap hj.aemeasurable
      _ = ∫⁻ N, c * ∫⁻ z in D0 d, rootSum (D0 d) N (gmc (alpha d γ) g) z ∂gmc (alpha d γ) g ∂pppLaw (lamM γ m g) := by
          simp_rw [lintegral_const_mul' _ _ hct]
      _ ≤ ∫⁻ N, c * sumClip (D0 d) N ∂pppLaw (lamM γ m g) := by
          refine lintegral_mono fun N => ?_
          have h1 := lintegral_rootSum_le measurableSet_D0 N (gmc (alpha d γ) g)
          rw [locPart_of_isLocallyFinite] at h1
          gcongr
      _ = _ := lintegral_const_mul' _ _ hct
  calc ∫⁻ g, ∫⁻ z in D0 d, rootFz d γ m A g z ∂gmc (alpha d γ) g ∂normLGFLaw d
      ≤ ∫⁻ g, c * ∫⁻ N, sumClip (D0 d) N ∂pppLaw (lamM γ m g) ∂normLGFLaw d := lintegral_mono hinner
    _ = c * ∫⁻ g, ∫⁻ N, sumClip (D0 d) N ∂pppLaw (lamM γ m g) ∂normLGFLaw d := lintegral_const_mul' _ _ hct
    _ ≤ c * ENNReal.ofReal (C * m ^ theta d γ) := by gcongr; exact h42 m hm1
    _ = ENNReal.ofReal C := by
        rw [hc, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have : m ^ (-theta d γ) * (C * m ^ theta d γ) = C * (m ^ (-theta d γ) * m ^ theta d γ) := by ring
        rw [this, ← Real.rpow_add hm]
        simp

/-- The average of (★) over the levels. -/
theorem lintegral_phiZ_le {γ : ℝ} (hγ : InRange d γ) {C : ℝ} (A : ℝ≥0∞)
    (hstar : ∀ m : ℝ, 1 ≤ m → ∀ A : ℝ≥0∞, ∫⁻ z in D0 d, ENNReal.ofReal (qDens (alpha d γ) z) * ∫⁻ g, rootFz d γ m A (g + insF (alpha d γ) z) z ∂normLGFLaw d ≤ ENNReal.ofReal C)
    {n : ℕ} (hn : 1 ≤ n) : ∫⁻ z in D0 d, ENNReal.ofReal (qDens (alpha d γ) z) * phiZ d γ A z n ≤ ENNReal.ofReal C := by
  have hd2 : 2 ≤ d := by have := hγ.three_le; omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hne : ENNReal.ofReal n ≠ 0 := (ENNReal.ofReal_pos.2 hn0).ne'
  have hit : (ENNReal.ofReal n)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hne
  have hq : Measurable (qDens (d := d) (alpha d γ)) := by
    unfold qDens
    have := (continuous_sphPot (d := d) hd2).measurable
    fun_prop
  have hT := measurable_tZ_param hd2 γ A
  have hj : Measurable fun p : Euc d × ℝ => ENNReal.ofReal (qDens (alpha d γ) p.1) * tZ d γ A p.1 p.2 :=
    (hq.comp measurable_fst).ennreal_ofReal.mul hT
  have e : ∀ z, ENNReal.ofReal (qDens (alpha d γ) z) * phiZ d γ A z n =
      (ENNReal.ofReal n)⁻¹ * ∫⁻ b in Ioc (0 : ℝ) n, ENNReal.ofReal (qDens (alpha d γ) z) * tZ d γ A z b := by
    intro z
    unfold phiZ
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    ring
  simp_rw [e]
  rw [lintegral_const_mul' _ _ hit, lintegral_lintegral_swap hj.aemeasurable]
  have hb : ∫⁻ b in Ioc (0 : ℝ) n, ∫⁻ z in D0 d, ENNReal.ofReal (qDens (alpha d γ) z) * tZ d γ A z b ≤ ENNReal.ofReal n * ENNReal.ofReal C := by
    calc _ ≤ ∫⁻ _ in Ioc (0 : ℝ) n, ENNReal.ofReal C := by
          refine setLIntegral_mono' measurableSet_Ioc fun b hb => ?_
          have hb0 : 0 < b := hb.1
          exact hstar _ (Real.one_le_exp (mul_nonneg hγ.pos.le hb0.le)) A
      _ = _ := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]
  calc _ ≤ (ENNReal.ofReal n)⁻¹ * (ENNReal.ofReal n * ENNReal.ofReal C) := by gcongr
    _ = _ := by rw [← mul_assoc, ENNReal.inv_mul_cancel hne ENNReal.ofReal_ne_top, one_mul]

/-! ### The limit `ε ↓ 0` -/

lemma tendsto_exp_mul_zero {ε : ℕ → ℝ} (h : Tendsto ε atTop (𝓝 0)) (a : ℝ) : Tendsto (fun k => Real.exp (a * ε k)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun k => a * ε k) atTop (𝓝 0) := by simpa using h.const_mul a
  have h2 := (Real.continuous_exp.tendsto 0).comp h1
  simpa [Function.comp_def] using h2

section Limit

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}

/-- `ε ↓ 0`. -/
theorem coneW_le_liminf (hγ : InRange d γ) (hI : Input4H d γ) (H : IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P) {z : Euc d} (hz : z ∈ D0 d)
    (hGγ : ∀ᵐ g ∂normLGFLaw d, ∃ μ, IsGMCLimit γ (gZ (alpha d γ) z g) μ) (hGα : ∀ᵐ g ∂normLGFLaw d, ∃ μ, IsGMCLimit (alpha d γ) (gZ (alpha d γ) z g) μ)
    {R : ℝ} (hR : 0 < R) {A : ℝ≥0∞} (hA0 : A ≠ 0) (hAt : A ≠ ⊤) :
    ∫⁻ f, coneW d γ (alpha d γ) R A f ∂P.map h ≤ liminf (phiZ d γ A z) atTop := by
  have hPm : IsProbabilityMeasure (P.map h) := (Measure.isProbabilityMeasure_map_iff H.measurable.aemeasurable).2 inferInstance
  set L := liminf (phiZ d γ A z) atTop with hL
  by_cases hLt : L = ⊤
  · rw [hLt]
    exact le_top
  let εs : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hε0 : ∀ k, 0 < εs k := fun k => by positivity
  have hεlim : Tendsto εs atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hbd := fun k => coneW_le_add (R := R) (ε := εs k) hγ hI H hz hGγ hGα hR (hε0 k) hA0 hAt
  -- the factor
  have hc : Tendsto (fun k => ENNReal.ofReal (Real.exp (alpha d γ * εs k))) atTop (𝓝 1) := by
    have h1 := tendsto_exp_mul_zero hεlim (alpha d γ)
    have h2 := (ENNReal.continuous_ofReal.tendsto 1).comp h1
    simpa [Function.comp_def] using h2
  -- the error
  have hK : Tendsto (fun k => Real.exp (γ * εs k) - Real.exp (-(γ * εs k))) atTop (𝓝 0) := by
    have h1 := tendsto_exp_mul_zero hεlim γ
    have h2 : Tendsto (fun k => Real.exp (-(γ * εs k))) atTop (𝓝 1) := by
      simpa [neg_mul] using tendsto_exp_mul_zero hεlim (-γ)
    simpa using h1.sub h2
  have hE : Tendsto (fun k => ∫⁻ f, coneE d γ R (Real.exp (γ * εs k) - Real.exp (-(γ * εs k))) f ∂P.map h) atTop (𝓝 0) := by
    have hlim0 := tendsto_lintegral_of_dominated_convergence (μ := P.map h) (F := fun k f => coneE d γ R (Real.exp (γ * εs k) - Real.exp (-(γ * εs k))) f)
      (f := fun _ => 0) (fun _ => 1) (fun k => measurable_coneE d γ R _) (fun k => ae_of_all _ fun f => coneE_le d γ R _ f) (by simp)
      (ae_of_all _ fun f => ?_)
    · simpa using hlim0
    · have h1 : Tendsto (fun k => (Real.exp (γ * εs k) - Real.exp (-(γ * εs k))) * ((gmc γ f) (closedBall 0 R)).toReal) atTop (𝓝 0) := by
        simpa using hK.mul_const ((gmc γ f) (closedBall 0 R)).toReal
      have h2 : Continuous nzProb := ENNReal.continuous_ofReal.comp (by fun_prop : Continuous fun t : ℝ => 1 - Real.exp (-t))
      have h3 := (h2.tendsto 0).comp h1
      simpa [nzProb, coneE, Function.comp_def] using h3
  -- the limit of the bound
  have hRHS : Tendsto (fun k => ENNReal.ofReal (Real.exp (alpha d γ * εs k)) * L +
      (ENNReal.ofReal (Real.exp (alpha d γ * εs k)) + 1) * A * ∫⁻ f, coneE d γ R (Real.exp (γ * εs k) - Real.exp (-(γ * εs k))) f ∂P.map h) atTop (𝓝 (1 * L + (1 + 1) * A * 0)) := by
    refine (ENNReal.Tendsto.mul_const hc (Or.inr hLt)).add ?_
    refine ENNReal.Tendsto.mul (ENNReal.Tendsto.mul_const (hc.add tendsto_const_nhds) (Or.inr hAt)) (Or.inr (by simp)) hE (Or.inr ?_)
    exact ENNReal.mul_ne_top (by simp) hAt
  simp only [one_mul, mul_zero, add_zero] at hRHS
  exact ge_of_tendsto' hRHS hbd

end Limit

/-! ### The bound on `𝔚` under the cone -/

section Bound

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}

/-- `Z₀ = ∫_{D₀} q_α > 0`. -/
lemma lintegral_qDens_ne_zero (hd : 2 ≤ d) (β : ℝ) : ∫⁻ z in D0 d, ENNReal.ofReal (qDens β z) ≠ 0 := by
  have hc : ∫⁻ _ in D0 d, ENNReal.ofReal (Real.exp (-(β ^ 2 * cAH d))) ≤ ∫⁻ z in D0 d, ENNReal.ofReal (qDens β z) := by
    refine setLIntegral_mono' measurableSet_D0 fun z hz => ENNReal.ofReal_le_ofReal (le_qDens hd β ?_)
    have : ‖z‖ < 1 / 4 := by simpa using hz
    linarith
  rw [setLIntegral_const] at hc
  have h1 : ENNReal.ofReal (Real.exp (-(β ^ 2 * cAH d))) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have h2 : volume (D0 d) ≠ 0 := (measure_ball_pos volume _ (by norm_num)).ne'
  intro h0
  rw [h0] at hc
  exact mul_ne_zero h1 h2 (le_antisymm hc zero_le)

/-- Almost surely the field `G_z` has its two limits. -/
lemma ae_exists_limit_gZ (hγ : InRange d γ) {β : ℝ} (hβ0 : 0 < β) (hβ : β ≤ γ) (z : Euc d) :
    ∀ᵐ g ∂normLGFLaw d, ∃ μ, IsGMCLimit β (gZ (alpha d γ) z g) μ := by
  have hd3 := hγ.three_le
  have hd2 : 2 ≤ d := by omega
  have hh : IsCovField (id : DistRd d → DistRd d) (normLGFLaw d) := IsNormalizedLGF.isCovField hd2 (normLGFLaw_spec d hd2).2.1
  have hα := hγ.alpha_pos
  have hαγ := hγ.alpha_lt_gamma
  have hq := hγ.lt_quarter
  exact hh.ae_exists_isGMCLimit_insW hd3 (mul_nonneg hβ0.le hα.le) (by nlinarith) z

/-- **The bound on `𝔚`**: uniform in `R` and in the truncation. -/
theorem exists_bound_coneW (hγ : InRange d γ) (hinsγ : InsertionInput d γ) (hinsα : InsertionInput d (alpha d γ)) (hI : Input4H d γ)
    (H : IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P) :
    ∃ C' : ℝ≥0∞, C' ≠ ⊤ ∧ ∀ R : ℝ, 0 < R → ∀ A : ℝ≥0∞, A ≠ 0 → A ≠ ⊤ → ∫⁻ f, coneW d γ (alpha d γ) R A f ∂P.map h ≤ C' := by
  have hd3 := hγ.three_le
  have hd2 : 2 ≤ d := by omega
  obtain ⟨C, hC, hstar⟩ := star_bound hγ hinsγ hinsα
  set α := alpha d γ with hαdef
  have hZ₀ := lintegral_qDens_ne_zero hd2 α (d := d)
  set Z₀ := ∫⁻ z in D0 d, ENNReal.ofReal (qDens α z) with hZ₀def
  refine ⟨ENNReal.ofReal C / Z₀, ENNReal.div_ne_top ENNReal.ofReal_ne_top hZ₀, fun R hR A hA0 hAt => ?_⟩
  have hq : Measurable (qDens (d := d) α) := by
    unfold qDens
    have := (continuous_sphPot (d := d) hd2).measurable
    fun_prop
  have hqm : Measurable fun z : Euc d => ENNReal.ofReal (qDens α z) := hq.ennreal_ofReal
  have hPm : IsProbabilityMeasure (P.map h) := (Measure.isProbabilityMeasure_map_iff H.measurable.aemeasurable).2 inferInstance
  set E := ∫⁻ f, coneW d γ α R A f ∂P.map h with hE
  have hphi : ∀ n : ℕ, Measurable fun z : Euc d => ENNReal.ofReal (qDens α z) * phiZ d γ A z n := by
    intro n
    refine hqm.mul (Measurable.const_mul ?_ _)
    exact (measurable_tZ_param hd2 γ A).lintegral_prod_right'
  have hle : ∀ z ∈ D0 d, ENNReal.ofReal (qDens α z) * E ≤ liminf (fun n => ENNReal.ofReal (qDens α z) * phiZ d γ A z n) atTop := by
    intro z hz
    rw [ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top]
    gcongr
    exact coneW_le_liminf hγ hI H hz (ae_exists_limit_gZ hγ hγ.pos le_rfl z) (ae_exists_limit_gZ hγ hγ.alpha_pos hγ.alpha_lt_gamma.le z) hR hA0 hAt
  have hmain : Z₀ * E ≤ ENNReal.ofReal C := by
    calc Z₀ * E = ∫⁻ z in D0 d, ENNReal.ofReal (qDens α z) * E := (lintegral_mul_const _ hqm).symm
      _ ≤ ∫⁻ z in D0 d, liminf (fun n => ENNReal.ofReal (qDens α z) * phiZ d γ A z n) atTop := setLIntegral_mono' measurableSet_D0 hle
      _ ≤ liminf (fun n : ℕ => ∫⁻ z in D0 d, ENNReal.ofReal (qDens α z) * phiZ d γ A z n) atTop := lintegral_liminf_le hphi
      _ ≤ ENNReal.ofReal C := by
          refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
          filter_upwards [eventually_ge_atTop 1] with n hn
          exact lintegral_phiZ_le hγ A (fun m hm A => hstar m hm A) hn
  rw [ENNReal.le_div_iff_mul_le (Or.inl hZ₀) (Or.inr ENNReal.ofReal_ne_top), mul_comm]
  exact hmain

end Bound

/-! ### The cone: from `𝔚` to `Z` -/

/-- The law of the restriction of a Poisson process. -/
theorem lintegral_pppLaw_restrict {M : Config (Euc d)} [SigmaFinite M] {B : Set (Euc d)} (hB : MeasurableSet B)
    {Φ : Config (Euc d) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ N, Φ N ∂pppLaw (M.restrict B) = ∫⁻ N, Φ (N.restrict B) ∂pppLaw M := by
  have h1 := (isPoissonLaw_pppLaw M).restrict hB
  rw [← (GMCTilings.Poisson.pppLaw_spec (M.restrict B)).2 _ h1, lintegral_map hΦ (measurable_config_restrict hB)]

lemma iSup_min_natCast (x : ℝ≥0∞) : ⨆ n : ℕ, min ((n : ℝ≥0∞) + 1) x = x := by
  refine le_antisymm (iSup_le fun n => min_le_right _ _) (le_of_forall_lt fun c hc => ?_)
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hc.ne_top
  exact lt_of_lt_of_le (lt_min (hn.trans (by simp [ENNReal.lt_add_right])) hc) (le_iSup (fun n : ℕ => min ((n : ℝ≥0∞) + 1) x) n)

/-- `𝔚` without truncation, as an integral of the unit-intensity process. -/
theorem coneW_top (β₁ β₂ R : ℝ) (f : DistRd d) :
    coneW d β₁ β₂ R ⊤ f = ∫⁻ N, rootL R (N.restrict (closedBall 0 R)) ((gmc β₂ f).restrict (closedBall 0 R)) ∂pppLaw (gmc β₁ f) := by
  have := isLocallyFiniteMeasure_gmc β₁ f
  unfold coneW rootW
  rw [lintegral_pppLaw_restrict measurableSet_closedBall (measurable_rootW_integrand R ⊤ _)]
  simp

/-- `𝔚` without truncation is the supremum of the truncations. -/
theorem coneW_top_eq_iSup (β₁ β₂ R : ℝ) (f : DistRd d) :
    coneW d β₁ β₂ R ⊤ f = ⨆ n : ℕ, coneW d β₁ β₂ R ((n : ℝ≥0∞) + 1) f := by
  unfold coneW rootW
  rw [← lintegral_iSup (fun n => measurable_rootW_integrand R _ _) ?_]
  · refine lintegral_congr fun N => ?_
    rw [iSup_min_natCast]
    simp
  · intro i j hij N
    refine min_le_min ?_ le_rfl
    have : (i : ℝ≥0∞) ≤ j := by exact_mod_cast hij
    gcongr

/-- `Y`: the root ratio as a limit of the local functionals. -/
noncomputable def rootY (β : ℝ) (f : DistRd d) (N : Config (Euc d)) : ℝ≥0∞ :=
  liminf (fun R : ℕ => rootL R (N.restrict (closedBall 0 (R : ℝ))) ((gmc β f).restrict (closedBall 0 (R : ℝ)))) atTop

theorem measurable_rootY (β : ℝ) : Measurable fun p : DistRd d × Config (Euc d) => rootY β p.1 p.2 := by
  refine Measurable.liminf fun R => ?_
  exact measurable_rootL _ ((measurable_config_restrict measurableSet_closedBall).comp measurable_snd)
    ((measurable_config_restrict measurableSet_closedBall).comp ((measurable_gmc β).comp measurable_fst))

/-- On the good set, `Y` is the root ratio. -/
theorem rootRatio_eq_rootY (hd : 1 ≤ d) (β : ℝ) (f : DistRd d) {N : Config (Euc d)} (hN : N ∈ goodSet d) :
    rootRatio (gmc β f) (nuclei N) = rootY β f N := by
  have := isLocallyFiniteMeasure_gmc β f
  obtain ⟨R₀, hR₀⟩ := rootL_eventually_eq hd hN (gmc β f)
  unfold rootY
  refine (Tendsto.liminf_eq ?_).symm
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop R₀] with R hR
  exact (hR₀ R hR).symm

/-- On the good set, the root ratio is positive. -/
theorem rootRatio_ne_zero (hd : 1 ≤ d) (ν : Measure (Euc d)) [IsLocallyFiniteMeasure ν] {N : Config (Euc d)} (hN : N ∈ goodSet d) :
    rootRatio ν (nuclei N) ≠ 0 := by
  have hgood := isGoodNuclei_of_mem_goodSet hd hN
  have hroot := hgood.root_mem
  unfold rootRatio
  intro h0
  rcases ENNReal.div_eq_zero_iff.1 h0 with h1 | h1
  · exact hgood.pi_ne_zero _ hroot.1 h1
  · have hb := hgood.bounded_cell _ hroot.1
    exact hb.measure_lt_top.ne h1

/-! ### Proposition 4.4 -/

lemma isPoissonLaw_pppLaw' (γ : ℝ) (f : DistRd d) : IsPoissonLaw (gmc γ f) (pppLaw (gmc γ f)) := by
  have := isLocallyFiniteMeasure_gmc γ f
  exact isPoissonLaw_pppLaw _

section Final

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}

/-- `Z` as the integral of `Y`, on the good set. -/
theorem normalizer_eq_lintegral_rootY (hd : 1 ≤ d) {f : DistRd d} (hf : pppLaw (gmc γ f) (goodSet d)ᶜ = 0) (β : ℝ) :
    ∫⁻ N, rootRatio (gmc β f) (nuclei N) ∂pppLaw (gmc γ f) = ∫⁻ N, rootY β f N ∂pppLaw (gmc γ f) := by
  refine lintegral_congr_ae ?_
  have hae : ∀ᵐ N ∂pppLaw (gmc γ f), N ∈ goodSet d := by
    rw [ae_iff]
    exact hf
  filter_upwards [hae] with N hN
  exact rootRatio_eq_rootY hd β f hN

/-- Almost every field of the cone has good Poisson configurations. -/
theorem ae_map_pppLaw_goodSet_compl (hγ : InRange d γ) (hm : MassBoundsInput) (hc : ConeMassInput) (H : IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P) :
    ∀ᵐ f ∂P.map h, pppLaw (gmc γ f) (goodSet d)ᶜ = 0 := by
  have hd1 : 1 ≤ d := by have := hγ.three_le; omega
  have hσ : ∀ f : DistRd d, SigmaFinite (gmc γ f) := fun f => by
    have := isLocallyFiniteMeasure_gmc γ f
    infer_instance
  have hset : MeasurableSet {f : DistRd d | pppLaw (gmc γ f) (goodSet d)ᶜ = 0} :=
    (GMCTilings.Poisson.measurable_pppLaw_apply measurableSet_goodSet.compl (measurable_gmc γ) hσ) (measurableSet_singleton 0)
  refine (ae_map_iff H.measurable.aemeasurable (p := fun f => pppLaw (gmc γ f) (goodSet d)ᶜ = 0) hset).2 ?_
  filter_upwards [hm d γ hγ Ω inferInstance P inferInstance h H, hc d γ hγ Ω inferInstance P inferInstance h H] with ω h1 h2
  have := pppLaw_smul_goodSet_compl hd1 h1 h2 (c := 1) one_pos
  simpa using this

lemma measurable_lintegral_rootY (γ β : ℝ) : Measurable fun f : DistRd d => ∫⁻ N, rootY β f N ∂pppLaw (gmc γ f) := by
  have hσ : ∀ f : DistRd d, SigmaFinite (gmc γ f) := fun f => by
    have := isLocallyFiniteMeasure_gmc γ f
    infer_instance
  have hI : Measurable fun f : DistRd d => gmc γ f := measurable_gmc γ
  have hY : Measurable fun q : DistRd d × Config (Euc d) => rootY β q.1 q.2 := measurable_rootY β
  have h1 := Measurable.lintegral_kernel_prod_right' (κ := pppKernel hI hσ) hY
  exact h1

lemma exists_of_ae_and {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {p q : X → Prop} (h1 : ∀ᵐ x ∂μ, p x) (h2 : ∀ᵐ x ∂μ, q x) :
    ∃ x, p x ∧ q x := (h1.and h2).exists

/-- A nonnegative measurable function with zero integral vanishes almost everywhere. -/
lemma ae_eq_zero_of_lintegral {X : Type*} [MeasurableSpace X] {μ : Measure X} {u : X → ℝ≥0∞} (hu : Measurable u) (h0 : ∫⁻ x, u x ∂μ = 0) :
    ∀ᵐ x ∂μ, u x = 0 := (lintegral_eq_zero_iff hu).1 h0

omit [IsProbabilityMeasure P] in
/-- The positivity in Proposition 4.4. -/
theorem lintegral_rootY_pos (hd1 : 1 ≤ d) [IsProbabilityMeasure (P.map h)] (β : ℝ) (hgood : ∀ᵐ f ∂P.map h, pppLaw (gmc γ f) (goodSet d)ᶜ = 0) :
    0 < ∫⁻ f, ∫⁻ N, rootY β f N ∂pppLaw (gmc γ f) ∂P.map h := by
  refine pos_iff_ne_zero.2 fun h0 => ?_
  obtain ⟨f, hf0, hfg⟩ := exists_of_ae_and (ae_eq_zero_of_lintegral (measurable_lintegral_rootY γ β) h0) hgood
  have hp := (isPoissonLaw_pppLaw' γ f).prob
  have hYm : Measurable (rootY β f) := by
    refine Measurable.liminf fun R => ?_
    exact measurable_rootL _ (measurable_config_restrict measurableSet_closedBall) measurable_const
  have hae : ∀ᵐ N ∂pppLaw (gmc γ f), N ∈ goodSet d := by
    rw [ae_iff]
    exact hfg
  obtain ⟨N, hNY, hNg⟩ := exists_of_ae_and (ae_eq_zero_of_lintegral hYm hf0) hae
  have := isLocallyFiniteMeasure_gmc β f
  exact rootRatio_ne_zero hd1 (gmc β f) hNg ((rootRatio_eq_rootY hd1 β f hNg).trans hNY)

omit [IsProbabilityMeasure P] in
/-- The finiteness in Proposition 4.4. -/
theorem lintegral_rootY_le {β : ℝ} {C' : ℝ≥0∞} (hC' : ∀ R : ℝ, 0 < R → ∀ A : ℝ≥0∞, A ≠ 0 → A ≠ ⊤ → ∫⁻ f, coneW d γ β R A f ∂P.map h ≤ C') :
    ∫⁻ f, ∫⁻ N, rootY β f N ∂pppLaw (gmc γ f) ∂P.map h ≤ C' := by
  have hbound : ∀ R : ℕ, 1 ≤ R → ∫⁻ f, coneW d γ β R ⊤ f ∂P.map h ≤ C' := by
    intro R hR
    have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
    simp_rw [coneW_top_eq_iSup]
    rw [lintegral_iSup (fun n => measurable_coneW d γ _ R _) ?_]
    · refine iSup_le fun n => hC' R hR0 _ (by simp) (by simp)
    · intro i j hij f
      unfold coneW rootW
      refine lintegral_mono fun N => min_le_min ?_ le_rfl
      have : (i : ℝ≥0∞) ≤ j := by exact_mod_cast hij
      gcongr
  have hinner : ∀ f : DistRd d, ∫⁻ N, rootY β f N ∂pppLaw (gmc γ f) ≤ liminf (fun R : ℕ => coneW d γ β R ⊤ f) atTop := by
    intro f
    simp_rw [coneW_top]
    refine lintegral_liminf_le fun R => ?_
    exact measurable_rootL _ (measurable_config_restrict measurableSet_closedBall) measurable_const
  calc ∫⁻ f, ∫⁻ N, rootY β f N ∂pppLaw (gmc γ f) ∂P.map h
      ≤ ∫⁻ f, liminf (fun R : ℕ => coneW d γ β R ⊤ f) atTop ∂P.map h := lintegral_mono hinner
    _ ≤ liminf (fun R : ℕ => ∫⁻ f, coneW d γ β R ⊤ f ∂P.map h) atTop := lintegral_liminf_le fun R => measurable_coneW d γ _ R _
    _ ≤ C' := by
        refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
        filter_upwards [eventually_ge_atTop 1] with R hR
        exact hbound R hR

/-- **Proposition 4.4**: `0 < Z < ∞`. -/
theorem normalizer_pos_finite (hγ : InRange d γ) (hm : MassBoundsInput) (hc : ConeMassInput) (hinsγ : InsertionInput d γ)
    (hinsα : InsertionInput d (alpha d γ)) (hI : Input4H d γ) (H : IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P) :
    0 < normalizer d γ (P.map h) ∧ normalizer d γ (P.map h) < ⊤ := by
  have hd1 : 1 ≤ d := by have := hγ.three_le; omega
  have hPm : IsProbabilityMeasure (P.map h) := (Measure.isProbabilityMeasure_map_iff H.measurable.aemeasurable).2 inferInstance
  have hgood := ae_map_pppLaw_goodSet_compl hγ hm hc H
  have hZ : normalizer d γ (P.map h) = ∫⁻ f, ∫⁻ N, rootY (alpha d γ) f N ∂pppLaw (gmc γ f) ∂P.map h := by
    unfold normalizer
    refine lintegral_congr_ae ?_
    filter_upwards [hgood] with f hf
    exact normalizer_eq_lintegral_rootY hd1 hf _
  rw [hZ]
  obtain ⟨C', hC't, hC'⟩ := exists_bound_coneW hγ hinsγ hinsα hI H
  exact ⟨lintegral_rootY_pos hd1 _ hgood, (lintegral_rootY_le hC').trans_lt (lt_top_iff_ne_top.2 hC't)⟩

end Final

/-- **Clause (a) of Theorem 1.1**, as the interface `NormalizerInput` of ARCHITECTURE §4. -/
theorem normalizerInput_of (hm : MassBoundsInput) (hc : ConeMassInput)
    (hins : ∀ (d : ℕ) (γ : ℝ), InRange d γ → InsertionInput d γ ∧ InsertionInput d (alpha d γ))
    (hI : ∀ (d : ℕ) (γ : ℝ), InRange d γ → Input4H d γ) : NormalizerInput := by
  intro d γ hγ Ω _ P _ h H
  exact normalizer_pos_finite hγ hm hc (hins d γ hγ).1 (hins d γ hγ).2 (hI d γ hγ) H

end GMCTilings.Normalizer
