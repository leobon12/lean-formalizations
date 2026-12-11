import LBMHigherDim.PCAF.Strict
import GMCTilings.Clock.Revuz

/-!
# The potential of the clock and the Green martingale (blueprint L2, Theorem L2.10(c))

`killedF ν R ω t = F^ν_{t ∧ τ_R}(ω)`. For `x ∈ B(0,R)`:
* `lintegral_totalMass_killedF`: `E_x F_{τ_R} = g_R[ν](x)` (limit of `E_x A^{2^{-k}}_{τ_R} = g_R[ν * ρ_{2^{-k}}](x)` by uniform
  integrability, GMCTilings' `lintegral_eq_of_tendsto_of_sq_le`);
* `isEnergyPair_killedF`: the stopped clock satisfies the hypotheses of Lemma L2.8 with potential process `g_R[ν](B_t) 1{t<τ_R}`;
* `hasGreenMartingale_pcafClock_of`: the martingale characterization (5.6) (prototype `HasGreenMartingale`);
* `ae_eq_killedF_of_isEnergyPair`: uniqueness among killed CAFs with potential `g_R[ν]` (Lemma L2.8(b) with `c_D = 0`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim.PCAF

open BouRabeeGwynne ParameterizedWalk GMCTilings

variable {d : ℕ} {ν : Measure (Euc d)} {R : ℝ}

theorem pcafClock_congr {ω ω' : BrownianPath d} {t : ℝ≥0} (h : ∀ s ≤ t, ω s = ω' s) :
    pcafClock ν ω t = pcafClock ν ω' t := by
  unfold pcafClock
  congr 1; funext k; congr 1
  exact clockApprox_congr ν (dyadic_pos k) ω h

theorem measurable_pcafClock_uncurry [IsLocallyFiniteMeasure ν] :
    Measurable fun p : ℝ≥0 × BrownianPath d => pcafClock ν p.2 p.1 := by
  have hk : ∀ k : ℕ, Measurable (Function.uncurry fun (s : ℝ≥0) (ω : BrownianPath d) =>
      clockApprox ν ((1 / 2) ^ k) ω s) := fun k =>
    measurable_uncurry_of_continuous_of_measurable (fun ω => continuous_clockApprox ν (dyadic_pos k) ω)
      (fun s => measurable_clockApprox_path ν (dyadic_pos k) s)
  exact Measurable.limsup fun k => (hk k).ennreal_ofReal

/-- `F^ν_{t ∧ τ_R}`. -/
noncomputable def killedF (ν : Measure (Euc d)) (R : ℝ) (ω : BrownianPath d) (t : ℝ≥0) : ℝ≥0∞ :=
  pcafClock ν ω (stopTimeAt R t ω)

attribute [local irreducible] pcafClock in
theorem measurable_killedF [IsLocallyFiniteMeasure ν] (t : ℝ≥0) : Measurable fun ω => killedF ν R ω t := by
  unfold killedF
  exact measurable_pcafClock_uncurry.comp ((measurable_stopTimeAt R t).prodMk measurable_id)

theorem measurable_killedF_pathSigma [IsLocallyFiniteMeasure ν] (t : ℝ≥0) :
    Measurable[pathSigma d t] fun ω => killedF ν R ω t := by
  refine measurable_pathSigma_of_stop (measurable_killedF t) fun ω => ?_
  unfold killedF
  rw [stopTimeAt_stopPath]
  exact pcafClock_congr fun s hs => by rw [stopPath_apply, min_eq_left (hs.trans (stopTimeAt_le R t ω))]

theorem killedF_of_le {t : ℝ≥0} {ω : BrownianPath d} (h : exitBall R ω ≤ t) :
    killedF ν R ω t = pcafClock ν ω (exitBall R ω).toNNReal := by
  unfold killedF; rw [stopTimeAt_of_le h]

theorem totalMass_killedF_of_le [IsLocallyFiniteMeasure ν] {t : ℝ≥0} {ω : BrownianPath d} (h : exitBall R ω ≤ t) :
    totalMass (killedF ν R ω) = killedF ν R ω t := by
  have hm : Monotone (killedF ν R ω) := fun a b hab => monotone_pcafClock ω (by
    rw [stopTimeAt_eq_pw, stopTimeAt_eq_pw]; exact ParameterizedWalk.stopTimeAt_mono _ hab ω)
  refine le_antisymm (iSup_le fun n => ?_) (le_totalMass hm t)
  rcases le_total (n : ℝ≥0) t with hn | hn
  · exact hm hn
  · rw [killedF_of_le h, killedF_of_le (h.trans (by exact_mod_cast hn))]

theorem monotone_killedF [IsLocallyFiniteMeasure ν] (ω : BrownianPath d) : Monotone (killedF ν R ω) :=
  fun a b hab => monotone_pcafClock ω (by
    rw [stopTimeAt_eq_pw, stopTimeAt_eq_pw]; exact ParameterizedWalk.stopTimeAt_mono _ hab ω)

/-- Additivity before `τ_R`, on `Λ`. -/
theorem totalMass_killedF_add [IsLocallyFiniteMeasure ν] {t : ℝ≥0} {ω : BrownianPath d} (hω : ClockExists ν ω)
    (ht : (t : ℝ≥0∞) < exitBall R ω) :
    totalMass (killedF ν R ω) = killedF ν R ω t + totalMass (killedF ν R (shiftPath t ω)) := by
  have hstep : ∀ s : ℝ≥0, killedF ν R ω (t + s) = killedF ν R ω t + killedF ν R (shiftPath t ω) s := by
    intro s
    unfold killedF
    rw [stopTimeAt_add ht, stopTimeAt_of_ge ht.le, ClockExists.pcafClock_add hω]
  have hm := monotone_killedF (ν := ν) (R := R) ω
  rw [← iSup_eq_totalMass hm, ← iSup_eq_totalMass (monotone_killedF _), ENNReal.add_iSup]
  apply le_antisymm
  · refine iSup_le fun s => ?_
    calc killedF ν R ω s ≤ killedF ν R ω (t + s) := hm le_add_self
      _ = _ := hstep s
      _ ≤ _ := le_iSup (fun s => killedF ν R ω t + killedF ν R (shiftPath t ω) s) s
  · exact iSup_le fun s => (hstep s).symm.le.trans (le_iSup _ _)

theorem totalMass_killedF_sub [IsLocallyFiniteMeasure ν] (t : ℝ≥0) {ω : BrownianPath d} (hω : ClockExists ν ω) :
    totalMass (killedF ν R ω) - killedF ν R ω t =
      if (t : ℝ≥0∞) < exitBall R ω then totalMass (killedF ν R (shiftPath t ω)) else 0 := by
  split_ifs with ht
  · rw [totalMass_killedF_add hω ht, ENNReal.add_sub_cancel_left]
    unfold killedF; exact ClockExists.pcafClock_ne_top hω _
  · rw [totalMass_killedF_of_le (not_lt.mp ht), tsub_self]

theorem measurable_totalMass_killedF [IsLocallyFiniteMeasure ν] :
    Measurable fun ω => totalMass (killedF ν R ω) :=
  Measurable.iSup fun n => measurable_killedF n

/-- `g_R[ν * ρ_{2^{-k}}](y) → g_R[ν](y)` (Lemma L2.9(c)). -/
theorem tendsto_greenPot_mollMeas (hd : 2 ≤ d) (hG : GreenBallFacts d) (hν : IsKatoPB ν) (hR : 0 < R) (y : Euc d) :
    Tendsto (fun k : ℕ => greenPot R (mollMeas ν ((1 / 2) ^ k)) y) atTop (𝓝 (greenPot R ν y)) := by
  obtain ⟨C, c, hC, hc, hrate⟩ := exists_greenPot_moll_rate hd hG hν hR
  obtain ⟨M, hM, -⟩ := exists_greenPot_le hd hG hν hR
  have hfin : greenPot R ν y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (hM y)
  have hk : ∀ k : ℕ, (0 : ℝ) < (1 / 2) ^ k := fun k => by positivity
  have hk1 : ∀ k : ℕ, ((1 : ℝ) / 2) ^ k ≤ 1 := fun k => pow_le_one₀ (by norm_num) (by norm_num)
  have hδ : Tendsto (fun k : ℕ => ENNReal.ofReal (C * (((1 : ℝ) / 2) ^ k) ^ c)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    have h1 : Tendsto (fun k : ℕ => ((1 : ℝ) / 2) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h2 : Tendsto (fun k : ℕ => (((1 : ℝ) / 2) ^ k) ^ c) atTop (𝓝 0) := by
      have := (Real.continuousAt_rpow_const 0 c (Or.inr hc.le)).tendsto.comp h1
      rwa [Real.zero_rpow hc.ne'] at this
    simpa using h2.const_mul C
  have hup : Tendsto (fun k : ℕ => greenPot R ν y + ENNReal.ofReal (C * (((1 : ℝ) / 2) ^ k) ^ c)) atTop
      (𝓝 (greenPot R ν y)) := by simpa using tendsto_const_nhds.add hδ
  have hlow : Tendsto (fun k : ℕ => greenPot R ν y - ENNReal.ofReal (C * (((1 : ℝ) / 2) ^ k) ^ c)) atTop
      (𝓝 (greenPot R ν y)) := by
    simpa using ENNReal.Tendsto.sub tendsto_const_nhds hδ (Or.inl hfin)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hup (fun k => ?_) (fun k => (hrate _ (hk k) (hk1 k) y).1)
  exact tsub_le_iff_right.mpr (hrate _ (hk k) (hk1 k) y).2

/-- **Theorem L2.10(c), the potential**: `E_y F^ν_{τ_R} = g_R[ν](y)` for `y ∈ B(0,R)`. -/
theorem lintegral_totalMass_killedF (hd : 2 ≤ d) (hMk : BMMarkovPlus d) (hOcc : BMOccupation d) (hG : GreenBallFacts d)
    (hν : IsKatoPB ν) (hR : 0 < R) {y : Euc d} (hy : y ∈ ball (0 : Euc d) R) :
    ∫⁻ ω, totalMass (killedF ν R ω) ∂(bm y) = greenPot R ν y := by
  have := hν.1
  obtain ⟨M, hM⟩ := isEnergyPair_killedClock hd hMk hOcc hG hν hR
  have hk : ∀ k : ℕ, (0 : ℝ) < (1 / 2) ^ k := fun k => by positivity
  have hk1 : ∀ k : ℕ, ((1 : ℝ) / 2) ^ k ≤ 1 := fun k => pow_le_one₀ (by norm_num) (by norm_num)
  refine lintegral_eq_of_tendsto_of_sq_le (X := fun k ω => totalMass (killedClock ν ((1 / 2) ^ k) R ω))
    (fun k => measurable_totalMass_killedClock (hk k)) ?_ (B := 2 * M * M) (by simp [ENNReal.mul_eq_top])
    (fun k => (hM _ (hk k) (hk1 k) y hy).lintegral_sq_le') ?_
  · filter_upwards [ae_clockExists hd hMk hOcc hG hν y, ae_exitBall_ne_top hd hOcc hG hR hy] with ω hω hτ
    have hle : exitBall R ω ≤ (exitBall R ω).toNNReal := (ENNReal.coe_toNNReal hτ).ge
    simp_rw [totalMass_killedClock_of_le (hk _) hle, killedClock_of_le hle]
    rw [totalMass_killedF_of_le hle, killedF_of_le hle]
    exact ClockExists.tendsto_pcafClock hω _
  · simp_rw [lintegral_totalMass_killedClock hOcc (hk _) hR hy]
    exact tendsto_greenPot_mollMeas hd hG hν hR y

/-- The potential process `g_R[ν](B_t) 1{t < τ_R}` of the stopped clock. -/
noncomputable def greenKilled (ν : Measure (Euc d)) (R : ℝ) (t : ℝ≥0) (ω : BrownianPath d) : ℝ≥0∞ :=
  if (t : ℝ≥0∞) < exitBall R ω then greenPot R ν (ω t) else 0

theorem measurable_greenKilled [IsLocallyFiniteMeasure ν] (t : ℝ≥0) : Measurable[pathSigma d t] (greenKilled ν R t) := by
  unfold greenKilled
  refine Measurable.ite (measurableSet_lt_exitBall R t) ?_ measurable_const
  exact (measurable_greenPot R).comp (measurable_eval_pathSigma le_rfl)

/-- `g_R[ν](B_{t∧τ_R}) = g_R[ν](B_t) 1{t<τ_R}` (`g_R[ν]` vanishes off the open ball). -/
theorem greenPot_stopTimeAt (t : ℝ≥0) (ω : BrownianPath d) :
    greenPot R ν (ω (stopTimeAt R t ω)) = greenKilled ν R t ω := by
  unfold greenKilled
  split_ifs with ht
  · rw [stopTimeAt_of_ge ht.le]
  · have hτ : exitBall R ω ≤ t := not_lt.mp ht
    rw [stopTimeAt_of_le hτ]
    exact greenPot_eq_zero (exitBall_not_mem (ne_top_of_le_ne_top ENNReal.coe_ne_top hτ))

/-- **The stopped clock satisfies the hypotheses of Lemma L2.8** with potential process `g_R[ν](B_t) 1{t<τ_R}`. -/
theorem isEnergyPair_killedF (hd : 2 ≤ d) (hMk : BMMarkovPlus d) (hOcc : BMOccupation d) (hG : GreenBallFacts d)
    (hν : IsKatoPB ν) (hR : 0 < R) :
    ∃ M : ℝ≥0, ∀ x ∈ ball (0 : Euc d) R, IsEnergyPair (plusFiltration d) (bm x) (killedF ν R) (greenKilled ν R) M := by
  have := hν.1
  obtain ⟨M, hM, -⟩ := exists_greenPot_le hd hG hν hR
  refine ⟨M, fun x hx => ⟨fun t => ?_, ?_, fun t => ?_, fun t ω => ?_, fun t Z hZ => ?_⟩⟩
  · exact (measurable_killedF_pathSigma t).mono (pathSigma_le_pathSigmaPlus t) le_rfl
  · filter_upwards [ae_clockExists hd hMk hOcc hG hν x, ae_exitBall_ne_top hd hOcc hG hR hx] with ω hω hτ
    refine ⟨?_, monotone_killedF ω, ?_, ?_⟩
    · unfold killedF
      have : stopTimeAt R 0 ω = 0 := le_antisymm (stopTimeAt_le R 0 ω) bot_le
      rw [this, pcafClock_zero]
    · unfold killedF
      refine (ClockExists.continuous_pcafClock hω).comp ?_
      simp_rw [stopTimeAt_eq_pw]
      exact ParameterizedWalk.continuous_stopTimeAt _ ω
    · rw [totalMass_killedF_of_le (t := (exitBall R ω).toNNReal) (ENNReal.coe_toNNReal hτ).ge]
      unfold killedF; exact ClockExists.pcafClock_ne_top hω _
  · exact (measurable_greenKilled t).mono (pathSigma_le_pathSigmaPlus t) le_rfl
  · unfold greenKilled
    split_ifs
    · exact hM _
    · exact bot_le
  · set g : BrownianPath d → ℝ≥0∞ := fun ω => Z ω * (if (t : ℝ≥0∞) < exitBall R ω then 1 else 0) with hgdef
    have hS : MeasurableSet[pathSigmaPlus d t] {ω : BrownianPath d | (t : ℝ≥0∞) < exitBall R ω} :=
      pathSigma_le_pathSigmaPlus t _ (measurableSet_lt_exitBall R t)
    have hg : Measurable[pathSigmaPlus d t] g := hZ.mul (Measurable.ite hS measurable_const measurable_const)
    have h := hMk x t g hg _ (measurable_totalMass_killedF (ν := ν) (R := R))
    have e1 : ∀ᵐ ω ∂(bm x), Z ω * (totalMass (killedF ν R ω) - killedF ν R ω t) =
        g ω * totalMass (killedF ν R (shiftPath t ω)) := by
      filter_upwards [ae_clockExists hd hMk hOcc hG hν x] with ω hω
      rw [totalMass_killedF_sub t hω]
      by_cases ht : (t : ℝ≥0∞) < exitBall R ω <;> simp [hgdef, ht]
    have e2 : ∀ ω, Z ω * greenKilled ν R t ω = g ω * ∫⁻ ω', totalMass (killedF ν R ω') ∂(bm (ω t)) := by
      intro ω
      unfold greenKilled
      by_cases ht : (t : ℝ≥0∞) < exitBall R ω
      · simp only [hgdef, ht, ite_true, mul_one]
        rw [lintegral_totalMass_killedF hd hMk hOcc hG hν hR (mem_ball_of_lt_exitBall ht)]
      · simp [hgdef, ht]
    rw [lintegral_congr_ae e1]
    simp_rw [e2]
    exact h

/-- **Theorem L2.10(c), (5.6)**: `g_R[ν](B_{t∧τ_R}) + F^ν_{t∧τ_R}` is a `P_x`-martingale for `(𝓕⁺_t)`, `x ∈ B(0,R)`
(prototype `HasGreenMartingale`). -/
theorem hasGreenMartingale_pcafClock_of (hd : 2 ≤ d) (hMk : BMMarkovPlus d) (hOcc : BMOccupation d)
    (hG : GreenBallFacts d) (hν : IsKatoPB ν) : HasGreenMartingale (pcafClock ν) ν := by
  have := hν.1
  intro R hR x hx
  obtain ⟨M, hM⟩ := isEnergyPair_killedF hd hMk hOcc hG hν hR
  have hA := hM x hx
  refine ⟨fun t => ⟨?_, hA.integrable_toReal_apply t⟩, fun s t hst E hE => ?_⟩
  · filter_upwards [hA.ae_lt_top] with ω hω using (hω t).ne
  · have key : ∀ u : ℝ≥0, MeasurableSet[pathSigmaPlus d u] E →
        ∫ ω in E, ((greenPot R ν (ω (stopTimeAt R u ω))).toReal + (pcafClock ν ω (stopTimeAt R u ω)).toReal) ∂(bm x) =
          ∫ ω in E, (totalMass (killedF ν R ω)).toReal ∂(bm x) := by
      intro u hu
      have h1 := hA.setIntegral_totalMass_eq u (s := E) hu
      simp_rw [greenPot_stopTimeAt]
      rw [h1, add_comm]
      exact integral_add (hA.integrable_toReal_U u).integrableOn (hA.integrable_toReal_apply u).integrableOn
    rw [key t ((pathSigmaPlus_mono hst) E hE), key s hE]

/-- **Uniqueness (Theorem L2.10(c))**: a killed CAF on `B(0,R)` (in the sense of the hypotheses of Lemma L2.8) with potential
`g_R[ν]` coincides `P_x`-a.s. with `F^ν_{·∧τ_R}`. -/
theorem ae_eq_killedF_of_isEnergyPair (hd : 2 ≤ d) (hMk : BMMarkovPlus d) (hOcc : BMOccupation d)
    (hG : GreenBallFacts d) (hν : IsKatoPB ν) (hR : 0 < R) {x : Euc d} (hx : x ∈ ball (0 : Euc d) R)
    {A : BrownianPath d → ℝ≥0 → ℝ≥0∞} {c : ℝ≥0}
    (hA : IsEnergyPair (plusFiltration d) (bm x) A (greenKilled ν R) c) :
    ∀ᵐ ω ∂(bm x), ∀ t, A ω t = killedF ν R ω t := by
  obtain ⟨M, hM⟩ := isEnergyPair_killedF hd hMk hOcc hG hν hR
  have hF := hM x hx
  have h := hA.lintegral_iSup_sq_sub_le hF (cD := 0) (fun t ω => by simp) (fun t ω => by simp)
  simp only [ENNReal.coe_zero, mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, nonpos_iff_eq_zero] at h
  have hmeas : AEMeasurable (fun ω => ⨆ t, ENNReal.ofReal (((A ω t).toReal - (killedF ν R ω t).toReal) ^ 2)) (bm x) := by
    have := hν.1
    have e : (fun ω => ⨆ t, ENNReal.ofReal (((A ω t).toReal - (killedF ν R ω t).toReal) ^ 2)) =ᵐ[bm x]
        fun ω => ⨆ q : ℚ, ENNReal.ofReal (((A ω (q : ℝ).toNNReal).toReal - (killedF ν R ω (q : ℝ).toNNReal).toReal) ^ 2) := by
      filter_upwards [hA.path, hF.path] with ω ha hb
      refine iSup_eq_iSup_rat (ENNReal.continuous_ofReal.comp (((ENNReal.continuousOn_toReal.comp_continuous ha.2.2.1
        fun t => ne_top_of_le_ne_top ha.2.2.2 (le_totalMass ha.2.1 t)).sub (ENNReal.continuousOn_toReal.comp_continuous
          hb.2.2.1 fun t => ne_top_of_le_ne_top hb.2.2.2 (le_totalMass hb.2.1 t))).pow 2))
    refine AEMeasurable.congr ?_ e.symm
    exact (Measurable.iSup fun q => ((((hA.measurable_apply _).ennreal_toReal).sub
      ((hF.measurable_apply _).ennreal_toReal)).pow_const 2).ennreal_ofReal).aemeasurable
  have h0 := (lintegral_eq_zero_iff' hmeas).mp h
  filter_upwards [h0, hA.ae_lt_top, hF.ae_lt_top] with ω hω ha hb t
  have h1 : ENNReal.ofReal (((A ω t).toReal - (killedF ν R ω t).toReal) ^ 2) = 0 :=
    le_antisymm ((le_iSup (fun t => ENNReal.ofReal (((A ω t).toReal - (killedF ν R ω t).toReal) ^ 2)) t).trans
      (le_of_eq hω)) bot_le
  rw [ENNReal.ofReal_eq_zero] at h1
  have h2 : (A ω t).toReal = (killedF ν R ω t).toReal := by nlinarith [sq_nonneg ((A ω t).toReal - (killedF ν R ω t).toReal)]
  exact (ENNReal.toReal_eq_toReal_iff' (ha t).ne (hb t).ne).mp h2

end LBMHigherDim.PCAF
