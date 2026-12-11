import LBMHigherDim.LBM.MollMeas

/-!
# Theorem L2.B, part 4: the measurable majorant and the per-field bounds

`moll_Gq`: `gapQ` of the clocks of `µ` and `µ_ε` (truncated), jointly measurable in `(h, B)`; `mollGP`: the measurable event
(`Λ` for both clocks, density formula at rational times). On it, `clockGap(τ_R)² ≤ moll_Gq` (`clockGap_sq_le_moll_Gq`); for a
good field, `P_x(mollGP) = 1` and `P_x(η₀² ≤ moll_Gq) ≤ η(32M+18)/η₀²`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- The measurable majorant of the squared gap. -/
noncomputable def mollGq (d : ℕ) (γ ε R : ℝ) (q : DistRd d × BrownianPath d) : ℝ≥0∞ :=
  gapQ (lbmGMC d γ q.1) (mollTrunc (GMCTilings.alpha d γ) ε q.1) R q.2

/-- The good-path event: `Λ` for both clocks and the density formula at rational times. -/
def mollGP (d : ℕ) (γ ε : ℝ) : Set (DistRd d × BrownianPath d) :=
  {q | GMCTilings.ClockExists (lbmGMC d γ q.1) q.2 ∧
    GMCTilings.ClockExists (mollTrunc (GMCTilings.alpha d γ) ε q.1) q.2 ∧
    ∀ r : ℚ, pcafClock (mollTrunc (GMCTilings.alpha d γ) ε q.1) q.2 (r : ℝ).toNNReal =
      ∫⁻ s in Ioc (0 : ℝ) ((r : ℝ).toNNReal : ℝ), ENNReal.ofReal (mollDensity (GMCTilings.alpha d γ) ε q.1 (q.2 s.toNNReal))}

theorem measurable_mollGq (hd : 2 ≤ d) (γ ε R : ℝ) : Measurable (mollGq d γ ε R) := by
  have hlf0 : ∀ g : DistRd d, IsLocallyFiniteMeasure (lbmGMC d γ g) := fun g => isLocallyFiniteMeasure_canonGMC hd _ g
  have hc : ∀ (M : DistRd d → Measure (Euc d)), Measurable M → (∀ g, IsLocallyFiniteMeasure (M g)) → ∀ r : ℚ,
      Measurable fun q : DistRd d × BrownianPath d => pcafClock (M q.1) q.2 (stopTimeAt R (r : ℝ).toNNReal q.2) := by
    intro M hM hlf r
    have h1 : Measurable fun q : DistRd d × BrownianPath d => (q, stopTimeAt R (r : ℝ).toNNReal q.2) :=
      measurable_id.prodMk ((PCAF.measurable_stopTimeAt R _).comp measurable_snd)
    exact Measurable.comp (g := fun p : (DistRd d × BrownianPath d) × ℝ≥0 => pcafClock (M p.1.1) p.1.2 p.2)
      (f := fun q : DistRd d × BrownianPath d => (q, stopTimeAt R (r : ℝ).toNNReal q.2))
      (measurable_pcafClock_family_uncurry hM hlf) h1
  refine Measurable.iSup fun r => ?_
  unfold gapTerm
  exact ((((hc _ (measurable_mollTrunc _ ε) (isLocallyFiniteMeasure_mollTrunc _ ε) r).ennreal_toReal).sub
    (hc _ (measurable_canonGMC' _) hlf0 r).ennreal_toReal).pow_const 2).ennreal_ofReal

theorem measurableSet_mollGP (hd : 2 ≤ d) (γ ε : ℝ) : MeasurableSet (mollGP d γ ε) := by
  have hlf0 : ∀ g : DistRd d, IsLocallyFiniteMeasure (lbmGMC d γ g) := fun g => isLocallyFiniteMeasure_canonGMC hd _ g
  have hF : Measurable fun p : (DistRd d × BrownianPath d) × ℝ =>
      ENNReal.ofReal (mollDensity (GMCTilings.alpha d γ) ε p.1.1 (p.1.2 p.2.toNNReal)) := by
    have heval : Measurable fun p : (DistRd d × BrownianPath d) × ℝ => p.1.2 p.2.toNNReal :=
      GMCTilings.measurable_comp_toNNReal (Z := fun p : (DistRd d × BrownianPath d) × ℝ => p.1.2) (T := fun p => p.2)
        (measurable_snd.comp measurable_fst) measurable_snd
    exact (Measurable.comp (g := fun p : DistRd d × Euc d => mollDensity (GMCTilings.alpha d γ) ε p.1 p.2)
      (f := fun p : (DistRd d × BrownianPath d) × ℝ => (p.1.1, p.1.2 p.2.toNNReal))
      (measurable_mollDensity_uncurry _ ε) ((measurable_fst.comp measurable_fst).prodMk heval)).ennreal_ofReal
  have e : mollGP d γ ε = {q | GMCTilings.ClockExists (lbmGMC d γ q.1) q.2} ∩
      {q | GMCTilings.ClockExists (mollTrunc (GMCTilings.alpha d γ) ε q.1) q.2} ∩
      ⋂ r : ℚ, {q | pcafClock (mollTrunc (GMCTilings.alpha d γ) ε q.1) q.2 (r : ℝ).toNNReal =
        ∫⁻ s in Ioc (0 : ℝ) ((r : ℝ).toNNReal : ℝ),
          ENNReal.ofReal (mollDensity (GMCTilings.alpha d γ) ε q.1 (q.2 s.toNNReal))} := by
    ext q; simp only [mollGP, Set.mem_ofPred_eq, mem_inter_iff, mem_iInter, and_assoc]
  rw [e]
  refine ((measurableSet_clockExists_family (measurable_canonGMC' _) hlf0).inter
    (measurableSet_clockExists_family (measurable_mollTrunc _ ε) (isLocallyFiniteMeasure_mollTrunc _ ε))).inter
    (MeasurableSet.iInter fun r => measurableSet_eq_fun ?_ ?_)
  · exact measurable_pcafClock_family (measurable_mollTrunc _ ε) (isLocallyFiniteMeasure_mollTrunc _ ε) _
  · exact hF.lintegral_prod_right'

theorem measurable_mollDensity_right (α ε : ℝ) (g : DistRd d) : Measurable (mollDensity α ε g) :=
  Measurable.comp (g := fun p : DistRd d × Euc d => mollDensity α ε p.1 p.2) (f := fun y => (g, y))
    (measurable_mollDensity_uncurry α ε) (measurable_const.prodMk measurable_id)

/-- **Pathwise**: on `mollGP`, `clockGap(τ_R)² ≤ moll_Gq`. -/
theorem clockGap_sq_le_mollGq (hd : 2 ≤ d) {γ ε : ℝ} (R : ℝ) (hε : 0 ≤ ε) {g : DistRd d} {b : BrownianPath d}
    (hq : (g, b) ∈ mollGP d γ ε) :
    clockGap (mollDensity (GMCTilings.alpha d γ) ε g) (pcafClock (lbmGMC d γ g)) (exitBall R b) b ^ 2 ≤
      mollGq d γ ε R (g, b) := by
  obtain ⟨h1, h2, h3⟩ := hq
  have hlf0 : IsLocallyFiniteMeasure (lbmGMC d γ g) := isLocallyFiniteMeasure_canonGMC hd _ g
  have hlf1 : IsLocallyFiniteMeasure (mollTrunc (GMCTilings.alpha d γ) ε g) := isLocallyFiniteMeasure_mollTrunc _ _ g
  have hcont : Continuous (pcafClock (mollTrunc (GMCTilings.alpha d γ) ε g) b) := by
    rw [pcafClock_eq_coe_clock h2]; exact ENNReal.continuous_coe.comp h2.continuous
  have hcont0 : Continuous (pcafClock (lbmGMC d γ g) b) := by
    rw [pcafClock_eq_coe_clock h1]; exact ENNReal.continuous_coe.comp h1.continuous
  have hdens : ∀ t : ℝ≥0, pcafClock (mollTrunc (GMCTilings.alpha d γ) ε g) b t =
      ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (mollDensity (GMCTilings.alpha d γ) ε g (b s.toNNReal)) :=
    eq_of_monotone_of_eqOn_rat hcont (fun s t hst => lintegral_mono_set (Ioc_subset_Ioc_right (by exact_mod_cast hst))) h3
  have hle := clockGap_exitBall_sq_le_of_measurable (ν := lbmGMC d γ g)
    (ν' := mollTrunc (GMCTilings.alpha d γ) ε g) (measurable_mollDensity_right _ ε g)
    (fun y => mollDensity_nonneg _ _ hε y) R hdens
  unfold mollGq
  rw [gapQ_eq R hcont0 (PCAF.ClockExists.pcafClock_ne_top h1) hcont (PCAF.ClockExists.pcafClock_ne_top h2)]
  exact hle

/-- For a good field, `P_x`-a.s. `(h, B) ∈ mollGP`. -/
theorem bm_not_mollGP_eq_zero (hd : 2 ≤ d) {γ ε : ℝ} {g : DistRd d} (hK : IsKatoPB (lbmGMC d γ g))
    (hKε : IsKatoPB (mollMeasure (GMCTilings.alpha d γ) ε g)) (x : Euc d) :
    bm x {b | (g, b) ∉ mollGP d γ ε} = 0 := by
  have hg : g ∈ mollLF (GMCTilings.alpha d γ) ε := mem_mollLF_of_isLocallyFinite hKε.1
  have := hK.1
  have := hKε.1
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [PCAF.ae_clockExists hd (bmMarkovPlus d) (bmOccupation hd) (greenBallFacts hd) hK x,
    PCAF.ae_clockExists hd (bmMarkovPlus d) (bmOccupation hd) (greenBallFacts hd) hKε x,
    kato_density hd (ϱ := fun y => ENNReal.ofReal (mollDensity (GMCTilings.alpha d γ) ε g y))
      (measurable_mollDensity_right _ ε g).ennreal_ofReal hKε x] with b h1 h2 h3 hb
  apply hb
  refine ⟨h1, ?_, fun r => ?_⟩
  · rw [mollTrunc_of_mem hg]; exact h2
  · rw [mollTrunc_of_mem hg]; exact (h3 _).2

/-- For a good field, `P_x(η₀² ≤ moll_Gq) ≤ η(32M+18)/η₀²` (Markov and Lemma L2.8(b)). -/
theorem bm_mollGq_ge_le (hd : 2 ≤ d) {γ ε R : ℝ} (hR : 0 < R) {g : DistRd d} (hK : IsKatoPB (lbmGMC d γ g))
    (hKε : IsKatoPB (mollMeasure (GMCTilings.alpha d γ) ε g)) {M : ℝ≥0} (hM : ∀ y, greenPot R (lbmGMC d γ g) y ≤ M)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hc1 : ∀ y, greenPot R (mollMeasure (GMCTilings.alpha d γ) ε g) y ≤ greenPot R (lbmGMC d γ g) y + ENNReal.ofReal η)
    (hc2 : ∀ y, greenPot R (lbmGMC d γ g) y ≤ greenPot R (mollMeasure (GMCTilings.alpha d γ) ε g) y + ENNReal.ofReal η)
    {x : Euc d} (hx : x ∈ ball (0 : Euc d) R) {η₀ : ℝ} (hη₀ : 0 < η₀) :
    bm x {b | ENNReal.ofReal (η₀ ^ 2) ≤ mollGq d γ ε R (g, b)} ≤
      ENNReal.ofReal (η * (32 * M + 18)) / ENNReal.ofReal (η₀ ^ 2) := by
  have hg : g ∈ mollLF (GMCTilings.alpha d γ) ε := mem_mollLF_of_isLocallyFinite hKε.1
  have hm : Measurable fun b : BrownianPath d => mollGq d γ ε R (g, b) :=
    Measurable.comp (g := mollGq d γ ε R) (f := fun b => (g, b)) (measurable_mollGq hd γ ε R)
      (measurable_const.prodMk measurable_id)
  refine (meas_ge_le_lintegral_div hm.aemeasurable (ENNReal.ofReal_pos.2 (by positivity)).ne'
    ENNReal.ofReal_ne_top).trans ?_
  gcongr
  calc ∫⁻ b, mollGq d γ ε R (g, b) ∂(bm x)
      ≤ ∫⁻ b, (⨆ t, gapTerm (lbmGMC d γ g) (mollMeasure (GMCTilings.alpha d γ) ε g) R b t) ∂(bm x) := by
        refine lintegral_mono fun b => ?_
        unfold mollGq
        rw [mollTrunc_of_mem hg]
        exact iSup_le fun r => le_iSup (gapTerm _ _ R b) _
    _ ≤ _ := lintegral_iSup_gapTerm_le hd hK hKε hR hM hη0 hη1 hc1 hc2 hx

end LBMHigherDim
