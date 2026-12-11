import LBMHigherDim.PCAF.Stability

/-!
# Clocks of measures with a Borel density (blueprint L2, Theorem L2.10(f′))

For `ν = ϱ dy` (`ϱ ≥ 0` Borel) in `𝒦_pb`: for every `x`, `P_x`-a.s., `∫_0^t ϱ(B_s) ds < ∞` and `F^ν_t = ∫_0^t ϱ(B_s) ds` for all
`t`. Proof (blueprint): `I_t = ∫_0^{t∧τ_R} ϱ(B_s) ds` is a killed CAF with potential `g_R[ν]` (occupation formula), so the
uniqueness of Theorem L2.10(c) identifies it with `F^ν_{·∧τ_R}`; then `R → ∞`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim.PCAF

open BouRabeeGwynne ParameterizedWalk GMCTilings

variable {d : ℕ}

/-- `I_t = ∫_0^{t∧τ_R} ϱ(B_s) ds`. -/
noncomputable def occF (ϱ : Euc d → ℝ≥0∞) (R : ℝ) (ω : BrownianPath d) (t : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ s in Ioc (0 : ℝ) (stopTimeAt R t ω), ϱ (ω s.toNNReal)

variable {ϱ : Euc d → ℝ≥0∞} {R : ℝ}

theorem measurable_path_comp (hϱ : Measurable ϱ) : Measurable fun p : BrownianPath d × ℝ => ϱ (p.1 p.2.toNNReal) :=
  hϱ.comp (by fun_prop)

theorem occF_zero (ω : BrownianPath d) : occF ϱ R ω 0 = 0 := by
  unfold occF
  have : stopTimeAt R 0 ω = 0 := le_antisymm (stopTimeAt_le R 0 ω) bot_le
  rw [this]; simp

theorem monotone_occF (ω : BrownianPath d) : Monotone (occF ϱ R ω) := by
  intro s t hst
  unfold occF
  refine lintegral_mono_set (Ioc_subset_Ioc_right ?_)
  rw [stopTimeAt_eq_pw, stopTimeAt_eq_pw]
  exact_mod_cast ParameterizedWalk.stopTimeAt_mono _ hst ω

theorem measurable_occF (hϱ : Measurable ϱ) (t : ℝ≥0) : Measurable fun ω => occF ϱ R ω t := by
  have h : Measurable fun p : BrownianPath d × ℝ =>
      (Ioc (0 : ℝ) (stopTimeAt R t p.1)).indicator (fun s => ϱ (p.1 s.toNNReal)) p.2 := by
    have hset : MeasurableSet {p : BrownianPath d × ℝ | p.2 ∈ Ioc (0 : ℝ) (stopTimeAt R t p.1)} := by
      refine (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le measurable_snd ?_)
      exact NNReal.continuous_coe.measurable.comp ((measurable_stopTimeAt R t).comp measurable_fst)
    have : (fun p : BrownianPath d × ℝ => (Ioc (0 : ℝ) (stopTimeAt R t p.1)).indicator (fun s => ϱ (p.1 s.toNNReal)) p.2) =
        {p : BrownianPath d × ℝ | p.2 ∈ Ioc (0 : ℝ) (stopTimeAt R t p.1)}.indicator fun p => ϱ (p.1 p.2.toNNReal) := by
      funext p
      by_cases hp : p.2 ∈ Ioc (0 : ℝ) (stopTimeAt R t p.1)
      · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (show p ∈ {p : BrownianPath d × ℝ |
          p.2 ∈ Ioc (0 : ℝ) (stopTimeAt R t p.1)} from hp)]
      · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (show p ∉ {p : BrownianPath d × ℝ |
          p.2 ∈ Ioc (0 : ℝ) (stopTimeAt R t p.1)} from hp)]
    rw [this]; exact (measurable_path_comp hϱ).indicator hset
  have e : (fun ω => occF ϱ R ω t) = fun ω =>
      ∫⁻ s, (Ioc (0 : ℝ) (stopTimeAt R t ω)).indicator (fun s => ϱ (ω s.toNNReal)) s := by
    funext ω; unfold occF; rw [lintegral_indicator measurableSet_Ioc]
  rw [e]; exact h.lintegral_prod_right'

theorem occF_stopPath (t : ℝ≥0) (ω : BrownianPath d) : occF ϱ R (stopPath t ω) t = occF ϱ R ω t := by
  unfold occF
  rw [stopTimeAt_stopPath]
  refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
  have hst : s.toNNReal ≤ t := by
    have : s ≤ t := hs.2.trans (by exact_mod_cast stopTimeAt_le R t ω)
    exact Real.toNNReal_le_iff_le_coe.mpr this
  rw [stopPath_apply, min_eq_left hst]

theorem measurable_occF_pathSigma (hϱ : Measurable ϱ) (t : ℝ≥0) :
    Measurable[pathSigma d t] fun ω => occF ϱ R ω t :=
  measurable_pathSigma_of_stop (measurable_occF hϱ t) fun ω => occF_stopPath t ω

theorem occF_of_le {t : ℝ≥0} {ω : BrownianPath d} (h : exitBall R ω ≤ t) :
    occF ϱ R ω t = ∫⁻ s in Ioc (0 : ℝ) (exitBall R ω).toNNReal, ϱ (ω s.toNNReal) := by
  unfold occF; rw [stopTimeAt_of_le h]

theorem totalMass_occF_of_le {t : ℝ≥0} {ω : BrownianPath d} (h : exitBall R ω ≤ t) :
    totalMass (occF ϱ R ω) = occF ϱ R ω t := by
  refine le_antisymm (iSup_le fun n => ?_) (le_totalMass (monotone_occF ω) t)
  rcases le_total (n : ℝ≥0) t with hn | hn
  · exact monotone_occF ω hn
  · rw [occF_of_le h, occF_of_le (h.trans (by exact_mod_cast hn))]

/-- The total mass is the occupation integral `∫_0^{τ_R} ϱ(B_s) ds`. -/
theorem totalMass_occF_eq (hϱ : Measurable ϱ) (ω : BrownianPath d) :
    totalMass (occF ϱ R ω) = ∫⁻ s in Ioi (0 : ℝ),
      (if ENNReal.ofReal s < exitBall R ω then ϱ (ω s.toNNReal) else 0) := by
  set f : ℝ → ℝ≥0∞ := fun s => ϱ (ω s.toNNReal) with hf
  have hfm : Measurable f := hϱ.comp (ω.continuous.comp continuous_real_toNNReal).measurable
  by_cases hτ : exitBall R ω = ⊤
  · have hK : ∀ n : ℕ, occF ϱ R ω n = ∫⁻ s in Ioc (0 : ℝ) n, f s := fun n => by
      unfold occF; rw [stopTimeAt_of_ge (by rw [hτ]; exact le_top)]; rfl
    have hg : (fun s : ℝ => if ENNReal.ofReal s < exitBall R ω then f s else 0) = f := by
      funext s; rw [hτ, if_pos ENNReal.ofReal_lt_top]
    rw [hg]
    unfold totalMass
    simp_rw [hK]
    exact iSup_setLIntegral_Ioc volume hfm
  · set T : ℝ≥0 := (exitBall R ω).toNNReal with hT
    have hTe : (T : ℝ≥0∞) = exitBall R ω := ENNReal.coe_toNNReal hτ
    rw [totalMass_occF_of_le (t := T) hTe.ge, occF_of_le hTe.ge]
    have hg : ∀ s ∈ Ioi (0 : ℝ), (if ENNReal.ofReal s < exitBall R ω then f s else 0) = (Iio (T : ℝ)).indicator f s := by
      intro s hs
      have hs0 : (0 : ℝ) < s := hs
      have hiff : ENNReal.ofReal s < exitBall R ω ↔ s < T := by
        rw [← hTe, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff']
        exact ⟨fun h => h.1, fun h => ⟨h, hs0.trans h⟩⟩
      by_cases h : s < T
      · rw [Set.indicator_of_mem (show s ∈ Iio (T : ℝ) from h), if_pos (hiff.mpr h)]
      · rw [Set.indicator_of_notMem (show s ∉ Iio (T : ℝ) from h), if_neg (fun h' => h (hiff.mp h'))]
    rw [setLIntegral_congr_fun measurableSet_Ioi hg, setLIntegral_indicator measurableSet_Iio, inter_comm, Ioi_inter_Iio,
      setLIntegral_congr Ioo_ae_eq_Ioc]

/-- The shift identity for the occupation integral: `∫_{(t, t+u]} ϱ(ω_s) ds = ∫_{(0,u]} ϱ((θ_t ω)_s) ds`. -/
theorem setLIntegral_Ioc_shift (hϱ : Measurable ϱ) (ω : BrownianPath d) (t u : ℝ≥0) :
    ∫⁻ s in Ioc (t : ℝ) (t + u), ϱ (ω s.toNNReal) = ∫⁻ s in Ioc (0 : ℝ) u, ϱ (shiftPath t ω s.toNNReal) := by
  have hfm : Measurable fun s : ℝ => ϱ (ω s.toNNReal) := hϱ.comp (ω.continuous.comp continuous_real_toNNReal).measurable
  rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc,
    ← lintegral_add_right_eq_self (μ := (volume : Measure ℝ)) _ (t : ℝ)]
  refine lintegral_congr fun r => ?_
  by_cases hr : r ∈ Ioc (0 : ℝ) u
  · have h1 : r + t ∈ Ioc (t : ℝ) (t + u) := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    rw [Set.indicator_of_mem h1, Set.indicator_of_mem hr, shiftPath_apply]
    congr 2
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (by linarith [hr.1, t.coe_nonneg]), NNReal.coe_add, Real.coe_toNNReal _ hr.1.le]
    ring
  · have h1 : r + t ∉ Ioc (t : ℝ) (t + u) := fun h => hr ⟨by linarith [h.1], by linarith [h.2]⟩
    rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem hr]

/-- Additivity before `τ_R`, for every path. -/
theorem occF_add (hϱ : Measurable ϱ) {t : ℝ≥0} {ω : BrownianPath d} (ht : (t : ℝ≥0∞) < exitBall R ω) (u : ℝ≥0) :
    occF ϱ R ω (t + u) = occF ϱ R ω t + occF ϱ R (shiftPath t ω) u := by
  unfold occF
  rw [stopTimeAt_add ht, stopTimeAt_of_ge ht.le, NNReal.coe_add,
    ← Ioc_union_Ioc_eq_Ioc t.coe_nonneg (by linarith [(stopTimeAt R u (shiftPath t ω)).coe_nonneg]),
    lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
  congr 1
  exact setLIntegral_Ioc_shift hϱ ω t _

theorem totalMass_occF_add (hϱ : Measurable ϱ) {t : ℝ≥0} {ω : BrownianPath d} (ht : (t : ℝ≥0∞) < exitBall R ω) :
    totalMass (occF ϱ R ω) = occF ϱ R ω t + totalMass (occF ϱ R (shiftPath t ω)) := by
  have hm := monotone_occF (ϱ := ϱ) (R := R) ω
  rw [← iSup_eq_totalMass hm, ← iSup_eq_totalMass (monotone_occF _), ENNReal.add_iSup]
  apply le_antisymm
  · refine iSup_le fun s => ?_
    calc occF ϱ R ω s ≤ occF ϱ R ω (t + s) := hm le_add_self
      _ = _ := occF_add hϱ ht s
      _ ≤ _ := le_iSup (fun s => occF ϱ R ω t + occF ϱ R (shiftPath t ω) s) s
  · exact iSup_le fun s => (occF_add hϱ ht s).symm.le.trans (le_iSup _ _)

theorem totalMass_occF_sub (hϱ : Measurable ϱ) (t : ℝ≥0) {ω : BrownianPath d} (hfin : occF ϱ R ω t ≠ ⊤) :
    totalMass (occF ϱ R ω) - occF ϱ R ω t =
      if (t : ℝ≥0∞) < exitBall R ω then totalMass (occF ϱ R (shiftPath t ω)) else 0 := by
  split_ifs with ht
  · rw [totalMass_occF_add hϱ ht, ENNReal.add_sub_cancel_left hfin]
  · rw [totalMass_occF_of_le (not_lt.mp ht), tsub_self]

/-- `u ↦ ∫_{(0,u]} f` is continuous if `∫_{(0,∞)} f < ∞`. -/
theorem continuous_setLIntegral_Ioc {f : ℝ → ℝ≥0∞} (hf : Measurable f) (hfin : ∫⁻ s in Ioi (0 : ℝ), f s ≠ ⊤) :
    Continuous fun u : ℝ≥0 => ∫⁻ s in Ioc (0 : ℝ) u, f s := by
  refine continuous_iff_continuousAt.mpr fun u₀ => ?_
  simp_rw [← lintegral_indicator measurableSet_Ioc]
  refine tendsto_lintegral_filter_of_dominated_convergence ((Ioi (0 : ℝ)).indicator f)
    (Eventually.of_forall fun u => hf.indicator measurableSet_Ioc)
    (Eventually.of_forall fun u => Eventually.of_forall fun s => ?_) ?_ ?_
  · by_cases hs : s ∈ Ioc (0 : ℝ) u
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (show s ∈ Ioi (0 : ℝ) from hs.1)]
    · rw [Set.indicator_of_notMem hs]; exact bot_le
  · rwa [lintegral_indicator measurableSet_Ioi]
  · have hnull : (volume : Measure ℝ) {(u₀ : ℝ)} = 0 := measure_singleton _
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with s hs
    have hs' : s ≠ (u₀ : ℝ) := fun h => hs (h ▸ rfl)
    rcases lt_or_gt_of_ne hs' with hlt | hgt
    · -- `s < u₀`: eventually `s < u`
      have hev : ∀ᶠ u : ℝ≥0 in 𝓝 u₀, s < (u : ℝ) :=
        (NNReal.continuous_coe.tendsto u₀).eventually (lt_mem_nhds hlt)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with u hu
      by_cases h0 : 0 < s
      · rw [Set.indicator_of_mem (show s ∈ Ioc (0 : ℝ) u from ⟨h0, hu.le⟩),
          Set.indicator_of_mem (show s ∈ Ioc (0 : ℝ) u₀ from ⟨h0, hlt.le⟩)]
      · rw [Set.indicator_of_notMem (fun h => h0 h.1), Set.indicator_of_notMem (fun h => h0 h.1)]
    · have hev : ∀ᶠ u : ℝ≥0 in 𝓝 u₀, (u : ℝ) < s :=
        (NNReal.continuous_coe.tendsto u₀).eventually (gt_mem_nhds hgt)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with u hu
      rw [Set.indicator_of_notMem (fun h => (not_le.mpr hgt) h.2), Set.indicator_of_notMem (fun h => (not_le.mpr hu) h.2)]

/-- On `{I_∞ < ∞}` the path `t ↦ I_t` is continuous. -/
theorem continuous_occF (hϱ : Measurable ϱ) {ω : BrownianPath d} (hfin : totalMass (occF ϱ R ω) ≠ ⊤) :
    Continuous (occF ϱ R ω) := by
  set f' : ℝ → ℝ≥0∞ := fun s => if ENNReal.ofReal s < exitBall R ω then ϱ (ω s.toNNReal) else 0 with hf'
  have hf'm : Measurable f' := by
    refine Measurable.ite (measurableSet_lt ENNReal.measurable_ofReal measurable_const) ?_ measurable_const
    exact hϱ.comp (ω.continuous.comp continuous_real_toNNReal).measurable
  have hfin' : ∫⁻ s in Ioi (0 : ℝ), f' s ≠ ⊤ := by rw [← totalMass_occF_eq hϱ]; exact hfin
  have heq : occF ϱ R ω = fun t => ∫⁻ s in Ioc (0 : ℝ) (stopTimeAt R t ω), f' s := by
    funext t
    unfold occF
    have hnull : (volume.restrict (Ioc (0 : ℝ) (stopTimeAt R t ω))) {((stopTimeAt R t ω : ℝ≥0) : ℝ)} = 0 := by
      rw [Measure.restrict_apply (measurableSet_singleton _)]
      exact measure_mono_null inter_subset_left Real.volume_singleton
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, measure_eq_zero_iff_ae_notMem.mp hnull] with s hs hs'
    have hlt : s < (stopTimeAt R t ω : ℝ) := lt_of_le_of_ne hs.2 (fun h => hs' (h ▸ rfl))
    have : ENNReal.ofReal s < exitBall R ω := by
      refine lt_of_lt_of_le ?_ (show ((stopTimeAt R t ω : ℝ≥0) : ℝ≥0∞) ≤ exitBall R ω from ?_)
      · rw [← ENNReal.ofReal_coe_nnreal]; exact (ENNReal.ofReal_lt_ofReal_iff (hs.1.trans hlt)).mpr hlt
      · unfold stopTimeAt
        rcases le_total (t : ℝ≥0∞) (exitBall R ω) with h | h
        · rw [min_eq_left h, ENNReal.toNNReal_coe]; exact h
        · rw [min_eq_right h, ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top h)]
    simp only [hf', if_pos this]
  rw [heq]
  refine (continuous_setLIntegral_Ioc hf'm hfin').comp ?_
  simp_rw [stopTimeAt_eq_pw]
  exact ParameterizedWalk.continuous_stopTimeAt _ ω

theorem measurable_totalMass_occF (hϱ : Measurable ϱ) : Measurable fun ω => totalMass (occF ϱ R ω) :=
  Measurable.iSup fun n => measurable_occF hϱ n

/-- `E_y I_∞ = g_R[ϱ dy](y)` for `y ∈ B(0,R)` (occupation formula). -/
theorem lintegral_totalMass_occF (hOcc : BMOccupation d) (hϱ : Measurable ϱ) (hR : 0 < R) {y : Euc d}
    (hy : y ∈ ball (0 : Euc d) R) :
    ∫⁻ ω, totalMass (occF ϱ R ω) ∂(bm y) = greenPot R (volume.withDensity ϱ) y := by
  simp_rw [totalMass_occF_eq hϱ]
  rw [hOcc R hR y hy ϱ hϱ]
  unfold greenPot
  rw [lintegral_withDensity_eq_lintegral_mul _ hϱ (measurable_greenBall_right R y)]
  exact lintegral_congr fun z => mul_comm _ _

/-- **The occupation integral is a killed CAF with potential `g_R[ϱ dy]`.** -/
theorem isEnergyPair_occF (hd : 2 ≤ d) (hMk : BMMarkovPlus d) (hOcc : BMOccupation d) (hG : GreenBallFacts d)
    (hϱ : Measurable ϱ) (hν : IsKatoPB (volume.withDensity ϱ)) (hR : 0 < R) :
    ∃ M : ℝ≥0, ∀ x ∈ ball (0 : Euc d) R,
      IsEnergyPair (plusFiltration d) (bm x) (occF ϱ R) (greenKilled (volume.withDensity ϱ) R) M := by
  obtain ⟨M, hM, -⟩ := exists_greenPot_le hd hG hν hR
  refine ⟨M, fun x hx => ⟨fun t => ?_, ?_, fun t => ?_, fun t ω => ?_, fun t Z hZ => ?_⟩⟩
  · exact (measurable_occF_pathSigma hϱ t).mono (pathSigma_le_pathSigmaPlus t) le_rfl
  · have hfin : ∫⁻ ω, totalMass (occF ϱ R ω) ∂(bm x) ≠ ⊤ := by
      rw [lintegral_totalMass_occF hOcc hϱ hR hx]; exact ne_top_of_le_ne_top ENNReal.coe_ne_top (hM x)
    filter_upwards [ae_lt_top (measurable_totalMass_occF hϱ) hfin] with ω hω
    exact ⟨occF_zero ω, monotone_occF ω, continuous_occF hϱ hω.ne, hω.ne⟩
  · have := hν.1
    exact (measurable_greenKilled t).mono (pathSigma_le_pathSigmaPlus t) le_rfl
  · unfold greenKilled
    split_ifs
    · exact hM _
    · exact bot_le
  · set g : BrownianPath d → ℝ≥0∞ := fun ω => Z ω * (if (t : ℝ≥0∞) < exitBall R ω then 1 else 0) with hgdef
    have hS : MeasurableSet[pathSigmaPlus d t] {ω : BrownianPath d | (t : ℝ≥0∞) < exitBall R ω} :=
      pathSigma_le_pathSigmaPlus t _ (measurableSet_lt_exitBall R t)
    have hg : Measurable[pathSigmaPlus d t] g := hZ.mul (Measurable.ite hS measurable_const measurable_const)
    have h := hMk x t g hg _ (measurable_totalMass_occF (R := R) hϱ)
    have hfin : ∫⁻ ω, totalMass (occF ϱ R ω) ∂(bm x) ≠ ⊤ := by
      rw [lintegral_totalMass_occF hOcc hϱ hR hx]; exact ne_top_of_le_ne_top ENNReal.coe_ne_top (hM x)
    have e1 : ∀ᵐ ω ∂(bm x), Z ω * (totalMass (occF ϱ R ω) - occF ϱ R ω t) =
        g ω * totalMass (occF ϱ R (shiftPath t ω)) := by
      filter_upwards [ae_lt_top (measurable_totalMass_occF hϱ) hfin] with ω hω
      rw [totalMass_occF_sub hϱ t (ne_top_of_le_ne_top hω.ne (le_totalMass (monotone_occF ω) t))]
      by_cases ht : (t : ℝ≥0∞) < exitBall R ω <;> simp [hgdef, ht]
    have e2 : ∀ ω, Z ω * greenKilled (volume.withDensity ϱ) R t ω =
        g ω * ∫⁻ ω', totalMass (occF ϱ R ω') ∂(bm (ω t)) := by
      intro ω
      unfold greenKilled
      by_cases ht : (t : ℝ≥0∞) < exitBall R ω
      · simp only [hgdef, ht, ite_true, mul_one]
        rw [lintegral_totalMass_occF hOcc hϱ hR (mem_ball_of_lt_exitBall ht)]
      · simp [hgdef, ht]
    rw [lintegral_congr_ae e1]
    simp_rw [e2]
    exact h

/-- **Theorem L2.10(f′)**: for `ν = ϱ dy ∈ 𝒦_pb` (`ϱ ≥ 0` Borel), for every `x`, `P_x`-a.s.:
`∫_0^t ϱ(B_s) ds < ∞` and `F^ν_t = ∫_0^t ϱ(B_s) ds` for all `t ≥ 0`. -/
theorem ae_pcafClock_eq_density (hd : 2 ≤ d) (hMk : BMMarkovPlus d) (hOcc : BMOccupation d)
    (hG : GreenBallFacts d) (hϱ : Measurable ϱ) (hν : IsKatoPB (volume.withDensity ϱ)) (x : Euc d) :
    ∀ᵐ ω ∂(bm x), ∀ t : ℝ≥0, (∫⁻ s in Ioc (0 : ℝ) t, ϱ (ω s.toNNReal)) ≠ ⊤ ∧
      pcafClock (volume.withDensity ϱ) ω t = ∫⁻ s in Ioc (0 : ℝ) t, ϱ (ω s.toNNReal) := by
  have := hν.1
  set N₀ : ℕ := ⌈‖x‖⌉₊ + 1 with hN₀
  have hRpos : ∀ n : ℕ, (0 : ℝ) < (n + N₀ : ℕ) := fun n => by positivity
  have hxR : ∀ n : ℕ, x ∈ ball (0 : Euc d) ((n + N₀ : ℕ) : ℝ) := by
    intro n
    rw [mem_ball, dist_zero_right]
    have h1 : ‖x‖ ≤ ⌈‖x‖⌉₊ := Nat.le_ceil _
    have h2 : (⌈‖x‖⌉₊ : ℝ) < (n + N₀ : ℕ) := by rw [hN₀]; push_cast; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    linarith
  have hall : ∀ᵐ ω ∂(bm x), ∀ n : ℕ, ∀ t, occF ϱ ((n + N₀ : ℕ) : ℝ) ω t =
      killedF (volume.withDensity ϱ) ((n + N₀ : ℕ) : ℝ) ω t := by
    refine ae_all_iff.mpr fun n => ?_
    obtain ⟨M, hM⟩ := isEnergyPair_occF hd hMk hOcc hG hϱ hν (hRpos n)
    exact ae_eq_killedF_of_isEnergyPair hd hMk hOcc hG hν (hRpos n) (hxR n) (hM x (hxR n))
  filter_upwards [hall, ae_clockExists hd hMk hOcc hG hν x] with ω hω hΛ t
  obtain ⟨B, hB⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Euc d)).mp
    ((isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).image ω.continuous).isBounded
  set n : ℕ := ⌈B⌉₊ with hn
  have hτ : ((t : ℝ≥0) : ℝ≥0∞) ≤ exitBall ((n + N₀ : ℕ) : ℝ) ω := by
    refine le_exitBall_of_forall fun s hs => ?_
    have hsT : s ∈ Icc (0 : ℝ≥0) t := ⟨bot_le, (ENNReal.coe_lt_coe.mp hs).le⟩
    have := hB (mem_image_of_mem ω hsT)
    rw [mem_closedBall, dist_zero_right] at this
    rw [mem_ball, dist_zero_right]
    have h1 : B ≤ n := Nat.le_ceil _
    have h2 : (n : ℝ) < (n + N₀ : ℕ) := by push_cast; rw [hN₀]; push_cast; linarith [(⌈‖x‖⌉₊.cast_nonneg : (0 : ℝ) ≤ _)]
    linarith
  have h := hω n t
  unfold occF killedF at h
  rw [stopTimeAt_of_ge hτ] at h
  rw [h]
  exact ⟨ClockExists.pcafClock_ne_top hΛ t, rfl⟩

end LBMHigherDim.PCAF
