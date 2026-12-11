import LBMHigherDim.PCAF.Revuz2.Measures

/-!
# Lemma L2.12, Step 1: the Markov property inside the clock integral (blueprint L2)

For `ν ∈ 𝒦_pb` with `E_x F^ν_t < ∞` for all `t`, `η = 1_{(l,u]}` and a bounded continuous `ψ ≥ 0` on the path space:
`E_x ∫ η(t) ψ(θ_t ω) dF_t = E_x ∫ η(t) E_{B_t}[ψ] dF_t` (`lintegral_clock_shift_eq_bmMean`).

Proof: right-endpoint dyadic Riemann sums. At mesh `2^{-m}` both sides are sums over the grid of
`E_x[(F_{t_{k+1}} − F_{t_k}) · ψ(θ_{t_{k+1}} ω)]`, resp. with `E_{B_{t_{k+1}}}[ψ]`, which agree by the Markov property at the
fixed time `t_{k+1}` (`F_{t_{k+1}} − F_{t_k}` is `𝓕⁺_{t_{k+1}}`-measurable): `lintegral_dyUp_shift_eq`. As `m → ∞`, both
converge by dominated convergence (inside `dF`: no atoms, continuity of `s ↦ θ_s ω` and of `y ↦ E_y ψ`; under `P_x`: the bound
`C F_N` with `E_x F_N < ∞`): `tendsto_lintegral_dyUp`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim.PCAF

open BouRabeeGwynne ParameterizedWalk GMCTilings

variable {d : ℕ} {ν : Measure (Euc d)}

/-- `y ↦ E_y ψ`. -/
noncomputable def bmMean (ψ : BrownianPath d → ℝ≥0∞) (y : Euc d) : ℝ≥0∞ := ∫⁻ ω, ψ ω ∂(bm y)

theorem measurable_bmMean {ψ : BrownianPath d → ℝ≥0∞} (hψ : Measurable ψ) : Measurable (bmMean ψ) :=
  measurable_lintegral_bm hψ

theorem bmMean_le {ψ : BrownianPath d → ℝ≥0∞} {C : ℝ≥0∞} (hψC : ∀ ω, ψ ω ≤ C) (y : Euc d) : bmMean ψ y ≤ C := by
  unfold bmMean
  calc ∫⁻ ω, ψ ω ∂(bm y) ≤ ∫⁻ _, C ∂(bm y) := lintegral_mono hψC
    _ = C := by rw [lintegral_const, measure_univ, mul_one]

/-- `y ↦ E_y ψ` is continuous for bounded continuous `ψ` (dominated convergence). -/
theorem continuous_bmMean {ψ : BrownianPath d → ℝ≥0∞} (hψ : Continuous ψ) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hψC : ∀ ω, ψ ω ≤ C) : Continuous (bmMean ψ) := by
  have e : bmMean ψ = fun y => ∫⁻ w, ψ (ContinuousMap.const ℝ≥0 y + w) ∂(euclideanWienerLaw d) := funext fun y => by
    unfold bmMean bm
    exact lintegral_map hψ.measurable (measurable_startShift y)
  rw [e, continuous_iff_continuousAt]
  intro y
  refine tendsto_lintegral_filter_of_dominated_convergence (fun _ => C) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun z => hψ.measurable.comp (measurable_startShift z)
  · exact Eventually.of_forall fun z => Eventually.of_forall fun w => hψC _
  · rw [lintegral_const]; exact ENNReal.mul_ne_top hC (measure_ne_top _ _)
  · refine Eventually.of_forall fun w => ?_
    exact (hψ.comp (ContinuousMap.continuous_const'.add continuous_const)).continuousAt

theorem measurable_dyUp (m : ℕ) : Measurable (dyUp m) := by
  unfold dyUp
  exact ((measurable_from_nat (f := (Nat.cast : ℕ → ℝ))).comp
    (Nat.measurable_ceil.comp (measurable_const.mul measurable_id))).div_const _

/-- **Markov step at mesh `2^{-m}`** (no finiteness needed). -/
theorem lintegral_dyUp_shift_eq (hd : 2 ≤ d) (hν : IsKatoPB ν) (x : Euc d) (m : ℕ) (η : ℝ → ℝ≥0∞)
    {ψ : BrownianPath d → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ ω, ∫⁻ t, η (dyUp m t) * ψ (shiftPath (dyUp m t).toNNReal ω) ∂clockMeasure (pcafClock ν ω) ∂(bm x) =
      ∫⁻ ω, ∫⁻ t, η (dyUp m t) * bmMean ψ (ω (dyUp m t).toNNReal) ∂clockMeasure (pcafClock ν ω) ∂(bm x) := by
  have := hν.1
  have hΛ := ae_clockExists hd (bmMarkovPlus d) (bmOccupation hd) (greenBallFacts hd) hν x
  set s : ℕ → ℝ≥0 := fun k => (dyPt m k).toNNReal with hs
  set g : ℕ → BrownianPath d → ℝ≥0∞ := fun k ω => pcafClock ν ω (s (k + 1)) - pcafClock ν ω (s k) with hg
  have hsum : ∀ G : ℝ → BrownianPath d → ℝ≥0∞, ∀ᵐ ω ∂(bm x),
      ∫⁻ t, η (dyUp m t) * G (dyUp m t) ω ∂clockMeasure (pcafClock ν ω) =
        ∑' k, η (dyPt m (k + 1)) * (g k ω * G (dyPt m (k + 1)) ω) := by
    intro G
    filter_upwards [hΛ] with ω hω
    rw [lintegral_comp_dyUp _ (clockMeasure_Iic_zero hω) m (fun r => η r * G r ω)]
    refine tsum_congr fun k => ?_
    rw [clockMeasure_Ioc_eq_sub hω (monotone_dyPt m (Nat.le_succ k))]
    simp only [hg, hs]
    ring
  have hgm : ∀ k, Measurable[pathSigmaPlus d (s (k + 1))] (g k) := fun k =>
    (measurable_pcafClock_pathSigmaPlus (s (k + 1))).sub ((measurable_pcafClock_pathSigmaPlus (s k)).mono
      (pathSigmaPlus_mono (Real.toNNReal_mono (monotone_dyPt m (Nat.le_succ k)))) le_rfl)
  have hgm' : ∀ k, Measurable (g k) := fun k => (hgm k).mono (LBMHigherDim.pathSigmaPlus_le d _) le_rfl
  calc ∫⁻ ω, ∫⁻ t, η (dyUp m t) * ψ (shiftPath (dyUp m t).toNNReal ω) ∂clockMeasure (pcafClock ν ω) ∂(bm x)
      = ∫⁻ ω, ∑' k, η (dyPt m (k + 1)) * (g k ω * ψ (shiftPath (s (k + 1)) ω)) ∂(bm x) :=
        lintegral_congr_ae (hsum fun r ω => ψ (shiftPath r.toNNReal ω))
    _ = ∑' k, ∫⁻ ω, η (dyPt m (k + 1)) * (g k ω * ψ (shiftPath (s (k + 1)) ω)) ∂(bm x) :=
        lintegral_tsum fun k => (((hgm' k).mul (hψ.comp (measurable_shiftPath_nnreal _))).const_mul _).aemeasurable
    _ = ∑' k, ∫⁻ ω, η (dyPt m (k + 1)) * (g k ω * bmMean ψ (ω (s (k + 1)))) ∂(bm x) := by
        refine tsum_congr fun k => ?_
        have h1 : Measurable fun ω => g k ω * ψ (shiftPath (s (k + 1)) ω) :=
          (hgm' k).mul (hψ.comp (measurable_shiftPath_nnreal _))
        have h2 : Measurable fun ω : BrownianPath d => g k ω * bmMean ψ (ω (s (k + 1))) :=
          (hgm' k).mul ((measurable_bmMean hψ).comp (measurable_eval_path _))
        rw [lintegral_const_mul _ h1, lintegral_const_mul _ h2, bmMarkovPlus d x (s (k + 1)) (g k) (hgm k) ψ hψ]
        rfl
    _ = ∫⁻ ω, ∑' k, η (dyPt m (k + 1)) * (g k ω * bmMean ψ (ω (s (k + 1)))) ∂(bm x) :=
        (lintegral_tsum fun k => (((hgm' k).mul ((measurable_bmMean hψ).comp
          (measurable_eval_path _))).const_mul _).aemeasurable).symm
    _ = _ := (lintegral_congr_ae (hsum fun r ω => bmMean ψ (ω r.toNNReal))).symm

theorem indicator_one_le_one (s : Set ℝ) (r : ℝ) : s.indicator (1 : ℝ → ℝ≥0∞) r ≤ 1 := by
  unfold Set.indicator; split_ifs <;> simp

/-- `1_{(l,u]}(dyUp m t) → 1_{(l,u]}(t)` for `t ≥ 0`, `t ∉ {l, u}`. -/
theorem tendsto_indicator_dyUp {l u t : ℝ} (ht : 0 ≤ t) (hl : t ≠ l) (hu : t ≠ u) :
    Tendsto (fun m => (Ioc l u).indicator (1 : ℝ → ℝ≥0∞) (dyUp m t)) atTop (𝓝 ((Ioc l u).indicator 1 t)) := by
  refine tendsto_const_nhds.congr' ?_
  by_cases hmem : t ∈ Ioc l u
  · have ho : t ∈ Ioo l u := ⟨hmem.1, lt_of_le_of_ne hmem.2 hu⟩
    filter_upwards [(tendsto_dyUp ht).eventually (isOpen_Ioo.mem_nhds ho)] with m hm
    rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (Ioo_subset_Ioc_self hm)]; rfl
  · have ho : t ∈ (Icc l u)ᶜ := fun h => hmem ⟨lt_of_le_of_ne h.1 (Ne.symm hl), h.2⟩
    filter_upwards [(tendsto_dyUp ht).eventually (isClosed_Icc.isOpen_compl.mem_nhds ho)] with m hm
    rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem (fun h => hm (Ioc_subset_Icc_self h))]

/-- **Dominated convergence of the dyadic approximations** (`E_x F_N < ∞`, `u ≤ N`, `G` bounded, continuous in time). -/
theorem tendsto_lintegral_dyUp (hd : 2 ≤ d) (hν : IsKatoPB ν) (x : Euc d)
    (hfin : ∀ t : ℝ≥0, ∫⁻ ω, pcafClock ν ω t ∂(bm x) ≠ ⊤) {l u : ℝ} {N : ℕ} (huN : u ≤ N)
    {G : ℝ → BrownianPath d → ℝ≥0∞} (hGm : Measurable fun p : ℝ × BrownianPath d => G p.1 p.2)
    (hGc : ∀ ω, Continuous fun r => G r ω) {C : ℝ≥0∞} (hC : C ≠ ⊤) (hGC : ∀ r ω, G r ω ≤ C) :
    Tendsto (fun m => ∫⁻ ω, ∫⁻ t, (Ioc l u).indicator 1 (dyUp m t) * G (dyUp m t) ω
        ∂clockMeasure (pcafClock ν ω) ∂(bm x)) atTop
      (𝓝 (∫⁻ ω, ∫⁻ t, (Ioc l u).indicator 1 t * G t ω ∂clockMeasure (pcafClock ν ω) ∂(bm x))) := by
  have := hν.1
  have hΛ := ae_clockExists hd (bmMarkovPlus d) (bmOccupation hd) (greenBallFacts hd) hν x
  set η : ℝ → ℝ≥0∞ := (Ioc l u).indicator 1 with hη
  have hηm : Measurable η := measurable_one.indicator measurableSet_Ioc
  have hvan : ∀ m ω t, (N : ℝ) < t → η (dyUp m t) * G (dyUp m t) ω = 0 := fun m ω t ht => by
    rw [hη, Set.indicator_of_notMem (fun h => by linarith [h.2, le_dyUp m t]), zero_mul]
  have hbd : ∀ m ω t, η (dyUp m t) * G (dyUp m t) ω ≤ C * (Iic (N : ℝ)).indicator 1 t := fun m ω t => by
    by_cases ht : t ≤ N
    · rw [Set.indicator_of_mem (show t ∈ Iic (N : ℝ) from ht), Pi.one_apply, mul_one]
      calc η (dyUp m t) * G (dyUp m t) ω ≤ 1 * C := mul_le_mul' (indicator_one_le_one _ _) (hGC _ _)
        _ = C := one_mul C
    · rw [hvan m ω t (not_le.mp ht)]; exact bot_le
  have hIic : ∀ ω, ClockExists ν ω →
      ∫⁻ t, C * (Iic (N : ℝ)).indicator 1 t ∂clockMeasure (pcafClock ν ω) = C * pcafClock ν ω N := fun ω hω => by
    rw [lintegral_const_mul _ (measurable_one.indicator measurableSet_Iic), lintegral_indicator_one measurableSet_Iic,
      clockMeasure_Iic_eq hω, Real.toNNReal_natCast]
  refine tendsto_lintegral_of_dominated_convergence' (fun ω => C * pcafClock ν ω N) (fun m => ?_) (fun m => ?_) ?_ ?_
  · have hu : Measurable fun p : BrownianPath d × ℝ => η (dyUp m p.2) * G (dyUp m p.2) p.1 :=
      (hηm.comp ((measurable_dyUp m).comp measurable_snd)).mul
        (hGm.comp (((measurable_dyUp m).comp measurable_snd).prodMk measurable_fst))
    have hk : Measurable fun ω => ∫⁻ t, η (dyUp m t) * G (dyUp m t) ω ∂clockKernel ν N ω :=
      measurable_lintegral_kernel_of_finite (fun ω => isFiniteMeasure_clockKernelFun N ω) hu
    refine hk.aemeasurable.congr ?_
    filter_upwards [hΛ] with ω hω
    exact lintegral_clockKernel_eq N hω (fun t ht => hvan m ω t ht)
  · filter_upwards [hΛ] with ω hω
    exact (lintegral_mono (hbd m ω)).trans_eq (hIic ω hω)
  · rw [lintegral_const_mul _ (measurable_pcafClock _)]; exact ENNReal.mul_ne_top hC (hfin N)
  · filter_upwards [hΛ] with ω hω
    have hm : ∀ m, Measurable fun t => η (dyUp m t) * G (dyUp m t) ω := fun m =>
      (hηm.comp (measurable_dyUp m)).mul (hGm.comp ((measurable_dyUp m).prodMk measurable_const))
    refine tendsto_lintegral_of_dominated_convergence (fun t => C * (Iic (N : ℝ)).indicator 1 t) hm
      (fun m => Eventually.of_forall (hbd m ω)) ?_ ?_
    · rw [hIic ω hω]; exact ENNReal.mul_ne_top hC (ClockExists.pcafClock_ne_top hω _)
    · have h0 := measure_eq_zero_iff_ae_notMem.mp (clockMeasure_Iic_zero hω)
      have hl := measure_eq_zero_iff_ae_notMem.mp (clockMeasure_singleton hω l)
      have hu := measure_eq_zero_iff_ae_notMem.mp (clockMeasure_singleton hω u)
      filter_upwards [h0, hl, hu] with t h0 hl hu
      have ht : 0 ≤ t := (not_le.mp h0).le
      exact ENNReal.Tendsto.mul (tendsto_indicator_dyUp ht hl hu) (Or.inr (ne_top_of_le_ne_top hC (hGC _ _)))
        (((hGc ω).tendsto t).comp (tendsto_dyUp ht))
        (Or.inr (ne_top_of_le_ne_top ENNReal.one_ne_top (indicator_one_le_one _ _)))

/-- **Lemma L2.12, Step 1**: `E_x ∫ 1_{(l,u]}(t) ψ(θ_t ω) dF_t = E_x ∫ 1_{(l,u]}(t) E_{B_t}[ψ] dF_t` for bounded continuous
`ψ ≥ 0`, when `E_x F_t < ∞` for all `t`. -/
theorem lintegral_clock_shift_eq_bmMean (hd : 2 ≤ d) (hν : IsKatoPB ν) (x : Euc d)
    (hfin : ∀ t : ℝ≥0, ∫⁻ ω, pcafClock ν ω t ∂(bm x) ≠ ⊤) {l u : ℝ} {N : ℕ} (huN : u ≤ N)
    {ψ : BrownianPath d → ℝ≥0∞} (hψ : Continuous ψ) {C : ℝ≥0∞} (hC : C ≠ ⊤) (hψC : ∀ ω, ψ ω ≤ C) :
    ∫⁻ ω, ∫⁻ t, (Ioc l u).indicator 1 t * ψ (shiftPath t.toNNReal ω) ∂clockMeasure (pcafClock ν ω) ∂(bm x) =
      ∫⁻ ω, ∫⁻ t, (Ioc l u).indicator 1 t * bmMean ψ (ω t.toNNReal) ∂clockMeasure (pcafClock ν ω) ∂(bm x) := by
  have h1 := tendsto_lintegral_dyUp hd hν x hfin (l := l) huN (G := fun r ω => ψ (shiftPath r.toNNReal ω))
    (hψ.measurable.comp (measurable_shiftPath_uncurry.comp measurable_swap))
    (fun ω => hψ.comp ((continuous_shiftPath_left ω).comp continuous_real_toNNReal)) hC (fun _ _ => hψC _)
  have h2 := tendsto_lintegral_dyUp hd hν x hfin (l := l) huN (G := fun r ω => bmMean ψ (ω r.toNNReal))
    ((measurable_bmMean hψ.measurable).comp ((by fun_prop : Measurable fun p : BrownianPath d × ℝ≥0 => p.1 p.2).comp
      (measurable_snd.prodMk (measurable_real_toNNReal.comp measurable_fst))))
    (fun ω => (continuous_bmMean hψ hC hψC).comp (ω.continuous.comp continuous_real_toNNReal)) hC
    (fun _ _ => bmMean_le hψC _)
  refine tendsto_nhds_unique h1 ?_
  refine h2.congr fun m => ?_
  exact (lintegral_dyUp_shift_eq hd hν x m _ hψ.measurable).symm

end LBMHigherDim.PCAF
