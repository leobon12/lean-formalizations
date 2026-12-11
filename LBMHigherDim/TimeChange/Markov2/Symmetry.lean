import LBMHigherDim.TimeChange.Markov2.Window

/-!
# Proposition L2.17: the `ν`-symmetry of the Liouville semigroup (blueprint L2); `LBMSymmetryInput d`

Fix a lag `t` and Borel `f, g ≥ 0`. For a Brownian time `T` let
`K_T(g,f)(ω) = ∫_{(0,T]} g(B_u) f(X_t(θ_u ω)) 1{C_t(θ_u ω) ≤ T − u} dF_u`.
* Markov side (Lemma L2.12 and `∫ p_u(x,y) dx = 1`): `E_Leb K_T(g,f) = ∫_0^T ρ^{g,f}(T − u) du` with
  `ρ^{g,f}(r) = ∫ g(y) E_y[f(X_t); C_t ≤ r] ν(dy)` (`lintegral_lintegral_clock_symPhi`).
* On `Λ*`, `K_T(g,f) = W_T(g,f)` (the window functional; `θ_u` shifts the LBM by `F_u`, change of variables `a = F_u`):
  `clockIntegral_symPhi_eq_winFun`; and `E_Leb W_T(g,f) = E_Leb W_T(f,g)` by Theorem L2.10(h) and Lemma L2.11.
* `ρ^{g,f}` is nondecreasing with limit `⟨g, P_t f⟩_ν`; equal integrals for every `T` force equal limits
  (`iSup_eq_iSup_of_lintegral_eq`): `⟨g, P_t f⟩_ν = ⟨f, P_t g⟩_ν` (`lbmSymmetryInput`).
This proves the symmetry at every fixed `t` and for all Borel `f, g ≥ 0` at once (no Laplace transform, no monotone class).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk GMCTilings

variable {d : ℕ} (ν : Measure (Euc d)) [IsLocallyFiniteMeasure ν]

/-- The path functional `Φ(u, ω') = 1_{(0,T]}(u) 1{C_t(ω') + u ≤ T} f(X_t(ω'))`. -/
noncomputable def symPhi (T t : ℝ≥0) (f : Euc d → ℝ≥0∞) (p : ℝ × BrownianPath d) : ℝ≥0∞ :=
  (Ioc (0 : ℝ) T).indicator 1 p.1 *
    ({q : ℝ × BrownianPath d | invClock (pcafClock ν) q.2 t + ENNReal.ofReal q.1 ≤ T}.indicator 1 p *
      f ((tcPath ν p.2).path t))

theorem measurableSet_symPhi (T t : ℝ≥0) :
    MeasurableSet {q : ℝ × BrownianPath d | invClock (pcafClock ν) q.2 t + ENNReal.ofReal q.1 ≤ T} :=
  measurableSet_le (((measurable_invClock PCAF.monotone_pcafClock PCAF.measurable_pcafClock_pathSigma t).comp
    measurable_snd).add (ENNReal.measurable_ofReal.comp measurable_fst)) measurable_const

theorem measurable_symPhi (T t : ℝ≥0) {f : Euc d → ℝ≥0∞} (hf : Measurable f) : Measurable (symPhi ν T t f) :=
  ((measurable_one.indicator measurableSet_Ioc).comp measurable_fst).mul
    ((measurable_one.indicator (measurableSet_symPhi ν T t)).mul
      (hf.comp ((PathSpace.measurable_eval t).comp (measurable_tcPath.comp measurable_snd))))

variable {ν}

/-- **On `Λ*`, `K_T(g,f) = W_T(g,f)`.** -/
theorem clockIntegral_symPhi_eq_winFun {ω : BrownianPath d} (h : ω ∈ tcGoodSet ν) (T t : ℝ≥0)
    {g f : Euc d → ℝ≥0∞} (hg : Measurable g) (hf : Measurable f) :
    ∫⁻ u, g (ω u.toNNReal) * symPhi ν T t f (u, shiftPath u.toNNReal ω) ∂clockMeasure (pcafClock ν ω) =
      winFun ν T t g f ω := by
  set e := (isFullClock_clock_of_mem h).inv with he
  have hμ : clockMeasure (pcafClock ν ω) = clockMeasure (fun s => (e s : ℝ≥0∞)) :=
    congrArg clockMeasure (funext (pcafClock_eq_inv h))
  set H : ℝ≥0 → ℝ≥0∞ := fun b => {b : ℝ≥0 | b + t ≤ e T}.indicator 1 b *
    (g (ω (e.symm b)) * f (ω (e.symm (b + t)))) with hH
  have hHm : Measurable H := by
    have hc : Continuous fun b : ℝ≥0 => ω (e.symm b) := ω.continuous.comp e.symm.continuous
    have hc' : Continuous fun b : ℝ≥0 => ω (e.symm (b + t)) := hc.comp (continuous_id.add continuous_const)
    exact (measurable_one.indicator (measurableSet_le (measurable_id.add_const _) measurable_const)).mul
      ((hg.comp hc.measurable).mul (hf.comp hc'.measurable))
  -- Step 1: the integrand is `H(F_u)` for `u > 0`
  have h1 : ∀ᵐ u ∂clockMeasure (pcafClock ν ω),
      g (ω u.toNNReal) * symPhi ν T t f (u, shiftPath u.toNNReal ω) = H (e u.toNNReal) := by
    filter_upwards [PCAF.ae_mem_Ioi_clockMeasure h.1] with u hu
    have hu0 : (0 : ℝ) < u := hu
    set s := e u.toNNReal with hs
    have hinv : invClock (pcafClock ν) ω s = (u.toNNReal : ℝ≥0∞) := by
      rw [invClock_eq_of_mem h, hs, OrderIso.symm_apply_apply]
    have hadd := invClock_add_of_mem h s t
    rw [hinv, ENNReal.toNNReal_coe] at hadd
    have hpath : (tcPath ν (shiftPath u.toNNReal ω)).path t = ω (e.symm (s + t)) := by
      have hc := coordShift_tcPath_eq h s
      rw [hinv, ENNReal.toNNReal_coe] at hc
      rw [← hc]
      change (tcPath ν ω).path (s + t) = _
      rw [tcPath_path_apply_of_mem h, invClock_eq_of_mem h, ENNReal.toNNReal_coe]
    have hcond : invClock (pcafClock ν) (shiftPath u.toNNReal ω) t + ENNReal.ofReal u ≤ T ↔ s + t ≤ e T := by
      rw [ENNReal.ofReal, add_comm, ← hadd, invClock_eq_of_mem h, ENNReal.coe_le_coe, OrderIso.symm_apply_le]
    have hgω : ω u.toNNReal = ω (e.symm s) := by rw [hs, OrderIso.symm_apply_apply]
    simp only [symPhi, hH, hpath, hgω]
    by_cases hst : s + t ≤ e T
    · have huT : u ∈ Ioc (0 : ℝ) T := by
        refine ⟨hu0, ?_⟩
        have h2 : e.symm s ≤ e.symm (s + t) := e.symm.monotone le_self_add
        have h3 : e.symm (s + t) ≤ T := (OrderIso.symm_apply_le e).2 hst
        rw [hs, OrderIso.symm_apply_apply] at h2
        have h4 : u.toNNReal ≤ T := h2.trans h3
        rw [← Real.coe_toNNReal u hu0.le]; exact_mod_cast h4
      rw [Set.indicator_of_mem huT, Set.indicator_of_mem (show (u, shiftPath u.toNNReal ω) ∈
        {q : ℝ × BrownianPath d | invClock (pcafClock ν) q.2 t + ENNReal.ofReal q.1 ≤ T} from hcond.2 hst),
        Set.indicator_of_mem (show s ∈ {b : ℝ≥0 | b + t ≤ e T} from hst)]
      simp only [Pi.one_apply, one_mul]
    · rw [Set.indicator_of_notMem (show (u, shiftPath u.toNNReal ω) ∉
        {q : ℝ × BrownianPath d | invClock (pcafClock ν) q.2 t + ENNReal.ofReal q.1 ≤ T} from
          fun h' => hst (hcond.1 h')), Set.indicator_of_notMem (show s ∉ {b : ℝ≥0 | b + t ≤ e T} from hst)]
      simp
  rw [lintegral_congr_ae h1, hμ, lintegral_clockMeasure_orderIso e hHm]
  -- Step 3: compare with the window functional (they differ on `{a + t = F_T}`)
  unfold winFun
  have hFT : pcafClock ν ω T = ENNReal.ofReal (e T : ℝ) := by rw [pcafClock_eq_inv h, ENNReal.ofReal_coe_nnreal]
  rw [hFT]
  have hnull : ∀ᵐ a ∂(volume.restrict (Ioi (0 : ℝ))), a ∈ Ioi (0 : ℝ) ∧ a ≠ (e T : ℝ) - t := by
    refine (ae_restrict_mem measurableSet_Ioi).and (ae_restrict_of_ae ?_)
    have := measure_eq_zero_iff_ae_notMem.mp (Real.volume_singleton (a := (e T : ℝ) - t))
    filter_upwards [this] with a ha using fun h' => ha (h' ▸ rfl)
  refine lintegral_congr_ae ?_
  filter_upwards [hnull] with a ⟨ha, hne⟩
  have ha0 : (0 : ℝ) ≤ a := le_of_lt ha
  have hat : (a + t).toNNReal = a.toNNReal + t := by
    rw [Real.toNNReal_add ha0 t.coe_nonneg, Real.toNNReal_coe]
  simp only [hH, icl_eq_inv_symm h, hat]
  have hiff : a.toNNReal + t ≤ e T ↔ ENNReal.ofReal (a + t) < ENNReal.ofReal (e T : ℝ) := by
    rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity), ← NNReal.coe_le_coe, NNReal.coe_add,
      Real.coe_toNNReal _ ha0]
    constructor
    · intro h'; exact lt_of_le_of_ne h' (fun h'' => hne (by linarith))
    · exact le_of_lt
  by_cases hc : a.toNNReal + t ≤ e T
  · rw [Set.indicator_of_mem (show a.toNNReal ∈ {b : ℝ≥0 | b + t ≤ e T} from hc),
      Set.indicator_of_mem (show a ∈ {a : ℝ | ENNReal.ofReal (a + t) < ENNReal.ofReal (e T : ℝ)} from hiff.1 hc)]
    rfl
  · rw [Set.indicator_of_notMem (show a.toNNReal ∉ {b : ℝ≥0 | b + t ≤ e T} from hc),
      Set.indicator_of_notMem (show a ∉ {a : ℝ | ENNReal.ofReal (a + t) < ENNReal.ofReal (e T : ℝ)} from
        fun h' => hc (hiff.2 h'))]

theorem measurable_lintegral_bm_uncurry {h : ℝ × BrownianPath d → ℝ≥0∞} (hh : Measurable h) :
    Measurable fun q : ℝ × Euc d => ∫⁻ ω, h (q.1, ω) ∂(bm q.2) := by
  have h1 : Measurable fun p : ℝ × Euc d => ∫⁻ q, h q ∂PCAF.startKernel d p := hh.lintegral_kernel
  have e : (fun p : ℝ × Euc d => ∫⁻ q, h q ∂PCAF.startKernel d p) = fun p => ∫⁻ ω, h (p.1, ω) ∂(bm p.2) :=
    funext fun p => PCAF.lintegral_startKernel p hh
  rwa [e] at h1

variable (ν) in
/-- `ρ^{g,f}(r) = ∫ g(y) E_y[f(X_t); C_t ≤ r] ν(dy)`. -/
noncomputable def symRho (t : ℝ≥0) (g f : Euc d → ℝ≥0∞) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ y, g y * ∫⁻ ω, {ω : BrownianPath d | invClock (pcafClock ν) ω t ≤ ENNReal.ofReal r}.indicator 1 ω *
    f ((tcPath ν ω).path t) ∂(bm y) ∂ν

theorem monotone_symRho (t : ℝ≥0) (g f : Euc d → ℝ≥0∞) : Monotone (symRho ν t g f) := by
  intro r r' hrr'
  refine lintegral_mono fun y => mul_le_mul' le_rfl (lintegral_mono fun ω => mul_le_mul' ?_ le_rfl)
  exact Set.indicator_le_indicator_of_subset (fun ω hω => le_trans hω (ENNReal.ofReal_le_ofReal hrr'))
    (fun _ => bot_le) ω

/-- **Markov side**: `E_Leb K_T(g,f) = ∫_0^T ρ^{g,f}(T − u) du` (Lemma L2.12 and `∫ p_u(x,y) dx = 1`). -/
theorem lintegral_lintegral_clock_symPhi (hd : 2 ≤ d) (hν : IsKatoPB ν) (T t : ℝ≥0) {g f : Euc d → ℝ≥0∞}
    (hg : Measurable g) (hf : Measurable f) :
    ∫⁻ x, ∫⁻ ω, ∫⁻ u, g (ω u.toNNReal) * symPhi ν T t f (u, shiftPath u.toNNReal ω)
        ∂clockMeasure (pcafClock ν ω) ∂(bm x) = ∫⁻ u in Ioc (0 : ℝ) T, symRho ν t g f (T - u) := by
  have hΦ := measurable_symPhi ν T t hf
  set K : ℝ → Euc d → ℝ≥0∞ := fun u y => g y * ∫⁻ ω', symPhi ν T t f (u, ω') ∂(bm y) with hK
  have hKm : Measurable fun q : ℝ × Euc d => K q.1 q.2 :=
    (hg.comp measurable_snd).mul (measurable_lintegral_bm_uncurry hΦ)
  have hR : ∀ x, ∫⁻ ω, ∫⁻ u, g (ω u.toNNReal) * symPhi ν T t f (u, shiftPath u.toNNReal ω)
      ∂clockMeasure (pcafClock ν ω) ∂(bm x) =
        ∫⁻ u in Ioi (0 : ℝ), ∫⁻ y, ENNReal.ofReal (heat u x y) * K u y ∂ν := fun x => by
    rw [revuzPathFunctional hd ν hν x g (symPhi ν T t f) hg hΦ]
    refine lintegral_congr fun u => lintegral_congr fun y => ?_
    simp only [hK]; ring
  rw [lintegral_congr hR]
  have hjoint : Measurable fun p : (Euc d × ℝ) × Euc d => ENNReal.ofReal (heat p.1.2 p.1.1 p.2) * K p.1.2 p.2 :=
    (measurable_heat_uncurry₃.comp (measurable_fst.snd.prodMk (measurable_fst.fst.prodMk measurable_snd))).ennreal_ofReal.mul
      (hKm.comp (measurable_fst.snd.prodMk measurable_snd))
  rw [lintegral_lintegral_swap hjoint.lintegral_prod_right'.aemeasurable]
  have hI : ∀ u ∈ Ioi (0 : ℝ), ∫⁻ x, ∫⁻ y, ENNReal.ofReal (heat u x y) * K u y ∂ν = ∫⁻ y, K u y ∂ν := by
    intro u hu
    have hj : Measurable fun p : Euc d × Euc d => ENNReal.ofReal (heat u p.1 p.2) * K u p.2 :=
      (measurable_heat_uncurry₃.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal.mul
        (hKm.comp (measurable_const.prodMk measurable_snd))
    rw [lintegral_lintegral_swap hj.aemeasurable]
    refine lintegral_congr fun y => ?_
    have hm : Measurable fun x : Euc d => ENNReal.ofReal (heat u x y) :=
      (measurable_heat_uncurry₃.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))).ennreal_ofReal
    rw [lintegral_mul_const _ hm, lintegral_heat_left hu, one_mul]
  rw [setLIntegral_congr_fun measurableSet_Ioi hI]
  have hK2 : ∀ u ∈ Ioi (0 : ℝ), ∫⁻ y, K u y ∂ν = (Ioc (0 : ℝ) T).indicator 1 u * symRho ν t g f (T - u) := by
    intro u hu
    have hu0 : (0 : ℝ) < u := hu
    by_cases huT : u ∈ Ioc (0 : ℝ) T
    · rw [Set.indicator_of_mem huT, Pi.one_apply, one_mul]
      refine lintegral_congr fun y => ?_
      simp only [hK, symPhi, Set.indicator_of_mem huT, Pi.one_apply, one_mul]
      congr 1
      refine lintegral_congr fun ω' => ?_
      congr 1
      have hiff : invClock (pcafClock ν) ω' t + ENNReal.ofReal u ≤ T ↔
          invClock (pcafClock ν) ω' t ≤ ENNReal.ofReal (T - u) := by
        rw [ENNReal.ofReal_sub _ hu0.le, ENNReal.ofReal_coe_nnreal,
          ENNReal.le_sub_iff_add_le_right ENNReal.ofReal_ne_top
            (by rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal huT.2)]
      by_cases hc : invClock (pcafClock ν) ω' t + ENNReal.ofReal u ≤ T
      · rw [Set.indicator_of_mem (show (u, ω') ∈ {q : ℝ × BrownianPath d |
          invClock (pcafClock ν) q.2 t + ENNReal.ofReal q.1 ≤ T} from hc),
          Set.indicator_of_mem (show ω' ∈ {ω : BrownianPath d |
            invClock (pcafClock ν) ω t ≤ ENNReal.ofReal (T - u)} from hiff.1 hc)]
        rfl
      · rw [Set.indicator_of_notMem (show (u, ω') ∉ {q : ℝ × BrownianPath d |
          invClock (pcafClock ν) q.2 t + ENNReal.ofReal q.1 ≤ T} from hc),
          Set.indicator_of_notMem (show ω' ∉ {ω : BrownianPath d |
            invClock (pcafClock ν) ω t ≤ ENNReal.ofReal (T - u)} from fun h' => hc (hiff.2 h'))]
    · rw [Set.indicator_of_notMem huT, zero_mul]
      refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun y => ?_)
      simp [hK, symPhi, Set.indicator_of_notMem huT]
  rw [setLIntegral_congr_fun measurableSet_Ioi hK2, ← lintegral_indicator measurableSet_Ioi,
    ← lintegral_indicator measurableSet_Ioc]
  refine lintegral_congr fun u => ?_
  by_cases hu : u ∈ Ioc (0 : ℝ) T
  · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (show u ∈ Ioi (0 : ℝ) from hu.1), Set.indicator_of_mem hu,
      Pi.one_apply, one_mul]
  · rw [Set.indicator_of_notMem hu]
    by_cases hu' : u ∈ Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem hu', Set.indicator_of_notMem hu, zero_mul]
    · rw [Set.indicator_of_notMem hu']

/-- On `Λ*` (`P_x`-a.s.), `E_x K_T(g,f) = E_x W_T(g,f)`. -/
theorem lintegral_clock_symPhi_eq_winFun (hd : 2 ≤ d) (hν : IsTCMeasure ν) (T t : ℝ≥0)
    {g f : Euc d → ℝ≥0∞} (hg : Measurable g) (hf : Measurable f) (x : Euc d) :
    ∫⁻ ω, ∫⁻ u, g (ω u.toNNReal) * symPhi ν T t f (u, shiftPath u.toNNReal ω)
        ∂clockMeasure (pcafClock ν ω) ∂(bm x) = ∫⁻ ω, winFun ν T t g f ω ∂(bm x) := by
  refine lintegral_congr_ae ?_
  filter_upwards [ae_mem_tcGoodSet hd hν.1 hν.2 x] with ω h
  exact clockIntegral_symPhi_eq_winFun h T t hg hf

/-- **Reversal under `P_Leb`**: `E_Leb W_T(g,f) = E_Leb W_T(f,g)` (Theorem L2.10(h), Lemma L2.11). -/
theorem lintegral_winFun_symm (hd : 2 ≤ d) (hν : IsTCMeasure ν) (T t : ℝ≥0) {g f : Euc d → ℝ≥0∞}
    (hg : Measurable g) (hf : Measurable f) :
    ∫⁻ x, ∫⁻ ω, winFun ν T t g f ω ∂(bm x) = ∫⁻ x, ∫⁻ ω, winFun ν T t f g ω ∂(bm x) := by
  have hW := measurable_winFun ν T t hg hf
  calc ∫⁻ x, ∫⁻ ω, winFun ν T t g f ω ∂(bm x)
      = ∫⁻ x, ∫⁻ ω, winFun ν T t g f (PCAF.stopPath T ω) ∂(bm x) := by simp_rw [winFun_stopPath]
    _ = ∫⁻ x, ∫⁻ ω, winFun ν T t g f (PCAF.revPath T ω) ∂(bm x) := (bmReversal d T _ hW).symm
    _ = ∫⁻ x, ∫⁻ ω, winFun ν T t f g ω ∂(bm x) := by
      refine lintegral_congr_ae ?_
      filter_upwards [kato_reversal hd hν.1 T] with x hx
      refine lintegral_congr_ae ?_
      filter_upwards [hx, ae_mem_tcGoodSet hd hν.1 hν.2 x] with ω h1 h2
      exact winFun_revPath h2 g f h1

/-- The limit of `ρ^{g,f}`: `⟨g, P_t f⟩_ν`. -/
theorem iSup_symRho (hd : 2 ≤ d) (hν : IsTCMeasure ν) (t : ℝ≥0) {g f : Euc d → ℝ≥0∞}
    (hg : Measurable g) (hf : Measurable f) :
    ⨆ r, symRho ν t g f r = ∫⁻ y, g y * ∫⁻ p, f (p.path t) ∂(lbmLawFrom ν y) ∂ν := by
  have hlaw : ∀ y, ∫⁻ p, f (p.path t) ∂(lbmLawFrom ν y) = ∫⁻ ω, f ((tcPath ν ω).path t) ∂(bm y) := fun y => by
    have hfm : Measurable fun p : PathSpace d => f (p.path t) := hf.comp (PathSpace.measurable_eval t)
    rw [lbmLawFrom_eq_tcKernel hd hν.1 hν.2, tcKernel_apply, lintegral_map hfm measurable_tcPath]
  simp_rw [hlaw]
  have hfX : Measurable fun ω : BrownianPath d => f ((tcPath ν ω).path t) :=
    hf.comp ((PathSpace.measurable_eval t).comp measurable_tcPath)
  have hC := measurable_invClock (d := d) PCAF.monotone_pcafClock (PCAF.measurable_pcafClock_pathSigma (ν := ν)) t
  have hIm : ∀ r : ℝ, Measurable fun ω : BrownianPath d =>
      {ω : BrownianPath d | invClock (pcafClock ν) ω t ≤ ENNReal.ofReal r}.indicator (1 : BrownianPath d → ℝ≥0∞) ω *
        f ((tcPath ν ω).path t) := fun r =>
    (measurable_one.indicator (measurableSet_le hC measurable_const)).mul hfX
  have hImono : ∀ ω : BrownianPath d, Monotone fun n : ℕ =>
      {ω : BrownianPath d | invClock (pcafClock ν) ω t ≤ ENNReal.ofReal n}.indicator (1 : BrownianPath d → ℝ≥0∞) ω *
        f ((tcPath ν ω).path t) := fun ω n n' hnn' =>
    mul_le_mul' (Set.indicator_le_indicator_of_subset (fun ω' hω' => le_trans hω'
      (ENNReal.ofReal_le_ofReal (by exact_mod_cast hnn'))) (fun _ => bot_le) ω) le_rfl
  refine le_antisymm (iSup_le fun r => lintegral_mono fun y => mul_le_mul' le_rfl (lintegral_mono fun ω => ?_)) ?_
  · calc _ ≤ 1 * f ((tcPath ν ω).path t) := mul_le_mul' (PCAF.indicator_one_le_one' _ _) le_rfl
      _ = _ := one_mul _
  · refine le_trans ?_ (iSup_le fun n : ℕ => le_iSup (symRho ν t g f) (n : ℝ))
    unfold symRho
    have hGn : ∀ n : ℕ, Measurable fun y => g y * ∫⁻ ω, {ω : BrownianPath d |
        invClock (pcafClock ν) ω t ≤ ENNReal.ofReal (n : ℝ)}.indicator 1 ω * f ((tcPath ν ω).path t) ∂(bm y) :=
      fun n => hg.mul (measurable_lintegral_bm (hIm n))
    rw [← lintegral_iSup hGn (fun n n' hnn' y => mul_le_mul' le_rfl (lintegral_mono fun ω => hImono ω hnn'))]
    refine lintegral_mono fun y => ?_
    rw [← ENNReal.mul_iSup, ← lintegral_iSup (fun n => hIm n) (fun n n' hnn' ω => hImono ω hnn')]
    refine mul_le_mul' le_rfl (lintegral_mono_ae ?_)
    filter_upwards [ae_mem_tcGoodSet hd hν.1 hν.2 y] with ω hω
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (invClock_ne_top_of_mem hω t)
    refine le_iSup_of_le n ?_
    rw [Set.indicator_of_mem (show ω ∈ {ω : BrownianPath d | invClock (pcafClock ν) ω t ≤ ENNReal.ofReal n} from
      by rw [Set.mem_ofPred_eq, ENNReal.ofReal_natCast]; exact hn.le), Pi.one_apply, one_mul]

/-- **Proposition L2.17** (blueprint L2): the Liouville semigroup is `ν`-symmetric, `∫ g P_t f dν = ∫ f P_t g dν` for all
Borel `f, g ≥ 0` and `t ≥ 0`, under Hypothesis L2A.1 (`LBMSymmetryInput d`). -/
theorem lbmSymmetryInput (hd : 2 ≤ d) : LBMSymmetryInput d := by
  intro ν hν t f g hf hg
  have := hν.1.1
  rw [← iSup_symRho hd hν t hg hf, ← iSup_symRho hd hν t hf hg]
  refine iSup_eq_iSup_of_lintegral_eq (monotone_symRho t g f) (monotone_symRho t f g) fun T hT => ?_
  have hTT : ((T.toNNReal : ℝ≥0) : ℝ) = T := Real.coe_toNNReal _ hT.le
  rw [← hTT, ← lintegral_lintegral_clock_symPhi hd hν.1 T.toNNReal t hg hf,
    ← lintegral_lintegral_clock_symPhi hd hν.1 T.toNNReal t hf hg]
  simp_rw [lintegral_clock_symPhi_eq_winFun hd hν T.toNNReal t hg hf,
    lintegral_clock_symPhi_eq_winFun hd hν T.toNNReal t hf hg]
  exact lintegral_winFun_symm hd hν T.toNNReal t hg hf

end LBMHigherDim
