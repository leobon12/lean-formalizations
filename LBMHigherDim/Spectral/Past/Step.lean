import LBMHigherDim.Spectral.Past.Shift

/-!
# Lemma L3.8, Step 1: the past at a fixed time (blueprint L3)

* `futureFunctional ν g`: the measurable version `sup_N ∫_{(0,N]} g(ω, u) dF_u(ω)` of `ω ↦ ∫ g(ω, u) dF_u(ω)` (equal on `Λ`,
  `futureFunctional_eq`).
* `lintegral_indicator_mul_clock_past` (**Step 1**): for `Γ ∈ 𝓕⁰_a`, Borel `η ≥ 0` vanishing on `(-∞, a]` and Borel `w ≥ 0`,
  `E_x[1_Γ ∫ η(s) w(B_s) dF_s] = ∫_0^∞ η(s) ∫ P_{x,y,s}(Γ) w(y) p_s(x,y) ν(dy) ds`.
  Proof: on `Λ`, `∫ η w(B) dF = Ξ ∘ θ_a` (`setLIntegral_Ioi_clockMeasure_shift`); the Markov property at `a`
  (`bmMarkovPlus`); the Revuz formula from `B_a` (`kato_isStrictPCAF`); Tonelli; (Br1) (`setLIntegral_heat_eq_bridge`);
  the substitution `s = a + u`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk GMCTilings

variable {d : ℕ} {ν : Measure (Euc d)}

/-- The measurable version of `ω ↦ ∫ g(ω, u) dF_u(ω)`: `sup_N ∫ g(ω, ·) d(1_Λ dF|_{(0,N]})`. -/
noncomputable def futureFunctional (ν : Measure (Euc d)) [IsLocallyFiniteMeasure ν] (g : BrownianPath d × ℝ → ℝ≥0∞)
    (ω : BrownianPath d) : ℝ≥0∞ :=
  ⨆ N : ℕ, ∫⁻ u, g (ω, u) ∂PCAF.clockKernel ν N ω

theorem measurable_futureFunctional [IsLocallyFiniteMeasure ν] {g : BrownianPath d × ℝ → ℝ≥0∞} (hg : Measurable g) :
    Measurable (futureFunctional ν g) :=
  Measurable.iSup fun N => PCAF.measurable_lintegral_kernel_of_finite
    (fun ω => PCAF.isFiniteMeasure_clockKernelFun N ω) (f := fun ω u => g (ω, u)) hg

theorem futureFunctional_eq [IsLocallyFiniteMeasure ν] {g : BrownianPath d × ℝ → ℝ≥0∞} (hg : Measurable g)
    {ω : BrownianPath d} (hω : ClockExists ν ω) :
    futureFunctional ν g ω = ∫⁻ u, g (ω, u) ∂clockMeasure (pcafClock ν ω) := by
  unfold futureFunctional
  simp only [PCAF.lintegral_clockKernel _ hω]
  rw [PCAF.iSup_setLIntegral_Ioc _ (F := fun u => g (ω, u)) (hg.comp (measurable_const.prodMk measurable_id)),
    PCAF.restrict_Ioi_clockMeasure hω]

theorem indicator_one_mul_eq (Γ : Set (BrownianPath d)) (ω : BrownianPath d) (c : ℝ≥0∞) :
    Γ.indicator 1 ω * c = Γ.indicator (fun _ => c) ω := by
  by_cases h : ω ∈ Γ <;> simp [h]

theorem indicator_one_ne_top (Γ : Set (BrownianPath d)) (ω : BrownianPath d) :
    Γ.indicator (1 : BrownianPath d → ℝ≥0∞) ω ≠ ⊤ := by
  by_cases h : ω ∈ Γ <;> simp [h]

theorem measurable_pastEval : Measurable fun q : BrownianPath d × ℝ => q.1 q.2.toNNReal := by
  have heval : Measurable (fun p : BrownianPath d × ℝ≥0 => p.1 p.2) := by fun_prop
  exact heval.comp (measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd))

/-- Translation `s = a + u` for an integrand vanishing on `(-∞, a]`. -/
theorem setLIntegral_Ioi_add_eq {Φ : ℝ → ℝ≥0∞} {a : ℝ} (ha : 0 ≤ a) (hΦ : ∀ s ≤ a, Φ s = 0) :
    ∫⁻ u in Ioi (0 : ℝ), Φ (a + u) = ∫⁻ s in Ioi (0 : ℝ), Φ s := by
  have hsupp : Function.support Φ ⊆ Ioi a := fun s hs => by
    by_contra h; exact hs (hΦ s (not_lt.mp h))
  rw [setLIntegral_eq_of_support_subset (hsupp.trans (Ioi_subset_Ioi ha)), ← lintegral_indicator measurableSet_Ioi]
  have e : ∀ u, (Ioi (0 : ℝ)).indicator (fun u => Φ (a + u)) u = (Ioi a).indicator Φ (a + u) := by
    intro u
    by_cases hu : 0 < u
    · rw [indicator_of_mem (show u ∈ Ioi (0 : ℝ) from hu),
        indicator_of_mem (show a + u ∈ Ioi a from lt_add_of_pos_right a hu)]
    · rw [indicator_of_notMem (show u ∉ Ioi (0 : ℝ) from hu),
        indicator_of_notMem (show a + u ∉ Ioi a from fun h => hu (by simpa using h))]
  simp_rw [e]
  rw [lintegral_add_left_eq_self ((Ioi a).indicator Φ) a, lintegral_indicator measurableSet_Ioi,
    setLIntegral_eq_of_support_subset hsupp]

/-- **Lemma L3.8, Step 1** (blueprint L3): for `Γ ∈ 𝓕⁰_a`, Borel `η ≥ 0` vanishing on `(-∞, a]` and Borel `w ≥ 0`,
`E_x[1_Γ ∫ η(s) w(B_s) dF_s] = ∫_0^∞ η(s) ∫ P_{x,y,s}(Γ) w(y) p_s(x,y) ν(dy) ds`. -/
theorem lintegral_indicator_mul_clock_past (hd : 2 ≤ d) (hν : IsKatoPB ν) (x : Euc d) {a : ℝ≥0}
    {Γ : Set (BrownianPath d)} (hΓ : MeasurableSet[pathSigma d a] Γ) {η : ℝ → ℝ≥0∞} (hη : Measurable η)
    (hηa : ∀ s ≤ (a : ℝ), η s = 0) {w : Euc d → ℝ≥0∞} (hw : Measurable w) :
    ∫⁻ ω, Γ.indicator 1 ω * ∫⁻ s, η s * w (ω s.toNNReal) ∂clockMeasure (pcafClock ν ω) ∂(bm x) =
      ∫⁻ s in Ioi (0 : ℝ), η s * ∫⁻ y, bridge x y s.toNNReal Γ * w y * ENNReal.ofReal (heat s x y) ∂ν := by
  have := hν.1
  have hΛ : ∀ y : Euc d, ∀ᵐ ω ∂(bm y), ClockExists ν ω := fun y =>
    PCAF.ae_clockExists hd (bmMarkovPlus d) (bmOccupation hd) (greenBallFacts hd) hν y
  have hRev := (kato_isStrictPCAF hd hν).2.1
  have hΓm : MeasurableSet Γ := pathSigma_le d a _ hΓ
  set g : BrownianPath d × ℝ → ℝ≥0∞ := fun q => η ((a : ℝ) + q.2) * w (q.1 q.2.toNNReal) with hg
  have hgm : Measurable g :=
    (hη.comp ((measurable_const_add _).comp measurable_snd)).mul (hw.comp measurable_pastEval)
  -- (i) on `Λ`: `∫ η w(B) dF = Ξ ∘ θ_a`
  have hpath : ∀ ω, ClockExists ν ω →
      ∫⁻ s, η s * w (ω s.toNNReal) ∂clockMeasure (pcafClock ν ω) = futureFunctional ν g (shiftPath a ω) := by
    intro ω h
    have hθ := h.shift a
    rw [futureFunctional_eq hgm hθ]
    have hsupp : Function.support (fun s => η s * w (ω s.toNNReal)) ⊆ Ioi (a : ℝ) := by
      intro s hs
      by_contra hsa
      exact hs (by simp only; rw [hηa s (not_lt.mp hsa), zero_mul])
    rw [← setLIntegral_eq_of_support_subset hsupp,
      setLIntegral_Ioi_clockMeasure_shift h a (g := fun s => η s * w (ω s.toNNReal))
        (hη.mul (hw.comp (ω.continuous.comp continuous_real_toNNReal).measurable))]
    refine lintegral_congr_ae ?_
    filter_upwards [PCAF.ae_mem_Ioi_clockMeasure hθ] with u hu
    simp only [hg]
    rw [Real.toNNReal_add a.coe_nonneg (le_of_lt hu), Real.toNNReal_coe, PCAF.shiftPath_apply']
  -- (ii) the Markov property at `a`
  have hΓa0 : Measurable[pathSigma d a] (Γ.indicator (1 : BrownianPath d → ℝ≥0∞)) := by
    let _ : MeasurableSpace (BrownianPath d) := pathSigma d a
    exact measurable_one.indicator hΓ
  have hΓa : Measurable[pathSigmaPlus d a] (Γ.indicator (1 : BrownianPath d → ℝ≥0∞)) :=
    hΓa0.mono (pathSigma_le_pathSigmaPlus d a) le_rfl
  have h1 : ∫⁻ ω, Γ.indicator 1 ω * ∫⁻ s, η s * w (ω s.toNNReal) ∂clockMeasure (pcafClock ν ω) ∂(bm x) =
      ∫⁻ ω, Γ.indicator 1 ω * ∫⁻ ω', futureFunctional ν g ω' ∂(bm (ω a)) ∂(bm x) := by
    rw [← bmMarkovPlus d x a _ hΓa _ (measurable_futureFunctional hgm)]
    refine lintegral_congr_ae ?_
    filter_upwards [hΛ x] with ω h
    rw [hpath ω h]
  -- (iii) the Revuz formula from every start
  have hE : ∀ y : Euc d, ∫⁻ ω', futureFunctional ν g ω' ∂(bm y) =
      ∫⁻ u in Ioi (0 : ℝ), η ((a : ℝ) + u) * ∫⁻ z, w z * ENNReal.ofReal (heat u y z) ∂ν := by
    intro y
    rw [← hRev y (fun u => η ((a : ℝ) + u)) w (hη.comp (measurable_const_add _)) hw]
    refine lintegral_congr_ae ?_
    filter_upwards [hΛ y] with ω' h
    rw [futureFunctional_eq hgm h]
  simp_rw [hE] at h1
  rw [h1]
  -- (iv) Tonelli, (Br1) and `s = a + u`
  set H : BrownianPath d → ℝ → Euc d → ℝ≥0∞ := fun ω u z =>
    Γ.indicator 1 ω * (η ((a : ℝ) + u) * (w z * ENNReal.ofReal (heat u (ω a) z))) with hH
  have hHm : Measurable fun q : (BrownianPath d × ℝ) × Euc d => H q.1.1 q.1.2 q.2 := by
    have h1 : Measurable fun q : (BrownianPath d × ℝ) × Euc d => heat q.1.2 (q.1.1 a) q.2 :=
      measurable_heat_uncurry₃.comp ((measurable_snd.comp measurable_fst).prodMk
        (((measurable_eval_path a).comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd))
    exact ((measurable_one.indicator hΓm).comp (measurable_fst.comp measurable_fst)).mul
      ((hη.comp ((measurable_const_add _).comp (measurable_snd.comp measurable_fst))).mul
        ((hw.comp measurable_snd).mul h1.ennreal_ofReal))
  have hpm : ∀ (u : ℝ) (ω : BrownianPath d), Measurable fun z => w z * ENNReal.ofReal (heat u (ω a) z) := fun u ω =>
    hw.mul (measurable_heat_uncurry₃.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).ennreal_ofReal
  have hA : ∀ ω, Γ.indicator 1 ω * ∫⁻ u in Ioi (0 : ℝ), η ((a : ℝ) + u) *
      ∫⁻ z, w z * ENNReal.ofReal (heat u (ω a) z) ∂ν = ∫⁻ u in Ioi (0 : ℝ), ∫⁻ z, H ω u z ∂ν := by
    intro ω
    rw [← lintegral_const_mul' _ _ (indicator_one_ne_top Γ ω)]
    refine lintegral_congr fun u => ?_
    rw [← lintegral_const_mul _ (hpm u ω), ← lintegral_const_mul' _ _ (indicator_one_ne_top Γ ω)]
  have hbm : ∀ (t : ℝ), Measurable fun z => bridge x z t.toNNReal Γ * w z * ENNReal.ofReal (heat t x z) := by
    intro t
    have hb0 : Measurable fun z : Euc d => (x, z, t.toNNReal) :=
      measurable_const.prodMk (measurable_id.prodMk measurable_const)
    have hb1 : Measurable fun z : Euc d => bridge x z t.toNNReal :=
      Measurable.comp (g := fun p : Euc d × Euc d × ℝ≥0 => bridge p.1 p.2.1 p.2.2)
        (f := fun z : Euc d => (x, z, t.toNNReal)) measurable_bridge hb0
    have hb : Measurable fun z : Euc d => bridge x z t.toNNReal Γ :=
      Measurable.comp (g := fun μ : Measure (BrownianPath d) => μ Γ) (f := fun z : Euc d => bridge x z t.toNNReal)
        (Measure.measurable_coe hΓm) hb1
    exact (hb.mul hw).mul
      (measurable_heat_uncurry₃.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).ennreal_ofReal
  have hB : ∀ u ∈ Ioi (0 : ℝ), ∀ z, ∫⁻ ω, H ω u z ∂(bm x) =
      η ((a : ℝ) + u) * (bridge x z ((a : ℝ) + u).toNNReal Γ * w z * ENNReal.ofReal (heat ((a : ℝ) + u) x z)) := by
    intro u hu z
    have e : ∀ ω, H ω u z = Γ.indicator (fun ω => (η ((a : ℝ) + u) * w z) * ENNReal.ofReal (heat u (ω a) z)) ω := by
      intro ω
      by_cases h : ω ∈ Γ
      · simp only [hH, indicator_of_mem h, Pi.one_apply, one_mul, mul_assoc]
      · simp only [hH, indicator_of_notMem h, zero_mul]
    simp_rw [e]
    have hm : Measurable fun ω : BrownianPath d => ENNReal.ofReal (heat u (ω a) z) :=
      (measurable_heat_uncurry₃.comp (measurable_const.prodMk ((measurable_eval_path a).prodMk
        measurable_const))).ennreal_ofReal
    rw [lintegral_indicator hΓm, lintegral_const_mul _ hm, setLIntegral_heat_eq_bridge x z a hu hΓ]
    ring
  calc ∫⁻ ω, Γ.indicator 1 ω * (∫⁻ u in Ioi (0 : ℝ), η ((a : ℝ) + u) *
        ∫⁻ z, w z * ENNReal.ofReal (heat u (ω a) z) ∂ν) ∂(bm x)
      = ∫⁻ ω, (∫⁻ u in Ioi (0 : ℝ), ∫⁻ z, H ω u z ∂ν) ∂(bm x) := lintegral_congr hA
    _ = ∫⁻ u in Ioi (0 : ℝ), ∫⁻ ω, ∫⁻ z, H ω u z ∂ν ∂(bm x) :=
        lintegral_lintegral_swap (hHm.lintegral_prod_right' (ν := ν)).aemeasurable
    _ = ∫⁻ u in Ioi (0 : ℝ), ∫⁻ z, ∫⁻ ω, H ω u z ∂(bm x) ∂ν := by
        refine lintegral_congr fun u => lintegral_lintegral_swap ?_
        exact (hHm.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).aemeasurable
    _ = ∫⁻ u in Ioi (0 : ℝ), η ((a : ℝ) + u) * ∫⁻ z, bridge x z ((a : ℝ) + u).toNNReal Γ * w z *
          ENNReal.ofReal (heat ((a : ℝ) + u) x z) ∂ν := by
        refine setLIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
        rw [lintegral_congr (hB u hu), lintegral_const_mul _ (hbm _)]
    _ = ∫⁻ s in Ioi (0 : ℝ), η s * ∫⁻ y, bridge x y s.toNNReal Γ * w y * ENNReal.ofReal (heat s x y) ∂ν :=
        setLIntegral_Ioi_add_eq (Φ := fun s => η s * ∫⁻ y, bridge x y s.toNNReal Γ * w y *
          ENNReal.ofReal (heat s x y) ∂ν) a.coe_nonneg (fun s hs => by simp only [hηa s hs, zero_mul])

end LBMHigherDim
