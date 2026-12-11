import LBMHigherDim.Spectral.Occupation

/-!
# Lemma 5.16 (corrected) and the spectral moments as densities (blueprint L3, Lemma 5.16)

* `PastRevuzStatement ν`: the exact statement of **Lemma L3.8** (Revuz identity for functionals of the past, disintegrated
  along Brownian bridges).
* `measurable_psiKernel`: `(x, y) ↦ k_ψ(x,y)` is Borel ((Br4), Tonelli).
* `lintegral_psiKernel` (**Lemma 5.16**): for `ν` satisfying Hypothesis L2A.1 and Lemma L3.8,
  `∫_0^∞ ψ(t) P_t f(x) dt = ∫ f(y) k_ψ(x,y) ν(dy)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

/-- **Lemma L3.8** (blueprint L3, exact statement): for every `x`, Borel `f ≥ 0` and Borel `ψ ≥ 0` on `ℝ × [0,∞]`,
`E_x ∫ ψ(s, F_s) f(B_s) dF_s = ∫_0^∞ ∫ E_{x,y,s}[ψ(s, F_s)] f(y) p_s(x,y) ν(dy) ds`. -/
def PastRevuzStatement (ν : Measure (Euc d)) : Prop :=
  ∀ (x : Euc d) (f : Euc d → ℝ≥0∞) (ψ : ℝ × ℝ≥0∞ → ℝ≥0∞), Measurable f → Measurable ψ →
    ∫⁻ ω, ∫⁻ s, ψ (s, pcafClock ν ω s.toNNReal) * f (ω s.toNNReal) ∂clockMeasure (pcafClock ν ω) ∂(bm x) =
      ∫⁻ s in Ioi (0 : ℝ), ∫⁻ y, (∫⁻ ω, ψ (s, pcafClock ν ω s.toNNReal) ∂(bridge x y s.toNNReal)) * f y *
        ENNReal.ofReal (heat s x y) ∂ν

theorem measurable_bridgeFunctional (ν : Measure (Euc d)) [IsLocallyFiniteMeasure ν] {ψ : ℝ → ℝ≥0∞}
    (hψ : Measurable ψ) :
    Measurable fun q : (Euc d × Euc d) × ℝ =>
      ∫⁻ ω, ψ (pcafClock ν ω q.2.toNNReal).toReal ∂(bridge q.1.1 q.1.2 q.2.toNNReal) := by
  have hΦ : Measurable fun p : ℝ≥0 × BrownianPath d => ψ (pcafClock ν p.2 p.1).toReal :=
    hψ.comp PCAF.measurable_pcafClock_uncurry.ennreal_toReal
  have h := measurable_lintegral_bridge hΦ
  exact Measurable.comp (g := fun p : Euc d × Euc d × ℝ≥0 =>
      ∫⁻ ω, ψ (pcafClock ν ω p.2.2).toReal ∂(bridge p.1 p.2.1 p.2.2))
    (f := fun q : (Euc d × Euc d) × ℝ => (q.1.1, q.1.2, q.2.toNNReal)) h
    ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_real_toNNReal.comp measurable_snd)))

/-- `(x, y) ↦ k_ψ(x,y)` is Borel (blueprint L3, Lemma 5.16; (Br4) and Tonelli). -/
theorem measurable_psiKernel (ν : Measure (Euc d)) [IsLocallyFiniteMeasure ν] {ψ : ℝ → ℝ≥0∞} (hψ : Measurable ψ) :
    Measurable (Function.uncurry (psiKernel ν ψ)) := by
  have hh : Measurable fun q : (Euc d × Euc d) × ℝ => ENNReal.ofReal (heat q.2 q.1.1 q.1.2) :=
    (measurable_heat_uncurry₃.comp (measurable_snd.prodMk
      ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_fst)))).ennreal_ofReal
  have h := ((measurable_bridgeFunctional ν hψ).mul hh).lintegral_prod_right'
    (ν := (volume : Measure ℝ).restrict (Ioi 0))
  exact h

/-- `P_t f(x) = E_x f(X_t)`. -/
theorem lbmSemigroup_eq (hd : 2 ≤ d) {ν : Measure (Euc d)} (hν : IsTCMeasure ν) (t : ℝ≥0) {f : Euc d → ℝ≥0∞}
    (hf : Measurable f) (x : Euc d) :
    lbmSemigroup ν t f x = ∫⁻ ω, f ((GMCTilings.lbmPath ν ω).path t) ∂(bm x) := by
  have := hν.1.1
  unfold lbmSemigroup lbmLawFrom
  exact lintegral_map' (hf.comp (PathSpace.measurable_iff_eval.1 measurable_id t)).aemeasurable
    (aemeasurable_lbmPath hd hν.1 hν.2 x)

/-- **Lemma 5.16** (blueprint L3, corrected): for `ν` satisfying Hypothesis L2A.1 and Lemma L3.8, for every `x` and Borel
`ψ, f ≥ 0`, `∫_0^∞ ψ(t) P_t f(x) dt = ∫ f(y) k_ψ(x,y) ν(dy)`, `k_ψ(x,y) = ∫_0^∞ E_{x,y,t}[ψ(F_t)] p_t(x,y) dt`. -/
theorem lintegral_psiKernel (hd : 2 ≤ d) {ν : Measure (Euc d)} (hν : IsTCMeasure ν) (hPR : PastRevuzStatement ν)
    (x : Euc d) {ψ : ℝ → ℝ≥0∞} (hψ : Measurable ψ) {f : Euc d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ t in Ioi (0 : ℝ), ψ t * lbmSemigroup ν t.toNNReal f x = ∫⁻ y, f y * psiKernel ν ψ x y ∂ν := by
  have := hν.1.1
  have hG := ae_mem_tcGoodSet hd hν.1 hν.2 x
  -- the jointly measurable version `ω(C_t)`
  set g : BrownianPath d × ℝ → ℝ≥0∞ := fun p => f (p.1 (icl ν p.1 p.2)) with hg
  have hgm : Measurable g := hf.comp (measurable_pos_icl_uncurry ν)
  have hX : ∀ ω ∈ tcGoodSet ν, ∀ t : ℝ, (GMCTilings.lbmPath ν ω).path t.toNNReal = ω (icl ν ω t) := by
    intro ω hω t
    rw [lbmPath_path_eq_of_mem hω]; rfl
  have h1 : ∀ t : ℝ, lbmSemigroup ν t.toNNReal f x = ∫⁻ ω, g (ω, t) ∂(bm x) := by
    intro t
    rw [lbmSemigroup_eq hd hν _ hf]
    refine lintegral_congr_ae ?_
    filter_upwards [hG] with ω hω
    simp only [hg, hX ω hω t]
  calc ∫⁻ t in Ioi (0 : ℝ), ψ t * lbmSemigroup ν t.toNNReal f x
      = ∫⁻ t in Ioi (0 : ℝ), (∫⁻ ω, ψ t * g (ω, t) ∂(bm x)) := by
        refine lintegral_congr fun t => ?_
        rw [h1 t]
        exact (lintegral_const_mul _ (hgm.comp (measurable_id.prodMk measurable_const))).symm
    _ = ∫⁻ ω, (∫⁻ t in Ioi (0 : ℝ), ψ t * g (ω, t)) ∂(bm x) :=
        lintegral_lintegral_swap (f := fun t ω => ψ t * g (ω, t))
          ((hψ.comp measurable_fst).mul (hgm.comp measurable_swap)).aemeasurable
    _ = ∫⁻ ω, (∫⁻ t in Ioi (0 : ℝ), ψ t * f ((GMCTilings.lbmPath ν ω).path t.toNNReal)) ∂(bm x) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hG] with ω hω
        refine lintegral_congr fun t => ?_
        simp only [hg, hX ω hω t]
    _ = ∫⁻ ω, ∫⁻ s, ψ (pcafClock ν ω s.toNNReal).toReal * f (ω s.toNNReal) ∂clockMeasure (pcafClock ν ω) ∂(bm x) :=
        lintegral_occupation_lbmPath hd hν x hψ hf
    _ = ∫⁻ s in Ioi (0 : ℝ), ∫⁻ y, (∫⁻ ω, ψ (pcafClock ν ω s.toNNReal).toReal ∂(bridge x y s.toNNReal)) * f y *
          ENNReal.ofReal (heat s x y) ∂ν :=
        hPR x f (fun p => ψ p.2.toReal) hf (hψ.comp (ENNReal.measurable_toReal.comp measurable_snd))
    _ = ∫⁻ y, (∫⁻ s in Ioi (0 : ℝ), (∫⁻ ω, ψ (pcafClock ν ω s.toNNReal).toReal ∂(bridge x y s.toNNReal)) * f y *
          ENNReal.ofReal (heat s x y)) ∂ν := by
        have hm : Measurable fun q : ℝ × Euc d => (∫⁻ ω, ψ (pcafClock ν ω q.1.toNNReal).toReal
            ∂(bridge x q.2 q.1.toNNReal)) * f q.2 * ENNReal.ofReal (heat q.1 x q.2) := by
          have h3 := (measurable_bridgeFunctional ν hψ).comp (f := fun q : ℝ × Euc d => ((x, q.2), q.1))
            ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)
          refine (h3.mul (hf.comp measurable_snd)).mul ?_
          exact (measurable_heat_uncurry₃.comp (measurable_fst.prodMk
            (measurable_const.prodMk measurable_snd))).ennreal_ofReal
        exact lintegral_lintegral_swap hm.aemeasurable
    _ = ∫⁻ y, f y * psiKernel ν ψ x y ∂ν := by
        refine lintegral_congr fun y => ?_
        unfold psiKernel
        have hm : Measurable fun s : ℝ => (∫⁻ ω, ψ (pcafClock ν ω s.toNNReal).toReal ∂(bridge x y s.toNNReal)) *
            ENNReal.ofReal (heat s x y) := by
          have h3 : Measurable fun s : ℝ =>
              ∫⁻ ω, ψ (pcafClock ν ω s.toNNReal).toReal ∂(bridge x y s.toNNReal) :=
            (measurable_bridgeFunctional ν hψ).comp (f := fun s : ℝ => ((x, y), s))
              (measurable_const.prodMk measurable_id)
          have h4 : Measurable fun s : ℝ => ENNReal.ofReal (heat s x y) :=
            (measurable_heat_uncurry₃.comp (f := fun s : ℝ => (s, x, y))
              (measurable_id.prodMk measurable_const)).ennreal_ofReal
          exact h3.mul h4
        rw [← lintegral_const_mul _ hm]
        refine lintegral_congr fun s => ?_
        ring

end LBMHigherDim
