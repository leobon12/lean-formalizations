import LBMHigherDim.PCAF.Revuz2.Local

/-!
# Lemma L2.12: the Revuz identity for path functionals (blueprint L2), every `ν ∈ 𝒦_pb`

* `PCAF.lintegral_clock_pathFunctional`: for Borel `h ≥ 0` on `ℝ × C(ℝ≥0, ℝ^d)`,
  `E_x ∫ h(t, θ_t ω) dF^ν_t = ∫_0^∞ ∫ p_t(x,y) E_y[h(t, ·)] ν(dy) dt`;
* `revuzPathFunctional`: the open statement `RevuzPathFunctionalStatement d` of block PCAF (`PCAF/Main.lean`).

Proof: localization. With `W_K = {dist(·, B(0,K+1)ᶜ) > 1}` and `h_K(t, ω) = 1_{W_K}(ω_0) h(t, ω)`, the locality of
Theorem L2.10(f) replaces `F^ν` by `F^{ν|_{B(0,K+1)}}` in the left side for `h_K` (since `(θ_t ω)_0 = ω_t`); for the restricted
measure `E_x F_t < ∞` and `lintegral_clock_pathFunctional_of_fin` applies; on the right `E_y h_K(t, ·) = 1_{W_K}(y) E_y h(t, ·)`
vanishes off `B(0,K+1)`. Monotone convergence in `K` (`W_K ↑ ℝ^d`) on both sides.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim.PCAF

open BouRabeeGwynne ParameterizedWalk GMCTilings

variable {d : ℕ} {ν : Measure (Euc d)}

theorem indicator_one_le_one' {α : Type*} (s : Set α) (a : α) : s.indicator (1 : α → ℝ≥0∞) a ≤ 1 := by
  unfold Set.indicator; split_ifs <;> simp

theorem iSup_indicator_locSet (hd : 1 ≤ d) (y : Euc d) : ⨆ K, (locSet d K).indicator (1 : Euc d → ℝ≥0∞) y = 1 := by
  obtain ⟨K, hK⟩ := exists_mem_locSet hd y
  exact le_antisymm (iSup_le fun _ => indicator_one_le_one' _ _)
    (le_iSup_of_le K (by rw [Set.indicator_of_mem hK]; rfl))

/-- **Lemma L2.12** (every `ν ∈ 𝒦_pb`, every start): `E_x ∫ h(t, θ_t ω) dF_t = ∫_0^∞ ∫ p_t(x,y) E_y[h(t,·)] ν(dy) dt`. -/
theorem lintegral_clock_pathFunctional (hd : 2 ≤ d) (hν : IsKatoPB ν) (x : Euc d)
    {h : ℝ × BrownianPath d → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ ω, ∫⁻ t, h (t, shiftPath t.toNNReal ω) ∂clockMeasure (pcafClock ν ω) ∂(bm x) =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y, (∫⁻ ω', h (t, ω') ∂(bm y)) * ENNReal.ofReal (heat t x y) ∂ν := by
  have := hν.1
  have hd1 : 1 ≤ d := by omega
  have hΛ := ae_clockExists hd (bmMarkovPlus d) (bmOccupation hd) (greenBallFacts hd) hν x
  set hK : ℕ → ℝ × BrownianPath d → ℝ≥0∞ := fun K p => (locSet d K).indicator 1 (p.2 0) * h p with hhK
  have hKm : ∀ K, Measurable (hK K) := fun K =>
    ((measurable_one.indicator (measurableSet_locSet K)).comp ((measurable_eval_path 0).comp measurable_snd)).mul hh
  have hKmono : ∀ p, Monotone fun K => hK K p := fun p K K' hKK' => by
    simp only [hhK]
    exact mul_le_mul' (Set.indicator_le_indicator_of_subset (monotone_locSet hd1 hKK') (fun _ => bot_le) _) le_rfl
  have hKsup : ∀ p, ⨆ K, hK K p = h p := fun p => by
    simp only [hhK]
    rw [← ENNReal.iSup_mul, iSup_indicator_locSet hd1, one_mul]
  -- the identity for each `K`
  have hstep : ∀ K, ∫⁻ ω, ∫⁻ t, hK K (t, shiftPath t.toNNReal ω) ∂clockMeasure (pcafClock ν ω) ∂(bm x) =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y, (locSet d K).indicator 1 y *
        ((∫⁻ ω', h (t, ω') ∂(bm y)) * ENNReal.ofReal (heat t x y)) ∂ν := by
    intro K
    have hνK : IsKatoPB (ν.restrict (ball (0 : Euc d) ((K : ℝ) + 1))) := IsKatoPB.restrict hν _
    have := hνK.1
    have hΛK := ae_clockExists hd (bmMarkovPlus d) (bmOccupation hd) (greenBallFacts hd) hνK x
    have hfinK := fun t => lintegral_pcafClock_restrict_ne_top hd hν (K := (K : ℝ) + 1) (by positivity) x t
    have hres : ν.restrict (ball (0 : Euc d) ((K : ℝ) + 1)) =
        (ν.restrict (ball (0 : Euc d) ((K : ℝ) + 1))).restrict (ball (0 : Euc d) ((K : ℝ) + 1)) := by
      rw [Measure.restrict_restrict measurableSet_ball, inter_self]
    calc ∫⁻ ω, ∫⁻ t, hK K (t, shiftPath t.toNNReal ω) ∂clockMeasure (pcafClock ν ω) ∂(bm x)
        = ∫⁻ ω, ∫⁻ t, hK K (t, shiftPath t.toNNReal ω)
            ∂clockMeasure (pcafClock (ν.restrict (ball (0 : Euc d) ((K : ℝ) + 1))) ω) ∂(bm x) := by
          refine lintegral_congr_ae ?_
          filter_upwards [hΛ, hΛK] with ω h1 h2
          simp only [hhK, shiftPath_apply_zero]
          exact lintegral_indicator_mul_clockMeasure_locality isOpen_ball hres h1 h2 (hh.comp (measurable_pathOccMap ω))
      _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y, (∫⁻ ω', hK K (t, ω') ∂(bm y)) * ENNReal.ofReal (heat t x y)
            ∂(ν.restrict (ball (0 : Euc d) ((K : ℝ) + 1))) :=
          lintegral_clock_pathFunctional_of_fin hd hνK x hfinK (hKm K)
      _ = _ := by
          refine lintegral_congr fun t => ?_
          have e1 : ∀ y, ∫⁻ ω', hK K (t, ω') ∂(bm y) = (locSet d K).indicator 1 y * ∫⁻ ω', h (t, ω') ∂(bm y) := by
            intro y
            rw [← lintegral_const_mul' _ _ (ne_top_of_le_ne_top ENNReal.one_ne_top (indicator_one_le_one' _ _))]
            refine lintegral_congr_ae ?_
            filter_upwards [ae_bm_eval_zero y] with ω' hω'
            simp only [hhK, hω']
          simp_rw [e1, mul_assoc]
          exact setLIntegral_eq_of_support_subset ((Function.support_mul_subset_left _ _).trans
            (Set.support_indicator_subset.trans (locSet_subset K)))
  -- monotone convergence on both sides
  have hL : ∫⁻ ω, ∫⁻ t, h (t, shiftPath t.toNNReal ω) ∂clockMeasure (pcafClock ν ω) ∂(bm x) =
      ⨆ K, ∫⁻ ω, ∫⁻ t, hK K (t, shiftPath t.toNNReal ω) ∂clockMeasure (pcafClock ν ω) ∂(bm x) := by
    have hf : ∀ K, AEMeasurable (fun ω => ∫⁻ t, hK K (t, shiftPath t.toNNReal ω) ∂clockMeasure (pcafClock ν ω))
        (bm x) := fun K =>
      aemeasurable_lintegral_clockMeasure hd hν x (G := fun p => hK K (p.2, shiftPath p.2.toNNReal p.1))
        ((hKm K).comp (measurable_snd.prodMk measurable_shiftPath_uncurry))
    rw [← lintegral_iSup' hf (Eventually.of_forall fun ω K K' hKK' => lintegral_mono fun t => hKmono _ hKK')]
    refine lintegral_congr fun ω => ?_
    have hm : ∀ K, Measurable fun t : ℝ => hK K (t, shiftPath t.toNNReal ω) := fun K =>
      (hKm K).comp (measurable_pathOccMap ω)
    rw [← lintegral_iSup hm (fun K K' hKK' t => hKmono _ hKK')]
    simp_rw [hKsup]
  have hR : ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y, (∫⁻ ω', h (t, ω') ∂(bm y)) * ENNReal.ofReal (heat t x y) ∂ν =
      ⨆ K, ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y, (locSet d K).indicator 1 y *
        ((∫⁻ ω', h (t, ω') ∂(bm y)) * ENNReal.ofReal (heat t x y)) ∂ν := by
    have hB := measurable_lintegral_bm_heat x hh
    have hBK : ∀ K, Measurable fun p : ℝ × Euc d => (locSet d K).indicator (1 : Euc d → ℝ≥0∞) p.2 *
        ((∫⁻ ω', h (p.1, ω') ∂(bm p.2)) * ENNReal.ofReal (heat p.1 x p.2)) := fun K =>
      ((measurable_one.indicator (measurableSet_locSet K)).comp measurable_snd).mul hB
    have hmono : ∀ y, Monotone fun K => (locSet d K).indicator (1 : Euc d → ℝ≥0∞) y := fun y K K' hKK' =>
      Set.indicator_le_indicator_of_subset (monotone_locSet hd1 hKK') (fun _ => bot_le) y
    rw [← lintegral_iSup (fun K => (hBK K).lintegral_prod_right')
      (fun K K' hKK' t => lintegral_mono fun y => mul_le_mul' (hmono y hKK') le_rfl)]
    refine lintegral_congr fun t => ?_
    have hm : ∀ K, Measurable fun y : Euc d => (locSet d K).indicator (1 : Euc d → ℝ≥0∞) y *
        ((∫⁻ ω', h (t, ω') ∂(bm y)) * ENNReal.ofReal (heat t x y)) := fun K =>
      (measurable_one.indicator (measurableSet_locSet K)).mul
        ((measurable_lintegral_bm (hh.comp measurable_prodMk_left)).mul
          ((measurable_heat_uncurry x).comp measurable_prodMk_left).ennreal_ofReal)
    rw [← lintegral_iSup hm (fun K K' hKK' y => mul_le_mul' (hmono y hKK') le_rfl)]
    refine lintegral_congr fun y => ?_
    rw [← ENNReal.iSup_mul, iSup_indicator_locSet hd1, one_mul]
  rw [hL, hR]
  exact iSup_congr hstep

end LBMHigherDim.PCAF

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk

/-- **Lemma L2.12** (blueprint L2): the open statement `RevuzPathFunctionalStatement d` of block PCAF, proved for every
`d ≥ 2`: for `ν ∈ 𝒦_pb`, every start `x`, Borel `g ≥ 0` and `B(ℝ) ⊗ 𝓕⁰_∞`-measurable `Φ ≥ 0`,
`E_x ∫ g(B_u) Φ(u, θ_u ω) dF^ν_u = ∫_0^∞ ∫ p_u(x,y) g(y) E_y[Φ(u,·)] ν(dy) du`. -/
theorem revuzPathFunctional {d : ℕ} (hd : 2 ≤ d) : RevuzPathFunctionalStatement d := by
  intro ν hν x g Φ hg hΦ
  have := hν.1
  have hh : Measurable fun p : ℝ × BrownianPath d => g (p.2 0) * Φ p :=
    (hg.comp ((measurable_eval_path 0).comp measurable_snd)).mul hΦ
  have e := PCAF.lintegral_clock_pathFunctional hd hν x hh
  simp only [PCAF.shiftPath_apply_zero] at e
  rw [e]
  refine lintegral_congr fun t => lintegral_congr fun y => ?_
  have h1 : ∫⁻ ω', g (ω' 0) * Φ (t, ω') ∂(bm y) = g y * ∫⁻ ω', Φ (t, ω') ∂(bm y) := by
    have hΦt : Measurable fun ω' : BrownianPath d => Φ (t, ω') := hΦ.comp measurable_prodMk_left
    rw [← lintegral_const_mul _ hΦt]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_bm_eval_zero y] with ω' hω'
    rw [hω']
  rw [h1]
  ring

end LBMHigherDim
