import LBMHigherDim.Spectral.Past.Measures
import LBMHigherDim.Spectral.SpecKernel

/-!
# Lemma L3.8: the Revuz identity for functionals of the past (blueprint L3), and Theorem B's kernel clause

* `pastRevuzStatement`: for every `ν ∈ 𝒦_pb` (no strict increase needed), `E_x ∫ ψ(s, F_s) f(B_s) dF_s =
  ∫_0^∞ ∫ E_{x,y,s}[ψ(s, F_s)] f(y) p_s(x,y) ν(dy) ds` (`PastRevuzStatement ν`, the exact statement of Lemma L3.8).
* `pastRevuzInput`: SPEC1's named input `PastRevuzInput d` holds for every `d ≥ 2`.
* `theoremB_kernel_all`: the prototype `theoremB_kernel` conclusion, verbatim, with no input;
  `specKernelStatement_all`: SPEC2's named input `SpecKernelStatement d`, with no input.

Proof of L3.8: for the weights `w_k = 1_{B(0,k)} (f ∧ k)` and the horizon `k`, `pastOccMeasure ν x k w_k` and
`pastHeatMeasure ν x k w_k` agree on the predictable σ-algebra (`trim_pastOccMeasure_eq`), and the integrand
`(s, ω) ↦ ψ(s ∨ 0, F_{s ∨ 0}(ω))` is predictable for every path (`measurable_predSigma_pastIntegrand`); then `k → ∞` by
monotone convergence on both sides.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk GMCTilings HigherDimLQGMetric

variable {d : ℕ} {ν : Measure (Euc d)}

/-- The truncated weights `w_k = 1_{B(0,k)} (f ∧ k)`. -/
noncomputable def truncWeight (f : Euc d → ℝ≥0∞) (k : ℕ) (y : Euc d) : ℝ≥0∞ :=
  (Metric.ball (0 : Euc d) k).indicator (fun y => min (f y) k) y

theorem measurable_truncWeight {f : Euc d → ℝ≥0∞} (hf : Measurable f) (k : ℕ) : Measurable (truncWeight f k) :=
  (hf.min measurable_const).indicator measurableSet_ball

theorem truncWeight_le (f : Euc d → ℝ≥0∞) (k : ℕ) (y : Euc d) :
    truncWeight f k y ≤ (Metric.ball (0 : Euc d) ((k : ℝ) + 1)).indicator (fun _ => (k : ℝ≥0∞)) y := by
  unfold truncWeight
  by_cases h : y ∈ Metric.ball (0 : Euc d) k
  · rw [indicator_of_mem h, indicator_of_mem (Metric.ball_subset_ball (by linarith) h)]
    exact min_le_right _ _
  · rw [indicator_of_notMem h]; exact bot_le

theorem monotone_truncWeight (f : Euc d → ℝ≥0∞) (y : Euc d) : Monotone fun k => truncWeight f k y := by
  intro k k' hkk'
  simp only [truncWeight]
  by_cases h : y ∈ Metric.ball (0 : Euc d) k
  · have h' : y ∈ Metric.ball (0 : Euc d) k' := Metric.ball_subset_ball (by exact_mod_cast hkk') h
    rw [indicator_of_mem h, indicator_of_mem h']
    exact min_le_min le_rfl (by exact_mod_cast hkk')
  · rw [indicator_of_notMem h]; exact bot_le

theorem iSup_truncWeight (f : Euc d → ℝ≥0∞) (y : Euc d) : ⨆ k : ℕ, truncWeight f k y = f y := by
  refine le_antisymm (iSup_le fun k => ?_) ?_
  · unfold truncWeight
    by_cases h : y ∈ Metric.ball (0 : Euc d) k
    · rw [indicator_of_mem h]; exact min_le_left _ _
    · rw [indicator_of_notMem h]; exact bot_le
  · obtain ⟨K, hK⟩ := exists_nat_gt ‖y‖
    have h1 : f y = ⨆ k : ℕ, min (f y) (k : ℝ≥0∞) := by
      calc f y = f y ⊓ ⨆ k : ℕ, (k : ℝ≥0∞) := by rw [ENNReal.iSup_natCast, inf_top_eq]
        _ = ⨆ k : ℕ, f y ⊓ (k : ℝ≥0∞) := inf_iSup_eq _ _
        _ = ⨆ k : ℕ, min (f y) (k : ℝ≥0∞) := rfl
    rw [h1]
    refine iSup_le fun k => le_iSup_of_le (max k K) ?_
    unfold truncWeight
    have hy : y ∈ Metric.ball (0 : Euc d) (max k K : ℕ) := by
      rw [mem_ball_zero_iff]
      exact lt_of_lt_of_le hK (by exact_mod_cast le_max_right k K)
    rw [indicator_of_mem hy]
    exact min_le_min le_rfl (by exact_mod_cast le_max_left k K)

theorem monotone_Ioc_indicator {G : ℕ → ℝ → ℝ≥0∞} (hG : ∀ t, Monotone fun k => G k t) (t : ℝ) :
    Monotone fun k : ℕ => (Ioc (0 : ℝ) k).indicator (G k) t := by
  intro k k' hkk'
  simp only
  by_cases h : t ∈ Ioc (0 : ℝ) k
  · rw [indicator_of_mem h, indicator_of_mem (show t ∈ Ioc (0 : ℝ) k' from ⟨h.1, h.2.trans (by exact_mod_cast hkk')⟩)]
    exact hG t hkk'
  · rw [indicator_of_notMem h]; exact bot_le

theorem iSup_Ioc_indicator {G : ℕ → ℝ → ℝ≥0∞} (hG : ∀ t, Monotone fun k => G k t) (t : ℝ) :
    ⨆ k : ℕ, (Ioc (0 : ℝ) k).indicator (G k) t = (Ioi (0 : ℝ)).indicator (fun t => ⨆ k, G k t) t := by
  by_cases ht : 0 < t
  · rw [indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht)]
    obtain ⟨K, hK⟩ := exists_nat_ge t
    refine le_antisymm (iSup_mono fun k => indicator_le_self _ _ t) (iSup_le fun k => le_iSup_of_le (max k K) ?_)
    rw [indicator_of_mem (show t ∈ Ioc (0 : ℝ) (max k K : ℕ) from
      ⟨ht, hK.trans (by exact_mod_cast le_max_right k K)⟩)]
    exact hG t (le_max_left k K)
  · rw [indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht)]
    refine le_antisymm (iSup_le fun k => ?_) bot_le
    rw [indicator_of_notMem (fun h : t ∈ Ioc (0 : ℝ) k => ht h.1)]

/-- **Lemma L3.8** (blueprint L3; the Revuz identity for functionals of the past), for every `ν ∈ 𝒦_pb`. -/
theorem pastRevuzStatement (hd : 2 ≤ d) (hν : IsKatoPB ν) : PastRevuzStatement ν := by
  have := hν.1
  intro x f ψ hf hψ
  have hΛ := PCAF.ae_clockExists hd (bmMarkovPlus d) (bmOccupation hd) (greenBallFacts hd) hν x
  set Ψ : ℝ × BrownianPath d → ℝ≥0∞ := fun p => ψ ((ENNReal.ofReal p.1).toReal, pcafClock ν p.2 p.1.toNNReal)
    with hΨdef
  have hΨp : Measurable[predSigma d] Ψ := measurable_predSigma_pastIntegrand ν hψ
  have hΨ : Measurable Ψ := hΨp.mono predSigma_le le_rfl
  have hΨpos : ∀ t : ℝ, 0 < t → ∀ ω, Ψ (t, ω) = ψ (t, pcafClock ν ω t.toNNReal) := by
    intro t ht ω
    simp only [hΨdef, ENNReal.toReal_ofReal ht.le]
  -- the identity at level `k`
  have hk : ∀ k : ℕ, ∫⁻ ω, ∫⁻ t, truncWeight f k (ω t.toNNReal) * Ψ (t, ω) ∂PCAF.clockKernel ν k ω ∂(bm x) =
      ∫⁻ t in Ioc (0 : ℝ) k, ∫⁻ y, (∫⁻ ω, Ψ (t, ω) ∂(bridge x y t.toNNReal)) * truncWeight f k y *
        ENNReal.ofReal (heat t x y) ∂ν := by
    intro k
    rw [← lintegral_pastOccMeasure x k (measurable_truncWeight hf k) hΨ,
      ← lintegral_pastHeatMeasure x k (measurable_truncWeight hf k) hΨ]
    exact lintegral_pastOccMeasure_eq_of_pred hd hν x k (measurable_truncWeight hf k)
      (by positivity : (0 : ℝ) < (k : ℝ) + 1) (ENNReal.natCast_ne_top k) (truncWeight_le f k) hΨp
  -- the left side as a supremum
  have hGmono : ∀ (ω : BrownianPath d) (t : ℝ),
      Monotone fun k => truncWeight f k (ω t.toNNReal) * Ψ (t, ω) := fun ω t k k' hkk' =>
    mul_le_mul' (monotone_truncWeight f _ hkk') le_rfl
  have hLk : ∀ k : ℕ, Measurable fun ω : BrownianPath d =>
      ∫⁻ t, truncWeight f k (ω t.toNNReal) * Ψ (t, ω) ∂PCAF.clockKernel ν k ω := fun k =>
    PCAF.measurable_lintegral_kernel_of_finite (fun ω => PCAF.isFiniteMeasure_clockKernelFun k ω)
      (f := fun ω t => truncWeight f k (ω t.toNNReal) * Ψ (t, ω))
      (((measurable_truncWeight hf k).comp measurable_pastEval).mul (hΨ.comp measurable_swap))
  have hLpath : ∀ ω, ClockExists ν ω →
      ∫⁻ s, ψ (s, pcafClock ν ω s.toNNReal) * f (ω s.toNNReal) ∂clockMeasure (pcafClock ν ω) =
        ⨆ k : ℕ, ∫⁻ t, truncWeight f k (ω t.toNNReal) * Ψ (t, ω) ∂PCAF.clockKernel ν k ω := by
    intro ω h
    have hGm : ∀ k : ℕ, Measurable fun t : ℝ => truncWeight f k (ω t.toNNReal) * Ψ (t, ω) := fun k =>
      ((measurable_truncWeight hf k).comp (ω.continuous.comp continuous_real_toNNReal).measurable).mul
        (hΨ.comp (measurable_id.prodMk measurable_const))
    simp_rw [lintegral_clockKernel_eq_indicator _ h]
    rw [← lintegral_iSup (fun k => (hGm k).indicator measurableSet_Ioc)
      (fun k k' hkk' t => monotone_Ioc_indicator (hGmono ω) t hkk')]
    simp_rw [iSup_Ioc_indicator (hGmono ω)]
    rw [lintegral_indicator measurableSet_Ioi]
    conv_lhs => rw [← PCAF.restrict_Ioi_clockMeasure h]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    show _ = _
    rw [← ENNReal.iSup_mul, iSup_truncWeight, hΨpos t ht ω, mul_comm]
  have hL : ∫⁻ ω, ∫⁻ s, ψ (s, pcafClock ν ω s.toNNReal) * f (ω s.toNNReal) ∂clockMeasure (pcafClock ν ω) ∂(bm x) =
      ⨆ k : ℕ, ∫⁻ ω, ∫⁻ t, truncWeight f k (ω t.toNNReal) * Ψ (t, ω) ∂PCAF.clockKernel ν k ω ∂(bm x) := by
    rw [← lintegral_iSup' (fun k => (hLk k).aemeasurable) ?_]
    · exact lintegral_congr_ae (by filter_upwards [hΛ] with ω h; exact hLpath ω h)
    · filter_upwards [hΛ] with ω h
      intro k k' hkk'
      simp only [lintegral_clockKernel_eq_indicator _ h]
      exact lintegral_mono fun t => monotone_Ioc_indicator (hGmono ω) t hkk'
  -- the right side as a supremum
  have hEm : Measurable fun q : ℝ × Euc d => ∫⁻ ω, Ψ (q.1, ω) ∂(bridge x q.2 q.1.toNNReal) :=
    (hΨ.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).lintegral_kernel_prod_right'
      (κ := bridgeKernel x)
  have hΦm : ∀ k : ℕ, Measurable fun t : ℝ => ∫⁻ y, (∫⁻ ω, Ψ (t, ω) ∂(bridge x y t.toNNReal)) *
      truncWeight f k y * ENNReal.ofReal (heat t x y) ∂ν := fun k =>
    ((hEm.mul ((measurable_truncWeight hf k).comp measurable_snd)).mul
      (PCAF.measurable_heat_uncurry x).ennreal_ofReal).lintegral_prod_right'
  have hΦmono : ∀ t : ℝ, Monotone fun k : ℕ => ∫⁻ y, (∫⁻ ω, Ψ (t, ω) ∂(bridge x y t.toNNReal)) *
      truncWeight f k y * ENNReal.ofReal (heat t x y) ∂ν := fun t k k' hkk' =>
    lintegral_mono fun y => mul_le_mul' (mul_le_mul' le_rfl (monotone_truncWeight f y hkk')) le_rfl
  have hR : ⨆ k : ℕ, ∫⁻ t in Ioc (0 : ℝ) k, ∫⁻ y, (∫⁻ ω, Ψ (t, ω) ∂(bridge x y t.toNNReal)) *
      truncWeight f k y * ENNReal.ofReal (heat t x y) ∂ν =
      ∫⁻ s in Ioi (0 : ℝ), ∫⁻ y, (∫⁻ ω, ψ (s, pcafClock ν ω s.toNNReal) ∂(bridge x y s.toNNReal)) * f y *
        ENNReal.ofReal (heat s x y) ∂ν := by
    simp_rw [← lintegral_indicator measurableSet_Ioc]
    rw [← lintegral_iSup (fun k => (hΦm k).indicator measurableSet_Ioc)
      (fun k k' hkk' t => monotone_Ioc_indicator hΦmono t hkk')]
    simp_rw [iSup_Ioc_indicator hΦmono]
    rw [lintegral_indicator measurableSet_Ioi]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    show _ = _
    have hEy : Measurable fun y => ∫⁻ ω, Ψ (t, ω) ∂(bridge x y t.toNNReal) :=
      Measurable.comp (g := fun q : ℝ × Euc d => ∫⁻ ω, Ψ (q.1, ω) ∂(bridge x q.2 q.1.toNNReal))
        (f := fun y : Euc d => (t, y)) hEm (measurable_const.prodMk measurable_id)
    have hHy : Measurable fun y : Euc d => ENNReal.ofReal (heat t x y) :=
      Measurable.comp (g := fun q : ℝ × Euc d => ENNReal.ofReal (heat q.1 x q.2)) (f := fun y : Euc d => (t, y))
        (PCAF.measurable_heat_uncurry x).ennreal_ofReal (measurable_const.prodMk measurable_id)
    rw [← lintegral_iSup (f := fun k y => (∫⁻ ω, Ψ (t, ω) ∂(bridge x y t.toNNReal)) * truncWeight f k y *
        ENNReal.ofReal (heat t x y)) (fun k => (hEy.mul (measurable_truncWeight hf k)).mul hHy)
      (fun k k' hkk' y => mul_le_mul' (mul_le_mul' le_rfl (monotone_truncWeight f y hkk')) le_rfl)]
    refine lintegral_congr fun y => ?_
    rw [← ENNReal.iSup_mul, ← ENNReal.mul_iSup, iSup_truncWeight]
    congr 2
    exact lintegral_congr fun ω => hΨpos t ht ω
  rw [hL, ← hR]
  exact iSup_congr hk

/-- **SPEC1's named input `PastRevuzInput d` holds** (Lemma L3.8 for every admissible measure, every `d ≥ 2`). -/
theorem pastRevuzInput (hd : 2 ≤ d) : PastRevuzInput d := fun _ hν => pastRevuzStatement hd hν.1

/-- **SPEC2's named input `SpecKernelStatement d` holds** (Lemma 5.16 and Corollary L3.9(b) for every measure satisfying
Hypothesis L2A.1). -/
theorem specKernelStatement_all (hd : 2 ≤ d) : SpecKernelStatement d :=
  specKernelStatement_of hd (pastRevuzInput hd)

/-- **The prototype `theoremB_kernel`** (LBM-B (Biv), (Bv); Lemma 5.16, Corollary L3.9 (b), Proposition 2.5 for `h̄`), its
conclusion verbatim, for every normalized LGF, with no input. -/
theorem theoremB_kernel_all {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → DistRd d} {γ : ℝ} (hγ : Subcritical d γ) {β : ℝ} (hβ : β < GMCTilings.coupling d γ)
    (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P,
      ((∀ x, AEMeasurable (GMCTilings.lbmPath (specGMC d γ β (h ω))) (bm x)) ∧
        HasHeatKernel (lbmLawFrom (specGMC d γ β (h ω))) (specGMC d γ β (h ω))) ∧
      (∀ (x : Euc d) (ψ : ℝ → ℝ≥0∞) (f : Euc d → ℝ≥0∞), Measurable ψ → Measurable f →
        Measurable (Function.uncurry (psiKernel (specGMC d γ β (h ω)) ψ)) ∧
        ∫⁻ t in Set.Ioi (0 : ℝ), ψ t * lbmSemigroup (specGMC d γ β (h ω)) t.toNNReal f x =
          ∫⁻ y, f y * psiKernel (specGMC d γ β (h ω)) ψ x y ∂(specGMC d γ β (h ω))) ∧
      ∀ p : ℝ × Euc d × Euc d → ℝ≥0, Measurable p →
        (∀ t : ℝ≥0, 0 < t → ∀ x, (lbmLawFrom (specGMC d γ β (h ω)) x).map (fun q => q.path t) =
          (specGMC d γ β (h ω)).withDensity fun y => (p ((t : ℝ), x, y) : ℝ≥0∞)) →
        ∀ x, ∀ᵐ y ∂(specGMC d γ β (h ω)), ∀ χ : ℝ, 0 ≤ χ →
          ∫⁻ t in Set.Ioi (0 : ℝ), psiChi χ t * (p (t, x, y) : ℝ≥0∞) = specMoment (specGMC d γ β (h ω)) χ x y :=
  theoremB_kernel_of' hγ (pastRevuzInput hγ.two_le) hβ hh

end LBMHigherDim
