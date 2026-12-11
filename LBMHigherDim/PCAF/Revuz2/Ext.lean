import LBMHigherDim.PCAF.Revuz2.Base

/-!
# Lemma L2.12, Step 2: from bounded continuous functionals to all path functionals (finite expectations)

For `ν ∈ 𝒦_pb` with `E_x F^ν_t < ∞` for all `t`: `pathOccMeasure ν x n = pathHeatMeasure ν x n`
(`pathOccMeasure_eq_pathHeatMeasure`), hence the Revuz identity for every Borel `h ≥ 0` on `ℝ × C(ℝ≥0, ℝ^d)`
(`lintegral_clock_pathFunctional_of_fin`). On a rectangle `(l,u] × S` the two finite measures `S ↦ M((l,u] × S)` agree on
bounded continuous functions (Step 1, `lintegral_clock_shift_eq_bmMean`, and the Revuz formula), hence are equal (Mathlib
`ext_of_forall_lintegral_eq_of_IsFiniteMeasure`, the path space being metrizable); then the π–λ theorem on rectangles.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim.PCAF

open BouRabeeGwynne ParameterizedWalk GMCTilings

variable {d : ℕ} {ν : Measure (Euc d)}

/-- The rectangles `(l,u] × S`, `S` Borel in the path space. -/
def pathRectSets (d : ℕ) : Set (Set (ℝ × BrownianPath d)) :=
  image2 (· ×ˢ ·) {S : Set ℝ | ∃ l u, l < u ∧ Ioc l u = S} {S : Set (BrownianPath d) | MeasurableSet S}

theorem generateFrom_pathRectSets :
    (inferInstance : MeasurableSpace (ℝ × BrownianPath d)) = MeasurableSpace.generateFrom (pathRectSets d) := by
  have hI : MeasurableSpace.generateFrom {S : Set ℝ | ∃ l u, l < u ∧ Ioc l u = S} =
      (inferInstance : MeasurableSpace ℝ) := by rw [BorelSpace.measurable_eq (α := ℝ), borel_eq_generateFrom_Ioc]
  have hsI : IsCountablySpanning {S : Set ℝ | ∃ l u, l < u ∧ Ioc l u = S} := by
    refine ⟨fun n => Ioc (-(n + 1 : ℝ)) (n + 1), fun n => ⟨_, _, by linarith, rfl⟩, ?_⟩
    refine eq_univ_of_forall fun t => mem_iUnion.mpr ?_
    obtain ⟨n, hn⟩ := exists_nat_ge |t|
    exact ⟨n, by constructor <;> linarith [neg_abs_le t, le_abs_self t]⟩
  exact (generateFrom_eq_prod hI MeasurableSpace.generateFrom_measurableSet hsI
    isCountablySpanning_measurableSet).symm

theorem isPiSystem_pathRectSets : IsPiSystem (pathRectSets d) := by
  refine IsPiSystem.prod ?_ MeasurableSpace.isPiSystem_measurableSet
  have := isPiSystem_Ioc (id : ℝ → ℝ) (id : ℝ → ℝ)
  simpa using this

theorem indicator_Ioc_mul_indicator_Ioc (a b l u t : ℝ) :
    (Ioc a b).indicator (1 : ℝ → ℝ≥0∞) t * (Ioc l u).indicator 1 t = (Ioc (max a l) (min b u)).indicator 1 t := by
  have e : Ioc (max a l) (min b u) = Ioc a b ∩ Ioc l u := by
    ext s; simp only [mem_Ioc, max_lt_iff, le_min_iff, mem_inter_iff]; tauto
  rw [e]
  by_cases h1 : t ∈ Ioc a b <;> by_cases h2 : t ∈ Ioc l u <;> simp [Set.indicator, h1, h2]

/-- **Agreement on `(l,u] × ψ`**, `ψ` bounded continuous. -/
theorem lintegral_pathOccMeasure_rect (hd : 2 ≤ d) (hν : IsKatoPB ν) (x : Euc d)
    (hfin : ∀ t : ℝ≥0, ∫⁻ ω, pcafClock ν ω t ∂(bm x) ≠ ⊤) (n : ℕ) (l u : ℝ) (ψ : BoundedContinuousFunction (BrownianPath d) ℝ≥0) :
    haveI := hν.1
    ∫⁻ p, (Ioc l u).indicator 1 p.1 * (ψ p.2 : ℝ≥0∞) ∂pathOccMeasure ν x n =
      ∫⁻ p, (Ioc l u).indicator 1 p.1 * (ψ p.2 : ℝ≥0∞) ∂pathHeatMeasure ν x n := by
  have := hν.1
  have hΛ := ae_clockExists hd (bmMarkovPlus d) (bmOccupation hd) (greenBallFacts hd) hν x
  set ψ' : BrownianPath d → ℝ≥0∞ := fun ω => (ψ ω : ℝ≥0∞) with hψ'
  have hψc : Continuous ψ' := ENNReal.continuous_coe.comp ψ.continuous
  have hψC : ∀ ω, ψ' ω ≤ (nndist 0 ψ : ℝ≥0∞) := fun ω => ENNReal.coe_le_coe.mpr (ψ.apply_le_nndist_zero ω)
  have hm : Measurable fun p : ℝ × BrownianPath d => (Ioc l u).indicator 1 p.1 * ψ' p.2 :=
    ((measurable_one.indicator measurableSet_Ioc).comp measurable_fst).mul (hψc.measurable.comp measurable_snd)
  have hηne : ∀ t, (Ioc l u).indicator (1 : ℝ → ℝ≥0∞) t ≠ ⊤ := fun t =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (indicator_one_le_one _ _)
  set l' : ℝ := max 0 l with hl'
  set u' : ℝ := min (n : ℝ) u with hu'
  set G : ℝ → ℝ≥0∞ := fun t => ∫⁻ y, bmMean ψ' y * ENNReal.ofReal (heat t x y) ∂ν with hG
  have hL : ∀ᵐ ω ∂(bm x), ∫⁻ t, (Ioc l u).indicator 1 t * ψ' (shiftPath t.toNNReal ω) ∂clockKernel ν n ω =
      ∫⁻ t, (Ioc l' u').indicator 1 t * ψ' (shiftPath t.toNNReal ω) ∂clockMeasure (pcafClock ν ω) := by
    filter_upwards [hΛ] with ω hω
    rw [lintegral_clockKernel n hω, ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun t => ?_
    rw [← indicator_Ioc_mul_indicator_Ioc 0 n l u t]
    by_cases ht : t ∈ Ioc (0 : ℝ) n
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, Pi.one_apply, one_mul]
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, zero_mul, zero_mul]
  have hR : ∫⁻ t in Ioc (0 : ℝ) n, ∫⁻ y, (∫⁻ ω, (Ioc l u).indicator 1 t * ψ' ω ∂(bm y)) *
      ENNReal.ofReal (heat t x y) ∂ν = ∫⁻ t, (Ioc l' u').indicator 1 t * G t := by
    rw [← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun t => ?_
    have e1 : ∫⁻ y, (∫⁻ ω, (Ioc l u).indicator 1 t * ψ' ω ∂(bm y)) * ENNReal.ofReal (heat t x y) ∂ν =
        (Ioc l u).indicator 1 t * G t := by
      simp_rw [lintegral_const_mul' _ _ (hηne t), mul_assoc]
      exact lintegral_const_mul' _ _ (hηne t)
    rw [← indicator_Ioc_mul_indicator_Ioc 0 n l u t]
    by_cases ht : t ∈ Ioc (0 : ℝ) n
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, e1, Pi.one_apply, one_mul]
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, zero_mul, zero_mul]
  have hRev := (kato_isStrictPCAF hd hν).2.1 x ((Ioc l' u').indicator 1) (bmMean ψ')
    (measurable_one.indicator measurableSet_Ioc) (measurable_bmMean hψc.measurable)
  have hI : ∫⁻ t in Ioi (0 : ℝ), (Ioc l' u').indicator 1 t * G t = ∫⁻ t, (Ioc l' u').indicator 1 t * G t := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun t => ?_
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem ht]
    · have : t ∉ Ioc l' u' := fun h => ht (lt_of_le_of_lt (le_max_left 0 l) h.1)
      rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem this, zero_mul]
  calc ∫⁻ p, (Ioc l u).indicator 1 p.1 * ψ' p.2 ∂pathOccMeasure ν x n
      = ∫⁻ ω, ∫⁻ t, (Ioc l u).indicator 1 t * ψ' (shiftPath t.toNNReal ω) ∂clockKernel ν n ω ∂(bm x) :=
        lintegral_pathOccMeasure x n hm
    _ = ∫⁻ ω, ∫⁻ t, (Ioc l' u').indicator 1 t * ψ' (shiftPath t.toNNReal ω)
          ∂clockMeasure (pcafClock ν ω) ∂(bm x) := lintegral_congr_ae hL
    _ = ∫⁻ ω, ∫⁻ t, (Ioc l' u').indicator 1 t * bmMean ψ' (ω t.toNNReal) ∂clockMeasure (pcafClock ν ω) ∂(bm x) :=
        lintegral_clock_shift_eq_bmMean hd hν x hfin (min_le_left _ _) hψc ENNReal.coe_ne_top hψC
    _ = ∫⁻ t in Ioi (0 : ℝ), (Ioc l' u').indicator 1 t * G t := hRev
    _ = ∫⁻ t, (Ioc l' u').indicator 1 t * G t := hI
    _ = ∫⁻ t in Ioc (0 : ℝ) n, ∫⁻ y, (∫⁻ ω, (Ioc l u).indicator 1 t * ψ' ω ∂(bm y)) *
          ENNReal.ofReal (heat t x y) ∂ν := hR.symm
    _ = ∫⁻ p, (Ioc l u).indicator 1 p.1 * ψ' p.2 ∂pathHeatMeasure ν x n := (lintegral_pathHeatMeasure x n hm).symm

/-- **Agreement on rectangles** `(l,u] × S`, `S` Borel. -/
theorem pathOccMeasure_rect_eq (hd : 2 ≤ d) (hν : IsKatoPB ν) (x : Euc d)
    (hfin : ∀ t : ℝ≥0, ∫⁻ ω, pcafClock ν ω t ∂(bm x) ≠ ⊤) (n : ℕ) (l u : ℝ) {S : Set (BrownianPath d)}
    (hS : MeasurableSet S) :
    haveI := hν.1
    pathOccMeasure ν x n (Ioc l u ×ˢ S) = pathHeatMeasure ν x n (Ioc l u ×ˢ S) := by
  have := hν.1
  have hR : MeasurableSet (Ioc l u ×ˢ (univ : Set (BrownianPath d))) := measurableSet_Ioc.prod MeasurableSet.univ
  set μ₁ := ((pathOccMeasure ν x n).restrict (Ioc l u ×ˢ univ)).map Prod.snd with hμ₁
  set μ₂ := ((pathHeatMeasure ν x n).restrict (Ioc l u ×ˢ univ)).map Prod.snd with hμ₂
  have hfin1 : IsFiniteMeasure μ₁ := by
    constructor
    rw [hμ₁, Measure.map_apply measurable_snd MeasurableSet.univ,
      Measure.restrict_apply (measurable_snd MeasurableSet.univ)]
    exact lt_of_le_of_lt (measure_mono (subset_univ _))
      ((pathOccMeasure_univ_le x n).trans_lt (lt_top_iff_ne_top.mpr (hfin n)))
  have hint : ∀ (ρ : Measure (ℝ × BrownianPath d)) (ψ : BoundedContinuousFunction (BrownianPath d) ℝ≥0),
      ∫⁻ ω, (ψ ω : ℝ≥0∞) ∂((ρ.restrict (Ioc l u ×ˢ univ)).map Prod.snd) =
        ∫⁻ p, (Ioc l u).indicator 1 p.1 * (ψ p.2 : ℝ≥0∞) ∂ρ := by
    intro ρ ψ
    have hψm : Measurable fun ω : BrownianPath d => (ψ ω : ℝ≥0∞) :=
      (ENNReal.continuous_coe.comp ψ.continuous).measurable
    rw [lintegral_map hψm measurable_snd, ← lintegral_indicator hR]
    refine lintegral_congr fun p => ?_
    by_cases hp : p.1 ∈ Ioc l u
    · rw [Set.indicator_of_mem (show p ∈ Ioc l u ×ˢ (univ : Set (BrownianPath d)) from ⟨hp, mem_univ _⟩),
        Set.indicator_of_mem hp, Pi.one_apply, one_mul]
    · rw [Set.indicator_of_notMem (show p ∉ Ioc l u ×ˢ (univ : Set (BrownianPath d)) from fun h => hp h.1),
        Set.indicator_of_notMem hp, zero_mul]
  have heq : μ₁ = μ₂ := ext_of_forall_lintegral_eq_of_IsFiniteMeasure fun ψ => by
    rw [hμ₁, hμ₂, hint, hint]; exact lintegral_pathOccMeasure_rect hd hν x hfin n l u ψ
  have hset : ∀ ρ : Measure (ℝ × BrownianPath d),
      ((ρ.restrict (Ioc l u ×ˢ univ)).map Prod.snd) S = ρ (Ioc l u ×ˢ S) := by
    intro ρ
    rw [Measure.map_apply measurable_snd hS, Measure.restrict_apply (measurable_snd hS)]
    congr 1; ext p; simp [and_comm]
  calc pathOccMeasure ν x n (Ioc l u ×ˢ S) = μ₁ S := (hset _).symm
    _ = μ₂ S := by rw [heq]
    _ = _ := hset _

/-- **The two path measures agree** when `E_x F_t < ∞` for all `t`. -/
theorem pathOccMeasure_eq_pathHeatMeasure (hd : 2 ≤ d) (hν : IsKatoPB ν) (x : Euc d)
    (hfin : ∀ t : ℝ≥0, ∫⁻ ω, pcafClock ν ω t ∂(bm x) ≠ ⊤) (n : ℕ) :
    haveI := hν.1
    pathOccMeasure ν x n = pathHeatMeasure ν x n := by
  have := hν.1
  refine Measure.ext_of_generateFrom_of_iUnion (pathRectSets d)
    (fun i : ℕ => Ioc (-((i : ℝ) + 1)) ((i : ℝ) + 1) ×ˢ (univ : Set (BrownianPath d)))
    generateFrom_pathRectSets isPiSystem_pathRectSets ?_ ?_ ?_ ?_
  · refine eq_univ_of_forall fun p => mem_iUnion.mpr ?_
    obtain ⟨i, hi⟩ := exists_nat_ge |p.1|
    exact ⟨i, ⟨⟨by linarith [neg_abs_le p.1], by linarith [le_abs_self p.1]⟩, mem_univ _⟩⟩
  · exact fun i => ⟨_, ⟨_, _, by linarith, rfl⟩, univ, (MeasurableSet.univ : MeasurableSet (univ : Set (BrownianPath d))), rfl⟩
  · exact fun i => ne_top_of_le_ne_top (hfin n) ((measure_mono (subset_univ _)).trans (pathOccMeasure_univ_le x n))
  · rintro s ⟨I, ⟨l, u, -, rfl⟩, S, hS, rfl⟩
    exact pathOccMeasure_rect_eq hd hν x hfin n l u hS

theorem measurable_lintegral_bm_heat (x : Euc d) {h : ℝ × BrownianPath d → ℝ≥0∞} (hh : Measurable h) :
    Measurable fun p : ℝ × Euc d => (∫⁻ ω, h (p.1, ω) ∂(bm p.2)) * ENNReal.ofReal (heat p.1 x p.2) := by
  have h1 : Measurable fun p : ℝ × Euc d => ∫⁻ q, h q ∂startKernel d p := hh.lintegral_kernel
  have e : (fun p : ℝ × Euc d => ∫⁻ q, h q ∂startKernel d p) = fun p => ∫⁻ ω, h (p.1, ω) ∂(bm p.2) :=
    funext fun p => lintegral_startKernel p hh
  rw [e] at h1
  exact h1.mul (measurable_heat_uncurry x).ennreal_ofReal

/-- **Lemma L2.12 for `ν` with finite expectations**: for every Borel `h ≥ 0` on `ℝ × C(ℝ≥0, ℝ^d)`,
`E_x ∫ h(t, θ_t ω) dF_t = ∫_0^∞ ∫ p_t(x,y) E_y[h(t, ·)] ν(dy) dt`. -/
theorem lintegral_clock_pathFunctional_of_fin (hd : 2 ≤ d) (hν : IsKatoPB ν) (x : Euc d)
    (hfin : ∀ t : ℝ≥0, ∫⁻ ω, pcafClock ν ω t ∂(bm x) ≠ ⊤) {h : ℝ × BrownianPath d → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ ω, ∫⁻ t, h (t, shiftPath t.toNNReal ω) ∂clockMeasure (pcafClock ν ω) ∂(bm x) =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y, (∫⁻ ω', h (t, ω') ∂(bm y)) * ENNReal.ofReal (heat t x y) ∂ν := by
  have := hν.1
  have hΛ := ae_clockExists hd (bmMarkovPlus d) (bmOccupation hd) (greenBallFacts hd) hν x
  set Φ : ℕ → BrownianPath d → ℝ≥0∞ := fun n ω => ∫⁻ t, h (t, shiftPath t.toNNReal ω) ∂clockKernel ν n ω with hΦ
  have hΦm : ∀ n, Measurable (Φ n) := fun n => by
    refine measurable_lintegral_kernel_of_finite (fun ω => isFiniteMeasure_clockKernelFun n ω) ?_
    exact hh.comp (measurable_snd.prodMk measurable_shiftPath_uncurry)
  have hΦmono : Monotone Φ := by
    intro m n hmn ω
    simp only [hΦ, clockKernel_apply]
    unfold clockKernelFun
    split_ifs
    · exact lintegral_mono_set (Ioc_subset_Ioc_right (by exact_mod_cast hmn))
    · exact le_rfl
  have hA : ∀ᵐ ω ∂(bm x), ∫⁻ t, h (t, shiftPath t.toNNReal ω) ∂clockMeasure (pcafClock ν ω) = ⨆ n, Φ n ω := by
    filter_upwards [hΛ] with ω hω
    simp only [hΦ, lintegral_clockKernel _ hω]
    have hFm : Measurable fun t : ℝ => h (t, shiftPath t.toNNReal ω) := hh.comp (measurable_pathOccMap ω)
    rw [iSup_setLIntegral_Ioc (clockMeasure (pcafClock ν ω)) hFm, ← lintegral_add_compl _ measurableSet_Ioi,
      compl_Ioi, setLIntegral_measure_zero _ _ (clockMeasure_Iic_zero hω), add_zero]
  rw [lintegral_congr_ae hA, lintegral_iSup hΦm hΦmono]
  have hC : ∀ n, ∫⁻ ω, Φ n ω ∂(bm x) =
      ∫⁻ t in Ioc (0 : ℝ) n, ∫⁻ y, (∫⁻ ω', h (t, ω') ∂(bm y)) * ENNReal.ofReal (heat t x y) ∂ν := by
    intro n
    rw [← lintegral_pathOccMeasure x n hh, pathOccMeasure_eq_pathHeatMeasure hd hν x hfin n,
      lintegral_pathHeatMeasure x n hh]
  simp_rw [hC]
  exact iSup_setLIntegral_Ioc _ (measurable_lintegral_bm_heat x hh).lintegral_prod_right'

end LBMHigherDim.PCAF
