import OddDimQuantumCones.WiBasic
import OddDimQuantumCones.WiFubini

/-!
# Averages of increments, and atoms with a density, are Wiener integrals

`isWienerIntegral_incr`: a weighted average `∫ k(v) (B_{x(v)} − B_{y(v)}) dν(v)` of increments is the Wiener integral of the
same average of the step functions. `isWienerIntegral_atoms_density` is the case of finitely many atoms and a density.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace OddDimQuantumCones.Wi

variable {Ω : Type*} [MeasurableSpace Ω] {B : Ω → C(ℝ, ℝ)} {P : Measure Ω}

lemma continuous_stepL : Continuous stepL := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : ∀ x, ‖stepL x - stepL y‖ = Real.sqrt |x - y| := fun x => by
    rw [← norm_stepL_sub_sq, Real.sqrt_sq (norm_nonneg _)]
  simp only [h1]
  have : Continuous fun x : ℝ => Real.sqrt |x - y| := by fun_prop
  simpa using this.tendsto y

lemma norm_stepL_sub_le (x y : ℝ) : ‖stepL x - stepL y‖ ≤ 1 + |x - y| := by
  have h := norm_stepL_sub_sq x y
  nlinarith [sq_nonneg (‖stepL x - stepL y‖ - 1), norm_nonneg (stepL x - stepL y), abs_nonneg (x - y)]

/-- **Weighted averages of increments are Wiener integrals.** -/
theorem isWienerIntegral_incr (hB : LBMHigherDim.Copy.IsBMPath B P) {T : Type*} [MeasurableSpace T] {ν : Measure T}
    [SFinite ν] {k x y : T → ℝ} (hk : Measurable k) (hx : Measurable x) (hy : Measurable y)
    (hi : Integrable (fun v => k v * (1 + |x v - y v|)) ν) :
    IsWienerIntegral B (fun s => ∫ v, k v * (stepFn (x v) s - stepFn (y v) s) ∂ν)
      (fun ω => ∫ v, k v * (B ω (x v) - B ω (y v)) ∂ν) P := by
  have hB' := toGMC hB
  have hP := hB'.isProbabilityMeasure
  have hS : ∀ v, MemLp (fun s => k v * (stepFn (x v) s - stepFn (y v) s)) 2 volume := fun v =>
    ((memLp_stepFn (x v)).sub (memLp_stepFn (y v))).const_mul (k v)
  have hW : ∀ v, MemLp (fun ω => k v * (B ω (x v) - B ω (y v))) 2 P := fun v =>
    ((hB'.memLp_eval (x v)).sub (hB'.memLp_eval (y v))).const_mul (k v)
  have eS : (fun v => (hS v).toLp) = fun v => k v • (stepL (x v) - stepL (y v)) := by
    funext v
    unfold stepL
    rw [← MemLp.toLp_sub, ← MemLp.toLp_const_smul]
    rfl
  have eW : (fun v => (hW v).toLp) = fun v => wienerL2 hB' (hS v).toLp := by
    funext v
    rw [congrFun eS v, map_smul, map_sub, wienerL2_stepL, wienerL2_stepL]
    unfold bmL
    rw [← MemLp.toLp_sub, ← MemLp.toLp_const_smul]
    rfl
  have iS : Integrable (fun v => (hS v).toLp) ν := by
    rw [eS]
    refine hi.mono (hk.aestronglyMeasurable.smul ((continuous_stepL.comp_aestronglyMeasurable
      hx.aestronglyMeasurable).sub (continuous_stepL.comp_aestronglyMeasurable hy.aestronglyMeasurable)))
      (ae_of_all _ fun v => ?_)
    rw [norm_smul, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 + |x v - y v|)]
    exact mul_le_mul_of_nonneg_left (norm_stepL_sub_le _ _) (norm_nonneg _)
  have iW : Integrable (fun v => (hW v).toLp) ν := by
    rw [eW]
    exact (wienerL2 hB').toContinuousLinearMap.integrable_comp iS
  have mS : Measurable (Function.uncurry fun v s => k v * (stepFn (x v) s - stepFn (y v) s)) :=
    (hk.comp measurable_fst).mul
      ((measurable_stepFn_uncurry.comp ((hx.comp measurable_fst).prodMk measurable_snd)).sub
        (measurable_stepFn_uncurry.comp ((hy.comp measurable_fst).prodMk measurable_snd)))
  have hev : Measurable fun p : C(ℝ, ℝ) × ℝ => p.1 p.2 := continuous_eval.measurable
  have mW : Measurable (Function.uncurry fun v ω => k v * (B ω (x v) - B ω (y v))) :=
    (hk.comp measurable_fst).mul
      ((hev.comp ((hB.measurable.comp measurable_snd).prodMk (hx.comp measurable_fst))).sub
        (hev.comp ((hB.measurable.comp measurable_snd).prodMk (hy.comp measurable_fst))))
  have aS := coeFn_integral_toLp mS hS iS
  have aW := coeFn_integral_toLp mW hW iW
  have hF : MemLp (fun s => ∫ v, k v * (stepFn (x v) s - stepFn (y v) s) ∂ν) 2 volume := (Lp.memLp _).ae_eq aS
  refine (isWienerIntegral_iff hB' hF).2 ?_
  have e1 : hF.toLp = ∫ v, (hS v).toLp ∂ν := by
    rw [← Lp.toLp_coeFn (∫ v, (hS v).toLp ∂ν) (Lp.memLp _)]
    exact MemLp.toLp_congr _ _ aS.symm
  have e2 : wienerL2 hB' hF.toLp = ∫ v, (hW v).toLp ∂ν := by
    rw [e1, eW]
    exact ((wienerL2 hB').toContinuousLinearMap.integral_comp_comm iS).symm
  rw [e2]
  exact aW.symm

/-- The case of a density: `∫ k(v) B_v dv`. -/
theorem isWienerIntegral_density (hB : LBMHigherDim.Copy.IsBMPath B P) {ν : Measure ℝ} [SFinite ν] {k : ℝ → ℝ}
    (hk : Measurable k) (hi : Integrable (fun v => k v * (1 + |v|)) ν) :
    IsWienerIntegral B (fun s => ∫ v, k v * stepFn v s ∂ν) (fun ω => ∫ v, k v * B ω v ∂ν) P := by
  refine (isWienerIntegral_incr hB (ν := ν) hk measurable_id measurable_const (y := fun _ => 0)
    (by simpa using hi)).congr (ae_of_all _ fun s => by simp [stepFn_zero]) ?_
  filter_upwards [hB.zero] with ω hω
  simp [hω]

lemma stepFn_eq (x s : ℝ) : stepFn x s = (Ici s).indicator (fun _ => (1 : ℝ)) x - (Iic (0 : ℝ)).indicator (fun _ => 1) s := by
  simp only [stepFn, indicator_apply, mem_Ioc, mem_Ici, mem_Iic]
  split_ifs <;> first | (exfalso; grind) | norm_num

/-- **Atoms and a density** of total mass `0`: `∑ aᵢ B_{xᵢ} + ∫ k(v) B_v dv` is the Wiener integral of the tail
function `s ↦ ∑ aᵢ 1_{xᵢ > s} + ∫_{v > s} k(v) dv`. -/
theorem isWienerIntegral_atoms_density (hB : LBMHigherDim.Copy.IsBMPath B P) {n : ℕ} (a x : Fin n → ℝ) {k : ℝ → ℝ}
    (hk : Measurable k) (hi : Integrable fun v => k v * (1 + |v|)) (h0 : ∑ i, a i + ∫ v, k v = 0) :
    IsWienerIntegral B (fun s => ∑ i, a i * (Ioi s).indicator (fun _ => 1) (x i) + ∫ v in Ioi s, k v)
      (fun ω => ∑ i, a i * B ω (x i) + ∫ v, k v * B ω v) P := by
  have hk1 : Integrable k := by
    refine hi.mono hk.aestronglyMeasurable (ae_of_all _ fun v => ?_)
    rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 + |v|)]
    nlinarith [norm_nonneg (k v), abs_nonneg v]
  refine ((isWienerIntegral_sum hB Finset.univ (fun i _ => (isWienerIntegral_stepFn hB (x i)).const_mul (a i))).add
    (isWienerIntegral_density hB hk hi)).congr ?_ (ae_eq_refl _)
  have hne : ∀ᵐ s : ℝ, ∀ i, s ≠ x i := ae_all_iff.2 fun i => Measure.ae_ne volume (x i)
  filter_upwards [hne] with s hs
  have e1 : ∫ v, k v * stepFn v s = (∫ v in Ioi s, k v) - (Iic (0 : ℝ)).indicator (fun _ => 1) s * ∫ v, k v := by
    rw [← integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ici, ← integral_const_mul,
      ← integral_sub (hk1.indicator measurableSet_Ici) (hk1.const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only [stepFn_eq]
    by_cases hv : v ∈ Ici s <;> simp [hv] <;> ring
  have e2 : ∑ i, a i * stepFn (x i) s = ∑ i, a i * (Ioi s).indicator (fun _ => 1) (x i) -
      (Iic (0 : ℝ)).indicator (fun _ => 1) s * ∑ i, a i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (Ici s).indicator (fun _ => (1 : ℝ)) (x i) = (Ioi s).indicator (fun _ => 1) (x i) := by
      simp only [indicator_apply, mem_Ici, mem_Ioi]
      exact if_congr ⟨fun h => lt_of_le_of_ne h (hs i), le_of_lt⟩ rfl rfl
    rw [stepFn_eq, this]; ring
  rw [e1, e2]
  linear_combination (-(Iic (0 : ℝ)).indicator (fun _ => 1) s) * h0

end OddDimQuantumCones.Wi
