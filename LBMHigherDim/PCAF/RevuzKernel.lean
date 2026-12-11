import LBMHigherDim.PCAF.RevuzMain

/-!
# The clock measure as a measurable kernel (blueprint L2, Theorem L2.10(d), measure-theoretic extension)

`clockKernel ν n ω = 1_Λ(ω) dF^ν(ω)|_{(0,n]}`: a kernel of finite measures. Measurability via the π-system of intervals
`(l,u]` (Mathlib `Measurable.measure_of_isPiSystem`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim.PCAF

open BouRabeeGwynne ParameterizedWalk GMCTilings

variable {d : ℕ} {ν : Measure (Euc d)}

open Classical in
/-- `1_Λ(ω) dF^ν(ω)|_{(0,n]}` as a function of the path. -/
noncomputable def clockKernelFun (ν : Measure (Euc d)) (n : ℕ) (ω : BrownianPath d) : Measure ℝ :=
  if ClockExists ν ω then (clockMeasure (pcafClock ν ω)).restrict (Ioc 0 n) else 0

theorem clockKernelFun_Ioc [IsLocallyFiniteMeasure ν] (n : ℕ) (ω : BrownianPath d) (l u : ℝ) :
    clockKernelFun ν n ω (Ioc l u) = {ω | ClockExists ν ω}.indicator (fun ω =>
      ENNReal.ofReal (pathReal (pcafClock ν ω) (min u n) - pathReal (pcafClock ν ω) (max l 0))) ω := by
  unfold clockKernelFun
  by_cases hω : ClockExists ν ω
  · rw [if_pos hω, Set.indicator_of_mem (show ω ∈ {ω | ClockExists ν ω} from hω),
      Measure.restrict_apply measurableSet_Ioc, Ioc_inter_Ioc]
    rw [clockMeasure_Ioc (monotone_pcafClock ω) (ClockExists.continuous_pcafClock hω)
      (ClockExists.pcafClock_ne_top hω)]
  · rw [if_neg hω, Set.indicator_of_notMem (show ω ∉ {ω | ClockExists ν ω} from hω)]; rfl

theorem clockKernelFun_univ [IsLocallyFiniteMeasure ν] (n : ℕ) (ω : BrownianPath d) :
    clockKernelFun ν n ω univ = {ω | ClockExists ν ω}.indicator (fun ω =>
      ENNReal.ofReal (pathReal (pcafClock ν ω) n - pathReal (pcafClock ν ω) 0)) ω := by
  unfold clockKernelFun
  by_cases hω : ClockExists ν ω
  · rw [if_pos hω, Set.indicator_of_mem (show ω ∈ {ω | ClockExists ν ω} from hω),
      Measure.restrict_apply MeasurableSet.univ, univ_inter,
      clockMeasure_Ioc (monotone_pcafClock ω) (ClockExists.continuous_pcafClock hω) (ClockExists.pcafClock_ne_top hω)]
  · rw [if_neg hω, Set.indicator_of_notMem (show ω ∉ {ω | ClockExists ν ω} from hω)]; rfl

theorem isFiniteMeasure_clockKernelFun [IsLocallyFiniteMeasure ν] (n : ℕ) (ω : BrownianPath d) :
    IsFiniteMeasure (clockKernelFun ν n ω) :=
  ⟨by rw [clockKernelFun_univ]; by_cases h : ω ∈ {ω | ClockExists ν ω}
      · rw [Set.indicator_of_mem h]; exact ENNReal.ofReal_lt_top
      · rw [Set.indicator_of_notMem h]; exact ENNReal.zero_lt_top⟩

theorem measurable_pathReal_pcafClock [IsLocallyFiniteMeasure ν] (t : ℝ) :
    Measurable fun ω : BrownianPath d => pathReal (pcafClock ν ω) t :=
  (measurable_pcafClock t.toNNReal).ennreal_toReal

theorem measurable_clockKernelFun [IsLocallyFiniteMeasure ν] (n : ℕ) :
    Measurable (clockKernelFun (d := d) ν n) := by
  have hfin := isFiniteMeasure_clockKernelFun (ν := ν) n
  have hΛ : MeasurableSet {ω : BrownianPath d | ClockExists ν ω} := measurableSet_clockExists
  refine @Measurable.measure_of_isPiSystem _ _ _ _ _ hfin {S : Set ℝ | ∃ l u, l < u ∧ Ioc l u = S}
    (borel_eq_generateFrom_Ioc ℝ) ?_ ?_ ?_
  · have := isPiSystem_Ioc (id : ℝ → ℝ) (id : ℝ → ℝ)
    simpa using this
  · rintro S ⟨l, u, -, rfl⟩
    simp_rw [clockKernelFun_Ioc]
    exact Measurable.indicator (((measurable_pathReal_pcafClock _).sub (measurable_pathReal_pcafClock _)).ennreal_ofReal) hΛ
  · simp_rw [clockKernelFun_univ]
    exact Measurable.indicator (((measurable_pathReal_pcafClock _).sub (measurable_pathReal_pcafClock _)).ennreal_ofReal) hΛ

/-- The kernel `ω ↦ 1_Λ(ω) dF^ν(ω)|_{(0,n]}`. -/
noncomputable def clockKernel (ν : Measure (Euc d)) [IsLocallyFiniteMeasure ν] (n : ℕ) :
    Kernel (BrownianPath d) ℝ :=
  ⟨clockKernelFun ν n, measurable_clockKernelFun n⟩

theorem clockKernel_apply [IsLocallyFiniteMeasure ν] (n : ℕ) (ω : BrownianPath d) :
    clockKernel ν n ω = clockKernelFun ν n ω := rfl

/-- Measurability of `ω ↦ ∫ f(ω, t) κ_ω(dt)` for a kernel of finite measures (Mathlib's `Measurable.lintegral_kernel_prod_right`
with `measurable_kernel_prodMk_left_of_finite`). -/
theorem measurable_lintegral_kernel_of_finite {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {κ : Kernel α β}
    (hκ : ∀ a, IsFiniteMeasure (κ a)) {f : α → β → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    Measurable fun a => ∫⁻ b, f a b ∂κ a := by
  let F : ℕ → SimpleFunc (α × β) ℝ≥0∞ := SimpleFunc.eapprox (Function.uncurry f)
  have h : ∀ a, ⨆ n, F n a = Function.uncurry f a := SimpleFunc.iSup_eapprox_apply hf
  simp only [Prod.forall, Function.uncurry_apply_pair] at h
  simp_rw [← h]
  have : ∀ a, (∫⁻ b, ⨆ n, F n (a, b) ∂κ a) = ⨆ n, ∫⁻ b, F n (a, b) ∂κ a := by
    intro a
    rw [lintegral_iSup]
    · exact fun n => (F n).measurable.comp measurable_prodMk_left
    · exact fun i j hij b => SimpleFunc.monotone_eapprox (Function.uncurry f) hij _
  simp_rw [this]
  refine .iSup fun n => ?_
  refine SimpleFunc.induction
    (motive := fun f => Measurable (fun (a : α) => ∫⁻ (b : β), f (a, b) ∂κ a)) ?_ ?_ (F n)
  · intro c t ht
    simp only [SimpleFunc.const_zero, SimpleFunc.coe_piecewise, SimpleFunc.coe_const,
      SimpleFunc.coe_zero, Set.piecewise_eq_indicator]
    unfold Function.const
    simp_rw [lintegral_indicator_const_comp measurable_prodMk_left ht _]
    exact Measurable.const_mul (Kernel.measurable_kernel_prodMk_left_of_finite ht hκ) c
  · intro g₁ g₂ _ hm₁ hm₂
    simp only [SimpleFunc.coe_add, Pi.add_apply]
    have h_add :
      (fun a => ∫⁻ b, g₁ (a, b) + g₂ (a, b) ∂κ a) =
        (fun a => ∫⁻ b, g₁ (a, b) ∂κ a) + fun a => ∫⁻ b, g₂ (a, b) ∂κ a := by
      ext1 a
      have hg1 : Measurable fun b => g₁ (a, b) := g₁.measurable.comp measurable_prodMk_left
      rw [Pi.add_apply, lintegral_add_left hg1]
    rw [h_add]
    exact Measurable.add hm₁ hm₂

end LBMHigherDim.PCAF
