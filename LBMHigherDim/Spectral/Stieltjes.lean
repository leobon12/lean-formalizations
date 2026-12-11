import LBMHigherDim.Spectral.Density

/-!
# Lemma L3.0b: Stieltjes functionals of the clock (blueprint L3, Lemma L3.0b)

The Stieltjes measure `dF^ν(ω)` on `(0, ∞)` is `⨆_n` of the finite kernels `clockKernel ν n` (LBM-PCAF: `dF(ω)` restricted to
`(0, n]` on `Λ = ClockExists ν`, `0` off `Λ`). Hence:
* `measurable_clockIntegral` (L3.0b(a), `k = 1`, with a measurable parameter; iterated integrals give every `k`):
  `(e, ω) ↦ 1_Λ(ω) ∫ g(e, ω, s) dF_s(ω)` is measurable;
* `clockIntegral_eq` (on `Λ` the functional is the Stieltjes integral);
* `ae_clockMeasure_preimage_eq_zero`: for `ν ∈ 𝒦_pb` and a Borel `A` with `ν(A) = 0`, `P_x`-a.s. the set
  `{s : B_s ∈ A}` is `dF^ν`-null (Revuz formula).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

/-- `1_Λ(ω) ∫_{(0,∞)} g(s) dF^ν_s(ω)` (blueprint L3, paragraph "Stieltjes integrals"). -/
noncomputable def clockIntegral (ν : Measure (Euc d)) [IsLocallyFiniteMeasure ν] (ω : BrownianPath d)
    (g : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ n : ℕ, ∫⁻ t, g t ∂PCAF.clockKernel ν n ω

/-- On `Λ`, `clockIntegral` is the Stieltjes integral `∫ g dF(ω)` (over all of `ℝ`; `dF` charges only `(0, ∞)`). -/
theorem clockIntegral_eq {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] {ω : BrownianPath d}
    (hω : GMCTilings.ClockExists ν ω) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    clockIntegral ν ω g = ∫⁻ t, g t ∂clockMeasure (pcafClock ν ω) := by
  unfold clockIntegral
  simp_rw [PCAF.lintegral_clockKernel _ hω]
  rw [PCAF.iSup_setLIntegral_Ioc _ hg]
  have hIic : clockMeasure (pcafClock ν ω) (Iic 0) = 0 := PCAF.clockMeasure_Iic_zero hω
  symm
  rw [← lintegral_add_compl _ (measurableSet_Ioi (a := (0 : ℝ))), compl_Ioi, setLIntegral_measure_zero _ _ hIic,
    add_zero]

theorem clockIntegral_eq_zero_of_not {ν : Measure (Euc d)} [IsLocallyFiniteMeasure ν] {ω : BrownianPath d}
    (hω : ¬ GMCTilings.ClockExists ν ω) (g : ℝ → ℝ≥0∞) : clockIntegral ν ω g = 0 := by
  classical
  unfold clockIntegral
  simp only [PCAF.clockKernel_apply, PCAF.clockKernelFun, if_neg hω, lintegral_zero_measure, iSup_const]

attribute [local irreducible] PCAF.clockKernelFun in
/-- **Lemma L3.0b(a)** (`k = 1`, with a measurable parameter `e ∈ X`). -/
theorem measurable_clockIntegral {X : Type*} [MeasurableSpace X] (ν : Measure (Euc d)) [IsLocallyFiniteMeasure ν]
    {g : X × BrownianPath d → ℝ → ℝ≥0∞} (hg : Measurable (Function.uncurry g)) :
    Measurable fun q : X × BrownianPath d => clockIntegral ν q.2 (g q) := by
  refine Measurable.iSup fun n => ?_
  simp only [PCAF.clockKernel_apply]
  have hs : Measurable fun q : X × BrownianPath d => PCAF.clockKernelFun ν n q.2 :=
    (PCAF.measurable_clockKernelFun n).comp measurable_snd
  let κ : ProbabilityTheory.Kernel (X × BrownianPath d) ℝ := ⟨fun q => PCAF.clockKernelFun ν n q.2, hs⟩
  have hκ : ∀ q : X × BrownianPath d, IsFiniteMeasure (κ q) :=
    fun q => PCAF.isFiniteMeasure_clockKernelFun n q.2
  exact PCAF.measurable_lintegral_kernel_of_finite (κ := κ) hκ hg

attribute [local irreducible] PCAF.clockKernelFun in
/-- The unparametrized form. -/
theorem measurable_clockIntegral' (ν : Measure (Euc d)) [IsLocallyFiniteMeasure ν]
    {g : BrownianPath d → ℝ → ℝ≥0∞} (hg : Measurable (Function.uncurry g)) :
    Measurable fun ω => clockIntegral ν ω (g ω) := by
  refine Measurable.iSup fun n => ?_
  simp only [PCAF.clockKernel_apply]
  exact PCAF.measurable_lintegral_kernel_of_finite (κ := PCAF.clockKernel ν n)
    (fun ω => PCAF.isFiniteMeasure_clockKernelFun n ω) hg

/-- **Null sets of the Stieltjes measure** (Revuz formula, Theorem L2.10(d)): for `ν ∈ 𝒦_pb` and Borel `A` with `ν(A) = 0`,
`P_x`-a.s. `dF^ν({s : B_s ∈ A}) = 0`. -/
theorem ae_clockMeasure_preimage_eq_zero (hd : 2 ≤ d) {ν : Measure (Euc d)} (hν : IsKatoPB ν) {A : Set (Euc d)}
    (hA : MeasurableSet A) (hνA : ν A = 0) (x : Euc d) :
    ∀ᵐ ω ∂(bm x), clockMeasure (pcafClock ν ω) {s : ℝ | ω s.toNNReal ∈ A} = 0 := by
  have := hν.1
  have hR := (kato_isStrictPCAF hd hν).2.1 x (fun _ => 1) (A.indicator 1) measurable_const
    (measurable_one.indicator hA)
  have hrhs : ∀ t : ℝ, ∫⁻ y, A.indicator 1 y * ENNReal.ofReal (heat t x y) ∂ν = 0 := by
    intro t
    refine le_antisymm ?_ (zero_le : (0 : ℝ≥0∞) ≤ _)
    calc ∫⁻ y, A.indicator 1 y * ENNReal.ofReal (heat t x y) ∂ν
        = ∫⁻ y in A, ENNReal.ofReal (heat t x y) ∂ν := by
          rw [← lintegral_indicator hA]
          refine lintegral_congr fun y => ?_
          by_cases hy : y ∈ A <;> simp [hy]
      _ = 0 := setLIntegral_measure_zero _ _ hνA
      _ ≤ 0 := le_rfl
  simp only [one_mul, hrhs, mul_zero, lintegral_zero] at hR
  have hmeas : ∀ ω : BrownianPath d, Measurable fun s : ℝ => A.indicator (1 : Euc d → ℝ≥0∞) (ω s.toNNReal) :=
    fun ω => (measurable_one.indicator hA).comp (ω.continuous.comp continuous_real_toNNReal).measurable
  have hm : Measurable fun ω : BrownianPath d => clockIntegral ν ω fun s => A.indicator 1 (ω s.toNNReal) := by
    refine measurable_clockIntegral' ν (g := fun ω s => A.indicator (1 : Euc d → ℝ≥0∞) (ω s.toNNReal)) ?_
    exact (measurable_one.indicator hA).comp
      (GMCTilings.measurable_comp_toNNReal (Z := fun p : BrownianPath d × ℝ => p.1) (T := fun p => p.2)
        measurable_fst measurable_snd)
  have hcl := PCAF.ae_clockExists hd (bmMarkovPlus d) (bmOccupation hd) (greenBallFacts hd) hν x
  have hint : ∫⁻ ω, clockIntegral ν ω (fun s => A.indicator 1 (ω s.toNNReal)) ∂(bm x) = 0 := by
    rw [← hR]
    refine lintegral_congr_ae ?_
    filter_upwards [hcl] with ω hω
    exact clockIntegral_eq hω (hmeas ω)
  filter_upwards [(lintegral_eq_zero_iff hm).1 hint, hcl] with ω hω hωc
  have h1 : clockIntegral ν ω (fun s => A.indicator 1 (ω s.toNNReal)) = 0 := hω
  rw [clockIntegral_eq hωc (hmeas ω)] at h1
  have hpre : MeasurableSet {s : ℝ | ω s.toNNReal ∈ A} :=
    hA.preimage (ω.continuous.comp continuous_real_toNNReal).measurable
  rw [← h1, ← lintegral_indicator_one hpre]
  refine lintegral_congr fun s => ?_
  by_cases hs : ω s.toNNReal ∈ A <;> simp [hs, Set.indicator]

end LBMHigherDim
