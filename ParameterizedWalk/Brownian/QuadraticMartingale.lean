import ParameterizedWalk.Brownian.ContinuousMartingale
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Time integrals of processes and the square of a martingale problem

Blueprint W5, formula (D): the `L²` identity of the Dynkin martingale. Since Itô's formula is not in Mathlib, the identity
comes from the classical carré-du-champ computation, which needs no stochastic integration: if `X_t - ∫_0^t a` and
`X_t² - ∫_0^t b` are martingales, with `X, a, b` continuous, adapted and bounded on bounded time intervals, then, with
`M_t = X_t - c - ∫_0^t a`, also `M_t² - ∫_0^t (b - 2 X a)` is a martingale (`martingale_sq_sub_timeIntegral`). The
proof uses the martingale property at every time `u ∈ [s, t]`, Fubini's theorem, and `∫_s^t V dV = (V_t² - V_s²)/2`.

Main definitions and results:
* `timeIntegral a t = ∫_0^t a(s) ds` for `a : ℝ≥0 → ℝ`, with its continuity, bound, and adaptedness for processes
  (`stronglyAdapted_timeIntegral`);
* `integral_intervalIntegral_swap`: Fubini for bounded integrands continuous in time;
* `setIntegral_mul_eq_of_martingale`: `E[h N_t; A] = E[h N_u; A]` for a bounded `F_u`-measurable `h`, `A ∈ F_u`;
* `martingale_sq_sub_timeIntegral`.
-/

open MeasureTheory Filter Set Function
open scoped ENNReal NNReal Topology

namespace ParameterizedWalk

/-- `∫_0^t a(s) ds` for a function of nonnegative time. -/
noncomputable def timeIntegral (a : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  ∫ s in (0 : ℝ)..t, a s.toNNReal

section Deterministic

variable {a : ℝ≥0 → ℝ}

lemma continuous_comp_toNNReal (ha : Continuous a) : Continuous fun s : ℝ => a s.toNNReal :=
  ha.comp continuous_real_toNNReal

lemma intervalIntegrable_comp_toNNReal (ha : Continuous a) (s t : ℝ) :
    IntervalIntegrable (fun u : ℝ => a u.toNNReal) volume s t :=
  (continuous_comp_toNNReal ha).intervalIntegrable s t

@[simp] lemma timeIntegral_zero : timeIntegral a 0 = 0 := by
  simp [timeIntegral]

lemma timeIntegral_sub (ha : Continuous a) (s t : ℝ≥0) :
    timeIntegral a t - timeIntegral a s = ∫ u in (s : ℝ)..t, a u.toNNReal :=
  intervalIntegral.integral_interval_sub_left (intervalIntegrable_comp_toNNReal ha _ _)
    (intervalIntegrable_comp_toNNReal ha _ _)

lemma hasDerivAt_primitive (ha : Continuous a) (u : ℝ) :
    HasDerivAt (fun r : ℝ => ∫ s in (0 : ℝ)..r, a s.toNNReal) (a u.toNNReal) u :=
  intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_comp_toNNReal ha _ _)
    ((continuous_comp_toNNReal ha).stronglyMeasurableAtFilter _ _)
    (continuous_comp_toNNReal ha).continuousAt

lemma timeIntegral_toNNReal {u : ℝ} (hu : 0 ≤ u) :
    timeIntegral a u.toNNReal = ∫ s in (0 : ℝ)..u, a s.toNNReal := by
  simp [timeIntegral, Real.coe_toNNReal u hu]

lemma continuous_timeIntegral (ha : Continuous a) : Continuous (timeIntegral a) := by
  have h : Continuous fun r : ℝ => ∫ s in (0 : ℝ)..r, a s.toNNReal :=
    continuous_iff_continuousAt.mpr fun u => (hasDerivAt_primitive ha u).continuousAt
  exact h.comp NNReal.continuous_coe

lemma abs_timeIntegral_le {C : ℝ} {t : ℝ≥0} (h : ∀ u ≤ t, |a u| ≤ C) :
    |timeIntegral a t| ≤ C * t := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
    (f := fun s : ℝ => a s.toNNReal) (C := C) (fun x hx => by
      rw [uIoc_of_le t.coe_nonneg] at hx
      refine h _ ?_
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hx.1.le]
      exact hx.2)
  simpa [timeIntegral, abs_of_nonneg t.coe_nonneg] using this

lemma timeIntegral_sub_fun {a b : ℝ≥0 → ℝ} (ha : Continuous a) (hb : Continuous b) (t : ℝ≥0) :
    timeIntegral (fun u => a u - b u) t = timeIntegral a t - timeIntegral b t :=
  intervalIntegral.integral_sub (intervalIntegrable_comp_toNNReal ha _ _)
    (intervalIntegrable_comp_toNNReal hb _ _)

lemma timeIntegral_const_mul (c : ℝ) (t : ℝ≥0) :
    timeIntegral (fun u => c * a u) t = c * timeIntegral a t :=
  intervalIntegral.integral_const_mul _ _

/-- `∫_s^t V dV = (V_t² - V_s²) / 2` for the primitive `V` of a continuous function. -/
lemma integral_mul_timeIntegral (ha : Continuous a) (s t : ℝ≥0) :
    ∫ u in (s : ℝ)..t, a u.toNNReal * timeIntegral a u.toNNReal =
      (timeIntegral a t ^ 2 - timeIntegral a s ^ 2) / 2 := by
  let v : ℝ → ℝ := fun r => ∫ x in (0 : ℝ)..r, a x.toNNReal
  have hder : ∀ u ∈ uIcc (s : ℝ) t, HasDerivAt (fun r => (1 / 2 : ℝ) * v r ^ 2) (a u.toNNReal * v u) u := by
    intro u _
    have h := _root_.HasDerivAt.const_mul (1 / 2 : ℝ) (HasDerivAt.fun_pow (hasDerivAt_primitive ha u) 2)
    refine h.congr_deriv ?_
    simp only [v, Nat.add_one_sub_one, pow_one]
    push_cast
    ring
  have hcont : Continuous fun u : ℝ => a u.toNNReal * v u := by
    have hv : Continuous v :=
      continuous_iff_continuousAt.mpr fun u => (hasDerivAt_primitive ha u).continuousAt
    exact (continuous_comp_toNNReal ha).mul hv
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable _ _)
  have hcongr : ∫ u in (s : ℝ)..t, a u.toNNReal * timeIntegral a u.toNNReal =
      ∫ u in (s : ℝ)..t, a u.toNNReal * v u := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    have hu0 : 0 ≤ u := by
      rcases le_total (s : ℝ) t with h | h
      · rw [uIcc_of_le h] at hu
        exact s.coe_nonneg.trans hu.1
      · rw [uIcc_of_ge h] at hu
        exact t.coe_nonneg.trans hu.1
    simp only [timeIntegral_toNNReal hu0, v]
  rw [hcongr, hint]
  simp only [timeIntegral, v]
  ring

/-- Additivity of the time integral under the time shift: `∫_0^{s+t} a = ∫_0^s a + ∫_0^t a(s + ·)`. -/
lemma timeIntegral_add (ha : Continuous a) (s t : ℝ≥0) :
    timeIntegral a (s + t) = timeIntegral a s + timeIntegral (fun u => a (s + u)) t := by
  have h1 := timeIntegral_sub ha s (s + t)
  have h2 : ∫ u in (s : ℝ)..((s + t : ℝ≥0) : ℝ), a u.toNNReal =
      ∫ v in (0 : ℝ)..t, a ((s : ℝ) + v).toNNReal := by
    have := intervalIntegral.integral_comp_add_left (a := 0) (b := (t : ℝ))
      (fun u : ℝ => a u.toNNReal) (s : ℝ)
    rw [this]
    simp
  have h3 : ∫ v in (0 : ℝ)..t, a ((s : ℝ) + v).toNNReal =
      timeIntegral (fun u => a (s + u)) t := by
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [uIcc_of_le t.coe_nonneg] at hv
    simp only
    congr 1
    rw [← NNReal.coe_inj, Real.coe_toNNReal _ (add_nonneg s.coe_nonneg hv.1), NNReal.coe_add,
      Real.coe_toNNReal _ hv.1]
  rw [← h3, ← h2, ← h1]
  ring

/-- The time integral of a nonnegative function is monotone in the time. -/
lemma timeIntegral_mono_time (ha : Continuous a) (hnn : ∀ u, 0 ≤ a u) {s t : ℝ≥0} (hst : s ≤ t) :
    timeIntegral a s ≤ timeIntegral a t := by
  have h := timeIntegral_sub ha s t
  have hnn' : 0 ≤ ∫ u in (s : ℝ)..t, a u.toNNReal :=
    intervalIntegral.integral_nonneg (NNReal.coe_le_coe.mpr hst) fun _ _ => hnn _
  linarith

end Deterministic

section Process

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

private lemma stronglyMeasurable_integral_aux {α : Type*} [MeasurableSpace α] (F : ℝ → α → ℝ)
    (hm : ∀ u, Measurable (F u)) (hc : ∀ x, Continuous fun u => F u x) (t : ℝ) (ht : 0 ≤ t) :
    StronglyMeasurable fun x => ∫ u in (0 : ℝ)..t, F u x := by
  simp_rw [intervalIntegral.integral_of_le ht]
  have huncurry : Measurable (uncurry F) := measurable_uncurry_of_continuous_of_measurable hc hm
  have hswap : StronglyMeasurable (uncurry fun (x : α) (u : ℝ) => F u x) :=
    (huncurry.comp measurable_swap).stronglyMeasurable
  exact hswap.integral_prod_right

/-- The time integral of an adapted continuous process is adapted. -/
theorem stronglyAdapted_timeIntegral {𝓕 : Filtration ℝ≥0 m} {a : ℝ≥0 → Ω → ℝ}
    (ha : StronglyAdapted 𝓕 a) (hc : ∀ ω, Continuous fun t => a t ω) :
    StronglyAdapted 𝓕 fun t ω => timeIntegral (fun u => a u ω) t := by
  intro t
  let F : ℝ → Ω → ℝ := fun u ω => a (min u.toNNReal t) ω
  have hFm : ∀ u, Measurable[𝓕 t] (F u) := fun u =>
    ((ha _).mono (𝓕.mono (min_le_right _ _))).measurable
  have hFc : ∀ ω, Continuous fun u => F u ω := fun ω =>
    (hc ω).comp (continuous_real_toNNReal.min continuous_const)
  have h := @stronglyMeasurable_integral_aux Ω (𝓕 t) F hFm hFc t t.coe_nonneg
  convert h using 2 with ω
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le t.coe_nonneg] at hu
  have : u.toNNReal ≤ t := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hu.1]
    exact hu.2
  simp only [F, min_eq_left this]

lemma continuous_timeIntegral_process {a : ℝ≥0 → Ω → ℝ} (hc : ∀ ω, Continuous fun t => a t ω) (ω : Ω) :
    Continuous fun t => timeIntegral (fun u => a u ω) t :=
  continuous_timeIntegral (hc ω)

lemma BoundedOnBoundedTimes.timeIntegral {a : ℝ≥0 → Ω → ℝ} (hb : BoundedOnBoundedTimes a) :
    BoundedOnBoundedTimes fun t ω => timeIntegral (fun u => a u ω) t := by
  intro T
  obtain ⟨C, hC⟩ := hb T
  have hC0 : 0 ≤ |C| := abs_nonneg C
  refine ⟨|C| * T, fun t ht ω => ?_⟩
  refine (abs_timeIntegral_le (C := |C|) fun u hu => (hC u (hu.trans ht) ω).trans (le_abs_self C)).trans ?_
  gcongr

/-- Fubini for interval integrals of bounded integrands continuous in time. -/
theorem integral_intervalIntegral_swap {ν : Measure Ω} [IsFiniteMeasure ν] {F : ℝ → Ω → ℝ}
    (hm : ∀ u, Measurable (F u)) (hc : ∀ ω, Continuous fun u => F u ω) {s t C : ℝ}
    (hb : ∀ u ∈ uIoc s t, ∀ ω, |F u ω| ≤ C) :
    ∫ ω, (∫ u in s..t, F u ω) ∂ν = ∫ u in s..t, ∫ ω, F u ω ∂ν := by
  refine (intervalIntegral_integral_swap ?_).symm
  have : IsFiniteMeasure (volume.restrict (uIoc s t)) :=
    inferInstanceAs (IsFiniteMeasure (volume.restrict (Ioc _ _)))
  have hmeas : Measurable (uncurry F) := measurable_uncurry_of_continuous_of_measurable hc hm
  refine Integrable.of_bound hmeas.aestronglyMeasurable C ?_
  have h1 : ∀ᵐ u ∂(volume.restrict (uIoc s t)), u ∈ uIoc s t := ae_restrict_mem measurableSet_uIoc
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1] with z hz
  exact hb z.1 hz z.2

/-- Pull-out for a martingale: `E[h N_t; A] = E[h N_u; A]` for `h` bounded and `F_u`-measurable and `A ∈ F_u`. -/
theorem setIntegral_mul_eq_of_martingale [IsFiniteMeasure P] {𝓕 : Filtration ℝ≥0 m} {N : ℝ≥0 → Ω → ℝ}
    (hN : Martingale N 𝓕 P) {u t : ℝ≥0} (hut : u ≤ t) {h : Ω → ℝ} (hh : StronglyMeasurable[𝓕 u] h)
    {C : ℝ} (hC : ∀ ω, |h ω| ≤ C) {A : Set Ω} (hA : MeasurableSet[𝓕 u] A) :
    ∫ ω in A, h ω * N t ω ∂P = ∫ ω in A, h ω * N u ω ∂P := by
  have hbound : ∀ᵐ ω ∂P, ‖h ω‖ ≤ C := Eventually.of_forall hC
  have hint : Integrable (h * N t) P :=
    (hN.integrable t).bdd_mul (hh.mono (𝓕.le u)).aestronglyMeasurable hbound
  have hpull := condExp_stronglyMeasurable_mul_of_bound (𝓕.le u) hh (hN.integrable t) C hbound
  change ∫ ω in A, (h * N t) ω ∂P = _
  rw [← setIntegral_condExp (𝓕.le u) hint hA]
  refine setIntegral_congr_ae (𝓕.le u _ hA) ?_
  filter_upwards [hpull, hN.2 u t hut] with ω h1 h2 _
  rw [h1, Pi.mul_apply, h2]

/-- A measurable bounded function. -/
private structure BddMeas {Ω' : Type*} [MeasurableSpace Ω'] (f : Ω' → ℝ) : Prop where
  meas : Measurable f
  bdd : ∃ C, ∀ ω, |f ω| ≤ C

private lemma BddMeas.integrable {ν : Measure Ω} [IsFiniteMeasure ν] {f : Ω → ℝ} (h : BddMeas f) :
    Integrable f ν := by
  obtain ⟨C, hC⟩ := h.bdd
  exact Integrable.of_bound h.meas.aestronglyMeasurable C (Eventually.of_forall fun ω => hC ω)

private lemma BddMeas.add {f g : Ω → ℝ} (hf : BddMeas f) (hg : BddMeas g) :
    BddMeas fun ω => f ω + g ω := by
  obtain ⟨C, hC⟩ := hf.bdd
  obtain ⟨D, hD⟩ := hg.bdd
  exact ⟨hf.meas.add hg.meas, C + D, fun ω => (abs_add_le _ _).trans (add_le_add (hC ω) (hD ω))⟩

private lemma BddMeas.mul {f g : Ω → ℝ} (hf : BddMeas f) (hg : BddMeas g) :
    BddMeas fun ω => f ω * g ω := by
  obtain ⟨C, hC⟩ := hf.bdd
  obtain ⟨D, hD⟩ := hg.bdd
  refine ⟨hf.meas.mul hg.meas, C * D, fun ω => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hC ω) (hD ω) (abs_nonneg _) ((abs_nonneg _).trans (hC ω))

private lemma BddMeas.const (c : ℝ) : BddMeas fun _ : Ω => c :=
  ⟨measurable_const, |c|, fun _ => le_rfl⟩

private lemma BddMeas.sub {f g : Ω → ℝ} (hf : BddMeas f) (hg : BddMeas g) :
    BddMeas fun ω => f ω - g ω := by
  simpa [sub_eq_add_neg, neg_one_mul] using hf.add ((BddMeas.const (-1)).mul hg)

private lemma BddMeas.pow_two {f : Ω → ℝ} (hf : BddMeas f) : BddMeas fun ω => f ω ^ 2 := by
  simpa [sq] using hf.mul hf

private lemma BddMeas.of_process {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (ha : StronglyAdapted 𝓕 X) (hb : BoundedOnBoundedTimes X) (t : ℝ≥0) : BddMeas (X t) := by
  obtain ⟨C, hC⟩ := hb t
  exact ⟨((ha t).mono (𝓕.le t)).measurable, C, fun ω => hC t le_rfl ω⟩

private lemma integral_linear_aux {ν : Measure Ω} {z f1 f2 f3 f4 f5 f6 : Ω → ℝ}
    (iz : Integrable z ν) (i1 : Integrable f1 ν) (i2 : Integrable f2 ν) (i3 : Integrable f3 ν)
    (i4 : Integrable f4 ν) (i5 : Integrable f5 ν) (i6 : Integrable f6 ν)
    (h12 : ∫ ω, f1 ω ∂ν = ∫ ω, f2 ω ∂ν) (h34 : ∫ ω, f3 ω ∂ν = ∫ ω, f4 ω ∂ν)
    (h56 : ∫ ω, f5 ω ∂ν = ∫ ω, f6 ω ∂ν) :
    ∫ ω, z ω + (f1 ω - f2 ω) + 2 * (f3 ω - f4 ω) - 2 * (f5 ω - f6 ω) ∂ν = ∫ ω, z ω ∂ν := by
  have i12 : Integrable (fun ω => f1 ω - f2 ω) ν := i1.sub i2
  have i34 : Integrable (fun ω => f3 ω - f4 ω) ν := i3.sub i4
  have i56 : Integrable (fun ω => f5 ω - f6 ω) ν := i5.sub i6
  have i34' : Integrable (fun ω => 2 * (f3 ω - f4 ω)) ν := i34.const_mul 2
  have i56' : Integrable (fun ω => 2 * (f5 ω - f6 ω)) ν := i56.const_mul 2
  have iz12 : Integrable (fun ω => z ω + (f1 ω - f2 ω)) ν := iz.add i12
  have iz1234 : Integrable (fun ω => z ω + (f1 ω - f2 ω) + 2 * (f3 ω - f4 ω)) ν := iz12.add i34'
  rw [integral_sub iz1234 i56', integral_add iz12 i34', integral_add iz i12, integral_const_mul,
    integral_const_mul, integral_sub i1 i2, integral_sub i3 i4, integral_sub i5 i6, h12, h34, h56]
  ring

/-- **The square of a martingale problem** (carré du champ). If `X_t - ∫_0^t a` and `X_t² - ∫_0^t b` are martingales with
`X, a, b` adapted, with continuous paths, bounded on bounded time intervals, then for every constant `c` and
`M_t = X_t - c - ∫_0^t a`, the process `M_t² - ∫_0^t (b - 2 X a)` is a martingale. -/
theorem martingale_sq_sub_timeIntegral [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
    {X a b : ℝ≥0 → Ω → ℝ} (c : ℝ)
    (hXa : StronglyAdapted 𝓕 X) (hXc : ∀ ω, Continuous fun t => X t ω) (hXb : BoundedOnBoundedTimes X)
    (haa : StronglyAdapted 𝓕 a) (hac : ∀ ω, Continuous fun t => a t ω) (hab : BoundedOnBoundedTimes a)
    (hba : StronglyAdapted 𝓕 b) (hbc : ∀ ω, Continuous fun t => b t ω) (hbb : BoundedOnBoundedTimes b)
    (h1 : Martingale (fun t ω => X t ω - timeIntegral (fun u => a u ω) t) 𝓕 P)
    (h2 : Martingale (fun t ω => X t ω ^ 2 - timeIntegral (fun u => b u ω) t) 𝓕 P) :
    Martingale (fun t ω => (X t ω - c - timeIntegral (fun u => a u ω) t) ^ 2 -
      timeIntegral (fun u => b u ω - 2 * X u ω * a u ω) t) 𝓕 P := by
  -- the three time integrals
  let V : ℝ≥0 → Ω → ℝ := fun t ω => timeIntegral (fun u => a u ω) t
  let W : ℝ≥0 → Ω → ℝ := fun t ω => timeIntegral (fun u => b u ω) t
  let H : ℝ≥0 → Ω → ℝ := fun t ω => timeIntegral (fun u => a u ω * X u ω) t
  have hVa : StronglyAdapted 𝓕 V := stronglyAdapted_timeIntegral haa hac
  have hWa : StronglyAdapted 𝓕 W := stronglyAdapted_timeIntegral hba hbc
  have haXa : StronglyAdapted 𝓕 fun u ω => a u ω * X u ω := fun t =>
    ((haa t).measurable.mul (hXa t).measurable).stronglyMeasurable
  have haXc : ∀ ω, Continuous fun t => a t ω * X t ω := fun ω => (hac ω).mul (hXc ω)
  have hHa : StronglyAdapted 𝓕 H := stronglyAdapted_timeIntegral haXa haXc
  have haXb : BoundedOnBoundedTimes fun u ω => a u ω * X u ω := by
    intro T
    obtain ⟨C, hC⟩ := hab T
    obtain ⟨D, hD⟩ := hXb T
    refine ⟨C * D, fun t ht ω => ?_⟩
    rw [abs_mul]
    exact mul_le_mul (hC t ht ω) (hD t ht ω) (abs_nonneg _) ((abs_nonneg _).trans (hC t ht ω))
  have hVb : BoundedOnBoundedTimes V := hab.timeIntegral
  have hWb : BoundedOnBoundedTimes W := hbb.timeIntegral
  have hHb : BoundedOnBoundedTimes H := haXb.timeIntegral
  -- `G = W - 2 H`
  have hG : ∀ t ω, timeIntegral (fun u => b u ω - 2 * X u ω * a u ω) t = W t ω - 2 * H t ω := by
    intro t ω
    have h3 : (fun u => b u ω - 2 * X u ω * a u ω) = fun u => b u ω - 2 * (a u ω * X u ω) := by
      funext u
      ring
    rw [h3, timeIntegral_sub_fun (a := fun u => b u ω) (b := fun u => 2 * (a u ω * X u ω)) (hbc ω)
      (continuous_const.mul (haXc ω)), timeIntegral_const_mul (a := fun u => a u ω * X u ω) 2 t]
  have hZeq : (fun t ω => (X t ω - c - timeIntegral (fun u => a u ω) t) ^ 2 -
      timeIntegral (fun u => b u ω - 2 * X u ω * a u ω) t) =
      fun t ω => (X t ω - c - V t ω) ^ 2 - (W t ω - 2 * H t ω) := by
    funext t ω
    rw [hG]
  rw [hZeq]
  have hX' := BddMeas.of_process hXa hXb
  have hV' := BddMeas.of_process hVa hVb
  have hW' := BddMeas.of_process hWa hWb
  have hH' := BddMeas.of_process hHa hHb
  have ha' := BddMeas.of_process haa hab
  have hZ' : ∀ t, BddMeas fun ω => (X t ω - c - V t ω) ^ 2 - (W t ω - 2 * H t ω) := fun t =>
    (((hX' t).sub (BddMeas.const c)).sub (hV' t)).pow_two.sub
      ((hW' t).sub ((BddMeas.const 2).mul (hH' t)))
  have hZa : StronglyAdapted 𝓕 fun t ω => (X t ω - c - V t ω) ^ 2 - (W t ω - 2 * H t ω) := fun t =>
    Measurable.stronglyMeasurable <|
      (((((hXa t).measurable.sub measurable_const).sub (hVa t).measurable).pow_const 2)).sub
        ((hWa t).measurable.sub (measurable_const.mul (hHa t).measurable))
  refine martingale_of_setIntegral_eq hZa (fun t => (hZ' t).integrable) fun s t hst A hA => ?_
  have hAm : MeasurableSet A := 𝓕.le s _ hA
  -- the three uses of the martingale property
  have hi : ∫ ω in A, (X t ω ^ 2 - W t ω) ∂P = ∫ ω in A, (X s ω ^ 2 - W s ω) ∂P :=
    (h2.setIntegral_eq hst hA).symm
  obtain ⟨C0, hC0⟩ := ((BddMeas.const (-c)).sub (hV' s)).bdd
  have hii : ∫ ω in A, (-c - V s ω) * (X t ω - V t ω) ∂P = ∫ ω in A, (-c - V s ω) * (X s ω - V s ω) ∂P :=
    setIntegral_mul_eq_of_martingale h1 hst
      (Measurable.stronglyMeasurable (measurable_const.sub (hVa s).measurable)) hC0 hA
  -- Fubini with the martingale property at every intermediate time
  have hiii : ∫ ω in A, (V t ω - V s ω) * (X t ω - V t ω) ∂P =
      ∫ ω in A, ((H t ω - H s ω) - (V t ω ^ 2 - V s ω ^ 2) / 2) ∂P := by
    let F1 : ℝ → Ω → ℝ := fun u ω => a u.toNNReal ω * (X t ω - V t ω)
    let F2 : ℝ → Ω → ℝ := fun u ω => a u.toNNReal ω * (X u.toNNReal ω - V u.toNNReal ω)
    have hmemIcc : ∀ u ∈ uIcc (s : ℝ) t, s ≤ u.toNNReal ∧ u.toNNReal ≤ t := by
      intro u hu
      rw [uIcc_of_le (NNReal.coe_le_coe.mpr hst)] at hu
      have hu0 : 0 ≤ u := s.coe_nonneg.trans hu.1
      constructor
      · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hu0]
        exact hu.1
      · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hu0]
        exact hu.2
    have hmemIoc : ∀ u ∈ uIoc (s : ℝ) t, u.toNNReal ≤ t := fun u hu =>
      (hmemIcc u (uIoc_subset_uIcc hu)).2
    obtain ⟨Ca, hCa⟩ := hab t
    obtain ⟨Cx, hCx⟩ := hXb t
    obtain ⟨Cv, hCv⟩ := hVb t
    have hF1m : ∀ u, Measurable (F1 u) := fun u => ((ha' _).mul ((hX' t).sub (hV' t))).meas
    have hF2m : ∀ u, Measurable (F2 u) := fun u => ((ha' _).mul ((hX' _).sub (hV' _))).meas
    have hF1c : ∀ ω, Continuous fun u => F1 u ω := fun ω =>
      (continuous_comp_toNNReal (hac ω)).mul continuous_const
    have hF2c : ∀ ω, Continuous fun u => F2 u ω := fun ω =>
      (continuous_comp_toNNReal (hac ω)).mul
        ((continuous_comp_toNNReal (hXc ω)).sub
          (continuous_comp_toNNReal (continuous_timeIntegral (hac ω))))
    have hF1b : ∀ u ∈ uIoc (s : ℝ) t, ∀ ω, |F1 u ω| ≤ Ca * (Cx + Cv) := fun u hu ω => by
      have hu' := hmemIoc u hu
      simp only [F1, abs_mul]
      exact mul_le_mul (hCa _ hu' ω)
        ((abs_sub _ _).trans (add_le_add (hCx t le_rfl ω) (hCv t le_rfl ω)))
        (abs_nonneg _) ((abs_nonneg _).trans (hCa _ hu' ω))
    have hF2b : ∀ u ∈ uIoc (s : ℝ) t, ∀ ω, |F2 u ω| ≤ Ca * (Cx + Cv) := fun u hu ω => by
      have hu' := hmemIoc u hu
      simp only [F2, abs_mul]
      exact mul_le_mul (hCa _ hu' ω)
        ((abs_sub _ _).trans (add_le_add (hCx _ hu' ω) (hCv _ hu' ω)))
        (abs_nonneg _) ((abs_nonneg _).trans (hCa _ hu' ω))
    have hswap1 := integral_intervalIntegral_swap (ν := P.restrict A) hF1m hF1c hF1b
    have hswap2 := integral_intervalIntegral_swap (ν := P.restrict A) hF2m hF2c hF2b
    have hmid : ∫ u in (s : ℝ)..t, ∫ ω, F1 u ω ∂(P.restrict A) =
        ∫ u in (s : ℝ)..t, ∫ ω, F2 u ω ∂(P.restrict A) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      obtain ⟨hsu, hut⟩ := hmemIcc u hu
      obtain ⟨C1, hC1⟩ := (ha' u.toNNReal).bdd
      exact setIntegral_mul_eq_of_martingale h1 hut (haa _) hC1 (𝓕.mono hsu _ hA)
    have hpath1 : ∀ ω, ∫ u in (s : ℝ)..t, F1 u ω = (V t ω - V s ω) * (X t ω - V t ω) := fun ω => by
      simp only [F1]
      rw [intervalIntegral.integral_mul_const, ← timeIntegral_sub (hac ω)]
    have hpath2 : ∀ ω, ∫ u in (s : ℝ)..t, F2 u ω =
        (H t ω - H s ω) - (V t ω ^ 2 - V s ω ^ 2) / 2 := fun ω => by
      have hsplit : ∀ u : ℝ, F2 u ω = a u.toNNReal ω * X u.toNNReal ω -
          a u.toNNReal ω * timeIntegral (fun r => a r ω) u.toNNReal := fun u => by
        simp only [F2, V]
        ring
      simp_rw [hsplit]
      have hi1 : IntervalIntegrable (fun u : ℝ => a u.toNNReal ω * X u.toNNReal ω) volume s t :=
        (continuous_comp_toNNReal (haXc ω)).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun u : ℝ => a u.toNNReal ω *
          timeIntegral (fun r => a r ω) u.toNNReal) volume s t :=
        ((continuous_comp_toNNReal (hac ω)).mul
          (continuous_comp_toNNReal (continuous_timeIntegral (hac ω)))).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub hi1 hi2,
        integral_mul_timeIntegral (a := fun r => a r ω) (hac ω) s t,
        ← timeIntegral_sub (a := fun u => a u ω * X u ω) (haXc ω) s t]
    simp only [hpath1, hpath2] at hswap1 hswap2
    rw [hswap1, hswap2, hmid]
  -- the pathwise identity
  have hpath : ∀ ω, (X t ω - c - V t ω) ^ 2 - (W t ω - 2 * H t ω) =
      ((X s ω - c - V s ω) ^ 2 - (W s ω - 2 * H s ω)) +
        ((X t ω ^ 2 - W t ω) - (X s ω ^ 2 - W s ω)) +
        2 * ((-c - V s ω) * (X t ω - V t ω) - (-c - V s ω) * (X s ω - V s ω)) -
        2 * ((V t ω - V s ω) * (X t ω - V t ω) -
          ((H t ω - H s ω) - (V t ω ^ 2 - V s ω ^ 2) / 2)) := fun ω => by
    ring
  have iZ := (hZ' s).integrable (ν := P.restrict A)
  have i1 := (((hX' t).pow_two).sub (hW' t)).integrable (ν := P.restrict A)
  have i2 := (((hX' s).pow_two).sub (hW' s)).integrable (ν := P.restrict A)
  have i3 := (((BddMeas.const (-c)).sub (hV' s)).mul ((hX' t).sub (hV' t))).integrable
    (ν := P.restrict A)
  have i4 := (((BddMeas.const (-c)).sub (hV' s)).mul ((hX' s).sub (hV' s))).integrable
    (ν := P.restrict A)
  have i5 := (((hV' t).sub (hV' s)).mul ((hX' t).sub (hV' t))).integrable (ν := P.restrict A)
  have i6 := (((hH' t).sub (hH' s)).sub
    ((((hV' t).pow_two).sub ((hV' s).pow_two)).mul (BddMeas.const (1 / 2)))).integrable
    (ν := P.restrict A)
  have i6' : Integrable (fun ω => (H t ω - H s ω) - (V t ω ^ 2 - V s ω ^ 2) / 2) (P.restrict A) := by
    simpa [div_eq_mul_inv] using i6
  simp_rw [hpath]
  exact integral_linear_aux iZ i1 i2 i3 i4 i5 i6' hi hii hiii

end Process

end ParameterizedWalk
