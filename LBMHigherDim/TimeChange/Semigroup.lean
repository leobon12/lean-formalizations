import LBMHigherDim.TimeChange.Canonical

/-!
# The Liouville semigroup (blueprint L2A, Lemma L2A.1a(d); L2 Theorem L2.16(c), the parts without start-continuity)

Under Hypothesis L2A.1 (prototype form), with `P_t f(x) = lbmSemigroup ν t f x = E_x f(X_t)`:

* `lbmSemigroup_eq_tcKernel`, `measurable_lbmSemigroup`: `(t, x) ↦ P_t f(x)` is Borel on `[0,∞) × ℝ^d` for Borel `f ≥ 0`;
* `lbmSemigroup_add`: **the semigroup law** `P_{t+s} f = P_t(P_s f)` (Chapman–Kolmogorov), from the integrated strong
  Markov property at the constant `𝒢`-stopping time `t`;
* `lbmSemigroup_one`: `P_t 1 = 1` (no explosion); `isProbabilityMeasure_lbmLawFrom`;
* `tcPath_path_zero`, `ae_lbmLawFrom_path_zero`: `X_0 = B_0` for every path, so `X_0 = x` `P_x`-a.s.;
* `tendsto_integral_lbmLawFrom_zero`: `P_t f(x) → f(x)` as `t ↓ 0` for `f ∈ C_b` (the last clause of `IsFellerFamily`);
* `continuous_integral_eval_of`: `P_t` maps `C_b` into `C_b` once `x ↦ Law_{P_x}(X)` is weakly continuous.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk GMCTilings

variable {d : ℕ} {ν : Measure (Euc d)}

theorem tcPath_path_zero [IsLocallyFiniteMeasure ν] (ω : BrownianPath d) : (tcPath ν ω).path 0 = ω 0 := by
  classical
  rw [tcPath_path_apply]
  split_ifs with h
  · rw [invClock_eq_of_mem h, ENNReal.toNNReal_coe]
    congr 1
    have hF := isFullClock_clock_of_mem h
    have := hF.symm_apply 0
    rwa [hF.zero] at this
  · rfl

section Hyp

variable (hd : 2 ≤ d) (hν : IsKatoPB ν)
  (hinc : ∀ x, ∀ᵐ ω ∂(bm x), StrictMono (pcafClock ν ω) ∧ Tendsto (pcafClock ν ω) atTop (𝓝 ⊤))
include hd hν hinc

theorem isProbabilityMeasure_lbmLawFrom (x : Euc d) : IsProbabilityMeasure (lbmLawFrom ν x) := by
  have := hν.1
  rw [lbmLawFrom_eq_tcKernel hd hν hinc]
  infer_instance

/-- `P_t f(x) = E_x f(X_t)` through the measurable kernel `tcKernel ν`. -/
theorem lbmSemigroup_eq_tcKernel [IsLocallyFiniteMeasure ν] (t : ℝ≥0) (f : Euc d → ℝ≥0∞) (x : Euc d) :
    lbmSemigroup ν t f x = ∫⁻ p, f (p.path t) ∂(tcKernel ν x) := by
  rw [lbmSemigroup, lbmLawFrom_eq_tcKernel hd hν hinc]

/-- `(t, x) ↦ P_t f(x)` is Borel (Lemma L2A.1a(d)). -/
theorem measurable_lbmSemigroup [IsLocallyFiniteMeasure ν] {f : Euc d → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun q : ℝ≥0 × Euc d => lbmSemigroup ν q.1 f q.2 := by
  simp_rw [lbmSemigroup_eq_tcKernel hd hν hinc]
  have hF : Measurable fun z : (ℝ≥0 × Euc d) × PathSpace d => f (z.2.path z.1.1) :=
    hf.comp (measurable_pathSpace_uncurry.comp (measurable_fst.fst.prodMk measurable_snd))
  exact hF.lintegral_kernel_prod_right' (κ := (tcKernel ν).comap Prod.snd measurable_snd)

/-- **The semigroup law** (Lemma L2A.1a(d)): `P_{t+s} f = P_t (P_s f)` for Borel `f ≥ 0`. -/
theorem lbmSemigroup_add [IsLocallyFiniteMeasure ν] (s t : ℝ≥0) {f : Euc d → ℝ≥0∞} (hf : Measurable f)
    (x : Euc d) : lbmSemigroup ν (t + s) f x = lbmSemigroup ν t (lbmSemigroup ν s f) x := by
  have hS : IsStoppingTime (tcFiltration ν) (fun _ : BrownianPath d => ((t : ℝ≥0) : ℝ≥0∞)) :=
    isStoppingTime_const _ t
  have hS' := isStoppingTime_tcFiltration_iff.1 hS
  have hE : ∀ u : ℝ≥0, IsTimeChangeEvent (pcafClock ν) u
      (univ ∩ {b : BrownianPath d | ((t : ℝ≥0) : ℝ≥0∞) ≤ u}) := by
    intro u; rw [univ_inter]; exact hS' u
  have hΨ : Measurable fun p : PathSpace d => f (p.path s) := hf.comp (PathSpace.measurable_eval s)
  have hI := hasStrongMarkovTCIntegrated' hd hν hinc x _ hS' univ MeasurableSet.univ hE _ hΨ
  have huniv : univ ∩ {b : BrownianPath d | ((t : ℝ≥0) : ℝ≥0∞) < ⊤} = univ := by
    ext b; simp
  simp only [huniv, Measure.restrict_univ, ENNReal.toNNReal_coe] at hI
  have hX := aemeasurable_lbmPath hd hν hinc x
  have hPs : Measurable (lbmSemigroup ν s f) :=
    (measurable_lbmSemigroup hd hν hinc hf).comp (measurable_const.prodMk measurable_id)
  show ∫⁻ p, f (p.path (t + s)) ∂(lbmLawFrom ν x) = ∫⁻ p, lbmSemigroup ν s f (p.path t) ∂(lbmLawFrom ν x)
  rw [lbmLawFrom, lintegral_map' (f := fun p : PathSpace d => f (p.path (t + s)))
      (hf.comp (PathSpace.measurable_eval (t + s))).aemeasurable hX,
    lintegral_map' (f := fun p : PathSpace d => lbmSemigroup ν s f (p.path t))
      (hPs.comp (PathSpace.measurable_eval t)).aemeasurable hX]
  have e1 : ∀ b : BrownianPath d, (coordShift t (GMCTilings.lbmPath ν b)).path s =
      (GMCTilings.lbmPath ν b).path (t + s) := fun b => rfl
  simp only [e1] at hI
  exact hI

theorem lbmSemigroup_one [IsLocallyFiniteMeasure ν] (t : ℝ≥0) (x : Euc d) : lbmSemigroup ν t 1 x = 1 := by
  rw [lbmSemigroup_eq_tcKernel hd hν hinc]
  simp

theorem ae_lbmLawFrom_path_zero [IsLocallyFiniteMeasure ν] (x : Euc d) :
    ∀ᵐ p ∂(lbmLawFrom ν x), p.path 0 = x := by
  rw [lbmLawFrom_eq_tcKernel hd hν hinc, tcKernel_apply,
    ae_map_iff measurable_tcPath.aemeasurable (measurableSet_eq_fun (PathSpace.measurable_eval 0) measurable_const)]
  filter_upwards [ae_bm_eval_zero x] with ω hω
  rw [tcPath_path_zero, hω]

/-- `P_t f(x) → f(x)` as `t ↓ 0`, `f ∈ C_b` (the last clause of `IsFellerFamily`). -/
theorem tendsto_integral_lbmLawFrom_zero [IsLocallyFiniteMeasure ν] (f : BoundedContinuousFunction (Euc d) ℝ)
    (x : Euc d) : Tendsto (fun t : ℝ≥0 => ∫ p, f (p.path t) ∂(lbmLawFrom ν x)) (𝓝 0) (𝓝 (f x)) := by
  have := isProbabilityMeasure_lbmLawFrom hd hν hinc x
  have hlim : Tendsto (fun t : ℝ≥0 => ∫ p, f (p.path t) ∂(lbmLawFrom ν x)) (𝓝 0)
      (𝓝 (∫ p, f (p.path 0) ∂(lbmLawFrom ν x))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖f‖) (Eventually.of_forall fun t => ?_)
      (Eventually.of_forall fun t => Eventually.of_forall fun p => f.norm_coe_le_norm _) (integrable_const _)
      (Eventually.of_forall fun p => ?_)
    · exact (f.continuous.measurable.comp (PathSpace.measurable_eval t)).aestronglyMeasurable
    · exact (f.continuous.comp p.path.continuous).tendsto 0
  have h0 : ∫ p, f (p.path 0) ∂(lbmLawFrom ν x) = f x := by
    rw [integral_congr_ae ((ae_lbmLawFrom_path_zero hd hν hinc x).mono fun p hp => by rw [hp])]
    simp
  rwa [h0] at hlim

end Hyp

/-- `P_t` maps `C_b` into `C_b` once the family of laws is weakly continuous on the path space. -/
theorem continuous_integral_eval_of {Q : Euc d → Measure (PathSpace d)}
    (hQ : ∀ F : BoundedContinuousFunction (PathSpace d) ℝ, Continuous fun x => ∫ p, F p ∂(Q x))
    (t : ℝ≥0) (f : BoundedContinuousFunction (Euc d) ℝ) : Continuous fun x => ∫ p, f (p.path t) ∂(Q x) :=
  hQ (f.compContinuous ⟨fun p : PathSpace d => p.path t, PathSpace.continuous_eval t⟩)

end LBMHigherDim
