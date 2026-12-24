import OddDimQuantumCones.MmMemory
import LBMHigherDim.Cone.RadialFuture
import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.Probability.Kernel.Composition.Prod

/-!
# The flows and the kernels of Theorem 7.3

`memFlow d u m w` solves (7.7) from the profile `m` with noise `w`; `pairFlow d u (x, m) w` solves (7.7)-(7.8) from `(x, m)`.
Both are jointly measurable, so `memKernel`, `pairKernel` (their laws under the Wiener law of the future) are Markov kernels.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal

namespace OddDimQuantumCones.Mm

open GMCTilings GMCTilings.Forgetting

variable {d : ℕ}

/-! ### Joint continuity of the increment integral -/

/-- The path `w`, constant outside `[0, T]`. -/
def clampPath (T : ℝ) (w : C(ℝ, ℝ)) : C(ℝ, ℝ) := ⟨fun s => w (max (min s T) 0), by fun_prop⟩

lemma clampPath_of_mem {T s : ℝ} (w : C(ℝ, ℝ)) (hs : s ∈ Icc 0 T) : clampPath T w s = w s := by
  show w (max (min s T) 0) = w s
  rw [min_eq_left hs.2, max_eq_left hs.1]

lemma clampPath_of_nonpos {T s : ℝ} (w : C(ℝ, ℝ)) (hs : s ≤ 0) : clampPath T w s = w 0 := by
  show w (max (min s T) 0) = w 0
  rw [max_eq_right ((min_le_left _ _).trans hs)]

lemma polyGrowth_clampPath {T : ℝ} (hT : 0 ≤ T) (w : C(ℝ, ℝ)) : PolyGrowth (clampPath T w) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn w.continuous.continuousOn
  refine ⟨C, 0, fun s => ?_⟩
  rw [pow_zero, mul_one]
  have hm : max (min s T) 0 ∈ Icc (0 : ℝ) T := ⟨le_max_right (min s T) 0, max_le (min_le_right s T) hT⟩
  exact hC _ hm

/-- On `[0, T]`, `pwzH` is the memory at time `u` of the clamped path, up to the starting value. -/
lemma pwzH_eq_Mt_clamp (hd : 3 ≤ d) {T u r : ℝ} (hu : 0 ≤ u) (huT : u ≤ T) (hr : 0 ≤ r) (w : C(ℝ, ℝ)) :
    pwzH d r u w = w 0 * Hd d (r + u) - Mt d (clampPath T w) u r := by
  have h1 := Mt_add_aux hd (clampPath T w).continuous (polyGrowth_clampPath (hu.trans huT) w) 0 hu hr
  have h2 : Mt d (clampPath T w) 0 (r + u) = 0 := by
    unfold Mt
    refine setIntegral_eq_zero_of_forall_eq_zero fun v hv => ?_
    have hv0 : (0 : ℝ) < v := hv
    rw [clampPath_of_nonpos w (by linarith), clampPath_of_nonpos w le_rfl, sub_self, mul_zero]
  have h3 : ∫ v in (0 : ℝ)..u, qd d (r + u - v) * (clampPath T w (0 + v) - clampPath T w 0) =
      (∫ v in (0 : ℝ)..u, qd d (r + u - v) * w v) - w 0 * (Hd d r - Hd d (r + u)) := by
    have e1 : ∫ v in (0 : ℝ)..u, qd d (r + u - v) * (clampPath T w (0 + v) - clampPath T w 0) =
        ∫ v in (0 : ℝ)..u, (qd d (r + u - v) * w v - qd d (r + u - v) * w 0) := by
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [uIcc_of_le hu] at hv
      rw [zero_add, clampPath_of_mem w ⟨hv.1, hv.2.trans huT⟩, clampPath_of_nonpos w le_rfl, mul_sub]
    rw [e1, intervalIntegral.integral_sub (intervalIntegrable_pwzH hd hr hu w.continuous)
      (intervalIntegrable_pwzH hd hr hu (w := fun _ => w 0) continuous_const), intervalIntegral.integral_mul_const,
      integral_qd_window hd hr hu]
    ring
  rw [h2, h3, zero_add, clampPath_of_mem w ⟨hu, huT⟩, clampPath_of_nonpos w le_rfl] at h1
  rw [h1, pwzH]
  ring

/-- `(r, u) ↦ pwzH d r u w` is continuous on `[0, ∞)²`, for every continuous `w`. -/
theorem continuous_pwzH_joint (hd : 3 ≤ d) (w : C(ℝ, ℝ)) : Continuous fun p : ℝ≥0 × ℝ≥0 => pwzH d p.1 p.2 w := by
  rw [continuous_iff_continuousAt]
  rintro ⟨r₀, u₀⟩
  set T : ℝ := u₀ + 1 with hT
  have hT0 : 0 ≤ T := by positivity
  have h1 : Continuous fun p : ℝ≥0 × ℝ≥0 => w 0 * Hd d ((p.1 : ℝ) + p.2) - Mt d (clampPath T w) p.2 p.1 := by
    refine (continuous_const.mul ((continuous_Hd hd).comp (by fun_prop))).sub ?_
    exact (continuous_Mt_joint hd (clampPath T w).continuous (polyGrowth_clampPath hT0 w)).comp
      (f := fun p : ℝ≥0 × ℝ≥0 => ((p.2 : ℝ), p.1)) (by fun_prop)
  refine h1.continuousAt.congr ?_
  have hU : ∀ᶠ p : ℝ≥0 × ℝ≥0 in 𝓝 (r₀, u₀), (p.2 : ℝ) < T :=
    (NNReal.continuous_coe.comp continuous_snd).continuousAt.eventually_lt continuousAt_const (by simp [hT])
  filter_upwards [hU] with p hp
  exact (pwzH_eq_Mt_clamp hd p.2.coe_nonneg hp.le p.1.coe_nonneg w).symm

/-- `u ↦ Λ_u(w)` in terms of `pwzH`: `∫_0^u K_d(u - v) dw_v = w(u) - ∫_0^u H_d(u - v) dw_v`, for every `w`. -/
lemma Lam_eq_sub_pwzH (hd : 3 ≤ d) (u : ℝ) (w : C(ℝ, ℝ)) : Lam d u w = w u - pwzH d 0 u w := by
  simp only [Lam, pwzH, Hd_zero hd, one_mul, zero_add, sub_sub_cancel]

theorem continuous_Lam (hd : 3 ≤ d) (w : C(ℝ, ℝ)) : Continuous fun u : ℝ≥0 => Lam d u w := by
  simp only [Lam_eq_sub_pwzH hd]
  refine (w.continuous.comp NNReal.continuous_coe).sub ?_
  exact (continuous_pwzH_joint hd w).comp (f := fun u : ℝ≥0 => ((0 : ℝ≥0), u)) (by fun_prop)

lemma measurable_pwzH (d : ℕ) (r u : ℝ) : Measurable fun w : C(ℝ, ℝ) => pwzH d r u w := by
  have hm : Measurable fun p : C(ℝ, ℝ) × ℝ => qd d (r + u - p.2) * p.1 p.2 :=
    (measurable_qd.comp (measurable_const.sub measurable_snd)).mul continuous_eval.measurable
  exact ((ContinuousMap.measurable_eval u).const_mul _).sub
    (LBMHigherDim.measurable_intervalIntegral_param (g := fun p : C(ℝ, ℝ) × ℝ => qd d (r + u - p.2) * p.1 p.2) hm u)

/-! ### The flows -/

/-- `r ↦ m(r + u) - pwzH d r u w`, as a continuous function of `r ≥ 0` (for `d ≥ 3`; the value is `0` for `d < 3`). -/
noncomputable def memFlow (d : ℕ) (u : ℝ≥0) (m : C(ℝ≥0, ℝ)) (w : C(ℝ, ℝ)) : C(ℝ≥0, ℝ) :=
  if hd : 3 ≤ d then
    ⟨fun r => m (r + u) - pwzH d r u w, (m.continuous.comp (by fun_prop)).sub
      ((continuous_pwzH_joint hd w).comp (f := fun r : ℝ≥0 => (r, u)) (by fun_prop))⟩
  else 0

/-- The flow of `(S, M)`: `(x + m(u) - m(0) + Λ_u(w), memFlow d u m w)`. -/
noncomputable def pairFlow (d : ℕ) (u : ℝ≥0) (p : ℝ × C(ℝ≥0, ℝ)) (w : C(ℝ, ℝ)) : ℝ × C(ℝ≥0, ℝ) :=
  (p.1 + p.2 u - p.2 0 + Lam d u w, memFlow d u p.2 w)

lemma memFlow_apply (hd : 3 ≤ d) (u : ℝ≥0) (m : C(ℝ≥0, ℝ)) (w : C(ℝ, ℝ)) (r : ℝ≥0) :
    memFlow d u m w r = m (r + u) - pwzH d r u w := by
  rw [memFlow, dite_eq_left hd]; rfl

@[simp] lemma pairFlow_fst (d : ℕ) (u : ℝ≥0) (p : ℝ × C(ℝ≥0, ℝ)) (w : C(ℝ, ℝ)) :
    (pairFlow d u p w).1 = p.1 + p.2 u - p.2 0 + Lam d u w := rfl

@[simp] lemma pairFlow_snd (d : ℕ) (u : ℝ≥0) (p : ℝ × C(ℝ≥0, ℝ)) (w : C(ℝ, ℝ)) :
    (pairFlow d u p w).2 = memFlow d u p.2 w := rfl

/-- The flow reads the noise on `[0, u]` only. -/
lemma memFlow_congr {u : ℝ≥0} {w w' : C(ℝ, ℝ)} (h : ∀ v ∈ Icc (0 : ℝ) u, w v = w' v) (m : C(ℝ≥0, ℝ)) :
    memFlow d u m w = memFlow d u m w' := by
  by_cases hd : 3 ≤ d
  · ext r
    rw [memFlow_apply hd, memFlow_apply hd, pwzH_congr u.coe_nonneg h]
  · simp only [memFlow, dite_eq_right hd]

lemma pairFlow_congr {u : ℝ≥0} {w w' : C(ℝ, ℝ)} (h : ∀ v ∈ Icc (0 : ℝ) u, w v = w' v) (p : ℝ × C(ℝ≥0, ℝ)) :
    pairFlow d u p w = pairFlow d u p w' := by
  simp only [pairFlow, memFlow_congr h, Lam_congr u.coe_nonneg h]

/-- `(u, r) ↦ memFlow d u m w r` is continuous. -/
theorem continuous_memFlow_joint (d : ℕ) (m : C(ℝ≥0, ℝ)) (w : C(ℝ, ℝ)) :
    Continuous fun p : ℝ≥0 × ℝ≥0 => memFlow d p.1 m w p.2 := by
  by_cases hd : 3 ≤ d
  · simp only [memFlow_apply hd]
    exact (m.continuous.comp (by fun_prop)).sub
      ((continuous_pwzH_joint hd w).comp (f := fun p : ℝ≥0 × ℝ≥0 => (p.2, p.1)) (by fun_prop))
  · simp only [memFlow, dite_eq_right hd, ContinuousMap.zero_apply]
    exact continuous_const

/-- The flow is jointly measurable in the initial profile and the noise. -/
theorem measurable_memFlow (d : ℕ) (u : ℝ≥0) : Measurable fun p : C(ℝ≥0, ℝ) × C(ℝ, ℝ) => memFlow d u p.1 p.2 := by
  by_cases hd : 3 ≤ d
  · refine ContinuousMap.measurable_iff_eval.2 fun r => ?_
    simp only [memFlow_apply hd]
    exact ((ContinuousMap.measurable_eval (r + u)).comp measurable_fst).sub
      ((measurable_pwzH d r u).comp measurable_snd)
  · simp only [memFlow, dite_eq_right hd]
    exact measurable_const

theorem measurable_pairFlow (d : ℕ) (u : ℝ≥0) :
    Measurable fun p : (ℝ × C(ℝ≥0, ℝ)) × C(ℝ, ℝ) => pairFlow d u p.1 p.2 := by
  have hx : Measurable fun p : (ℝ × C(ℝ≥0, ℝ)) × C(ℝ, ℝ) => p.1.1 := measurable_fst.comp measurable_fst
  have hm : Measurable fun p : (ℝ × C(ℝ≥0, ℝ)) × C(ℝ, ℝ) => p.1.2 := measurable_snd.comp measurable_fst
  refine Measurable.prodMk ?_ ((measurable_memFlow d u).comp (hm.prodMk measurable_snd))
  exact ((hx.add ((ContinuousMap.measurable_eval u).comp hm)).sub ((ContinuousMap.measurable_eval 0).comp hm)).add
    ((measurable_Lam (d := d) (u : ℝ)).comp measurable_snd)

/-! ### The kernels -/

/-- The law of the increments after time `0` of a two-sided Brownian motion (flat on `(-∞, 0]`). -/
noncomputable def futWienerLaw : Measure C(ℝ, ℝ) := twoSidedWienerLaw.map (futAt 0)

instance : IsProbabilityMeasure futWienerLaw :=
  (Measure.isProbabilityMeasure_map_iff (measurable_futAt 0).aemeasurable).2 inferInstance

/-- `κ_u(m)`: the law of `memFlow d u m` under `futWienerLaw`. -/
noncomputable def memKernel (d : ℕ) (u : ℝ≥0) : Kernel C(ℝ≥0, ℝ) C(ℝ≥0, ℝ) :=
  (Kernel.id ×ₖ Kernel.const C(ℝ≥0, ℝ) futWienerLaw).map fun p => memFlow d u p.1 p.2

/-- `κ'_u(x, m)`: the law of `pairFlow d u (x, m)` under `futWienerLaw`. -/
noncomputable def pairKernel (d : ℕ) (u : ℝ≥0) : Kernel (ℝ × C(ℝ≥0, ℝ)) (ℝ × C(ℝ≥0, ℝ)) :=
  (Kernel.id ×ₖ Kernel.const (ℝ × C(ℝ≥0, ℝ)) futWienerLaw).map fun p => pairFlow d u p.1 p.2

/-- `κ_u` is a Markov kernel. -/
instance isMarkovKernel_memKernel (d : ℕ) (u : ℝ≥0) : IsMarkovKernel (memKernel d u) :=
  Kernel.IsMarkovKernel.map _ (measurable_memFlow d u)

instance isMarkovKernel_pairKernel (d : ℕ) (u : ℝ≥0) : IsMarkovKernel (pairKernel d u) :=
  Kernel.IsMarkovKernel.map _ (measurable_pairFlow d u)

lemma measurable_memFlow_right (d : ℕ) (u : ℝ≥0) (m : C(ℝ≥0, ℝ)) : Measurable (memFlow d u m) :=
  (measurable_memFlow d u).comp (measurable_const.prodMk measurable_id)

lemma measurable_pairFlow_right (d : ℕ) (u : ℝ≥0) (p : ℝ × C(ℝ≥0, ℝ)) : Measurable (pairFlow d u p) :=
  (measurable_pairFlow d u).comp (measurable_const.prodMk measurable_id)

/-- The kernel is the law of the flow. -/
theorem memKernel_apply (d : ℕ) (u : ℝ≥0) (m : C(ℝ≥0, ℝ)) : memKernel d u m = futWienerLaw.map (memFlow d u m) := by
  rw [memKernel, Kernel.map_apply _ (measurable_memFlow d u), Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    Measure.dirac_prod, Measure.map_map (measurable_memFlow d u) measurable_prodMk_left]
  rfl

theorem pairKernel_apply (d : ℕ) (u : ℝ≥0) (p : ℝ × C(ℝ≥0, ℝ)) :
    pairKernel d u p = futWienerLaw.map (pairFlow d u p) := by
  rw [pairKernel, Kernel.map_apply _ (measurable_pairFlow d u), Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    Measure.dirac_prod, Measure.map_map (measurable_pairFlow d u) measurable_prodMk_left]
  rfl

/-! ### The law of the noise -/

lemma futAt_eq_futAt_zero_pathShift (t : ℝ) (ω : C(ℝ, ℝ)) : futAt t ω = futAt 0 (pathShift t ω) := by
  ext v
  show ω (t + max v 0) - ω t = (ω (t + (0 + max v 0)) - ω t) - (ω (t + 0) - ω t)
  simp

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : Ω → C(ℝ, ℝ)}

/-- The increments after `t` have the law `futWienerLaw`, for every `t`. -/
theorem map_futAt (hB : IsBMPath B P) (t : ℝ) : P.map (fun ω => futAt t (B ω)) = futWienerLaw := by
  have hS := hB.pathShift t
  simp only [futAt_eq_futAt_zero_pathShift t]
  rw [futWienerLaw, ← Measure.map_id (μ := twoSidedWienerLaw), ← hS.map_eq isBMPath_id,
    Measure.map_map (measurable_futAt 0) hS.measurable]
  rfl

/-- The laws of the solutions started from a fixed state, for any Brownian motion. -/
theorem map_memFlow (hB : IsBMPath B P) (u : ℝ≥0) (m : C(ℝ≥0, ℝ)) :
    P.map (fun ω => memFlow d u m (futAt 0 (B ω))) = memKernel d u m := by
  rw [memKernel_apply, ← map_futAt hB 0,
    Measure.map_map (g := memFlow d u m) (f := fun ω => futAt 0 (B ω)) (measurable_memFlow_right d u m)
      ((measurable_futAt 0).comp hB.measurable)]
  rfl

theorem map_pairFlow (hB : IsBMPath B P) (u : ℝ≥0) (p : ℝ × C(ℝ≥0, ℝ)) :
    P.map (fun ω => pairFlow d u p (futAt 0 (B ω))) = pairKernel d u p := by
  rw [pairKernel_apply, ← map_futAt hB 0,
    Measure.map_map (g := pairFlow d u p) (f := fun ω => futAt 0 (B ω)) (measurable_pairFlow_right d u p)
      ((measurable_futAt 0).comp hB.measurable)]
  rfl

end OddDimQuantumCones.Mm
