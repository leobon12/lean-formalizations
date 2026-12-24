import GMCTilings.Field.MovingAverageLaw
import LBMHigherDim.Frozen.CopyIsBMPath
import LBMHigherDim.Frozen.CopyQd
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Proof of Corollary 7.4

`E[S_t²] = phiMA d |t|`, and `|phiMA d τ - τ| ≤ max ρ 1` for `τ ≥ 0`: the derivative of `phiMA d τ - τ` is
`-2 (1 - maA d τ)`, which lies between `-2 max(ρ,1) e^{-2τ}` and `0`; compare by monotonicity (no integral over `τ` is needed).
The bound holds for every `t`, not only as `|t| → ∞`. The paper expands `S_t = B_t + Z_t - Z_0` (Proposition 4.4) instead.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Asymptotics Set GMCTilings

namespace OddDimQuantumCones.Br

variable {d : ℕ}

/-- `1 - max(ρ,1) e^{-2v} ≤ K_d(v)` for `v ≥ 0`. -/
theorem one_sub_le_Kd {v : ℝ} (hv : 0 ≤ v) : 1 - max (rhoD d) 1 * Real.exp (-2 * v) ≤ Kd d v := by
  have h1 : Real.exp (-2 * v) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
  have h0 := Real.exp_pos (-2 * v)
  unfold Kd
  rcases le_total 1 (rhoD d) with h | h
  · rw [max_eq_left h]
    have := one_add_mul_self_le_rpow_one_add (s := -Real.exp (-2 * v)) (by linarith) h
    rw [← sub_eq_add_neg] at this
    linarith
  · rw [max_eq_right h, one_mul]
    exact Real.self_le_rpow_of_le_one (by linarith) (by linarith) h

theorem maA_le_one (hd : 3 ≤ d) {τ : ℝ} (hτ : 0 ≤ τ) : maA d τ ≤ 1 := by
  rw [← integral_qd hd]
  refine setIntegral_mono_on (integrableOn_qd_mul_Kd_add hd hτ) (integrableOn_qd hd) measurableSet_Ioi fun u hu => ?_
  have hu0 : (0 : ℝ) < u := hu
  exact mul_le_of_le_one_right (qd_pos hd hu0).le (Kd_le_one hd (by linarith))

theorem one_sub_le_maA (hd : 3 ≤ d) {τ : ℝ} (hτ : 0 ≤ τ) : 1 - max (rhoD d) 1 * Real.exp (-2 * τ) ≤ maA d τ := by
  have h : ∫ u in Ioi (0 : ℝ), qd d u * (1 - max (rhoD d) 1 * Real.exp (-2 * τ)) =
      1 - max (rhoD d) 1 * Real.exp (-2 * τ) := by rw [integral_mul_const, integral_qd hd, one_mul]
  rw [← h]
  refine setIntegral_mono_on ((integrableOn_qd hd).mul_const _) (integrableOn_qd_mul_Kd_add hd hτ)
    measurableSet_Ioi fun u hu => ?_
  have hu0 : (0 : ℝ) < u := hu
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (one_sub_le_Kd (by linarith))) (qd_pos hd hu0).le
  have h2 : Real.exp (-2 * (u + τ)) ≤ Real.exp (-2 * τ) := Real.exp_le_exp.2 (by linarith)
  have h3 : (0 : ℝ) ≤ max (rhoD d) 1 := zero_le_one.trans (le_max_right _ _)
  linarith [mul_le_mul_of_nonneg_left h2 h3]

/-- The variance function differs from `τ` by at most `max ρ 1`, `ρ = (d - 2)/2`. -/
theorem abs_phiMA_sub_self_le (hd : 3 ≤ d) {τ : ℝ} (hτ : 0 ≤ τ) : |phiMA d τ - τ| ≤ max (rhoD d) 1 := by
  have hc := continuous_phiMA hd
  have hder : ∀ x : ℝ, 0 < x → HasDerivAt (fun x => phiMA d x - x) (maPsi d x - 1) x := fun x hx =>
    (hasDerivAt_phiMA hd hx).sub (hasDerivAt_id' x)
  have hexp : ∀ x : ℝ, HasDerivAt (fun x => max (rhoD d) 1 * Real.exp (-2 * x))
      (-2 * (max (rhoD d) 1 * Real.exp (-2 * x))) x := fun x => by
    have h0 : HasDerivAt (fun x : ℝ => -2 * x) (-2) x := by simpa using (hasDerivAt_id' x).const_mul (-2 : ℝ)
    exact (h0.exp.const_mul (max (rhoD d) 1)).congr_deriv (by ring)
  have h1 : AntitoneOn (fun x => phiMA d x - x) (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (by fun_prop) ?_ ?_ <;> rw [interior_Ici] <;> intro x hx
    · exact (hder x hx).differentiableAt.differentiableWithinAt
    · rw [(hder x hx).deriv]
      have := maA_le_one hd (le_of_lt hx)
      unfold maPsi; linarith
  have h2 : MonotoneOn (fun x => phiMA d x - x - max (rhoD d) 1 * Real.exp (-2 * x)) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) ?_ ?_ <;> rw [interior_Ici] <;> intro x hx
    · exact ((hder x hx).sub (hexp x)).differentiableAt.differentiableWithinAt
    · have hk : deriv (fun x => phiMA d x - x - max (rhoD d) 1 * Real.exp (-2 * x)) x =
          maPsi d x - 1 - -2 * (max (rhoD d) 1 * Real.exp (-2 * x)) := ((hder x hx).sub (hexp x)).deriv
      rw [hk]
      have := one_sub_le_maA hd (le_of_lt hx)
      unfold maPsi; linarith
  have e1 := h1 (mem_Ici.2 le_rfl) (mem_Ici.2 hτ) hτ
  have e2 := h2 (mem_Ici.2 le_rfl) (mem_Ici.2 hτ) hτ
  simp only [phiMA_zero, mul_zero, Real.exp_zero, mul_one, sub_zero, zero_sub] at e1 e2
  have h3 : (0 : ℝ) ≤ max (rhoD d) 1 := zero_le_one.trans (le_max_right _ _)
  have h4 : 0 ≤ max (rhoD d) 1 * Real.exp (-2 * τ) := mul_nonneg h3 (Real.exp_pos _).le
  rw [abs_le]; constructor <;> linarith

/-- The second moment of the moving average: `E[S_t²] = phiMA d |t|`. -/
theorem integral_Sd_sq (hd : 3 ≤ d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : Ω → C(ℝ, ℝ)}
    (hB : GMCTilings.IsBMPath B P) (t : ℝ) : ∫ ω, Sd d (B ω) t ^ 2 ∂P = phiMA d |t| := by
  have hv := variance_Sd_sub hd hB t 0
  simp only [Sd_zero, sub_zero] at hv
  have hm : Measurable fun ω => Sd d (B ω) t := (measurable_Sd_eval d t).comp hB.measurable
  rw [← hv, variance_of_integral_eq_zero hm.aemeasurable (integral_Sd hd hB t)]

/-- Corollary 7.4 with an explicit constant, for every `t`. -/
theorem abs_secondMoment_sub_le (hd : 3 ≤ d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : Ω → C(ℝ, ℝ)}
    (hB : GMCTilings.IsBMPath B P) (t : ℝ) :
    abs ((∫ ω, Sd d (B ω) t ^ 2 ∂P) - |t|) ≤ max (rhoD d) 1 := by
  rw [integral_Sd_sq hd hB]; exact abs_phiMA_sub_self_le hd (abs_nonneg t)

/-- **Corollary 7.4**: `E[S_t²] - |t| = O(1)` as `|t| → ∞`. -/
theorem corollary74 (d : ℕ) (hd : 2 < d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : Ω → C(ℝ, ℝ)} (hB : LBMHigherDim.Copy.IsBMPath B P) :
    (fun t : ℝ => (∫ ω, (∫ x in Set.Ioi (0 : ℝ), LBMHigherDim.Copy.qd d x * (B ω (t - x) - B ω (-x))) ^ 2 ∂P) - |t|)
      =O[Filter.cocompact ℝ] (fun _ => (1 : ℝ)) := by
  have hB' : GMCTilings.IsBMPath B P := ⟨hB.measurable, hB.gaussian, hB.centered, hB.zero, hB.covariance_eq⟩
  refine IsBigO.of_bound (max (rhoD d) 1) (Filter.Eventually.of_forall fun t => ?_)
  rw [norm_one, mul_one, Real.norm_eq_abs]
  exact abs_secondMoment_sub_le hd hB' t

end OddDimQuantumCones.Br
