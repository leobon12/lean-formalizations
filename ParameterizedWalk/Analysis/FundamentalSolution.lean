import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import BouRabeeGwynne.CoordinateLaplacian

/-!
# The fundamental solution of `-Δ` on `ℝ^d`

Paper (blueprint) Convention 9.0(b): `Γ(z) = Γ_d(|z|)` with `Γ_d(r) = r^{2-d}/((d-2)σ_d)` for `d ≥ 3`
and `Γ_2(r) = -(1/2π) log r`, where `σ_d` is the area of the unit sphere.

We write everything in terms of the *squared* radius: `Γ(z) = F(‖z‖²)` with the profile
`F = newtonProfile d`, `F(s) = -log s/(2σ₂)` (`d = 2`) and `F(s) = s^{(2-d)/2}/((d-2)σ_d)` (`d ≥ 3`).
Both cases have the same derivatives `F'(s) = -s^{-d/2}/(2σ_d)` and `F''(s) = d s^{-d/2-1}/(4σ_d)`
(`newtonProfileDeriv`, `newtonProfileDeriv2`).  The central computation is the Laplacian of the
two-parameter family `x ↦ F(c‖x - p‖² + e)`:
`Δ = -(d c e/σ_d) (c‖x - p‖² + e)^{-d/2-1}` (`laplacian_newtonProfile_comp`). It covers
* the fundamental solution itself (`c = 1`, `e = 0`): harmonic off the pole;
* its smooth regularisation `Γ^ε(x) = F(‖x‖² + ε²)` (`c = 1`, `e = ε²`), with `-ΔΓ^ε = ψ_ε > 0`;
* the Kelvin-reflected term of the Green function of a ball (`e = 0`), see `BallGreen.lean`.

Main declarations: `unitSphereArea`, `newtonProfile`, `fundamentalSolution`, `regularizedFundamental`,
`fundamentalGradient`, `hasFDerivAt_newtonProfile_comp`, `laplacian_newtonProfile_comp`,
`isHarmonicOn_fundamentalSolution_sub`.
-/

open MeasureTheory Metric Filter Set
open scoped InnerProductSpace Topology ContDiff
open InnerProductSpace Laplacian

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-! ### The constant `σ_d` -/

/-- `σ_d`, the surface area of the unit sphere of `ℝ^d`, defined as `d · vol(B₁(0))`
(Paper Convention 9.0). -/
noncomputable def unitSphereArea (d : ℕ) : ℝ := d * volume.real (ball (0 : Euc d) 1)

theorem volume_real_unitBall_pos : 0 < volume.real (ball (0 : Euc d) 1) := by
  rw [Measure.real]
  exact ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne

theorem unitSphereArea_pos (hd : 1 ≤ d) : 0 < unitSphereArea d :=
  mul_pos (by exact_mod_cast hd) volume_real_unitBall_pos

/-! ### The radial profile `F` -/

/-- The fundamental solution as a function of the squared radius `s = ‖x‖²`:
`F(s) = -log s/(2σ₂)` if `d = 2`, `F(s) = s^{(2-d)/2}/((d-2)σ_d)` otherwise (Paper Convention 9.0(b)). -/
noncomputable def newtonProfile (d : ℕ) (s : ℝ) : ℝ :=
  if d = 2 then -Real.log s / (2 * unitSphereArea d)
  else s ^ ((2 - (d : ℝ)) / 2) / (((d : ℝ) - 2) * unitSphereArea d)

/-- `F'(s) = -s^{-d/2}/(2σ_d)` (both cases). -/
noncomputable def newtonProfileDeriv (d : ℕ) (s : ℝ) : ℝ :=
  -(s ^ (-(d : ℝ) / 2)) / (2 * unitSphereArea d)

/-- `F''(s) = d s^{-d/2-1}/(4σ_d)`. -/
noncomputable def newtonProfileDeriv2 (d : ℕ) (s : ℝ) : ℝ :=
  (d : ℝ) * s ^ (-(d : ℝ) / 2 - 1) / (4 * unitSphereArea d)

theorem newtonProfile_two : newtonProfile 2 = fun s => -Real.log s / (2 * unitSphereArea 2) := by
  funext s; simp [newtonProfile]

theorem newtonProfile_of_ne_two (h : d ≠ 2) :
    newtonProfile d = fun s => s ^ ((2 - (d : ℝ)) / 2) / (((d : ℝ) - 2) * unitSphereArea d) := by
  funext s; simp [newtonProfile, h]

theorem hasDerivAt_newtonProfile (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (newtonProfile d) (newtonProfileDeriv d s) s := by
  have hσ := unitSphereArea_pos (d := d) (by omega)
  by_cases h2 : d = 2
  · subst h2
    rw [newtonProfile_two]
    refine (((Real.hasDerivAt_log hs.ne').neg).div_const (2 * unitSphereArea 2)).congr_deriv ?_
    unfold newtonProfileDeriv
    rw [show -((2 : ℕ) : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
  · rw [newtonProfile_of_ne_two h2]
    refine ((Real.hasDerivAt_rpow_const (p := (2 - (d : ℝ)) / 2) (Or.inl hs.ne')).div_const
      (((d : ℝ) - 2) * unitSphereArea d)).congr_deriv ?_
    have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast (show 3 ≤ d by omega)
    unfold newtonProfileDeriv
    rw [show (2 - (d : ℝ)) / 2 - 1 = -(d : ℝ) / 2 by ring]
    have hd2 : (d : ℝ) - 2 ≠ 0 := by linarith
    field_simp
    ring

theorem hasDerivAt_newtonProfileDeriv {s : ℝ} (hs : 0 < s) :
    HasDerivAt (newtonProfileDeriv d) (newtonProfileDeriv2 d s) s := by
  have := ((Real.hasDerivAt_rpow_const (p := -(d : ℝ) / 2) (Or.inl hs.ne')).neg).div_const
    (2 * unitSphereArea d)
  refine this.congr_deriv ?_
  unfold newtonProfileDeriv2
  rw [show -(d : ℝ) / 2 - 1 = -(d : ℝ) / 2 - 1 from rfl]
  ring

theorem contDiffAt_newtonProfile (hd : 2 ≤ d) {n : WithTop ℕ∞} {s : ℝ} (hs : 0 < s) :
    ContDiffAt ℝ n (newtonProfile d) s := by
  by_cases h2 : d = 2
  · subst h2
    rw [newtonProfile_two]
    exact ((Real.contDiffAt_log.2 hs.ne').neg).div_const _
  · rw [newtonProfile_of_ne_two h2]
    exact (Real.contDiffAt_rpow_const_of_ne hs.ne').div_const _

theorem continuousAt_newtonProfile (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) :
    ContinuousAt (newtonProfile d) s :=
  (hasDerivAt_newtonProfile hd hs).continuousAt

theorem newtonProfileDeriv_neg (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) : newtonProfileDeriv d s < 0 := by
  unfold newtonProfileDeriv
  have := unitSphereArea_pos hd
  have := Real.rpow_pos_of_pos hs (-(d : ℝ) / 2)
  rw [neg_div]
  exact neg_lt_zero.2 (by positivity)

theorem newtonProfileDeriv2_pos (hd : 1 ≤ d) {s : ℝ} (hs : 0 < s) : 0 < newtonProfileDeriv2 d s := by
  unfold newtonProfileDeriv2
  have := unitSphereArea_pos hd
  have := Real.rpow_pos_of_pos hs (-(d : ℝ) / 2 - 1)
  have : (0 : ℝ) < d := by exact_mod_cast hd
  positivity

/-- `F` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_newtonProfile (hd : 2 ≤ d) : StrictAntiOn (newtonProfile d) (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
  · exact fun s hs => (continuousAt_newtonProfile hd hs).continuousWithinAt
  · intro s hs
    rw [interior_Ioi] at hs
    rw [(hasDerivAt_newtonProfile hd hs).deriv]
    exact newtonProfileDeriv_neg (by omega) hs

/-! ### The family `x ↦ F(c‖x - p‖² + e)` -/

theorem hasFDerivAt_sq_norm_sub_comp (c e : ℝ) (p x : Euc d) :
    HasFDerivAt (fun y : Euc d => c * ‖y - p‖ ^ 2 + e) ((2 * c) • innerSL ℝ (x - p)) x := by
  have h1 := HasFDerivAt.norm_sq ((hasFDerivAt_id x).sub_const p)
  have h2 := (HasFDerivAt.const_mul h1 c).add_const e
  refine h2.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp [smul_eq_mul]
  ring

/-- Gradient of `x ↦ F(c‖x - p‖² + e)` where the argument is positive:
`∇ = 2c F'(c‖x-p‖² + e) (x - p)`. -/
theorem hasFDerivAt_newtonProfile_comp (hd : 2 ≤ d) (c e : ℝ) (p : Euc d) {x : Euc d}
    (hs : 0 < c * ‖x - p‖ ^ 2 + e) :
    HasFDerivAt (fun y => newtonProfile d (c * ‖y - p‖ ^ 2 + e))
      ((2 * c * newtonProfileDeriv d (c * ‖x - p‖ ^ 2 + e)) • innerSL ℝ (x - p)) x := by
  have := (hasDerivAt_newtonProfile hd hs).comp_hasFDerivAt x (hasFDerivAt_sq_norm_sub_comp c e p x)
  refine this.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp [smul_eq_mul]
  ring

theorem contDiffAt_newtonProfile_comp (hd : 2 ≤ d) {n : WithTop ℕ∞} (c e : ℝ) (p : Euc d)
    {x : Euc d} (hs : 0 < c * ‖x - p‖ ^ 2 + e) :
    ContDiffAt ℝ n (fun y => newtonProfile d (c * ‖y - p‖ ^ 2 + e)) x := by
  have hq : ContDiffAt ℝ n (fun y : Euc d => c * ‖y - p‖ ^ 2 + e) x :=
    ((contDiffAt_const.mul ((contDiff_norm_sq ℝ).contDiffAt.comp x
      (contDiffAt_id.sub contDiffAt_const))).add contDiffAt_const)
  exact (contDiffAt_newtonProfile hd hs).comp x hq

theorem isOpen_quad_pos (c e : ℝ) (p : Euc d) : IsOpen {y : Euc d | 0 < c * ‖y - p‖ ^ 2 + e} :=
  isOpen_lt continuous_const (by fun_prop)

theorem contDiffOn_newtonProfile_comp (hd : 2 ≤ d) {n : WithTop ℕ∞} (c e : ℝ) (p : Euc d) :
    ContDiffOn ℝ n (fun y => newtonProfile d (c * ‖y - p‖ ^ 2 + e))
      {y : Euc d | 0 < c * ‖y - p‖ ^ 2 + e} :=
  fun _ hy => (contDiffAt_newtonProfile_comp hd c e p hy).contDiffWithinAt

/-- Laplacian of `x ↦ F(c‖x - p‖² + e)` where the argument `s = c‖x - p‖² + e` is positive:
`Δ = 4c² F''(s) ‖x - p‖² + 2cd F'(s) = -(d c e / σ_d) s^{-d/2-1}`. -/
theorem laplacian_newtonProfile_comp (hd : 2 ≤ d) (c e : ℝ) (p : Euc d) {x : Euc d}
    (hs : 0 < c * ‖x - p‖ ^ 2 + e) :
    Δ (fun y => newtonProfile d (c * ‖y - p‖ ^ 2 + e)) x =
      -((d : ℝ) * c * e / unitSphereArea d) * (c * ‖x - p‖ ^ 2 + e) ^ (-(d : ℝ) / 2 - 1) := by
  have hWo : IsOpen {y : Euc d | 0 < c * ‖y - p‖ ^ 2 + e} := isOpen_quad_pos c e p
  have hC : ContDiffOn ℝ 2 (fun y => newtonProfile d (c * ‖y - p‖ ^ 2 + e))
      {y : Euc d | 0 < c * ‖y - p‖ ^ 2 + e} := contDiffOn_newtonProfile_comp hd c e p
  rw [laplacian_eq_sum_coordinate_second hWo hC hs]
  set b := EuclideanSpace.basisFun (Fin d) ℝ
  set s := c * ‖x - p‖ ^ 2 + e with hs_def
  have hterm : ∀ i : Fin d,
      (fderiv ℝ (fun y => (fderiv ℝ (fun y => newtonProfile d (c * ‖y - p‖ ^ 2 + e)) y) (b i)) x)
        (b i) = 4 * c ^ 2 * newtonProfileDeriv2 d s * ⟪b i, x - p⟫_ℝ ^ 2 +
          2 * c * newtonProfileDeriv d s := by
    intro i
    have hk : (fun y => (fderiv ℝ (fun y => newtonProfile d (c * ‖y - p‖ ^ 2 + e)) y) (b i)) =ᶠ[𝓝 x]
        fun y => 2 * c * newtonProfileDeriv d (c * ‖y - p‖ ^ 2 + e) * ⟪b i, y - p⟫_ℝ := by
      filter_upwards [hWo.mem_nhds hs] with y hy
      rw [(hasFDerivAt_newtonProfile_comp hd c e p hy).fderiv]
      simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul]
      rw [real_inner_comm]
    rw [hk.fderiv_eq]
    have hφ : HasFDerivAt (fun y => 2 * c * newtonProfileDeriv d (c * ‖y - p‖ ^ 2 + e))
        ((2 * c) • (newtonProfileDeriv2 d s • ((2 * c) • innerSL ℝ (x - p)))) x :=
      ((hasDerivAt_newtonProfileDeriv hs).comp_hasFDerivAt x
        (hasFDerivAt_sq_norm_sub_comp c e p x)).const_mul (2 * c)
    have hl : HasFDerivAt (fun y : Euc d => ⟪b i, y - p⟫_ℝ) (innerSL ℝ (b i)) x := by
      have := (innerSL ℝ (b i)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const p)
      refine this.congr_fderiv ?_
      exact ContinuousLinearMap.ext fun v => by simp
    have hm : HasFDerivAt
        (fun y => 2 * c * newtonProfileDeriv d (c * ‖y - p‖ ^ 2 + e) * ⟪b i, y - p⟫_ℝ) _ x :=
      hφ.mul hl
    rw [hm.fderiv]
    simp [smul_eq_mul, real_inner_comm]
    simp only [← hs_def, inner_sub_left]
    ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hsum : ∑ i : Fin d, ⟪b i, x - p⟫_ℝ ^ 2 = ‖x - p‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner (x - p) (x - p)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm (x - p) (b i)]
    ring
  rw [hsum]
  have hσ := unitSphereArea_pos (d := d) (by omega)
  have key : s ^ (-(d : ℝ) / 2) = s ^ (-(d : ℝ) / 2 - 1) * s := by
    rw [← Real.rpow_add_one hs.ne']
    ring_nf
  unfold newtonProfileDeriv2 newtonProfileDeriv
  rw [key, nsmul_eq_mul, hs_def]
  field_simp
  ring

theorem isHarmonicOn_newtonProfile_comp (hd : 2 ≤ d) (c : ℝ) (p : Euc d) :
    IsHarmonicOn (fun y => newtonProfile d (c * ‖y - p‖ ^ 2 + 0))
      {y : Euc d | 0 < c * ‖y - p‖ ^ 2 + 0} := by
  refine ⟨contDiffOn_newtonProfile_comp hd c 0 p, fun x hx => ?_⟩
  rw [laplacian_newtonProfile_comp hd c 0 p hx]
  simp

/-! ### The fundamental solution and its regularisation -/

/-- The fundamental solution `Γ(x) = Γ_d(‖x‖) = F(‖x‖²)` of `-Δ` on `ℝ^d`
(Paper Convention 9.0(b)); the value `Γ(0) = F(0) = 0` is a junk value. -/
noncomputable def fundamentalSolution (d : ℕ) (x : Euc d) : ℝ := newtonProfile d (‖x‖ ^ 2)

/-- The smooth regularisation `Γ^ε(x) = F(‖x‖² + ε²)` of the fundamental solution. -/
noncomputable def regularizedFundamental (d : ℕ) (ε : ℝ) (x : Euc d) : ℝ :=
  newtonProfile d (‖x‖ ^ 2 + ε ^ 2)

/-- The gradient `∇Γ(x) = -x/(σ_d ‖x‖^d)` of the fundamental solution (junk value `0` at `0`). -/
noncomputable def fundamentalGradient (d : ℕ) (x : Euc d) : Euc d :=
  (-(‖x‖ ^ d)⁻¹ / unitSphereArea d) • x

/-- `-ΔΓ^ε = ψ_ε`, `ψ_ε(x) = d ε² (‖x‖² + ε²)^{-d/2-1}/σ_d`, a smooth positive mollifier of total
mass one (`integral_regularizedLaplacian`). -/
noncomputable def regularizedLaplacian (d : ℕ) (ε : ℝ) (x : Euc d) : ℝ :=
  (d : ℝ) * ε ^ 2 / unitSphereArea d * (‖x‖ ^ 2 + ε ^ 2) ^ (-(d : ℝ) / 2 - 1)

theorem fundamentalSolution_sub_comm (x y : Euc d) :
    fundamentalSolution d (x - y) = fundamentalSolution d (y - x) := by
  simp [fundamentalSolution, norm_sub_rev]

theorem fundamentalSolution_neg (x : Euc d) : fundamentalSolution d (-x) = fundamentalSolution d x := by
  simp [fundamentalSolution]

theorem fundamentalSolution_sub_eq (p : Euc d) :
    (fun x => fundamentalSolution d (x - p)) = fun y => newtonProfile d (1 * ‖y - p‖ ^ 2 + 0) := by
  funext y; simp [fundamentalSolution]

theorem regularizedFundamental_sub_eq (ε : ℝ) (p : Euc d) :
    (fun x => regularizedFundamental d ε (x - p)) =
      fun y => newtonProfile d (1 * ‖y - p‖ ^ 2 + ε ^ 2) := by
  funext y; simp [regularizedFundamental]

theorem sq_rpow_neg_half {t : ℝ} (ht : 0 ≤ t) : (t ^ 2) ^ (-(d : ℝ) / 2) = (t ^ d)⁻¹ := by
  rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht, ← Real.rpow_natCast t d, ← Real.rpow_neg ht]
  congr 1
  push_cast
  ring

theorem two_mul_newtonProfileDeriv_sq {t : ℝ} (ht : 0 ≤ t) :
    2 * newtonProfileDeriv d (t ^ 2) = -(t ^ d)⁻¹ / unitSphereArea d := by
  unfold newtonProfileDeriv
  rw [sq_rpow_neg_half ht]
  have : (2 : ℝ) ≠ 0 := two_ne_zero
  field_simp

/-- `Γ(· - p)` is differentiable off `p` with gradient `∇Γ(x - p)`. -/
theorem hasFDerivAt_fundamentalSolution_sub (hd : 2 ≤ d) (p : Euc d) {x : Euc d} (hx : x ≠ p) :
    HasFDerivAt (fun y => fundamentalSolution d (y - p))
      (innerSL ℝ (fundamentalGradient d (x - p))) x := by
  rw [fundamentalSolution_sub_eq]
  have hs : 0 < 1 * ‖x - p‖ ^ 2 + 0 := by
    have : 0 < ‖x - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
    positivity
  refine (hasFDerivAt_newtonProfile_comp hd 1 0 p hs).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [one_mul, add_zero, FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul,
    fundamentalGradient, inner_smul_left, mul_one]
  rw [two_mul_newtonProfileDeriv_sq (norm_nonneg _)]
  simp

theorem hasFDerivAt_fundamentalSolution (hd : 2 ≤ d) {x : Euc d} (hx : x ≠ 0) :
    HasFDerivAt (fundamentalSolution d) (innerSL ℝ (fundamentalGradient d x)) x := by
  simpa using hasFDerivAt_fundamentalSolution_sub hd 0 hx

theorem contDiffAt_fundamentalSolution_sub (hd : 2 ≤ d) {n : WithTop ℕ∞} (p : Euc d) {x : Euc d}
    (hx : x ≠ p) : ContDiffAt ℝ n (fun y => fundamentalSolution d (y - p)) x := by
  rw [fundamentalSolution_sub_eq]
  refine contDiffAt_newtonProfile_comp hd 1 0 p ?_
  have : 0 < ‖x - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  positivity

/-- `Γ(· - p)` is harmonic on `ℝ^d ∖ {p}`. -/
theorem isHarmonicOn_fundamentalSolution_sub (hd : 2 ≤ d) (p : Euc d) :
    IsHarmonicOn (fun y => fundamentalSolution d (y - p)) {p}ᶜ := by
  rw [fundamentalSolution_sub_eq]
  have hset : ({p}ᶜ : Set (Euc d)) = {y : Euc d | 0 < 1 * ‖y - p‖ ^ 2 + 0} := by
    ext y
    simp only [mem_compl_iff, mem_singleton_iff, one_mul, add_zero, mem_ofPred_eq]
    constructor
    · intro h
      have : 0 < ‖y - p‖ := norm_pos_iff.2 (sub_ne_zero.2 h)
      positivity
    · intro h hyp
      subst hyp
      simp at h
  rw [hset]
  exact isHarmonicOn_newtonProfile_comp hd 1 p

theorem laplacian_fundamentalSolution (hd : 2 ≤ d) {x : Euc d} (hx : x ≠ 0) :
    Δ (fundamentalSolution d) x = 0 := by
  have := (isHarmonicOn_fundamentalSolution_sub hd (0 : Euc d)).2 x (by simpa using hx)
  simpa using this

theorem contDiff_regularizedFundamental_sub (hd : 2 ≤ d) {n : WithTop ℕ∞} {ε : ℝ} (hε : ε ≠ 0)
    (p : Euc d) : ContDiff ℝ n (fun y => regularizedFundamental d ε (y - p)) := by
  rw [regularizedFundamental_sub_eq]
  refine contDiff_iff_contDiffAt.2 fun x => contDiffAt_newtonProfile_comp hd 1 (ε ^ 2) p ?_
  have := pow_pos (abs_pos.2 hε) 2
  rw [sq_abs] at this
  positivity

/-- `-ΔΓ^ε(· - p) = ψ_ε(· - p)`. -/
theorem laplacian_regularizedFundamental_sub (hd : 2 ≤ d) {ε : ℝ} (hε : ε ≠ 0) (p x : Euc d) :
    Δ (fun y => regularizedFundamental d ε (y - p)) x = -regularizedLaplacian d ε (x - p) := by
  rw [regularizedFundamental_sub_eq]
  have hs : 0 < 1 * ‖x - p‖ ^ 2 + ε ^ 2 := by
    have := pow_pos (abs_pos.2 hε) 2
    rw [sq_abs] at this
    positivity
  rw [laplacian_newtonProfile_comp hd 1 (ε ^ 2) p hs, regularizedLaplacian]
  ring_nf

theorem regularizedLaplacian_pos (hd : 1 ≤ d) {ε : ℝ} (hε : ε ≠ 0) (x : Euc d) :
    0 < regularizedLaplacian d ε x := by
  unfold regularizedLaplacian
  have h1 := unitSphereArea_pos hd
  have h2 : 0 < ε ^ 2 := by positivity
  have h3 : (0 : ℝ) < d := by exact_mod_cast hd
  have h4 : 0 < ‖x‖ ^ 2 + ε ^ 2 := by positivity
  have := Real.rpow_pos_of_pos h4 (-(d : ℝ) / 2 - 1)
  positivity

theorem norm_fundamentalGradient (hd : 1 ≤ d) (x : Euc d) :
    ‖fundamentalGradient d x‖ = ‖x‖ / (‖x‖ ^ d * unitSphereArea d) := by
  have h1 := unitSphereArea_pos hd
  rw [fundamentalGradient, norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_inv,
    abs_of_nonneg (pow_nonneg (norm_nonneg x) d), abs_of_pos h1]
  field_simp

/-! ### The explicit formulas of Convention 9.0(b) -/

theorem unitSphereArea_two : unitSphereArea 2 = 2 * Real.pi := by
  unfold unitSphereArea
  rw [Measure.real, EuclideanSpace.volume_ball_fin_two]
  simp [Real.pi_pos.le]

/-- `Γ_2(x) = -(1/2π) log ‖x‖` (Paper Convention 9.0(b)). -/
theorem fundamentalSolution_two (x : Euc 2) :
    fundamentalSolution 2 x = -(1 / (2 * Real.pi)) * Real.log ‖x‖ := by
  rw [fundamentalSolution, newtonProfile_two, unitSphereArea_two]
  simp only
  rw [Real.log_pow]
  have := Real.pi_pos
  field_simp
  push_cast
  ring

/-- `Γ_d(x) = ‖x‖^{2-d}/((d-2)σ_d)` for `d ≥ 3` (Paper Convention 9.0(b); at `x = 0` both sides are `0`). -/
theorem fundamentalSolution_of_three_le (hd : 3 ≤ d) (x : Euc d) :
    fundamentalSolution d x = ‖x‖ ^ ((2 : ℝ) - d) / (((d : ℝ) - 2) * unitSphereArea d) := by
  rw [fundamentalSolution, newtonProfile_of_ne_two (by omega)]
  simp only
  congr 1
  rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg x)]
  congr 1
  push_cast
  ring

/-- `F > 0` on `(0, ∞)` for `d ≥ 3` (used for `G_B ≤ Γ`, Convention 9.0(d)(G3)). -/
theorem newtonProfile_pos (hd : 3 ≤ d) {s : ℝ} (hs : 0 < s) : 0 < newtonProfile d s := by
  rw [newtonProfile_of_ne_two (by omega)]
  have hσ := unitSphereArea_pos (d := d) (by omega)
  have : (0 : ℝ) < (d : ℝ) - 2 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have := Real.rpow_pos_of_pos hs ((2 - (d : ℝ)) / 2)
  positivity

end ParameterizedWalk
