import CriticalCase.MK.Killed.Lemma111
import CriticalCase.MK.Occupation.UnitWindow
import CriticalCase.MK.Filtration.HarmonicH0
import MinkowskiContent.Occupation.Martingale

/-!
# The sampled potential at δ = 0: (11.4), (11.5), the comparison with `c_m h₀` (packet OCC-A, part 1)

Source: MK §11, proof of Theorem 11.2 (l. 1595–1666), at `Q = γ`, `δ = 0`, `γ² = 2d`; blueprint `blueprint/MK-C.md` §C3
(twins of MinkowskiContent `Occupation/{Potential, Resolvent}.lean` with `h₀`, `R₀`, Lemma 11.1 at δ = 0 from KC-A).
Plan `planning/PACKETS-MK.md` packet OCC-A.

Throughout `m` is Borel with `|m(u)| ≤ A e^{−γu−η|u|}`; `q_T = qFun γ T m`, `Φ = potFun 0 γ ℓ q_T`
(`Φ(y) = ∫_0^∞ q_T(z) e^{γ(z−y)} G_{0,ℓ}(y,z) dz`), `F_T = fFun γ 0 γ ℓ T m = 1{y>0}(q_T + Φ)` and the new
`g_T = gFun0 γ ℓ T m = 1{y>0}(q_T + Φ − c_m h₀)` (the subcritical `gFun` uses `harmonicH γ δ`, junk at δ = 0).

* S3a `abs_potFun_le_crit`: `|Φ(y)| ≤ (4C₁/η) A h₀(y)`, `C₁ = c1Const 0 ℓ = 2√2/ℓ`;
* S3b `abs_potFun_sub_le_crit`: `|Φ(y) − c_m h₀(y)| ≤ C₄ A e^{−ρT} h₀(y)` for `T ≥ 4`, `0 ≤ y ≤ T/4`;
* node **`MK:thm11.2#potential-comparison`** `thm11_2_potential_comparison`;
* S3c / node **`MK:eq11.5`**: `abs_gFun0_le`, `lintegral_exp_mul_gFun0_sq_le`, `eq11_5`;
* (11.4) / node **`MK:eq11.4`**: the resolvent identity at δ = 0, `killedOpR_fFun_crit` (`P_ℓ F_T = F_T − q_T`),
  `killedOpR_gFun0` (`P_ℓ g_T = g_T − q_T`), `lintegral_potential_eq_tsum_crit`, `eq11_4`;
* node **`MK:thm11.2#sampled-potential-comparison`** `tsum_ite_killedOp_le_crit`;
* node **`MK:thm11.2#absolute-first-moments`** `lintegral_tsum_markVar_le_crit` (uniform in `T`), `ae_summable_markOcc_crit`,
  `integrable_occJW_crit`, and the unmarked generation sums `tsum_genSum_le_crit`.

Never used: `harmonicH γ 0`, `resolventR 0`, `greenConst 0`, `c5Const` (junk at δ = 0).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warn.classDefReducibility false

universe u

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)
open HigherDimLQGMetric (wnsSigma)
open MinkowskiContent.Killed (killedDens killedDriftDens sampledGreenOne sampledGreen poissonConst poissonRate
  killedDens_nonneg)
open MinkowskiContent.Filtration (height alive killedOp killedOpR stepVar occ survPath measurable_occ)
open MinkowskiContent.Occupation
open CriticalCase.Chaos (harmonicH0 harmonicH0_nonneg)
open CriticalCase.MK.Killed (resolventR0)

namespace CriticalCase.MK.Occupation

/-! ## Constants and the Green bound at δ = 0 -/

theorem c1Const_zero (ℓ : ℝ) : c1Const 0 ℓ = 2 * √2 / ℓ := by simp [c1Const]

theorem rhoRate_pos_crit {ℓ η : ℝ} (hℓ : 0 < ℓ) (hη : 0 < η) : 0 < rhoRate 0 ℓ η :=
  lt_min (by linarith) (by linarith [Killed.poissonRate_zero_pos hℓ])

theorem c0Rate_pos_crit {γ ℓ η : ℝ} (hγ : 0 < γ) (hℓ : 0 < ℓ) (hη : 0 < η) : 0 < c0Rate γ 0 ℓ η :=
  lt_min (rhoRate_pos_crit hℓ hη) (by linarith)

/-- `h₀ ≤ 1/γ`. -/
theorem harmonicH0_le_inv {γ : ℝ} (hγ : 0 < γ) (y : ℝ) : harmonicH0 γ y ≤ 1 / γ := by
  refine (Chaos.harmonicH0_le hγ y).trans (div_le_div_of_nonneg_right ?_ hγ.le)
  rw [Real.exp_le_one_iff]; norm_num

/-- `h₀(y) ≤ (2/γ) e^{−γy/2}` (all `y`; for `y < 0` the left side is negative). -/
theorem harmonicH0_le_exp_half {γ : ℝ} (hγ : 0 < γ) (y : ℝ) :
    harmonicH0 γ y ≤ 2 / γ * Real.exp (-(γ * y / 2)) := by
  rcases lt_or_ge y 0 with hy | hy
  · have : harmonicH0 γ y < 0 := mul_neg_of_neg_of_pos hy (Real.exp_pos _)
    have : 0 < 2 / γ * Real.exp (-(γ * y / 2)) := by positivity
    linarith
  set x := γ * y / 2 with hx
  have hx0 : 0 ≤ x := by positivity
  have h1 : x * Real.exp (-x) ≤ 1 := by
    have h2 : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    calc x * Real.exp (-x) ≤ Real.exp x * Real.exp (-x) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have e : harmonicH0 γ y = 2 / γ * (x * Real.exp (-x)) * Real.exp (-x) := by
    have e1 : Real.exp (-(γ * y)) = Real.exp (-x) * Real.exp (-x) := by
      rw [← Real.exp_add, hx]; ring_nf
    rw [harmonicH0, e1, hx]
    field_simp
  rw [e]
  calc 2 / γ * (x * Real.exp (-x)) * Real.exp (-x) ≤ 2 / γ * 1 * Real.exp (-x) := by gcongr
    _ = 2 / γ * Real.exp (-x) := by ring

/-- `e^{γy} h₀(y)² = y² e^{−γy} ≤ (8/γ²) e^{−γy/2}` (`y ≥ 0`). -/
theorem exp_mul_harmonicH0_sq_le {γ : ℝ} (hγ : 0 < γ) {y : ℝ} (hy : 0 ≤ y) :
    Real.exp (γ * y) * harmonicH0 γ y ^ 2 ≤ 8 / γ ^ 2 * Real.exp (-(γ * y / 2)) := by
  have e : Real.exp (γ * y) * harmonicH0 γ y ^ 2 = y ^ 2 * Real.exp (-(γ * y)) := by
    rw [harmonicH0, mul_pow, ← Real.exp_nat_mul, ← mul_assoc, mul_comm (Real.exp _) (y ^ 2), mul_assoc,
      ← Real.exp_add]
    congr 2; push_cast; ring
  rw [e]
  exact sq_mul_exp_neg_le hγ hy

/-- **G1 + Lemma 11.1 (a) at δ = 0**: `0 ≤ e^{γ(z−y)} G_{0,ℓ}(y,z) ≤ 2C₁ h₀(y) e^{γz}`. -/
theorem exp_mul_sampledGreenOne_le_crit {γ ℓ : ℝ} (hℓ : 0 < ℓ) {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    Real.exp (γ * (z - y)) * sampledGreenOne 0 ℓ y z ≤ 2 * c1Const 0 ℓ * harmonicH0 γ y * Real.exp (γ * z) := by
  have hG := Killed.sampledGreenOne_le_crit hℓ hy hz
  rw [← c1Const_zero] at hG
  have hR : Real.exp (γ * (z - y)) * resolventR0 y z ≤ 2 * harmonicH0 γ y * Real.exp (γ * z) :=
    Killed.exp_mul_resolventR0_le γ y z
  calc Real.exp (γ * (z - y)) * sampledGreenOne 0 ℓ y z
      ≤ Real.exp (γ * (z - y)) * (c1Const 0 ℓ * resolventR0 y z) :=
        mul_le_mul_of_nonneg_left hG (Real.exp_pos _).le
    _ = c1Const 0 ℓ * (Real.exp (γ * (z - y)) * resolventR0 y z) := by ring
    _ ≤ c1Const 0 ℓ * (2 * harmonicH0 γ y * Real.exp (γ * z)) :=
        mul_le_mul_of_nonneg_left hR (c1Const_nonneg 0 hℓ)
    _ = 2 * c1Const 0 ℓ * harmonicH0 γ y * Real.exp (γ * z) := by ring

/-! ## S3a at δ = 0 -/

section Potential

variable {γ ℓ η A T : ℝ} {q : ℝ → ℝ}

theorem abs_potFun_integrand_le_crit (hℓ : 0 < ℓ)
    (hq : ∀ z, Real.exp (γ * z) * |q z| ≤ A * Real.exp (-(η * |z - T|))) {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    |q z * (Real.exp (γ * (z - y)) * sampledGreenOne 0 ℓ y z)| ≤
      2 * c1Const 0 ℓ * harmonicH0 γ y * (A * Real.exp (-(η * |z - T|))) := by
  rw [abs_mul, abs_of_nonneg (exp_mul_sampledGreenOne_nonneg 0 γ ℓ hy hz)]
  have h1 := exp_mul_sampledGreenOne_le_crit (γ := γ) hℓ hy hz
  have h0 : 0 ≤ 2 * c1Const 0 ℓ * harmonicH0 γ y :=
    mul_nonneg (mul_nonneg zero_le_two (c1Const_nonneg 0 hℓ)) (harmonicH0_nonneg γ hy)
  calc |q z| * (Real.exp (γ * (z - y)) * sampledGreenOne 0 ℓ y z)
      ≤ |q z| * (2 * c1Const 0 ℓ * harmonicH0 γ y * Real.exp (γ * z)) :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = 2 * c1Const 0 ℓ * harmonicH0 γ y * (Real.exp (γ * z) * |q z|) := by ring
    _ ≤ 2 * c1Const 0 ℓ * harmonicH0 γ y * (A * Real.exp (-(η * |z - T|))) :=
        mul_le_mul_of_nonneg_left (hq z) h0

theorem integrableOn_potFun_integrand_crit (hℓ : 0 < ℓ) (hη : 0 < η)
    (hqm : Measurable q) (hq : ∀ z, Real.exp (γ * z) * |q z| ≤ A * Real.exp (-(η * |z - T|))) {y : ℝ}
    (hy : 0 ≤ y) :
    IntegrableOn (fun z => q z * (Real.exp (γ * (z - y)) * sampledGreenOne 0 ℓ y z)) (Ioi 0) := by
  refine Integrable.mono' ((integrable_exp_neg_abs_sub hη T).const_mul (2 * c1Const 0 ℓ * harmonicH0 γ y * A)
    |>.integrableOn) ((measurable_potFun_integrand 0 γ ℓ hqm).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun z hz => ?_)
  rw [Real.norm_eq_abs]
  calc _ ≤ _ := abs_potFun_integrand_le_crit hℓ hq hy (le_of_lt hz)
    _ = _ := by ring

/-- **S3a at δ = 0**: `|Φ(y)| ≤ (4C₁/η) A h₀(y)` for `y ≥ 0`. -/
theorem abs_potFun_le_crit (hℓ : 0 < ℓ) (hη : 0 < η)
    (hq : ∀ z, Real.exp (γ * z) * |q z| ≤ A * Real.exp (-(η * |z - T|))) {y : ℝ} (hy : 0 ≤ y) :
    |potFun 0 γ ℓ q y| ≤ 4 * c1Const 0 ℓ / η * A * harmonicH0 γ y := by
  have hA : 0 ≤ A := by
    have := (mul_nonneg (Real.exp_pos (γ * 0)).le (abs_nonneg (q 0))).trans (hq 0)
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  have hb : ∀ z ∈ Ioi (0 : ℝ), ‖q z * (Real.exp (γ * (z - y)) * sampledGreenOne 0 ℓ y z)‖ ≤
      2 * c1Const 0 ℓ * harmonicH0 γ y * A * Real.exp (-(η * |z - T|)) := fun z hz => by
    rw [Real.norm_eq_abs, mul_assoc (2 * c1Const 0 ℓ * harmonicH0 γ y)]
    exact abs_potFun_integrand_le_crit hℓ hq hy (le_of_lt hz)
  have hi : Integrable (fun z => 2 * c1Const 0 ℓ * harmonicH0 γ y * A * Real.exp (-(η * |z - T|))) :=
    (integrable_exp_neg_abs_sub hη T).const_mul _
  have hh := harmonicH0_nonneg γ hy
  have hc := c1Const_nonneg 0 hℓ
  calc |potFun 0 γ ℓ q y| = ‖∫ z in Ioi 0, q z * (Real.exp (γ * (z - y)) * sampledGreenOne 0 ℓ y z)‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ z in Ioi 0, 2 * c1Const 0 ℓ * harmonicH0 γ y * A * Real.exp (-(η * |z - T|)) :=
        norm_integral_le_of_norm_le hi.integrableOn ((ae_restrict_iff' measurableSet_Ioi).2
          (Eventually.of_forall hb))
    _ ≤ ∫ z, 2 * c1Const 0 ℓ * harmonicH0 γ y * A * Real.exp (-(η * |z - T|)) :=
        setIntegral_le_integral hi (Eventually.of_forall fun z => by positivity)
    _ = 4 * c1Const 0 ℓ / η * A * harmonicH0 γ y := by
        rw [integral_const_mul, integral_exp_neg_abs_sub hη T]
        field_simp
        ring

end Potential

/-! ## S3b at δ = 0 -/

/-- Step 4 of S3b at δ = 0 (pointwise): Lemma 11.1 (a) for `z < T/2`, (11.1) and (E2) with equality for `z ≥ T/2`. -/
theorem abs_potFun_integrand_sub_le_crit {γ ℓ η A T : ℝ} (hℓ : 0 < ℓ) (hη : 0 < η) {q : ℝ → ℝ}
    (hq : ∀ z, Real.exp (γ * z) * |q z| ≤ A * Real.exp (-(η * |z - T|))) (hA : 0 ≤ A)
    (hT : 4 ≤ T) {y : ℝ} (hy : 0 ≤ y) (hyT : y ≤ T / 4) {z : ℝ} (hz : 0 < z) :
    |q z * (Real.exp (γ * (z - y)) * sampledGreenOne 0 ℓ y z) -
        (Ici (T / 2)).indicator (fun z => q z * (2 / ℓ * harmonicH0 γ y * Real.exp (γ * z))) z| ≤
      s3bMaj 0 ℓ η A (harmonicH0 γ y) T z := by
  set h := harmonicH0 γ y with hh
  have hh0 : 0 ≤ h := harmonicH0_nonneg γ hy
  have hC₁0 : 0 ≤ c1Const 0 ℓ := c1Const_nonneg 0 hℓ
  have hC₂0 : 0 ≤ poissonConst 0 ℓ := MinkowskiContent.Killed.poissonConst_nonneg 0 hℓ
  have hc0 : 0 < poissonRate 0 ℓ := Killed.poissonRate_zero_pos hℓ
  have hM1 : 0 ≤ 2 * A * h * (poissonConst 0 ℓ * Real.exp (-(poissonRate 0 ℓ * T / 2)) *
      Real.exp (-(η * |z - T|))) := by positivity
  have hM2 : 0 ≤ 2 * A * h * (c1Const 0 ℓ * Real.exp (-(η * T / 4)) * Real.exp (-(η / 2 * |z - T|))) := by
    positivity
  have hsplit : s3bMaj 0 ℓ η A h T z = 2 * A * h * (c1Const 0 ℓ * Real.exp (-(η * T / 4)) *
      Real.exp (-(η / 2 * |z - T|))) + 2 * A * h * (poissonConst 0 ℓ *
      Real.exp (-(poissonRate 0 ℓ * T / 2)) * Real.exp (-(η * |z - T|))) := by
    rw [s3bMaj, mul_add]
  rw [hsplit]
  by_cases hzT : z < T / 2
  · rw [indicator_of_notMem (by simpa using hzT), sub_zero]
    have h1 := abs_potFun_integrand_le_crit (γ := γ) hℓ hq hy hz.le (q := q) (A := A)
    have h2 : Real.exp (-(η * |z - T|)) ≤ Real.exp (-(η * (T / 2) / 2)) * Real.exp (-(η / 2 * |z - T|)) :=
      exp_neg_abs_le_of_le hη.le (by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith)
    rw [show η * (T / 2) / 2 = η * T / 4 by ring] at h2
    refine le_add_of_le_of_nonneg ?_ hM1
    calc |q z * (Real.exp (γ * (z - y)) * sampledGreenOne 0 ℓ y z)|
        ≤ 2 * c1Const 0 ℓ * h * (A * Real.exp (-(η * |z - T|))) := h1
      _ ≤ 2 * c1Const 0 ℓ * h * (A * (Real.exp (-(η * T / 4)) * Real.exp (-(η / 2 * |z - T|)))) := by
          gcongr
      _ = 2 * A * h * (c1Const 0 ℓ * Real.exp (-(η * T / 4)) * Real.exp (-(η / 2 * |z - T|))) := by ring
  · rw [not_lt] at hzT
    have hyz : y ≤ z := by linarith
    have hE : q z * (2 / ℓ * h * Real.exp (γ * z)) =
        q z * (Real.exp (γ * (z - y)) * (ℓ⁻¹ * resolventR0 y z)) := by
      congr 1
      have := Killed.exp_mul_resolventR0_eq_of_le γ hyz
      rw [show Real.exp (γ * (z - y)) * (ℓ⁻¹ * resolventR0 y z) =
        ℓ⁻¹ * (Real.exp (γ * (z - y)) * resolventR0 y z) by ring, this, hh, harmonicH0]
      field_simp
    rw [indicator_of_mem (show z ∈ Ici (T / 2) from hzT), hE, ← mul_sub, ← mul_sub, abs_mul, abs_mul,
      abs_of_pos (Real.exp_pos _)]
    have hP := Killed.abs_sampledGreenOne_sub_le_crit hℓ hy (by linarith : y ≤ z / 2) (by linarith : (2 : ℝ) ≤ z)
    have hG1 : Real.exp (γ * (z - y)) * resolventR0 y z ≤ 2 * h * Real.exp (γ * z) :=
      Killed.exp_mul_resolventR0_le γ y z
    have hcz : Real.exp (-(poissonRate 0 ℓ * z)) ≤ Real.exp (-(poissonRate 0 ℓ * T / 2)) := by
      rw [Real.exp_le_exp]; nlinarith
    refine le_add_of_nonneg_of_le hM2 ?_
    calc |q z| * (Real.exp (γ * (z - y)) * |sampledGreenOne 0 ℓ y z - ℓ⁻¹ * resolventR0 y z|)
        ≤ |q z| * (Real.exp (γ * (z - y)) * (poissonConst 0 ℓ * resolventR0 y z *
            Real.exp (-(poissonRate 0 ℓ * z)))) := by gcongr
      _ = poissonConst 0 ℓ * Real.exp (-(poissonRate 0 ℓ * z)) *
            |q z| * (Real.exp (γ * (z - y)) * resolventR0 y z) := by ring
      _ ≤ poissonConst 0 ℓ * Real.exp (-(poissonRate 0 ℓ * z)) *
            |q z| * (2 * h * Real.exp (γ * z)) := by gcongr
      _ = 2 * h * poissonConst 0 ℓ *
            Real.exp (-(poissonRate 0 ℓ * z)) * (Real.exp (γ * z) * |q z|) := by ring
      _ ≤ 2 * h * poissonConst 0 ℓ *
            Real.exp (-(poissonRate 0 ℓ * T / 2)) * (A * Real.exp (-(η * |z - T|))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hcz (by positivity)) (hq z) (by positivity) (by positivity)
      _ = 2 * A * h * (poissonConst 0 ℓ *
            Real.exp (-(poissonRate 0 ℓ * T / 2)) * Real.exp (-(η * |z - T|))) := by ring

/-- **S3b at δ = 0** (MK l. 1619–1636): for `T ≥ 4` and `0 ≤ y ≤ T/4`,
`|Φ(y) − c_m h₀(y)| ≤ C₄ A e^{−ρT} h₀(y)`, `ρ = rhoRate 0 ℓ η`, `C₄ = c4Const 0 ℓ η`. -/
theorem abs_potFun_sub_le_crit {γ ℓ η A : ℝ} (hℓ : 0 < ℓ)
    (hη : 0 < η) {m : ℝ → ℝ} (hm : Measurable m) (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|))
    {T : ℝ} (hT : 4 ≤ T) {y : ℝ} (hy : 0 ≤ y) (hyT : y ≤ T / 4) :
    |potFun 0 γ ℓ (qFun γ T m) y - mConst γ ℓ m * harmonicH0 γ y| ≤
      c4Const 0 ℓ η * A * Real.exp (-(rhoRate 0 ℓ η * T)) * harmonicH0 γ y := by
  have hA := nonneg_of_envelope hmA
  set h := harmonicH0 γ y with hh
  have hh0 : 0 ≤ h := harmonicH0_nonneg γ hy
  have hq := exp_mul_abs_qFun_le (T := T) hmA
  have hqm := measurable_qFun γ T hm
  have hgi := integrable_exp_mul hη hm hmA (γ := γ)
  set F : ℝ → ℝ := fun z => qFun γ T m z * (Real.exp (γ * (z - y)) * sampledGreenOne 0 ℓ y z) with hF
  set E : ℝ → ℝ := (Ici (T / 2)).indicator fun z => qFun γ T m z * (2 / ℓ * h * Real.exp (γ * z)) with hE
  have hFi : IntegrableOn F (Ioi 0) := integrableOn_potFun_integrand_crit hℓ hη hqm hq hy
  have hEi : Integrable E := by
    refine Integrable.mono' ((integrable_exp_neg_abs_sub hη T).const_mul (2 / ℓ * h * A))
      ((hqm.mul (measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul measurable_id)))).indicator
        measurableSet_Ici).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, hE]
    by_cases hz : z ∈ Ici (T / 2)
    · rw [indicator_of_mem hz, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / ℓ * h * Real.exp (γ * z))]
      calc |qFun γ T m z| * (2 / ℓ * h * Real.exp (γ * z)) = 2 / ℓ * h * (Real.exp (γ * z) * |qFun γ T m z|) := by
            ring
        _ ≤ 2 / ℓ * h * (A * Real.exp (-(η * |z - T|))) := mul_le_mul_of_nonneg_left (hq z) (by positivity)
        _ = 2 / ℓ * h * A * Real.exp (-(η * |z - T|)) := by ring
    · rw [indicator_of_notMem hz, abs_zero]; positivity
  have hE1 : ∫ z in Ioi 0, E z = 2 / ℓ * h * ∫ u in Ici (-(T / 2)), Real.exp (γ * u) * m u :=
    setIntegral_indicator_qFun γ T m (by linarith) (2 / ℓ * h)
  have hdec : potFun 0 γ ℓ (qFun γ T m) y - mConst γ ℓ m * h =
      (∫ z in Ioi 0, (F z - E z)) - 2 / ℓ * h * ∫ u in Iio (-(T / 2)), Real.exp (γ * u) * m u := by
    have e3 : ∫ z in Ioi 0, (F z - E z) = (∫ z in Ioi 0, F z) - ∫ z in Ioi 0, E z :=
      integral_sub hFi hEi.integrableOn
    have e4 : potFun 0 γ ℓ (qFun γ T m) y = ∫ z in Ioi 0, F z := rfl
    rw [e3, hE1, mConst_eq_add γ ℓ hgi (-(T / 2)), e4]
    ring
  have hS5 : |∫ z in Ioi 0, (F z - E z)| ≤ ∫ z, s3bMaj 0 ℓ η A h T z := by
    have hMi := integrable_s3bMaj 0 ℓ hη A h T
    have hM0 : ∀ z, 0 ≤ s3bMaj 0 ℓ η A h T z := fun z => by
      have := c1Const_nonneg 0 hℓ
      have := MinkowskiContent.Killed.poissonConst_nonneg 0 hℓ
      unfold s3bMaj; positivity
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le hMi.integrableOn ((ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun z hz => ?_))).trans (setIntegral_le_integral hMi (Eventually.of_forall hM0))
    rw [Real.norm_eq_abs]
    exact abs_potFun_integrand_sub_le_crit hℓ hη hq hA hT hy hyT hz
  have hS6 := abs_setIntegral_Iio_le hη hmA T (γ := γ)
  have hρ1 : Real.exp (-(η * T / 4)) ≤ Real.exp (-(rhoRate 0 ℓ η * T)) := by
    rw [Real.exp_le_exp]
    have : rhoRate 0 ℓ η ≤ η / 4 := min_le_left _ _
    nlinarith
  have hρ2 : Real.exp (-(poissonRate 0 ℓ * T / 2)) ≤ Real.exp (-(rhoRate 0 ℓ η * T)) := by
    rw [Real.exp_le_exp]
    have : rhoRate 0 ℓ η ≤ poissonRate 0 ℓ / 2 := min_le_right _ _
    nlinarith
  have hC₁0 := c1Const_nonneg 0 hℓ
  have hC₂0 := MinkowskiContent.Killed.poissonConst_nonneg 0 hℓ
  refine (le_of_eq (congrArg abs hdec)).trans ?_
  calc |(∫ z in Ioi 0, (F z - E z)) - 2 / ℓ * h * ∫ u in Iio (-(T / 2)), Real.exp (γ * u) * m u|
      ≤ |∫ z in Ioi 0, (F z - E z)| + 2 / ℓ * h * |∫ u in Iio (-(T / 2)), Real.exp (γ * u) * m u| := by
        refine (abs_sub _ _).trans (le_of_eq ?_)
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / ℓ * h)]
    _ ≤ (∫ z, s3bMaj 0 ℓ η A h T z) + 2 / ℓ * h * (A * Real.exp (-(η * T / 4)) * (4 / η)) := by gcongr
    _ = A * h / η * (8 * c1Const 0 ℓ * Real.exp (-(η * T / 4)) + 4 * poissonConst 0 ℓ *
          Real.exp (-(poissonRate 0 ℓ * T / 2)) + 8 / ℓ * Real.exp (-(η * T / 4))) := by
        rw [integral_s3bMaj 0 ℓ hη]
        field_simp
        ring
    _ ≤ A * h / η * (8 * c1Const 0 ℓ * Real.exp (-(rhoRate 0 ℓ η * T)) +
          4 * poissonConst 0 ℓ * Real.exp (-(rhoRate 0 ℓ η * T)) +
          8 / ℓ * Real.exp (-(rhoRate 0 ℓ η * T))) := by gcongr
    _ = c4Const 0 ℓ η * A * Real.exp (-(rhoRate 0 ℓ η * T)) * h := by
        rw [c4Const]
        field_simp

/-! ## S3c at δ = 0 -/

/-- `C₅⁰ = 1 + C₄'/γ + 2C₃/γ` (uses `h₀ ≤ 1/γ` in place of the subcritical `h_δ ≤ 1/(2δ)`). -/
def c5Const0 (γ ℓ η : ℝ) : ℝ := 1 + c4Const' 0 ℓ η / γ + 2 * c3Const 0 ℓ η / γ

theorem c5Const0_nonneg {γ ℓ η : ℝ} (hγ : 0 < γ) (hℓ : 0 < ℓ) (hη : 0 < η) : 0 ≤ c5Const0 γ ℓ η := by
  have := c4Const'_nonneg 0 hℓ hη
  have := c3Const_nonneg 0 hℓ hη
  unfold c5Const0; positivity

/-- S3a for `q_T` and the constant: `|Φ(y)| + |c_m| h₀(y) ≤ C₃ A h₀(y)` (`y ≥ 0`). -/
theorem abs_potFun_add_le_crit {γ ℓ η A T : ℝ} (hℓ : 0 < ℓ) (hη : 0 < η)
    {m : ℝ → ℝ} (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) {y : ℝ} (hy : 0 ≤ y) :
    |potFun 0 γ ℓ (qFun γ T m) y| + |mConst γ ℓ m| * harmonicH0 γ y ≤ c3Const 0 ℓ η * A * harmonicH0 γ y := by
  have h1 := abs_potFun_le_crit hℓ hη (exp_mul_abs_qFun_le (T := T) hmA) hy (q := qFun γ T m) (γ := γ)
  have h2 := abs_mConst_le hℓ hη hmA (γ := γ)
  have hh0 := harmonicH0_nonneg γ hy
  calc |potFun 0 γ ℓ (qFun γ T m) y| + |mConst γ ℓ m| * harmonicH0 γ y
      ≤ 4 * c1Const 0 ℓ / η * A * harmonicH0 γ y + 4 * A / (ℓ * η) * harmonicH0 γ y := by gcongr
    _ = c3Const 0 ℓ η * A * harmonicH0 γ y := by unfold c3Const; field_simp

/-- **S3b for every `T`** at δ = 0 (with `C₄'`): `|Φ(y) − c_m h₀(y)| ≤ C₄' A e^{−ρT} h₀(y)` for `0 ≤ y ≤ T/4`. -/
theorem abs_potFun_sub_le'_crit {γ ℓ η A : ℝ} (hℓ : 0 < ℓ) (hη : 0 < η)
    {m : ℝ → ℝ} (hm : Measurable m) (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) {T y : ℝ}
    (hy : 0 ≤ y) (hyT : y ≤ T / 4) :
    |potFun 0 γ ℓ (qFun γ T m) y - mConst γ ℓ m * harmonicH0 γ y| ≤
      c4Const' 0 ℓ η * A * Real.exp (-(rhoRate 0 ℓ η * T)) * harmonicH0 γ y := by
  have hA := nonneg_of_envelope hmA
  have hh0 := harmonicH0_nonneg γ hy
  rcases le_or_gt 4 T with hT | hT
  · refine (abs_potFun_sub_le_crit hℓ hη hm hmA hT hy hyT).trans ?_
    gcongr
    exact le_max_left _ _
  · have h1 : |potFun 0 γ ℓ (qFun γ T m) y - mConst γ ℓ m * harmonicH0 γ y| ≤
        c3Const 0 ℓ η * A * harmonicH0 γ y := by
      refine (abs_sub _ _).trans ((le_of_eq ?_).trans (abs_potFun_add_le_crit hℓ hη hmA hy (T := T)))
      rw [abs_mul, abs_of_nonneg hh0]
    refine h1.trans ?_
    have hρ := rhoRate_pos_crit hℓ hη
    have he : 1 ≤ Real.exp (4 * rhoRate 0 ℓ η) * Real.exp (-(rhoRate 0 ℓ η * T)) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]; nlinarith
    have h3 := c3Const_nonneg 0 hℓ hη
    calc c3Const 0 ℓ η * A * harmonicH0 γ y
        ≤ c3Const 0 ℓ η * A * harmonicH0 γ y * (Real.exp (4 * rhoRate 0 ℓ η) * Real.exp (-(rhoRate 0 ℓ η * T))) :=
          le_mul_of_one_le_right (by positivity) he
      _ = (c3Const 0 ℓ η * Real.exp (4 * rhoRate 0 ℓ η)) * A * Real.exp (-(rhoRate 0 ℓ η * T)) *
            harmonicH0 γ y := by ring
      _ ≤ c4Const' 0 ℓ η * A * Real.exp (-(rhoRate 0 ℓ η * T)) * harmonicH0 γ y := by
          gcongr; exact le_max_right _ _

/-- **`g_T` at δ = 0**: `g_T = 1{y > 0}(q_T + Φ − c_m h₀)`, the bounded version of `F_T − c_m h₀`. -/
def gFun0 (γ ℓ T : ℝ) (m : ℝ → ℝ) (y : ℝ) : ℝ :=
  (Ioi (0 : ℝ)).indicator
    (fun y => qFun γ T m y + potFun 0 γ ℓ (qFun γ T m) y - mConst γ ℓ m * harmonicH0 γ y) y

theorem gFun0_of_pos (γ ℓ T : ℝ) (m : ℝ → ℝ) {y : ℝ} (hy : 0 < y) :
    gFun0 γ ℓ T m y = qFun γ T m y + (potFun 0 γ ℓ (qFun γ T m) y - mConst γ ℓ m * harmonicH0 γ y) := by
  simp only [gFun0, indicator_of_mem (show y ∈ Ioi (0 : ℝ) from hy)]
  ring

theorem gFun0_of_nonpos (γ ℓ T : ℝ) (m : ℝ → ℝ) {y : ℝ} (hy : y ≤ 0) : gFun0 γ ℓ T m y = 0 := by
  simp [gFun0, not_lt.2 hy]

theorem measurable_gFun0 (γ ℓ T : ℝ) {m : ℝ → ℝ} (hm : Measurable m) : Measurable (gFun0 γ ℓ T m) :=
  (((measurable_qFun γ T hm).add (measurable_potFun 0 γ ℓ (measurable_qFun γ T hm))).sub
    (measurable_const.mul (Chaos.measurable_harmonicH0 γ))).indicator measurableSet_Ioi

/-- **S3c, sup bound at δ = 0**: for `T ≥ 0`, `|g_T(y)| ≤ C₅⁰ A e^{−c₀T}` for every `y`. -/
theorem abs_gFun0_le {γ ℓ η A : ℝ} (hγ : 0 < γ) (hℓ : 0 < ℓ) (hη : 0 < η)
    {m : ℝ → ℝ} (hm : Measurable m) (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) {T : ℝ}
    (hT : 0 ≤ T) (y : ℝ) :
    |gFun0 γ ℓ T m y| ≤ c5Const0 γ ℓ η * A * Real.exp (-(c0Rate γ 0 ℓ η * T)) := by
  have hA := nonneg_of_envelope hmA
  have h3 := c3Const_nonneg 0 hℓ hη
  have h4 := c4Const'_nonneg 0 hℓ hη
  have hc0ρ := c0Rate_le_rho γ 0 ℓ η
  have hc0γ := c0Rate_le_gamma γ 0 ℓ η
  have hρη := rhoRate_le_eta 0 ℓ η
  have hc0 := c0Rate_pos_crit hγ hℓ hη
  set E := Real.exp (-(c0Rate γ 0 ℓ η * T)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  rcases le_or_gt y 0 with hy | hy
  · rw [gFun0_of_nonpos γ ℓ T m hy, abs_zero]
    exact mul_nonneg (mul_nonneg (c5Const0_nonneg hγ hℓ hη) hA) hE0.le
  rw [gFun0_of_pos γ ℓ T m hy]
  have hh0 := harmonicH0_nonneg γ hy.le
  refine (abs_add_le _ _).trans ?_
  rcases le_or_gt y (T / 4) with hyT | hyT
  · -- low heights
    have hq : |qFun γ T m y| ≤ A * E := by
      refine (abs_qFun_le hmA y).trans (mul_le_mul_of_nonneg_left ?_ hA)
      rw [hE, Real.exp_le_exp, abs_sub_comm, abs_of_nonneg (by linarith)]
      nlinarith [mul_nonneg hγ.le hy.le, mul_nonneg hη.le hT]
    have hΦ := abs_potFun_sub_le'_crit hℓ hη hm hmA hy.le hyT (γ := γ)
    have hh : harmonicH0 γ y ≤ 1 / γ := harmonicH0_le_inv hγ y
    have hρE : Real.exp (-(rhoRate 0 ℓ η * T)) ≤ E := by rw [hE, Real.exp_le_exp]; nlinarith
    calc |qFun γ T m y| + |potFun 0 γ ℓ (qFun γ T m) y - mConst γ ℓ m * harmonicH0 γ y|
        ≤ A * E + c4Const' 0 ℓ η * A * E * (1 / γ) := by
          gcongr
          refine hΦ.trans ?_
          gcongr
      _ ≤ c5Const0 γ ℓ η * A * E := by
          have e : c5Const0 γ ℓ η * A * E = A * E + c4Const' 0 ℓ η * A * E * (1 / γ) +
              2 * c3Const 0 ℓ η / γ * A * E := by unfold c5Const0; ring
          have : 0 ≤ 2 * c3Const 0 ℓ η / γ * A * E := by positivity
          linarith
  · -- high heights
    have hq : |qFun γ T m y| ≤ A * E := by
      refine (abs_qFun_le hmA y).trans (mul_le_mul_of_nonneg_left ?_ hA)
      rw [hE, Real.exp_le_exp]
      nlinarith [abs_nonneg (y - T), mul_nonneg hη.le (abs_nonneg (y - T))]
    have hΦ : |potFun 0 γ ℓ (qFun γ T m) y - mConst γ ℓ m * harmonicH0 γ y| ≤
        c3Const 0 ℓ η * A * (2 / γ * E) := by
      refine (abs_sub _ _).trans ?_
      have h1 := abs_potFun_add_le_crit hℓ hη hmA hy.le (T := T) (γ := γ)
      rw [abs_mul, abs_of_nonneg hh0]
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      refine (harmonicH0_le_exp_half hγ y).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [hE, Real.exp_le_exp]; nlinarith
    calc |qFun γ T m y| + |potFun 0 γ ℓ (qFun γ T m) y - mConst γ ℓ m * harmonicH0 γ y|
        ≤ A * E + c3Const 0 ℓ η * A * (2 / γ * E) := add_le_add hq hΦ
      _ ≤ c5Const0 γ ℓ η * A * E := by
          have e : c5Const0 γ ℓ η * A * E = A * E + c4Const' 0 ℓ η / γ * A * E +
              c3Const 0 ℓ η * A * (2 / γ * E) := by unfold c5Const0; ring
          have : 0 ≤ c4Const' 0 ℓ η / γ * A * E := by positivity
          linarith

/-- The source part of S3c at δ = 0: `e^{γy} q_T(y)² ≤ A² e^{−2c₀T} e^{−γy/4}` (`y > 0`, `T ≥ 0`). -/
theorem exp_mul_qFun_sq_le_crit {γ ℓ η A : ℝ} (hγ : 0 < γ) (hℓ : 0 < ℓ) (hη : 0 < η) {m : ℝ → ℝ}
    (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) {T : ℝ} (hT : 0 ≤ T) {y : ℝ} (hy : 0 < y) :
    Real.exp (γ * y) * qFun γ T m y ^ 2 ≤
      A ^ 2 * (Real.exp (-(2 * c0Rate γ 0 ℓ η * T)) * Real.exp (-(γ * y / 4))) := by
  have hc0ρ := c0Rate_le_rho γ 0 ℓ η
  have hc0γ := c0Rate_le_gamma γ 0 ℓ η
  have hρη := rhoRate_le_eta 0 ℓ η
  have hc0 := c0Rate_pos_crit hγ hℓ hη
  have hqa := abs_qFun_le (T := T) hmA y
  have h1 : Real.exp (γ * y) * qFun γ T m y ^ 2 ≤ Real.exp (γ * y) * (A * Real.exp (-(γ * y) - η * |y - T|)) ^ 2 :=
    mul_le_mul_of_nonneg_left (sq_le_sq_of_abs_le hqa) (Real.exp_pos _).le
  have e1 : Real.exp (γ * y) * (A * Real.exp (-(γ * y) - η * |y - T|)) ^ 2 =
      A ^ 2 * Real.exp (-(γ * y) - 2 * η * |y - T|) := by
    rw [mul_pow, ← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add]; congr 2; push_cast; ring
  rw [e1] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  rw [← Real.exp_add, Real.exp_le_exp]
  rcases le_or_gt y (T / 4) with hyT | hyT
  · rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    nlinarith [mul_nonneg hγ.le hy.le]
  · nlinarith [abs_nonneg (y - T), mul_nonneg hη.le (abs_nonneg (y - T))]

/-- The potential part of S3c at δ = 0:
`e^{γy} (Φ − c_m h₀)(y)² ≤ 8(C₄'² + C₃²)/γ² A² e^{−2c₀T} e^{−γy/4}` (`y > 0`, `T ≥ 0`). -/
theorem exp_mul_potFun_sub_sq_le_crit {γ ℓ η A : ℝ} (hγ : 0 < γ) (hℓ : 0 < ℓ)
    (hη : 0 < η) {m : ℝ → ℝ} (hm : Measurable m) (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|))
    {T : ℝ} (hT : 0 ≤ T) {y : ℝ} (hy : 0 < y) :
    Real.exp (γ * y) * (potFun 0 γ ℓ (qFun γ T m) y - mConst γ ℓ m * harmonicH0 γ y) ^ 2 ≤
      (8 * c4Const' 0 ℓ η ^ 2 / γ ^ 2 + 8 * c3Const 0 ℓ η ^ 2 / γ ^ 2) * A ^ 2 *
        (Real.exp (-(2 * c0Rate γ 0 ℓ η * T)) * Real.exp (-(γ * y / 4))) := by
  have hA := nonneg_of_envelope hmA
  have h3 := c3Const_nonneg 0 hℓ hη
  have h4 := c4Const'_nonneg 0 hℓ hη
  have hc0ρ := c0Rate_le_rho γ 0 ℓ η
  have hc0γ := c0Rate_le_gamma γ 0 ℓ η
  have hc0 := c0Rate_pos_crit hγ hℓ hη
  set D := potFun 0 γ ℓ (qFun γ T m) y - mConst γ ℓ m * harmonicH0 γ y with hD
  set E := Real.exp (-(2 * c0Rate γ 0 ℓ η * T)) * Real.exp (-(γ * y / 4)) with hE
  have hE0 : 0 ≤ E := by positivity
  have hh0 := harmonicH0_nonneg γ hy.le
  have hhs := exp_mul_harmonicH0_sq_le hγ hy.le
  obtain ⟨K, hDK, hKE⟩ : ∃ K : ℝ, |D| ≤ K * harmonicH0 γ y ∧
      K ^ 2 * (8 / γ ^ 2 * Real.exp (-(γ * y / 2))) ≤
        (8 * c4Const' 0 ℓ η ^ 2 / γ ^ 2 + 8 * c3Const 0 ℓ η ^ 2 / γ ^ 2) * A ^ 2 * E := by
    rcases le_or_gt y (T / 4) with hyT | hyT
    · refine ⟨c4Const' 0 ℓ η * A * Real.exp (-(rhoRate 0 ℓ η * T)),
        abs_potFun_sub_le'_crit hℓ hη hm hmA hy.le hyT, ?_⟩
      have hρ : Real.exp (-(rhoRate 0 ℓ η * T)) ^ 2 ≤ Real.exp (-(2 * c0Rate γ 0 ℓ η * T)) := by
        rw [← Real.exp_nat_mul, Real.exp_le_exp]; push_cast; nlinarith
      have hγy : Real.exp (-(γ * y / 2)) ≤ Real.exp (-(γ * y / 4)) := by
        rw [Real.exp_le_exp]; nlinarith [mul_nonneg hγ.le hy.le]
      have hc3 : 0 ≤ 8 * c3Const 0 ℓ η ^ 2 / γ ^ 2 * A ^ 2 * E := by positivity
      calc (c4Const' 0 ℓ η * A * Real.exp (-(rhoRate 0 ℓ η * T))) ^ 2 * (8 / γ ^ 2 * Real.exp (-(γ * y / 2)))
          = 8 * c4Const' 0 ℓ η ^ 2 / γ ^ 2 * A ^ 2 * (Real.exp (-(rhoRate 0 ℓ η * T)) ^ 2 *
              Real.exp (-(γ * y / 2))) := by ring
        _ ≤ 8 * c4Const' 0 ℓ η ^ 2 / γ ^ 2 * A ^ 2 * E :=
            mul_le_mul_of_nonneg_left (mul_le_mul hρ hγy (Real.exp_pos _).le (Real.exp_pos _).le) (by positivity)
        _ ≤ (8 * c4Const' 0 ℓ η ^ 2 / γ ^ 2 + 8 * c3Const 0 ℓ η ^ 2 / γ ^ 2) * A ^ 2 * E := by nlinarith
    · refine ⟨c3Const 0 ℓ η * A, ?_, ?_⟩
      · refine (abs_sub _ _).trans ((le_of_eq ?_).trans (abs_potFun_add_le_crit hℓ hη hmA hy.le (T := T)))
        rw [abs_mul, abs_of_nonneg hh0]
      · have hγy : Real.exp (-(γ * y / 2)) ≤ E := by
          rw [hE, ← Real.exp_add, Real.exp_le_exp]; nlinarith
        have hc4 : 0 ≤ 8 * c4Const' 0 ℓ η ^ 2 / γ ^ 2 * A ^ 2 * E := by positivity
        calc (c3Const 0 ℓ η * A) ^ 2 * (8 / γ ^ 2 * Real.exp (-(γ * y / 2)))
            = 8 * c3Const 0 ℓ η ^ 2 / γ ^ 2 * A ^ 2 * Real.exp (-(γ * y / 2)) := by ring
          _ ≤ 8 * c3Const 0 ℓ η ^ 2 / γ ^ 2 * A ^ 2 * E := mul_le_mul_of_nonneg_left hγy (by positivity)
          _ ≤ (8 * c4Const' 0 ℓ η ^ 2 / γ ^ 2 + 8 * c3Const 0 ℓ η ^ 2 / γ ^ 2) * A ^ 2 * E := by nlinarith
  have hD2 : D ^ 2 ≤ K ^ 2 * harmonicH0 γ y ^ 2 := by rw [← mul_pow]; exact sq_le_sq_of_abs_le hDK
  calc Real.exp (γ * y) * D ^ 2 ≤ Real.exp (γ * y) * (K ^ 2 * harmonicH0 γ y ^ 2) :=
        mul_le_mul_of_nonneg_left hD2 (Real.exp_pos _).le
    _ = K ^ 2 * (Real.exp (γ * y) * harmonicH0 γ y ^ 2) := by ring
    _ ≤ K ^ 2 * (8 / γ ^ 2 * Real.exp (-(γ * y / 2))) := mul_le_mul_of_nonneg_left hhs (sq_nonneg _)
    _ ≤ _ := hKE

/-- The pointwise weighted bound of S3c at δ = 0: `e^{γy} g_T(y)² ≤ K A² e^{−2c₀T} e^{−γy/4}` (`y > 0`, `T ≥ 0`). -/
theorem exp_mul_gFun0_sq_le {γ ℓ η A : ℝ} (hγ : 0 < γ) (hℓ : 0 < ℓ)
    (hη : 0 < η) {m : ℝ → ℝ} (hm : Measurable m) (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|))
    {T : ℝ} (hT : 0 ≤ T) {y : ℝ} (hy : 0 < y) :
    Real.exp (γ * y) * gFun0 γ ℓ T m y ^ 2 ≤
      (2 + 16 * c4Const' 0 ℓ η ^ 2 / γ ^ 2 + 16 * c3Const 0 ℓ η ^ 2 / γ ^ 2) * A ^ 2 *
        Real.exp (-(2 * c0Rate γ 0 ℓ η * T)) * Real.exp (-(γ * y / 4)) := by
  rw [gFun0_of_pos γ ℓ T m hy]
  set q := qFun γ T m y with hq
  set D := potFun 0 γ ℓ (qFun γ T m) y - mConst γ ℓ m * harmonicH0 γ y with hD
  have h1 := exp_mul_qFun_sq_le_crit hγ hℓ hη hmA hT hy
  have h2 := exp_mul_potFun_sub_sq_le_crit hγ hℓ hη hm hmA hT hy
  have hsq : (q + D) ^ 2 ≤ 2 * q ^ 2 + 2 * D ^ 2 := by nlinarith [sq_nonneg (q - D)]
  calc Real.exp (γ * y) * (q + D) ^ 2 ≤ Real.exp (γ * y) * (2 * q ^ 2 + 2 * D ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le
    _ = 2 * (Real.exp (γ * y) * q ^ 2) + 2 * (Real.exp (γ * y) * D ^ 2) := by ring
    _ ≤ 2 * (A ^ 2 * (Real.exp (-(2 * c0Rate γ 0 ℓ η * T)) * Real.exp (-(γ * y / 4)))) +
          2 * ((8 * c4Const' 0 ℓ η ^ 2 / γ ^ 2 + 8 * c3Const 0 ℓ η ^ 2 / γ ^ 2) * A ^ 2 *
            (Real.exp (-(2 * c0Rate γ 0 ℓ η * T)) * Real.exp (-(γ * y / 4)))) := by linarith
    _ = (2 + 16 * c4Const' 0 ℓ η ^ 2 / γ ^ 2 + 16 * c3Const 0 ℓ η ^ 2 / γ ^ 2) * A ^ 2 *
          Real.exp (-(2 * c0Rate γ 0 ℓ η * T)) * Real.exp (-(γ * y / 4)) := by ring

/-- **S3c, weighted `L²` bound at δ = 0** ((11.5)): for `T ≥ 0`, `∫ e^{γy} g_T(y)² dy ≤ C₆ A² e^{−2c₀T}`. -/
theorem lintegral_exp_mul_gFun0_sq_le {γ ℓ η A : ℝ} (hγ : 0 < γ) (hℓ : 0 < ℓ) (hη : 0 < η) {m : ℝ → ℝ}
    (hm : Measurable m) (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) {T : ℝ} (hT : 0 ≤ T) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (γ * y) * gFun0 γ ℓ T m y ^ 2) ≤
      ENNReal.ofReal (c6Const γ 0 ℓ η * A ^ 2 * Real.exp (-(2 * c0Rate γ 0 ℓ η * T))) := by
  set K := (2 + 16 * c4Const' 0 ℓ η ^ 2 / γ ^ 2 + 16 * c3Const 0 ℓ η ^ 2 / γ ^ 2) * A ^ 2 *
    Real.exp (-(2 * c0Rate γ 0 ℓ η * T)) with hK
  have hK0 : 0 ≤ K := by
    have := c4Const'_nonneg 0 hℓ hη
    have := c3Const_nonneg 0 hℓ hη
    positivity
  have hpt : ∀ y, ENNReal.ofReal (Real.exp (γ * y) * gFun0 γ ℓ T m y ^ 2) ≤
      (Ioi (0 : ℝ)).indicator (fun y => ENNReal.ofReal K * ENNReal.ofReal (Real.exp (-(γ / 4 * y)))) y := by
    intro y
    rcases le_or_gt y 0 with hy | hy
    · rw [gFun0_of_nonpos γ ℓ T m hy]; simp
    · rw [indicator_of_mem (show y ∈ Ioi (0 : ℝ) from hy), ← ENNReal.ofReal_mul hK0]
      refine ENNReal.ofReal_le_ofReal ((exp_mul_gFun0_sq_le hγ hℓ hη hm hmA hT hy).trans (le_of_eq ?_))
      rw [hK]; congr 2; ring
  calc ∫⁻ y, ENNReal.ofReal (Real.exp (γ * y) * gFun0 γ ℓ T m y ^ 2)
      ≤ ∫⁻ y, (Ioi (0 : ℝ)).indicator (fun y => ENNReal.ofReal K * ENNReal.ofReal (Real.exp (-(γ / 4 * y)))) y :=
        lintegral_mono hpt
    _ = ENNReal.ofReal K * ENNReal.ofReal (1 / (γ / 4)) := by
        rw [lintegral_indicator measurableSet_Ioi, lintegral_const_mul (f := fun y =>
          ENNReal.ofReal (Real.exp (-(γ / 4 * y)))) _ (Real.measurable_exp.comp
          (measurable_const.mul measurable_id).neg).ennreal_ofReal, lintegral_Ioi_exp_neg (by linarith)]
    _ = ENNReal.ofReal (c6Const γ 0 ℓ η * A ^ 2 * Real.exp (-(2 * c0Rate γ 0 ℓ η * T))) := by
        rw [← ENNReal.ofReal_mul hK0, hK, c6Const]
        congr 1
        field_simp

/-! ## Node `MK:eq11.5` and node `MK:thm11.2#potential-comparison` -/

/-- **Node `MK:eq11.5`** ((11.5) at P0, MK l. 1637–1650): there are `c₀ > 0` and `C` (depending only on `a, γ, ℓ, η`;
not on `m`, `A`, `T`) with `|g_T(y)|² + ∫_0^∞ e^{γ(z−a)} R₀(a,z) |g_T(z)|² dz ≤ C A² e^{−2c₀T}` for every `y > 0` and
`T ≥ 0` (so `sup_{y>0} |g_T|² + ∫ … ≤ C A² e^{−2c₀T}`). Here `m` is the mean characteristic with the first half of (11.2),
`|m(u)| ≤ A e^{−γu−η|u|}`; `c₀ = c0Rate γ 0 ℓ η`, `C = C₅⁰² + 2a e^{−γa} C₆`. -/
theorem eq11_5 {γ : ℝ} (hγ : 0 < γ) {a ℓ η : ℝ} (ha : 0 < a) (hℓ : 0 < ℓ) (hη : 0 < η) :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 ≤ C ∧ ∀ (m : ℝ → ℝ) (A : ℝ), Measurable m →
      (∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) → ∀ T : ℝ, 0 ≤ T → ∀ y : ℝ, 0 < y →
        ENNReal.ofReal (gFun0 γ ℓ T m y ^ 2) +
            ∫⁻ z in Ioi 0, ENNReal.ofReal (Real.exp (γ * (z - a)) * resolventR0 a z * gFun0 γ ℓ T m z ^ 2) ≤
          ENNReal.ofReal ((c5Const0 γ ℓ η ^ 2 + 2 * a * Real.exp (-(γ * a)) * c6Const γ 0 ℓ η) * A ^ 2 *
            Real.exp (-(2 * c₀ * T))) := by
  refine ⟨c0Rate γ 0 ℓ η, c5Const0 γ ℓ η ^ 2 + 2 * a * Real.exp (-(γ * a)) * c6Const γ 0 ℓ η,
    c0Rate_pos_crit hγ hℓ hη, by have := c6Const_nonneg (δ := 0) (ℓ := ℓ) (η := η) hγ; positivity,
    fun m A hm hmA T hT y _ => ?_⟩
  have hA := nonneg_of_envelope hmA
  have hC5 := c5Const0_nonneg hγ hℓ hη
  have hC6 := c6Const_nonneg (δ := 0) (ℓ := ℓ) (η := η) hγ
  set E := Real.exp (-(2 * c0Rate γ 0 ℓ η * T)) with hE
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  -- the sup part
  have h1 : gFun0 γ ℓ T m y ^ 2 ≤ c5Const0 γ ℓ η ^ 2 * A ^ 2 * E := by
    have h := sq_le_sq_of_abs_le (abs_gFun0_le hγ hℓ hη hm hmA hT y)
    have e : (c5Const0 γ ℓ η * A * Real.exp (-(c0Rate γ 0 ℓ η * T))) ^ 2 = c5Const0 γ ℓ η ^ 2 * A ^ 2 * E := by
      rw [hE, mul_pow, mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    linarith
  -- the integral part
  have hgm := measurable_gFun0 γ ℓ T hm
  have h2 : ∫⁻ z in Ioi 0, ENNReal.ofReal (Real.exp (γ * (z - a)) * resolventR0 a z * gFun0 γ ℓ T m z ^ 2) ≤
      ENNReal.ofReal (2 * a * Real.exp (-(γ * a))) * ENNReal.ofReal (c6Const γ 0 ℓ η * A ^ 2 * E) := by
    calc ∫⁻ z in Ioi 0, ENNReal.ofReal (Real.exp (γ * (z - a)) * resolventR0 a z * gFun0 γ ℓ T m z ^ 2)
        ≤ ∫⁻ z in Ioi 0, ENNReal.ofReal (2 * a * Real.exp (-(γ * a))) *
            ENNReal.ofReal (Real.exp (γ * z) * gFun0 γ ℓ T m z ^ 2) := by
          refine setLIntegral_mono' measurableSet_Ioi fun z hz => ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hR := Killed.resolventR0_le_left a z
          have hR0 := Killed.resolventR0_nonneg ha.le (le_of_lt hz)
          have e : Real.exp (γ * (z - a)) = Real.exp (-(γ * a)) * Real.exp (γ * z) := by
            rw [← Real.exp_add]; ring_nf
          rw [e]
          have hg2 := sq_nonneg (gFun0 γ ℓ T m z)
          have hx : 0 ≤ Real.exp (-(γ * a)) * Real.exp (γ * z) * gFun0 γ ℓ T m z ^ 2 := by positivity
          calc Real.exp (-(γ * a)) * Real.exp (γ * z) * resolventR0 a z * gFun0 γ ℓ T m z ^ 2
              = resolventR0 a z * (Real.exp (-(γ * a)) * Real.exp (γ * z) * gFun0 γ ℓ T m z ^ 2) := by ring
            _ ≤ (2 * a) * (Real.exp (-(γ * a)) * Real.exp (γ * z) * gFun0 γ ℓ T m z ^ 2) :=
                mul_le_mul_of_nonneg_right hR hx
            _ = 2 * a * Real.exp (-(γ * a)) * (Real.exp (γ * z) * gFun0 γ ℓ T m z ^ 2) := by ring
      _ ≤ ∫⁻ z, ENNReal.ofReal (2 * a * Real.exp (-(γ * a))) *
            ENNReal.ofReal (Real.exp (γ * z) * gFun0 γ ℓ T m z ^ 2) := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (2 * a * Real.exp (-(γ * a))) *
            ∫⁻ z, ENNReal.ofReal (Real.exp (γ * z) * gFun0 γ ℓ T m z ^ 2) :=
          lintegral_const_mul _ ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
            (hgm.pow_const 2)).ennreal_ofReal
      _ ≤ ENNReal.ofReal (2 * a * Real.exp (-(γ * a))) * ENNReal.ofReal (c6Const γ 0 ℓ η * A ^ 2 * E) :=
          mul_le_mul' le_rfl (lintegral_exp_mul_gFun0_sq_le hγ hℓ hη hm hmA hT)
  calc ENNReal.ofReal (gFun0 γ ℓ T m y ^ 2) +
        ∫⁻ z in Ioi 0, ENNReal.ofReal (Real.exp (γ * (z - a)) * resolventR0 a z * gFun0 γ ℓ T m z ^ 2)
      ≤ ENNReal.ofReal (c5Const0 γ ℓ η ^ 2 * A ^ 2 * E) +
          ENNReal.ofReal (2 * a * Real.exp (-(γ * a))) * ENNReal.ofReal (c6Const γ 0 ℓ η * A ^ 2 * E) :=
        add_le_add (ENNReal.ofReal_le_ofReal h1) h2
    _ = ENNReal.ofReal ((c5Const0 γ ℓ η ^ 2 + 2 * a * Real.exp (-(γ * a)) * c6Const γ 0 ℓ η) * A ^ 2 * E) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- **Node `MK:thm11.2#potential-comparison`** (MK l. 1618–1636 at P0): there are `ρ > 0` and `C ≥ 0` (depending only
on `ℓ, η`; not on `m`, `A`, `T`, `y`) such that for every real `T` and `y > 0`:
`|g_T(y) − q_T(y)| ≤ C A e^{−ρT} h₀(y)` if `y ≤ T/4`; `|g_T(y) − q_T(y)| ≤ C A h₀(y)`; `|q_T(y)| ≤ A e^{−γy−η|y−T|}`.
(`ρ = rhoRate 0 ℓ η`, `C = max C₄' C₃`; the case `T < 4` is the all-`y` bound, as the source's note says.) -/
theorem thm11_2_potential_comparison {γ ℓ η : ℝ} (hℓ : 0 < ℓ) (hη : 0 < η) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧ ∀ (m : ℝ → ℝ) (A : ℝ), Measurable m →
      (∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) → ∀ T y : ℝ, 0 < y →
        (y ≤ T / 4 → |gFun0 γ ℓ T m y - qFun γ T m y| ≤ C * A * Real.exp (-(ρ * T)) * harmonicH0 γ y) ∧
        |gFun0 γ ℓ T m y - qFun γ T m y| ≤ C * A * harmonicH0 γ y ∧
        |qFun γ T m y| ≤ A * Real.exp (-(γ * y) - η * |y - T|) := by
  refine ⟨rhoRate 0 ℓ η, max (c4Const' 0 ℓ η) (c3Const 0 ℓ η), rhoRate_pos_crit hℓ hη,
    le_max_of_le_left (c4Const'_nonneg 0 hℓ hη), fun m A hm hmA T y hy => ⟨fun hyT => ?_, ?_, abs_qFun_le hmA y⟩⟩
  · have hA := nonneg_of_envelope hmA
    have hh := harmonicH0_nonneg γ hy.le
    rw [gFun0_of_pos γ ℓ T m hy, add_sub_cancel_left]
    refine (abs_potFun_sub_le'_crit hℓ hη hm hmA hy.le hyT).trans ?_
    gcongr
    exact le_max_left _ _
  · have hA := nonneg_of_envelope hmA
    have hh := harmonicH0_nonneg γ hy.le
    rw [gFun0_of_pos γ ℓ T m hy, add_sub_cancel_left]
    refine (abs_sub _ _).trans (((le_of_eq ?_).trans (abs_potFun_add_le_crit hℓ hη hmA hy.le (T := T))).trans ?_)
    · rw [abs_mul, abs_of_nonneg hh]
    · gcongr
      exact le_max_right _ _

/-! ## (11.4) at δ = 0: the resolvent identity, `P_ℓ F_T = F_T − q_T`, `P_ℓ g_T = g_T − q_T` -/

theorem summable_sampledGreenOne_crit {ℓ : ℝ} (hℓ : 0 < ℓ) {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    Summable fun n : ℕ => Real.exp (-((0 : ℝ) ^ 2 * ((n + 1) * ℓ) / 2)) * killedDens ((n + 1) * ℓ) y z := by
  have h := (Killed.summable_and_sampledGreenOne_le_crit hℓ hy hz).1
  simpa using h

theorem ofReal_sampledGreenOne_crit {ℓ : ℝ} (hℓ : 0 < ℓ) {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    ENNReal.ofReal (sampledGreenOne 0 ℓ y z) =
      ∑' n : ℕ, ENNReal.ofReal (Real.exp (-((0 : ℝ) ^ 2 * ((n + 1) * ℓ) / 2)) * killedDens ((n + 1) * ℓ) y z) :=
  ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg (Real.exp_pos _).le (killedDens_nonneg _ hy hz))
    (summable_sampledGreenOne_crit hℓ hy hz)

/-- **The resolvent identity at δ = 0** (`[0, ∞]`): `∫_0^∞ p⁺_ℓ(y,u) G_{0,ℓ}(u,z) du + p⁺_ℓ(y,z) = G_{0,ℓ}(y,z)`. -/
theorem lintegral_resolvent_crit {ℓ : ℝ} (hℓ : 0 < ℓ) {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (stepKer 0 ℓ y u) * ENNReal.ofReal (sampledGreenOne 0 ℓ u z)) +
        ENNReal.ofReal (stepKer 0 ℓ y z) = ENNReal.ofReal (sampledGreenOne 0 ℓ y z) := by
  rw [setLIntegral_congr_fun measurableSet_Ioi fun u hu => by
    rw [ofReal_sampledGreenOne_crit hℓ (le_of_lt hu) hz]]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [lintegral_tsum (f := fun (n : ℕ) u => ENNReal.ofReal (stepKer 0 ℓ y u) *
      ENNReal.ofReal (Real.exp (-((0 : ℝ) ^ 2 * ((n + 1) * ℓ) / 2)) * killedDens ((n + 1) * ℓ) u z))
    fun n => ((measurable_stepKer 0 ℓ y).ennreal_ofReal.mul
      ((measurable_killedDens_left _ z).const_mul _).ennreal_ofReal).aemeasurable]
  simp_rw [lintegral_stepKer_mul_term hℓ hy hz]
  rw [ofReal_sampledGreenOne_crit hℓ hy hz]
  conv_rhs => rw [tsum_eq_zero_add' ENNReal.summable]
  rw [add_comm]
  congr 1
  simp [stepKer]

/-- **The resolvent identity at δ = 0** (real form). -/
theorem integral_resolvent_crit {ℓ : ℝ} (hℓ : 0 < ℓ) {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    IntegrableOn (fun u => stepKer 0 ℓ y u * sampledGreenOne 0 ℓ u z) (Ioi 0) ∧
      ∫ u in Ioi (0 : ℝ), stepKer 0 ℓ y u * sampledGreenOne 0 ℓ u z =
        sampledGreenOne 0 ℓ y z - stepKer 0 ℓ y z := by
  have h := lintegral_resolvent_crit hℓ hy hz
  have hK0 := stepKer_nonneg 0 ℓ hy hz
  have hG0 := sampledGreenOne_nonneg 0 ℓ hy hz
  have hnn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ stepKer 0 ℓ y u * sampledGreenOne 0 ℓ u z := fun u hu =>
    mul_nonneg (stepKer_nonneg 0 ℓ hy (le_of_lt hu)) (sampledGreenOne_nonneg 0 ℓ (le_of_lt hu) hz)
  have e1 : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (stepKer 0 ℓ y u * sampledGreenOne 0 ℓ u z) =
      ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (stepKer 0 ℓ y u) * ENNReal.ofReal (sampledGreenOne 0 ℓ u z) :=
    setLIntegral_congr_fun measurableSet_Ioi fun u hu => ENNReal.ofReal_mul (stepKer_nonneg 0 ℓ hy (le_of_lt hu))
  have hfin : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (stepKer 0 ℓ y u * sampledGreenOne 0 ℓ u z) =
      ENNReal.ofReal (sampledGreenOne 0 ℓ y z - stepKer 0 ℓ y z) := by
    rw [e1, ENNReal.ofReal_sub _ hK0]
    exact ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top h
  have hle : stepKer 0 ℓ y z ≤ sampledGreenOne 0 ℓ y z := by
    have : ENNReal.ofReal (stepKer 0 ℓ y z) ≤ ENNReal.ofReal (sampledGreenOne 0 ℓ y z) := h ▸ le_add_self
    exact (ENNReal.ofReal_le_ofReal_iff hG0).1 this
  have hm : Measurable fun u => stepKer 0 ℓ y u * sampledGreenOne 0 ℓ u z :=
    (measurable_stepKer 0 ℓ y).mul (measurable_sampledGreenOne_left 0 ℓ z)
  have hint : IntegrableOn (fun u => stepKer 0 ℓ y u * sampledGreenOne 0 ℓ u z) (Ioi 0) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hnn)), hfin]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hnn))
    hm.aestronglyMeasurable, hfin, ENNReal.toReal_ofReal (sub_nonneg.2 hle)]

/-- The kernel of `P_ℓ` at δ = 0: `e^{dℓ} p^{γ,+}_ℓ(y,u) = e^{γ(u−y)} p⁺_ℓ(y,u)` (`stepKer 0 = p⁺_ℓ`). -/
theorem exp_mul_killedDriftDens_eq_stepKer_crit {d : ℕ} {γ : ℝ} (hγd : γ ^ 2 = 2 * d) (ℓ y u : ℝ) :
    Real.exp (d * ℓ) * killedDriftDens γ ℓ y u = Real.exp (γ * (u - y)) * stepKer 0 ℓ y u :=
  MinkowskiContent.Killed.exp_mul_killedDriftDens_eq (δ := 0) (d := (d : ℝ)) (by rw [hγd]; ring) ℓ y u

section Step

variable {d : ℕ} {γ ℓ η A T : ℝ} {q : ℝ → ℝ}

/-- **The one-step identity of the potential at δ = 0** ((11.4), "`P F_T = F_T − q_T`", MK l. 1611–1614): for `y ≥ 0`,
`∫_0^∞ e^{dℓ}p^{γ,+}_ℓ(y,z) q(z) dz + ∫_0^∞ e^{dℓ}p^{γ,+}_ℓ(y,u) Φ(u) du = Φ(y)`. -/
theorem integral_kernel_add_potFun_crit (hγd : γ ^ 2 = 2 * d) (hℓ : 0 < ℓ) (hη : 0 < η) (hqm : Measurable q)
    (hq : ∀ z, Real.exp (γ * z) * |q z| ≤ A * Real.exp (-(η * |z - T|))) {y : ℝ} (hy : 0 ≤ y) :
    (∫ z in Ioi 0, Real.exp (d * ℓ) * killedDriftDens γ ℓ y z * q z) +
        ∫ u in Ioi 0, Real.exp (d * ℓ) * killedDriftDens γ ℓ y u * potFun 0 γ ℓ q u = potFun 0 γ ℓ q y := by
  set μ := volume.restrict (Ioi (0 : ℝ)) with hμ
  set H : ℝ × ℝ → ℝ := fun p => Real.exp (d * ℓ) * killedDriftDens γ ℓ y p.1 *
    (q p.2 * (Real.exp (γ * (p.2 - p.1)) * sampledGreenOne 0 ℓ p.1 p.2)) with hH
  have hHm : Measurable H :=
    (measurable_const.mul ((MinkowskiContent.Killed.measurable_killedDriftDens γ ℓ y).comp measurable_fst)).mul
      (measurable_potFun_integrand 0 γ ℓ hqm)
  have hsec : ∀ z, 0 < z → ∀ u, 0 < u → H (u, z) =
      q z * Real.exp (γ * (z - y)) * (stepKer 0 ℓ y u * sampledGreenOne 0 ℓ u z) := by
    intro z _ u _
    simp only [hH]
    rw [exp_mul_killedDriftDens_eq_stepKer_crit hγd ℓ y u]
    have : Real.exp (γ * (u - y)) * Real.exp (γ * (z - u)) = Real.exp (γ * (z - y)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [← this]; ring
  have hsecI : ∀ z, 0 < z → Integrable (fun u => H (u, z)) μ ∧
      ∫ u, H (u, z) ∂μ = q z * Real.exp (γ * (z - y)) * (sampledGreenOne 0 ℓ y z - stepKer 0 ℓ y z) := by
    intro z hz
    obtain ⟨hi, he⟩ := integral_resolvent_crit hℓ hy hz.le
    have hcongr : (fun u => H (u, z)) =ᵐ[μ] fun u =>
        q z * Real.exp (γ * (z - y)) * (stepKer 0 ℓ y u * sampledGreenOne 0 ℓ u z) :=
      (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => hsec z hz u hu)
    refine ⟨(hi.const_mul _).congr hcongr.symm, ?_⟩
    rw [integral_congr_ae hcongr, integral_const_mul, he]
  have hsecN : ∀ z, 0 < z → ∫ u, ‖H (u, z)‖ ∂μ =
      |q z| * Real.exp (γ * (z - y)) * (sampledGreenOne 0 ℓ y z - stepKer 0 ℓ y z) := by
    intro z hz
    obtain ⟨hi, he⟩ := integral_resolvent_crit hℓ hy hz.le
    have hcongr : (fun u => ‖H (u, z)‖) =ᵐ[μ] fun u =>
        |q z| * Real.exp (γ * (z - y)) * (stepKer 0 ℓ y u * sampledGreenOne 0 ℓ u z) := by
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => ?_)
      simp only
      rw [hsec z hz u hu, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_nonneg (mul_nonneg (stepKer_nonneg 0 ℓ hy (le_of_lt hu))
          (sampledGreenOne_nonneg 0 ℓ (le_of_lt hu) hz.le))]
    rw [integral_congr_ae hcongr, integral_const_mul, he]
  have hKG : ∀ z ∈ Ioi (0 : ℝ), stepKer 0 ℓ y z ≤ sampledGreenOne 0 ℓ y z := by
    intro z hz
    have := (integral_resolvent_crit hℓ hy (le_of_lt hz)).2
    have h0 : 0 ≤ ∫ u in Ioi (0 : ℝ), stepKer 0 ℓ y u * sampledGreenOne 0 ℓ u z :=
      setIntegral_nonneg measurableSet_Ioi fun u hu =>
        mul_nonneg (stepKer_nonneg 0 ℓ hy (le_of_lt hu)) (sampledGreenOne_nonneg 0 ℓ (le_of_lt hu) (le_of_lt hz))
    linarith
  have hdom : ∀ z ∈ Ioi (0 : ℝ), ∀ c, 0 ≤ c → c ≤ sampledGreenOne 0 ℓ y z →
      ‖q z * Real.exp (γ * (z - y)) * c‖ ≤ 2 * c1Const 0 ℓ * harmonicH0 γ y * (A * Real.exp (-(η * |z - T|))) := by
    intro z hz c hc0 hcG
    have h1 := abs_potFun_integrand_le_crit (γ := γ) hℓ hq hy (le_of_lt hz) (q := q) (A := A)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hc0]
    refine le_trans ?_ h1
    rw [abs_mul, abs_of_nonneg (exp_mul_sampledGreenOne_nonneg 0 γ ℓ hy (le_of_lt hz))]
    calc |q z| * Real.exp (γ * (z - y)) * c ≤ |q z| * Real.exp (γ * (z - y)) * sampledGreenOne 0 ℓ y z := by
          gcongr
      _ = |q z| * (Real.exp (γ * (z - y)) * sampledGreenOne 0 ℓ y z) := by ring
  have hmaj : Integrable (fun z => 2 * c1Const 0 ℓ * harmonicH0 γ y * (A * Real.exp (-(η * |z - T|)))) μ :=
    ((integrable_exp_neg_abs_sub hη T).const_mul A).const_mul _ |>.integrableOn
  have hHi : Integrable H (μ.prod μ) := by
    refine (integrable_prod_iff' hHm.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · exact (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun z hz => (hsecI z hz).1)
    · have hbd : ∀ z ∈ Ioi (0 : ℝ), ‖∫ u, ‖H (u, z)‖ ∂μ‖ ≤
          2 * c1Const 0 ℓ * harmonicH0 γ y * (A * Real.exp (-(η * |z - T|))) := by
        intro z hz
        rw [hsecN z hz, Real.norm_eq_abs]
        have hK := hKG z hz
        have hd := hdom z hz _ (sub_nonneg.2 hK) (sub_le_self _ (stepKer_nonneg 0 ℓ hy (le_of_lt hz)))
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (sub_nonneg.2 hK)] at hd
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) (sub_nonneg.2 hK))]
        exact hd
      exact hmaj.mono' (hHm.norm.stronglyMeasurable.integral_prod_left' (μ := μ)).aestronglyMeasurable
        ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hbd))
  have hswap := integral_integral_swap (μ := μ) (ν := μ) (f := fun u z => H (u, z)) hHi
  have hL : ∫ u, Real.exp (d * ℓ) * killedDriftDens γ ℓ y u * potFun 0 γ ℓ q u ∂μ = ∫ u, ∫ z, H (u, z) ∂μ ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [hH, potFun]
    rw [← integral_const_mul]
  have hR : ∫ z, ∫ u, H (u, z) ∂μ ∂μ =
      ∫ z, q z * Real.exp (γ * (z - y)) * (sampledGreenOne 0 ℓ y z - stepKer 0 ℓ y z) ∂μ :=
    integral_congr_ae ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun z hz => (hsecI z hz).2))
  have hK : ∫ z, Real.exp (d * ℓ) * killedDriftDens γ ℓ y z * q z ∂μ =
      ∫ z, q z * Real.exp (γ * (z - y)) * stepKer 0 ℓ y z ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    rw [exp_mul_killedDriftDens_eq_stepKer_crit hγd ℓ y z]; ring
  have hqe : Measurable fun z => q z * Real.exp (γ * (z - y)) :=
    hqm.mul (Real.measurable_exp.comp (measurable_const.mul (measurable_id.sub_const y)))
  have hi1 : Integrable (fun z => q z * Real.exp (γ * (z - y)) * stepKer 0 ℓ y z) μ :=
    hmaj.mono' (hqe.mul (measurable_stepKer 0 ℓ y)).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun z hz =>
        hdom z hz _ (stepKer_nonneg 0 ℓ hy (le_of_lt hz)) (hKG z hz)))
  have hi2 : Integrable (fun z => q z * Real.exp (γ * (z - y)) *
      (sampledGreenOne 0 ℓ y z - stepKer 0 ℓ y z)) μ :=
    hmaj.mono' (hqe.mul ((measurable_sampledGreenOne_right 0 ℓ y).sub
        (measurable_stepKer 0 ℓ y))).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun z hz =>
        hdom z hz _ (sub_nonneg.2 (hKG z hz)) (sub_le_self _ (stepKer_nonneg 0 ℓ hy (le_of_lt hz)))))
  rw [hK, hL, hswap, hR, ← integral_add hi1 hi2, potFun]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  ring

end Step

/-- The kernel of `P_ℓ` is integrable on `(0,∞)` and `Φ` is bounded there: the three integrable pieces of `P_ℓ F`. -/
theorem integrable_kernel_mul_potFun_crit {d : ℕ} {γ ℓ η A : ℝ} (hγ : 0 < γ) (hℓ : 0 < ℓ) (hη : 0 < η)
    {m : ℝ → ℝ} (hm : Measurable m) (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) (T : ℝ) {y : ℝ}
    (hy : 0 ≤ y) :
    IntegrableOn (fun z => Real.exp (d * ℓ) * killedDriftDens γ ℓ y z * qFun γ T m z) (Ioi 0) ∧
      IntegrableOn (fun z => Real.exp (d * ℓ) * killedDriftDens γ ℓ y z * potFun 0 γ ℓ (qFun γ T m) z) (Ioi 0) ∧
      IntegrableOn (fun z => Real.exp (d * ℓ) * killedDriftDens γ ℓ y z * harmonicH0 γ z) (Ioi 0) := by
  have hK'i := integrableOn_kernel d γ hℓ hy
  have hqm := measurable_qFun γ T hm
  have hq := exp_mul_abs_qFun_le (T := T) hmA
  refine ⟨hK'i.mul_bdd (c := A) hqm.aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact abs_qFun_le_const hγ.le hη.le hmA z), ?_, ?_⟩
  · refine hK'i.mul_bdd (c := 4 * c1Const 0 ℓ / η * A * (1 / γ)) (measurable_potFun 0 γ ℓ hqm).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun z hz => ?_))
    rw [Real.norm_eq_abs]
    have hA := nonneg_of_envelope hmA
    have := c1Const_nonneg 0 hℓ
    exact (abs_potFun_le_crit hℓ hη hq (le_of_lt hz)).trans
      (mul_le_mul_of_nonneg_left (harmonicH0_le_inv hγ z) (by positivity))
  · refine hK'i.mul_bdd (c := 1 / γ) (Chaos.measurable_harmonicH0 γ).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun z hz => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (harmonicH0_nonneg γ (le_of_lt hz))]
    exact harmonicH0_le_inv hγ z

/-- **`P_ℓ F_T = F_T − q_T` on `(0, ∞)`** at δ = 0 ((11.4), MK l. 1611–1614), `F_T = 1{y>0}(q_T + Φ)`. -/
theorem killedOpR_fFun_crit {d : ℕ} {γ ℓ η A : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) (hℓ : 0 < ℓ) (hη : 0 < η)
    {m : ℝ → ℝ} (hm : Measurable m) (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) (T : ℝ) {y : ℝ}
    (hy : 0 < y) :
    killedOpR d γ ℓ (fFun γ 0 γ ℓ T m) y = fFun γ 0 γ ℓ T m y - qFun γ T m y := by
  obtain ⟨hi1, hi2, -⟩ := integrable_kernel_mul_potFun_crit (d := d) hγ hℓ hη hm hmA T hy.le
  have hcongr : ∀ z ∈ Ioi (0 : ℝ), Real.exp (d * ℓ) * killedDriftDens γ ℓ y z * fFun γ 0 γ ℓ T m z =
      Real.exp (d * ℓ) * killedDriftDens γ ℓ y z * qFun γ T m z +
        Real.exp (d * ℓ) * killedDriftDens γ ℓ y z * potFun 0 γ ℓ (qFun γ T m) z := by
    intro z hz
    rw [fFun, indicator_of_mem hz]
    ring
  have h := integral_kernel_add_potFun_crit hγd hℓ hη (measurable_qFun γ T hm)
    (exp_mul_abs_qFun_le (T := T) hmA) hy.le (A := A)
  rw [MinkowskiContent.Filtration.killedOpR_eq_integral_kernel d γ hy.le hℓ (measurable_fFun hm),
    setIntegral_congr_fun measurableSet_Ioi hcongr, integral_add hi1 hi2, h, fFun,
    indicator_of_mem (show y ∈ Ioi (0 : ℝ) from hy)]
  ring

/-- **`P_ℓ g_T = g_T − q_T` on `(0, ∞)`** at δ = 0 (MK l. 1614, with `P h₀ = h₀`, KC-K
`CriticalCase.MK.Filtration.killedOpR_harmonicH0`). -/
theorem killedOpR_gFun0 {d : ℕ} {γ ℓ η A : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) (hℓ : 0 < ℓ) (hη : 0 < η)
    {m : ℝ → ℝ} (hm : Measurable m) (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) (T : ℝ) {y : ℝ}
    (hy : 0 < y) :
    killedOpR d γ ℓ (gFun0 γ ℓ T m) y = gFun0 γ ℓ T m y - qFun γ T m y := by
  obtain ⟨hi1, hi2, hi3⟩ := integrable_kernel_mul_potFun_crit (d := d) hγ hℓ hη hm hmA T hy.le
  set c := mConst γ ℓ m with hc
  have hcongr : ∀ z ∈ Ioi (0 : ℝ), Real.exp (d * ℓ) * killedDriftDens γ ℓ y z * gFun0 γ ℓ T m z =
      Real.exp (d * ℓ) * killedDriftDens γ ℓ y z * qFun γ T m z +
        Real.exp (d * ℓ) * killedDriftDens γ ℓ y z * potFun 0 γ ℓ (qFun γ T m) z -
          c * (Real.exp (d * ℓ) * killedDriftDens γ ℓ y z * harmonicH0 γ z) := by
    intro z hz
    rw [gFun0_of_pos γ ℓ T m hz]
    ring
  have e3 : ∫ z in Ioi 0, c * (Real.exp (d * ℓ) * killedDriftDens γ ℓ y z * harmonicH0 γ z) =
      c * harmonicH0 γ y := by
    rw [integral_const_mul, ← MinkowskiContent.Filtration.killedOpR_eq_integral_kernel d γ hy.le hℓ
      (Chaos.measurable_harmonicH0 γ), Filtration.killedOpR_harmonicH0 hγd hy hℓ.le]
  have h := integral_kernel_add_potFun_crit hγd hℓ hη (measurable_qFun γ T hm)
    (exp_mul_abs_qFun_le (T := T) hmA) hy.le (A := A)
  have hi12 : IntegrableOn (fun z => Real.exp (d * ℓ) * killedDriftDens γ ℓ y z * qFun γ T m z +
      Real.exp (d * ℓ) * killedDriftDens γ ℓ y z * potFun 0 γ ℓ (qFun γ T m) z) (Ioi 0) := hi1.add hi2
  rw [MinkowskiContent.Filtration.killedOpR_eq_integral_kernel d γ hy.le hℓ (measurable_gFun0 γ ℓ T hm),
    setIntegral_congr_fun measurableSet_Ioi hcongr, integral_sub hi12 (hi3.const_mul c),
    integral_add hi1 hi2, e3, h, gFun0_of_pos γ ℓ T m hy]
  ring

/-- **The potential as a sum over generations at δ = 0** (`[0, ∞]`): for `y ≥ 0` and Borel `f ≥ 0`,
`∫_0^∞ f(z) e^{γ(z−y)} G_{0,ℓ}(y,z) dz = Σ_{k ≥ 0} (P_{(k+1)ℓ} f)(y)`. -/
theorem lintegral_potential_eq_tsum_crit {d : ℕ} {γ : ℝ} (hγd : γ ^ 2 = 2 * d) {ℓ : ℝ} (hℓ : 0 < ℓ) {y : ℝ}
    (hy : 0 ≤ y) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z in Ioi 0, f z * ENNReal.ofReal (Real.exp (γ * (z - y)) * sampledGreenOne 0 ℓ y z) =
      ∑' k : ℕ, killedOp d γ ((k + 1) * ℓ) f y := by
  have hk : ∀ k : ℕ, 0 < ((k : ℝ) + 1) * ℓ := fun k => by positivity
  simp_rw [MinkowskiContent.Filtration.killedOp_eq_lintegral_kernel d γ y (hk _) hf]
  rw [← lintegral_tsum (f := fun (k : ℕ) z => f z * ENNReal.ofReal (Real.exp (d * ((k + 1) * ℓ)) *
      killedDriftDens γ ((k + 1) * ℓ) y z)) fun k => (hf.mul ((MinkowskiContent.Killed.measurable_killedDriftDens
        γ _ y).const_mul _).ennreal_ofReal).aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
  rw [ENNReal.tsum_mul_left]
  congr 1
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ofReal_sampledGreenOne_crit hℓ hy (le_of_lt hz),
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [exp_mul_killedDriftDens_eq_stepKer_crit hγd, ENNReal.ofReal_mul (Real.exp_pos _).le, stepKer,
    ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul (Real.exp_pos _).le]

/-- `P_0 f = f` on `(0, ∞)` (`[0, ∞]` form). -/
theorem killedOp_zero_eq (d : ℕ) (γ : ℝ) (f : ℝ → ℝ≥0∞) {y : ℝ} (hy : 0 < y) : killedOp d γ 0 f y = f y := by
  have hfull : ∀ᵐ w ∂BouRabeeGwynne.realWienerLaw, w ∈ survPath y γ (0 : ℝ).toNNReal := by
    filter_upwards [LBMHigherDim.DMS.ae_realWiener_zero] with w hw u hu
    have hu0 : u = 0 := by simpa using hu
    subst hu0
    simp [hw, hy]
  rw [killedOp, Measure.restrict_eq_self_of_ae_mem hfull]
  have h2 : ∫⁻ w, f (y + γ * 0 + w (0 : ℝ).toNNReal) ∂BouRabeeGwynne.realWienerLaw =
      ∫⁻ _w, f y ∂BouRabeeGwynne.realWienerLaw := by
    refine lintegral_congr_ae ?_
    filter_upwards [LBMHigherDim.DMS.ae_realWiener_zero] with w hw
    simp [hw]
  rw [h2, lintegral_const, measure_univ, mul_one, mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul]

/-- `P_0 f = f` on `(0, ∞)` (real form). -/
theorem killedOpR_zero_eq (d : ℕ) (γ : ℝ) (f : ℝ → ℝ) {y : ℝ} (hy : 0 < y) : killedOpR d γ 0 f y = f y := by
  have hfull : ∀ᵐ w ∂BouRabeeGwynne.realWienerLaw, w ∈ survPath y γ (0 : ℝ).toNNReal := by
    filter_upwards [LBMHigherDim.DMS.ae_realWiener_zero] with w hw u hu
    have hu0 : u = 0 := by simpa using hu
    subst hu0
    simp [hw, hy]
  rw [killedOpR, Measure.restrict_eq_self_of_ae_mem hfull]
  have h2 : ∫ w, f (y + γ * 0 + w (0 : ℝ).toNNReal) ∂BouRabeeGwynne.realWienerLaw =
      ∫ _w, f y ∂BouRabeeGwynne.realWienerLaw := by
    refine integral_congr_ae ?_
    filter_upwards [LBMHigherDim.DMS.ae_realWiener_zero] with w hw
    simp [hw]
  rw [h2, integral_const, probReal_univ, one_smul, mul_zero, Real.exp_zero, one_mul]

/-- Translation on a half-line: `∫_{(s,∞)} f(z − T) dz = ∫_{(s−T,∞)} f`. -/
theorem setIntegral_Ioi_comp_sub (f : ℝ → ℝ) (s T : ℝ) :
    ∫ z in Ioi s, f (z - T) = ∫ u in Ioi (s - T), f u := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  have h := integral_sub_right_eq_self (μ := (volume : Measure ℝ)) (fun u => (Ioi (s - T)).indicator f u) T
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : s < z
  · have hz' : s - T < z - T := by linarith
    simp [indicator, hz, hz']
  · have hz' : ¬ s - T < z - T := by intro h'; exact hz (by linarith)
    simp [indicator, hz, hz']

/-- The potential formula of (11.4) at P0: `Φ(y) = e^{−γy} ∫_{−T}^∞ e^{γu} G_{0,ℓ}(y, T+u) m(u) du`. -/
theorem potFun_qFun_eq_crit (γ ℓ T : ℝ) (m : ℝ → ℝ) (y : ℝ) :
    potFun 0 γ ℓ (qFun γ T m) y =
      Real.exp (-(γ * y)) * ∫ u in Ioi (-T), Real.exp (γ * u) * sampledGreenOne 0 ℓ y (T + u) * m u := by
  have hcongr : ∀ z ∈ Ioi (0 : ℝ), qFun γ T m z * (Real.exp (γ * (z - y)) * sampledGreenOne 0 ℓ y z) =
      Real.exp (-(γ * y)) * (Real.exp (γ * (z - T)) * sampledGreenOne 0 ℓ y (T + (z - T)) * m (z - T)) := by
    intro z hz
    rw [qFun_of_pos γ T m hz, show T + (z - T) = z by ring]
    have e : Real.exp (-(γ * T)) * Real.exp (γ * (z - y)) = Real.exp (-(γ * y)) * Real.exp (γ * (z - T)) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    calc Real.exp (-(γ * T)) * m (z - T) * (Real.exp (γ * (z - y)) * sampledGreenOne 0 ℓ y z)
        = (Real.exp (-(γ * T)) * Real.exp (γ * (z - y))) * sampledGreenOne 0 ℓ y z * m (z - T) := by ring
      _ = _ := by rw [e]; ring
  rw [potFun, setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    setIntegral_Ioi_comp_sub (fun u => Real.exp (γ * u) * sampledGreenOne 0 ℓ y (T + u) * m u) 0 T, zero_sub]

/-! ## Node `MK:eq11.4` -/

/-- **The potential series converges to `F_T`** (real form, `y > 0`): `Σ_{k ≥ 0} P_{kℓ} q_T(y) = F_T(y)`, the terms
`k ≥ 1` being `∫_0^∞ q_T(z) e^{γ(z−y)} p⁺_{kℓ}(y,z) dz` ((11.7)) and the series converging absolutely in `L¹(dz)`. -/
theorem hasSum_killedOpR_qFun_crit {d : ℕ} {γ ℓ η A : ℝ} (hγd : γ ^ 2 = 2 * d) (hℓ : 0 < ℓ) (hη : 0 < η)
    {m : ℝ → ℝ} (hm : Measurable m) (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) (T : ℝ) {y : ℝ}
    (hy : 0 < y) :
    HasSum (fun k : ℕ => killedOpR d γ (k * ℓ) (qFun γ T m) y) (fFun γ 0 γ ℓ T m y) := by
  set q := qFun γ T m with hqdef
  have hqm : Measurable q := measurable_qFun γ T hm
  have hq := exp_mul_abs_qFun_le (T := T) hmA
  set F : ℕ → ℝ → ℝ := fun n z => q z * (Real.exp (γ * (z - y)) * killedDens ((n + 1) * ℓ) y z) with hF
  have hFm : ∀ n, Measurable (F n) := fun n =>
    hqm.mul ((Real.measurable_exp.comp (measurable_const.mul (measurable_id.sub_const y))).mul
      (MinkowskiContent.Killed.measurable_killedDens _ y))
  have hG := integrableOn_potFun_integrand_crit hℓ hη hqm hq hy.le (γ := γ)
  have hnormF : ∀ n, ∀ z ∈ Ioi (0 : ℝ), ‖F n z‖ₑ =
      ‖q z * Real.exp (γ * (z - y))‖ₑ * ENNReal.ofReal (killedDens ((n + 1) * ℓ) y z) := by
    intro n z hz
    simp only [hF]
    rw [← mul_assoc, enorm_mul, Real.enorm_of_nonneg (killedDens_nonneg _ hy.le (le_of_lt hz))]
  have hsumE : ∑' n, ∫⁻ z in Ioi 0, ‖F n z‖ₑ =
      ∫⁻ z in Ioi 0, ‖q z * (Real.exp (γ * (z - y)) * sampledGreenOne 0 ℓ y z)‖ₑ := by
    rw [← lintegral_tsum fun n => (hFm n).enorm.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
    rw [tsum_congr fun n => hnormF n z hz, ENNReal.tsum_mul_left, ← mul_assoc, enorm_mul (q z * _),
      Real.enorm_of_nonneg (sampledGreenOne_nonneg 0 ℓ hy.le (le_of_lt hz)), Killed.sampledGreenOne_zero_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun n => killedDens_nonneg _ hy.le (le_of_lt hz))
        (Killed.summable_and_sampledGreenOne_le_crit hℓ hy.le (le_of_lt hz)).1]
  have hfin : ∑' n, ∫⁻ z in Ioi 0, ‖F n z‖ₑ ≠ ∞ := by
    rw [hsumE]; exact hG.2.ne
  have hFi : ∀ n, IntegrableOn (F n) (Ioi 0) := fun n =>
    ⟨(hFm n).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_enorm]; exact (ENNReal.le_tsum n).trans_lt hfin.lt_top⟩
  have hsumN : Summable fun n => ∫ z in Ioi 0, ‖F n z‖ := by
    have e : ∀ n, ∫ z in Ioi 0, ‖F n z‖ = (∫⁻ z in Ioi 0, ‖F n z‖ₑ).toReal := fun n =>
      integral_norm_eq_lintegral_enorm (hFm n).aestronglyMeasurable
    simp_rw [e]
    exact ENNReal.summable_toReal hfin
  have hH := hasSum_integral_of_summable_integral_norm hFi hsumN
  have eT : ∫ z in Ioi 0, ∑' n, F n z = potFun 0 γ ℓ q y := by
    rw [potFun]
    refine setIntegral_congr_fun measurableSet_Ioi fun z _ => ?_
    simp only [hF]
    rw [tsum_mul_left, tsum_mul_left, Killed.sampledGreenOne_zero_eq]
  rw [eT] at hH
  have eK : ∀ n : ℕ, killedOpR d γ (((n + 1 : ℕ) : ℝ) * ℓ) q y = ∫ z in Ioi 0, F n z := by
    intro n
    rw [MinkowskiContent.Filtration.killedOpR_eq_integral_kernel d γ hy.le (by positivity) hqm]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [hF]
    push_cast
    rw [exp_mul_killedDriftDens_eq_crit hγd]
    ring
  have hH' : HasSum (fun n : ℕ => killedOpR d γ (((n + 1 : ℕ) : ℝ) * ℓ) q y) (potFun 0 γ ℓ q y) := by
    simp_rw [eK]; exact hH
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, Nat.cast_zero, zero_mul, killedOpR_zero_eq d γ q hy, fFun,
    indicator_of_mem (show y ∈ Ioi (0 : ℝ) from hy), add_sub_cancel_left]
  exact hH'

/-- **Node `MK:eq11.4`** ((11.4) at P0, MK l. 1607–1617), for every real `T` and `y > 0` (`P = P_ℓ = killedOpR d γ ℓ`,
`P^k` the time-`kℓ` killed operator; `F_T = fFun γ 0 γ ℓ T m`):
(i) the potential series of `|q_T|` converges, `Σ_k P^k|q_T|(y) < ∞`; (ii) `Σ_k P^k q_T(y) = F_T(y)`;
(iii) `P F_T = F_T − q_T`; (iv) `P h₀ = h₀`; (v) `F_T(y) = q_T(y) + e^{−γy} ∫_{−T}^∞ e^{γu} G_{0,ℓ}(y,T+u) m(u) du`. -/
theorem eq11_4 {d : ℕ} {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) {ℓ η A : ℝ} (hℓ : 0 < ℓ) (hη : 0 < η)
    {m : ℝ → ℝ} (hm : Measurable m) (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) (T : ℝ) {y : ℝ}
    (hy : 0 < y) :
    (∑' k : ℕ, killedOp d γ (k * ℓ) (fun z => ENNReal.ofReal |qFun γ T m z|) y ≠ ∞) ∧
      HasSum (fun k : ℕ => killedOpR d γ (k * ℓ) (qFun γ T m) y) (fFun γ 0 γ ℓ T m y) ∧
      killedOpR d γ ℓ (fFun γ 0 γ ℓ T m) y = fFun γ 0 γ ℓ T m y - qFun γ T m y ∧
      killedOpR d γ ℓ (harmonicH0 γ) y = harmonicH0 γ y ∧
      fFun γ 0 γ ℓ T m y = qFun γ T m y +
        Real.exp (-(γ * y)) * ∫ u in Ioi (-T), Real.exp (γ * u) * sampledGreenOne 0 ℓ y (T + u) * m u := by
  refine ⟨?_, hasSum_killedOpR_qFun_crit hγd hℓ hη hm hmA T hy, killedOpR_fFun_crit hγ hγd hℓ hη hm hmA T hy,
    Filtration.killedOpR_harmonicH0 hγd hy hℓ.le, ?_⟩
  · have hqm := measurable_qFun γ T hm
    have hF : Measurable fun z => ENNReal.ofReal |qFun γ T m z| := hqm.abs.ennreal_ofReal
    have hG := integrableOn_potFun_integrand_crit hℓ hη hqm (exp_mul_abs_qFun_le (T := T) hmA) hy.le (γ := γ)
    rw [tsum_eq_zero_add' ENNReal.summable]
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul]
    rw [killedOp_zero_eq d γ _ hy, ← lintegral_potential_eq_tsum_crit hγd hℓ hy.le hF]
    refine ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ?_⟩
    rw [setLIntegral_congr_fun measurableSet_Ioi fun z hz => by
      rw [← Real.enorm_eq_ofReal_abs, ← Real.enorm_of_nonneg (exp_mul_sampledGreenOne_nonneg 0 γ ℓ hy.le
        (le_of_lt hz)), ← enorm_mul]]
    exact hG.2.ne
  · rw [fFun, indicator_of_mem (show y ∈ Ioi (0 : ℝ) from hy), potFun_qFun_eq_crit]

/-! ## Node `MK:thm11.2#sampled-potential-comparison` -/

/-- The sampled-potential comparison for a kernel integrand (`[0, ∞]`, phase `t₀ ≥ 0`, sampled times `t_n ≥ ℓ`). -/
theorem tsum_ite_lintegral_killedDens_le_crit {ℓ t₀ : ℝ} (hℓ : 0 < ℓ) (ht₀ : 0 ≤ t₀) {a : ℝ} (ha : 0 ≤ a)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∑' n : ℕ, (if ℓ ≤ t₀ + n * ℓ then ∫⁻ z in Ioi 0, g z * ENNReal.ofReal (killedDens (t₀ + n * ℓ) a z) else 0) ≤
      ENNReal.ofReal (2 * √2 / ℓ) * ∫⁻ z in Ioi 0, ENNReal.ofReal (resolventR0 a z) * g z := by
  have e : ∀ n : ℕ, (if ℓ ≤ t₀ + n * ℓ then ∫⁻ z in Ioi 0, g z * ENNReal.ofReal (killedDens (t₀ + n * ℓ) a z)
      else 0) = ∫⁻ z in Ioi 0, g z *
        (if ℓ ≤ t₀ + n * ℓ then ENNReal.ofReal (killedDens (t₀ + n * ℓ) a z) else 0) := by
    intro n
    by_cases h : ℓ ≤ t₀ + n * ℓ
    · simp only [ite_eq_left h]
    · simp only [ite_eq_right h, mul_zero, lintegral_zero]
  have hmeas : ∀ n : ℕ, Measurable fun z => g z *
      (if ℓ ≤ t₀ + n * ℓ then ENNReal.ofReal (killedDens (t₀ + n * ℓ) a z) else 0) := by
    intro n
    by_cases h : ℓ ≤ t₀ + n * ℓ
    · simp only [ite_eq_left h]
      exact hg.mul (MinkowskiContent.Killed.measurable_killedDens _ a).ennreal_ofReal
    · simp only [ite_eq_right h, mul_zero]
      exact measurable_const
  rw [tsum_congr e, ← lintegral_tsum fun n => (hmeas n).aemeasurable]
  calc ∫⁻ z in Ioi 0, ∑' n : ℕ, g z *
        (if ℓ ≤ t₀ + n * ℓ then ENNReal.ofReal (killedDens (t₀ + n * ℓ) a z) else 0)
      ≤ ∫⁻ z in Ioi 0, g z * ENNReal.ofReal (2 * √2 / ℓ * resolventR0 a z) := by
        refine setLIntegral_mono' measurableSet_Ioi fun z hz => ?_
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul' le_rfl (Killed.tsum_ite_ofReal_killedDens_le_crit hℓ ht₀ ha (le_of_lt hz))
    _ = ENNReal.ofReal (2 * √2 / ℓ) * ∫⁻ z in Ioi 0, ENNReal.ofReal (resolventR0 a z) * g z := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun z => ?_
        rw [ENNReal.ofReal_mul (by positivity)]
        ring

/-- The sampled-potential comparison for a kernel integrand with phase `θ ≥ ℓ` (every sampled time counts). -/
theorem tsum_lintegral_killedDens_le_crit {ℓ θ : ℝ} (hℓ : 0 < ℓ) (hθ : ℓ ≤ θ) {a : ℝ} (ha : 0 ≤ a)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∑' n : ℕ, ∫⁻ z in Ioi 0, g z * ENNReal.ofReal (killedDens (θ + n * ℓ) a z) ≤
      ENNReal.ofReal (2 * √2 / ℓ) * ∫⁻ z in Ioi 0, ENNReal.ofReal (resolventR0 a z) * g z := by
  refine le_trans (le_of_eq (tsum_congr fun n => ?_))
    (tsum_ite_lintegral_killedDens_le_crit hℓ (hℓ.le.trans hθ) ha hg)
  rw [ite_eq_left]
  have : 0 ≤ (n : ℝ) * ℓ := by positivity
  linarith

/-- **Node `MK:thm11.2#sampled-potential-comparison`** (MK l. 1605–1606 at P0): for `ℓ > 0`, a phase `t₀ ≥ 0`,
`t_n = t₀ + nℓ`, every `a > 0` and Borel `f ≥ 0`,
`Σ_{n : t_n ≥ ℓ} e^{d t_n} E_a[f(Y_{t_n}); t_n < τ] ≤ C ∫_0^∞ e^{γ(y−a)} R₀(a,y) f(y) dy` with `C = 2√2/ℓ`
(independent of `a`, `f`, `t₀`); `e^{dt} E_a[f(Y_t); t < τ] = killedOp d γ t f a`. -/
theorem tsum_ite_killedOp_le_crit {d : ℕ} {γ : ℝ} (hγd : γ ^ 2 = 2 * d) {ℓ t₀ : ℝ} (hℓ : 0 < ℓ) (ht₀ : 0 ≤ t₀)
    {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∑' n : ℕ, (if ℓ ≤ t₀ + n * ℓ then killedOp d γ (t₀ + n * ℓ) f a else 0) ≤
      ENNReal.ofReal (2 * √2 / ℓ) *
        ∫⁻ y in Ioi 0, ENNReal.ofReal (Real.exp (γ * (y - a)) * resolventR0 a y) * f y := by
  have hg : Measurable fun z => ENNReal.ofReal (Real.exp (γ * (z - a))) * f z :=
    (Real.measurable_exp.comp (measurable_const.mul (measurable_id.sub_const a))).ennreal_ofReal.mul hf
  have e : ∀ n : ℕ, (if ℓ ≤ t₀ + n * ℓ then killedOp d γ (t₀ + n * ℓ) f a else 0) =
      if ℓ ≤ t₀ + n * ℓ then ∫⁻ z in Ioi 0, (ENNReal.ofReal (Real.exp (γ * (z - a))) * f z) *
        ENNReal.ofReal (killedDens (t₀ + n * ℓ) a z) else 0 := by
    intro n
    by_cases h : ℓ ≤ t₀ + n * ℓ
    · rw [ite_eq_left h, ite_eq_left h,
        MinkowskiContent.Filtration.killedOp_eq_lintegral_kernel d γ a (hℓ.trans_le h) hf]
      refine setLIntegral_congr_fun measurableSet_Ioi fun z _ => ?_
      rw [exp_mul_killedDriftDens_eq_crit hγd, ENNReal.ofReal_mul (Real.exp_pos _).le]
      ring
    · rw [ite_eq_right h, ite_eq_right h]
  rw [tsum_congr e]
  refine (tsum_ite_lintegral_killedDens_le_crit hℓ ht₀ ha.le hg).trans (le_of_eq ?_)
  congr 1
  refine lintegral_congr fun z => ?_
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
  ring

/-- The sampled-potential comparison with a phase `θ ≥ ℓ` (all sampled times): `Σ_n (P_{θ+nℓ} f)(a) ≤ C ∫ …`. -/
theorem tsum_killedOp_le_crit {d : ℕ} {γ : ℝ} (hγd : γ ^ 2 = 2 * d) {ℓ θ : ℝ} (hℓ : 0 < ℓ) (hθ : ℓ ≤ θ)
    {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∑' n : ℕ, killedOp d γ (θ + n * ℓ) f a ≤
      ENNReal.ofReal (2 * √2 / ℓ) *
        ∫⁻ y in Ioi 0, ENNReal.ofReal (Real.exp (γ * (y - a)) * resolventR0 a y) * f y := by
  refine le_trans (le_of_eq (tsum_congr fun n => ?_)) (tsum_ite_killedOp_le_crit hγd hℓ (hℓ.le.trans hθ) ha hf)
  rw [ite_eq_left]
  have : 0 ≤ (n : ℝ) * ℓ := by positivity
  linarith

/-! ## Node `MK:thm11.2#absolute-first-moments` -/

theorem killedExp_const_mul (a t : ℝ) {c : ℝ≥0∞} (hc : c ≠ ∞) (g : ℝ → ℝ≥0∞) :
    killedExp a t (fun y => c * g y) = c * killedExp a t g :=
  lintegral_const_mul' c _ hc

/-- `Σ_n κ⁺_{t₀+nℓ}(T) ≤ 1 + (2√2/ℓ)(2a)(2/η)` (generation `0` by `κ⁺ ≤ 1`; the others by the sampled-potential
comparison with phase `t₀ + ℓ` and `R₀(a, ·) ≤ 2a`), uniformly in the real `T`. -/
theorem tsum_occKappaK_le_crit {ℓ t₀ η : ℝ} (hℓ : 0 < ℓ) (ht₀ : 0 ≤ t₀) (hη : 0 < η) {a : ℝ} (ha : 0 < a)
    (T : ℝ) :
    ∑' n : ℕ, occKappaK a η (t₀ + n * ℓ) T ≤
      1 + ENNReal.ofReal (2 * √2 / ℓ) * (ENNReal.ofReal (2 * a) * ENNReal.ofReal (2 / η)) := by
  have hg := measurable_exp_neg_abs_sub η T
  rw [tsum_eq_zero_add' ENNReal.summable]
  refine add_le_add (occKappaK_le_one a hη.le _ T) ?_
  have e : ∀ n : ℕ, occKappaK a η (t₀ + ((n + 1 : ℕ) : ℝ) * ℓ) T =
      ∫⁻ z in Ioi 0, ENNReal.ofReal (Real.exp (-(η * |z - T|))) *
        ENNReal.ofReal (killedDens ((t₀ + ℓ) + n * ℓ) a z) := by
    intro n
    have e1 : t₀ + ((n + 1 : ℕ) : ℝ) * ℓ = (t₀ + ℓ) + n * ℓ := by push_cast; ring
    rw [e1, occKappaK, killedExp_eq_lintegral ha (by positivity) hg]
  rw [tsum_congr e]
  refine (tsum_lintegral_killedDens_le_crit hℓ (by linarith) ha.le hg).trans (mul_le_mul' le_rfl ?_)
  calc ∫⁻ z in Ioi 0, ENNReal.ofReal (resolventR0 a z) * ENNReal.ofReal (Real.exp (-(η * |z - T|)))
      ≤ ∫⁻ z in Ioi 0, ENNReal.ofReal (2 * a) * ENNReal.ofReal (Real.exp (-(η * |z - T|))) :=
        setLIntegral_mono' measurableSet_Ioi fun z _ =>
          mul_le_mul' (ENNReal.ofReal_le_ofReal (Killed.resolventR0_le_left a z)) le_rfl
    _ ≤ ∫⁻ z, ENNReal.ofReal (2 * a) * ENNReal.ofReal (Real.exp (-(η * |z - T|))) :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (2 * a) * ENNReal.ofReal (2 / η) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_exp_neg_abs_sub hη T]

/-- The constant of the absolute first moments at δ = 0: `e^{−γa}(1 + (2√2/ℓ)(2a)(2/η))`. -/
def absConst0 (γ a ℓ η : ℝ) : ℝ := Real.exp (-(γ * a)) * (1 + 2 * √2 / ℓ * (2 * a) * (2 / η))

theorem absConst0_nonneg (γ : ℝ) {a ℓ η : ℝ} (ha : 0 < a) (hℓ : 0 < ℓ) (hη : 0 < η) : 0 ≤ absConst0 γ a ℓ η := by
  unfold absConst0; positivity

theorem one_add_ofReal_le_eq {a ℓ η : ℝ} (ha : 0 < a) (hℓ : 0 < ℓ) (hη : 0 < η) :
    (1 : ℝ≥0∞) + ENNReal.ofReal (2 * √2 / ℓ) * (ENNReal.ofReal (2 * a) * ENNReal.ofReal (2 / η)) =
      ENNReal.ofReal (1 + 2 * √2 / ℓ * (2 * a) * (2 / η)) := by
  rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * a),
    ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * √2 / ℓ), ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one (by positivity : (0 : ℝ) ≤ 2 * √2 / ℓ * (2 * a * (2 / η)))]
  congr 1; ring

section Absolute

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} {𝒵 : Type*}
  [MeasurableSpace 𝒵]

/-- **One generation at one point** (δ = 0): `E|e^{dt} 1{t<τ} φ(Y_t − T, Z)| ≤ e^{−γa} A₁ e^{γT} κ⁺_t(T)`. -/
theorem lintegral_markVar_le_crit (hW : IsWhiteNoise P W) {γ : ℝ} (hγd : γ ^ 2 = 2 * d) {a : ℝ} (ha : 0 < a)
    {t : ℝ} (ht : 0 ≤ t) (x : Rd d) (T : ℝ) {S : Set (Rd d)} {Z : Rd d → Ω → 𝒵}
    (hZ : Measurable[wnsSigma P W S (Real.exp (-t))] (Z x)) {ν : Measure 𝒵} (hlaw : P.map (Z x) = ν)
    {φ : ℝ → 𝒵 → ℝ} {η p A₁ Ap : ℝ} (hφ : IsEnvelope ν φ γ η p A₁ Ap) :
    ∫⁻ ω, ‖markVar P W γ a t T φ Z x ω‖ₑ ∂P ≤
      ENNReal.ofReal (Real.exp (-(γ * a))) * ENNReal.ofReal (A₁ * Real.exp (γ * T)) * occKappaK a η t T := by
  simp_rw [enorm_markVar]
  have hF : Measurable fun p : ℝ × 𝒵 => ‖φ (p.1 - T) p.2‖ₑ :=
    (hφ.meas.comp ((measurable_fst.sub_const T).prodMk measurable_snd)).enorm
  refine (le_of_eq (lintegral_alive_mark_eq_crit hW hγd ha ht x hZ hF)).trans ?_
  rw [mul_assoc, hlaw]
  refine mul_le_mul' le_rfl ?_
  rw [occKappaK, ← killedExp_const_mul a t ENNReal.ofReal_ne_top]
  refine killedExp_mono a t fun y => ?_
  rw [← exp_mul_envelope γ η A₁ T y]
  exact mul_le_mul' le_rfl (hφ.one (y - T))

/-- **(A) at δ = 0** (absolute first moments, uniform in `T`): for weights with `‖w_n‖₁ ≤ B`,
`E Σ_n ∫ |w_n(x)| e^{dt_n} 1{t_n<τ_a(x)} |φ(Y^a_{t_n}(x) − T, Z_n(x))| dx ≤ B e^{−γa}(1 + (2√2/ℓ)(2a)(2/η)) A₁ e^{γT}`. -/
theorem lintegral_tsum_markVar_le_crit (hW : IsWhiteNoise P W) {γ : ℝ} (hγd : γ ^ 2 = 2 * d) {a : ℝ}
    (ha : 0 < a) {t₀ ℓ : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) {R : ℝ} {Z : ℕ → Rd d → Ω → 𝒵} {ν : Measure 𝒵}
    (hZ : IsMarks P W R t₀ ℓ Z ν) {φ : ℝ → 𝒵 → ℝ} {η p A₁ Ap : ℝ} (hη : 0 < η) (hA₁ : 0 ≤ A₁)
    (hφ : IsEnvelope ν φ γ η p A₁ Ap) {w : ℕ → Rd d → ℝ} (hwm : ∀ n, Measurable (w n)) {B : ℝ≥0∞}
    (hB : ∀ n, ∫⁻ x, ‖w n x‖ₑ ≤ B) (T : ℝ) :
    ∫⁻ ω, (∑' n : ℕ, ∫⁻ x, ‖w n x‖ₑ * ‖markVar P W γ a (t₀ + n * ℓ) T φ (Z n) x ω‖ₑ) ∂P ≤
      B * ENNReal.ofReal (absConst0 γ a ℓ η * A₁ * Real.exp (γ * T)) := by
  have := hW.isProbabilityMeasure
  have htn : ∀ n : ℕ, 0 ≤ t₀ + n * ℓ := fun n => by positivity
  set c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(γ * a))) * ENNReal.ofReal (A₁ * Real.exp (γ * T)) with hc
  rw [lintegral_tsum fun n => (measurable_lintegral_markVar γ a (htn n) T hφ.meas (hZ.meas n)
    (hwm n)).aemeasurable]
  have hterm : ∀ n : ℕ, ∫⁻ ω, (∫⁻ x, ‖w n x‖ₑ * ‖markVar P W γ a (t₀ + n * ℓ) T φ (Z n) x ω‖ₑ) ∂P ≤
      B * (c * occKappaK a η (t₀ + n * ℓ) T) := by
    intro n
    have hm : AEMeasurable (Function.uncurry fun (ω : Ω) (x : Rd d) =>
        ‖w n x‖ₑ * ‖markVar P W γ a (t₀ + n * ℓ) T φ (Z n) x ω‖ₑ) (P.prod volume) :=
      ((measurable_enorm_mul_markVar γ a (htn n) T hφ.meas (hZ.meas n) (hwm n)).comp
        measurable_swap).aemeasurable
    rw [lintegral_lintegral_swap hm]
    calc ∫⁻ x, ∫⁻ ω, ‖w n x‖ₑ * ‖markVar P W γ a (t₀ + n * ℓ) T φ (Z n) x ω‖ₑ ∂P
        = ∫⁻ x, ‖w n x‖ₑ * ∫⁻ ω, ‖markVar P W γ a (t₀ + n * ℓ) T φ (Z n) x ω‖ₑ ∂P := by
          refine lintegral_congr fun x => ?_
          exact lintegral_const_mul _ (measurable_markVar γ a (htn n) T hφ.meas (hZ.meas n) x).enorm
      _ ≤ ∫⁻ x, ‖w n x‖ₑ * (c * occKappaK a η (t₀ + n * ℓ) T) := by
          refine lintegral_mono fun x => mul_le_mul' le_rfl ?_
          exact lintegral_markVar_le_crit hW hγd ha (htn n) x T (hZ.loc n x) (hZ.law n x) hφ
      _ = (∫⁻ x, ‖w n x‖ₑ) * (c * occKappaK a η (t₀ + n * ℓ) T) := lintegral_mul_const _ (hwm n).enorm
      _ ≤ B * (c * occKappaK a η (t₀ + n * ℓ) T) := mul_le_mul' (hB n) le_rfl
  refine (ENNReal.tsum_le_tsum hterm).trans ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
  refine mul_le_mul' le_rfl ((mul_le_mul' le_rfl (tsum_occKappaK_le_crit hℓ ht₀ hη ha T)).trans (le_of_eq ?_))
  rw [one_add_ofReal_le_eq ha hℓ hη, hc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ Real.exp (-(γ * a)) * (A₁ * Real.exp (γ * T))), absConst0]
  congr 1
  ring

/-- **(A) at δ = 0, almost sure form**: a.s. every generation is integrable in `x` and the absolute series converges. -/
theorem ae_summable_markOcc_crit (hW : IsWhiteNoise P W) {γ : ℝ} (hγd : γ ^ 2 = 2 * d) {a : ℝ}
    (ha : 0 < a) {t₀ ℓ : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) {R : ℝ} {Z : ℕ → Rd d → Ω → 𝒵} {ν : Measure 𝒵}
    (hZ : IsMarks P W R t₀ ℓ Z ν) {φ : ℝ → 𝒵 → ℝ} {η p A₁ Ap : ℝ} (hη : 0 < η) (hA₁ : 0 ≤ A₁)
    (hφ : IsEnvelope ν φ γ η p A₁ Ap) {w : ℕ → Rd d → ℝ} (hwm : ∀ n, Measurable (w n)) {B : ℝ≥0∞}
    (hB : ∀ n, ∫⁻ x, ‖w n x‖ₑ ≤ B) (hBtop : B ≠ ∞) (T : ℝ) :
    ∀ᵐ ω ∂P, (∀ n : ℕ, Integrable fun x => w n x * markVar P W γ a (t₀ + n * ℓ) T φ (Z n) x ω) ∧
      Summable fun n : ℕ => ∫ x, |w n x * markVar P W γ a (t₀ + n * ℓ) T φ (Z n) x ω| := by
  have htn : ∀ n : ℕ, 0 ≤ t₀ + n * ℓ := fun n => by positivity
  have hfin := (lintegral_tsum_markVar_le_crit hW hγd ha ht₀ hℓ hZ hη hA₁ hφ hwm hB T).trans_lt
    (ENNReal.mul_lt_top hBtop.lt_top ENNReal.ofReal_lt_top)
  have hmeas : Measurable fun ω => ∑' n : ℕ, ∫⁻ x, ‖w n x‖ₑ *
      ‖markVar P W γ a (t₀ + n * ℓ) T φ (Z n) x ω‖ₑ :=
    Measurable.tsum fun n => measurable_lintegral_markVar γ a (htn n) T hφ.meas (hZ.meas n) (hwm n)
  filter_upwards [ae_lt_top hmeas hfin.ne] with ω hω
  have hfin_n : ∀ n : ℕ, ∫⁻ x, ‖w n x‖ₑ * ‖markVar P W γ a (t₀ + n * ℓ) T φ (Z n) x ω‖ₑ < ∞ := fun n =>
    (ENNReal.le_tsum n).trans_lt hω
  have hint : ∀ n : ℕ, Integrable fun x => w n x * markVar P W γ a (t₀ + n * ℓ) T φ (Z n) x ω := by
    intro n
    refine ⟨((hwm n).mul (measurable_markVar_uncurry γ a (htn n) T hφ.meas (hZ.meas n)
      |>.comp measurable_prodMk_right)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    simpa only [enorm_mul] using hfin_n n
  refine ⟨hint, ?_⟩
  have e : ∀ n : ℕ, ∫ x, |w n x * markVar P W γ a (t₀ + n * ℓ) T φ (Z n) x ω| =
      (∫⁻ x, ‖w n x‖ₑ * ‖markVar P W γ a (t₀ + n * ℓ) T φ (Z n) x ω‖ₑ).toReal := by
    intro n
    have h := integral_norm_eq_lintegral_enorm (hint n).aestronglyMeasurable
    simp only [Real.norm_eq_abs, enorm_mul] at h
    exact h
  simp_rw [e]
  exact ENNReal.summable_toReal hω.ne

/-- **(A) at δ = 0, `L¹` form**: `E|J_T(w_•)| ≤ B e^{−γa}(1 + (2√2/ℓ)(2a)(2/η)) A₁` for every real `T`. -/
theorem lintegral_enorm_occJW_le_crit (hW : IsWhiteNoise P W) {γ : ℝ} (hγd : γ ^ 2 = 2 * d) {a : ℝ}
    (ha : 0 < a) {t₀ ℓ : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) {R : ℝ} {Z : ℕ → Rd d → Ω → 𝒵} {ν : Measure 𝒵}
    (hZ : IsMarks P W R t₀ ℓ Z ν) {φ : ℝ → 𝒵 → ℝ} {η p A₁ Ap : ℝ} (hη : 0 < η) (hA₁ : 0 ≤ A₁)
    (hφ : IsEnvelope ν φ γ η p A₁ Ap) {w : ℕ → Rd d → ℝ} (hwm : ∀ n, Measurable (w n)) {B : ℝ≥0∞}
    (hB : ∀ n, ∫⁻ x, ‖w n x‖ₑ ≤ B) (T : ℝ) :
    ∫⁻ ω, ‖occJW P W γ γ a t₀ ℓ T φ Z w ω‖ₑ ∂P ≤ B * ENNReal.ofReal (absConst0 γ a ℓ η * A₁) := by
  have htn : ∀ n : ℕ, 0 ≤ t₀ + n * ℓ := fun n => by positivity
  calc ∫⁻ ω, ‖occJW P W γ γ a t₀ ℓ T φ Z w ω‖ₑ ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (-(γ * T))) *
          (∑' n : ℕ, ∫⁻ x, ‖w n x‖ₑ * ‖markVar P W γ a (t₀ + n * ℓ) T φ (Z n) x ω‖ₑ) ∂P :=
        lintegral_mono fun ω => enorm_occJW_le P W γ γ a t₀ ℓ T φ Z w ω
    _ = ENNReal.ofReal (Real.exp (-(γ * T))) *
          ∫⁻ ω, (∑' n : ℕ, ∫⁻ x, ‖w n x‖ₑ * ‖markVar P W γ a (t₀ + n * ℓ) T φ (Z n) x ω‖ₑ) ∂P :=
        lintegral_const_mul _ (Measurable.tsum fun n =>
          measurable_lintegral_markVar γ a (htn n) T hφ.meas (hZ.meas n) (hwm n))
    _ ≤ ENNReal.ofReal (Real.exp (-(γ * T))) * (B * ENNReal.ofReal (absConst0 γ a ℓ η * A₁ *
          Real.exp (γ * T))) :=
        mul_le_mul' le_rfl (lintegral_tsum_markVar_le_crit hW hγd ha ht₀ hℓ hZ hη hA₁ hφ hwm hB T)
    _ = B * ENNReal.ofReal (absConst0 γ a ℓ η * A₁) := by
        rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        congr 2
        rw [mul_comm, mul_assoc, ← Real.exp_add]
        simp

/-- **(A) at δ = 0, `L¹` form**: `J_T(w_•)` is integrable. -/
theorem integrable_occJW_crit (hW : IsWhiteNoise P W) {γ : ℝ} (hγd : γ ^ 2 = 2 * d) {a : ℝ}
    (ha : 0 < a) {t₀ ℓ : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) {R : ℝ} {Z : ℕ → Rd d → Ω → 𝒵} {ν : Measure 𝒵}
    (hZ : IsMarks P W R t₀ ℓ Z ν) {φ : ℝ → 𝒵 → ℝ} {η p A₁ Ap : ℝ} (hη : 0 < η) (hA₁ : 0 ≤ A₁)
    (hφ : IsEnvelope ν φ γ η p A₁ Ap) {w : ℕ → Rd d → ℝ} (hwm : ∀ n, Measurable (w n)) {B : ℝ≥0∞}
    (hB : ∀ n, ∫⁻ x, ‖w n x‖ₑ ≤ B) (hBtop : B ≠ ∞) (T : ℝ) :
    Integrable (occJW P W γ γ a t₀ ℓ T φ Z w) P :=
  ⟨(measurable_occJW γ a ht₀ hℓ γ T hφ.meas hZ.meas hwm).aestronglyMeasurable,
    (lintegral_enorm_occJW_le_crit hW hγd ha ht₀ hℓ hZ hη hA₁ hφ hwm hB T).trans_lt
      (ENNReal.mul_lt_top hBtop.lt_top ENNReal.ofReal_lt_top)⟩

/-! ### The unmarked generation sums (for `J̄_T`) -/

/-- **The generation sums at δ = 0**: `Σ_n (P_{t_n}|q_T|)(a) ≤ e^{−γa}(1 + (2√2/ℓ)(2a)(2/η)) A`, uniformly in `T`. -/
theorem tsum_genSum_le_crit (hW : IsWhiteNoise P W) {γ : ℝ} (hγd : γ ^ 2 = 2 * d) {a : ℝ} (ha : 0 < a)
    {t₀ ℓ η A : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) (hη : 0 < η) {m : ℝ → ℝ} (hm : Measurable m)
    (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) (T : ℝ) :
    ∑' n : ℕ, genSum d γ γ a t₀ ℓ T m n ≤ ENNReal.ofReal (absConst0 γ a ℓ η * A) := by
  have := hW.isProbabilityMeasure
  have hA := nonneg_of_envelope hmA
  have hF : Measurable fun z => ENNReal.ofReal |qFun γ T m z| := (measurable_qFun γ T hm).abs.ennreal_ofReal
  have hterm : ∀ n : ℕ, genSum d γ γ a t₀ ℓ T m n ≤
      ENNReal.ofReal (Real.exp (-(γ * a)) * A) * occKappaK a η (t₀ + n * ℓ) T := by
    intro n
    have htn : 0 ≤ t₀ + n * ℓ := by positivity
    rw [genSum, ← MinkowskiContent.Filtration.lintegral_alive_eq hW γ ha htn (0 : Rd d) hF (P := P),
      lintegral_alive_eq_crit hW hγd ha htn (0 : Rd d) hF, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
    refine mul_le_mul' le_rfl ?_
    rw [occKappaK, ← killedExp_const_mul a _ ENNReal.ofReal_ne_top]
    refine killedExp_mono a _ fun z => ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul hA]
    exact ENNReal.ofReal_le_ofReal (exp_mul_abs_qFun_le hmA z)
  refine (ENNReal.tsum_le_tsum hterm).trans ?_
  rw [ENNReal.tsum_mul_left]
  refine (mul_le_mul' le_rfl (tsum_occKappaK_le_crit hℓ ht₀ hη ha T)).trans (le_of_eq ?_)
  rw [one_add_ofReal_le_eq ha hℓ hη, ← ENNReal.ofReal_mul (by positivity), absConst0]
  congr 1
  ring

theorem genSum_ne_top_tsum_crit (hW : IsWhiteNoise P W) {γ : ℝ} (hγd : γ ^ 2 = 2 * d) {a : ℝ} (ha : 0 < a)
    {t₀ ℓ η A : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) (hη : 0 < η) {m : ℝ → ℝ} (hm : Measurable m)
    (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) (T : ℝ) :
    ∑' n : ℕ, genSum d γ γ a t₀ ℓ T m n ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (tsum_genSum_le_crit hW hγd ha ht₀ hℓ hη hm hmA T)

/-- `E Σ_n |occ(t_n, q_T)| ≤ ‖w‖₁ e^{−γa}(1 + (2√2/ℓ)(2a)(2/η)) A` (`J̄_T` converges absolutely in `L¹`). -/
theorem lintegral_tsum_enorm_occ_qFun_le_crit (hW : IsWhiteNoise P W) {γ : ℝ} (hγd : γ ^ 2 = 2 * d) {a : ℝ}
    (ha : 0 < a) {t₀ ℓ η A : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) (hη : 0 < η) {m : ℝ → ℝ} (hm : Measurable m)
    (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) {w : Rd d → ℝ} (hwm : Measurable w) (T : ℝ) :
    ∫⁻ ω, ∑' n : ℕ, ‖occ P W γ a (t₀ + n * ℓ) (qFun γ T m) w ω‖ₑ ∂P ≤
      (∫⁻ x, ‖w x‖ₑ) * ENNReal.ofReal (absConst0 γ a ℓ η * A) := by
  have htn : ∀ n : ℕ, 0 ≤ t₀ + n * ℓ := fun n => by positivity
  rw [lintegral_tsum fun n => (measurable_occ γ a (htn n) (measurable_qFun γ T hm) hwm).enorm.aemeasurable]
  refine (ENNReal.tsum_le_tsum fun n => lintegral_enorm_occ_qFun_le hW ha ht₀ hℓ hm hwm n).trans ?_
  rw [ENNReal.tsum_mul_left]
  exact mul_le_mul' le_rfl (tsum_genSum_le_crit hW hγd ha ht₀ hℓ hη hm hmA T)

/-- A.s. absolute convergence of `J̄_T` at δ = 0. -/
theorem ae_summable_occ_qFun_crit (hW : IsWhiteNoise P W) {γ : ℝ} (hγd : γ ^ 2 = 2 * d) {a : ℝ} (ha : 0 < a)
    {t₀ ℓ η A : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) (hη : 0 < η) {m : ℝ → ℝ} (hm : Measurable m)
    (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) {w : Rd d → ℝ} (hwm : Measurable w)
    (hw : Integrable w) (T : ℝ) :
    ∀ᵐ ω ∂P, ∑' n : ℕ, ‖occ P W γ a (t₀ + n * ℓ) (qFun γ T m) w ω‖ₑ ≠ ∞ := by
  have htn : ∀ n : ℕ, 0 ≤ t₀ + n * ℓ := fun n => by positivity
  have hmeas : ∀ n : ℕ, Measurable (occ P W γ a (t₀ + n * ℓ) (qFun γ T m) w) := fun n =>
    measurable_occ γ a (htn n) (measurable_qFun γ T hm) hwm
  have hfin : ∫⁻ ω, ∑' n : ℕ, ‖occ P W γ a (t₀ + n * ℓ) (qFun γ T m) w ω‖ₑ ∂P ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hw.2.ne ENNReal.ofReal_ne_top)
      (lintegral_tsum_enorm_occ_qFun_le_crit hW hγd ha ht₀ hℓ hη hm hmA hwm T)
  filter_upwards [ae_lt_top (Measurable.tsum fun n => (hmeas n).enorm) hfin] with ω hω
  exact hω.ne

/-- `J̄_T` is integrable at δ = 0. -/
theorem integrable_occJbar_crit (hW : IsWhiteNoise P W) {γ : ℝ} (hγd : γ ^ 2 = 2 * d) {a : ℝ} (ha : 0 < a)
    {t₀ ℓ η A : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) (hη : 0 < η) {m : ℝ → ℝ} (hm : Measurable m)
    (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) {w : Rd d → ℝ} (hwm : Measurable w)
    (hw : Integrable w) (T : ℝ) :
    Integrable (occJbar P W γ γ a t₀ ℓ T m w) P := by
  have htn : ∀ n : ℕ, 0 ≤ t₀ + n * ℓ := fun n => by positivity
  have hmeas : ∀ n : ℕ, Measurable (occ P W γ a (t₀ + n * ℓ) (qFun γ T m) w) := fun n =>
    measurable_occ γ a (htn n) (measurable_qFun γ T hm) hwm
  refine ⟨(Measurable.tsum hmeas).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  refine lt_of_le_of_lt (lintegral_mono fun ω => enorm_tsum_le_tsum_enorm) ?_
  exact (lintegral_tsum_enorm_occ_qFun_le_crit hW hγd ha ht₀ hℓ hη hm hmA hwm T).trans_lt
    (ENNReal.mul_lt_top hw.2 ENNReal.ofReal_lt_top)

end Absolute

/-- **Node `MK:thm11.2#absolute-first-moments`** (MK l. 1595–1606 at P0): with `C = e^{−γa}(1 + (2√2/ℓ)(2a)(2/η)) ‖w‖₁`
(depending only on `a, γ, ℓ, η, w`; independent of the marks, of `φ`, `A₁` and of `T`), for every real `T`:
`E[e^{−γT} Σ_n e^{dt_n} ∫ |w(x)| 1{t_n < τ_a(x)} |φ(Y^a_{t_n}(x) − T, Z_{n}(x))| dx] ≤ C A₁ < ∞`; hence a.s. the series
defining `J_T` converges absolutely and `J_T ∈ L¹`; likewise for `J̄_T` (`φ` replaced by its mean `m`, envelope `A`). -/
theorem thm11_2_absolute_first_moments {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W) {γ : ℝ} (hγd : γ ^ 2 = 2 * d) {a : ℝ} (ha : 0 < a)
    {t₀ ℓ η : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) (hη : 0 < η) {w : Rd d → ℝ} (hwm : Measurable w)
    (hw : Integrable w) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ {𝒵 : Type u} [MeasurableSpace 𝒵] {R : ℝ} {Z : ℕ → Rd d → Ω → 𝒵} {ν : Measure 𝒵},
        IsMarks P W R t₀ ℓ Z ν → ∀ {φ : ℝ → 𝒵 → ℝ} {p A₁ Ap : ℝ}, 0 ≤ A₁ → IsEnvelope ν φ γ η p A₁ Ap →
        ∀ T : ℝ,
          ENNReal.ofReal (Real.exp (-(γ * T))) *
              ∫⁻ ω, (∑' n : ℕ, ∫⁻ x, ‖w x‖ₑ * ‖markVar P W γ a (t₀ + n * ℓ) T φ (Z n) x ω‖ₑ) ∂P ≤
            ENNReal.ofReal (C * A₁) ∧
          (∀ᵐ ω ∂P, (∀ n : ℕ, Integrable fun x => w x * markVar P W γ a (t₀ + n * ℓ) T φ (Z n) x ω) ∧
            Summable fun n : ℕ => ∫ x, |w x * markVar P W γ a (t₀ + n * ℓ) T φ (Z n) x ω|) ∧
          Integrable (occJ P W γ γ a t₀ ℓ T φ Z w) P) ∧
      (∀ {m : ℝ → ℝ} {A : ℝ}, Measurable m → (∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) → ∀ T : ℝ,
        ∫⁻ ω, ∑' n : ℕ, ‖occ P W γ a (t₀ + n * ℓ) (qFun γ T m) w ω‖ₑ ∂P ≤ ENNReal.ofReal (C * A) ∧
          (∀ᵐ ω ∂P, Summable fun n : ℕ => occ P W γ a (t₀ + n * ℓ) (qFun γ T m) w ω) ∧
          Integrable (occJbar P W γ γ a t₀ ℓ T m w) P) := by
  have hw1 : ∫⁻ x, ‖w x‖ₑ = ENNReal.ofReal (∫ x, |w x|) := by
    rw [← ofReal_integral_norm_eq_lintegral_enorm hw]; simp only [Real.norm_eq_abs]
  have hw0 : 0 ≤ ∫ x, |w x| := integral_nonneg fun x => abs_nonneg _
  have hK := absConst0_nonneg γ ha hℓ hη
  refine ⟨absConst0 γ a ℓ η * ∫ x, |w x|, by positivity, ?_, ?_⟩
  · intro 𝒵 _ R Z ν hZ φ p A₁ Ap hA₁ hφ T
    have hB : ∀ _n : ℕ, ∫⁻ x, ‖w x‖ₑ ≤ ∫⁻ x, ‖w x‖ₑ := fun _ => le_rfl
    refine ⟨?_, ae_summable_markOcc_crit hW hγd ha ht₀ hℓ hZ hη hA₁ hφ (fun _ => hwm) hB hw.2.ne T,
      integrable_occJW_crit hW hγd ha ht₀ hℓ hZ hη hA₁ hφ (fun _ => hwm) hB hw.2.ne T⟩
    refine (mul_le_mul' le_rfl (lintegral_tsum_markVar_le_crit hW hγd ha ht₀ hℓ hZ hη hA₁ hφ
      (fun _ => hwm) hB T)).trans (le_of_eq ?_)
    rw [hw1, ← ENNReal.ofReal_mul hw0, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    have : Real.exp (-(γ * T)) * Real.exp (γ * T) = 1 := by rw [← Real.exp_add]; simp
    calc Real.exp (-(γ * T)) * ((∫ x, |w x|) * (absConst0 γ a ℓ η * A₁ * Real.exp (γ * T)))
        = (Real.exp (-(γ * T)) * Real.exp (γ * T)) * (absConst0 γ a ℓ η * (∫ x, |w x|) * A₁) := by ring
      _ = absConst0 γ a ℓ η * (∫ x, |w x|) * A₁ := by rw [this, one_mul]
  · intro m A hm hmA T
    have hA := nonneg_of_envelope hmA
    refine ⟨?_, ?_, integrable_occJbar_crit hW hγd ha ht₀ hℓ hη hm hmA hwm hw T⟩
    · refine (lintegral_tsum_enorm_occ_qFun_le_crit hW hγd ha ht₀ hℓ hη hm hmA hwm T).trans (le_of_eq ?_)
      rw [hw1, ← ENNReal.ofReal_mul hw0]
      congr 1; ring
    · filter_upwards [ae_summable_occ_qFun_crit hW hγd ha ht₀ hℓ hη hm hmA hwm hw T] with ω hω
      exact Summable.of_norm (ENNReal.summable_toReal hω)

end CriticalCase.MK.Occupation
