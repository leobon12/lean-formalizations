import SmallParameterAllDim.R2.Continuum.UnitDiam
import SmallParameterAllDim.R2.Continuum.Window

/-!
# Uniform moments of the unit functional of `ρ^D` at `d = 2` (packet RB-FAT2, part 5)

`unitV_moment`: for every order `m ≥ 1` there is a window `(0, ξ_m]` on which `E unitV(ρ^D)^m` is bounded uniformly over
`ξ` and every strong `D` at `(ξ, Q(ξ))` (and `log D(0, e₁)` is integrable). Proof: `ρ^D = e^{ξ X - L} D^γ_{pinG}` read
on `ℝ²` (`rho_repr`), `unitV` is `1`-homogeneous, split `e^{m ξ X}` from the `pinG`-functional by `ab ≤ a² + b²`
(`lintegral_exp_mul_le`), and bound `unitF^{2m} ≤ 7^{2m}(1 + A^{6m} + I^{-6m})` with GaussianLQG's uniform moments
of order `6m` (`UniformMomentInput`, window depending on the order).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal

namespace SmallParameterAllDim.R2.Continuum

open HigherDimLFPP (Rd e₁ cToR2)
open HigherDimLQGMetric (DistRd ContMetric normLGFLaw IsStrongExpMetric distExp)
open HigherDimLQGContinuity (rho)

/-- The unit functional on `C(ℂ × ℂ, ℝ)`: `4 A² I⁻¹ + 3 A` with `A = holderConst · B̄₂`, `I = sepInf · B̄₂ (1/4)`. -/
def unitF (f : C(ℂ × ℂ, ℝ)) : ℝ≥0∞ :=
  4 * GaussianLQG.holderConst f (closedBall 0 2) ^ 2 * (GaussianLQG.sepInf f (closedBall 0 2) (1 / 4))⁻¹ +
    3 * GaussianLQG.holderConst f (closedBall 0 2)

theorem unitV_eq_unitF (G : ContMetric 2) : unitV G = unitF (toC G) := rfl

theorem measurable_unitF : Measurable unitF :=
  ((measurable_const.mul ((GaussianLQG.measurable_holderConst_cont _).pow_const 2)).mul
    (GaussianLQG.measurable_sepInf_cont _ _).inv).add
    (measurable_const.mul (GaussianLQG.measurable_holderConst_cont _))

/-- `(4 a² j + 3 a)^r ≤ 7^r (1 + a^{3r} + j^{3r})`. -/
theorem unit_rpow_le (a j : ℝ≥0∞) {r : ℝ} (hr : 0 ≤ r) :
    (4 * a ^ 2 * j + 3 * a) ^ r ≤ 7 ^ r * (1 + a ^ (3 * r) + j ^ (3 * r)) := by
  set M : ℝ≥0∞ := max (max 1 a) j
  have h1 : 1 ≤ M := le_max_of_le_left (le_max_left _ _)
  have ha : a ≤ M := le_max_of_le_left (le_max_right _ _)
  have hj : j ≤ M := le_max_right _ _
  have hM : 4 * a ^ 2 * j + 3 * a ≤ 7 * M ^ 3 := by
    have hM1 : M ≤ M ^ 3 := by
      calc M = M * 1 * 1 := by ring
        _ ≤ M * M * M := by gcongr
        _ = M ^ 3 := by ring
    calc 4 * a ^ 2 * j + 3 * a ≤ 4 * M ^ 2 * M + 3 * M ^ 3 := by gcongr; exact ha.trans hM1
      _ = 7 * M ^ 3 := by ring
  have hM3 : (M ^ 3) ^ r = M ^ (3 * r) := by
    have e3 : (M ^ 3 : ℝ≥0∞) = M ^ (3 : ℝ) := by rw [← ENNReal.rpow_natCast]; norm_num
    rw [e3, ← ENNReal.rpow_mul]
  have hMr : M ^ (3 * r) ≤ 1 + a ^ (3 * r) + j ^ (3 * r) := by
    rcases max_choice (max 1 a) j with h | h
    · rw [show M = max 1 a from h]
      rcases max_choice (1 : ℝ≥0∞) a with h' | h'
      · rw [h', ENNReal.one_rpow]; exact le_add_right le_self_add
      · rw [h']; exact le_add_right le_add_self
    · rw [show M = j from h]; exact le_add_self
  calc (4 * a ^ 2 * j + 3 * a) ^ r ≤ (7 * M ^ 3) ^ r := ENNReal.rpow_le_rpow hM hr
    _ = 7 ^ r * M ^ (3 * r) := by rw [ENNReal.mul_rpow_of_nonneg _ _ hr, hM3]
    _ ≤ 7 ^ r * (1 + a ^ (3 * r) + j ^ (3 * r)) := by gcongr

/-- **Uniform moments of the unit functional.** -/
theorem unitV_moment {m : ℝ} (hm : 1 ≤ m) :
    ∃ ξm : ℝ, 0 < ξm ∧ ξm ≤ 1 / 6 ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξm, ∀ D : DistRd 2 → ContMetric 2,
      IsStrongExpMetric 2 ξ (distExp 2 ξ) D →
        Integrable (fun g => Real.log ((D g).1 (0, e₁ 2))) (normLGFLaw 2) ∧
        ∫⁻ g, unitV (rho D g) ^ m ∂(normLGFLaw 2) ≤ ENNReal.ofReal B := by
  have hm0 : 0 ≤ m := by linarith
  obtain ⟨γ₁, hγ₁, hγ₁2, M, hM, Hrep⟩ := rho_repr
  obtain ⟨γp, hγp, Hp⟩ := uniformMomentInput_canon (6 * m) (by linarith)
  obtain ⟨ξs, hξs, hξs6, Hw⟩ := exists_gamma_window (lt_min hγ₁ hγp)
  obtain ⟨Cp, hCp, HCp⟩ := Hp (closedBall 0 2) (isCompact_closedBall _ _) (1 / 4) (by norm_num)
  set v : ℝ := Var[pinX; normLGFLaw 2]
  have hv : 0 ≤ v := variance_nonneg _ _
  set B : ℝ≥0∞ := ENNReal.ofReal (Real.exp (m * M)) *
    (ENNReal.ofReal (Real.exp (2 * v * m ^ 2)) + 7 ^ (2 * m) * (1 + Cp + Cp))
  have hB : B ≠ ⊤ := by
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ?_⟩)
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by norm_num))
      (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hCp⟩, hCp⟩)
  refine ⟨ξs, hξs, hξs6, B.toReal, ENNReal.toReal_nonneg, fun ξ hξ D hD => ?_⟩
  rw [ENNReal.ofReal_toReal hB]
  obtain ⟨γ, hγ0, hγs, hγ2, rfl⟩ := Hw ξ hξ
  obtain ⟨hint, L, hL, hae⟩ := Hrep γ ⟨hγ0, hγs.trans (min_le_left _ _)⟩ D hD
  obtain ⟨hAp, hIp⟩ := HCp γ ⟨hγ0, hγs.trans (min_le_right _ _)⟩
  refine ⟨hint, ?_⟩
  set ξ := LQGMetric.xiGamma γ
  have hξ1 : ξ ≤ 1 := hξ.2.trans (hξs6.trans (by norm_num))
  have hξ0 : 0 < ξ := hξ.1
  have hcm : Measurable fun h => (canon γ h).1 := measurable_subtype_coe.comp (measurable_canon hγ0 hγ2)
  set F : LQGMetric.DistC → ℝ≥0∞ := fun h => unitF (canon γ h).1 ^ m
  have hFm : Measurable F := (measurable_unitF.comp hcm).pow_const m
  set Ah : LQGMetric.DistC → ℝ≥0∞ := fun h => GaussianLQG.holderConst (canon γ h).1 (closedBall 0 2)
  set Ih : LQGMetric.DistC → ℝ≥0∞ := fun h => GaussianLQG.sepInf (canon γ h).1 (closedBall 0 2) (1 / 4)
  have hAm : Measurable Ah := (GaussianLQG.measurable_holderConst_cont _).comp hcm
  have hIm : Measurable Ih := (GaussianLQG.measurable_sepInf_cont _ _).comp hcm
  have hpt : ∀ᵐ g ∂(normLGFLaw 2), unitV (rho D g) ^ m ≤
      ENNReal.ofReal (Real.exp (-(m * L))) *
        (ENNReal.ofReal (Real.exp ((m * ξ) * pinX g)) * F (pinG g)) := by
    filter_upwards [hae] with g hg
    have hle := unitV_le_of_eq_mul (G := rho D g)
      (G₀ := ConformalDimension.Planar.toR2Metric (canon γ (pinG g))) (Real.exp_pos (ξ * pinX g - L))
      (fun u v => by rw [hg, ConformalDimension.Planar.toR2Metric_apply])
    rw [unitV_eq_unitF (ConformalDimension.Planar.toR2Metric _), toC_toR2Metric] at hle
    calc unitV (rho D g) ^ m
        ≤ (ENNReal.ofReal (Real.exp (ξ * pinX g - L)) * unitF (canon γ (pinG g)).1) ^ m :=
          ENNReal.rpow_le_rpow hle hm0
      _ = ENNReal.ofReal (Real.exp (-(m * L))) *
            (ENNReal.ofReal (Real.exp ((m * ξ) * pinX g)) * F (pinG g)) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hm0, ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hm0,
            ← Real.exp_mul, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          congr 3; ring
  have hF2 : ∫⁻ h, F h ^ 2 ∂LQGMetric.normGFFLaw ≤ 7 ^ (2 * m) * (1 + Cp + Cp) := by
    have := isProbabilityMeasure_normGFFLaw
    calc ∫⁻ h, F h ^ 2 ∂LQGMetric.normGFFLaw
        ≤ ∫⁻ h, 7 ^ (2 * m) * (1 + Ah h ^ (6 * m) + (Ih h)⁻¹ ^ (6 * m)) ∂LQGMetric.normGFFLaw := by
          refine lintegral_mono fun h => ?_
          have e : F h ^ 2 = unitF (canon γ h).1 ^ (2 * m) := by
            show (unitF (canon γ h).1 ^ m) ^ 2 = _
            rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul, mul_comm]
          rw [e]
          have := unit_rpow_le (Ah h) (Ih h)⁻¹ (r := 2 * m) (by positivity)
          rw [show 3 * (2 * m) = 6 * m by ring] at this
          exact this
      _ = 7 ^ (2 * m) * (1 + ∫⁻ h, Ah h ^ (6 * m) ∂LQGMetric.normGFFLaw +
            ∫⁻ h, (Ih h)⁻¹ ^ (6 * m) ∂LQGMetric.normGFFLaw) := by
          have m1 : Measurable fun h => 1 + Ah h ^ (6 * m) := measurable_const.add (hAm.pow_const _)
          have m2 : Measurable fun h => 1 + Ah h ^ (6 * m) + (Ih h)⁻¹ ^ (6 * m) :=
            m1.add (hIm.inv.pow_const _)
          rw [lintegral_const_mul _ m2, lintegral_add_left m1,
            lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ 7 ^ (2 * m) * (1 + Cp + Cp) := by gcongr
  calc ∫⁻ g, unitV (rho D g) ^ m ∂(normLGFLaw 2)
      ≤ ∫⁻ g, ENNReal.ofReal (Real.exp (-(m * L))) *
          (ENNReal.ofReal (Real.exp ((m * ξ) * pinX g)) * F (pinG g)) ∂(normLGFLaw 2) :=
        lintegral_mono_ae hpt
    _ = ENNReal.ofReal (Real.exp (-(m * L))) *
          ∫⁻ g, ENNReal.ofReal (Real.exp ((m * ξ) * pinX g)) * F (pinG g) ∂(normLGFLaw 2) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ B := by
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
          ((lintegral_exp_mul_le hFm _).trans
            (add_le_add (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) hF2))
        · have : -L ≤ M := (neg_le_abs L).trans hL
          nlinarith
        · have h1 : (m * ξ) ^ 2 ≤ m ^ 2 := by
            rw [mul_pow]
            have : ξ ^ 2 ≤ 1 := by nlinarith
            nlinarith [sq_nonneg m]
          nlinarith

end SmallParameterAllDim.R2.Continuum
