import SmallParameterAllDim.R2.Continuum.Window
import HigherDimLQGMetric.Shell.Defs

/-!
# Inverse crossing moments at `d = 2` (packet RB-FAT2: `invCross_two`)

The `d = 2` version of HigherDimLQGContinuity's `continuum_invCross` (`Fatou/Main.lean`): uniform-in-`ξ` inverse moments
of the annulus crossing distance of the mean-log normalized metric `ρ^D`, for every strong `D`.

**Window.** GaussianLQG's uniform moments of order `p` hold on a window `(0, γ_p]` that depends on `p`
(`UniformMomentInput`), so the parameter window `(0, ξ_q]` here depends on the order `q` (and only on `q`): the shape is
`∀ q > 0, ∃ ξ_q > 0, ∀ z a c, ∃ C, ∀ ξ ∈ (0, ξ_q], …`, where `continuum_invCross` fixes the window `UHyp d κ b μ` before `q`.
See the report (`planning/reports/RB-FAT2.md`, §"Statement adjustment") for why this is the usable form.

Proof: `ρ^D_g(u, v) = e^{ξ X - L} D^γ_{pinG g}(ū, v̄)` (`rho_repr`) with `|L| ≤ M`, so the crossing is at least
`e^{ξ X - L} I(B̄_c(z̄), c - a)`; split `e^{-q ξ X}` from `I⁻ᑫ` by `ab ≤ a² + b²` (`lintegral_exp_mul_le`) and use the
`normGFFLaw` law of `pinG` and GaussianLQG's bound on `E I^{-p}`, `p = max(2q, 1)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal

namespace SmallParameterAllDim.R2.Continuum

open HigherDimLFPP (Rd e₁ cToR2)
open HigherDimLQGMetric (DistRd ContMetric normLGFLaw IsStrongExpMetric distExp acrossDist)
open HigherDimLQGContinuity (rho logMean)

theorem norm_cToR2_symm_sub (x y : Rd 2) : ‖cToR2.symm x - cToR2.symm y‖ = ‖x - y‖ := by
  rw [← map_sub, LinearIsometryEquiv.norm_map]

/-- Deterministic: a metric `G(x, y) = e^s D(x̄, ȳ)` crosses `A(z; a, c)` at least `e^s I_D(B̄_c(z̄), c - a)`. -/
theorem across_ge_sepInf {G : ContMetric 2} {D : LQGMetric.ContMetric} {s : ℝ}
    (h : ∀ x y : Rd 2, G.1 (x, y) = Real.exp s * D.1 (cToR2.symm x, cToR2.symm y))
    (z : Rd 2) {a c : ℝ} (hac : a ≤ c) :
    ENNReal.ofReal (Real.exp s) * GaussianLQG.sepInf D.1 (closedBall (cToR2.symm z) c) (c - a) ≤
      acrossDist G z a c := by
  unfold acrossDist
  refine le_iInf₂ fun u hu => le_iInf₂ fun v hv => ?_
  rw [h, ENNReal.ofReal_mul (Real.exp_pos _).le]
  gcongr
  rw [mem_sphere, dist_eq_norm] at hu hv
  have hu' : cToR2.symm u ∈ closedBall (cToR2.symm z) c := by
    rw [mem_closedBall, dist_eq_norm, norm_cToR2_symm_sub]; linarith
  have hv' : cToR2.symm v ∈ closedBall (cToR2.symm z) c := by
    rw [mem_closedBall, dist_eq_norm, norm_cToR2_symm_sub]; linarith
  have hsep : c - a ≤ ‖cToR2.symm u - cToR2.symm v‖ := by
    rw [norm_cToR2_symm_sub]
    have := norm_sub_norm_le (v - z) (u - z)
    have e : v - z - (u - z) = v - u := by abel
    rw [e] at this
    rw [norm_sub_rev u v]
    linarith
  unfold GaussianLQG.sepInf
  exact iInf₂_le_of_le _ hu' (iInf₂_le_of_le _ hv' (iInf_le_of_le hsep le_rfl))

/-- `(ofReal e^s)⁻¹ ^ q = ofReal e^{-q s}`. -/
theorem inv_ofReal_exp_rpow (s q : ℝ) (hq : 0 ≤ q) :
    (ENNReal.ofReal (Real.exp s))⁻¹ ^ q = ENNReal.ofReal (Real.exp (-q * s)) := by
  rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ENNReal.ofReal_rpow_of_nonneg
    (inv_nonneg.2 (Real.exp_pos _).le) hq, ← Real.exp_neg, ← Real.exp_mul]
  congr 2; ring

/-- **Inverse crossing moments at `d = 2`.** For every order `q > 0` there is a window `(0, ξ_q]` such that for every
annulus `A(z; a, c)` the inverse `q`-th moment of the `ρ^D`-crossing is bounded uniformly over `ξ ∈ (0, ξ_q]` and every
strong `D` at `(ξ, Q(ξ))` (the `d = 2` form of HigherDimLQGContinuity's `continuum_invCross`). -/
theorem invCross_two :
    ∀ q : ℝ, 0 < q → ∃ ξq : ℝ, 0 < ξq ∧ ∀ (z : Rd 2) (a c : ℝ), 0 < a → a < c →
      ∃ C : ℝ, ∀ ξ ∈ Ioc (0 : ℝ) ξq, ∀ D : DistRd 2 → ContMetric 2,
        IsStrongExpMetric 2 ξ (distExp 2 ξ) D →
          ∫⁻ g, (acrossDist (rho D g) z a c)⁻¹ ^ q ∂(normLGFLaw 2) ≤ ENNReal.ofReal C := by
  intro q hq
  obtain ⟨γ₁, hγ₁, hγ₁2, M, hM, Hrep⟩ := rho_repr
  set p : ℝ := max (2 * q) 1
  obtain ⟨γp, hγp, Hp⟩ := uniformMomentInput_canon p (le_max_right _ _)
  obtain ⟨ξs, hξs, hξs6, Hw⟩ := exists_gamma_window (lt_min hγ₁ hγp)
  refine ⟨ξs, hξs, fun z a c ha hac => ?_⟩
  set K := closedBall (cToR2.symm z) c
  obtain ⟨Cp, hCp, HCp⟩ := Hp K (isCompact_closedBall _ _) (c - a) (sub_pos.2 hac)
  set v : ℝ := Var[pinX; normLGFLaw 2]
  have hv : 0 ≤ v := variance_nonneg _ _
  set B : ℝ≥0∞ := ENNReal.ofReal (Real.exp (q * M)) *
    (ENNReal.ofReal (Real.exp (2 * v * q ^ 2)) + (1 + Cp))
  have hB : B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hCp⟩⟩)
  refine ⟨B.toReal, fun ξ hξ D hD => ?_⟩
  rw [ENNReal.ofReal_toReal hB]
  obtain ⟨γ, hγ0, hγs, hγ2, rfl⟩ := Hw ξ hξ
  obtain ⟨-, L, hL, hae⟩ := Hrep γ ⟨hγ0, hγs.trans (min_le_left _ _)⟩ D hD
  obtain ⟨hAp, hIp⟩ := HCp γ ⟨hγ0, hγs.trans (min_le_right _ _)⟩
  set ξ := LQGMetric.xiGamma γ
  have hξ1 : ξ ≤ 1 := hξ.2.trans (hξs6.trans (by norm_num))
  have hξ0 : 0 < ξ := hξ.1
  set S : LQGMetric.DistC → ℝ≥0∞ := fun h => GaussianLQG.sepInf (canon γ h).1 K (c - a)
  have hSm : Measurable S :=
    (GaussianLQG.measurable_sepInf_contMetric K (c - a)).comp (measurable_canon hγ0 hγ2)
  set F : LQGMetric.DistC → ℝ≥0∞ := fun h => (S h)⁻¹ ^ q
  have hFm : Measurable F := (hSm.inv).pow_const q
  -- pointwise bound
  have hpt : ∀ᵐ g ∂(normLGFLaw 2), (acrossDist (rho D g) z a c)⁻¹ ^ q ≤
      ENNReal.ofReal (Real.exp (q * L)) *
        (ENNReal.ofReal (Real.exp ((-q * ξ) * pinX g)) * F (pinG g)) := by
    filter_upwards [hae] with g hg
    have hlow := across_ge_sepInf hg z hac.le
    have hne0 : ENNReal.ofReal (Real.exp (ξ * pinX g - L)) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
    calc (acrossDist (rho D g) z a c)⁻¹ ^ q
        ≤ (ENNReal.ofReal (Real.exp (ξ * pinX g - L)) * S (pinG g))⁻¹ ^ q :=
          ENNReal.rpow_le_rpow (ENNReal.inv_le_inv.2 hlow) hq.le
      _ = (ENNReal.ofReal (Real.exp (ξ * pinX g - L)))⁻¹ ^ q * F (pinG g) := by
          rw [ENNReal.mul_inv (Or.inl hne0) (Or.inl ENNReal.ofReal_ne_top),
            ENNReal.mul_rpow_of_nonneg _ _ hq.le]
      _ = ENNReal.ofReal (Real.exp (q * L)) *
            (ENNReal.ofReal (Real.exp ((-q * ξ) * pinX g)) * F (pinG g)) := by
          rw [inv_ofReal_exp_rpow _ _ hq.le, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
            ← Real.exp_add]
          congr 3; ring
  have hF2 : ∫⁻ h, F h ^ 2 ∂LQGMetric.normGFFLaw ≤ 1 + Cp := by
    have := isProbabilityMeasure_normGFFLaw
    calc ∫⁻ h, F h ^ 2 ∂LQGMetric.normGFFLaw ≤ ∫⁻ h, (1 + (S h)⁻¹ ^ p) ∂LQGMetric.normGFFLaw := by
          refine lintegral_mono fun h => ?_
          have e : F h ^ 2 = (S h)⁻¹ ^ (q * 2) := by
            show ((S h)⁻¹ ^ q) ^ 2 = (S h)⁻¹ ^ (q * 2)
            rw [ENNReal.rpow_mul, ENNReal.rpow_two]
          rw [e]
          exact rpow_le_one_add_rpow _ (by positivity) (by rw [mul_comm]; exact le_max_left _ _)
      _ = 1 + ∫⁻ h, (S h)⁻¹ ^ p ∂LQGMetric.normGFFLaw := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ 1 + Cp := add_le_add le_rfl hIp
  calc ∫⁻ g, (acrossDist (rho D g) z a c)⁻¹ ^ q ∂(normLGFLaw 2)
      ≤ ∫⁻ g, ENNReal.ofReal (Real.exp (q * L)) *
          (ENNReal.ofReal (Real.exp ((-q * ξ) * pinX g)) * F (pinG g)) ∂(normLGFLaw 2) :=
        lintegral_mono_ae hpt
    _ = ENNReal.ofReal (Real.exp (q * L)) *
          ∫⁻ g, ENNReal.ofReal (Real.exp ((-q * ξ) * pinX g)) * F (pinG g) ∂(normLGFLaw 2) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.exp (q * M)) *
          (ENNReal.ofReal (Real.exp (2 * v * q ^ 2)) + (1 + Cp)) := by
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
          ((lintegral_exp_mul_le hFm _).trans
            (add_le_add (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) hF2))
        · exact mul_le_mul_of_nonneg_left ((le_abs_self L).trans hL) hq.le
        · have h1 : (-q * ξ) ^ 2 ≤ q ^ 2 := by
            rw [neg_mul, neg_sq, mul_pow]
            have : ξ ^ 2 ≤ 1 := by nlinarith
            nlinarith [sq_nonneg q]
          nlinarith

end SmallParameterAllDim.R2.Continuum
