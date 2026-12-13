import SmallParameterAllDim.G.Geometry.ApproxGeod
import SmallParameterAllDim.Frozen.G.Defs.MaxDev
import HigherDimLQGContinuity.Core.Interfaces
import HigherDimLQGMetric.Sphere.Conv

/-!
# PF-RATE: the moment rate of the maximal deviation (PLAN-F, Layer C)

For every `p ≥ 1`, uniformly over strong metrics at small `ξ` and over a.s. constant-speed geodesics `η` from `0` to `e₁`,
`‖M(η)‖_{L^p(normLGFLaw d)} ≤ C ξ^{1/3}` (PLAN-F §3 PF-RATE; finding PF-F3).

Route (PLAN-F): on G's good event `{sup_{B̄₃²} |ρ − |·−·|| ≤ C ξ log(e/ξ)}` (G Lemma 4.2, packet PG-L42
`euclid_good_event`) the geodesic is a Euclidean approximate geodesic (PG-AG `ApproxGeodRd`), hence `M ≤ 2√Δ`
(`ApproxGeodRd.iSup_infDist_le_sqrt`), and `ξ log(e/ξ) ≤ 4 ξ^{2/3}`. Off the good event (probability `≤ C ξ^{2p/3}`) we use
the pointwise inequality `x ≤ λ + x²/λ` with `λ = ξ^{-p/3}` and the uniform `2p`-th moment of `M` (PG-L42
`maxDev_moment_uniform`). This replaces Cauchy–Schwarz and needs no measurability of `η` or of `D` (all integrals are lower
Lebesgue integrals; only constants and the indicator of a measurable hull are added).

## Inputs taken as named hypotheses
PG-L42 (`SmallParameterAllDim/G/Remainder/GoodEvent.lean`) was not landed when this file was written. Its two planned
statements (PLAN-G §3, PG-L42, verbatim after the binder `(hd : 2 ≤ d)`) are the `Prop`s `EuclidGoodEventStmt d` and
`MaxDevMomentUniformStmt d` below; once PG-L42 lands they are discharged by `G.euclid_good_event hd` and
`G.maxDev_moment_uniform hd`.

PG-L43's `mpNorm` (`G/Remainder/Energy.lean`) was not landed either; its planned definition
`mpNorm p η := (∫⁻ g, ENNReal.ofReal (maxDev d (η g)) ^ p ∂normLGFLaw d).toReal ^ (1/p)` is written out unfolded in
`maxDev_moment_rate`, so the result closes `G.mpNorm p η ≤ C * ξ ^ (1/3)` by `exact` (delta-unfolding).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set
open HigherDimLQGMetric HigherDimLQGContinuity
open HigherDimLFPP (Rd e₁)
open scoped ENNReal

namespace SmallParameterAllDim.F

variable {d : ℕ}

/-! ## The PG-L42 inputs (planned statements, PLAN-G §3) -/

/-- PG-L42 `euclid_good_event` (PLAN-G §3), verbatim after `(hd : 2 ≤ d)`: G Lemma 4.2 in the form
`P{Δ > C ξ log(e/ξ)} ≤ C ξ^K`. -/
def EuclidGoodEventStmt (d : ℕ) : Prop :=
  ∀ K : ℝ, 0 < K → ∃ ξ₃ C : ℝ, 0 < ξ₃ ∧ 0 < C ∧
    ∀ ξ ∈ Ioc (0 : ℝ) ξ₃, ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
      normLGFLaw d {g | ENNReal.ofReal (C * ξ * Real.log (Real.exp 1 / ξ)) <
        supDistLU d 3 (rho D g).1 (euclidDistC d)} ≤ ENNReal.ofReal (C * ξ ^ K)

/-- PG-L42 `maxDev_moment_uniform` (PLAN-G §3), verbatim after `(hd : 2 ≤ d)`: uniform moments of `M`. -/
def MaxDevMomentUniformStmt (d : ℕ) : Prop :=
  ∀ p : ℝ, 1 ≤ p → ∃ ξ₃ C : ℝ, 0 < ξ₃ ∧
    ∀ ξ ∈ Ioc (0 : ℝ) ξ₃, ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
      IsNormalizedLGF h P → ∀ η : Ω → C(unitInterval, Rd d),
      (∀ᵐ ω ∂P, IsConstSpeedGeod (D (h ω)) 0 (e₁ d) (η ω)) →
        ∫⁻ ω, ENNReal.ofReal (STG.maxDev d (η ω)) ^ p ∂P ≤ ENNReal.ofReal C

/-! ## Deterministic step: good event ⇒ small deviation -/

theorem maxDev_nonneg (η : C(unitInterval, Rd d)) : 0 ≤ STG.maxDev d η :=
  Real.iSup_nonneg fun _ => Metric.infDist_nonneg

/-- On the event `sup_{B̄₃²} |ρ − |·−·|| ≤ Δ` with `Δ ≤ 1/100`, a constant-speed `D`-geodesic from `0` to `e₁` has
`M(η) ≤ 2√Δ` (PG-AG). -/
theorem maxDev_le_of_supDistLU (hd : 2 ≤ d) (D : DistRd d → ContMetric d) (g : DistRd d)
    (η : C(unitInterval, Rd d)) (hη : IsConstSpeedGeod (D g) 0 (e₁ d) η) {Δ : ℝ} (hΔ0 : 0 ≤ Δ)
    (hΔ1 : Δ ≤ 1 / 100) (hsup : supDistLU d 3 (rho D g).1 (euclidDistC d) ≤ ENNReal.ofReal Δ) :
    STG.maxDev d η ≤ 2 * Real.sqrt Δ := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨h0, h1, hgeo⟩ := hη
  have hA : G.ApproxGeodRd d (rho D g).1 η Δ :=
    { nonneg := hΔ0
      le := hΔ1
      err := fun z w hz hw => by
        have hmem : (z, w) ∈ Metric.closedBall (0 : Rd d) 3 ×ˢ Metric.closedBall (0 : Rd d) 3 :=
          ⟨mem_closedBall_zero_iff.2 hz, mem_closedBall_zero_iff.2 hw⟩
        have hle : edist ((rho D g).1 (z, w)) (euclidDistC d (z, w)) ≤ ENNReal.ofReal Δ :=
          le_trans (le_iSup₂ (f := fun p _ => edist ((rho D g).1 p) (euclidDistC d p)) (z, w) hmem) hsup
        rw [edist_le_ofReal hΔ0, Real.dist_eq] at hle
        simpa [euclidDistC, dist_eq_norm] using hle
      zero := h0
      one := h1
      geod := fun s t => by
        simp only [rho, ContMetric.smul_apply, hgeo s t]
        rw [abs_sub_comm]; ring }
  exact hA.iSup_infDist_le_sqrt hd1

/-! ## Elementary real inequalities -/

/-- `ξ log(e/ξ) ≤ 4 ξ^{2/3}` on `(0, 1]`. -/
theorem mul_log_e_div_le (ξ : ℝ) (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) :
    ξ * Real.log (Real.exp 1 / ξ) ≤ 4 * ξ ^ (2 / 3 : ℝ) := by
  have hlog : Real.log (Real.exp 1 / ξ) = 1 + Real.log ξ⁻¹ := by
    rw [Real.log_div (Real.exp_pos 1).ne' hξ.ne', Real.log_exp, Real.log_inv]; ring
  have h1 : Real.log ξ⁻¹ ≤ ξ⁻¹ ^ (1 / 3 : ℝ) / (1 / 3) :=
    Real.log_le_rpow_div (inv_nonneg.2 hξ.le) (by norm_num)
  have h2 : ξ * ξ⁻¹ ^ (1 / 3 : ℝ) = ξ ^ (2 / 3 : ℝ) := by
    rw [Real.inv_rpow hξ.le, ← Real.rpow_neg_one, ← Real.rpow_mul hξ.le]
    conv_lhs => arg 1; rw [← Real.rpow_one ξ]
    rw [← Real.rpow_add hξ]; norm_num
  have h3 : ξ ≤ ξ ^ (2 / 3 : ℝ) := by
    conv_lhs => rw [← Real.rpow_one ξ]
    exact Real.rpow_le_rpow_of_exponent_ge hξ hξ1 (by norm_num)
  rw [hlog]
  have : ξ * Real.log ξ⁻¹ ≤ 3 * ξ ^ (2 / 3 : ℝ) := by
    calc ξ * Real.log ξ⁻¹ ≤ ξ * (ξ⁻¹ ^ (1 / 3 : ℝ) / (1 / 3)) := mul_le_mul_of_nonneg_left h1 hξ.le
      _ = 3 * (ξ * ξ⁻¹ ^ (1 / 3 : ℝ)) := by ring
      _ = 3 * ξ ^ (2 / 3 : ℝ) := by rw [h2]
  nlinarith

/-- `x ≤ λ + x²/λ` for `λ > 0` (with `x²/λ` written `λ⁻¹ * x²`). -/
theorem le_add_inv_mul_sq {x lam : ℝ} (hlam : 0 < lam) : x ≤ lam + lam⁻¹ * x ^ 2 := by
  have h : lam * x ≤ lam ^ 2 + x ^ 2 := by nlinarith [sq_nonneg (x - lam)]
  have : lam⁻¹ * (lam * x) ≤ lam⁻¹ * (lam ^ 2 + x ^ 2) :=
    mul_le_mul_of_nonneg_left h (inv_nonneg.2 hlam.le)
  rw [← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul, mul_add] at this
  have hl : lam⁻¹ * lam ^ 2 = lam := by field_simp
  linarith

/-! ## The moment rate -/

/-- **PF-RATE, integral form.** `E M(η)^p ≤ C ξ^{p/3}` uniformly over strong metrics at small `ξ` and a.s. geodesics,
given PG-L42's two planned statements. -/
theorem maxDev_lintegral_rate (hd : 2 ≤ d) (hGood : EuclidGoodEventStmt d)
    (hMom : MaxDevMomentUniformStmt d) :
    ∀ p : ℝ, 1 ≤ p → ∃ ξ₃ C : ℝ, 0 < ξ₃ ∧ 0 ≤ C ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₃,
    ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
    ∀ η : DistRd d → C(unitInterval, Rd d), (∀ᵐ g ∂(normLGFLaw d), IsConstSpeedGeod (D g) 0 (e₁ d) (η g)) →
      ∫⁻ g, ENNReal.ofReal (STG.maxDev d (η g)) ^ p ∂normLGFLaw d ≤
        ENNReal.ofReal (C * ξ ^ (p / 3)) := by
  intro p hp
  have : IsProbabilityMeasure (normLGFLaw d) := (normLGFLaw_spec_holds d hd).1
  have hid : IsNormalizedLGF id (normLGFLaw d) := (normLGFLaw_spec_holds d hd).2.1
  have hp0 : 0 < p := by linarith
  obtain ⟨ξa, Ca, hξa, hMa⟩ := hMom (2 * p) (by linarith)
  obtain ⟨ξb, Cb, hξb, hCb, hGb⟩ := hGood (2 * p / 3) (by positivity)
  set A : ℝ := 4 * Real.sqrt Cb with hAdef
  have hA0 : 0 ≤ A := by positivity
  set Ca' : ℝ := max Ca 0
  set δ : ℝ := (1 / (400 * Cb)) ^ (3 / 2 : ℝ) with hδdef
  have hδ : 0 < δ := by positivity
  refine ⟨min (min ξa ξb) (min 1 δ), A ^ p + Cb + Ca', ?_, by positivity, ?_⟩
  · exact lt_min (lt_min hξa hξb) (lt_min one_pos hδ)
  intro ξ hξ D hD η hη
  obtain ⟨hξ0, hξ3⟩ := hξ
  have hξa' : ξ ≤ ξa := hξ3.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hξb' : ξ ≤ ξb := hξ3.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hξ1 : ξ ≤ 1 := hξ3.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hξδ : ξ ≤ δ := hξ3.trans ((min_le_right _ _).trans (min_le_right _ _))
  -- the good-event threshold `Δ`
  set Δ : ℝ := Cb * ξ * Real.log (Real.exp 1 / ξ) with hΔdef
  have hlog1 : 1 ≤ Real.log (Real.exp 1 / ξ) := by
    rw [Real.log_div (Real.exp_pos 1).ne' hξ0.ne', Real.log_exp]
    have : Real.log ξ ≤ 0 := Real.log_nonpos hξ0.le hξ1
    linarith
  have hΔ0 : 0 ≤ Δ := by
    have : 0 ≤ Real.log (Real.exp 1 / ξ) := by linarith
    positivity
  have hΔle : Δ ≤ 4 * Cb * ξ ^ (2 / 3 : ℝ) := by
    have := mul_log_e_div_le ξ hξ0 hξ1
    calc Δ = Cb * (ξ * Real.log (Real.exp 1 / ξ)) := by rw [hΔdef]; ring
      _ ≤ Cb * (4 * ξ ^ (2 / 3 : ℝ)) := mul_le_mul_of_nonneg_left this hCb.le
      _ = 4 * Cb * ξ ^ (2 / 3 : ℝ) := by ring
  have hξ23 : ξ ^ (2 / 3 : ℝ) ≤ 1 / (400 * Cb) := by
    have := Real.rpow_le_rpow hξ0.le hξδ (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rw [hδdef, ← Real.rpow_mul (by positivity)] at this
    norm_num at this ⊢
    exact this
  have hΔ1 : Δ ≤ 1 / 100 := by
    have h4 : 4 * Cb * ξ ^ (2 / 3 : ℝ) ≤ 4 * Cb * (1 / (400 * Cb)) :=
      mul_le_mul_of_nonneg_left hξ23 (by positivity)
    have h5 : 4 * Cb * (1 / (400 * Cb)) = 1 / 100 := by field_simp; norm_num
    linarith
  -- `2√Δ ≤ A ξ^{1/3}`
  have hξ13 : 0 ≤ ξ ^ (1 / 3 : ℝ) := by positivity
  have hsq13 : (ξ ^ (1 / 3 : ℝ)) ^ 2 = ξ ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hξ0.le]; norm_num
  have hAbound : 2 * Real.sqrt Δ ≤ A * ξ ^ (1 / 3 : ℝ) := by
    have hl : (2 * Real.sqrt Δ) ^ 2 = 4 * Δ := by rw [mul_pow, Real.sq_sqrt hΔ0]; norm_num
    have hr : (A * ξ ^ (1 / 3 : ℝ)) ^ 2 = 16 * Cb * ξ ^ (2 / 3 : ℝ) := by
      rw [mul_pow, hsq13, hAdef, mul_pow, Real.sq_sqrt hCb.le]; ring
    have hle2 : (2 * Real.sqrt Δ) ^ 2 ≤ (A * ξ ^ (1 / 3 : ℝ)) ^ 2 := by rw [hl, hr]; linarith
    have h0 : 0 ≤ 2 * Real.sqrt Δ := by positivity
    have h1 : 0 ≤ A * ξ ^ (1 / 3 : ℝ) := by positivity
    nlinarith
  -- the bad event and its measurable hull
  set B : Set (DistRd d) := {g | ENNReal.ofReal Δ < supDistLU d 3 (rho D g).1 (euclidDistC d)} with hBdef
  have hBμ : normLGFLaw d B ≤ ENNReal.ofReal (Cb * ξ ^ (2 * p / 3)) := hGb ξ ⟨hξ0, hξb'⟩ D hD
  set B' := toMeasurable (normLGFLaw d) B
  have hB'm : MeasurableSet B' := measurableSet_toMeasurable _ _
  have hB'μ : normLGFLaw d B' = normLGFLaw d B := measure_toMeasurable B
  -- the free parameter `λ = ξ^{-p/3}`
  set c : ℝ := ξ ^ (p / 3) with hcdef
  have hc : 0 < c := by positivity
  set lam : ℝ := c⁻¹
  have hlam : 0 < lam := inv_pos.2 hc
  -- pointwise a.e. bound
  set m : DistRd d → ℝ := fun g => STG.maxDev d (η g)
  have hpt : ∀ᵐ g ∂(normLGFLaw d), ENNReal.ofReal (m g) ^ p ≤
      (ENNReal.ofReal ((A * ξ ^ (1 / 3 : ℝ)) ^ p) + B'.indicator (fun _ => ENNReal.ofReal lam) g) +
        ENNReal.ofReal c * ENNReal.ofReal (m g) ^ (2 * p) := by
    filter_upwards [hη] with g hg
    have hm0 : 0 ≤ m g := maxDev_nonneg _
    rw [ENNReal.ofReal_rpow_of_nonneg hm0 hp0.le, ENNReal.ofReal_rpow_of_nonneg hm0 (by linarith)]
    by_cases hgB : g ∈ B'
    · rw [indicator_of_mem hgB]
      have hx := le_add_inv_mul_sq (x := m g ^ p) hlam
      have hsq : (m g ^ p) ^ 2 = m g ^ (2 * p) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hm0]; norm_num [mul_comm]
      rw [hsq, inv_inv] at hx
      calc ENNReal.ofReal (m g ^ p) ≤ ENNReal.ofReal (lam + c * m g ^ (2 * p)) := ENNReal.ofReal_le_ofReal hx
        _ = ENNReal.ofReal lam + ENNReal.ofReal c * ENNReal.ofReal (m g ^ (2 * p)) := by
          rw [ENNReal.ofReal_add hlam.le (by positivity), ENNReal.ofReal_mul hc.le]
        _ ≤ _ := by gcongr; exact le_add_self
    · rw [indicator_of_notMem hgB, add_zero]
      have hgB0 : g ∉ B := fun h => hgB (subset_toMeasurable _ _ h)
      have hsup : supDistLU d 3 (rho D g).1 (euclidDistC d) ≤ ENNReal.ofReal Δ := not_lt.1 hgB0
      have hM : m g ≤ A * ξ ^ (1 / 3 : ℝ) :=
        (maxDev_le_of_supDistLU hd D g (η g) hg hΔ0 hΔ1 hsup).trans hAbound
      calc ENNReal.ofReal (m g ^ p) ≤ ENNReal.ofReal ((A * ξ ^ (1 / 3 : ℝ)) ^ p) :=
            ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hm0 hM hp0.le)
        _ ≤ _ := le_self_add
  -- the uniform `2p`-moment
  have hmom : ∫⁻ g, ENNReal.ofReal (m g) ^ (2 * p) ∂normLGFLaw d ≤ ENNReal.ofReal Ca :=
    hMa ξ ⟨hξ0, hξa'⟩ D hD (normLGFLaw d) id hid η hη
  -- integrate
  have hmeas : Measurable fun g : DistRd d =>
      ENNReal.ofReal ((A * ξ ^ (1 / 3 : ℝ)) ^ p) + B'.indicator (fun _ => ENNReal.ofReal lam) g :=
    (measurable_const.indicator hB'm).const_add _
  have hint := lintegral_mono_ae hpt
  rw [lintegral_add_left hmeas, lintegral_add_left measurable_const, lintegral_const,
    lintegral_indicator_const hB'm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, measure_univ, mul_one,
    hB'μ] at hint
  refine hint.trans ?_
  -- arithmetic
  have hApow : (A * ξ ^ (1 / 3 : ℝ)) ^ p = A ^ p * c := by
    rw [Real.mul_rpow hA0 hξ13, ← Real.rpow_mul hξ0.le, hcdef]; ring_nf
  have hc2 : ξ ^ (2 * p / 3) = c * c := by
    rw [hcdef, ← Real.rpow_add hξ0]; ring_nf
  have h1 : ENNReal.ofReal lam * normLGFLaw d B ≤ ENNReal.ofReal (Cb * c) := by
    calc ENNReal.ofReal lam * normLGFLaw d B ≤ ENNReal.ofReal lam * ENNReal.ofReal (Cb * ξ ^ (2 * p / 3)) := by
          gcongr
      _ = ENNReal.ofReal (lam * (Cb * ξ ^ (2 * p / 3))) := (ENNReal.ofReal_mul hlam.le).symm
      _ = ENNReal.ofReal (Cb * c) := by
          congr 1; rw [hc2]; field_simp; exact inv_mul_cancel₀ hc.ne'
  have h2 : ENNReal.ofReal c * ∫⁻ g, ENNReal.ofReal (m g) ^ (2 * p) ∂normLGFLaw d ≤ ENNReal.ofReal (Ca' * c) := by
    calc ENNReal.ofReal c * ∫⁻ g, ENNReal.ofReal (m g) ^ (2 * p) ∂normLGFLaw d
        ≤ ENNReal.ofReal c * ENNReal.ofReal Ca' := by
          gcongr; exact hmom.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
      _ = ENNReal.ofReal (Ca' * c) := by rw [← ENNReal.ofReal_mul hc.le, mul_comm]
  have hCa' : 0 ≤ Ca' := le_max_right _ _
  calc ENNReal.ofReal ((A * ξ ^ (1 / 3 : ℝ)) ^ p) + ENNReal.ofReal lam * normLGFLaw d B +
        ENNReal.ofReal c * ∫⁻ g, ENNReal.ofReal (m g) ^ (2 * p) ∂normLGFLaw d
      ≤ ENNReal.ofReal (A ^ p * c) + ENNReal.ofReal (Cb * c) + ENNReal.ofReal (Ca' * c) := by
        rw [hApow]; gcongr
    _ = ENNReal.ofReal ((A ^ p + Cb + Ca') * c) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- **PF-RATE** (PLAN-F §3, `maxDev_moment_rate`): `mpNorm p η ≤ C ξ^{1/3}`, with PG-L43's planned
`mpNorm p η = (∫⁻ g, ofReal (maxDev d (η g)) ^ p ∂normLGFLaw d).toReal ^ (1/p)` written out, and PG-L42's two planned
statements as the hypotheses `hGood`, `hMom`. -/
theorem maxDev_moment_rate (hd : 2 ≤ d) (hGood : EuclidGoodEventStmt d)
    (hMom : MaxDevMomentUniformStmt d) :
    ∀ p : ℝ, 1 ≤ p → ∃ ξ₃ C : ℝ, 0 < ξ₃ ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₃,
    ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
    ∀ η : DistRd d → C(unitInterval, Rd d), (∀ᵐ g ∂(normLGFLaw d), IsConstSpeedGeod (D g) 0 (e₁ d) (η g)) →
      (∫⁻ g, ENNReal.ofReal (STG.maxDev d (η g)) ^ p ∂normLGFLaw d).toReal ^ (1 / p) ≤
        C * ξ ^ (1 / 3 : ℝ) := by
  intro p hp
  have hp0 : 0 < p := by linarith
  obtain ⟨ξ₃, C, hξ₃, hC, hrate⟩ := maxDev_lintegral_rate hd hGood hMom p hp
  refine ⟨ξ₃, C ^ (1 / p), hξ₃, fun ξ hξ D hD η hη => ?_⟩
  have hξ0 : 0 < ξ := hξ.1
  have hX : 0 ≤ C * ξ ^ (p / 3) := by positivity
  have hle : (∫⁻ g, ENNReal.ofReal (STG.maxDev d (η g)) ^ p ∂normLGFLaw d).toReal ≤ C * ξ ^ (p / 3) :=
    ENNReal.toReal_le_of_le_ofReal hX (hrate ξ hξ D hD η hη)
  calc (∫⁻ g, ENNReal.ofReal (STG.maxDev d (η g)) ^ p ∂normLGFLaw d).toReal ^ (1 / p)
      ≤ (C * ξ ^ (p / 3)) ^ (1 / p) := Real.rpow_le_rpow ENNReal.toReal_nonneg hle (by positivity)
    _ = C ^ (1 / p) * ξ ^ (1 / 3 : ℝ) := by
        rw [Real.mul_rpow hC (by positivity), ← Real.rpow_mul hξ0.le]
        congr 2; field_simp

end SmallParameterAllDim.F
