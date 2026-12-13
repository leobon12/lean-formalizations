import SmallParameterAllDim.G.Unif.Concentration
import SmallParameterAllDim.G.Unif.InputTwo
import SmallParameterAllDim.G.Unif.InputHigh
import SmallParameterAllDim.G.Dispatch
import HigherDimLQGContinuity.Norm.PinGauss

/-!
# G: Lemma 7.3 — the negative part of the exponent (packet G2-P7d of PLAN-G)

Source: G p. 19, Lemma 7.3, (7.6): for sufficiently small `ξ`, `λ = 1 − a_ξ ≥ −C_d ξ²`, where `a_ξ = ξ Q_ξ`,
`Q_ξ = distExp d ξ`.

Main result: `lemma73_exponentLower (hd : 2 ≤ d) : ∃ C ξ₁, 0 < ξ₁ ∧ ∀ ξ ∈ (0, ξ₁], ∀ D strong at ξ,
-C ξ² ≤ 1 − ξ · distExp d ξ` (with `0 ≤ C`).

Proof (G's proof, with the second-order step made explicit). Write `ρ = rho D g` (mean-log normalization,
`E log ρ(0, e₁) = 0`), `Z = log ρ(0, e₁)`, `a = ξ Q_ξ`.
1. Jensen in the form `ρ(0, e₁) = e^Z ≥ 1 + Z`: `E ρ(0, e₁) ≥ 1`.
2. Second moment: `e^{2Z} ≤ 1 + 2Z + 4 Z² e^{2|Z|} ≤ 1 + 2Z + 32 ξ²/c² · e^{c|Z|/ξ}` (for `4ξ ≤ c`), so with the exponential
   moment (3.21) `E e^{c|Z|/ξ} ≤ 2` (`expMoment_of_input`, PG-CC) `E ρ(0, e₁)² ≤ 1 + 64 ξ²/c²`.
3. Similarity (G (1.1), `O = id`, `r = 1/2`, `z ∈ {0, e₁/2}`; PG-SIM's `ae_similarity_eq_rho_all`):
   `ρ(z, z + e₁/2) = 2^{−a} e^{ξ Y_z} ρ'(0, e₁)` with `Y_z = h_{1/2}(z)` and `ρ'` the metric of the recentred field, whose
   law is `normLGFLaw d` (`map_simField`). AM–GM: `e^{ξY}ρ' ≤ (e^{2ξY} + ρ'²)/2` (no independence used),
   `E e^{2ξY_z} = e^{2ξ² Var Y_z}` (`integral_exp_mul_sphereAvg_pinLaw`, `pinLaw_one`).
4. Triangle inequality through `e₁/2`: `1 ≤ E ρ(0, e₁) ≤ 2^{−a} Σ_z (e^{2ξ² V_z} + 1 + 64ξ²/c²)/2 ≤ 2^{1−a}(1 + Kξ²)`,
   so `(a − 1) log 2 ≤ log(1 + Kξ²) ≤ K ξ²`.

The unit-scale input is taken from `unitScaleInput_two` (`d = 2`) and `unitScaleInput_high` (`d ≥ 3`) directly
(PG-U's dispatcher was not landed when this packet ran).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace SmallParameterAllDim.G

open HigherDimLQGMetric HigherDimLQGContinuity
open HigherDimLFPP (Rd e₁)

variable {d : ℕ}

/-! ## Elementary inequalities -/

/-- `e^x ≤ 1 + x + x² e^{|x|}` for every real `x`. -/
theorem exp_le_one_add_add_sq_mul_exp_abs (x : ℝ) :
    Real.exp x ≤ 1 + x + x ^ 2 * Real.exp |x| := by
  have he1 : 1 ≤ Real.exp |x| := Real.one_le_exp (abs_nonneg x)
  rcases le_or_gt |x| 1 with hx | hx
  · have h := Real.abs_exp_sub_one_sub_id_le hx
    have h2 : x ^ 2 ≤ x ^ 2 * Real.exp |x| := le_mul_of_one_le_right (sq_nonneg x) he1
    linarith [le_abs_self (Real.exp x - 1 - x)]
  · have hsq : |x| ≤ x ^ 2 := by
      rw [← sq_abs]; nlinarith
    rcases le_or_gt 0 x with h0 | h0
    · rw [abs_of_nonneg h0] at hx ⊢
      have : Real.exp x ≤ x ^ 2 * Real.exp x :=
        le_mul_of_one_le_left (Real.exp_pos x).le (by nlinarith)
      linarith
    · have : Real.exp x ≤ 1 := Real.exp_le_one_iff.2 h0.le
      have h3 : x ^ 2 ≤ x ^ 2 * Real.exp |x| := le_mul_of_one_le_right (sq_nonneg x) he1
      rw [abs_of_neg h0] at hsq
      linarith

/-- `t² e^{2t} ≤ 8/s² · e^{st}` for `t ≥ 0`, `s ≥ 4`. -/
theorem sq_mul_exp_two_le {t s : ℝ} (ht : 0 ≤ t) (hs : 4 ≤ s) :
    t ^ 2 * Real.exp (2 * t) ≤ 8 / s ^ 2 * Real.exp (s * t) := by
  have hs0 : 0 < s := by linarith
  have hq := Real.quadratic_le_exp_of_nonneg (x := s * t / 2) (by positivity)
  have h1 : t ^ 2 ≤ 8 / s ^ 2 * Real.exp (s * t / 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg hs0.le ht]
  have h2 : Real.exp (2 * t) ≤ Real.exp (s * t / 2) := Real.exp_le_exp.2 (by nlinarith)
  calc t ^ 2 * Real.exp (2 * t) ≤ (8 / s ^ 2 * Real.exp (s * t / 2)) * Real.exp (s * t / 2) :=
        mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
    _ = 8 / s ^ 2 * Real.exp (s * t) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- The second-order bound `e^{2Z} ≤ 1 + 2Z + 32 ξ²/c² · e^{c|Z|/ξ}` for `4ξ ≤ c`. -/
theorem exp_two_mul_le {Z ξ c : ℝ} (hξ : 0 < ξ) (hc : 4 * ξ ≤ c) :
    Real.exp (2 * Z) ≤ 1 + 2 * Z + 32 * ξ ^ 2 / c ^ 2 * Real.exp (c * |Z| / ξ) := by
  have hA := exp_le_one_add_add_sq_mul_exp_abs (2 * Z)
  have hs : 4 ≤ c / ξ := by rw [le_div_iff₀ hξ]; linarith
  have hB := sq_mul_exp_two_le (abs_nonneg Z) hs
  rw [abs_mul, abs_two] at hA
  have e : 8 / (c / ξ) ^ 2 = 8 * ξ ^ 2 / c ^ 2 := by field_simp
  have e' : c / ξ * |Z| = c * |Z| / ξ := by ring
  rw [sq_abs, e, e'] at hB
  have e2 : (2 * Z) ^ 2 * Real.exp (2 * |Z|) = 4 * (Z ^ 2 * Real.exp (2 * |Z|)) := by ring
  have e3 : 32 * ξ ^ 2 / c ^ 2 * Real.exp (c * |Z| / ξ) =
      4 * (8 * ξ ^ 2 / c ^ 2 * Real.exp (c * |Z| / ξ)) := by ring
  rw [e2] at hA
  rw [e3]
  linarith

/-! ## First and second moments of `ρ(0, e₁)` -/

/-- **First and second moments of `ρ(0, e₁)`.** If `E log D(0, e₁)` is finite and `E e^{c |log ρ(0,e₁)|/ξ} ≤ 2` with
`4ξ ≤ c`, then `ρ(0, e₁)` and `ρ(0, e₁)²` are integrable, `E ρ(0, e₁) ≥ 1` (Jensen) and
`E ρ(0, e₁)² ≤ 1 + 64 ξ²/c²`. -/
theorem rho_moments (hd : 2 ≤ d) {ξ c : ℝ} (hξ : 0 < ξ) (hc : 4 * ξ ≤ c) {D : DistRd d → ContMetric d}
    (hDm : Measurable D)
    (hint : Integrable (fun g => Real.log ((D g).1 (0, e₁ d))) (normLGFLaw d))
    (hW : ∫⁻ g, ENNReal.ofReal (Real.exp (c * |Real.log ((rho D g).1 (0, e₁ d))| / ξ)) ∂(normLGFLaw d) ≤ 2) :
    Integrable (fun g => (rho D g).1 (0, e₁ d)) (normLGFLaw d) ∧
      1 ≤ ∫ g, (rho D g).1 (0, e₁ d) ∂(normLGFLaw d) ∧
      Integrable (fun g => (rho D g).1 (0, e₁ d) ^ 2) (normLGFLaw d) ∧
      ∫ g, (rho D g).1 (0, e₁ d) ^ 2 ∂(normLGFLaw d) ≤ 1 + 64 * ξ ^ 2 / c ^ 2 := by
  have : IsProbabilityMeasure (normLGFLaw d) := (normLGFLaw_spec_holds d hd).1
  have h0 := p2_zero_ne_e₁ (d := d) (by omega)
  set μ := normLGFLaw d
  set R : DistRd d → ℝ := fun g => (rho D g).1 (0, e₁ d) with hRdef
  set Z : DistRd d → ℝ := fun g => Real.log (R g) with hZdef
  set W : DistRd d → ℝ := fun g => Real.exp (c * |Z g| / ξ) with hWdef
  have hRm : Measurable R := p2_measurable_contMetric_apply (measurable_rho hDm) _
  have hZm : Measurable Z := measurable_log_rho_apply hDm _
  have hWm : Measurable W := (((measurable_const.mul hZm.abs).div_const ξ)).exp
  have hRpos : ∀ g, 0 < R g := fun g => (rho D g).apply_pos h0
  have hReq : ∀ g, R g = Real.exp (Z g) := fun g => (Real.exp_log (hRpos g)).symm
  have hZi : Integrable Z μ := integrable_log_rho hd hint
  have hZ0 : ∫ g, Z g ∂μ = 0 := integral_log_rho hd hint
  have hWi : Integrable W μ := by
    refine (lintegral_ofReal_ne_top_iff_integrable hWm.aestronglyMeasurable
      (Eventually.of_forall fun g => (Real.exp_pos _).le)).1 ?_
    exact ne_top_of_le_ne_top (by norm_num) hW
  have hWint : ∫ g, W g ∂μ ≤ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun g => (Real.exp_pos _).le)
      hWm.aestronglyMeasurable]
    have : ∫⁻ g, ENNReal.ofReal (W g) ∂μ ≤ ENNReal.ofReal 2 := by simpa using hW
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) this
  set K : ℝ := 32 * ξ ^ 2 / c ^ 2 with hKdef
  have hK : 0 ≤ K := by positivity
  have hsq : ∀ g, R g ^ 2 ≤ 1 + 2 * Z g + K * W g := by
    intro g
    rw [hReq g, ← Real.exp_nat_mul]
    push_cast
    exact exp_two_mul_le hξ hc
  have hBi : Integrable (fun g => 1 + 2 * Z g + K * W g) μ :=
    ((integrable_const 1).add (hZi.const_mul 2)).add (hWi.const_mul K)
  have hR2i : Integrable (fun g => R g ^ 2) μ := by
    refine hBi.mono' (hRm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun g => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hsq g
  have hRi : Integrable R μ := by
    refine (((integrable_const 1).add hR2i).div_const 2).mono' hRm.aestronglyMeasurable
      (Eventually.of_forall fun g => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (hRpos g)]
    show R g ≤ (1 + R g ^ 2) / 2
    nlinarith [sq_nonneg (R g - 1)]
  refine ⟨hRi, ?_, hR2i, ?_⟩
  · have hmono : ∫ g, (1 + Z g) ∂μ ≤ ∫ g, R g ∂μ :=
      integral_mono ((integrable_const 1).add hZi) hRi fun g => by
        rw [hReq g]; linarith [Real.add_one_le_exp (Z g)]
    rw [integral_add (integrable_const 1) hZi, hZ0, integral_const, probReal_univ, one_smul,
      add_zero] at hmono
    exact hmono
  · calc ∫ g, R g ^ 2 ∂μ ≤ ∫ g, (1 + 2 * Z g + K * W g) ∂μ := integral_mono hR2i hBi hsq
      _ = 1 + 2 * ∫ g, Z g ∂μ + K * ∫ g, W g ∂μ := by
          rw [integral_add (f := fun g => 1 + 2 * Z g) (g := fun g => K * W g)
              ((integrable_const 1).add (hZi.const_mul 2)) (hWi.const_mul K),
            integral_add (f := fun _ => (1 : ℝ)) (g := fun g => 2 * Z g) (integrable_const 1)
              (hZi.const_mul 2), integral_const, probReal_univ,
            one_smul, integral_const_mul, integral_const_mul]
      _ ≤ 1 + 64 * ξ ^ 2 / c ^ 2 := by
          rw [hZ0]
          have : K * ∫ g, W g ∂μ ≤ K * 2 := mul_le_mul_of_nonneg_left hWint hK
          have e : K * 2 = 64 * ξ ^ 2 / c ^ 2 := by rw [hKdef]; ring
          linarith

/-! ## One half-segment -/

/-- **One half-segment** (G (1.1) at `r = 1/2`, `O = id`): for `ξ` subcritical and `D` strong at `ξ`, if
`ρ(0, e₁)²` is integrable then `ρ(z, z + e₁/2)` is integrable and
`E ρ(z, z + e₁/2) ≤ (1/2)^{ξ Q_ξ} (e^{Var(h_{1/2}(z)) (2ξ)²/2} + E ρ(0, e₁)²)/2`. -/
theorem half_segment_bound (hd : 2 ≤ d) {ξ : ℝ} (hsub : ξ ∈ subcritSet d) {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ (distExp d ξ) D)
    (hR2i : Integrable (fun g => (rho D g).1 (0, e₁ d) ^ 2) (normLGFLaw d)) (z : Rd d) :
    Integrable (fun g => (rho D g).1 (z, z + (1 / 2 : ℝ) • e₁ d)) (normLGFLaw d) ∧
      ∫ g, (rho D g).1 (z, z + (1 / 2 : ℝ) • e₁ d) ∂(normLGFLaw d) ≤
        (1 / 2 : ℝ) ^ (ξ * distExp d ξ) *
          ((Real.exp (Var[fun g : DistRd d => sphereAvg g (1 / 2) z; normLGFLaw d] * (2 * ξ) ^ 2 / 2) +
            ∫ g, (rho D g).1 (0, e₁ d) ^ 2 ∂(normLGFLaw d)) / 2) := by
  have hP : IsProbabilityMeasure (normLGFLaw d) := (normLGFLaw_spec_holds d hd).1
  have hN : IsNormalizedLGF (id : DistRd d → DistRd d) (normLGFLaw d) := (normLGFLaw_spec_holds d hd).2.1
  set μ := normLGFLaw d
  set O : Rd d ≃ₗᵢ[ℝ] Rd d := LinearIsometryEquiv.refl ℝ (Rd d)
  set A : ℝ := (1 / 2 : ℝ) ^ (ξ * distExp d ξ) with hAdef
  have hA : 0 ≤ A := Real.rpow_nonneg (by norm_num) _
  set S : DistRd d → DistRd d := fun g => SmallParameterAllDim.simField z (1 / 2) O g with hSdef
  have hSm : Measurable S := SmallParameterAllDim.measurable_simField z O
  have hmap : μ.map S = μ := SmallParameterAllDim.map_simField hd hN z (by norm_num) O
  set R : DistRd d → ℝ := fun g => (rho D g).1 (0, e₁ d) with hRdef
  have hRm : Measurable R := p2_measurable_contMetric_apply (measurable_rho hD.measurable) _
  set Y : DistRd d → ℝ := fun g => sphereAvg g (1 / 2) z with hYdef
  have hYm : Measurable Y := measurable_sphereAvg_left _ _
  -- the Gaussian factor
  have hEY : ∫ g, Real.exp ((2 * ξ) * Y g) ∂μ = Real.exp (Var[Y; μ] * (2 * ξ) ^ 2 / 2) := by
    have h := integral_exp_mul_sphereAvg_pinLaw hd one_pos (by norm_num : (0 : ℝ) < 1 / 2) z (2 * ξ)
    rw [pinLaw_one hd] at h
    exact h
  have hEYi : Integrable (fun g => Real.exp ((2 * ξ) * Y g)) μ :=
    Integrable.of_integral_ne_zero (by rw [hEY]; exact (Real.exp_pos _).ne')
  -- the recentred metric
  have hR2S : Integrable (fun g => R (S g) ^ 2) μ := by
    have : Integrable (fun g => R g ^ 2) (μ.map S) := by rw [hmap]; exact hR2i
    exact this.comp_measurable hSm
  have hR2Seq : ∫ g, R (S g) ^ 2 ∂μ = ∫ g, R g ^ 2 ∂μ := by
    rw [← integral_map hSm.aemeasurable (hRm.pow_const 2).aestronglyMeasurable, hmap]
  -- the similarity identity
  have hsim := ae_similarity_eq_rho_all hd hsub hD μ (h := id) hN.1 z (by norm_num : (0 : ℝ) < 1 / 2) O
  have hpt : ∀ᵐ g ∂μ, (rho D g).1 (z, z + (1 / 2 : ℝ) • e₁ d) =
      A * Real.exp (ξ * Y g) * R (S g) := by
    filter_upwards [hsim] with g hg
    have := hg 0 (e₁ d)
    simp only [id, map_zero, smul_zero, add_zero] at this
    rw [show O (e₁ d) = e₁ d from rfl] at this
    exact this
  set B : DistRd d → ℝ := fun g => A * ((Real.exp ((2 * ξ) * Y g) + R (S g) ^ 2) / 2) with hBdef
  have hBi : Integrable B μ := ((hEYi.add hR2S).div_const 2).const_mul A
  have hle : ∀ g, A * Real.exp (ξ * Y g) * R (S g) ≤ B g := by
    intro g
    have h2 : Real.exp ((2 * ξ) * Y g) = Real.exp (ξ * Y g) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [hBdef]
    simp only
    rw [h2, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (Real.exp (ξ * Y g) - R (S g))]) hA
  have hfm : Measurable fun g => (rho D g).1 (z, z + (1 / 2 : ℝ) • e₁ d) :=
    p2_measurable_contMetric_apply (measurable_rho hD.measurable) _
  have hnn : ∀ g, 0 ≤ (rho D g).1 (z, z + (1 / 2 : ℝ) • e₁ d) := fun g => (rho D g).nonneg _ _
  have hdom : ∀ᵐ g ∂μ, (rho D g).1 (z, z + (1 / 2 : ℝ) • e₁ d) ≤ B g := by
    filter_upwards [hpt] with g hg
    rw [hg]; exact hle g
  have hi : Integrable (fun g => (rho D g).1 (z, z + (1 / 2 : ℝ) • e₁ d)) μ := by
    refine hBi.mono' hfm.aestronglyMeasurable ?_
    filter_upwards [hdom] with g hg
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn g)]
    exact hg
  refine ⟨hi, ?_⟩
  calc ∫ g, (rho D g).1 (z, z + (1 / 2 : ℝ) • e₁ d) ∂μ ≤ ∫ g, B g ∂μ := integral_mono_ae hi hBi hdom
    _ = A * ((Real.exp (Var[Y; μ] * (2 * ξ) ^ 2 / 2) + ∫ g, R g ^ 2 ∂μ) / 2) := by
        rw [hBdef]
        simp only
        rw [integral_const_mul, integral_div, integral_add hEYi hR2S, hEY, hR2Seq]

/-! ## Lemma 7.3 -/

/-- **G Lemma 7.3, (7.6)** (the negative part of the exponent): for every `d ≥ 2` there are `C ≥ 0` and `ξ₁ > 0` such
that for every `ξ ∈ (0, ξ₁]` and every strong assignment `D` at `(ξ, Q_ξ)`, `λ = 1 − ξ Q_ξ ≥ −C ξ²`. -/
theorem lemma73_exponentLower (hd : 2 ≤ d) :
    ∃ C ξ₁ : ℝ, 0 ≤ C ∧ 0 < ξ₁ ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₁, ∀ D : DistRd d → ContMetric d,
      IsStrongExpMetric d ξ (distExp d ξ) D → -C * ξ ^ 2 ≤ 1 - ξ * distExp d ξ := by
  obtain ⟨ξ₀, β, hI⟩ : ∃ ξ₁ β : ℝ, UnitScaleInput d ξ₁ β := by
    rcases (by omega : d = 2 ∨ 3 ≤ d) with rfl | h3
    · exact unitScaleInput_two
    · exact unitScaleInput_high h3
  obtain ⟨ξ₂, c, hξ₂, hc, hexp⟩ := expMoment_of_input hd hI
  have hP : IsProbabilityMeasure (normLGFLaw d) := (normLGFLaw_spec_holds d hd).1
  set V₀ : ℝ := Var[fun g : DistRd d => sphereAvg g (1 / 2) (0 : Rd d); normLGFLaw d]
  set V₁ : ℝ := Var[fun g : DistRd d => sphereAvg g (1 / 2) ((1 / 2 : ℝ) • e₁ d); normLGFLaw d]
  set V : ℝ := max V₀ V₁ with hVdef
  have hV0 : 0 ≤ V := le_max_of_le_left (variance_nonneg _ _)
  -- `K` bounds the relative excess: `E ρ(0,e₁) ≤ 2^{1-a} (1 + K ξ²)`
  set K : ℝ := 2 * V * Real.exp (2 * V) + 64 / c ^ 2 with hKdef
  have hK : 0 ≤ K := by positivity
  refine ⟨K / Real.log 2, min ξ₀ (min ξ₂ (min (c / 4) 1)), div_nonneg hK (Real.log_pos one_lt_two).le,
    lt_min hI.pos (lt_min hξ₂ (lt_min (by positivity) one_pos)), fun ξ hξ D hD => ?_⟩
  have hξ0 : 0 < ξ := hξ.1
  have hξ₀ : ξ ≤ ξ₀ := hξ.2.trans (min_le_left _ _)
  have hξ₂' : ξ ≤ ξ₂ := hξ.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hξc : ξ ≤ c / 4 := hξ.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hξ1 : ξ ≤ 1 := hξ.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hsub := hI.sub ξ ⟨hξ0, hξ₀⟩
  have hint := hI.logInt ξ ⟨hξ0, hξ₀⟩ D hD
  have hW := hexp ξ ⟨hξ0, hξ₂'⟩ D hD
  obtain ⟨hRi, hR1, hR2i, hR2⟩ := rho_moments hd hξ0 (by linarith) hD.measurable hint hW
  obtain ⟨hi₀, hb₀⟩ := half_segment_bound hd hsub hD hR2i 0
  obtain ⟨hi₁, hb₁⟩ := half_segment_bound hd hsub hD hR2i ((1 / 2 : ℝ) • e₁ d)
  set a : ℝ := ξ * distExp d ξ with hadef
  set A : ℝ := (1 / 2 : ℝ) ^ a with hAdef
  have hA : 0 ≤ A := Real.rpow_nonneg (by norm_num) _
  set E2 : ℝ := ∫ g, (rho D g).1 (0, e₁ d) ^ 2 ∂(normLGFLaw d)
  -- the Gaussian factors
  have hgauss : ∀ v : ℝ, 0 ≤ v → v ≤ V → Real.exp (v * (2 * ξ) ^ 2 / 2) ≤ 1 + 2 * V * Real.exp (2 * V) * ξ ^ 2 := by
    intro v hv hvV
    set u : ℝ := v * (2 * ξ) ^ 2 / 2
    have hu0 : 0 ≤ u := by positivity
    have hu : u ≤ 2 * V * ξ ^ 2 := by
      have : u = 2 * v * ξ ^ 2 := by ring
      rw [this]; nlinarith [sq_nonneg ξ]
    have hu2 : u ≤ 2 * V := by
      have : ξ ^ 2 ≤ 1 := by nlinarith
      nlinarith
    -- `e^u ≤ 1 + u e^u`
    have h1 : Real.exp u ≤ 1 + u * Real.exp u := by
      have := Real.add_one_le_exp (-u)
      rw [Real.exp_neg] at this
      have hpos := Real.exp_pos u
      have : 1 ≤ (1 + u * Real.exp u) * (Real.exp u)⁻¹ * Real.exp u := by
        rw [mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]; nlinarith
      nlinarith [mul_inv_cancel₀ hpos.ne']
    calc Real.exp u ≤ 1 + u * Real.exp u := h1
      _ ≤ 1 + (2 * V * ξ ^ 2) * Real.exp (2 * V) :=
          by gcongr 1 + ?_; exact mul_le_mul hu (Real.exp_le_exp.2 hu2) (Real.exp_pos _).le (by positivity)
      _ = 1 + 2 * V * Real.exp (2 * V) * ξ ^ 2 := by ring
  have hg₀ := hgauss V₀ (variance_nonneg _ _) (le_max_left _ _)
  have hg₁ := hgauss V₁ (variance_nonneg _ _) (le_max_right _ _)
  -- the triangle inequality through `e₁/2`
  have hmid : (1 / 2 : ℝ) • e₁ d + (1 / 2 : ℝ) • e₁ d = e₁ d := by
    rw [← add_smul]; norm_num
  have htri : ∫ g, (rho D g).1 (0, e₁ d) ∂(normLGFLaw d) ≤
      ∫ g, (rho D g).1 ((0 : Rd d), (0 : Rd d) + (1 / 2 : ℝ) • e₁ d) ∂(normLGFLaw d) +
        ∫ g, (rho D g).1 ((1 / 2 : ℝ) • e₁ d, (1 / 2 : ℝ) • e₁ d + (1 / 2 : ℝ) • e₁ d) ∂(normLGFLaw d) := by
    rw [← integral_add hi₀ hi₁]
    refine integral_mono hRi (hi₀.add hi₁) fun g => ?_
    simp only [zero_add, hmid]
    exact (rho D g).apply_triangle _ _ _
  -- assemble: `1 ≤ A (2 + K ξ²)`
  have hmain : 1 ≤ A * (2 + K * ξ ^ 2) := by
    have hsum := hR1.trans (htri.trans (add_le_add hb₀ hb₁))
    have : A * ((Real.exp (V₀ * (2 * ξ) ^ 2 / 2) + E2) / 2) +
        A * ((Real.exp (V₁ * (2 * ξ) ^ 2 / 2) + E2) / 2) ≤ A * (2 + K * ξ ^ 2) := by
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ hA
      have e : 2 + K * ξ ^ 2 = 2 + 2 * V * Real.exp (2 * V) * ξ ^ 2 + 64 * ξ ^ 2 / c ^ 2 := by
        rw [hKdef]; ring
      rw [e]
      linarith
    exact hsum.trans this
  -- take logarithms
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hApos : 0 < A := Real.rpow_pos_of_pos (by norm_num) _
  have hM : 0 < 2 + K * ξ ^ 2 := by positivity
  have hlogA : Real.log A = -(a * Real.log 2) := by
    rw [hAdef, Real.log_rpow (by norm_num), one_div, Real.log_inv]; ring
  have h1 : 0 ≤ Real.log A + Real.log (2 + K * ξ ^ 2) := by
    rw [← Real.log_mul hApos.ne' hM.ne']
    exact Real.log_nonneg hmain
  have h2 : Real.log (2 + K * ξ ^ 2) ≤ Real.log 2 + K * ξ ^ 2 / 2 := by
    have e : 2 + K * ξ ^ 2 = 2 * (1 + K * ξ ^ 2 / 2) := by ring
    have hpos : (0 : ℝ) < 1 + K * ξ ^ 2 / 2 := by positivity
    rw [e, Real.log_mul (by norm_num) hpos.ne']
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + K * ξ ^ 2 / 2 by positivity)
    linarith
  have h3 : (a - 1) * Real.log 2 ≤ K * ξ ^ 2 := by
    rw [hlogA] at h1
    nlinarith [sq_nonneg ξ]
  have h4 : a - 1 ≤ K / Real.log 2 * ξ ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]; linarith
  linarith

end SmallParameterAllDim.G
