import PositiveQMetric.S21.ChainWindow

/-!
# SV-21.3: the Gaussian clauses of the chain drift inputs

For the actual unit `s21Unit` under the canonical law, the unit ratio of the
64-adic chain is `u_k/u_{k+1} = 64^{ξQ} exp(ξ X_k)` with
`X_k = h_{r_k}(c) − h_{r_{k+1}}(c)` centred Gaussian of variance `≤ log 64 + K`;
hence its exponential moment clause in `S21ChainDriftInputs` holds with the
explicit constant `s21GaussKappa`, and it is measurable. What remains of the drift
inputs is `S21ChainDriftCoreInputs` (local σ-algebras with the colored block
inequality, measurability and locality of the cores, the uniform core moment).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PositiveQMetric

open Assembly HigherDimLQGMetric

/-- Exponential moment of a centred real Gaussian. -/
theorem s21_gaussian_lintegral_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : HasGaussianLaw X P) (h0 : P[X] = 0) {V : ℝ}
    (hV : Var[X; P] ≤ V) (u : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (u * X ω)) ∂P ≤ ENNReal.ofReal (Real.exp (V * u ^ 2 / 2)) := by
  have hae : AEMeasurable X P := hX.aemeasurable
  have hmap := hX.map_eq_gaussianReal
  rw [h0] at hmap
  rw [← lintegral_map' (f := fun x => ENNReal.ofReal (Real.exp (u * x))) (by fun_prop) hae, hmap]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal u)
    (ae_of_all _ fun x => (Real.exp_pos _).le)]
  apply ENNReal.ofReal_le_ofReal
  have h2 : ∫ x, Real.exp (u * x) ∂gaussianReal 0 Var[X; P].toNNReal =
      Real.exp ((Var[X; P].toNNReal : ℝ) * u ^ 2 / 2) := by
    have h3 := congrFun (mgf_id_gaussianReal (μ := (0 : ℝ)) (v := Var[X; P].toNNReal)) u
    simp only [mgf, id, zero_mul, zero_add] at h3
    exact h3
  rw [h2]
  apply Real.exp_le_exp.mpr
  have hv0 : 0 ≤ Var[X; P] := variance_nonneg _ _
  rw [Real.coe_toNNReal _ hv0]
  nlinarith [sq_nonneg u]

/-- The variance constant of the sphere-average increments. -/
def s21VarK (p : Parameters) : ℝ :=
  Classical.choose (exists_variance_sphereAvg_sub_le.{0} (d := p.d)
    (le_trans (by norm_num) p.dimension))

theorem s21VarK_spec (p : Parameters) :
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd p.d},
      IsWholeSpaceLGF h P → ∀ {r ρ : ℝ}, 0 < r → 0 < ρ → ∀ z w : HigherDimLFPP.Rd p.d,
        (r ≤ ρ → Var[fun ω => sphereAvg (h ω) r z - sphereAvg (h ω) ρ w; P] ≤
          Real.log (ρ / r) + 2 * max 0 (Real.log (‖z - w‖ / ρ)) + s21VarK p) ∧
        (ρ ≤ r → Var[fun ω => sphereAvg (h ω) r z - sphereAvg (h ω) ρ w; P] ≤
          Real.log (r / ρ) + 2 * max 0 (Real.log (‖z - w‖ / r)) + s21VarK p) :=
  Classical.choose_spec (exists_variance_sphereAvg_sub_le.{0} (d := p.d)
    (le_trans (by norm_num) p.dimension))

/-- The explicit Gaussian constant `κV` of the chain unit ratios (exponent `pH`, `ℓ` colors). -/
def s21GaussKappa (p : Parameters) (pH : ℝ) (ℓ : ℕ) : ℝ :=
  (Real.log 2 + max ((pH * ℓ * 3) * (p.ξ.1 * Q p * Real.log 64 + Real.log 2) +
    max (Real.log 64 + s21VarK p) 0 * ((pH * ℓ * 3) * p.ξ.1) ^ 2 / 2) 0) / (pH * ℓ)

/-- The logarithm of a chain unit ratio. -/
theorem s21_log_chainRn (p : Parameters) {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R) (c : Space p.d)
    (k : ℕ) (h : Distribution p.d) :
    Real.log (s21ChainRn (s21Unit p) ρ R c k h) = p.ξ.1 * Q p * Real.log 64 +
      p.ξ.1 * (sphereAvg h (ρ * R / 128 * 64⁻¹ ^ k) c -
        sphereAvg h (ρ * R / 128 * 64⁻¹ ^ (k + 1)) c) := by
  set r₁ := ρ * R / 128 * 64⁻¹ ^ k with hr₁
  set r₂ := ρ * R / 128 * 64⁻¹ ^ (k + 1) with hr₂
  have h1 : 0 < r₁ := by positivity
  have h2 : 0 < r₂ := by positivity
  have h12 : r₁ = 64 * r₂ := by rw [hr₁, hr₂, pow_succ]; ring
  have hlog : Real.log r₁ = Real.log 64 + Real.log r₂ := by
    rw [h12, Real.log_mul (by norm_num) h2.ne']
  unfold s21ChainRn s21Unit
  rw [abs_of_pos h1, abs_of_pos h2, Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_exp, Real.log_exp, Real.log_rpow h1, Real.log_rpow h2, hlog]
  ring

/-- **The Gaussian clause of the chain drift inputs** for the actual unit. -/
theorem s21_chain_ratio_moment (p : Parameters) {pH : ℝ} {ℓ : ℕ} (hpH : 0 < pH) (hℓ : 0 < ℓ)
    {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R) (c : Space p.d) (k : ℕ) :
    ∫⁻ h, ENNReal.ofReal (Real.exp (pH * (ℓ : ℝ) * 3 *
        max (Real.log (s21ChainRn (s21Unit p) ρ R c k h) + Real.log 2) 0)) ∂normLGFLaw p.d ≤
      ENNReal.ofReal (Real.exp (pH * (ℓ : ℝ) * s21GaussKappa p pH ℓ)) := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, hnorm, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  set t := pH * (ℓ : ℝ) * 3 with ht
  have hℓ' : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
  have ht0 : 0 ≤ t := by positivity
  set m := p.ξ.1 * Q p * Real.log 64 + Real.log 2 with hm
  set V := max (Real.log 64 + s21VarK p) 0 with hV
  set r₁ := ρ * R / 128 * 64⁻¹ ^ k with hr₁
  set r₂ := ρ * R / 128 * 64⁻¹ ^ (k + 1) with hr₂
  have h1 : 0 < r₁ := by positivity
  have h2 : 0 < r₂ := by positivity
  have h12 : r₁ = 64 * r₂ := by rw [hr₁, hr₂, pow_succ]; ring
  set X : Distribution p.d → ℝ := fun h => sphereAvg h r₁ c - sphereAvg h r₂ c with hX
  obtain ⟨hgauss0, hmean0⟩ := hnorm.1.hasGaussianLaw_sphereAvg_sub hd2 h1 h2 c c
  have hgauss : HasGaussianLaw X (normLGFLaw p.d) := hgauss0
  have hmean : (normLGFLaw p.d)[X] = 0 := hmean0
  have hvar : Var[X; normLGFLaw p.d] ≤ V := by
    have := ((s21VarK_spec p) hnorm.1 h1 h2 c c).2 (by rw [h12]; linarith)
    have hlog : Real.log (r₁ / r₂) = Real.log 64 := by
      rw [h12, mul_div_assoc, div_self h2.ne', mul_one]
    rw [hlog, sub_self, norm_zero, zero_div, Real.log_zero, max_self, mul_zero, add_zero] at this
    exact this.trans (le_max_left _ _)
  have hmom := s21_gaussian_lintegral_exp hgauss hmean hvar (t * p.ξ.1)
  -- pointwise bound
  have hpt : ∀ h, ENNReal.ofReal (Real.exp (t *
      max (Real.log (s21ChainRn (s21Unit p) ρ R c k h) + Real.log 2) 0)) ≤
      1 + ENNReal.ofReal (Real.exp (t * m)) * ENNReal.ofReal (Real.exp (t * p.ξ.1 * X h)) := by
    intro h
    rw [s21_log_chainRn p hρ hR c k h, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    rcases le_total 0 (p.ξ.1 * Q p * Real.log 64 + p.ξ.1 * (sphereAvg h r₁ c - sphereAvg h r₂ c) +
      Real.log 2) with hy | hy
    · rw [max_eq_left hy]
      have : t * (p.ξ.1 * Q p * Real.log 64 + p.ξ.1 * (sphereAvg h r₁ c - sphereAvg h r₂ c) +
          Real.log 2) = t * m + t * p.ξ.1 * X h := by simp only [hm, hX]; ring
      rw [this]; linarith
    · rw [max_eq_right hy, mul_zero, Real.exp_zero]
      linarith [Real.exp_pos (t * m + t * p.ξ.1 * X h)]
  have hXm : Measurable X :=
    (measurable_sphereAvg_left r₁ c).sub (measurable_sphereAvg_left r₂ c)
  calc ∫⁻ h, ENNReal.ofReal (Real.exp (t *
        max (Real.log (s21ChainRn (s21Unit p) ρ R c k h) + Real.log 2) 0)) ∂normLGFLaw p.d
      ≤ ∫⁻ h, (1 + ENNReal.ofReal (Real.exp (t * m)) *
          ENNReal.ofReal (Real.exp (t * p.ξ.1 * X h))) ∂normLGFLaw p.d := lintegral_mono hpt
    _ = 1 + ENNReal.ofReal (Real.exp (t * m)) *
          ∫⁻ h, ENNReal.ofReal (Real.exp (t * p.ξ.1 * X h)) ∂normLGFLaw p.d := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, one_mul,
          lintegral_const_mul _ (by fun_prop)]
    _ ≤ 1 + ENNReal.ofReal (Real.exp (t * m)) *
          ENNReal.ofReal (Real.exp (V * (t * p.ξ.1) ^ 2 / 2)) := by
        gcongr
    _ = ENNReal.ofReal (1 + Real.exp (t * m + V * (t * p.ξ.1) ^ 2 / 2)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
          ENNReal.ofReal_add zero_le_one (Real.exp_pos _).le, ENNReal.ofReal_one]
    _ ≤ ENNReal.ofReal (Real.exp (pH * (ℓ : ℝ) * s21GaussKappa p pH ℓ)) := by
        apply ENNReal.ofReal_le_ofReal
        have hK : pH * (ℓ : ℝ) * s21GaussKappa p pH ℓ =
            Real.log 2 + max (t * m + V * (t * p.ξ.1) ^ 2 / 2) 0 := by
          unfold s21GaussKappa
          rw [mul_div_cancel₀ _ (by positivity)]
        rw [hK, Real.exp_add (Real.log 2), Real.exp_log (by norm_num)]
        have e1 : Real.exp (t * m + V * (t * p.ξ.1) ^ 2 / 2) ≤
            Real.exp (max (t * m + V * (t * p.ξ.1) ^ 2 / 2) 0) := Real.exp_le_exp.mpr (le_max_left _ _)
        have e2 : 1 ≤ Real.exp (max (t * m + V * (t * p.ξ.1) ^ 2 / 2) 0) :=
          Real.one_le_exp (le_max_right _ _)
        linarith

/-- The chain unit ratios are measurable. -/
theorem s21_chainRn_measurable (p : Parameters) (ρ R : ℝ) (c : Space p.d) (k : ℕ) :
    Measurable (s21ChainRn (s21Unit p) ρ R c k) := by
  unfold s21ChainRn s21Unit
  have hm : ∀ r : ℝ, Measurable fun h : Distribution p.d => sphereAvg h r c :=
    fun r => measurable_sphereAvg_left r c
  fun_prop

/-- **The drift inputs not supplied by the Gaussian computation** (Lemma 13.14's
inputs for the canonical connector cores at one chain): local σ-algebras with the
colored block inequality, measurability of the envelopes and normalized cores,
locality of the normalized cores and of the unit ratios, and the uniform core
moment of order `3pℓ + 1`. -/
def S21ChainDriftCoreInputs (p : Parameters) (E : Rule p) (C α ε δ₀ ρ : ℝ) (ℓ : ℕ) (pH : ℝ)
    (M : ℝ≥0∞) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ c : Space p.d,
    ∃ (localSigma : ℕ → MeasurableSpace (Distribution p.d)) (color : ℕ → Fin ℓ),
      (∀ i, localSigma i ≤ (inferInstance : MeasurableSpace (Distribution p.d))) ∧
      (∀ (I : Finset ℕ) (cl : Fin ℓ) (F : ℕ → Distribution p.d → ℝ≥0∞),
        (∀ i ∈ I.filter (fun i => color i = cl), Measurable[localSigma i] (F i)) →
        (∫⁻ ω, ∏ i ∈ I.filter (fun i => color i = cl), F i ω ∂normLGFLaw p.d) ≤
          ∏ i ∈ I.filter (fun i => color i = cl), (∫⁻ ω, (F i ω) ^ pH ∂normLGFLaw p.d) ^ (1 / pH)) ∧
      (∀ k, Measurable fun ω => s21ChainEnvAt (fun g => (E g).toExtMetric) (s21Unit p)
        C α ε ρ R δ₀ c ω k) ∧
      (∀ k, Measurable (s21ChainYn (fun g => (E g).toExtMetric) (s21Unit p) C ε ρ R δ₀ c k)) ∧
      (∀ k, Measurable[localSigma k]
        (s21ChainYn (fun g => (E g).toExtMetric) (s21Unit p) C ε ρ R δ₀ c k)) ∧
      (∀ k, Measurable[localSigma k]
        fun ω => Real.log (s21ChainRn (s21Unit p) ρ R c k ω) + Real.log 2) ∧
      (∀ k, ∫⁻ ω, (ENNReal.ofReal |s21ChainYn (fun g => (E g).toExtMetric) (s21Unit p)
        C ε ρ R δ₀ c k ω|) ^ (pH * (ℓ : ℝ) * 3 + 1) ∂normLGFLaw p.d ≤ M)

/-- **The full drift inputs from the core inputs**, the Gaussian clause and the
measurability of the unit ratios being proved, with `κV = s21GaussKappa p pH ℓ`. -/
theorem s21_chainDriftInputs_of_core (p : Parameters) (E : Rule p) {C α ε δ₀ ρ pH : ℝ}
    {ℓ : ℕ} {M : ℝ≥0∞} (hρ : 0 < ρ) (hpH : 0 < pH) (hℓ : 0 < ℓ)
    (h : S21ChainDriftCoreInputs p E C α ε δ₀ ρ ℓ pH M) :
    S21ChainDriftInputs (normLGFLaw p.d) (fun g => (E g).toExtMetric) (s21Unit p) C α ε δ₀ ρ ℓ pH
      (s21GaussKappa p pH ℓ) M := by
  intro R hR c
  obtain ⟨localSigma, color, hS, hblock, hmA, hmY, hlY, hlV, hmom⟩ := h R hR c
  exact ⟨localSigma, color, hS, hblock, hmA, hmY, fun k => s21_chainRn_measurable p ρ R c k,
    hlY, hlV, hmom, fun k => s21_chain_ratio_moment p hpH hℓ hρ hR c k⟩

end PositiveQMetric

#print axioms PositiveQMetric.s21_gaussian_lintegral_exp
#print axioms PositiveQMetric.s21_log_chainRn
#print axioms PositiveQMetric.s21_chain_ratio_moment
#print axioms PositiveQMetric.s21_chainRn_measurable
#print axioms PositiveQMetric.s21_chainDriftInputs_of_core
