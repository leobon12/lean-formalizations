import GaussianLQG.Probability.Gaussian
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# G (5.4): the Gaussian maximum estimate in `Lq` (packet PG-GM of PLAN-G)

G (5.4): for centered Gaussian variables `X₁, …, X_N` (no independence) with variances at most `σ²`, and `q ≥ 1`,
`‖max_j |X_j|‖_{Lq} ≤ C σ √(q + log (2N))`.  Here `C = 2`.

Route (shorter than G's "integrate the union bound"): the Chernoff-type pointwise bound
`x^p ≤ (p/t)^p e^{-p} e^{t x}` (`x ≥ 0`) and the Gaussian moment generating function give
`E|X|^p ≤ 2 (σ √p)^p e^{-p/2}` for every `p > 0`; summing over `j` (`max ≤ Σ` in the `p`-th power) gives
`‖max_j |X_j|‖_p ≤ (2N)^{1/p} e^{-1/2} σ √p ≤ e^{1/2} σ √p` once `p ≥ log (2N)`; for general `q ≥ 1` apply this at
`p = max q (log (2N))` and use monotonicity of `Lp` norms on a probability space.

Main results (namespace `SmallParameterAllDim.G`):
* `eLpNorm_iSup_abs_gaussian_le_card`: any finite index type, the variables given by
  `HasLaw (X i) (gaussianReal 0 (v i)) P`, `(v i : ℝ) ≤ σ²`, `0 ≤ σ`;
* `eLpNorm_iSup_abs_gaussian_le`: the planned `Fin N` statement (G (5.4));
* `eLpNorm_iSup_abs_gaussian_le_of_hasGaussianLaw`: the same for `HasGaussianLaw` variables with mean `0` and
  `Var ≤ σ²`;
* auxiliary: `rpow_le_mul_exp`, `lintegral_abs_rpow_le_of_hasLaw_gaussianReal`, `lintegral_iSup_abs_rpow_le`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace SmallParameterAllDim.G

/-- Chernoff-type pointwise bound: for `x ≥ 0`, `t > 0`, `p > 0`, `x^p ≤ (p/t)^p e^{-p} e^{t x}`. -/
theorem rpow_le_mul_exp {x t p : ℝ} (hx : 0 ≤ x) (ht : 0 < t) (hp : 0 < p) :
    x ^ p ≤ (p / t) ^ p * Real.exp (-p) * Real.exp (t * x) := by
  set y := t * x / p with hy_def
  have hy : 0 ≤ y := by positivity
  have h1 : y ≤ Real.exp (y - 1) := by linarith [Real.add_one_le_exp (y - 1)]
  have h2 : y ^ p ≤ Real.exp (p * (y - 1)) := by
    calc y ^ p ≤ Real.exp (y - 1) ^ p := Real.rpow_le_rpow hy h1 hp.le
      _ = Real.exp (p * (y - 1)) := by rw [← Real.exp_mul, mul_comm]
  have hx' : x = (p / t) * y := by
    rw [hy_def]; field_simp
  have he : Real.exp (p * (y - 1)) = Real.exp (-p) * Real.exp (t * x) := by
    rw [← Real.exp_add, hy_def]; congr 1; field_simp; ring
  calc x ^ p = (p / t) ^ p * y ^ p := by
        rw [hx', Real.mul_rpow (by positivity) hy]
    _ ≤ (p / t) ^ p * Real.exp (p * (y - 1)) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (p / t) ^ p * Real.exp (-p) * Real.exp (t * x) := by rw [he]; ring

section OneDim

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ℝ} {v : ℝ≥0}

/-- **Absolute moments of a centered Gaussian**: if `X ∼ N(0, v)` with `v ≤ σ²`, `σ > 0`, then for every `p > 0`,
`E|X|^p ≤ 2 (σ √p)^p e^{-p/2}`. -/
theorem lintegral_abs_rpow_le_of_hasLaw_gaussianReal (hX : HasLaw X (gaussianReal 0 v) P) {σ p : ℝ}
    (hσ : 0 < σ) (hv : (v : ℝ) ≤ σ ^ 2) (hp : 0 < p) :
    ∫⁻ ω, ENNReal.ofReal (|X ω| ^ p) ∂P ≤
      ENNReal.ofReal (2 * (σ * Real.sqrt p) ^ p * Real.exp (-(p / 2))) := by
  have := hX.isProbabilityMeasure
  set t : ℝ := Real.sqrt p / σ with ht_def
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.2 hp
  have ht : 0 < t := div_pos hsp hσ
  set K : ℝ := (p / t) ^ p * Real.exp (-p) with hK_def
  have hK : 0 ≤ K := by positivity
  -- pointwise bound
  have hpt : ∀ ω, |X ω| ^ p ≤ K * (Real.exp (t * X ω) + Real.exp ((-t) * X ω)) := by
    intro ω
    refine (rpow_le_mul_exp (abs_nonneg (X ω)) ht hp).trans (mul_le_mul_of_nonneg_left ?_ hK)
    rcases abs_cases (X ω) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; linarith [Real.exp_pos ((-t) * X ω)]
    · rw [h, neg_mul_comm]; linarith [Real.exp_pos (t * X ω)]
  have hint : Integrable (fun ω => K * (Real.exp (t * X ω) + Real.exp ((-t) * X ω))) P :=
    ((GaussianLQG.integrable_exp_mul_of_hasLaw_gaussianReal hX t).add
      (GaussianLQG.integrable_exp_mul_of_hasLaw_gaussianReal hX (-t))).const_mul K
  have hval : ∫ ω, K * (Real.exp (t * X ω) + Real.exp ((-t) * X ω)) ∂P =
      K * (2 * Real.exp ((v : ℝ) * t ^ 2 / 2)) := by
    rw [integral_const_mul, integral_add (GaussianLQG.integrable_exp_mul_of_hasLaw_gaussianReal hX t)
      (GaussianLQG.integrable_exp_mul_of_hasLaw_gaussianReal hX (-t)),
      GaussianLQG.integral_exp_mul_of_hasLaw_gaussianReal hX,
      GaussianLQG.integral_exp_mul_of_hasLaw_gaussianReal hX, neg_sq]
    ring
  calc ∫⁻ ω, ENNReal.ofReal (|X ω| ^ p) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (K * (Real.exp (t * X ω) + Real.exp ((-t) * X ω))) ∂P :=
        lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (hpt ω)
    _ = ENNReal.ofReal (K * (2 * Real.exp ((v : ℝ) * t ^ 2 / 2))) := by
        rw [← hval, ofReal_integral_eq_lintegral_ofReal hint
          (Filter.Eventually.of_forall fun ω => by positivity)]
    _ ≤ ENNReal.ofReal (2 * (σ * Real.sqrt p) ^ p * Real.exp (-(p / 2))) := by
        apply ENNReal.ofReal_le_ofReal
        have hpt' : p / t = σ * Real.sqrt p := by
          rw [ht_def, div_div_eq_mul_div, mul_comm p σ, mul_div_assoc, Real.div_sqrt]
        have hst : σ ^ 2 * t ^ 2 = p := by
          rw [ht_def, div_pow, Real.sq_sqrt hp.le]; field_simp
        have hexp : Real.exp ((v : ℝ) * t ^ 2 / 2) ≤ Real.exp (p / 2) := by
          apply Real.exp_le_exp.2
          have : (v : ℝ) * t ^ 2 ≤ σ ^ 2 * t ^ 2 := mul_le_mul_of_nonneg_right hv (by positivity)
          linarith
        calc K * (2 * Real.exp ((v : ℝ) * t ^ 2 / 2)) ≤ K * (2 * Real.exp (p / 2)) := by gcongr
          _ = 2 * (σ * Real.sqrt p) ^ p * Real.exp (-(p / 2)) := by
            rw [hK_def, hpt']
            have : Real.exp (-p) * Real.exp (p / 2) = Real.exp (-(p / 2)) := by
              rw [← Real.exp_add]; ring_nf
            calc (σ * Real.sqrt p) ^ p * Real.exp (-p) * (2 * Real.exp (p / 2))
                = 2 * (σ * Real.sqrt p) ^ p * (Real.exp (-p) * Real.exp (p / 2)) := by ring
              _ = _ := by rw [this]

end OneDim

section Max

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
variable {ι : Type*} [Fintype ι] {Z : ι → Ω → ℝ} {v : ι → ℝ≥0}

/-- `p`-th moment of the maximum: `E (max_i |Z_i|)^p ≤ 2 N (σ √p)^p e^{-p/2}`, `N = card ι`. -/
theorem lintegral_iSup_abs_rpow_le (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 (v i)) P) {σ p : ℝ}
    (hσ : 0 < σ) (hv : ∀ i, (v i : ℝ) ≤ σ ^ 2) (hp : 0 < p) :
    ∫⁻ ω, ENNReal.ofReal ((⨆ i, |Z i ω|) ^ p) ∂P ≤
      ENNReal.ofReal (2 * Fintype.card ι * (σ * Real.sqrt p) ^ p * Real.exp (-(p / 2))) := by
  set K : ℝ := 2 * (σ * Real.sqrt p) ^ p * Real.exp (-(p / 2)) with hK_def
  have hK : 0 ≤ K := by positivity
  have hpt : ∀ ω, ENNReal.ofReal ((⨆ i, |Z i ω|) ^ p) ≤
      ∑ i, ENNReal.ofReal (|Z i ω| ^ p) := by
    intro ω
    rcases isEmpty_or_nonempty ι with hι | hι
    · simp [Real.zero_rpow hp.ne']
    · obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun i => |Z i ω|)
      rw [← hj]
      exact Finset.single_le_sum (f := fun i => ENNReal.ofReal (|Z i ω| ^ p))
        (fun _ _ => bot_le) (Finset.mem_univ j)
  calc ∫⁻ ω, ENNReal.ofReal ((⨆ i, |Z i ω|) ^ p) ∂P
      ≤ ∫⁻ ω, ∑ i, ENNReal.ofReal (|Z i ω| ^ p) ∂P := lintegral_mono hpt
    _ = ∑ i, ∫⁻ ω, ENNReal.ofReal (|Z i ω| ^ p) ∂P :=
        lintegral_finsetSum' _ fun i _ =>
          ((continuous_abs.measurable.comp_aemeasurable (hZ i).aemeasurable).pow_const p).ennreal_ofReal
    _ ≤ ∑ _i : ι, ENNReal.ofReal K :=
        Finset.sum_le_sum fun i _ =>
          lintegral_abs_rpow_le_of_hasLaw_gaussianReal (hZ i) hσ (hv i) hp
    _ = ENNReal.ofReal (2 * Fintype.card ι * (σ * Real.sqrt p) ^ p * Real.exp (-(p / 2))) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hK_def]
        congr 1; ring

/-- `‖max_i |Z_i|‖_p ≤ 2 σ √p` once `p ≥ 1` and `p ≥ log (2N)`. -/
theorem eLpNorm_iSup_abs_le_of_log_le (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 (v i)) P) {σ p : ℝ}
    (hσ : 0 < σ) (hv : ∀ i, (v i : ℝ) ≤ σ ^ 2) (hp : 1 ≤ p)
    (hlog : Real.log (2 * Fintype.card ι) ≤ p) :
    eLpNorm (fun ω => ⨆ i, |Z i ω|) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (2 * σ * Real.sqrt p) := by
  have hp0 : 0 < p := by linarith
  have hpR : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top, hpR]
  have hen : ∀ ω, ‖⨆ i, |Z i ω|‖ₑ ^ p = ENNReal.ofReal ((⨆ i, |Z i ω|) ^ p) := by
    intro ω
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (GaussianLQG.iSup_abs_nonneg ω),
      ENNReal.ofReal_rpow_of_nonneg (GaussianLQG.iSup_abs_nonneg ω) hp0.le]
  simp_rw [hen]
  set A : ℝ := 2 * Fintype.card ι with hA_def
  have hA : 0 ≤ A := by positivity
  set B : ℝ := σ * Real.sqrt p with hB_def
  have hB : 0 ≤ B := by positivity
  have hp1 : 0 < 1 / p := by positivity
  refine (ENNReal.rpow_le_rpow (lintegral_iSup_abs_rpow_le hZ hσ hv hp0) hp1.le).trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp1.le]
  apply ENNReal.ofReal_le_ofReal
  have hsplit : (2 * Fintype.card ι * B ^ p * Real.exp (-(p / 2))) ^ (1 / p) =
      A ^ (1 / p) * B * Real.exp (-(1 / 2)) := by
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hA (by positivity),
      ← Real.exp_mul, one_div, Real.rpow_rpow_inv hB hp0.ne']
    congr 2; field_simp
  rw [hsplit]
  have hAe : A ^ (1 / p) ≤ Real.exp 1 := by
    rcases hA.eq_or_lt with h0 | h0
    · rw [← h0, Real.zero_rpow hp1.ne']; positivity
    · rw [Real.rpow_def_of_pos h0]
      apply Real.exp_le_exp.2
      rw [← div_eq_mul_one_div, div_le_one hp0]
      exact hlog
  have he : Real.exp 1 * Real.exp (-(1 / 2)) ≤ 2 := by
    rw [← Real.exp_add]
    have h1 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    have h2 := Real.exp_one_lt_d9
    have h3 := Real.exp_pos (1 / 2)
    norm_num
    nlinarith
  calc A ^ (1 / p) * B * Real.exp (-(1 / 2)) ≤ Real.exp 1 * B * Real.exp (-(1 / 2)) := by gcongr
    _ = (Real.exp 1 * Real.exp (-(1 / 2))) * B := by ring
    _ ≤ 2 * B := mul_le_mul_of_nonneg_right he hB
    _ = 2 * σ * Real.sqrt p := by rw [hB_def]; ring

/-- **G (5.4), any finite index type**: for centered Gaussians `Z i ∼ N(0, v i)` (no independence) with
`v i ≤ σ²`, `σ ≥ 0`, and every `q ≥ 1`, `‖max_i |Z_i|‖_{Lq} ≤ 2 σ √(q + log (2N))`, `N = card ι`. -/
theorem eLpNorm_iSup_abs_gaussian_le_card (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 (v i)) P) {σ : ℝ}
    (hσ : 0 ≤ σ) (hv : ∀ i, (v i : ℝ) ≤ σ ^ 2) {q : ℝ} (hq : 1 ≤ q) :
    eLpNorm (fun ω => ⨆ i, |Z i ω|) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal (2 * σ * Real.sqrt (q + Real.log (2 * Fintype.card ι))) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  have i₀ : ι := hι.some
  have := (hZ i₀).isProbabilityMeasure
  have hlog0 : 0 ≤ Real.log (2 * Fintype.card ι) := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
    linarith
  set S : ℝ := q + Real.log (2 * Fintype.card ι) with hS_def
  set p : ℝ := max q (Real.log (2 * Fintype.card ι)) with hp_def
  have hp1 : 1 ≤ p := hq.trans (le_max_left _ _)
  have hpS : p ≤ S := max_le (by linarith) (by linarith)
  -- the bound for every positive `σ' ≥ σ`
  have key : ∀ σ' : ℝ, 0 < σ' → σ ≤ σ' →
      eLpNorm (fun ω => ⨆ i, |Z i ω|) (ENNReal.ofReal q) P ≤ ENNReal.ofReal (2 * σ' * Real.sqrt S) := by
    intro σ' hσ' hσσ'
    have hv' : ∀ i, (v i : ℝ) ≤ σ' ^ 2 := fun i => (hv i).trans (pow_le_pow_left₀ hσ hσσ' 2)
    calc eLpNorm (fun ω => ⨆ i, |Z i ω|) (ENNReal.ofReal q) P
        ≤ eLpNorm (fun ω => ⨆ i, |Z i ω|) (ENNReal.ofReal p) P :=
          eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal (le_max_left _ _))
            (GaussianLQG.aemeasurable_iSup_abs hZ).aestronglyMeasurable
      _ ≤ ENNReal.ofReal (2 * σ' * Real.sqrt p) :=
          eLpNorm_iSup_abs_le_of_log_le hZ hσ' hv' hp1 (le_max_right _ _)
      _ ≤ ENNReal.ofReal (2 * σ' * Real.sqrt S) := by
          apply ENNReal.ofReal_le_ofReal
          gcongr
  rcases hσ.lt_or_eq with hσ' | hσ'
  · exact key σ hσ' le_rfl
  · -- `σ = 0`: let `σ' ↓ 0`
    subst hσ'
    simp only [mul_zero, zero_mul, ENNReal.ofReal_zero, nonpos_iff_eq_zero]
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
    have hS0 : 0 ≤ Real.sqrt S := Real.sqrt_nonneg _
    set σ' : ℝ := (ε : ℝ) / (2 * (Real.sqrt S + 1)) with hσ'_def
    have hσ'0 : 0 < σ' := by positivity
    refine (key σ' hσ'0 hσ'0.le).trans ?_
    rw [zero_add, ← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    rw [hσ'_def]
    have hε' : (0 : ℝ) < ε := hε
    rw [show 2 * ((ε : ℝ) / (2 * (Real.sqrt S + 1))) * Real.sqrt S =
      (ε : ℝ) * (Real.sqrt S / (Real.sqrt S + 1)) by field_simp]
    have : Real.sqrt S / (Real.sqrt S + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    nlinarith

/-- **G (5.4)** (packet PG-GM): for centered Gaussians `X : Fin N → Ω → ℝ`, `X j ∼ N(0, v j)` (no independence
assumed), variances at most `σ²`, and `q ≥ 1`:
`‖max_j |X_j|‖_{Lq(P)} ≤ C σ √(q + log (2N))` with `C = 2`. -/
theorem eLpNorm_iSup_abs_gaussian_le {N : ℕ} {X : Fin N → Ω → ℝ} {v : Fin N → ℝ≥0}
    (hX : ∀ j, HasLaw (X j) (gaussianReal 0 (v j)) P) {σ : ℝ} (hσ : 0 ≤ σ)
    (hv : ∀ j, (v j : ℝ) ≤ σ ^ 2) {q : ℝ} (hq : 1 ≤ q) :
    eLpNorm (fun ω => ⨆ j, |X j ω|) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal (2 * σ * Real.sqrt (q + Real.log (2 * N))) := by
  simpa using eLpNorm_iSup_abs_gaussian_le_card hX hσ hv hq

/-- **G (5.4), existential-constant form** (as written in PLAN-G): there is a universal `C` with
`‖max_j |X_j|‖_{Lq} ≤ C σ √(q + log (2N))` for all centered Gaussian families. -/
theorem exists_eLpNorm_iSup_abs_gaussian_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} {_ : MeasurableSpace Ω} {P : Measure Ω} {N : ℕ}
      {X : Fin N → Ω → ℝ} {v : Fin N → ℝ≥0}, (∀ j, HasLaw (X j) (gaussianReal 0 (v j)) P) →
      ∀ {σ : ℝ}, 0 ≤ σ → (∀ j, (v j : ℝ) ≤ σ ^ 2) → ∀ {q : ℝ}, 1 ≤ q →
        eLpNorm (fun ω => ⨆ j, |X j ω|) (ENNReal.ofReal q) P ≤
          ENNReal.ofReal (C * σ * Real.sqrt (q + Real.log (2 * N))) :=
  ⟨2, two_pos, fun hX _ hσ hv _ hq => eLpNorm_iSup_abs_gaussian_le hX hσ hv hq⟩

/-- **G (5.4) for `HasGaussianLaw` variables**: centered (`E X_j = 0`) real Gaussian variables with `Var X_j ≤ σ²`. -/
theorem eLpNorm_iSup_abs_gaussian_le_of_hasGaussianLaw {N : ℕ} {X : Fin N → Ω → ℝ}
    (hX : ∀ j, HasGaussianLaw (X j) P) (h0 : ∀ j, ∫ ω, X j ω ∂P = 0) {σ : ℝ} (hσ : 0 ≤ σ)
    (hv : ∀ j, Var[X j; P] ≤ σ ^ 2) {q : ℝ} (hq : 1 ≤ q) :
    eLpNorm (fun ω => ⨆ j, |X j ω|) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal (2 * σ * Real.sqrt (q + Real.log (2 * N))) := by
  refine eLpNorm_iSup_abs_gaussian_le (v := fun j => (Var[X j; P]).toNNReal)
    (fun j => GaussianLQG.hasLaw_of_hasGaussianLaw (hX j) (h0 j)) hσ (fun j => ?_) hq
  rw [Real.coe_toNNReal _ (variance_nonneg _ _)]
  exact hv j

end Max

end SmallParameterAllDim.G

#print axioms SmallParameterAllDim.G.rpow_le_mul_exp
#print axioms SmallParameterAllDim.G.lintegral_abs_rpow_le_of_hasLaw_gaussianReal
#print axioms SmallParameterAllDim.G.lintegral_iSup_abs_rpow_le
#print axioms SmallParameterAllDim.G.eLpNorm_iSup_abs_le_of_log_le
#print axioms SmallParameterAllDim.G.eLpNorm_iSup_abs_gaussian_le_card
#print axioms SmallParameterAllDim.G.eLpNorm_iSup_abs_gaussian_le
#print axioms SmallParameterAllDim.G.exists_eLpNorm_iSup_abs_gaussian_le
#print axioms SmallParameterAllDim.G.eLpNorm_iSup_abs_gaussian_le_of_hasGaussianLaw
