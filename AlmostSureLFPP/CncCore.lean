import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Variance

/-!
# Step J10, the core: `∫ e^{ψV} dμ` for a centred Gaussian field on a measurable space

`V : Ω → α → ℝ` jointly measurable, centred Gaussian (every value and every sum of two values), variances `≤ σ²`, covariance of `V x`, `V y` at most `γ` in absolute value for `y ∉ near x`;
`μ` of mass `≤ 1`, `μ (near x) ≤ m`. Then with `M = e^{ψ²σ²/2}`:
`mean_le`: `E ∫ e^{ψV} dμ ≤ M`; `second_le`: `E (∫ e^{ψV} dμ)² ≤ (E ∫ e^{ψV} dμ)² + M² e^{ψ²σ²}(1+ψ²)(γ+m)`; `core`: `∫ e^{ψV} dμ ≤ 2M` off probability `e^{ψ²σ²}(1+ψ²)(γ+m)`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Cnc

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {P : Measure Ω} {μ : Measure α}

/-- `E e^{tY} = e^{t² E Y²/2}` for a centred Gaussian `Y` -/
theorem lintegral_exp_gauss [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : HasGaussianLaw Y P) (h0 : ∫ ω, Y ω ∂P = 0) (t : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (t * Y ω)) ∂P = ENNReal.ofReal (Real.exp (t ^ 2 * (∫ ω, Y ω ^ 2 ∂P) / 2)) := by
  have hlaw : HasLaw Y (gaussianReal 0 Var[Y; P].toNNReal) P := ⟨hY.aemeasurable, by rw [hY.map_eq_gaussianReal, h0]⟩
  have hmgf := mgf_gaussianReal hlaw t
  have hv : ((Var[Y; P].toNNReal : NNReal) : ℝ) = ∫ ω, Y ω ^ 2 ∂P := by
    rw [Real.coe_toNNReal _ (variance_nonneg _ _), variance_of_integral_eq_zero hY.aemeasurable h0]
  rw [hv, zero_mul, zero_add] at hmgf
  have hi : Integrable (fun ω => Real.exp (t * Y ω)) P := by
    rw [← mgf_pos_iff, hmgf]; exact Real.exp_pos _
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun ω => (Real.exp_pos _).le), mul_comm (t ^ 2), ← hmgf]
  rfl

/-- **Chebyshev** with the first two moments of a random variable with values in `[0,∞]`. -/
theorem cheb [IsProbabilityMeasure P] {Z : Ω → ℝ≥0∞} (hZ : Measurable Z) {M D : ℝ} (hM : 0 < M) (hD : 0 ≤ D)
    (h1 : ∫⁻ ω, Z ω ∂P ≤ ENNReal.ofReal M) (h2 : ∫⁻ ω, Z ω ^ 2 ∂P ≤ (∫⁻ ω, Z ω ∂P) ^ 2 + ENNReal.ofReal (M ^ 2 * D)) :
    P {ω | ENNReal.ofReal (2 * M) < Z ω} ≤ ENNReal.ofReal D := by
  have ha : ∫⁻ ω, Z ω ∂P ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1
  have hfin : ∀ᵐ ω ∂P, Z ω ≠ ∞ := (ae_lt_top hZ ha).mono fun _ h => h.ne
  have h2' : ∫⁻ ω, Z ω ^ 2 ∂P ≠ ∞ := ne_top_of_le_ne_top (by finiteness) h2
  have e1 : ∫ ω, (Z ω).toReal ∂P = (∫⁻ ω, Z ω ∂P).toReal := integral_toReal hZ.aemeasurable (ae_lt_top hZ ha)
  have e2 : ∫ ω, (Z ω).toReal ^ 2 ∂P = (∫⁻ ω, Z ω ^ 2 ∂P).toReal := by
    rw [← integral_toReal (hZ.pow_const 2).aemeasurable (ae_lt_top (hZ.pow_const 2) h2')]
    simp only [ENNReal.toReal_pow]
  have hL : MemLp (fun ω => (Z ω).toReal) 2 P := by
    rw [memLp_two_iff_integrable_sq hZ.ennreal_toReal.aestronglyMeasurable]
    simpa only [ENNReal.toReal_pow] using integrable_toReal_of_lintegral_ne_top (hZ.pow_const 2).aemeasurable h2'
  have hvar : Var[fun ω => (Z ω).toReal; P] ≤ M ^ 2 * D := by
    have h3 := ENNReal.toReal_mono (by finiteness) h2
    rw [ENNReal.toReal_add (by finiteness) ENNReal.ofReal_ne_top, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)] at h3
    rw [variance_eq_sub hL]
    simp only [Pi.pow_apply]
    rw [e1, e2]; linarith
  have hm : (∫⁻ ω, Z ω ∂P).toReal ≤ M := ENNReal.toReal_le_of_le_ofReal hM.le h1
  calc P {ω | ENNReal.ofReal (2 * M) < Z ω} ≤ P {ω | M ≤ |(Z ω).toReal - ∫ ω, (Z ω).toReal ∂P|} := by
        refine measure_mono_ae (hfin.mono fun ω hω h => ?_)
        have h4 : 2 * M < (Z ω).toReal := (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hω).1 h
        change M ≤ |(Z ω).toReal - ∫ ω, (Z ω).toReal ∂P|
        rw [e1]; exact le_trans (by linarith) (le_abs_self _)
    _ ≤ ENNReal.ofReal (Var[fun ω => (Z ω).toReal; P] / M ^ 2) := meas_ge_le_variance_div_sq hL hM
    _ ≤ ENNReal.ofReal D := ENNReal.ofReal_le_ofReal ((div_le_iff₀ (by positivity)).2 (by linarith))

/-- `e^t ≤ 1 + δ e^s` for `t ≤ δ`, `t ≤ s`, `0 ≤ δ` -/
theorem exp_le_one_add {t δ s : ℝ} (h1 : t ≤ δ) (h2 : t ≤ s) (h0 : 0 ≤ δ) : Real.exp t ≤ 1 + δ * Real.exp s := by
  have h3 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  have h4 : Real.exp t * (1 - t) ≤ 1 := by
    calc _ ≤ Real.exp t * Real.exp (-t) := by gcongr
      _ = 1 := by rw [← Real.exp_add]; simp
  have h5 : t * Real.exp t ≤ δ * Real.exp s := by gcongr
  linarith

/-- the hypotheses on the field and the measure -/
structure Hyp (P : Measure Ω) (μ : Measure α) (V : Ω → α → ℝ) (near : α → Set α) (σ γ m : ℝ) : Prop where
  meas : Measurable (Function.uncurry V)
  gauss : ∀ x, HasGaussianLaw (fun ω => V ω x) P
  gauss_add : ∀ x y, HasGaussianLaw (fun ω => V ω x + V ω y) P
  centered : ∀ x, ∫ ω, V ω x ∂P = 0
  var_le : ∀ x, ∫ ω, V ω x ^ 2 ∂P ≤ σ ^ 2
  near_meas : ∀ x, MeasurableSet (near x)
  cov_le : ∀ x y, y ∉ near x → |∫ ω, V ω x * V ω y ∂P| ≤ γ
  mass : μ univ ≤ 1
  near_le : ∀ x, μ (near x) ≤ ENNReal.ofReal m

variable {V : Ω → α → ℝ} {near : α → Set α} {σ γ m : ℝ}

/-- `∫ e^{ψV} dμ` -/
def eMass (ψ : ℝ) (V : Ω → α → ℝ) (μ : Measure α) (ω : Ω) : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (Real.exp (ψ * V ω x)) ∂μ

theorem Hyp.fin (h : Hyp P μ V near σ γ m) : IsFiniteMeasure μ := ⟨h.mass.trans_lt ENNReal.one_lt_top⟩

theorem Hyp.meas_exp (h : Hyp P μ V near σ γ m) (ψ : ℝ) : Measurable fun p : Ω × α => ENNReal.ofReal (Real.exp (ψ * V p.1 p.2)) :=
  (Real.measurable_exp.comp (h.meas.const_mul ψ)).ennreal_ofReal

theorem Hyp.meas_eMass (h : Hyp P μ V near σ γ m) (ψ : ℝ) : Measurable (eMass ψ V μ) :=
  have := h.fin
  (h.meas_exp ψ).lintegral_prod_right'

/-- `E ∫ e^{ψV} dμ = ∫ e^{ψ² Var V(x)/2} μ(dx)` -/
theorem mean_eq [IsProbabilityMeasure P] (h : Hyp P μ V near σ γ m) (ψ : ℝ) :
    ∫⁻ ω, eMass ψ V μ ω ∂P = ∫⁻ x, ENNReal.ofReal (Real.exp (ψ ^ 2 * (∫ ω, V ω x ^ 2 ∂P) / 2)) ∂μ := by
  have := h.fin
  unfold eMass
  rw [lintegral_lintegral_swap (h.meas_exp ψ).aemeasurable]
  exact lintegral_congr fun x => lintegral_exp_gauss (h.gauss x) (h.centered x) ψ

/-- **The mean**: `E ∫ e^{ψV} dμ ≤ e^{ψ²σ²/2}`. -/
theorem mean_le [IsProbabilityMeasure P] (h : Hyp P μ V near σ γ m) (ψ : ℝ) : ∫⁻ ω, eMass ψ V μ ω ∂P ≤ ENNReal.ofReal (Real.exp (ψ ^ 2 * σ ^ 2 / 2)) := by
  rw [mean_eq h]
  calc _ ≤ ∫⁻ _, ENNReal.ofReal (Real.exp (ψ ^ 2 * σ ^ 2 / 2)) ∂μ := lintegral_mono fun x => by have := h.var_le x; dsimp only; gcongr
    _ = ENNReal.ofReal (Real.exp (ψ ^ 2 * σ ^ 2 / 2)) * μ univ := lintegral_const _
    _ ≤ _ := mul_le_of_le_one_right' h.mass

/-- the mixed moment of two values -/
theorem pair_le [IsProbabilityMeasure P] (h : Hyp P μ V near σ γ m) (hγ : 0 ≤ γ) (ψ : ℝ) (x y : α) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (ψ * V ω x)) * ENNReal.ofReal (Real.exp (ψ * V ω y)) ∂P ≤
      ENNReal.ofReal (Real.exp (ψ ^ 2 * (∫ ω, V ω x ^ 2 ∂P) / 2)) * ENNReal.ofReal (Real.exp (ψ ^ 2 * (∫ ω, V ω y ^ 2 ∂P) / 2)) +
        ENNReal.ofReal (Real.exp (ψ ^ 2 * σ ^ 2)) * (ENNReal.ofReal (Real.exp (ψ ^ 2 * σ ^ 2)) * (ENNReal.ofReal (ψ ^ 2 * γ) + (near x).indicator 1 y)) := by
  set a := ∫ ω, V ω x ^ 2 ∂P
  set b := ∫ ω, V ω y ^ 2 ∂P
  set c := ∫ ω, V ω x * V ω y ∂P
  have hx := (h.gauss x).memLp_two
  have hy := (h.gauss y).memLp_two
  have ix := hx.integrable_sq
  have iy := hy.integrable_sq
  have ixy : Integrable (fun ω => V ω x * V ω y) P := hx.integrable_mul hy
  have ha : a ≤ σ ^ 2 := h.var_le x
  have hb : b ≤ σ ^ 2 := h.var_le y
  have hs : ∫ ω, (V ω x + V ω y) ^ 2 ∂P = a + 2 * c + b := by
    have e : ∀ ω, (V ω x + V ω y) ^ 2 = V ω x ^ 2 + 2 * (V ω x * V ω y) + V ω y ^ 2 := fun ω => by ring
    have e' := integral_add (ix.add (ixy.const_mul 2)) iy
    simp only [Pi.add_apply] at e'
    simp_rw [e]
    rw [e', integral_add ix (ixy.const_mul 2), integral_const_mul]
  have hc : c ≤ σ ^ 2 := by
    have h1 : 0 ≤ ∫ ω, (V ω x - V ω y) ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
    have e : ∀ ω, (V ω x - V ω y) ^ 2 = V ω x ^ 2 - 2 * (V ω x * V ω y) + V ω y ^ 2 := fun ω => by ring
    have e' := integral_add (ix.sub (ixy.const_mul 2)) iy
    simp only [Pi.sub_apply] at e'
    simp_rw [e] at h1
    rw [e', integral_sub ix (ixy.const_mul 2), integral_const_mul] at h1
    change 0 ≤ a - 2 * c + b at h1
    linarith
  have h0 : ∫ ω, (V ω x + V ω y) ∂P = 0 := by
    rw [integral_add (hx.integrable one_le_two) (hy.integrable one_le_two), h.centered, h.centered, add_zero]
  have hl : ∫⁻ ω, ENNReal.ofReal (Real.exp (ψ * V ω x)) * ENNReal.ofReal (Real.exp (ψ * V ω y)) ∂P = ENNReal.ofReal (Real.exp (ψ ^ 2 * (a + 2 * c + b) / 2)) := by
    rw [← hs, ← lintegral_exp_gauss (h.gauss_add x y) h0 ψ]
    refine lintegral_congr fun ω => ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, mul_add]
  have hexp : Real.exp (ψ ^ 2 * (a + 2 * c + b) / 2) = Real.exp (ψ ^ 2 * a / 2) * Real.exp (ψ ^ 2 * b / 2) * Real.exp (ψ ^ 2 * c) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hab : Real.exp (ψ ^ 2 * a / 2) * Real.exp (ψ ^ 2 * b / 2) ≤ Real.exp (ψ ^ 2 * σ ^ 2) := by
    rw [← Real.exp_add]; gcongr; nlinarith [sq_nonneg ψ]
  have hcs : ψ ^ 2 * c ≤ ψ ^ 2 * σ ^ 2 := by gcongr
  have hreal : ∀ q : ℝ, 0 ≤ q → Real.exp (ψ ^ 2 * c) ≤ 1 + q * Real.exp (ψ ^ 2 * σ ^ 2) →
      Real.exp (ψ ^ 2 * (a + 2 * c + b) / 2) ≤ Real.exp (ψ ^ 2 * a / 2) * Real.exp (ψ ^ 2 * b / 2) + Real.exp (ψ ^ 2 * σ ^ 2) * (Real.exp (ψ ^ 2 * σ ^ 2) * q) := fun q hq hle => by
    rw [hexp]
    calc _ ≤ Real.exp (ψ ^ 2 * a / 2) * Real.exp (ψ ^ 2 * b / 2) * (1 + q * Real.exp (ψ ^ 2 * σ ^ 2)) := by gcongr
      _ = Real.exp (ψ ^ 2 * a / 2) * Real.exp (ψ ^ 2 * b / 2) + (Real.exp (ψ ^ 2 * a / 2) * Real.exp (ψ ^ 2 * b / 2)) * (Real.exp (ψ ^ 2 * σ ^ 2) * q) := by ring
      _ ≤ _ := by gcongr
  have hE : ∀ q : ℝ, 0 ≤ q → Real.exp (ψ ^ 2 * c) ≤ 1 + q * Real.exp (ψ ^ 2 * σ ^ 2) → ENNReal.ofReal (Real.exp (ψ ^ 2 * (a + 2 * c + b) / 2)) ≤
      ENNReal.ofReal (Real.exp (ψ ^ 2 * a / 2)) * ENNReal.ofReal (Real.exp (ψ ^ 2 * b / 2)) + ENNReal.ofReal (Real.exp (ψ ^ 2 * σ ^ 2)) * (ENNReal.ofReal (Real.exp (ψ ^ 2 * σ ^ 2)) * ENNReal.ofReal q) := fun q hq hle => by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hreal q hq hle)
  rw [hl]
  by_cases hn : y ∈ near x
  · refine (hE 1 zero_le_one ?_).trans ?_
    · linarith [Real.exp_le_exp.2 hcs]
    · rw [indicator_of_mem hn, ENNReal.ofReal_one, Pi.one_apply]
      gcongr; exact le_add_self
  · refine (hE (ψ ^ 2 * γ) (by positivity) (exp_le_one_add ?_ hcs (by positivity))).trans ?_
    · gcongr; exact (le_abs_self _).trans (h.cov_le x y hn)
    · gcongr; exact le_self_add

/-- **The second moment** (that is, the variance): `E (∫ e^{ψV} dμ)² ≤ (E ∫ e^{ψV} dμ)² + (e^{ψ²σ²/2})² e^{ψ²σ²}(1+ψ²)(γ+m)`. -/
theorem second_le [IsProbabilityMeasure P] (h : Hyp P μ V near σ γ m) (hγ : 0 ≤ γ) (hm : 0 ≤ m) (ψ : ℝ) :
    ∫⁻ ω, eMass ψ V μ ω ^ 2 ∂P ≤ (∫⁻ ω, eMass ψ V μ ω ∂P) ^ 2 + ENNReal.ofReal (Real.exp (ψ ^ 2 * σ ^ 2 / 2) ^ 2 * (Real.exp (ψ ^ 2 * σ ^ 2) * (1 + ψ ^ 2) * (γ + m))) := by
  have := h.fin
  set E := ENNReal.ofReal (Real.exp (ψ ^ 2 * σ ^ 2))
  set f : α → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (ψ ^ 2 * (∫ ω, V ω x ^ 2 ∂P) / 2))
  have hf : Measurable f := by
    have h1 : f = fun x => ∫⁻ ω, ENNReal.ofReal (Real.exp (ψ * V ω x)) ∂P := funext fun x => (lintegral_exp_gauss (h.gauss x) (h.centered x) ψ).symm
    rw [h1]; exact (h.meas_exp ψ).lintegral_prod_left'
  have hx : ∀ x, Measurable fun ω => ENNReal.ofReal (Real.exp (ψ * V ω x)) := fun x => (h.meas_exp ψ).comp measurable_prodMk_right
  have hw : ∀ ω, Measurable fun x => ENNReal.ofReal (Real.exp (ψ * V ω x)) := fun ω => (h.meas_exp ψ).comp measurable_prodMk_left
  have h3 : Measurable fun p : (Ω × α) × α => ENNReal.ofReal (Real.exp (ψ * V p.1.1 p.1.2)) * ENNReal.ofReal (Real.exp (ψ * V p.1.1 p.2)) :=
    ((h.meas_exp ψ).comp measurable_fst).mul ((h.meas_exp ψ).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have e1 : ∀ ω, eMass ψ V μ ω ^ 2 = ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Real.exp (ψ * V ω x)) * ENNReal.ofReal (Real.exp (ψ * V ω y)) ∂μ ∂μ := fun ω => by
    simp_rw [lintegral_const_mul _ (hw ω)]
    rw [lintegral_mul_const _ (hw ω), sq]; rfl
  have e2 : ∫⁻ ω, eMass ψ V μ ω ^ 2 ∂P = ∫⁻ x, ∫⁻ y, ∫⁻ ω, ENNReal.ofReal (Real.exp (ψ * V ω x)) * ENNReal.ofReal (Real.exp (ψ * V ω y)) ∂P ∂μ ∂μ := by
    simp_rw [e1]
    rw [lintegral_lintegral_swap h3.lintegral_prod_right'.aemeasurable]
    refine lintegral_congr fun x => lintegral_lintegral_swap ?_
    exact (h3.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).aemeasurable
  rw [e2, mean_eq h]
  change _ ≤ (∫⁻ x, f x ∂μ) ^ 2 + _
  have inner : ∀ x, ∫⁻ y, ∫⁻ ω, ENNReal.ofReal (Real.exp (ψ * V ω x)) * ENNReal.ofReal (Real.exp (ψ * V ω y)) ∂P ∂μ ≤
      f x * ∫⁻ y, f y ∂μ + E * (E * (ENNReal.ofReal (ψ ^ 2 * γ) + ENNReal.ofReal m)) := fun x => by
    have hi : Measurable ((near x).indicator (1 : α → ℝ≥0∞)) := measurable_one.indicator (h.near_meas x)
    calc _ ≤ ∫⁻ y, (f x * f y + E * (E * (ENNReal.ofReal (ψ ^ 2 * γ) + (near x).indicator 1 y))) ∂μ := lintegral_mono fun y => pair_le h hγ ψ x y
      _ = f x * ∫⁻ y, f y ∂μ + E * (E * (ENNReal.ofReal (ψ ^ 2 * γ) * μ univ + μ (near x))) := by
        rw [lintegral_add_left (hf.const_mul _), lintegral_const_mul _ hf, lintegral_const_mul _ ((hi.const_add _).const_mul _), lintegral_const_mul _ (hi.const_add _),
          lintegral_add_left measurable_const, lintegral_const, lintegral_indicator_one (h.near_meas x)]
      _ ≤ _ := by gcongr; exacts [mul_le_of_le_one_right' h.mass, h.near_le x]
  calc _ ≤ ∫⁻ x, (f x * ∫⁻ y, f y ∂μ + E * (E * (ENNReal.ofReal (ψ ^ 2 * γ) + ENNReal.ofReal m))) ∂μ := lintegral_mono inner
    _ = (∫⁻ x, f x ∂μ) ^ 2 + E * (E * (ENNReal.ofReal (ψ ^ 2 * γ) + ENNReal.ofReal m)) * μ univ := by
      rw [lintegral_add_left (hf.mul_const _), lintegral_mul_const _ hf, lintegral_const, sq (∫⁻ x, f x ∂μ)]
    _ ≤ (∫⁻ x, f x ∂μ) ^ 2 + E * (E * (ENNReal.ofReal (ψ ^ 2 * γ) + ENNReal.ofReal m)) := add_le_add_right (mul_le_of_le_one_right' h.mass) _
    _ ≤ _ := by
      gcongr
      rw [← ENNReal.ofReal_add (by positivity) hm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      have e3 : Real.exp (ψ ^ 2 * σ ^ 2 / 2) ^ 2 = Real.exp (ψ ^ 2 * σ ^ 2) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [e3, mul_assoc (Real.exp (ψ ^ 2 * σ ^ 2)) (1 + ψ ^ 2)]
      gcongr
      nlinarith [mul_nonneg (sq_nonneg ψ) hm]

/-- **J10 on a measurable space.** -/
theorem core [IsProbabilityMeasure P] (h : Hyp P μ V near σ γ m) (hγ : 0 ≤ γ) (hm : 0 ≤ m) (ψ : ℝ) :
    P {ω | ENNReal.ofReal (2 * Real.exp (ψ ^ 2 * σ ^ 2 / 2)) < eMass ψ V μ ω} ≤ ENNReal.ofReal (Real.exp (ψ ^ 2 * σ ^ 2) * (1 + ψ ^ 2) * (γ + m)) :=
  cheb (h.meas_eMass ψ) (Real.exp_pos _) (by positivity) (mean_le h ψ) (second_le h hγ hm ψ)

end AlmostSureLFPP.Cnc
