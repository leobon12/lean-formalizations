import Mathlib

/-!
# Centred Gaussian fields with a covariance function; log-normal moments (blueprint L1, Cor L1.6; L1B, Lemma L1B.1)

* `LBMHigherDim.IsCGField P X C`: `X : Ω → E → ℝ` is a centred Gaussian field on the index set `E` (all finite-dimensional
  marginals Gaussian), jointly measurable, with covariance function `C` (the setting of Cor L1.6 / Lemma L1B.1).
* Wick exponentials `e^{X(t) − C(t,t)/2}`: `IsCGField.integral_wick` (`= 1`), `IsCGField.integral_wick_mul`
  (`E e^{X̄(s)} e^{X̄(t)} = e^{C(s,t)}`), `IsCGField.integral_wick_rpow` (`E e^{pX̄(t)} = e^{(p²−p)C(t,t)/2}`).
* `integral_exp_mul_of_hasGaussianLaw`: `E e^{tZ} = e^{Var Z · t²/2}` for a centred real Gaussian `Z`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace LBMHigherDim

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ### Real Gaussian variables -/

theorem hasLaw_gaussianReal_of_hasGaussianLaw {Z : Ω → ℝ} (hZ : HasGaussianLaw Z P) :
    HasLaw Z (gaussianReal P[Z] Var[Z; P].toNNReal) P :=
  ⟨hZ.aemeasurable, hZ.map_eq_gaussianReal⟩

theorem integrable_exp_mul_of_hasGaussianLaw {Z : Ω → ℝ} (hZ : HasGaussianLaw Z P) (t : ℝ) :
    Integrable (fun ω => Real.exp (t * Z ω)) P := by
  have h := hasLaw_gaussianReal_of_hasGaussianLaw hZ
  have hi := integrable_exp_mul_gaussianReal (μ := P[Z]) (v := Var[Z; P].toNNReal) t
  rw [← h.map_eq] at hi
  exact (integrable_map_measure (by fun_prop) hZ.aemeasurable).1 hi

/-- `E e^{tZ} = e^{Var Z · t²/2}` for a centred real Gaussian `Z`. -/
theorem integral_exp_mul_of_hasGaussianLaw {Z : Ω → ℝ} (hZ : HasGaussianLaw Z P) (hm : P[Z] = 0) (t : ℝ) :
    ∫ ω, Real.exp (t * Z ω) ∂P = Real.exp (Var[Z; P] * t ^ 2 / 2) := by
  have h := mgf_gaussianReal (hasLaw_gaussianReal_of_hasGaussianLaw hZ) t
  rw [mgf] at h
  rw [h, hm, Real.coe_toNNReal _ (variance_nonneg _ _)]
  ring_nf

/-! ### Centred Gaussian fields -/

variable {E : Type*}

/-- `X` is a centred Gaussian field on `E` with covariance function `C`, jointly measurable (blueprint L1, Cor L1.6). -/
structure IsCGField [MeasurableSpace E] (P : Measure Ω) (X : Ω → E → ℝ) (C : E → E → ℝ) : Prop where
  gaussian : IsGaussianProcess (fun t ω => X ω t) P
  measurable : Measurable (Function.uncurry X)
  centred : ∀ t, ∫ ω, X ω t ∂P = 0
  cov_eq : ∀ s t, cov[fun ω => X ω s, fun ω => X ω t; P] = C s t

namespace IsCGField

variable [MeasurableSpace E] {X : Ω → E → ℝ} {C : E → E → ℝ}

theorem isProbabilityMeasure (hX : IsCGField P X C) : IsProbabilityMeasure P :=
  hX.gaussian.isProbabilityMeasure

theorem hasGaussianLaw_eval (hX : IsCGField P X C) (t : E) : HasGaussianLaw (fun ω => X ω t) P :=
  hX.gaussian.hasGaussianLaw_eval t

theorem measurable_eval (hX : IsCGField P X C) (t : E) : Measurable fun ω => X ω t :=
  hX.measurable.comp (measurable_id.prodMk measurable_const)

theorem memLp_eval (hX : IsCGField P X C) (t : E) : MemLp (fun ω => X ω t) 2 P :=
  (hX.hasGaussianLaw_eval t).memLp_two

theorem variance_eq (hX : IsCGField P X C) (t : E) : Var[fun ω => X ω t; P] = C t t := by
  rw [← covariance_self (hX.measurable_eval t).aemeasurable, hX.cov_eq]

theorem C_self_nonneg (hX : IsCGField P X C) (t : E) : 0 ≤ C t t := by
  rw [← hX.variance_eq]; exact variance_nonneg _ _

theorem C_symm (hX : IsCGField P X C) (s t : E) : C s t = C t s := by
  rw [← hX.cov_eq, ← hX.cov_eq, covariance_comm]

/-- `E e^{a X(t)} = e^{a² C(t,t)/2}`. -/
theorem integral_exp_mul (hX : IsCGField P X C) (a : ℝ) (t : E) :
    ∫ ω, Real.exp (a * X ω t) ∂P = Real.exp (a ^ 2 * C t t / 2) := by
  rw [integral_exp_mul_of_hasGaussianLaw (hX.hasGaussianLaw_eval t) (hX.centred t), hX.variance_eq]
  ring_nf

theorem integrable_exp_mul (hX : IsCGField P X C) (a : ℝ) (t : E) :
    Integrable (fun ω => Real.exp (a * X ω t)) P :=
  integrable_exp_mul_of_hasGaussianLaw (hX.hasGaussianLaw_eval t) a

/-- The Wick exponential `e^{X(t) − C(t,t)/2}`. -/
noncomputable def wick (C : E → E → ℝ) (x : E → ℝ) (t : E) : ℝ := Real.exp (x t - C t t / 2)

omit [MeasurableSpace E] in
theorem wick_pos (x : E → ℝ) (t : E) : 0 < wick C x t := Real.exp_pos _

/-- `E e^{p X̄(t)} = e^{(p² − p) C(t,t)/2}` for every real `p`. -/
theorem integral_wick_rpow (hX : IsCGField P X C) (p : ℝ) (t : E) :
    ∫ ω, wick C (X ω) t ^ p ∂P = Real.exp ((p ^ 2 - p) * C t t / 2) := by
  have : ∀ ω, wick C (X ω) t ^ p = Real.exp (-(p * C t t / 2)) * Real.exp (p * X ω t) := fun ω => by
    rw [wick, ← Real.exp_mul, ← Real.exp_add]; ring_nf
  simp_rw [this]
  rw [integral_const_mul, hX.integral_exp_mul, ← Real.exp_add]
  ring_nf

theorem integrable_wick_rpow (hX : IsCGField P X C) (p : ℝ) (t : E) :
    Integrable (fun ω => wick C (X ω) t ^ p) P := by
  have : (fun ω => wick C (X ω) t ^ p) = fun ω => Real.exp (-(p * C t t / 2)) * Real.exp (p * X ω t) := by
    funext ω; rw [wick, ← Real.exp_mul, ← Real.exp_add]; ring_nf
  rw [this]
  exact (hX.integrable_exp_mul p t).const_mul _

theorem integral_wick (hX : IsCGField P X C) (t : E) : ∫ ω, wick C (X ω) t ∂P = 1 := by
  have h := hX.integral_wick_rpow 1 t
  simpa using h

/-- `E e^{X̄(s)} e^{X̄(t)} = e^{C(s,t)}`. -/
theorem integral_wick_mul (hX : IsCGField P X C) (s t : E) :
    ∫ ω, wick C (X ω) s * wick C (X ω) t ∂P = Real.exp (C s t) := by
  have hP := hX.isProbabilityMeasure
  have hZ : HasGaussianLaw (fun ω => X ω s + X ω t) P := hX.gaussian.hasGaussianLaw_fun_add
  have hm : P[fun ω => X ω s + X ω t] = 0 := by
    rw [integral_add ((hX.memLp_eval s).integrable one_le_two) ((hX.memLp_eval t).integrable one_le_two),
      hX.centred, hX.centred, add_zero]
  have hv : Var[fun ω => X ω s + X ω t; P] = C s s + 2 * C s t + C t t := by
    have := variance_add (hX.memLp_eval s) (hX.memLp_eval t)
    rw [show ((fun ω => X ω s) + fun ω => X ω t) = fun ω => X ω s + X ω t from rfl] at this
    rw [this, hX.variance_eq, hX.variance_eq, hX.cov_eq]
  have h := integral_exp_mul_of_hasGaussianLaw hZ hm 1
  have : ∀ ω, wick C (X ω) s * wick C (X ω) t =
      Real.exp (-(C s s / 2 + C t t / 2)) * Real.exp (1 * (X ω s + X ω t)) := fun ω => by
    rw [wick, wick, ← Real.exp_add, ← Real.exp_add]; ring_nf
  simp_rw [this]
  rw [integral_const_mul, h, hv, ← Real.exp_add]
  ring_nf

theorem integrable_wick_mul (hX : IsCGField P X C) (s t : E) :
    Integrable (fun ω => wick C (X ω) s * wick C (X ω) t) P := by
  have hZ : HasGaussianLaw (fun ω => X ω s + X ω t) P := hX.gaussian.hasGaussianLaw_fun_add
  have : (fun ω => wick C (X ω) s * wick C (X ω) t) =
      fun ω => Real.exp (-(C s s / 2 + C t t / 2)) * Real.exp (1 * (X ω s + X ω t)) := by
    funext ω; rw [wick, wick, ← Real.exp_add, ← Real.exp_add]; ring_nf
  rw [this]
  exact (integrable_exp_mul_of_hasGaussianLaw hZ 1).const_mul _

/-- `E (e^{X̄(s)} − e^{X̄(t)})² = e^{C(s,s)} − 2e^{C(s,t)} + e^{C(t,t)}`. -/
theorem integral_wick_sub_sq (hX : IsCGField P X C) (s t : E) :
    ∫ ω, (wick C (X ω) s - wick C (X ω) t) ^ 2 ∂P =
      Real.exp (C s s) - 2 * Real.exp (C s t) + Real.exp (C t t) := by
  have e : ∀ ω, (wick C (X ω) s - wick C (X ω) t) ^ 2 =
      wick C (X ω) s * wick C (X ω) s - 2 * (wick C (X ω) s * wick C (X ω) t) +
        wick C (X ω) t * wick C (X ω) t := fun ω => by ring
  simp_rw [e]
  have h1 := hX.integrable_wick_mul s s
  have h2 := (hX.integrable_wick_mul s t).const_mul 2
  have h3 := hX.integrable_wick_mul t t
  have h12 : Integrable (fun ω => wick C (X ω) s * wick C (X ω) s -
      2 * (wick C (X ω) s * wick C (X ω) t)) P := h1.sub h2
  rw [integral_add h12 h3, integral_sub h1 h2, integral_const_mul, hX.integral_wick_mul,
    hX.integral_wick_mul, hX.integral_wick_mul]

/-- The finite-dimensional marginal `(X(c_i))_i` is a Gaussian vector. -/
theorem hasGaussianLaw_vec (hX : IsCGField P X C) {ι : Type*} [Fintype ι] (c : ι → E) :
    HasGaussianLaw (fun ω i => X ω (c i)) P := by
  classical
  have hY : IsGaussianProcess (fun i ω => X ω (c i)) P := hX.gaussian.comp_right c
  have h := hY.hasGaussianLaw Finset.univ
  let L : (↥(Finset.univ : Finset ι) → ℝ) →L[ℝ] (ι → ℝ) :=
    { toFun x i := x ⟨i, Finset.mem_univ i⟩
      map_add' x y := by ext; simp
      map_smul' m x := by ext; simp }
  exact h.map L

end IsCGField

end LBMHigherDim
