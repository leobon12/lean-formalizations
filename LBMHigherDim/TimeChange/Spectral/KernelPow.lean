import Mathlib

/-!
# Powers of kernels acting on nonnegative functions (blueprint L2A, Proposition L2A.10, Step 1)

* `iterate_const_mul_lintegral`: `(c K)^j f = c^j ∫ f dK^j` (`K^j` Mathlib's monoid power, `K^{j+1} = K^j ∘ₖ K`);
* `pow_apply_le_of_le`: `V ≤ U` pointwise ⟹ `V^j ≤ U^j` pointwise;
* `iterate_eq_iterate_of_resolvent`: if `U h = V (h + λ U h)` for all Borel `h ≥ 0` (the resolvent identity), then
  `U^j h = V^j ((I + λU)^j h)` — the positive form of `V^n = U^k (I − λV)^n …` used in Step 1, with no subtraction.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim.Spectral

variable {α : Type*} [MeasurableSpace α]

/-- `Kf(x) = ∫ f dK(x)` on `[0, ∞]`-valued functions. -/
noncomputable def kfun (K : Kernel α α) (f : α → ℝ≥0∞) (x : α) : ℝ≥0∞ := ∫⁻ y, f y ∂K x

theorem measurable_kfun (K : Kernel α α) {f : α → ℝ≥0∞} (hf : Measurable f) : Measurable (kfun K f) :=
  hf.lintegral_kernel

theorem lintegral_pow_succ (K : Kernel α α) (j : ℕ) {f : α → ℝ≥0∞} (hf : Measurable f) (x : α) :
    ∫⁻ y, f y ∂(K ^ (j + 1)) x = ∫⁻ y, (∫⁻ z, f z ∂(K ^ j) y) ∂K x := by
  rw [pow_succ]
  exact Kernel.lintegral_comp _ _ _ hf

theorem lintegral_pow_zero (K : Kernel α α) {f : α → ℝ≥0∞} (hf : Measurable f) (x : α) :
    ∫⁻ y, f y ∂(K ^ 0) x = f x := by
  rw [pow_zero]
  exact Kernel.lintegral_id' hf x

/-- `(c K)^j f = c^j ∫ f dK^j`. -/
theorem iterate_const_mul_lintegral (K : Kernel α α) (c : ℝ≥0∞) {f : α → ℝ≥0∞} (hf : Measurable f) (j : ℕ) :
    (fun g x => c * kfun K g x)^[j] f = fun x => c ^ j * ∫⁻ y, f y ∂(K ^ j) x := by
  induction j with
  | zero =>
    funext x
    simp only [Function.iterate_zero, id_eq]
    rw [lintegral_pow_zero K hf x, pow_zero, one_mul]
  | succ j ih =>
    funext x
    rw [Function.iterate_succ_apply', ih, kfun, lintegral_const_mul _ (hf.lintegral_kernel),
      lintegral_pow_succ K j hf x]
    ring

/-- `∫ f dK^{a+b}(x) = ∫ (∫ f dK^a) dK^b(x)` (first `b` steps, then `a`). -/
theorem lintegral_pow_add (K : Kernel α α) (a b : ℕ) {f : α → ℝ≥0∞} (hf : Measurable f) (x : α) :
    ∫⁻ y, f y ∂(K ^ (a + b)) x = ∫⁻ y, (∫⁻ z, f z ∂(K ^ a) y) ∂(K ^ b) x := by
  rw [pow_add]
  exact Kernel.lintegral_comp _ _ _ hf

/-- Monotonicity of kernel powers. -/
theorem pow_apply_le_of_le {U V : Kernel α α} (h : ∀ x, V x ≤ U x) (j : ℕ) (x : α) : (V ^ j) x ≤ (U ^ j) x := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    refine Measure.le_intro fun A hA _ => ?_
    have e : ∀ (K : Kernel α α), (K ^ (j + 1)) x A = ∫⁻ y, (K ^ j) y A ∂K x := by
      intro K
      rw [← lintegral_indicator_one hA, lintegral_pow_succ K j (measurable_one.indicator hA)]
      simp_rw [lintegral_indicator_one hA]
    rw [e V, e U]
    calc ∫⁻ y, (V ^ j) y A ∂V x ≤ ∫⁻ y, (U ^ j) y A ∂V x := lintegral_mono fun y => ih y A
      _ ≤ ∫⁻ y, (U ^ j) y A ∂U x := lintegral_mono' (h x) le_rfl

/-- The positive form of the resolvent algebra: if `U h = V (h + λ U h)` for every Borel `h ≥ 0`, then
`U^j h = V^j ((I + λU)^j h)`. -/
theorem iterate_eq_iterate_of_resolvent {U V : Kernel α α} {c : ℝ≥0∞}
    (hres : ∀ h : α → ℝ≥0∞, Measurable h → kfun U h = kfun V (fun y => h y + c * kfun U h y))
    (j : ℕ) {h : α → ℝ≥0∞} (hh : Measurable h) :
    (kfun U)^[j] h = (kfun V)^[j] ((fun g y => g y + c * kfun U g y)^[j] h) := by
  set T : (α → ℝ≥0∞) → α → ℝ≥0∞ := fun g y => g y + c * kfun U g y with hT
  have hTm : ∀ g, Measurable g → Measurable (T g) := fun g hg => hg.add ((measurable_kfun U hg).const_mul c)
  have hTim : ∀ i g, Measurable g → Measurable (T^[i] g) := by
    intro i; induction i with
    | zero => exact fun g hg => hg
    | succ i ih => exact fun g hg => by rw [Function.iterate_succ_apply']; exact hTm _ (ih g hg)
  have hUm : ∀ i g, Measurable g → Measurable ((kfun U)^[i] g) := by
    intro i; induction i with
    | zero => exact fun g hg => hg
    | succ i ih => exact fun g hg => by rw [Function.iterate_succ_apply']; exact measurable_kfun U (ih g hg)
  -- `T` commutes with `U` on measurable functions
  have hcomm : ∀ g, Measurable g → T (kfun U g) = kfun U (T g) := by
    intro g hg
    funext y
    show kfun U g y + c * kfun U (kfun U g) y = kfun U (fun z => g z + c * kfun U g z) y
    simp only [kfun]
    rw [lintegral_add_left hg, lintegral_const_mul _ (hg.lintegral_kernel)]
  have hcommi : ∀ i g, Measurable g → T^[i] (kfun U g) = kfun U (T^[i] g) := by
    intro i
    induction i with
    | zero => intro g _; rfl
    | succ i ih =>
      intro g hg
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih g hg, hcomm _ (hTim i g hg)]
  induction j generalizing h with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih (measurable_kfun U hh), hcommi j h hh, hres _ (hTim j h hh),
      Function.iterate_succ_apply, Function.iterate_succ_apply']

end LBMHigherDim.Spectral
