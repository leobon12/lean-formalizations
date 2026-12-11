import LBMHigherDim.GMC.L1Phase.Inputs
import QuantumZipper.Proofs.Probability.CameronMartin

/-!
# Tools for the good-points argument (packet LBM-GMC1; blueprint L1, Theorem L1.7 steps 1–3)

* `cutχ`: the Lipschitz cutoff `χ(t) = max 0 (min 1 (1 − t))` (`= 1` on `t ≤ 0`, `= 0` on `t ≥ 1`); the blueprint's
  indicators `1{Y ≤ γ̄ n}` are replaced by `χ(Y − γ̄ n)`, which makes every finite-dimensional expectation continuous in
  the means (no nondegeneracy of covariance matrices, no total-variation bounds are needed in step 3);
* products of numbers in `[0,1]`: `one_sub_prod_le_sum`, `prod_sub_prod_le_sum`, `prod_le_of_mem`;
* `measure_le_add_ge_le` / `measure_add_le_le`: Chernoff bounds `P(A ≤ X + m) ≤ e^{−t(A−m) + t²V/2}` for a centred Gaussian
  `X` with `Var X ≤ V`;
* `lintegral_mul_wick_two` (**Cameron–Martin, two points**, for any centred Gaussian process `Z` on any index type, from
  QuantumZipper's `CameronMartin.map_tiltMeasure_path`):
  `E[Φ(Z) e^{aZ_i − a²Γ_ii/2} e^{bZ_j − b²Γ_jj/2}] = e^{abΓ_ij} E[Φ(Z + aΓ(·,i) + bΓ(·,j))]`; one point: `lintegral_mul_wick_one`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

/-! ### The cutoff -/

/-- `χ(t) = max 0 (min 1 (1 − t))`. -/
noncomputable def cutχ (t : ℝ) : ℝ := max 0 (min 1 (1 - t))

theorem continuous_cutχ : Continuous cutχ := by
  unfold cutχ
  fun_prop

theorem cutχ_nonneg (t : ℝ) : 0 ≤ cutχ t := le_max_left _ _

theorem cutχ_le_one (t : ℝ) : cutχ t ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem cutχ_of_nonpos {t : ℝ} (ht : t ≤ 0) : cutχ t = 1 := by
  unfold cutχ
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

theorem cutχ_of_one_le {t : ℝ} (ht : 1 ≤ t) : cutχ t = 0 := by
  unfold cutχ
  rw [max_eq_left (min_le_of_right_le (by linarith))]

/-- `1 − χ(t) ≤ 1{0 < t}`. -/
theorem one_sub_cutχ_le (t : ℝ) : 1 - cutχ t ≤ (Set.Ioi (0 : ℝ)).indicator 1 t := by
  by_cases ht : 0 < t
  · rw [Set.indicator_of_mem (show t ∈ Set.Ioi (0 : ℝ) from ht)]
    simp only [Pi.one_apply]
    linarith [cutχ_nonneg t]
  · rw [Set.indicator_of_notMem (show t ∉ Set.Ioi (0 : ℝ) from ht), cutχ_of_nonpos (not_lt.1 ht)]
    simp

/-- `χ(t) ≤ 1{t < 1}`. -/
theorem cutχ_le_indicator (t : ℝ) : cutχ t ≤ (Set.Iio (1 : ℝ)).indicator 1 t := by
  by_cases ht : t < 1
  · rw [Set.indicator_of_mem (show t ∈ Set.Iio (1 : ℝ) from ht)]
    exact cutχ_le_one t
  · rw [Set.indicator_of_notMem (show t ∉ Set.Iio (1 : ℝ) from ht), cutχ_of_one_le (not_lt.1 ht)]

/-! ### Products of numbers in `[0,1]` -/

theorem prod_nonneg_le_one {ι : Type*} (S : Finset ι) {a : ι → ℝ} (h0 : ∀ k, 0 ≤ a k) (h1 : ∀ k, a k ≤ 1) :
    0 ≤ ∏ k ∈ S, a k ∧ ∏ k ∈ S, a k ≤ 1 :=
  ⟨Finset.prod_nonneg fun k _ => h0 k, Finset.prod_le_one₀ (fun k _ => h0 k) fun k _ => h1 k⟩

/-- `1 − Π a ≤ Σ (1 − a)` for `a ∈ [0,1]`. -/
theorem one_sub_prod_le_sum {ι : Type*} [DecidableEq ι] (S : Finset ι) {a : ι → ℝ} (h0 : ∀ k, 0 ≤ a k)
    (h1 : ∀ k, a k ≤ 1) : 1 - ∏ k ∈ S, a k ≤ ∑ k ∈ S, (1 - a k) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert k S hk ih =>
    rw [Finset.prod_insert hk, Finset.sum_insert hk]
    have hP := prod_nonneg_le_one S h0 h1
    have : 1 - a k * ∏ i ∈ S, a i = (1 - a k) * ∏ i ∈ S, a i + (1 - ∏ i ∈ S, a i) := by ring
    rw [this]
    have h2 : (1 - a k) * ∏ i ∈ S, a i ≤ 1 - a k := by
      have := sub_nonneg.2 (h1 k)
      nlinarith [hP.1, hP.2]
    linarith

/-- `0 ≤ Π_S a − Π_T a ≤ Σ_{T \ S} (1 − a)` for `S ⊆ T`, `a ∈ [0,1]`. -/
theorem prod_sub_prod_le_sum {ι : Type*} [DecidableEq ι] {S T : Finset ι} (hST : S ⊆ T) {a : ι → ℝ}
    (h0 : ∀ k, 0 ≤ a k) (h1 : ∀ k, a k ≤ 1) :
    0 ≤ ∏ k ∈ S, a k - ∏ k ∈ T, a k ∧ ∏ k ∈ S, a k - ∏ k ∈ T, a k ≤ ∑ k ∈ T \ S, (1 - a k) := by
  rw [← Finset.prod_sdiff hST]
  have hP := prod_nonneg_le_one S h0 h1
  have hQ := prod_nonneg_le_one (T \ S) h0 h1
  have hR := one_sub_prod_le_sum (T \ S) h0 h1
  constructor
  · nlinarith
  · have : ∏ k ∈ S, a k - (∏ k ∈ T \ S, a k) * ∏ k ∈ S, a k =
        (1 - ∏ k ∈ T \ S, a k) * ∏ k ∈ S, a k := by ring
    rw [this]
    nlinarith

theorem prod_le_of_mem {ι : Type*} {S : Finset ι} {a : ι → ℝ} (h0 : ∀ k, 0 ≤ a k) (h1 : ∀ k, a k ≤ 1) {k : ι}
    (hk : k ∈ S) : ∏ i ∈ S, a i ≤ a k := by
  classical
  rw [← Finset.mul_prod_erase S a hk]
  have := (prod_nonneg_le_one (S.erase k) h0 h1).2
  nlinarith [h0 k]

/-! ### Chernoff bounds for a centred Gaussian -/

section Chernoff

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- `P(A ≤ X + m) ≤ e^{−t(A − m) + t²V/2}` for a centred Gaussian `X`, `Var X ≤ V`, `t ≥ 0`. -/
theorem measure_le_add_ge_le {X : Ω → ℝ} (hX : HasGaussianLaw X P) (h0 : P[X] = 0) {V : ℝ}
    (hV : Var[X; P] ≤ V) {t : ℝ} (ht : 0 ≤ t) (A m : ℝ) :
    P {ω | A ≤ X ω + m} ≤ ENNReal.ofReal (Real.exp (-t * (A - m) + t ^ 2 * V / 2)) := by
  have hset : {ω | A ≤ X ω + m} = {ω | A - m ≤ X ω} := by
    ext ω
    simp only [mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  rw [hset, ← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := measure_ge_le_exp_mul_mgf (X := X) (μ := P) (A - m) ht (integrable_exp_mul_of_hasGaussianLaw hX t)
  have hm : mgf X P t = Real.exp (Var[X; P] * t ^ 2 / 2) := by
    rw [mgf]
    exact integral_exp_mul_of_hasGaussianLaw hX h0 t
  rw [hm, ← Real.exp_add] at h
  refine h.trans (Real.exp_le_exp.2 ?_)
  have : Var[X; P] * t ^ 2 ≤ V * t ^ 2 := mul_le_mul_of_nonneg_right hV (sq_nonneg t)
  nlinarith

/-- `P(X + m ≤ A) ≤ e^{−t(m − A) + t²V/2}` for a centred Gaussian `X`, `Var X ≤ V`, `t ≥ 0`. -/
theorem measure_add_le_le {X : Ω → ℝ} (hX : HasGaussianLaw X P) (h0 : P[X] = 0) {V : ℝ}
    (hV : Var[X; P] ≤ V) {t : ℝ} (ht : 0 ≤ t) (A m : ℝ) :
    P {ω | X ω + m ≤ A} ≤ ENNReal.ofReal (Real.exp (-t * (m - A) + t ^ 2 * V / 2)) := by
  have hX' : HasGaussianLaw (fun ω => -X ω) P := hX.neg
  have h0' : P[fun ω => -X ω] = 0 := by rw [integral_neg, h0, neg_zero]
  have hV' : Var[fun ω => -X ω; P] ≤ V := by
    have e : (fun ω => -X ω) = (-1 : ℝ) • X := by
      funext ω
      simp
    rw [e, variance_smul]
    simpa using hV
  have := measure_le_add_ge_le hX' h0' hV' ht (-A) (-m)
  have hset : {ω | X ω + m ≤ A} = {ω | -A ≤ -X ω + -m} := by
    ext ω
    simp only [mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  rw [hset]
  refine this.trans (le_of_eq ?_)
  congr 2
  ring

end Chernoff

/-! ### Cameron–Martin for two points, `lintegral` form -/

section CM

open QuantumZipper.CameronMartin

variable {Ω I : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {Z : I → Ω → ℝ}

theorem sum_support_single_add_single (i j : I) (a b : ℝ) (g : I → ℝ) :
    ∑ k ∈ (Finsupp.single i a + Finsupp.single j b).support,
      (Finsupp.single i a + Finsupp.single j b) k * g k = a * g i + b * g j := by
  classical
  set σ := Finsupp.single i a + Finsupp.single j b with hσ
  have hsub : σ.support ⊆ {i, j} := by
    intro k hk
    rw [Finsupp.mem_support_iff] at hk
    by_contra hkij
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hkij
    apply hk
    rw [hσ, Finsupp.add_apply, Finsupp.single_eq_of_ne hkij.1, Finsupp.single_eq_of_ne hkij.2, add_zero]
  rw [Finset.sum_subset hsub fun k _ hk => by rw [Finsupp.notMem_support_iff.1 hk, zero_mul]]
  by_cases hij : i = j
  · subst hij
    simp [hσ, add_mul]
  · rw [Finset.sum_pair hij, hσ, Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hij, Finsupp.single_eq_of_ne (Ne.symm hij), Finsupp.single_eq_same]
    ring

variable (hZ : IsGaussianProcess Z P) (hZm : ∀ i, Measurable (Z i)) (hZc : ∀ i, P[Z i] = 0)
include hZ hZm hZc

/-- **Cameron–Martin** (`lintegral` form) for a finitely supported direction `σ`. -/
theorem lintegral_mul_tiltDensity (σ : I →₀ ℝ) {Φ : (I → ℝ) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ ω, Φ (fun j => Z j ω) * ENNReal.ofReal (tiltDensity Z P σ ω) ∂P =
      ∫⁻ ω, Φ (fun j => Z j ω + covShift Z P σ j) ∂P := by
  have hp : Measurable fun ω j ↦ Z j ω := measurable_pi_iff.mpr hZm
  have hp' : Measurable fun ω j ↦ Z j ω + covShift Z P σ j :=
    measurable_pi_iff.mpr fun j ↦ (hZm j).add_const _
  rw [← lintegral_map hΦ hp', ← map_tiltMeasure_path hZ hZm hZc σ, lintegral_map hΦ hp, tiltMeasure]
  have h := lintegral_withDensity_eq_lintegral_mul P
    (measurable_tiltDensity hZ hZm σ).real_toNNReal.coe_nnreal_ennreal (hΦ.comp hp)
  simp only [Function.comp_def] at h
  rw [h]
  refine lintegral_congr fun ω => ?_
  simp only [Pi.mul_apply]
  rw [mul_comm]
  rfl

/-- **Cameron–Martin, two points**: `E[Φ(Z) e^{aZ_i − a²Γ_ii/2} e^{bZ_j − b²Γ_jj/2}] = e^{abΓ_ij} E[Φ(Z + aΓ(·,i) + bΓ(·,j))]`. -/
theorem lintegral_mul_wick_two (i j : I) (a b : ℝ) {Φ : (I → ℝ) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ ω, Φ (fun k => Z k ω) * ENNReal.ofReal (Real.exp (a * Z i ω - a ^ 2 * cov[Z i, Z i; P] / 2)) *
        ENNReal.ofReal (Real.exp (b * Z j ω - b ^ 2 * cov[Z j, Z j; P] / 2)) ∂P =
      ENNReal.ofReal (Real.exp (a * b * cov[Z i, Z j; P])) *
        ∫⁻ ω, Φ (fun k => Z k ω + (a * cov[Z k, Z i; P] + b * cov[Z k, Z j; P])) ∂P := by
  set σ : I →₀ ℝ := Finsupp.single i a + Finsupp.single j b with hσ
  have hcomb : ∀ ω, comb Z σ ω = a * Z i ω + b * Z j ω := fun ω => by
    unfold comb
    exact sum_support_single_add_single i j a b fun k => Z k ω
  have hshift : ∀ k, covShift Z P σ k = a * cov[Z k, Z i; P] + b * cov[Z k, Z j; P] := fun k => by
    unfold covShift covK
    exact sum_support_single_add_single i j a b fun l => cov[Z k, Z l; P]
  have hnorm : covNorm Z P σ = a ^ 2 * cov[Z i, Z i; P] + 2 * a * b * cov[Z i, Z j; P] +
      b ^ 2 * cov[Z j, Z j; P] := by
    unfold covNorm
    simp_rw [hshift]
    rw [sum_support_single_add_single i j a b fun k => a * cov[Z k, Z i; P] + b * cov[Z k, Z j; P],
      covariance_comm (Z j) (Z i)]
    ring
  have hdens : ∀ ω, ENNReal.ofReal (Real.exp (a * Z i ω - a ^ 2 * cov[Z i, Z i; P] / 2)) *
      ENNReal.ofReal (Real.exp (b * Z j ω - b ^ 2 * cov[Z j, Z j; P] / 2)) =
      ENNReal.ofReal (Real.exp (a * b * cov[Z i, Z j; P])) * ENNReal.ofReal (tiltDensity Z P σ ω) := fun ω => by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      tiltDensity, ← Real.exp_add, hcomb, hnorm]
    congr 2
    ring
  have hre : ∀ ω, Φ (fun k => Z k ω) * ENNReal.ofReal (Real.exp (a * Z i ω - a ^ 2 * cov[Z i, Z i; P] / 2)) *
      ENNReal.ofReal (Real.exp (b * Z j ω - b ^ 2 * cov[Z j, Z j; P] / 2)) =
      ENNReal.ofReal (Real.exp (a * b * cov[Z i, Z j; P])) *
        (Φ (fun k => Z k ω) * ENNReal.ofReal (tiltDensity Z P σ ω)) := fun ω => by
    rw [mul_assoc, hdens]
    ring
  simp_rw [hre]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_mul_tiltDensity hZ hZm hZc σ hΦ]
  simp_rw [hshift]

/-- **Cameron–Martin, one point**: `E[Φ(Z) e^{aZ_i − a²Γ_ii/2}] = E[Φ(Z + aΓ(·,i))]`. -/
theorem lintegral_mul_wick_one (i : I) (a : ℝ) {Φ : (I → ℝ) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ ω, Φ (fun k => Z k ω) * ENNReal.ofReal (Real.exp (a * Z i ω - a ^ 2 * cov[Z i, Z i; P] / 2)) ∂P =
      ∫⁻ ω, Φ (fun k => Z k ω + a * cov[Z k, Z i; P]) ∂P := by
  have h := lintegral_mul_wick_two hZ hZm hZc i i a 0 hΦ
  simp only [zero_mul, zero_pow two_ne_zero, zero_div, sub_zero, Real.exp_zero, ENNReal.ofReal_one, mul_one,
    mul_zero, add_zero, one_mul] at h
  exact h

end CM

end LBMHigherDim
