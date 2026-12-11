import GMCTilings.Prototype.PointProcess

/-!
# The finite Poisson process, in Janossy form

For a finite measure `M` on `X` the law of the Poisson process with intensity `M` is
`e^{-M(X)} ∑_n E_n(M)`, where `E_n(M)` is the image of `M^{⊗n}/n!` under `(x_i) ↦ ∑_i δ_{x_i}`. No normalization of `M` is needed.
`E_n` is defined by the recursion `(n+1) E_{n+1}(M) = image of E_n(M) ⊗ M under (N, x) ↦ N + δ_x`, which makes the two facts below
short inductions:

* `lintegral_janossy_add`: the binomial identity `E_n(M₁ + M₂) = ∑_{k+l=n} E_k(M₁) ⋆ E_l(M₂)`;
* `lintegral_finiteLaw_add`: **superposition**, `Law(M₁ + M₂) = Law(M₁) ⋆ Law(M₂)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace GMCTilings.Poisson

variable {X : Type*} [MeasurableSpace X]

lemma measurable_config_add : Measurable (fun p : Config X × Config X => p.1 + p.2) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp only [Measure.add_apply]
  exact ((Measure.measurable_coe hs).comp measurable_fst).add ((Measure.measurable_coe hs).comp measurable_snd)

lemma measurable_config_add_dirac : Measurable (fun p : Config X × X => p.1 + Measure.dirac p.2) :=
  measurable_config_add.comp (measurable_fst.prodMk (Measure.measurable_dirac.comp measurable_snd))

/-- `E_n(M)`: the image of `M^{⊗n}/n!` under `(x_i) ↦ ∑_i δ_{x_i}`, by recursion on `n`. -/
noncomputable def janossy (M : Measure X) : ℕ → Measure (Config X)
  | 0 => Measure.dirac 0
  | n + 1 => ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • (((janossy M n).prod M).map fun p => p.1 + Measure.dirac p.2)

instance isFiniteMeasure_janossy (M : Measure X) [IsFiniteMeasure M] (n : ℕ) : IsFiniteMeasure (janossy M n) := by
  induction n with
  | zero => simp only [janossy]; infer_instance
  | succ n ih =>
    simp only [janossy]
    refine ⟨?_⟩
    rw [Measure.smul_apply, smul_eq_mul]
    refine ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (by positivity)) (measure_lt_top _ _)

lemma lintegral_janossy_zero (M : Measure X) {G : Config X → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ N, G N ∂janossy M 0 = G 0 := by
  simp only [janossy]
  exact lintegral_dirac' _ hG

lemma lintegral_janossy_succ (M : Measure X) [IsFiniteMeasure M] (n : ℕ) {G : Config X → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ N, G N ∂janossy M (n + 1) =
      ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∫⁻ N, ∫⁻ x, G (N + Measure.dirac x) ∂M ∂janossy M n := by
  simp only [janossy]
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_map hG measurable_config_add_dirac,
    lintegral_prod (fun p : Config X × X => G (p.1 + Measure.dirac p.2)) (hG.comp measurable_config_add_dirac).aemeasurable]

/-- The recursion, read from right to left. -/
lemma lintegral_lintegral_add_dirac (M : Measure X) [IsFiniteMeasure M] (n : ℕ) {G : Config X → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ N, ∫⁻ x, G (N + Measure.dirac x) ∂M ∂janossy M n = ((n + 1 : ℕ) : ℝ≥0∞) * ∫⁻ N, G N ∂janossy M (n + 1) := by
  rw [lintegral_janossy_succ M n hG, ← mul_assoc, ENNReal.mul_inv_cancel (by positivity) (by simp), one_mul]

lemma measurable_lintegral_add_dirac (M : Measure X) [IsFiniteMeasure M] {G : Config X → ℝ≥0∞} (hG : Measurable G) :
    Measurable fun N : Config X => ∫⁻ x, G (N + Measure.dirac x) ∂M :=
  (hG.comp measurable_config_add_dirac).lintegral_prod_right'

/-- The total mass `M(X)^n / n!`. -/
lemma janossy_univ (M : Measure X) [IsFiniteMeasure M] (n : ℕ) :
    janossy M n univ = M univ ^ n / (n.factorial : ℝ≥0∞) := by
  induction n with
  | zero => simp [janossy]
  | succ n ih =>
    have h := lintegral_janossy_succ M n (G := fun _ => 1) measurable_const
    simp only [lintegral_const, one_mul] at h
    rw [h]
    simp only [ih]
    rw [Nat.factorial_succ, div_eq_mul_inv, div_eq_mul_inv, pow_succ]
    push_cast
    rw [ENNReal.mul_inv (by simp) (by simp)]
    ring

/-- The sum over the antidiagonal behind the binomial identity. -/
lemma sum_antidiagonal_succ_mul (n : ℕ) (T : ℕ × ℕ → ℝ≥0∞) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, (((p.1 + 1 : ℕ) : ℝ≥0∞) * T (p.1 + 1, p.2) + ((p.2 + 1 : ℕ) : ℝ≥0∞) * T (p.1, p.2 + 1)) =
      ((n + 1 : ℕ) : ℝ≥0∞) * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 1), T p := by
  rw [Finset.sum_add_distrib]
  have h1 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, ((p.1 + 1 : ℕ) : ℝ≥0∞) * T (p.1 + 1, p.2) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 1), (p.1 : ℝ≥0∞) * T p := by
    rw [Finset.Nat.sum_antidiagonal_succ]
    simp
  have h2 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, ((p.2 + 1 : ℕ) : ℝ≥0∞) * T (p.1, p.2 + 1) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 1), (p.2 : ℝ≥0∞) * T p := by
    rw [Finset.Nat.sum_antidiagonal_succ']
    simp
  rw [h1, h2, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← add_mul, ← Nat.cast_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hp]

/-- **The binomial identity**: `E_n(M₁ + M₂) = ∑_{k+l=n} E_k(M₁) ⋆ E_l(M₂)`, tested on measurable functions. -/
theorem lintegral_janossy_add (M₁ M₂ : Measure X) [IsFiniteMeasure M₁] [IsFiniteMeasure M₂] (n : ℕ) {G : Config X → ℝ≥0∞}
    (hG : Measurable G) :
    ∫⁻ N, G N ∂janossy (M₁ + M₂) n =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, ∫⁻ N₁, ∫⁻ N₂, G (N₁ + N₂) ∂janossy M₂ p.2 ∂janossy M₁ p.1 := by
  induction n generalizing G with
  | zero =>
    have hin : Measurable fun N₂ : Config X => G (0 + N₂) :=
      hG.comp (measurable_config_add.comp (measurable_const.prodMk measurable_id))
    have hout : Measurable fun N₁ : Config X => ∫⁻ N₂, G (N₁ + N₂) ∂janossy M₂ 0 :=
      (hG.comp measurable_config_add).lintegral_prod_right'
    simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    rw [lintegral_janossy_zero _ hG, lintegral_janossy_zero _ hout, lintegral_janossy_zero _ hin, add_zero]
  | succ n ih =>
    have hadd : Measurable fun p : Config X × Config X => G (p.1 + p.2) := hG.comp measurable_config_add
    -- the terms produced by a new point with intensity `M₁`, resp. `M₂`
    have key₁ : ∀ p : ℕ × ℕ, ∫⁻ N₁, ∫⁻ N₂, ∫⁻ x, G (N₁ + N₂ + Measure.dirac x) ∂M₁ ∂janossy M₂ p.2 ∂janossy M₁ p.1 =
        ((p.1 + 1 : ℕ) : ℝ≥0∞) * ∫⁻ N₁, ∫⁻ N₂, G (N₁ + N₂) ∂janossy M₂ p.2 ∂janossy M₁ (p.1 + 1) := by
      intro p
      have hH : Measurable fun N : Config X => ∫⁻ N₂, G (N + N₂) ∂janossy M₂ p.2 := hadd.lintegral_prod_right'
      rw [← lintegral_lintegral_add_dirac M₁ p.1 hH]
      refine lintegral_congr fun N₁ => ?_
      rw [lintegral_lintegral_swap]
      · refine lintegral_congr fun x => lintegral_congr fun N₂ => ?_
        congr 1
        abel
      · refine Measurable.aemeasurable ?_
        exact hG.comp (measurable_config_add_dirac.comp
          ((measurable_config_add.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd))
    have key₂ : ∀ p : ℕ × ℕ, ∫⁻ N₁, ∫⁻ N₂, ∫⁻ x, G (N₁ + N₂ + Measure.dirac x) ∂M₂ ∂janossy M₂ p.2 ∂janossy M₁ p.1 =
        ((p.2 + 1 : ℕ) : ℝ≥0∞) * ∫⁻ N₁, ∫⁻ N₂, G (N₁ + N₂) ∂janossy M₂ (p.2 + 1) ∂janossy M₁ p.1 := by
      intro p
      have hmeas : Measurable fun N₁ : Config X => ∫⁻ N₂, G (N₁ + N₂) ∂janossy M₂ (p.2 + 1) := hadd.lintegral_prod_right'
      rw [← lintegral_const_mul _ hmeas]
      refine lintegral_congr fun N₁ => ?_
      have hN : Measurable fun N₂ : Config X => G (N₁ + N₂) :=
        hG.comp (measurable_config_add.comp (measurable_const.prodMk measurable_id))
      rw [← lintegral_lintegral_add_dirac M₂ p.2 hN]
      refine lintegral_congr fun N₂ => lintegral_congr fun x => ?_
      rw [add_assoc]
    have hG₁ := measurable_lintegral_add_dirac M₁ hG
    have hG₂ := measurable_lintegral_add_dirac M₂ hG
    rw [lintegral_janossy_succ (M₁ + M₂) n hG]
    have hsplit : ∀ N : Config X, ∫⁻ x, G (N + Measure.dirac x) ∂(M₁ + M₂) =
        ∫⁻ x, G (N + Measure.dirac x) ∂M₁ + ∫⁻ x, G (N + Measure.dirac x) ∂M₂ := fun N => lintegral_add_measure _ _ _
    simp_rw [hsplit]
    rw [lintegral_add_left hG₁, ih hG₁, ih hG₂, ← Finset.sum_add_distrib]
    simp_rw [key₁, key₂]
    rw [sum_antidiagonal_succ_mul n fun p => ∫⁻ N₁, ∫⁻ N₂, G (N₁ + N₂) ∂janossy M₂ p.2 ∂janossy M₁ p.1,
      ← mul_assoc, ENNReal.inv_mul_cancel (by positivity) (by simp), one_mul]

/-- The law of the Poisson process with finite intensity `M`, in Janossy form. -/
noncomputable def finiteLaw (M : Measure X) : Measure (Config X) :=
  ENNReal.ofReal (Real.exp (-(M univ).toReal)) • Measure.sum (janossy M)

lemma lintegral_finiteLaw (M : Measure X) (G : Config X → ℝ≥0∞) :
    ∫⁻ N, G N ∂finiteLaw M = ENNReal.ofReal (Real.exp (-(M univ).toReal)) * ∑' n, ∫⁻ N, G N ∂janossy M n := by
  rw [finiteLaw, lintegral_smul_measure, smul_eq_mul, lintegral_sum_measure]

/-- `e^{-Λ} Λ^n / n!` is the Poisson weight. -/
lemma ofReal_exp_mul_janossy_univ (M : Measure X) [IsFiniteMeasure M] (n : ℕ) :
    ENNReal.ofReal (Real.exp (-(M univ).toReal)) * janossy M n univ =
      ENNReal.ofReal (Real.exp (-((M univ).toNNReal : ℝ)) * ((M univ).toNNReal : ℝ) ^ n / n.factorial) := by
  have hΛ : M univ = ENNReal.ofReal (M univ).toReal := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hreal : ((M univ).toNNReal : ℝ) = (M univ).toReal := rfl
  rw [janossy_univ, hreal, mul_div_assoc, ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow ENNReal.toReal_nonneg, ← hΛ]
  simp

instance isProbabilityMeasure_finiteLaw (M : Measure X) [IsFiniteMeasure M] : IsProbabilityMeasure (finiteLaw M) := by
  refine ⟨?_⟩
  rw [finiteLaw, Measure.smul_apply, smul_eq_mul, Measure.sum_apply _ MeasurableSet.univ, ← ENNReal.tsum_mul_left]
  simp_rw [ofReal_exp_mul_janossy_univ]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (hasSum_one_poissonMeasure _).summable,
    (hasSum_one_poissonMeasure _).tsum_eq, ENNReal.ofReal_one]

/-- A sum over `ℕ` of sums over antidiagonals is a double sum. -/
lemma tsum_antidiagonal (T : ℕ × ℕ → ℝ≥0∞) :
    ∑' n, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, T p = ∑' k, ∑' l, T (k, l) := by
  rw [← ENNReal.tsum_prod, ← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq T, ENNReal.tsum_sigma']
  refine tsum_congr fun n => ?_
  rw [← Finset.tsum_subtype]
  rfl

/-- **Superposition of finite Poisson processes**, tested on measurable functions. -/
theorem lintegral_finiteLaw_add (M₁ M₂ : Measure X) [IsFiniteMeasure M₁] [IsFiniteMeasure M₂] {G : Config X → ℝ≥0∞}
    (hG : Measurable G) :
    ∫⁻ N, G N ∂finiteLaw (M₁ + M₂) = ∫⁻ N₁, ∫⁻ N₂, G (N₁ + N₂) ∂finiteLaw M₂ ∂finiteLaw M₁ := by
  have hadd : Measurable fun p : Config X × Config X => G (p.1 + p.2) := hG.comp measurable_config_add
  have hexp : ENNReal.ofReal (Real.exp (-((M₁ + M₂) univ).toReal)) =
      ENNReal.ofReal (Real.exp (-(M₁ univ).toReal)) * ENNReal.ofReal (Real.exp (-(M₂ univ).toReal)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, Measure.add_apply,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), neg_add]
  simp only [lintegral_finiteLaw]
  rw [hexp]
  simp_rw [lintegral_janossy_add M₁ M₂ _ hG]
  rw [tsum_antidiagonal fun p => ∫⁻ N₁, ∫⁻ N₂, G (N₁ + N₂) ∂janossy M₂ p.2 ∂janossy M₁ p.1]
  have hinner : ∀ k : ℕ, ∫⁻ N₁, ENNReal.ofReal (Real.exp (-(M₂ univ).toReal)) *
      ∑' l, ∫⁻ N₂, G (N₁ + N₂) ∂janossy M₂ l ∂janossy M₁ k =
      ENNReal.ofReal (Real.exp (-(M₂ univ).toReal)) * ∑' l, ∫⁻ N₁, ∫⁻ N₂, G (N₁ + N₂) ∂janossy M₂ l ∂janossy M₁ k := by
    intro k
    rw [lintegral_const_mul' _ _ (by simp), lintegral_tsum fun l => (hadd.lintegral_prod_right').aemeasurable]
  simp_rw [hinner, ENNReal.tsum_mul_left]
  ring

end GMCTilings.Poisson
