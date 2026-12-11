import GMCTilings.Environment.ErgodicLLN

/-!
# The mean ergodic theorem for a stationary sequence (T5 Theorem 6.K, as used in Theorem 6.5)

A bounded real sequence `(Y_j)` whose law is invariant under the shift has Cesàro averages converging in `L²`. This is von Neumann's
theorem for the Koopman operator of the shift of `ℝ^ℕ`, here the Markov operator `markovL2` of the deterministic kernel of the shift.
It replaces the flow `Θ` of T5 Lemma 6.0 in the proof of Theorem 6.5: only the stationarity of the integer-time blocks
`Y_j = ∫_j^{j+1} G(θ_{X_t} ω) dt` is used, and that is a one-time rerooting statement for each `j`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal

namespace GMCTilings.Environment

/-- The shift of real sequences. -/
def seqShift (x : ℕ → ℝ) : ℕ → ℝ := fun n => x (n + 1)

lemma measurable_seqShift : Measurable seqShift :=
  measurable_pi_iff.2 fun n => measurable_pi_apply (n + 1)

lemma seqShift_iterate (k : ℕ) (x : ℕ → ℝ) (n : ℕ) : seqShift^[k] x n = x (n + k) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    simp only [seqShift]
    congr 1

/-- The deterministic kernel of the shift. -/
noncomputable def shiftKernel : Kernel (ℕ → ℝ) (ℕ → ℝ) := Kernel.deterministic seqShift measurable_seqShift

instance : IsMarkovKernel shiftKernel := by unfold shiftKernel; infer_instance

lemma shiftKernel_invariant {μ : Measure (ℕ → ℝ)} (hμ : μ.map seqShift = μ) : shiftKernel.Invariant μ := by
  show μ.bind (fun x => Measure.dirac (seqShift x)) = μ
  rw [Measure.bind_dirac_eq_map μ measurable_seqShift, hμ]

lemma markovOp_shiftKernel (f : (ℕ → ℝ) → ℝ) (hf : Measurable f) (x : ℕ → ℝ) :
    markovOp shiftKernel f x = f (seqShift x) := by
  simp only [markovOp, shiftKernel, Kernel.deterministic_apply]
  exact integral_dirac' _ _ hf.stronglyMeasurable

lemma markovOp_shiftKernel_coord (j : ℕ) :
    markovOp shiftKernel (fun x : ℕ → ℝ => x j) = fun x => x (j + 1) := by
  funext x
  rw [markovOp_shiftKernel _ (measurable_pi_apply j)]
  rfl

lemma markovOp_shiftKernel_iterate_coord (k : ℕ) :
    (markovOp shiftKernel)^[k] (fun x : ℕ → ℝ => x 0) = fun x => x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, markovOp_shiftKernel_coord]

/-- **Von Neumann's theorem for a stationary bounded sequence**: the Cesàro averages converge in `L²`. -/
theorem exists_tendsto_cesaro_of_stationary {μ : Measure (ℕ → ℝ)} [IsProbabilityMeasure μ] (hμ : μ.map seqShift = μ)
    {C : ℝ} (hC : ∀ᵐ x ∂μ, |x 0| ≤ C) :
    ∃ z : (ℕ → ℝ) → ℝ, StronglyMeasurable z ∧ MemLp z 2 μ ∧
      Tendsto (fun n : ℕ => eLpNorm (fun x => (n : ℝ)⁻¹ * ∑ j ∈ range n, x j - z x) 2 μ) atTop (𝓝 0) := by
  have hK := shiftKernel_invariant hμ
  have h0m : Measurable fun x : ℕ → ℝ => x 0 := measurable_pi_apply 0
  have h0 : MemLp (fun x : ℕ → ℝ => x 0) 2 μ :=
    MemLp.of_bound h0m.aestronglyMeasurable C (hC.mono fun x hx => by rwa [Real.norm_eq_abs])
  set f₀ : Lp ℝ 2 μ := h0.toLp _ with hf₀
  have h := (markovL2 hK).tendsto_birkhoffAverage_orthogonalProjection (markovL2_norm_le hK) f₀
  set L : Lp ℝ 2 μ := (((markovL2 hK).eqLocus (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)).orthogonalProjectionOnto f₀ : Lp ℝ 2 μ)
    with hL
  -- the averages as functions
  have hiter : ∀ k : ℕ, ((markovL2 hK)^[k] f₀ : (ℕ → ℝ) → ℝ) =ᵐ[μ] fun x => x k := by
    intro k
    refine (markovL2_iterate_ae_eq hK f₀ k).trans ?_
    have := markovOp_iterate_congr_ae hK (MemLp.coeFn_toLp h0) k
    rw [markovOp_shiftKernel_iterate_coord] at this
    exact this
  have hsum : ∀ n : ℕ, ((∑ k ∈ range n, (markovL2 hK)^[k] f₀ : Lp ℝ 2 μ) : (ℕ → ℝ) → ℝ) =ᵐ[μ]
      fun x => ∑ k ∈ range n, x k := by
    intro n
    induction n with
    | zero =>
      simp only [range_zero, sum_empty]
      exact (Lp.coeFn_zero ℝ 2 μ)
    | succ n ih =>
      simp only [sum_range_succ]
      filter_upwards [Lp.coeFn_add (∑ k ∈ range n, (markovL2 hK)^[k] f₀) ((markovL2 hK)^[n] f₀), ih, hiter n]
        with x e1 e2 e3
      rw [e1, Pi.add_apply, e2, e3]
  have havg : ∀ n : ℕ, ((birkhoffAverage ℝ (markovL2 hK) _root_.id n f₀ : Lp ℝ 2 μ) : (ℕ → ℝ) → ℝ) =ᵐ[μ]
      fun x => (n : ℝ)⁻¹ * ∑ j ∈ range n, x j := by
    intro n
    have e : birkhoffAverage ℝ (markovL2 hK) _root_.id n f₀ = (n : ℝ)⁻¹ • ∑ k ∈ range n, (markovL2 hK)^[k] f₀ := by
      simp only [birkhoffAverage, birkhoffSum, _root_.id]
    rw [e]
    filter_upwards [Lp.coeFn_smul (n : ℝ)⁻¹ (∑ k ∈ range n, (markovL2 hK)^[k] f₀), hsum n] with x e1 e2
    rw [e1, Pi.smul_apply, e2, smul_eq_mul]
  refine ⟨L, Lp.stronglyMeasurable L, Lp.memLp L, ?_⟩
  have h2 : Tendsto (fun n => ‖birkhoffAverage ℝ (markovL2 hK) _root_.id n f₀ - L‖) atTop (𝓝 0) := by
    have := (h.sub_const L)
    rw [sub_self] at this
    exact tendsto_zero_iff_norm_tendsto_zero.1 this
  have e : ∀ n : ℕ, eLpNorm (fun x => (n : ℝ)⁻¹ * ∑ j ∈ range n, x j - L x) 2 μ =
      ENNReal.ofReal ‖birkhoffAverage ℝ (markovL2 hK) _root_.id n f₀ - L‖ := by
    intro n
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    refine eLpNorm_congr_ae ?_
    filter_upwards [havg n, Lp.coeFn_sub (birkhoffAverage ℝ (markovL2 hK) _root_.id n f₀) L] with x e1 e2
    rw [e2, Pi.sub_apply, e1]
  simp_rw [e]
  rw [← ENNReal.ofReal_zero]
  exact (ENNReal.continuous_ofReal.tendsto 0).comp h2

end GMCTilings.Environment
