import ChargeContinuity.SkelCAvg

/-!
# `StC8`, part 1: the averaged inequality for an integrand known only almost everywhere

`g` is only almost everywhere measurable, and the bounds of `C6` hold for each translation `v` off a null set of the noise which need not be jointly measurable. `rg` replaces a measurable `G(x,θ)` by a function which is measurable in `θ` and
Lipschitz in `x` for EVERY `θ`, and which is `f` whenever `G(·,θ) = f` almost everywhere with `f` Lipschitz.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set TopologicalSpace
open scoped NNReal ENNReal RealInnerProductSpace

namespace ChargeContinuity.C8
open NonposCharge NonposCharge.Proofs NonposCharge.Proofs.Mean

variable {N : ℕ} {Θ : Type*} [MeasurableSpace Θ]

/-- the normalized volume of the ball about the `k`-th point of a dense sequence, radius `1/(n+1)` -/
def bl (N : ℕ) (i : ℕ × ℕ) : Measure (GSpace N) := (volume : Measure (GSpace N))[|Metric.ball (denseSeq (GSpace N) i.1) (1 / (i.2 + 1))]

instance (i : ℕ × ℕ) : IsProbabilityMeasure (bl N i) :=
  cond_isProbabilityMeasure_of_finite (Metric.measure_ball_pos _ _ (by positivity)).ne' measure_ball_lt_top.ne

/-- one term of the infimum -/
def rt (L : ℝ) (G : GSpace N → Θ → ℝ) (θ : Θ) (x : GSpace N) (i : ℕ × ℕ) : ℝ := (∫ y, G y θ ∂(bl N i)) + L / (i.2 + 1) + L * dist x (denseSeq (GSpace N) i.1)

/-- the regularization -/
def rg (L B : ℝ) (G : GSpace N → Θ → ℝ) (θ : Θ) (x : GSpace N) : ℝ := max (-B) (min B (⨅ i, rt L G θ x i))

variable {L B : ℝ} {G : GSpace N → Θ → ℝ}

omit [MeasurableSpace Θ] in
theorem rt_ge (hL : 0 ≤ L) (hB : ∀ x θ, |G x θ| ≤ B) (θ : Θ) (x : GSpace N) (i : ℕ × ℕ) : -B ≤ rt L G θ x i := by
  have h1 : ‖∫ y, G y θ ∂(bl N i)‖ ≤ B := by
    refine (norm_integral_le_of_norm_le (integrable_const B) (ae_of_all _ fun y => hB y θ)).trans ?_
    simp
  have h2 := (abs_le.1 h1).1
  have h3 : 0 ≤ L / ((i.2 : ℝ) + 1) := by positivity
  have h4 : 0 ≤ L * dist x (denseSeq (GSpace N) i.1) := by positivity
  rw [rt]; linarith

omit [MeasurableSpace Θ] in
theorem rt_bdd (hL : 0 ≤ L) (hB : ∀ x θ, |G x θ| ≤ B) (θ : Θ) (x : GSpace N) : BddBelow (range (rt L G θ x)) := ⟨-B, by rintro _ ⟨i, rfl⟩; exact rt_ge hL hB θ x i⟩

omit [MeasurableSpace Θ] in
theorem lipschitz_rg {L : ℝ≥0} (hB : ∀ x θ, |G x θ| ≤ B) (θ : Θ) : LipschitzWith L (rg L B G θ) := by
  have h : LipschitzWith L fun x => ⨅ i, rt L G θ x i := by
    refine LipschitzWith.of_le_add_mul L fun x y => ?_
    rw [← sub_le_iff_le_add]
    refine le_ciInf fun i => ?_
    rw [sub_le_iff_le_add]
    refine (ciInf_le (rt_bdd L.coe_nonneg hB θ x) i).trans ?_
    have h1 := mul_le_mul_of_nonneg_left (dist_triangle x y (denseSeq (GSpace N) i.1)) L.coe_nonneg
    rw [rt, rt]
    linarith
  exact (h.const_min B).const_max (-B)

omit [MeasurableSpace Θ] in
theorem abs_rg_le (hB : 0 ≤ B) (θ : Θ) (x : GSpace N) : |rg L B G θ x| ≤ B := abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem measurable_rg (hG : Measurable (Function.uncurry G)) (x : GSpace N) : Measurable fun θ => rg L B G θ x := by
  refine measurable_const.max (measurable_const.min ?_)
  refine Measurable.iInf (fun i => ?_)
  refine (Measurable.add_const ?_ _).add_const _
  exact (hG.stronglyMeasurable.integral_prod_left' (μ := bl N i)).measurable

omit [MeasurableSpace Θ] in
theorem rg_eq {L : ℝ≥0} (hB : ∀ x θ, |G x θ| ≤ B) (θ : Θ) {f : GSpace N → ℝ} (hf : LipschitzWith L f) (hfB : ∀ x, |f x| ≤ B)
    (h : (fun x => G x θ) =ᵐ[volume] f) : rg L B G θ = f := by
  funext x
  have hfi : ∀ i, Integrable f (bl N i) := fun i => Integrable.of_bound hf.continuous.aestronglyMeasurable B (ae_of_all _ hfB)
  have h0 : ∀ i, ∫ y, G y θ ∂(bl N i) = ∫ y, f y ∂(bl N i) := fun i => integral_congr_ae (cond_absolutelyContinuous.ae_eq h)
  have hball : ∀ i : ℕ × ℕ, ∀ᵐ y ∂(bl N i), y ∈ Metric.ball (denseSeq (GSpace N) i.1) (1 / (i.2 + 1)) := fun i => ae_cond_mem Metric.isOpen_ball.measurableSet
  have h1 : ∀ i, |(∫ y, f y ∂(bl N i)) - f (denseSeq (GSpace N) i.1)| ≤ L / (i.2 + 1) := fun i => by
    have e : (∫ y, f y ∂(bl N i)) - f (denseSeq (GSpace N) i.1) = ∫ y, (f y - f (denseSeq (GSpace N) i.1)) ∂(bl N i) := by
      rw [integral_sub (hfi i) (integrable_const _)]; simp
    rw [e, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (μ := bl N i) (integrable_const ((L : ℝ) / (i.2 + 1))) ((hball i).mono fun y hy => ?_)).trans ?_
    swap
    · simp
    refine (hf.dist_le_mul y _).trans ?_
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (le_of_lt hy) L.coe_nonneg
  have h2 : ⨅ i, rt L G θ x i = f x := by
    refine le_antisymm ?_ (le_ciInf fun i => ?_)
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      have hL' : (0 : ℝ) < 4 * (L + 1) := by positivity
      obtain ⟨k, hk⟩ := (denseRange_denseSeq (GSpace N)).exists_dist_lt x (ε := ε / (4 * (L + 1))) (by positivity)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < ε / (4 * ((L : ℝ) + 1)) by positivity)
      refine (ciInf_le (rt_bdd L.coe_nonneg hB θ x) (k, n)).trans ?_
      have h3 := (abs_le.1 (h1 (k, n))).2
      have h4 := (abs_le.1 ((hf.dist_le_mul (denseSeq (GSpace N) k) x))).2
      rw [dist_comm] at h4
      have h5 : (L : ℝ) * (ε / (4 * (L + 1))) ≤ ε / 4 := by
        rw [mul_div_assoc', div_le_div_iff₀ hL' (by norm_num)]; nlinarith [L.coe_nonneg]
      have h6 : (L : ℝ) * dist x (denseSeq (GSpace N) k) ≤ ε / 4 := (mul_le_mul_of_nonneg_left hk.le L.coe_nonneg).trans h5
      have h7 : (L : ℝ) / (n + 1) ≤ ε / 4 := by rw [div_eq_mul_one_div]; exact (mul_le_mul_of_nonneg_left hn.le L.coe_nonneg).trans h5
      rw [rt, h0]
      simp only at h3 ⊢
      linarith
    · have h3 := (abs_le.1 (h1 i)).1
      have h4 := (abs_le.1 ((hf.dist_le_mul x (denseSeq (GSpace N) i.1)))).2
      rw [rt, h0]; linarith
  rw [rg, h2, min_eq_right (abs_le.1 (hfB x)).2, max_eq_right (abs_le.1 (hfB x)).1]

end ChargeContinuity.C8
