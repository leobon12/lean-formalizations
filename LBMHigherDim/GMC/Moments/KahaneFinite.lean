import LBMHigherDim.GMC.Moments.Converge
import LQGMetric.Gaussian.Kahane2Const
import LQGMetric.Dimension.GMCMomentNeg2Lap

/-!
# Riemann sums of Wick exponentials and Kahane's inequality for them (blueprint L1, Thm L1.5, proof of Cor L1.6;
L1B, proof of Lemma L1B.1)

* `riemannSum S w C x = Σ_{y ∈ S} w(y) e^{x(y) − C(y,y)/2}`;
* `kahane_riemannSum_rpow`: Kahane's inequality for `u ↦ u^q`, `q ≥ 1`, with covariance comparison up to `+ c`
  (LQGMetric `Kahane.kahane_rpow_le_add_const`);
* `kahane_riemannSum_laplace`: Kahane for `u ↦ e^{−su}` with covariance comparison up to `+ c`: the comparison side is
  multiplied by the independent log-normal factor `e^{G − c/2}`, `G ~ N(0, c)` (LQGMetric `Kahane.kahane_convexity`,
  `DGMC.kahaneFun_exp_neg`, `Kahane.shiftVec`);
* Riemann selectors: `exists_dense_seq_of_isCompact`, `SimpleFunc.nearestPt`, and `toReal_chaosMassAt_nearestPt`
  (the Wick mass over a selector is a Riemann sum).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace LBMHigherDim

open IsCGField

variable {E : Type*}
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}

/-- The Riemann sum `Σ_{y ∈ S} w(y) e^{x(y) − C(y,y)/2}`. -/
noncomputable def riemannSum (S : Finset E) (w : E → ℝ) (C : E → E → ℝ) (x : E → ℝ) : ℝ :=
  ∑ y ∈ S, w y * wick C x y

theorem riemannSum_nonneg (S : Finset E) {w : E → ℝ} (hw : ∀ y, 0 ≤ w y) (C : E → E → ℝ) (x : E → ℝ) :
    0 ≤ riemannSum S w C x :=
  Finset.sum_nonneg fun y _ => mul_nonneg (hw y) (wick_pos _ _).le

theorem riemannSum_filter_pos (S : Finset E) {w : E → ℝ} (hw : ∀ y, 0 ≤ w y) (C : E → E → ℝ) (x : E → ℝ) :
    riemannSum S w C x = riemannSum (S.filter fun y => 0 < w y) w C x := by
  classical
  unfold riemannSum
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs with h
  · rfl
  · have : w y = 0 := le_antisymm (not_lt.1 h) (hw y)
    simp [this]

section Kahane

variable [MeasurableSpace E] {X : Ω → E → ℝ} {Y : Ω' → E → ℝ} {CX CY : E → E → ℝ}

omit [MeasurableSpace E] in
/-- The vector form of a Riemann sum over the index type `↥T`. -/
theorem riemannSum_eq_sum_coe (T : Finset E) (w : E → ℝ) (C : E → E → ℝ) (x : E → ℝ) :
    riemannSum T w C x = ∑ i : T, w i * Real.exp (x i - C i i / 2) := by
  unfold riemannSum wick
  exact (Finset.sum_coe_sort T fun y => w y * Real.exp (x y - C y y / 2)).symm

/-- **Kahane's inequality for Riemann sums, `q ≥ 1`, covariance comparison up to `+c`** (Thm L1.5). -/
theorem kahane_riemannSum_rpow {q : ℝ} (hq : 1 ≤ q) (S : Finset E) {w : E → ℝ} (hw : ∀ y, 0 ≤ w y)
    (hX : IsCGField P X CX) (hY : IsCGField P' Y CY) (c : ℝ≥0)
    (hcov : ∀ y ∈ S, ∀ y' ∈ S, CX y y' ≤ CY y y' + c) :
    ∫ ω, riemannSum S w CX (X ω) ^ q ∂P ≤
      Real.exp (q * (q - 1) * c / 2) * ∫ ω, riemannSum S w CY (Y ω) ^ q ∂P' := by
  classical
  have hP := hX.isProbabilityMeasure
  have hP' := hY.isProbabilityMeasure
  set T := S.filter fun y => 0 < w y with hT
  simp_rw [riemannSum_filter_pos S hw]
  rcases isEmpty_or_nonempty T with hTe | hTne
  · have h0 : T = ∅ := Finset.eq_empty_of_forall_notMem fun y hy => hTe.false ⟨y, hy⟩
    rw [← hT, h0]
    simp [riemannSum, Real.zero_rpow (by linarith : q ≠ 0)]
  · simp_rw [← hT, riemannSum_eq_sum_coe]
    have hXv := hX.hasGaussianLaw_vec (fun i : T => (i : E))
    have hYv := hY.hasGaussianLaw_vec (fun i : T => (i : E))
    have h := LQGMetric.Kahane.kahane_rpow_le_add_const (Or.inr hq) (p := fun i : T => w i)
      (fun i => (Finset.mem_filter.1 i.2).2) hXv hYv (fun i => hX.centred i) (fun i => hY.centred i) c
      (fun i j => by
        rw [hX.cov_eq, hY.cov_eq]
        exact hcov i (Finset.mem_filter.1 i.2).1 j (Finset.mem_filter.1 j.2).1)
    simp only [hX.variance_eq, hY.variance_eq] at h
    exact h

/-- **Kahane's inequality for the Laplace transform of Riemann sums, covariance comparison up to `+c`** (Lemma L1B.1,
finite form): `E e^{−s R^X} ≤ E e^{−s e^{G − c/2} R^Y}` with `G ~ N(0, c)` independent of `Y`. -/
theorem kahane_riemannSum_laplace {s : ℝ} (hs : 0 ≤ s) (S : Finset E) {w : E → ℝ} (hw : ∀ y, 0 ≤ w y)
    (hX : IsCGField P X CX) (hY : IsCGField P' Y CY) (c : ℝ≥0)
    (hcov : ∀ y ∈ S, ∀ y' ∈ S, CX y y' ≤ CY y y' + c) :
    ∫ ω, Real.exp (-(s * riemannSum S w CX (X ω))) ∂P ≤
      ∫ z, Real.exp (-(s * (Real.exp (z.2 - c / 2) * riemannSum S w CY (Y z.1)))) ∂(P'.prod (gaussianReal 0 c)) := by
  classical
  have hP := hX.isProbabilityMeasure
  have hP' := hY.isProbabilityMeasure
  set T := S.filter fun y => 0 < w y with hT
  simp_rw [riemannSum_filter_pos S hw]
  rcases isEmpty_or_nonempty T with hTe | hTne
  · have h0 : T = ∅ := Finset.eq_empty_of_forall_notMem fun y hy => hTe.false ⟨y, hy⟩
    rw [← hT, h0]
    simp [riemannSum]
  · simp_rw [← hT, riemannSum_eq_sum_coe]
    have hXv := hX.hasGaussianLaw_vec (fun i : T => (i : E))
    have hYv := hY.hasGaussianLaw_vec (fun i : T => (i : E))
    have hYm : ∀ i : T, ∫ ω, Y ω i ∂P' = 0 := fun i => hY.centred i
    have hK := LQGMetric.Kahane.kahane_convexity (LQGMetric.DGMC.kahaneFun_exp_neg hs) (p := fun i : T => w i)
      (fun i => (Finset.mem_filter.1 i.2).2) hXv (LQGMetric.Kahane.hasGaussianLaw_shiftVec hYv c)
      (fun i => hX.centred i) (LQGMetric.Kahane.integral_shiftVec hYv hYm c)
      (fun i j => by
        rw [LQGMetric.Kahane.cov_shiftVec hYv hYm c, hX.cov_eq, hY.cov_eq]
        exact hcov i (Finset.mem_filter.1 i.2).1 j (Finset.mem_filter.1 j.2).1)
    simp only [hX.variance_eq] at hK
    refine hK.trans_eq ?_
    simp only [LQGMetric.Kahane.variance_shiftVec hYv hYm c]
    unfold LQGMetric.Kahane.shiftMeas
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [hY.variance_eq]
    congr 3
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [LQGMetric.Kahane.shiftVec]
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring

end Kahane

/-! ### Riemann selectors -/

section Selectors

variable [MetricSpace E]

theorem exists_dense_seq_of_isCompact {K : Set E} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ e : ℕ → E, (∀ n, e n ∈ K) ∧ K ⊆ closure (range e) := by
  obtain ⟨t, htK, htc, hKt⟩ := hK.isSeparable.exists_countable_dense_subset
  have htne : t.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have := hKt hx
    rw [h, closure_empty] at this
    exact this
  obtain ⟨e, rfl⟩ := htc.exists_eq_range htne
  exact ⟨e, fun n => htK ⟨n, rfl⟩, hKt⟩

variable [MeasurableSpace E] [OpensMeasurableSpace E]

theorem nearestPt_mem_range (e : ℕ → E) (N : ℕ) (x : E) : SimpleFunc.nearestPt e N x ∈ range e := by
  simp [SimpleFunc.nearestPt, SimpleFunc.map_apply]

theorem chaosMassAt_nearestPt (ν : Measure E) (C : E → E → ℝ) (e : ℕ → E) (N : ℕ) (x : E → ℝ) :
    chaosMassAt ν C (SimpleFunc.nearestPt e N) x =
      ∑ y ∈ (SimpleFunc.nearestPt e N).range,
        ENNReal.ofReal (wick C x y) * ν (SimpleFunc.nearestPt e N ⁻¹' {y}) := by
  unfold chaosMassAt
  have : (fun t => ENNReal.ofReal (wick C x (SimpleFunc.nearestPt e N t))) =
      ⇑((SimpleFunc.nearestPt e N).map fun y => ENNReal.ofReal (wick C x y)) := by
    rw [SimpleFunc.coe_map]; rfl
  rw [this, SimpleFunc.lintegral_eq_lintegral, SimpleFunc.map_lintegral]

theorem toReal_chaosMassAt_nearestPt (ν : Measure E) [IsFiniteMeasure ν] (C : E → E → ℝ) (e : ℕ → E) (N : ℕ)
    (x : E → ℝ) :
    (chaosMassAt ν C (SimpleFunc.nearestPt e N) x).toReal =
      riemannSum (SimpleFunc.nearestPt e N).range (fun y => ν.real (SimpleFunc.nearestPt e N ⁻¹' {y})) C x := by
  rw [chaosMassAt_nearestPt, ENNReal.toReal_sum]
  · unfold riemannSum
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (wick_pos _ _).le, mul_comm]
    rfl
  · intro y _
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

end Selectors

end LBMHigherDim
