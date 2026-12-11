import PositiveQMetric.S04.B_17Arithmetic
import PositiveQMetric.S04.B_17Quantile

/-!
# Simultaneous point-envelope chains (SV-04.17)

Lemma 4.5 / (4.12), paper lines 1133--1144 and 1173--1178, PDF pp. 21--22.
The unproved predecessors are explicitly named in `B_Inputs`, as authorized
by PR-SV-04-B. The terminal convolution field is retained, as allowed by the
blueprint. The sharp specialization is the single sum in (4.12).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PositiveQMetric

/-- Deterministic normalization of the raw sum and its actual terminal term. -/
theorem s04_normalize_raw_chain
    (A b : ℕ → ℝ) (ξ Q η ε C K L : ℝ) (a : ℕ)
    (hA : ∀ n, 0 < A n) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hb : ∀ j, b j ≤ K * A j) (hK0 : (A 0)⁻¹ ≤ K)
    (habs : ∀ k : ℕ, (1 + (k : ℝ)) ^ a * (2 : ℝ) ^ (-(ξ * Q - η) * k) ≤
      L * (2 : ℝ) ^ (-(ξ * Q - ε) * k))
    (f : ℕ → ℝ) (g : ℝ) (hf : ∀ k, 0 ≤ f k) (hg : 0 ≤ g)
    {m n : ℕ} :
    (C * ∑ k ∈ Finset.Ico m n, (1 + (k : ℝ)) ^ a * rscale k * b (n - k) * f k +
      C * (1 + (n : ℝ)) ^ a * rscale n * g) /
        pointMomentEnvelope A (1 - ξ * Q) η n ≤
      C * K * L * (∑ k ∈ Finset.Ico m n,
        (2 : ℝ) ^ (-(ξ * Q - ε) * k) * f k +
          (2 : ℝ) ^ (-(ξ * Q - ε) * n) * g) := by
  let B := pointMomentEnvelope A (1 - ξ * Q) η n
  have hB : 0 < B := pointMomentEnvelope_pos A (1 - ξ * Q) η hA n
  have hedge (k : ℕ) (hk : k ∈ Finset.Ico m n) :
      (1 + (k : ℝ)) ^ a * rscale k * b (n - k) * f k / B ≤
        K * L * ((2 : ℝ) ^ (-(ξ * Q - ε) * k) * f k) := by
    have hkn : k ≤ n := (Finset.mem_Ico.mp hk).2.le
    have he := s04_pointEnvelope_edge_coefficient A ξ Q η hA hkn
    calc
      _ ≤ (1 + (k : ℝ)) ^ a * rscale k * (K * A (n - k)) * f k / B := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hb (n - k))
              (mul_nonneg (by positivity) (rscale_pos k).le)) (hf k)) hB.le
      _ = K * f k * ((1 + (k : ℝ)) ^ a * (rscale k * A (n - k) / B)) := by ring
      _ ≤ K * f k * ((1 + (k : ℝ)) ^ a * (2 : ℝ) ^ (-(ξ * Q - η) * k)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left he (by positivity)) (mul_nonneg hK (hf k))
      _ ≤ K * f k * (L * (2 : ℝ) ^ (-(ξ * Q - ε) * k)) :=
        mul_le_mul_of_nonneg_left (habs k) (mul_nonneg hK (hf k))
      _ = _ := by ring
  have hterm : (1 + (n : ℝ)) ^ a * rscale n * g / B ≤
      K * L * ((2 : ℝ) ^ (-(ξ * Q - ε) * n) * g) := by
    have he := (s04_pointEnvelope_terminal_coefficient A ξ Q η hA n).trans
      (mul_le_mul_of_nonneg_right hK0 (by positivity))
    calc
      _ = g * ((1 + (n : ℝ)) ^ a * (rscale n / B)) := by ring
      _ ≤ g * ((1 + (n : ℝ)) ^ a *
          (K * (2 : ℝ) ^ (-(ξ * Q - η) * n))) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left he (by positivity)) hg
      _ = K * g * ((1 + (n : ℝ)) ^ a * (2 : ℝ) ^ (-(ξ * Q - η) * n)) := by ring
      _ ≤ K * g * (L * (2 : ℝ) ^ (-(ξ * Q - ε) * n)) :=
        mul_le_mul_of_nonneg_left (habs n) (mul_nonneg hK hg)
      _ = _ := by ring
  calc
    _ = C * (∑ k ∈ Finset.Ico m n,
          (1 + (k : ℝ)) ^ a * rscale k * b (n - k) * f k / B) +
        C * ((1 + (n : ℝ)) ^ a * rscale n * g / B) := by
      rw [← Finset.sum_div]
      ring
    _ ≤ C * (∑ k ∈ Finset.Ico m n,
        K * L * ((2 : ℝ) ^ (-(ξ * Q - ε) * k) * f k)) +
        C * (K * L * ((2 : ℝ) ^ (-(ξ * Q - ε) * n) * g)) :=
      add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hedge) hC)
        (mul_le_mul_of_nonneg_left hterm hC)
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- The two-endpoint tube is exactly the union of the individual endpoint tubes. -/
theorem s04_tube_pair {d : ℕ} (A : ℝ) (k : ℕ) (x y : Space d) :
    tube A k ({x, y} : Set (Space d)) = tube A k {x} ∪ tube A k {y} := by
  have hpair : ({x, y} : Set (Space d)) = {x} ∪ {y} := by ext z; simp [or_comm]
  simp only [hpair, tube, image_union, Metric.cthickening_union]
  ext z
  simp only [mem_setOf_eq, mem_union]
  tauto

/-- SV-04.17 / (4.12), with the permitted exact terminal field in the
convolution model. The finite moment maximum is the literal (4.11) maximum.
The events precede all endpoint and open-domain quantifiers. The two named
inputs are the unfinished raw construction and SV-04.15, respectively.
-/
theorem simultaneous_pointEnvelope_chain {d : ℕ} (hd : 3 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ Q : ℝ) (H Y : ℕ → Ω → C(Space d, ℝ)) (hY : ∀ n, Measurable (Y n))
    (W : Set (Space d)) (C₀ : ℝ)
    (G : Finset (Space d × Space d × Set (Space d))) (hG : G.Nonempty)
    (href : (0, HigherDimLFPP.e₁ d, HigherDimLFPP.cube d) ∈ G)
    (hraw : SV03RawSuccessiveMeshInput P ξ H Y W C₀)
    (hmom : SV04PointMomentsInput P ξ Q Y G)
    {p ε : ℝ} (hp : 0 < p) (hpQ : p < 2 * Q / ξ) (hε : 0 < ε) :
    ∃ η₀ > 0, ∀ η : ℝ, 0 < η → η < η₀ →
      ∃ C > 0, ∃ A > 0, ∃ E : ℕ → ℕ → Set Ω,
        (∀ m n, MeasurableSet (E m n)) ∧
        Tendsto (fun m : ℕ => ⨆ n : {n : ℕ // m ≤ n}, P (E m n)ᶜ) atTop (𝓝 0) ∧
        (∀ m n, m ≤ n → ∀ ω ∈ E m n,
          ∀ x ∈ W, ∀ y ∈ W, ∀ U : Set (Space d), IsOpen U →
          maxDistance x y ≤ C₀ * rscale m →
          (∀ k ∈ Finset.Icc m n, (tube A k {x} ∪ tube A k {y}) ⊆ U ∩ W) →
          weightedDistanceIn ξ (Y n ω) U x y /
            ENNReal.ofReal (pointMomentEnvelope (s04PointMomentMaximum P ξ Y p G hG)
              (1 - ξ * Q) η n) ≤ ENNReal.ofReal
            (C * (∑ k ∈ Finset.Ico m n,
              (2 : ℝ) ^ (-(ξ * Q - ε) * k) * Real.exp
                (ξ * sSup ((H k ω) '' (tube A k {x} ∪ tube A k {y}))) +
              (2 : ℝ) ^ (-(ξ * Q - ε) * n) * Real.exp
                (ξ * sSup ((Y n ω) '' (tube A n {x} ∪ tube A n {y})))))) := by
  obtain ⟨q₀, C, c, A, hq₀, hq₀1, hC, hc, hA, hmesh⟩ := hraw
  let q : ℝ := (q₀ + 1) / 2
  have hq0 : 0 < q := by dsimp [q]; linarith
  have hq1 : q < 1 := by dsimp [q]; linarith
  have hq₀q : q₀ < q := by dsimp [q]; linarith
  obtain ⟨E, hE, hfail, hbudget⟩ := hmesh q hq₀q hq1
  let M : ℕ → ℝ := s04PointMomentMaximum P ξ Y p G hG
  have hM : ∀ n, 0 < M n :=
    s04_pointMomentMaximum_pos hd P ξ Q Y hY G hG href hmom hp hpQ
  let K : ℝ := max (((1 - q) ^ (1 / p))⁻¹) ((M 0)⁻¹)
  have hK : 0 < K := lt_of_lt_of_le (inv_pos.mpr (hM 0)) (le_max_right _ _)
  have hK0 : (M 0)⁻¹ ≤ K := le_max_right _ _
  have hb : ∀ j, pointQuantile P Y ξ q j ≤ K * M j := by
    intro j
    exact (s04_pointQuantile_le_momentMaximum hd P ξ Q Y hY G hG href hmom hp hpQ
      hq0 hq1 j).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hM j).le)
  obtain ⟨L, hL, habs⟩ := s04_chain_polynomial_absorption (2 * d) hε
  refine ⟨ε / 4, by linarith, fun η _ hη =>
    ⟨C * K * L, mul_pos (mul_pos hC hK) hL, A, hA, E, hE,
      s04_uniform_mesh_failure_tendsto_zero P E d C hc hfail, ?_⟩⟩
  intro m n hmn ω hω x _ y _ U hU hxy hfit
  have hS : Bornology.IsBounded ({x, y} : Set (Space d)) :=
    ((Set.finite_singleton y).insert x).isBounded
  have hfit' : ∀ k ∈ Finset.Icc m n, tube A k ({x, y} : Set (Space d)) ⊆ U ∩ W := by
    simpa only [s04_tube_pair] using hfit
  have hroute := hbudget m n hmn ω hω m le_rfl hmn {x, y} U hU
    ⟨x, by simp⟩ hS hfit' x (by simp) y (by simp) hxy
  have hB := pointMomentEnvelope_pos M (1 - ξ * Q) η hM n
  have hnorm := s04_normalize_raw_chain M (pointQuantile P Y ξ q) ξ Q η ε C K L (2 * d)
    hM hC.le hK.le hb hK0 (habs η hη (ξ * Q))
    (fun k => Real.exp (ξ * tubeSup (H k ω) A k {x, y}))
    (Real.exp (ξ * tubeSup (Y n ω) A n {x, y}))
    (fun k => (Real.exp_pos _).le) (Real.exp_pos _).le (m := m) (n := n)
  calc
    _ ≤ ENNReal.ofReal
        (C * ∑ k ∈ Finset.Ico m n, (1 + (k : ℝ)) ^ (2 * d) * rscale k *
          pointQuantile P Y ξ q (n - k) * Real.exp (ξ * tubeSup (H k ω) A k {x, y}) +
          C * (1 + (n : ℝ)) ^ (2 * d) * rscale n *
            Real.exp (ξ * tubeSup (Y n ω) A n {x, y})) /
        ENNReal.ofReal (pointMomentEnvelope M (1 - ξ * Q) η n) := by gcongr
    _ = ENNReal.ofReal
        ((C * ∑ k ∈ Finset.Ico m n, (1 + (k : ℝ)) ^ (2 * d) * rscale k *
          pointQuantile P Y ξ q (n - k) * Real.exp (ξ * tubeSup (H k ω) A k {x, y}) +
          C * (1 + (n : ℝ)) ^ (2 * d) * rscale n *
            Real.exp (ξ * tubeSup (Y n ω) A n {x, y})) /
          pointMomentEnvelope M (1 - ξ * Q) η n) :=
      (ENNReal.ofReal_div_of_pos hB).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by simpa only [tubeSup, s04_tube_pair] using hnorm)

/-- The sharp model gives exactly the single sum, through `k=n`, in (4.12). -/
theorem simultaneous_sharp_pointEnvelope_chain {d : ℕ} (hd : 3 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ Q : ℝ) (H : ℕ → Ω → C(Space d, ℝ)) (hH : ∀ n, Measurable (H n))
    (W : Set (Space d)) (C₀ : ℝ)
    (G : Finset (Space d × Space d × Set (Space d))) (hG : G.Nonempty)
    (href : (0, HigherDimLFPP.e₁ d, HigherDimLFPP.cube d) ∈ G)
    (hraw : SV03RawSuccessiveMeshInput P ξ H H W C₀)
    (hmom : SV04PointMomentsInput P ξ Q H G)
    {p ε : ℝ} (hp : 0 < p) (hpQ : p < 2 * Q / ξ) (hε : 0 < ε) :
    ∃ η₀ > 0, ∀ η : ℝ, 0 < η → η < η₀ →
      ∃ C > 0, ∃ A > 0, ∃ E : ℕ → ℕ → Set Ω,
        (∀ m n, MeasurableSet (E m n)) ∧
        Tendsto (fun m : ℕ => ⨆ n : {n : ℕ // m ≤ n}, P (E m n)ᶜ) atTop (𝓝 0) ∧
        (∀ m n, m ≤ n → ∀ ω ∈ E m n,
          ∀ x ∈ W, ∀ y ∈ W, ∀ U : Set (Space d), IsOpen U →
          maxDistance x y ≤ C₀ * rscale m →
          (∀ k ∈ Finset.Icc m n, (tube A k {x} ∪ tube A k {y}) ⊆ U ∩ W) →
          weightedDistanceIn ξ (H n ω) U x y /
            ENNReal.ofReal (pointMomentEnvelope (s04PointMomentMaximum P ξ H p G hG)
              (1 - ξ * Q) η n) ≤ ENNReal.ofReal
            (C * ∑ k ∈ Finset.Icc m n,
              (2 : ℝ) ^ (-(ξ * Q - ε) * k) * Real.exp
                (ξ * sSup ((H k ω) '' (tube A k {x} ∪ tube A k {y}))))) := by
  obtain ⟨η₀, hη₀, h⟩ :=
    simultaneous_pointEnvelope_chain hd P ξ Q H H hH W C₀ G hG href hraw hmom hp hpQ hε
  refine ⟨η₀, hη₀, fun η hη hη₀' => ?_⟩
  obtain ⟨C, hC, A, hA, E, hE, hfail, hbound⟩ := h η hη hη₀'
  refine ⟨C, hC, A, hA, E, hE, hfail, ?_⟩
  intro m n hmn ω hω x hx y hy U hU hxy hfit
  have hbound' := hbound m n hmn ω hω x hx y hy U hU hxy hfit
  have hsum (f : ℕ → ℝ) : (∑ k ∈ Finset.Ico m n, f k) + f n =
      ∑ k ∈ Finset.Icc m n, f k := by
    rw [← Finset.sum_Ico_succ_top hmn, Finset.Ico_add_one_right_eq_Icc]
  simpa only [hsum] using hbound'

end PositiveQMetric

#print axioms PositiveQMetric.s04_normalize_raw_chain
#print axioms PositiveQMetric.simultaneous_pointEnvelope_chain
#print axioms PositiveQMetric.simultaneous_sharp_pointEnvelope_chain
