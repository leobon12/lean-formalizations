import PositiveQMetric.S04.B_17
import PositiveQMetric.S07.PointMoments

/-!
# SV-07.8, part 1: the simultaneous raw chain in combined-envelope units

Paper Lemma 7.2, the last sentence of its proof (text lines 1553–1556,
PDF p. 29): "the same raw-chain events remain valid" with `B` (7.1) in
place of the point envelope (4.11). This is the explicit re-run of the
SV-04.17 normalization with the new thresholds (XR-1 contract for
SV-07.8: "MATCH by the explicit re-run with new thresholds, not a
definitional substitution"). The raw chain itself is Proposition 3.3
(`SV03RawSuccessiveMeshInput`, defined by PR-SV-04-B in `S04/B_Inputs`).
Markov gives `bⱼ ≤ (1-q)^{-1/p} Aⱼ ≤ (1-q)^{-1/p} Bⱼ`, and the upper B
ratio (7.3) normalizes each edge coefficient; polynomial factors are
absorbed in a smaller slack. The terminal term keeps the model field `Yₙ`
(the convolution residual is explicit).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PositiveQMetric

/-- Deterministic normalization of the raw sum and its terminal term by a
combined envelope satisfying the upper ratio (7.3). -/
theorem normalize_raw_chain_combined
    (B b : ℕ → ℝ) (ξ Q δ ε C Kb K L : ℝ) (a : ℕ)
    (hB : ∀ n, 0 < B n) (hC : 0 ≤ C) (hKb : 0 ≤ Kb) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hb : ∀ j, b j ≤ Kb * B j)
    (hratio : ∀ t k : ℕ, B t / B (t+k) ≤ K * pow2 ((1-ξ*Q+δ)*k))
    (habs : ∀ k : ℕ, (1 + (k : ℝ)) ^ a * (2 : ℝ) ^ (-(ξ * Q - δ) * k) ≤
      L * (2 : ℝ) ^ (-(ξ * Q - ε) * k))
    (f : ℕ → ℝ) (g : ℝ) (hf : ∀ k, 0 ≤ f k) (hg : 0 ≤ g) {m n : ℕ} :
    (C * ∑ k ∈ Finset.Ico m n, (1 + (k : ℝ)) ^ a * rscale k * b (n - k) * f k +
      C * (1 + (n : ℝ)) ^ a * rscale n * g) / B n ≤
      C * max (Kb * K) (K / B 0) * L * (∑ k ∈ Finset.Ico m n,
        (2 : ℝ) ^ (-(ξ * Q - ε) * k) * f k +
          (2 : ℝ) ^ (-(ξ * Q - ε) * n) * g) := by
  set M : ℝ := max (Kb * K) (K / B 0) with hM
  have hM0 : 0 ≤ M := (mul_nonneg hKb hK).trans (le_max_left _ _)
  have hedge (k : ℕ) (hk : k ∈ Finset.Ico m n) :
      (1 + (k : ℝ)) ^ a * rscale k * b (n - k) * f k / B n ≤
        M * L * ((2 : ℝ) ^ (-(ξ * Q - ε) * k) * f k) := by
    have hkn : k ≤ n := (Finset.mem_Ico.mp hk).2.le
    have he := normalized_raw_chain_coefficient hB hKb hb hratio hkn
    have he' : rscale k * b (n - k) / B n ≤ M * (2 : ℝ) ^ (-(ξ * Q - δ) * k) :=
      he.trans (by
        rw [pow2]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    calc
      _ = f k * (1 + (k : ℝ)) ^ a * (rscale k * b (n - k) / B n) := by ring
      _ ≤ f k * (1 + (k : ℝ)) ^ a * (M * (2 : ℝ) ^ (-(ξ * Q - δ) * k)) :=
        mul_le_mul_of_nonneg_left he' (mul_nonneg (hf k) (by positivity))
      _ = f k * M * ((1 + (k : ℝ)) ^ a * (2 : ℝ) ^ (-(ξ * Q - δ) * k)) := by ring
      _ ≤ f k * M * (L * (2 : ℝ) ^ (-(ξ * Q - ε) * k)) :=
        mul_le_mul_of_nonneg_left (habs k) (mul_nonneg (hf k) hM0)
      _ = _ := by ring
  have hterm : (1 + (n : ℝ)) ^ a * rscale n * g / B n ≤
      M * L * ((2 : ℝ) ^ (-(ξ * Q - ε) * n) * g) := by
    have he := normalized_terminal_chain_coefficient hB hratio n
    have he' : rscale n / B n ≤ M * (2 : ℝ) ^ (-(ξ * Q - δ) * n) :=
      he.trans (by
        rw [pow2]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    calc
      _ = g * (1 + (n : ℝ)) ^ a * (rscale n / B n) := by ring
      _ ≤ g * (1 + (n : ℝ)) ^ a * (M * (2 : ℝ) ^ (-(ξ * Q - δ) * n)) :=
        mul_le_mul_of_nonneg_left he' (mul_nonneg hg (by positivity))
      _ = g * M * ((1 + (n : ℝ)) ^ a * (2 : ℝ) ^ (-(ξ * Q - δ) * n)) := by ring
      _ ≤ g * M * (L * (2 : ℝ) ^ (-(ξ * Q - ε) * n)) :=
        mul_le_mul_of_nonneg_left (habs n) (mul_nonneg hg hM0)
      _ = _ := by ring
  calc
    _ = C * (∑ k ∈ Finset.Ico m n,
          (1 + (k : ℝ)) ^ a * rscale k * b (n - k) * f k / B n) +
        C * ((1 + (n : ℝ)) ^ a * rscale n * g / B n) := by
      rw [← Finset.sum_div]
      ring
    _ ≤ C * (∑ k ∈ Finset.Ico m n,
        M * L * ((2 : ℝ) ^ (-(ξ * Q - ε) * k) * f k)) +
        C * (M * L * ((2 : ℝ) ^ (-(ξ * Q - ε) * n) * g)) :=
      add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hedge) hC)
        (mul_le_mul_of_nonneg_left hterm hC)
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- **SV-07.8, raw-chain output**: for every slack `ε > 0` there are
constants `C, A` and events `E_{m,n}` whose failure tends to zero uniformly
in `n ≥ m`, on which, simultaneously for all (deterministic or
outcome-selected) `x,y ∈ W` with `|x-y|_∞ ≤ C₀ 2^{-m}` and every open `U`
containing the tubes,
`Dₙ(x,y;U)/Bₙ ≤ C [Σ_{k=m}^{n-1} 2^{-(ξQ-ε)k} e^{ξ sup H_k} + 2^{-(ξQ-ε)n} e^{ξ sup Yₙ}]`,
with `B` the combined envelope (7.1) built from the actual reference
moment and any positive crossing envelope satisfying (7.3). -/
theorem combinedEnvelope_raw_chain {d : ℕ} (hd : 3 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ Q p : ℝ) (hp : 0 < p) (H Y : ℕ → Ω → C(Space d, ℝ)) (hY : ∀ n, Measurable (Y n))
    (W : Set (Space d)) (C₀ : ℝ)
    (hraw : SV03RawSuccessiveMeshInput P ξ H Y W C₀)
    (hMoment : S06ReferenceMomentInput P (fun n x ω => Y n ω x) ξ p Q)
    (Cenv : ℕ → ℝ) (hCenv : ∀ n, 0 < Cenv n)
    (hratio : ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 ≤ K ∧ ∀ t k : ℕ,
      combinedEnvelope (referencePointMoment P ξ p (fun n x ω => Y n ω x)) Cenv t /
        combinedEnvelope (referencePointMoment P ξ p (fun n x ω => Y n ω x)) Cenv (t+k) ≤
          K * pow2 ((1-ξ*Q+δ)*k))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∃ A > 0, ∃ E : ℕ → ℕ → Set Ω,
      (∀ m n, MeasurableSet (E m n)) ∧
      Tendsto (fun m : ℕ => ⨆ n : {n : ℕ // m ≤ n}, P (E m n)ᶜ) atTop (𝓝 0) ∧
      (∀ m n, m ≤ n → ∀ ω ∈ E m n,
        ∀ x ∈ W, ∀ y ∈ W, ∀ U : Set (Space d), IsOpen U →
        maxDistance x y ≤ C₀ * rscale m →
        (∀ k ∈ Finset.Icc m n, (tube A k {x} ∪ tube A k {y}) ⊆ U ∩ W) →
        weightedDistanceIn ξ (Y n ω) U x y /
          ENNReal.ofReal (combinedEnvelope
            (referencePointMoment P ξ p (fun n x ω => Y n ω x)) Cenv n) ≤ ENNReal.ofReal
          (C * (∑ k ∈ Finset.Ico m n,
            (2 : ℝ) ^ (-(ξ * Q - ε) * k) * Real.exp
              (ξ * sSup ((H k ω) '' (tube A k {x} ∪ tube A k {y}))) +
            (2 : ℝ) ^ (-(ξ * Q - ε) * n) * Real.exp
              (ξ * sSup ((Y n ω) '' (tube A n {x} ∪ tube A n {y})))))) := by
  set B : ℕ → ℝ := combinedEnvelope (referencePointMoment P ξ p (fun n x ω => Y n ω x)) Cenv
    with hBdef
  have hBpos : ∀ n, 0 < B n := combinedEnvelope_pos hCenv
  obtain ⟨q₀, C, c, A, hq₀, hq₀1, hC, hc, hA, hmesh⟩ := hraw
  set q : ℝ := (q₀ + 1) / 2 with hqdef
  have hq0 : 0 < q := by rw [hqdef]; linarith
  have hq1 : q < 1 := by rw [hqdef]; linarith
  have hq₀q : q₀ < q := by rw [hqdef]; linarith
  obtain ⟨E, hE, hfail, hbudget⟩ := hmesh q hq₀q hq1
  set Kb : ℝ := ((1 - q) ^ (1 / p))⁻¹ with hKbdef
  have hKb : 0 ≤ Kb := by
    rw [hKbdef]; exact (inv_pos.mpr (Real.rpow_pos_of_pos (sub_pos.mpr hq1) _)).le
  have hb : ∀ j, pointQuantile P Y ξ q j ≤ Kb * B j := fun j =>
    pointQuantile_le_combinedEnvelope hd Y hY hp hq0 hq1 hMoment hCenv j
  obtain ⟨L, hL, habs⟩ := s04_chain_polynomial_absorption (2 * d) hε
  obtain ⟨K, hK, hrat⟩ := hratio (ε / 8) (by linarith)
  refine ⟨C * max (Kb * K) (K / B 0) * L, ?_, A, hA, E, hE,
    s04_uniform_mesh_failure_tendsto_zero P E d C hc hfail, ?_⟩
  · have hKpos : 0 < K := by
      have h6 := hrat 0 0
      rw [Nat.add_zero, div_self (hBpos 0).ne', Nat.cast_zero, mul_zero, pow2_zero,
        mul_one] at h6
      linarith
    have hKb' : 0 < Kb := by
      rw [hKbdef]; exact inv_pos.mpr (Real.rpow_pos_of_pos (sub_pos.mpr hq1) _)
    exact mul_pos (mul_pos hC (lt_of_lt_of_le (mul_pos hKb' hKpos) (le_max_left _ _))) hL
  intro m n hmn ω hω x _ y _ U hU hxy hfit
  have hS : Bornology.IsBounded ({x, y} : Set (Space d)) :=
    ((Set.finite_singleton y).insert x).isBounded
  have hfit' : ∀ k ∈ Finset.Icc m n, tube A k ({x, y} : Set (Space d)) ⊆ U ∩ W := by
    simpa only [s04_tube_pair] using hfit
  have hroute := hbudget m n hmn ω hω m le_rfl hmn {x, y} U hU
    ⟨x, by simp⟩ hS hfit' x (by simp) y (by simp) hxy
  have hB := hBpos n
  have hnorm := normalize_raw_chain_combined B (pointQuantile P Y ξ q) ξ Q (ε / 8) ε C Kb K L
    (2 * d) hBpos hC.le hKb hK hL.le hb hrat (fun k => habs (ε / 8) (by linarith) (ξ * Q) k)
    (fun k => Real.exp (ξ * tubeSup (H k ω) A k {x, y}))
    (Real.exp (ξ * tubeSup (Y n ω) A n {x, y}))
    (fun k => (Real.exp_pos _).le) (Real.exp_pos _).le (m := m) (n := n)
  calc
    _ ≤ ENNReal.ofReal
        (C * ∑ k ∈ Finset.Ico m n, (1 + (k : ℝ)) ^ (2 * d) * rscale k *
          pointQuantile P Y ξ q (n - k) * Real.exp (ξ * tubeSup (H k ω) A k {x, y}) +
          C * (1 + (n : ℝ)) ^ (2 * d) * rscale n *
            Real.exp (ξ * tubeSup (Y n ω) A n {x, y})) /
        ENNReal.ofReal (B n) := by gcongr
    _ = ENNReal.ofReal
        ((C * ∑ k ∈ Finset.Ico m n, (1 + (k : ℝ)) ^ (2 * d) * rscale k *
          pointQuantile P Y ξ q (n - k) * Real.exp (ξ * tubeSup (H k ω) A k {x, y}) +
          C * (1 + (n : ℝ)) ^ (2 * d) * rscale n *
            Real.exp (ξ * tubeSup (Y n ω) A n {x, y})) / B n) :=
      (ENNReal.ofReal_div_of_pos hB).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by simpa only [tubeSup, s04_tube_pair] using hnorm)

end PositiveQMetric

#print axioms PositiveQMetric.normalize_raw_chain_combined
#print axioms PositiveQMetric.combinedEnvelope_raw_chain
