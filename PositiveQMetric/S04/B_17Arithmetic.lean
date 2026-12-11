import PositiveQMetric.S04.PointEnvelope
import PositiveQMetric.S03.Summability
import PositiveQMetric.S03.Inputs
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Normalizing the simultaneous endpoint chains (SV-04.17)

Lemma 4.5 / (4.12), paper lines 1173--1178. These numerical lemmas use
the already checked envelope of (4.11); no new normalizer is introduced.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology

namespace PositiveQMetric

/-- Any fixed polynomial can be absorbed into an arbitrarily small dyadic slack. -/
theorem s04_polynomial_le_dyadic (a : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ k : ℕ, (1 + (k : ℝ)) ^ a ≤ C * (2 : ℝ) ^ (δ * k) := by
  have hs := summable_surface_connection (ξ := 1) (Q := δ) (a := 0)
    zero_lt_one hδ (Nat.cast_nonneg a)
  simp only [sub_zero, one_mul, neg_mul, Real.rpow_natCast] at hs
  let f : ℕ → ℝ := fun k => (1 + (k : ℝ)) ^ a * (2 : ℝ) ^ (-(δ * k))
  have hf : ∀ k, 0 ≤ f k := fun k => by dsimp [f]; positivity
  refine ⟨(∑' k, f k) + 1, by positivity, fun k => ?_⟩
  have h : f k ≤ (∑' j, f j) + 1 :=
    (hs.le_tsum k (fun j _ => hf j)).trans (by linarith)
  dsimp [f] at h ⊢
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← div_eq_mul_inv] at h
  exact (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ (δ * k))).mp h

/-- The level-`k` edge coefficient, after division by the point-only envelope. -/
theorem s04_pointEnvelope_edge_coefficient (A : ℕ → ℝ) (ξ Q η : ℝ)
    (hA : ∀ n, 0 < A n) {n k : ℕ} (hkn : k ≤ n) :
    rscale k * A (n - k) / pointMomentEnvelope A (1 - ξ * Q) η n ≤
      (2 : ℝ) ^ (-(ξ * Q - η) * k) := by
  have hB := pointMomentEnvelope_pos A (1 - ξ * Q) η hA n
  have hr : A (n - k) / pointMomentEnvelope A (1 - ξ * Q) η n ≤
      (2 : ℝ) ^ ((1 - ξ * Q + η) * k) :=
    (div_le_div_of_nonneg_right
      (le_pointMomentEnvelope A (1 - ξ * Q) η (n - k)) hB.le).trans
        (pointMomentEnvelope_ratio A (1 - ξ * Q) η hA hkn)
  calc
    _ = rscale k * (A (n - k) / pointMomentEnvelope A (1 - ξ * Q) η n) := by ring
    _ ≤ rscale k * (2 : ℝ) ^ ((1 - ξ * Q + η) * k) :=
      mul_le_mul_of_nonneg_left hr (rscale_pos k).le
    _ = _ := by
      rw [rscale, ← Real.rpow_natCast, ← Real.rpow_neg_one,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring

/-- The terminal segment uses the candidate `j=0`, including cutoff zero. -/
theorem s04_pointEnvelope_terminal_coefficient (A : ℕ → ℝ) (ξ Q η : ℝ)
    (hA : ∀ n, 0 < A n) (n : ℕ) :
    rscale n / pointMomentEnvelope A (1 - ξ * Q) η n ≤
      (A 0)⁻¹ * (2 : ℝ) ^ (-(ξ * Q - η) * n) := by
  have h := s04_pointEnvelope_edge_coefficient A ξ Q η hA (n := n) le_rfl
  simp only [Nat.sub_self] at h
  have h' := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (hA 0).le)
  calc
    _ = (A 0)⁻¹ * (rscale n * A 0 / pointMomentEnvelope A (1 - ξ * Q) η n) := by
      field_simp [(hA 0).ne']
    _ ≤ _ := h'

/-- A polynomial edge-count factor uses only the prescribed epsilon slack. -/
theorem s04_chain_polynomial_absorption (a : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L > 0, ∀ η : ℝ, η < ε / 4 → ∀ (s : ℝ) (k : ℕ),
      (1 + (k : ℝ)) ^ a * (2 : ℝ) ^ (-(s - η) * k) ≤
        L * (2 : ℝ) ^ (-(s - ε) * k) := by
  obtain ⟨L, hL, hpoly⟩ := s04_polynomial_le_dyadic a (half_pos hε)
  refine ⟨L, hL, fun η hη s k => ?_⟩
  calc
    _ ≤ (L * (2 : ℝ) ^ (ε / 2 * k)) * (2 : ℝ) ^ (-(s - η) * k) :=
      mul_le_mul_of_nonneg_right (hpoly k) (by positivity)
    _ = L * (2 : ℝ) ^ ((ε / 2 - (s - η)) * k) := by
      rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (mul_le_mul_of_nonneg_right (by linarith : ε / 2 - (s - η) ≤ -(s - ε))
          (Nat.cast_nonneg k))) hL.le

/-- The literal mesh-failure majorant (3.4) is summable in the depth. -/
theorem s04_summable_mesh_failure (d : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable (fun k : ℕ => (2 : ℝ) ^ (d * k) *
      Real.exp (-c * (1 + (k : ℝ)) ^ 2)) := by
  apply Real.summable_exp_neg_nat.of_norm_bounded_eventually_nat
  have hlarge : ∀ᶠ k : ℕ in atTop,
      ((d : ℝ) * Real.log 2 + 1) / c ≤ (k : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hlarge] with k hk
  rw [Real.norm_eq_abs, abs_of_pos (by positivity), ← Real.rpow_natCast,
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hck : (d : ℝ) * Real.log 2 + 1 ≤ c * (k : ℝ) := by
    have := (div_le_iff₀ hc).mp hk
    linarith
  have hmul := mul_le_mul_of_nonneg_right hck (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  push_cast
  nlinarith [show (0 : ℝ) ≤ k by positivity]

/-- The supremum over all later cutoffs tends to zero, directly from (3.4).
There is no intersection of endpoint-dependent exceptional events. -/
theorem s04_uniform_mesh_failure_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (E : ℕ → ℕ → Set Ω) (d : ℕ) (C : ℝ)
    {c : ℝ} (hc : 0 < c)
    (hfail : ∀ m n, m ≤ n → P (E m n)ᶜ ≤ ENNReal.ofReal C *
      ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (d * (k + (m - 1))) *
        Real.exp (-c * (1 + ((k + (m - 1) : ℕ) : ℝ)) ^ 2))) :
    Tendsto (fun m : ℕ => ⨆ n : {n : ℕ // m ≤ n}, P (E m n)ᶜ) atTop (𝓝 0) := by
  have htail := (ENNReal.tendsto_sum_nat_add
    (fun k : ℕ => ENNReal.ofReal ((2 : ℝ) ^ (d * k) *
      Real.exp (-c * (1 + (k : ℝ)) ^ 2)))
    (s04_summable_mesh_failure d hc).tsum_ofReal_ne_top).comp (tendsto_sub_atTop_nat 1)
  have hlim := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) htail
    (Or.inr ENNReal.ofReal_ne_top)
  simp only [mul_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => bot_le) (fun m => iSup_le fun n => hfail m n n.2)

end PositiveQMetric

#print axioms PositiveQMetric.s04_pointEnvelope_edge_coefficient
#print axioms PositiveQMetric.s04_pointEnvelope_terminal_coefficient
#print axioms PositiveQMetric.s04_chain_polynomial_absorption
#print axioms PositiveQMetric.s04_uniform_mesh_failure_tendsto_zero
