import LFPPSmallDisorder.Hess.RMT.Stein
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Moments.Variance

/-!
# H5b / HR5 — the second moment of `A` and its Markov tail (replaces `HESS:RM5` on the headline route)

Packet P-LS-H5b (ruling LS14). `A(ζ) = blockA m M σ t (goeBlocks m M ζ)` with `ζ ∼ stdCoord (Fin M × Fin m × Fin m)`.
The edge-count argument (EdgeCount.lean) only needs that `‖A‖_F² ≤ K n` (`n = m M`) with probability `≥ 3/4` for a fixed
`K`, which follows from the second moment (no operator-norm tail):

* `frob_blockA_goeBlocks_le`: `‖A‖_F² ≤ (4σ²/m) |ζ|² + 8 t² M n` pointwise;
* `integral_frob_blockA_goeBlocks_le`: `E ‖A‖_F² ≤ n (4σ² + 8t²M)` (from `integral_sumSq_stdCoord`: `E|ζ|² = card`);
* `measureReal_frob_blockA_goeBlocks_ge_le`: `P(‖A‖_F² ≥ K n) ≤ (4σ² + 8t²M)/K` (Markov).

The blueprint's RM5 (`E‖A‖_op ≤ 9σ + ‖D‖`, ε-net) is not needed for `P_H5_edge_count_lower` and is not proved here.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Finset

namespace LFPPSmallDisorder

/-- `E ζ_k² = 1` under the standard Gaussian law on coordinates. -/
theorem integral_sq_coord_stdCoord {κ : Type} [Fintype κ] (k : κ) :
    ∫ ζ, ζ k ^ 2 ∂stdCoord κ = 1 := by
  have hmp : MeasurePreserving (Function.eval k) (stdCoord κ) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ => gaussianReal 0 1) k
  have h1 : ∫ ζ, ζ k ^ 2 ∂stdCoord κ = ∫ x, x ^ 2 ∂gaussianReal 0 1 := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (by fun_prop)]
  rw [h1]
  have hL : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := by
    simpa using memLp_id_gaussianReal (μ := 0) (v := 1) 2
  have hv := variance_eq_sub hL
  have hm : (∫ x, id x ∂gaussianReal (0 : ℝ) 1) = 0 := integral_id_gaussianReal
  have h2 : (∫ x, (id ^ 2 : ℝ → ℝ) x ∂gaussianReal (0 : ℝ) 1) = ∫ x, x ^ 2 ∂gaussianReal 0 1 := rfl
  rw [variance_id_gaussianReal, hm, h2] at hv
  norm_num at hv
  linarith

theorem integrable_sq_coord_stdCoord {κ : Type} [Fintype κ] (k : κ) :
    Integrable (fun ζ : κ → ℝ => ζ k ^ 2) (stdCoord κ) := by
  have hmp : MeasurePreserving (Function.eval k) (stdCoord κ) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ => gaussianReal 0 1) k
  have hL : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := by
    simpa using memLp_id_gaussianReal (μ := 0) (v := 1) 2
  exact hmp.integrable_comp_of_integrable hL.integrable_sq

theorem integrable_sumSq_stdCoord (κ : Type) [Fintype κ] :
    Integrable (fun ζ : κ → ℝ => ∑ k, ζ k ^ 2) (stdCoord κ) :=
  integrable_finsetSum _ fun k _ => integrable_sq_coord_stdCoord k

/-- `E |ζ|² = card κ`. -/
theorem integral_sumSq_stdCoord (κ : Type) [Fintype κ] :
    ∫ ζ, ∑ k, ζ k ^ 2 ∂stdCoord κ = Fintype.card κ := by
  rw [integral_finsetSum _ fun k _ => integrable_sq_coord_stdCoord k]
  simp [integral_sq_coord_stdCoord]

theorem cycleLap_sq_le_four (M : ℕ) (i j : Fin M) : cycleLap M i j ^ 2 ≤ 4 := by
  unfold cycleLap
  simp only [Matrix.of_apply]
  split_ifs <;> norm_num

theorem blockA_goeBlocks_apply (m M : ℕ) (σ t : ℝ) (ζ : Fin M × Fin m × Fin m → ℝ)
    (x y : Fin M × Fin m) :
    blockA m M σ t (goeBlocks m M ζ) x y
      = (if x.1 = y.1 then σ * ((ζ (x.1, x.2, y.2) + ζ (x.1, y.2, x.2)) / Real.sqrt (2 * m)) else 0)
        - (if x.2 = y.2 then t * cycleLap M x.1 y.1 else 0) := by
  simp [blockA, goeBlocks]

theorem continuous_blockA_goeBlocks_apply (m M : ℕ) (σ t : ℝ) (x y : Fin M × Fin m) :
    Continuous fun ζ : Fin M × Fin m × Fin m → ℝ => blockA m M σ t (goeBlocks m M ζ) x y := by
  simp_rw [blockA_goeBlocks_apply]
  by_cases h1 : x.1 = y.1 <;> by_cases h2 : x.2 = y.2 <;> simp only [h1, h2, ite_true, ite_false] <;> fun_prop

theorem sum_sq_ite_fst {m M : ℕ} (f : Fin M × Fin m → Fin M × Fin m → ℝ) :
    ∑ x, ∑ y, (if x.1 = y.1 then f x y else 0) ^ 2 = ∑ x, ∑ b, f x (x.1, b) ^ 2 := by
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  rw [Finset.sum_comm]
  simp

theorem sum_sq_ite_snd {m M : ℕ} (f : Fin M × Fin m → Fin M × Fin m → ℝ) :
    ∑ x, ∑ y, (if x.2 = y.2 then f x y else 0) ^ 2 = ∑ x, ∑ k, f x (k, x.2) ^ 2 := by
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  simp

theorem sum_sq_coord_swap {m M : ℕ} (ζ : Fin M × Fin m × Fin m → ℝ) :
    ∑ x : Fin M × Fin m, ∑ b, ζ (x.1, b, x.2) ^ 2 = ∑ k, ζ k ^ 2 := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]

theorem sum_sq_coord_id {m M : ℕ} (ζ : Fin M × Fin m × Fin m → ℝ) :
    ∑ x : Fin M × Fin m, ∑ b, ζ (x.1, x.2, b) ^ 2 = ∑ k, ζ k ^ 2 := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]

/-- Pointwise Frobenius bound: `‖A(ζ)‖_F² ≤ (4σ²/m) |ζ|² + 8 t² M (m M)`. -/
theorem frob_blockA_goeBlocks_le {m M : ℕ} (hm : 0 < m) (σ t : ℝ) (ζ : Fin M × Fin m × Fin m → ℝ) :
    ∑ x, ∑ y, blockA m M σ t (goeBlocks m M ζ) x y ^ 2
      ≤ 4 * σ ^ 2 / m * ∑ k, ζ k ^ 2 + 8 * t ^ 2 * M * (m * M) := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  set W : Fin M × Fin m → Fin M × Fin m → ℝ := fun x y =>
    σ * ((ζ (x.1, x.2, y.2) + ζ (x.1, y.2, x.2)) / Real.sqrt (2 * m)) with hW
  set L : Fin M × Fin m → Fin M × Fin m → ℝ := fun x y => t * cycleLap M x.1 y.1 with hL
  have hpt : ∀ x y, blockA m M σ t (goeBlocks m M ζ) x y ^ 2
      ≤ 2 * (if x.1 = y.1 then W x y else 0) ^ 2 + 2 * (if x.2 = y.2 then L x y else 0) ^ 2 := by
    intro x y
    rw [blockA_goeBlocks_apply]
    nlinarith [sq_nonneg ((if x.1 = y.1 then W x y else 0) + (if x.2 = y.2 then L x y else 0))]
  have hS1 : ∑ x, ∑ y, (if x.1 = y.1 then W x y else 0) ^ 2 ≤ 2 * σ ^ 2 / m * ∑ k, ζ k ^ 2 := by
    rw [sum_sq_ite_fst]
    have hpt1 : ∀ x : Fin M × Fin m, ∀ b : Fin m, W x (x.1, b) ^ 2
        ≤ σ ^ 2 / m * (ζ (x.1, x.2, b) ^ 2 + ζ (x.1, b, x.2) ^ 2) := by
      intro x b
      simp only [hW]
      have hs : Real.sqrt (2 * m) ^ 2 = 2 * m := Real.sq_sqrt (by positivity)
      rw [mul_pow, div_pow, hs]
      have : (ζ (x.1, x.2, b) + ζ (x.1, b, x.2)) ^ 2 ≤ 2 * (ζ (x.1, x.2, b) ^ 2 + ζ (x.1, b, x.2) ^ 2) := by
        nlinarith [sq_nonneg (ζ (x.1, x.2, b) - ζ (x.1, b, x.2))]
      have h2 : σ ^ 2 * ((ζ (x.1, x.2, b) + ζ (x.1, b, x.2)) ^ 2 / (2 * m))
          ≤ σ ^ 2 * (2 * (ζ (x.1, x.2, b) ^ 2 + ζ (x.1, b, x.2) ^ 2) / (2 * m)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right this (by positivity)) (sq_nonneg _)
      calc _ ≤ σ ^ 2 * (2 * (ζ (x.1, x.2, b) ^ 2 + ζ (x.1, b, x.2) ^ 2) / (2 * m)) := h2
        _ = _ := by field_simp
    calc ∑ x, ∑ b, W x (x.1, b) ^ 2
        ≤ ∑ x : Fin M × Fin m, ∑ b, σ ^ 2 / m * (ζ (x.1, x.2, b) ^ 2 + ζ (x.1, b, x.2) ^ 2) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun b _ => hpt1 x b
      _ = σ ^ 2 / m * (∑ x : Fin M × Fin m, ∑ b, ζ (x.1, x.2, b) ^ 2
            + ∑ x : Fin M × Fin m, ∑ b, ζ (x.1, b, x.2) ^ 2) := by
          rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun b _ => ?_
          ring
      _ = 2 * σ ^ 2 / m * ∑ k, ζ k ^ 2 := by
          rw [sum_sq_coord_id, sum_sq_coord_swap]; ring
  have hS2 : ∑ x, ∑ y, (if x.2 = y.2 then L x y else 0) ^ 2 ≤ 4 * t ^ 2 * M * (m * M) := by
    rw [sum_sq_ite_snd]
    have hpt2 : ∀ x : Fin M × Fin m, ∀ k : Fin M, L x (k, x.2) ^ 2 ≤ 4 * t ^ 2 := by
      intro x k
      simp only [hL, mul_pow]
      nlinarith [cycleLap_sq_le_four M x.1 k, sq_nonneg t]
    calc ∑ x, ∑ k, L x (k, x.2) ^ 2 ≤ ∑ _x : Fin M × Fin m, ∑ _k : Fin M, 4 * t ^ 2 :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun k _ => hpt2 x k
      _ = 4 * t ^ 2 * M * (m * M) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  calc ∑ x, ∑ y, blockA m M σ t (goeBlocks m M ζ) x y ^ 2
      ≤ ∑ x, ∑ y, (2 * (if x.1 = y.1 then W x y else 0) ^ 2 + 2 * (if x.2 = y.2 then L x y else 0) ^ 2) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hpt x y
    _ = 2 * ∑ x, ∑ y, (if x.1 = y.1 then W x y else 0) ^ 2
          + 2 * ∑ x, ∑ y, (if x.2 = y.2 then L x y else 0) ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    _ ≤ 2 * (2 * σ ^ 2 / m * ∑ k, ζ k ^ 2) + 2 * (4 * t ^ 2 * M * (m * M)) := by
        linarith
    _ = _ := by ring

theorem continuous_frob_blockA_goeBlocks (m M : ℕ) (σ t : ℝ) :
    Continuous fun ζ : Fin M × Fin m × Fin m → ℝ => ∑ x, ∑ y, blockA m M σ t (goeBlocks m M ζ) x y ^ 2 :=
  continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
    (continuous_blockA_goeBlocks_apply m M σ t x y).pow 2

theorem integrable_frob_blockA_goeBlocks {m M : ℕ} (hm : 0 < m) (σ t : ℝ) :
    Integrable (fun ζ => ∑ x, ∑ y, blockA m M σ t (goeBlocks m M ζ) x y ^ 2)
      (stdCoord (Fin M × Fin m × Fin m)) := by
  refine Integrable.mono' (((integrable_sumSq_stdCoord _).const_mul (4 * σ ^ 2 / m)).add
    (integrable_const (8 * t ^ 2 * M * (m * M))))
    (continuous_frob_blockA_goeBlocks m M σ t).aestronglyMeasurable (ae_of_all _ fun ζ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _)]
  exact frob_blockA_goeBlocks_le hm σ t ζ

/-- `E ‖A‖_F² ≤ (m M) (4σ² + 8 t² M)`. -/
theorem integral_frob_blockA_goeBlocks_le {m M : ℕ} (hm : 0 < m) (σ t : ℝ) :
    ∫ ζ, ∑ x, ∑ y, blockA m M σ t (goeBlocks m M ζ) x y ^ 2 ∂stdCoord (Fin M × Fin m × Fin m)
      ≤ (m * M) * (4 * σ ^ 2 + 8 * t ^ 2 * M) := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  calc _ ≤ ∫ ζ, (4 * σ ^ 2 / m * ∑ k, ζ k ^ 2 + 8 * t ^ 2 * M * (m * M)) ∂stdCoord (Fin M × Fin m × Fin m) :=
        integral_mono (integrable_frob_blockA_goeBlocks hm σ t)
          (((integrable_sumSq_stdCoord _).const_mul _).add (integrable_const _))
          fun ζ => frob_blockA_goeBlocks_le hm σ t ζ
    _ = 4 * σ ^ 2 / m * (M * m * m) + 8 * t ^ 2 * M * (m * M) := by
        rw [integral_add ((integrable_sumSq_stdCoord _).const_mul _) (integrable_const _),
          integral_const_mul, integral_sumSq_stdCoord, integral_const]
        simp only [probReal_univ, smul_eq_mul, one_mul, Fintype.card_prod, Fintype.card_fin]
        push_cast; ring
    _ = (m * M) * (4 * σ ^ 2 + 8 * t ^ 2 * M) := by field_simp

/-- Markov: `P(‖A‖_F² ≥ K m M) ≤ (4σ² + 8t²M)/K`. -/
theorem measureReal_frob_blockA_goeBlocks_ge_le {m M : ℕ} (hm : 0 < m) (hM : 0 < M) (σ t : ℝ) {K : ℝ}
    (hK : 0 < K) :
    (stdCoord (Fin M × Fin m × Fin m)).real
        {ζ | K * (m * M) ≤ ∑ x, ∑ y, blockA m M σ t (goeBlocks m M ζ) x y ^ 2}
      ≤ (4 * σ ^ 2 + 8 * t ^ 2 * M) / K := by
  have hn : (0 : ℝ) < m * M := by positivity
  have h1 := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun ζ => Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      sq_nonneg (blockA m M σ t (goeBlocks m M ζ) x y))
    (integrable_frob_blockA_goeBlocks hm σ t) (K * (m * M))
  have h2 := integral_frob_blockA_goeBlocks_le hm σ t (M := M)
  rw [le_div_iff₀ hK]
  have h3 : K * (m * M) * (stdCoord (Fin M × Fin m × Fin m)).real
      {ζ | K * (m * M) ≤ ∑ x, ∑ y, blockA m M σ t (goeBlocks m M ζ) x y ^ 2}
      ≤ (m * M) * (4 * σ ^ 2 + 8 * t ^ 2 * M) := h1.trans h2
  nlinarith

end LFPPSmallDisorder
