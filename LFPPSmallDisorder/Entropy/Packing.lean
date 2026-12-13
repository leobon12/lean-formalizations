import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# E1 — Volumetric packing (`ext:volumetric-cover`)

An `η`-separated finite subset of the closed unit ball of `ℝ^N` has at most `(1 + 2/η)^N` points.
Volume argument (as in Mathlib's `Besicovitch.card_le_of_separated`): the open balls of radius
`η/2` around the points are pairwise disjoint and lie in the ball of radius `1 + η/2`, so
`card · (η/2)^N ≤ (1 + η/2)^N` by `MeasureTheory.Measure.addHaar_ball_of_pos`.

Source: LS-PROOFS-45 P45-5.6c; LS-HESS HT2.  Packet P-LS-E1 of `planning/PACKETS-LS.md`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Metric Set Module
open scoped ENNReal Function

namespace LFPPSmallDisorder

/-- **E1** (`ext:volumetric-cover`): volumetric packing bound in `EuclideanSpace ℝ (Fin N)`. -/
theorem P_E1_packing (N : ℕ) {η : ℝ} (hη : 0 < η) (S : Finset (EuclideanSpace ℝ (Fin N)))
    (hball : ∀ x ∈ S, ‖x‖ ≤ 1) (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → η ≤ ‖x - y‖) :
    (S.card : ℝ) ≤ (1 + 2 / η) ^ N := by
  borelize (EuclideanSpace ℝ (Fin N))
  let μ : Measure (EuclideanSpace ℝ (Fin N)) := Measure.addHaar
  set δ : ℝ := η / 2 with hδ
  set ρ : ℝ := 1 + η / 2 with hρ
  have δpos : 0 < δ := by positivity
  have ρpos : 0 < ρ := by positivity
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin N)) = N := finrank_euclideanSpace_fin
  set A := ⋃ c ∈ S, ball (c : EuclideanSpace ℝ (Fin N)) δ with hA
  have D : Set.Pairwise (S : Set (EuclideanSpace ℝ (Fin N)))
      (Disjoint on fun c => ball (c : EuclideanSpace ℝ (Fin N)) δ) := by
    rintro c hc d hd hcd
    apply ball_disjoint_ball
    rw [dist_eq_norm]
    have := hsep c hc d hd hcd
    linarith
  have A_subset : A ⊆ ball (0 : EuclideanSpace ℝ (Fin N)) ρ := by
    refine iUnion₂_subset fun x hx => ?_
    apply ball_subset_ball'
    rw [dist_zero_right]
    have := hball x hx
    linarith
  have I :
      (S.card : ℝ≥0∞) * ENNReal.ofReal (δ ^ finrank ℝ (EuclideanSpace ℝ (Fin N))) * μ (ball 0 1) ≤
        ENNReal.ofReal (ρ ^ finrank ℝ (EuclideanSpace ℝ (Fin N))) * μ (ball 0 1) :=
    calc
      (S.card : ℝ≥0∞) * ENNReal.ofReal (δ ^ finrank ℝ (EuclideanSpace ℝ (Fin N))) * μ (ball 0 1) = μ A := by
        rw [hA, measure_biUnion_finset D fun c _ => measurableSet_ball]
        simp only [μ.addHaar_ball_of_pos _ δpos]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ μ (ball (0 : EuclideanSpace ℝ (Fin N)) ρ) := measure_mono A_subset
      _ = ENNReal.ofReal (ρ ^ finrank ℝ (EuclideanSpace ℝ (Fin N))) * μ (ball 0 1) := by
        simp only [μ.addHaar_ball_of_pos _ ρpos]
  have J : (S.card : ℝ≥0∞) * ENNReal.ofReal (δ ^ finrank ℝ (EuclideanSpace ℝ (Fin N))) ≤
      ENNReal.ofReal (ρ ^ finrank ℝ (EuclideanSpace ℝ (Fin N))) :=
    (ENNReal.mul_le_mul_iff_left (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne).1 I
  rw [hdim] at J
  have K : (S.card : ℝ) * δ ^ N ≤ ρ ^ N := by
    have := ENNReal.toReal_le_of_le_ofReal (pow_nonneg ρpos.le _) J
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg δpos.le _),
      ENNReal.toReal_natCast] at this
  have hratio : (1 + 2 / η) ^ N = ρ ^ N / δ ^ N := by
    rw [← div_pow]
    congr 1
    rw [hρ, hδ]
    field_simp
    ring
  rw [hratio, le_div_iff₀ (pow_pos δpos N)]
  exact K

end LFPPSmallDisorder
