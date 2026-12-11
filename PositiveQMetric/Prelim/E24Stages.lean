import HigherDimLFPP.Field.OscBlock
import Mathlib.Tactic

/-!
# E-24: concrete dyadic logarithmic stages

The scales are `2⁻ᵐ`, `m = a + Li`, `0 ≤ i ≤ a/L`, inside `[a,2a]`.
The spatial net is the existing finite coordinate grid, with mesh `2⁻²ᵃ/C`.
-/

noncomputable section

open MeasureTheory HigherDimLFPP

namespace PositiveQMetric

/-- The explicit residue-class candidates have positive linear density,
lie in the required logarithmic block, and have gap at least L. -/
theorem e24_logarithmic_candidates {L : ℕ} (hL : 0 < L) (a : ℕ) :
    (1 / (L : ℝ)) * a ≤ ((a / L + 1 : ℕ) : ℝ) ∧
      (∀ i : Fin (a / L + 1), a ≤ a + L * i.val ∧ a + L * i.val ≤ 2 * a) ∧
      (∀ i j : Fin (a / L + 1), i < j →
        (a + L * i.val) + L ≤ a + L * j.val) := by
  have hmul := Nat.mul_div_le a L
  have hrem := Nat.mod_lt a hL
  have hdiv := Nat.div_add_mod a L
  constructor
  · have ha : a ≤ L * (a / L + 1) := by nlinarith
    have hLr : 0 < (L : ℝ) := by exact_mod_cast hL
    rw [one_div, ← div_eq_inv_mul, div_le_iff₀ hLr]
    rw [Nat.mul_comm] at ha
    exact_mod_cast ha
  constructor
  · intro i
    have hi : i.val ≤ a / L := by omega
    have hm := Nat.mul_le_mul_left L hi
    constructor <;> omega
  · intro i j hij
    have hi : i.val + 1 ≤ j.val := hij
    have hm := Nat.mul_le_mul_left L hi
    nlinarith

/-- Every candidate radius is at least the net scale `2⁻²ᵃ`, so proximity
to a net point at the finest scale gives proximity at every candidate scale. -/
theorem e24_candidate_radius_lower {L : ℕ} (a : ℕ) (i : Fin (a / L + 1)) :
    (1 / 2 : ℝ) ^ (2 * a) ≤ (1 / 2 : ℝ) ^ (a + L * i.val) := by
  have hi : i.val ≤ a / L := by omega
  have hm := (Nat.mul_le_mul_left L hi).trans (Nat.mul_div_le a L)
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  omega

/-- The candidate radii have the geometric separation needed to make
buffered working annuli and their spatial noise footprints disjoint. -/
theorem e24_candidate_radius_gap {L : ℕ} (a : ℕ) {i j : Fin (a / L + 1)}
    (hij : i < j) :
    (1 / 2 : ℝ) ^ (a + L * j.val) ≤
      (1 / 2 : ℝ) ^ L * (1 / 2 : ℝ) ^ (a + L * i.val) := by
  have hgap : L + (a + L * i.val) ≤ a + L * j.val := by
    have hm := Nat.mul_le_mul_left L (show i.val + 1 ≤ j.val from hij)
    nlinarith
  rw [← pow_add]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hgap

/-- The finite grid used in §2.4 has at most a deterministic constant times
`exp(2 d log(2) a)` points, exactly the required growth exponent. -/
theorem e24_grid_card {d : ℕ} (x₀ : Rd d) {R C : ℝ} (hR : 0 ≤ R) (hC : 0 < C)
    (a : ℕ) :
    ((Osc.grid x₀ R ((1 / 2 : ℝ) ^ (2 * a) / C)).card : ℝ) ≤
      (2 * R * C + 1) ^ d * Real.exp ((2 * d * Real.log 2) * a) := by
  have ha : 0 < (1 / 2 : ℝ) ^ (2 * a) / C := by positivity
  refine (Osc.card_grid_le x₀ hR ha).trans ?_
  have hpow : 1 ≤ (2 : ℝ) ^ (2 * a) := one_le_pow₀ (by norm_num)
  have hbase : 2 * R / ((1 / 2 : ℝ) ^ (2 * a) / C) + 1 ≤
      (2 * R * C + 1) * (2 : ℝ) ^ (2 * a) := by
    have he : 2 * R / ((1 / 2 : ℝ) ^ (2 * a) / C) =
        2 * R * C * (2 : ℝ) ^ (2 * a) := by
      rw [one_div_pow]
      field_simp
    rw [he]
    nlinarith
  have hp : (2 : ℝ) ^ (2 * a) = Real.exp (2 * Real.log 2 * a) := by
    calc
      (2 : ℝ) ^ (2 * a) = Real.exp (Real.log 2) ^ (2 * a) := by rw [Real.exp_log (by norm_num)]
      _ = Real.exp (2 * Real.log 2 * a) := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
  calc
    (2 * R / ((1 / 2 : ℝ) ^ (2 * a) / C) + 1) ^ d ≤
        ((2 * R * C + 1) * (2 : ℝ) ^ (2 * a)) ^ d := by gcongr
    _ = (2 * R * C + 1) ^ d * Real.exp ((2 * d * Real.log 2) * a) := by
      rw [mul_pow, hp, ← Real.exp_nat_mul]
      congr 2
      ring

/-- A point of a fixed coordinate box is close to a grid point at every
candidate annulus scale, using one deterministic proximity constant `√d/C`.
The Euclidean bound here also implies the paper's maximum-norm bound. -/
theorem e24_grid_covers_candidates {d L : ℕ} (x₀ : Rd d) {R C : ℝ} (hC : 0 < C)
    (a : ℕ) {x : Rd d} (hx : x ∈ Osc.box x₀ R) :
    ∃ z ∈ Osc.grid x₀ R ((1 / 2 : ℝ) ^ (2 * a) / C),
      ∀ i : Fin (a / L + 1),
        ‖x - z‖ ≤ (Real.sqrt d / C) * (1 / 2 : ℝ) ^ (a + L * i.val) := by
  have ha : 0 < (1 / 2 : ℝ) ^ (2 * a) / C := by positivity
  refine ⟨Osc.gridOf x₀ R ((1 / 2 : ℝ) ^ (2 * a) / C) x,
    Osc.gridOf_mem_grid x₀ ha hx, fun i => ?_⟩
  calc
    ‖x - Osc.gridOf x₀ R ((1 / 2 : ℝ) ^ (2 * a) / C) x‖ ≤
        Real.sqrt d * ((1 / 2 : ℝ) ^ (2 * a) / C) := Osc.norm_sub_gridOf_le x₀ ha hx
    _ = (Real.sqrt d / C) * (1 / 2 : ℝ) ^ (2 * a) := by ring
    _ ≤ (Real.sqrt d / C) * (1 / 2 : ℝ) ^ (a + L * i.val) :=
      mul_le_mul_of_nonneg_left (e24_candidate_radius_lower a i) (by positivity)

/-- Every fixed finite logarithmic stage is admissible for all sufficiently
small approximation cutoffs. This does not assert uniformity over an
uncountable family of cutoff-dependent success events. -/
theorem e24_stage_cutoff_admissible {L : ℕ} (a : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, ε < ε₀ →
      ∀ i : Fin (a / L + 1), ε < γ * (1 / 2 : ℝ) ^ (a + L * i.val) := by
  refine ⟨γ * (1 / 2 : ℝ) ^ (2 * a), by positivity, fun ε hε i => ?_⟩
  exact hε.trans_le (mul_le_mul_of_nonneg_left (e24_candidate_radius_lower a i) hγ.le)

#print axioms e24_logarithmic_candidates
#print axioms e24_candidate_radius_lower
#print axioms e24_candidate_radius_gap
#print axioms e24_grid_card
#print axioms e24_grid_covers_candidates
#print axioms e24_stage_cutoff_admissible

end PositiveQMetric
