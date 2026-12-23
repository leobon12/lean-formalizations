import NonposCharge.Proofs.S08ConLev
import NonposCharge.Proofs.S08ConCub

/-!
# Proposition 6.3 (`prop:tame`): numerical lemmas and the change of the field on a path
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.S06Tam

open Sha

/-- `κ log(m+2) ≤ (m/100) log 2` for large `m`. -/
theorem exists_log_small (κ : ℝ) : ∃ M : ℕ, ∀ m : ℕ, M ≤ m → κ * Real.log ((m : ℝ) + 2) ≤ Real.log 2 * (m / 100) := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  set ε : ℝ := Real.log 2 / (200 * (|κ| + 1)) with hε
  have hκ : 0 < |κ| + 1 := by positivity
  have hε0 : 0 < ε := by positivity
  have h2 : Tendsto (fun m : ℕ => (m : ℝ) + 2) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  obtain ⟨M, hM⟩ := eventually_atTop.1 (h2.eventually (Real.isLittleO_log_id_atTop.bound hε0))
  refine ⟨max M 2, fun m hm => ?_⟩
  have h3 := hM m ((le_max_left _ _).trans hm)
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (le_max_right _ _).trans hm
  have h0 : 0 ≤ Real.log ((m : ℝ) + 2) := Real.log_nonneg (by linarith)
  rw [Real.norm_eq_abs, abs_of_nonneg h0, id, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at h3
  calc κ * Real.log ((m : ℝ) + 2) ≤ (|κ| + 1) * (ε * ((m : ℝ) + 2)) :=
        mul_le_mul (by linarith [le_abs_self κ]) h3 h0 hκ.le
    _ = Real.log 2 * (((m : ℝ) + 2) / 200) := by rw [hε]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hl.le

/-- One term of the chains. -/
theorem term_le {ξb ξu e₁ e₂ e₃ γ j K₀ B B' : ℝ} (hB : B' ≤ K₀ * (2 : ℝ) ^ (γ * j) * B) (hKB : 0 ≤ K₀ * B)
    (h1 : ξb ≤ ξu + Real.log 2 * e₁) (h2 : e₁ + e₂ + γ * j ≤ e₃) :
    Real.exp ξb * ((2 : ℝ) ^ e₂ * B') ≤ K₀ * B * Real.exp ξu * (2 : ℝ) ^ e₃ := by
  have h3 : Real.exp ξb ≤ Real.exp ξu * (2 : ℝ) ^ e₁ := by
    rw [Real.rpow_def_of_pos two_pos, ← Real.exp_add]; exact Real.exp_le_exp.2 h1
  have h4 : (2 : ℝ) ^ e₂ * B' ≤ (2 : ℝ) ^ e₂ * (K₀ * (2 : ℝ) ^ (γ * j) * B) :=
    mul_le_mul_of_nonneg_left hB (Real.rpow_pos_of_pos two_pos _).le
  have h5 : 0 ≤ (2 : ℝ) ^ e₂ * (K₀ * (2 : ℝ) ^ (γ * j) * B) := by
    have : (2 : ℝ) ^ e₂ * (K₀ * (2 : ℝ) ^ (γ * j) * B) = K₀ * B * ((2 : ℝ) ^ e₂ * (2 : ℝ) ^ (γ * j)) := by ring
    rw [this]; positivity
  calc Real.exp ξb * ((2 : ℝ) ^ e₂ * B') ≤ Real.exp ξb * ((2 : ℝ) ^ e₂ * (K₀ * (2 : ℝ) ^ (γ * j) * B)) :=
        mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
    _ ≤ (Real.exp ξu * (2 : ℝ) ^ e₁) * ((2 : ℝ) ^ e₂ * (K₀ * (2 : ℝ) ^ (γ * j) * B)) := mul_le_mul_of_nonneg_right h3 h5
    _ = K₀ * B * Real.exp ξu * (2 : ℝ) ^ (e₁ + e₂ + γ * j) := by rw [Real.rpow_add two_pos, Real.rpow_add two_pos]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two h2) (by positivity)

/-- The geometric sum. -/
theorem exists_sum_le : ∃ σ : ℝ, 0 < σ ∧ ∀ k n : ℕ,
    ∑ j ∈ Finset.Icc k n, (2 : ℝ) ^ (-((k : ℝ) / 4) - ((j : ℝ) - k) / 5) ≤ σ * (2 : ℝ) ^ (-((k : ℝ) / 4)) := by
  set r : ℝ := (2 : ℝ) ^ (-(1 / 5) : ℝ) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos two_pos _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  refine ⟨(1 - r)⁻¹, inv_pos.2 (by linarith), fun k n => ?_⟩
  have e : ∀ j ∈ Finset.Icc k n, (2 : ℝ) ^ (-((k : ℝ) / 4) - ((j : ℝ) - k) / 5) = r ^ (j - k) * (2 : ℝ) ^ (-((k : ℝ) / 4)) := fun j hj => by
    have hkj := (Finset.mem_Icc.1 hj).1
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos, Nat.cast_sub hkj]
    congr 1; ring
  rw [Finset.sum_congr rfl e, ← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg two_pos.le _)
  have hinj : Set.InjOn (fun j => j - k) (Finset.Icc k n : Set ℕ) := fun a ha b hb hab => by
    have h1 := (Finset.mem_Icc.1 (Finset.mem_coe.1 ha)).1
    have h2 := (Finset.mem_Icc.1 (Finset.mem_coe.1 hb)).1
    simp only at hab; omega
  rw [← Finset.sum_image (f := fun i => r ^ i) hinj, ← tsum_geometric_of_lt_one hr0.le hr1]
  exact (summable_geometric_of_lt_one hr0.le hr1).sum_le_tsum _ fun j _ => pow_nonneg hr0.le j

variable {d : ℕ} {ξ : ℝ}

/-- If `f ≤ b + g` on `V`, then a path in `V` for `g` is one for `f`, with the factor `e^{ξb}`. -/
theorem joined_change (hξ : 0 < ξ) {f g : Space d → ℝ} {V : Set (Space d)} {p q : Space d} {c b : ℝ} (hj : Joined ξ g V p q (ENNReal.ofReal c))
    (hb : ∀ y ∈ V, f y ≤ b + g y) : Joined ξ f V p q (ENNReal.ofReal (Real.exp (ξ * b) * c)) := by
  obtain ⟨Q, h1, h2, h3⟩ := hj
  refine ⟨Q, h1, h2, (Sha.length_le_of_split hξ (g := g) (b := b) fun s hs => hb _ (h2 hs)).trans ?_⟩
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le]; exact mul_le_mul' le_rfl h3

end NonposCharge.Proofs.S06Tam
