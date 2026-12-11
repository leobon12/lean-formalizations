import BouRabeeGwynne.FacetNull
import Mathlib.Tactic.FieldSimp

open scoped ENNReal MeasureTheory Pointwise
open MeasureTheory

namespace BouRabeeGwynne

variable {d : ℕ}

/-- Equal kernels and a common strict side fix the unit normal, including its sign. -/
theorem unit_normal_eq_of_kernel_and_side {a b : Euc d} (hb : b ≠ 0)
    (hker : ∀ x, inner ℝ b x = 0 → inner ℝ a x = 0)
    (hside : ∃ y, inner ℝ a y < 0 ∧ inner ℝ b y < 0) :
    ‖a‖⁻¹ • a = ‖b‖⁻¹ • b := by
  let t : ℝ := inner ℝ b a / inner ℝ b b
  have hbb : inner ℝ b b ≠ 0 := (real_inner_self_pos.mpr hb).ne'
  have hperp : inner ℝ b (a - t • b) = 0 := by
    rw [inner_sub_right, inner_smul_right]
    dsimp [t]
    rw [div_mul_cancel₀ _ hbb, sub_self]
  have haperp := hker _ hperp
  have hz : a - t • b = 0 := by
    have hself : inner ℝ (a - t • b) (a - t • b) = 0 := by
      rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, haperp, hperp,
        mul_zero, sub_self]
    exact inner_self_eq_zero.mp hself
  have hab : a = t • b := sub_eq_zero.mp hz
  obtain ⟨y, hay, hby⟩ := hside
  have ht : 0 < t := by
    rw [hab, inner_smul_left, RCLike.conj_to_real] at hay
    by_contra hnot
    exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt hnot) hby.le)) hay
  rw [hab, norm_smul, Real.norm_of_nonneg ht.le, mul_inv_rev, smul_smul,
    mul_assoc, inv_mul_cancel₀ ht.ne', mul_one]

/-- Two different outward normals cannot both be constant on a full-area
compact convex contact piece. This is the local normal-identification step
needed to transfer supporting-face flux to partial tiling contacts. -/
theorem surface_piece_null_or_unit_normal_eq
    {a b : Euc d} (hb : b ≠ 0) {α β : ℝ}
    {s : Set (Euc d)} (hs : IsCompact s) (hconv : Convex ℝ s)
    (hconsta : ∀ x ∈ s, inner ℝ a x = α)
    (hconstb : ∀ x ∈ s, inner ℝ b x = β)
    (hside : ∃ y, inner ℝ a y < 0 ∧ inner ℝ b y < 0) :
    μHE[d - 1] s = 0 ∨ ‖a‖⁻¹ • a = ‖b‖⁻¹ • b := by
  by_cases hne : s.Nonempty
  · let f : Euc d →ₗ[ℝ] ℝ := (innerSL ℝ b).toLinearMap
    have hf : f ≠ 0 := by
      intro hzero
      have hh := congrArg (fun g : Euc d →ₗ[ℝ] ℝ => g b) hzero
      change inner ℝ b b = 0 at hh
      exact hb (inner_self_eq_zero.mp hh)
    have hdirb : (affineSpan ℝ s).direction ≤ LinearMap.ker f := by
      rw [direction_affineSpan, vectorSpan_def]
      apply Submodule.span_le.mpr
      rintro z ⟨x, hx, y, hy, rfl⟩
      change inner ℝ b (x - y) = 0
      rw [inner_sub_right, hconstb x hx, hconstb y hy, sub_self]
    have hdira : (affineSpan ℝ s).direction ≤
        LinearMap.ker (innerSL ℝ a).toLinearMap := by
      rw [direction_affineSpan, vectorSpan_def]
      apply Submodule.span_le.mpr
      rintro z ⟨x, hx, y, hy, rfl⟩
      change inner ℝ a (x - y) = 0
      rw [inner_sub_right, hconsta x hx, hconsta y hy, sub_self]
    have hker := Module.Dual.finrank_ker_add_one_of_ne_zero hf
    have hamb : Module.finrank ℝ (Euc d) = d := finrank_euclideanSpace_fin
    have hdim : Module.finrank ℝ (affineSpan ℝ s).direction ≤ d - 1 := by
      have hm := Submodule.finrank_mono hdirb
      omega
    rcases eq_or_lt_of_le hdim with heq | hlt
    · right
      have hdir : (affineSpan ℝ s).direction = LinearMap.ker f := by
        apply Submodule.eq_of_le_of_finrank_eq hdirb
        omega
      apply unit_normal_eq_of_kernel_and_side hb _ hside
      intro x hx
      apply hdira
      rw [hdir]
      exact hx
    · exact Or.inl (euclideanHausdorffMeasure_eq_zero_of_affineSpan_rank_lt hs hconv hne hlt)
  · left
    simp only [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]

end BouRabeeGwynne
