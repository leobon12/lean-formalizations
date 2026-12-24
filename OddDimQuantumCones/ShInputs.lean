import OddDimQuantumCones.ShSharp
import OddDimQuantumCones.KdDeriv
import OddDimQuantumCones.HkMain

/-!
# The two inputs of Theorem 7.1

The derivatives of the moving average (`KdDeriv`) and the fractional Hölder lemma (`HkMain`), in the form used in `ShSharp`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology
open GMCTilings

namespace OddDimQuantumCones.Sh

variable {m : ℕ}

theorem derivInput (hm : 1 ≤ m) : DerivInput m := fun _ hc h =>
  ⟨Kd.contDiff_Sd_odd hm hc h, fun s t => by
    rw [Kd.iteratedDeriv_Sd_odd_sub hm hc h t s, topConv_sub hm hc h t s]⟩

/-- The top kernel satisfies the hypotheses of the Hölder lemma. -/
lemma exists_sqrtKernel (hm : 1 ≤ m) :
    ∃ C : ℝ, Hk.SqrtKernel (Kd.qdD (2 * m + 1) (m - 1)) (Kd.qdD (2 * m + 1) m) C := by
  obtain ⟨C₁, h₁, H₁⟩ := Kd.abs_qdD_top_le hm
  obtain ⟨C₂, h₂, H₂⟩ := Kd.abs_qdD_top_deriv_le m
  obtain ⟨C₃, h₃, H₃⟩ := Kd.abs_qdD_le_exp (2 * m + 1) (m - 1)
  obtain ⟨C₄, h₄, H₄⟩ := Kd.abs_qdD_le_exp (2 * m + 1) m
  refine ⟨C₁ + C₂ + C₃ + C₄, fun x hx => Kd.hasDerivAt_qdD_top hm hx, fun x hx hx2 => ?_, fun x hx hx2 => ?_,
    fun x hx => ?_, fun x hx => ?_⟩
  · exact (H₁ x hx hx2).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hx.le _))
  · exact (H₂ x hx hx2).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hx.le _))
  · exact (H₃ x hx).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  · exact (H₄ x hx).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)

theorem holderInput (hm : 1 ≤ m) : HolderInput m := by
  intro ω hc h δ hδ T hH
  obtain ⟨C, hk⟩ := exists_sqrtKernel hm
  obtain ⟨C', -, hC'⟩ := Hk.holder_kernelConv hk hc h (T := T) hδ (by
    rw [show -T - 2 = -(T + 2) by ring]; exact hH)
  refine ⟨C', fun s hs t ht => ?_⟩
  rw [topConv_sub hm hc h t s]
  exact hC' t ht s hs

end OddDimQuantumCones.Sh
