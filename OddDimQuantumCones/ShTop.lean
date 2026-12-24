import OddDimQuantumCones.KdKernel
import GMCTilings.Field.MovingAverageLaw

/-!
# The increments of the top derivative as kernel integrals

`topConv m ω t = ∫_0^∞ q^{(m-1)}(u) ω(t-u) du`; the increments of the `(m-1)`-st derivative of the moving average are the
increments of `topConv` (for `m = 1` and for `m ≥ 2`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology
open GMCTilings

namespace OddDimQuantumCones.Sh

/-- `∫_0^∞ q^{(m-1)}(u) ω(t-u) du`. -/
noncomputable def topConv (m : ℕ) (ω : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), Kd.qdD (2 * m + 1) (m - 1) u * ω (t - u)

variable {m : ℕ} {ω : ℝ → ℝ}

lemma integrableOn_topConv (hm : 1 ≤ m) (hc : Continuous ω) (h : PolyGrowth ω) (t : ℝ) :
    IntegrableOn (fun u => Kd.qdD (2 * m + 1) (m - 1) u * ω (t - u)) (Ioi 0) := by
  obtain ⟨C, N, hC⟩ := h.exists_bound_shift t
  exact Kd.integrableOn_qdD_mul (by omega) (hc.comp (by fun_prop)).aestronglyMeasurable hC

lemma topConv_sub (hm : 1 ≤ m) (hc : Continuous ω) (h : PolyGrowth ω) (s t : ℝ) :
    topConv m ω t - topConv m ω s =
      ∫ u in Ioi (0 : ℝ), Kd.qdD (2 * m + 1) (m - 1) u * (ω (t - u) - ω (s - u)) := by
  unfold topConv
  rw [← integral_sub (integrableOn_topConv hm hc h t) (integrableOn_topConv hm hc h s)]
  exact integral_congr_ae (ae_of_all _ fun u => by simp only; ring)

lemma Sd_sub_eq_topConv (hc : Continuous ω) (h : PolyGrowth ω) (s t : ℝ) :
    Sd (2 * 1 + 1) ω t - Sd (2 * 1 + 1) ω s = topConv 1 ω t - topConv 1 ω s := by
  rw [Sd_eq_sub (by norm_num) hc h t, Sd_eq_sub (by norm_num) hc h s, sub_sub_sub_cancel_right]
  simp only [topConv, Nat.sub_self, Kd.qdD_zero]

/-- `maPath` as a function. -/
lemma coe_maPath {d : ℕ} (hd : 3 ≤ d) {w : C(ℝ, ℝ)} (h : PolyGrowth w) : (maPath d w : ℝ → ℝ) = Sd d w :=
  funext fun t => maPath_apply hd h t

end OddDimQuantumCones.Sh
