import HigherDimLQGMetric.DGZ.ConcentrationQuantile
import HigherDimLFPP.Paths.Compare

/-! # Quantile levels for a buffered point problem

The concentration step in Lemma 2.7, §2.2, pp. 10–11 of the source paper.
The domain need not be convex: a connecting piecewise C¹ path suffices.
This step has no Q or distance-exponent assumption.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set
open HigherDimLFPP HigherDimLFPP.Conc
open scoped ENNReal

namespace PositiveQMetric

/-- Fixed quantiles of a joined point problem differ on the Gaussian
`sqrt(log(b/a))` scale, uniformly in its geometry. This is the first step
of Lemma 2.7, rather than the comparison between different geometries. -/
theorem e22_log_quantile_levels
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WN d → Ω → ℝ} {κ : Rd d → ℝ} {a b ξ : ℝ}
    {X : Rd d → Ω → ℝ} {U K : Set (Rd d)} {x y : Rd d}
    (hκ : IsLFPPKernel κ) (hW : IsWhiteNoise P W)
    (ha : 0 < a) (hab : a < b) (hX : IsBandVersion P W κ a b X)
    (hK : IsCompact K) (hUK : U ⊆ K) (hξ : ξ ≠ 0)
    (hxy : x ≠ y) (hj : PcwJoined U x y)
    {p q : ℝ≥0∞} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    |Real.log (LQGMetric.lowerQuantile
        (P.map fun ω => lfppDistOn ξ (fun z => X z ω) U x y) p) -
      Real.log (LQGMetric.lowerQuantile
        (P.map fun ω => lfppDistOn ξ (fun z => X z ω) U x y) q)| ≤
      (quantileConst p.toReal + quantileConst q.toReal) * |ξ| *
        Real.sqrt (Real.log (b / a)) := by
  have hLip : ∀ φ ψ : Rd d → ℝ, Continuous φ → Continuous ψ →
      ∀ M : ℝ, 0 ≤ M → (∀ z ∈ K, |φ z - ψ z| ≤ M) →
      |Real.log (lfppDistOn ξ φ U x y) - Real.log (lfppDistOn ξ ψ U x y)| ≤
        |ξ| * M := by
    intro φ ψ hφ hψ M _ hM
    exact abs_log_lfppDistOn_sub_le hφ hψ hj.mem_left fun z hz => hM z (hUK hz)
  have hpos : ∀ φ : Rd d → ℝ, Continuous φ → 0 < lfppDistOn ξ φ U x y :=
    fun _ hφ => lfppDistOn_pos hφ hxy hj
  have hp := HigherDimLQGMetric.DGZ.abs_log_lowerQuantile_sub_integral_le_of_logLipschitz
    hκ hW ha hab hX hK hξ hLip hpos hp0 hp1
  have hq := HigherDimLQGMetric.DGZ.abs_log_lowerQuantile_sub_integral_le_of_logLipschitz
    hκ hW ha hab hX hK hξ hLip hpos hq0 hq1
  calc
    _ ≤ |Real.log (LQGMetric.lowerQuantile
          (P.map fun ω => lfppDistOn ξ (fun z => X z ω) U x y) p) -
          ∫ ω, Real.log (lfppDistOn ξ (fun z => X z ω) U x y) ∂P| +
        |(∫ ω, Real.log (lfppDistOn ξ (fun z => X z ω) U x y) ∂P) -
          Real.log (LQGMetric.lowerQuantile
            (P.map fun ω => lfppDistOn ξ (fun z => X z ω) U x y) q)| := abs_sub_le _ _ _
    _ ≤ quantileConst p.toReal * |ξ| * Real.sqrt (Real.log (b / a)) +
        quantileConst q.toReal * |ξ| * Real.sqrt (Real.log (b / a)) := by
      rw [abs_sub_comm (∫ ω, Real.log (lfppDistOn ξ (fun z => X z ω) U x y) ∂P)]
      exact add_le_add hp hq
    _ = _ := by ring

end PositiveQMetric

#print axioms PositiveQMetric.e22_log_quantile_levels
