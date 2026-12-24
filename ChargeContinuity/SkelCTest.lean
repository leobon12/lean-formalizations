import ChargeContinuity.SkelC
import ChargeContinuity.SkelCB
import ChargeContinuity.C3Meas

/-!
# Section 3: tests of the statements

`mass_univ`: the total mass of a graph is the sum of the weighted lengths. `F_le`: `2 ≤ F ≤ 2e^{λm}` always (a single point is a competitor), so `F = ∞` never happens and `log`, `toReal` in `g` are harmless; the cap `λm/2` is below the trivial bound, so `g < cap` says something.
`exists_tgt`: targets exist. `mass_point`: a point has mass `0`. More extreme cases: `pen_empty`, `punD_eq_top` (`SkelCDef`), `exists_weight` (`SkelCJoin2`), `deriv_cap` (`SkelCJoin`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open HigherDimLFPP.DGZ (cbox)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.SkelC
open Skel Skel.Sec3
variable {d : ℕ}

theorem mass_univ {D : ExtMetric (Space d)} (hD : Tkt.Reg D) (w : Space d → ℝ) {V : Set (Space d)} {G : Gr d} (hG : IsGr D V G) : G.mass D w univ = ∑ i, wlen D w (G.P i) (G.u i) (G.v i) := by
  rw [Gr.mass, Measure.coe_finsetSum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => C3.pathMeas_univ hD (hG.path i)

/-- the graph with one point -/
def ptG (x : Space d) : Gr d := ⟨1, fun _ _ => x, fun _ => 0, fun _ => 0⟩

theorem ptG_im (x : Space d) : (ptG x).im = {x} := by simp [Gr.im, ptG]

theorem len_pt (D : ExtMetric (Space d)) (x : Space d) : D.len (fun _ => x) 0 0 = 0 := by
  unfold ExtMetric.len LQGMetric.MetricGeometry.curveLength
  exact eVariationOn.subsingleton _ (subsingleton_Icc_of_ge le_rfl)

theorem isPath_pt (D : ExtMetric (Space d)) (x : Space d) : IsPath D (fun _ => x) 0 0 :=
  ⟨⟨le_rfl, continuousOn_const⟩, by rw [len_pt]; exact ENNReal.zero_ne_top⟩

theorem isGr_pt (D : ExtMetric (Space d)) {V : Set (Space d)} {x : Space d} (hx : x ∈ V) : IsGr D V (ptG x) :=
  ⟨fun _ => isPath_pt D x, fun _ => continuousOn_const, by rw [ptG_im]; exact singleton_subset_iff.2 hx, by rw [ptG_im]; exact isConnected_singleton⟩

theorem mass_point (D : ExtMetric (Space d)) (w : Space d → ℝ) (x : Space d) : (ptG x).mass D w = 0 := by
  have h := isPath_pt D x
  have h0 : curveArclengthMeasure (D.pt ∘ fun _ : ℝ => x) h.curve.1 h.curve.2 h.finite = 0 := by
    exact Measure.measure_univ_eq_zero.1 ((curveArclengthMeasure_univ (D.pt ∘ fun _ : ℝ => x) h.curve.1 h.curve.2 h.finite).trans (len_pt D x))
  rw [Gr.mass]
  refine Finset.sum_eq_zero fun i _ => ?_
  change pathMeas D w (fun _ => x) 0 0 = 0
  rw [pathMeas, dite_eq_left h, h0, withDensity_zero_left, Measure.map_zero]

/-- `F ≤ 2e^{λm}` -/
theorem F_le [NeZero d] {Q : Par d} (hl : 0 ≤ Q.lam) (x : St d) : Q.F x ≤ ENNReal.ofReal (2 * Real.exp (Q.lam * Q.m)) := by
  have hV : (0 : Space d) ∈ V3 d := by
    have : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
    simp only [V3, Metric.mem_ball, dist_self]; positivity
  refine (iInf₂_le (ptG 0) (isGr_pt _ hV)).trans ?_
  rw [Par.obj, mass_point, Measure.coe_zero, Pi.zero_apply, zero_add, Fin.sum_univ_two, two_mul, ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  have h : ∀ i : Fin 2, ENNReal.ofReal (Real.exp (Q.lam * (pen Q.al Q.m Q.T i x.2 (ptG 0).im).toReal)) ≤ ENNReal.ofReal (Real.exp (Q.lam * Q.m)) := fun i =>
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal (Nat.cast_nonneg _) (by rw [ENNReal.ofReal_natCast]; exact pen_le _ _ _ _ _ _)) hl))
  exact add_le_add (h 0) (h 1)

theorem exists_tgt [NeZero d] : ∃ T : Tgt d, T.Ok := by
  let j : Fin d := ⟨0, NeZero.pos d⟩
  refine ⟨⟨![0, EuclideanSpace.single j 1], fun _ => j, fun _ => 1⟩, fun i => ?_, ?_, fun _ => Or.inl rfl⟩
  · fin_cases i <;> intro k
    · simp; norm_num
    · by_cases h : k = j <;> simp [h] <;> norm_num
  · simp; norm_num

end ChargeContinuity.SkelC
