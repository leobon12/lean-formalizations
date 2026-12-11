import PositiveQMetric.S06.FunctionalField
import PositiveQMetric.S06.GraphPath

/-!
# Graph extraction: low-barrier section points and a cheap network path

The deterministic half of SV-06.15 (`blueprint/SV-06.md`); proof of Proposition 6.2,
paper p. 27, text lines 1462–1468: "Choose a measurable near-minimizer with objective at most
`F + Cₙ`. Each marked section has average barrier at most `τm + o(m)`, so each has a point `xᵢ`
with barrier at most `2τm`. [...] The connected network contains a path between them of mass at
most `F + Cₙ`."

For every realization of the continuous fields: if `λ⁻¹ log((F+Cₙ)/Cₙ) ≤ τ m` with `τ m > 0`,
there are points `xᵢ` in the closed targets `Wᵢ` with barrier `Z_{m,n,zᵢ}(xᵢ) ≤ 2τm`, and the
literal internal LFPP distance `Dₙ(x₀,x₁;U)` (the infimum over piecewise `C¹` paths in `U`)
is at most `F + Cₙ`. The near-minimizer and the section points are existential choices; as the
blueprint notes, no measurable section point is required. (The measurable least-index
near-minimizer of SV-06.7 is `measurable_networkF_and_near_minimizer`.)
-/

set_option autoImplicit false

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

section PenaltyLower

variable {E : Type*} [TopologicalSpace E] [T2Space E] [LocallyCompactSpace E]
variable [MeasurableSpace E] [BorelSpace E]
variable {A : Set E} {coord Z : E → ℝ} {a b : ℝ}

/-- A common lower bound on the barrier along the trace bounds its averaged penalty below. -/
theorem le_sectionPenalty_of_bound (hab : a < b) (hA : IsCompact A)
    (hcoord : Continuous coord) (hZ : Continuous Z) {c : ℝ}
    (hc : ∀ x ∈ A, c ≤ Z x) (hcover : Icc a b ⊆ coord '' A) :
    c ≤ sectionPenalty A coord Z a b hcover := by
  have hmin := integrable_sectionMinimum_interval hA hcoord hZ hcover
  have hle : (∫ _t : Icc a b, c ∂sectionLevelMeasure a b) ≤ (∫ t : Icc a b,
      sectionMinimum A coord Z ⟨t.val, hcover t.property⟩ ∂sectionLevelMeasure a b) :=
    integral_mono (integrable_const c) hmin
      (fun t => le_sectionMinimum hA hcoord hZ.continuousOn _
        (fun x hx _ => hc x hx))
  unfold sectionPenalty
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (sub_pos.mpr hab).le))
  rw [integral_const, Measure.real, sectionLevelMeasure_univ,
    ENNReal.toReal_ofReal (sub_pos.mpr hab).le, smul_eq_mul]
  field_simp [(sub_pos.mpr hab).ne']

/-- An averaged penalty strictly below `c` forces a trace point with barrier below `c`. -/
theorem exists_lt_of_sectionPenalty_lt (hab : a < b) (hA : IsCompact A)
    (hcoord : Continuous coord) (hZ : Continuous Z) {c : ℝ}
    (hcover : Icc a b ⊆ coord '' A) (hlt : sectionPenalty A coord Z a b hcover < c) :
    ∃ x ∈ A, Z x < c := by
  by_contra h
  push_neg at h
  exact absurd (le_sectionPenalty_of_bound hab hA hcoord hZ h hcover) (not_le.mpr hlt)

end PenaltyLower

/-- **SV-06.15, deterministic extraction.** For every realization of the continuous fields,
a small normalized logarithm of `F` yields two target points with barrier at most `2τm`,
joined inside `U` at literal LFPP cost at most `F + Cₙ`. -/
theorem s06_extract_attachment_points {d : ℕ} (T : NetworkGeometry d) (ξ α : ℝ)
    (H : ℕ → C(Space d, ℝ)) (X : C(Space d, ℝ)) (m n : ℕ) (C : Scale)
    (lam : NetworkPenaltyParameter) {τ : ℝ} (hτm : 0 < τ * m)
    (hpen : lam.val⁻¹ * Real.log ((s06_fieldF T ξ α H X m n C lam + C.val) / C.val) ≤ τ * m) :
    ∃ x : Fin 2 → Space d,
      (∀ i, x i ∈ T.target i ∧ s06_barrier (fun k => H k) m n (T.center i) α (x i) ≤ 2 * τ * m) ∧
      weightedDistanceIn ξ X T.ambient (x 0) (x 1) ≤
        ENNReal.ofReal (s06_fieldF T ξ α H X m n C lam + C.val) := by
  classical
  set Fv := s06_fieldF T ξ α H X m n C lam with hFv
  have hlam : 0 < lam.val := zero_lt_one.trans_le lam.property
  have hC := C.property
  -- a near-minimizer with objective below `F + Cₙ`
  obtain ⟨G, hG⟩ := exists_objective_lt_networkF_add T (s06_fieldDensity ξ X)
    (fun i => s06_fieldBarrier H m n (T.center i) α) C lam hC
  change G.objective _ _ C lam < Fv + C.val at hG
  have hFpos : 0 < Fv := networkF_pos T _ _ C lam
  have hmass0 := ENNReal.toReal_nonneg
    (a := G.graph.mass (fun x => ENNReal.ofReal ((s06_fieldDensity ξ X).val x)))
  have hpenpos (i : Fin 2) : 0 ≤ C.val * Real.exp (lam.val *
      G.penalty (s06_fieldBarrier H m n (T.center i) α) i) := by positivity
  -- each marked penalty is below `τ m`
  have hU (i : Fin 2) : G.penalty (s06_fieldBarrier H m n (T.center i) α) i < τ * m := by
    have hle : C.val * Real.exp (lam.val * G.penalty (s06_fieldBarrier H m n (T.center i) α) i)
        < Fv + C.val := by
      refine lt_of_le_of_lt ?_ hG
      unfold MarkedPolygonalNetwork.objective
      fin_cases i
      · have := hpenpos 1; simp only [Fin.zero_eta, Fin.isValue] at this ⊢; linarith
      · have := hpenpos 0; simp only [Fin.mk_one, Fin.isValue] at this ⊢; linarith
    have hlt : lam.val * G.penalty (s06_fieldBarrier H m n (T.center i) α) i <
        Real.log ((Fv + C.val) / C.val) := by
      rw [Real.lt_log_iff_exp_lt (by positivity), lt_div_iff₀ hC, mul_comm]
      exact hle
    have h2 : G.penalty (s06_fieldBarrier H m n (T.center i) α) i <
        lam.val⁻¹ * Real.log ((Fv + C.val) / C.val) := by
      rw [lt_inv_mul_iff₀ hlam]; exact hlt
    exact h2.trans_le hpen
  -- a section point of barrier at most `2τm` on each mark
  have hpt (i : Fin 2) : ∃ x ∈ (G.mark i).trace,
      s06_barrier (fun k => H k) m n (T.center i) α x < 2 * τ * m := by
    have h := exists_lt_of_sectionPenalty_lt (T.interval_pos i) (G.mark i).isCompact_trace
      (T.continuous_coord i) (s06_fieldBarrier H m n (T.center i) α).val.continuous
      (c := 2 * τ * m) (G.covers i) (by
        have := hU i
        unfold MarkedPolygonalNetwork.penalty at this
        linarith)
    exact h
  choose x hxmark hxZ using hpt
  refine ⟨x, fun i => ⟨G.mark_subset_target i (hxmark i), (hxZ i).le⟩, ?_⟩
  -- a path inside the connected network between the two points
  have hx0 : x 0 ∈ G.graph.trace := G.mark_subset_graph 0 (hxmark 0)
  have hx1 : x 1 ∈ G.graph.trace := G.mark_subset_graph 1 (hxmark 1)
  obtain ⟨P, hP, hPG, hPcost⟩ := G.graph.exists_lfppPath_le_mass
    G.graph_connected.isPreconnected ξ X.continuous hx0 hx1
  have hdist : weightedDistanceIn ξ X T.ambient (x 0) (x 1) ≤ weightedLength ξ X P :=
    HigherDimLQGMetric.fieldDistIn_le_lfppLen hP (hPG.mono_right G.graph_subset)
  refine hdist.trans (hPcost.trans ?_)
  have hfin := G.density_mass_lt_top (s06_fieldDensity ξ X)
  have hmeq : G.graph.mass (fun z => ENNReal.ofReal (Real.exp (ξ * X z))) =
      ENNReal.ofReal (G.graph.mass
        (fun x => ENNReal.ofReal ((s06_fieldDensity ξ X).val x))).toReal :=
    (ENNReal.ofReal_toReal hfin.ne).symm
  rw [hmeq]
  apply ENNReal.ofReal_le_ofReal
  have hobj : (G.graph.mass (fun x => ENNReal.ofReal ((s06_fieldDensity ξ X).val x))).toReal ≤
      G.objective (s06_fieldDensity ξ X) (fun i => s06_fieldBarrier H m n (T.center i) α)
        C lam := by
    unfold MarkedPolygonalNetwork.objective
    have := hpenpos 0
    have := hpenpos 1
    linarith
  linarith

end PositiveQMetric

#print axioms PositiveQMetric.le_sectionPenalty_of_bound
#print axioms PositiveQMetric.s06_extract_attachment_points
