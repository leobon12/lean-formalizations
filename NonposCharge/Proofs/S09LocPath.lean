import NonposCharge.Proofs.S09LocPoly

/-!
# Lemma 9.3 (`lem:pathmetric`): path metrics of continuous functions

`pathMetric_locallyRegular` is the statement of the text.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

theorem intDist_pathMet (ξ : ℝ) (f : C(Space d, ℝ)) {F : Set (Space d)} {x y : Space d} (hx : x ∈ F) (hy : y ∈ F) :
    intDist (pathMet ξ f) F x y = (S04.euclideanExtMetric d).weightedDistOn (expW ξ f) F (x, y) := by
  rw [pathMet_eq_weylMet, weylMet_eq ((continuous_expW ξ f).comp S04.continuous_euclidean_val) (expW_pos ξ f)]
  exact (S04.euclideanExtMetric d).internal_weighted (expW ξ f) _ _ F ⟨x, hx⟩ ⟨y, hy⟩

/-- The infimum over polygonal paths in `F` is at most the weighted distance over all continuous paths in `F`. -/
theorem iInf_polygonal_le (ξ : ℝ) (f : C(Space d, ℝ)) {F : Set (Space d)}
    (hF : ∀ P : ℝ → Space d, ContinuousOn P (Icc 0 1) → MapsTo P (Icc 0 1) F → Chordal F P) (x y : Space d) :
    (⨅ (P : ℝ → Space d) (_ : IsPolygonal P x y) (_ : MapsTo P (Icc 0 1) F), PositiveQMetric.weightedLength ξ f P) ≤
      weylDistOn (expW ξ f) F x y := by
  refine le_weylDistOn fun P hP h0 h1 hPF => ?_
  set L := HigherDimLQGMetric.weightedLength (expW ξ f) P 0 1
  have hlim : Tendsto (fun ε : ℝ => ENNReal.ofReal (Real.exp (2 * ε)) * L) (𝓝[>] 0) (𝓝 L) := by
    have h1 : Tendsto (fun ε : ℝ => ENNReal.ofReal (Real.exp (2 * ε))) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun ε : ℝ => ENNReal.ofReal (Real.exp (2 * ε))) :=
        ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id))
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using ENNReal.Tendsto.mul_const h1 (Or.inl one_ne_zero)
  refine ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε => ?_)
  obtain ⟨γ, hγ, hγF, hγl⟩ := exists_polygonal_le ξ f hP hPF (hF P hP hPF) hε
  rw [h0, h1] at hγ
  exact (iInf_le_of_le γ (iInf₂_le hγ hγF)).trans hγl

set_option linter.unusedVariables false in
/-- **Lemma 9.3** (`lem:pathmetric`), path metrics of continuous functions. The assumptions `3 ≤ d` and `0 < ξ` are not used. -/
theorem pathMetric_locallyRegular (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (f : C(Space d, ℝ)) :
    ((∀ p, pathMet ξ f p < ∞) ∧ (Continuous fun p : Space d × Space d => pathMet ξ f p) ∧ IsLocallyRegular (pathMet ξ f) ∧
      ∀ (P : ℝ → Space d) (a b : ℝ), ((pathMet ξ f).IsCurve P a b ↔ a ≤ b ∧ ContinuousOn P (Icc a b)) ∧
        ∀ (hab : a ≤ b) (hP : ContinuousOn P (Icc a b)), ((pathMet ξ f).len P a b ≠ ∞ ↔ curveLength P a b ≠ ∞) ∧
          ∀ hL : curveLength P a b ≠ ∞, (pathMet ξ f).len P a b =
            ∫⁻ s, ENNReal.ofReal (Real.exp (ξ * f (P s))) ∂(curveArclengthMeasure P hab hP hL)) ∧
    (∀ F : Set (Space d), (IsOpen F ∨ ∃ (N : ℕ) (Q : Fin N → Set (Space d)), (∀ i, IsClosed (Q i) ∧ Convex ℝ (Q i)) ∧
        F = ⋃ i, Q i) → ∀ x ∈ F, ∀ y ∈ F,
      weightedDistanceIn ξ f F x y = intDist (pathMet ξ f) F x y ∧
      weightedDistanceIn ξ f F x y =
        ⨅ (P : ℝ → Space d) (_ : IsPolygonal P x y) (_ : MapsTo P (Icc 0 1) F), PositiveQMetric.weightedLength ξ f P) ∧
    ∀ g : C(Space d, ℝ), pathMet ξ (f + g) = weylMet (pathMet ξ f) fun x => Real.exp (ξ * g x) := by
  refine ⟨⟨pathMet_lt_top ξ f, pathMet_continuous ξ f, pathMet_isLocallyRegular ξ f, fun P a b => ⟨pathMet_isCurve_iff ξ f P a b,
    fun hab hP => ⟨pathMet_len_ne_top ξ f hab hP, fun hL => ?_⟩⟩⟩, fun F hF x hx y hy => ?_, pathMet_add ξ f⟩
  · rw [pathMet_len ξ f hP]
    exact (lintegral_arclength_eq_weightedLength (v := expW ξ f) hab hP hL ((continuous_expW ξ f).comp_continuousOn hP)).symm
  · have hch : ∀ P : ℝ → Space d, ContinuousOn P (Icc 0 1) → MapsTo P (Icc 0 1) F → Chordal F P := by
      rcases hF with hF | ⟨N, Q, hQ, rfl⟩
      · exact fun P hP hPF => chordal_of_isOpen hF hP hPF
      · exact fun P hP hPF => chordal_of_convex Q hQ hP hPF
    have h1 : intDist (pathMet ξ f) F x y ≤ weightedDistanceIn ξ f F x y := by
      rw [intDist_pathMet ξ f hx hy]
      refine (S04.fieldLfppMetric_internal_eq_euclidean_weightedDistOn ξ f F x y).ge.trans ?_
      exact fieldLfppMetric_internal_le_weightedDistanceIn ξ f F x y
    have h2 : weightedDistanceIn ξ f F x y ≤ ⨅ (P : ℝ → Space d) (_ : IsPolygonal P x y) (_ : MapsTo P (Icc 0 1) F),
        PositiveQMetric.weightedLength ξ f P :=
      le_iInf fun P => le_iInf₂ fun hP hPF => fieldDistIn_le_lfppLen (IsPolygonal.isPcw hP) hPF
    have h3 := iInf_polygonal_le ξ f hch x y
    rw [← S04.euclidean_weightedDistOn, ← intDist_pathMet ξ f hx hy] at h3
    exact ⟨(h2.trans h3).antisymm h1, h2.antisymm (h3.trans h1)⟩

end NonposCharge.Proofs
