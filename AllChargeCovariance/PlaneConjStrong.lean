import AllChargeCovariance.PlaneConjMetric

/-!
# Reflection covariance of the planar metric

`ae_conj_covariance`: for a strong LQG metric `D` with parameter `ξ > 0` and a whole-plane field plus a continuous function `h`, almost
surely `D_{h(z̄)}(ū, v̄) = D_h(u, v)` for all `u, v`.

Proof. `h ↦ D_{h(z̄)}(ū, v̄)` is again a strong LQG metric with the same parameters, so by uniqueness it is `C · D_h`. Applying this twice
gives `C² = 1`, because conjugation is an involution and some distance is positive and finite.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal
open LQGMetric SupercriticalLQGUniqueness

namespace AllChargeCovariance.Plane

/-- The conjugated assignment. -/
def conjAssignment (D : DistC → LSCMetric) : DistC → LSCMetric := fun h => conjMetric (D (conjDist h))

private theorem image_cj_props {K : Set ℂ} {U : Opens ℂ} (hK : K ⊆ U) : cj '' K ⊆ conjOpen U := by
  rintro _ ⟨x, hx, rfl⟩
  exact cj_mem_conjOpen.2 (hK hx)

private theorem conjOpen_eq_image (U : Opens ℂ) : (conjOpen U : Set ℂ) = cj '' (U : Set ℂ) := by
  ext z
  exact ⟨fun hz => ⟨cj z, hz, cj_cj z⟩, by rintro ⟨w, hw, rfl⟩; exact cj_mem_conjOpen.2 hw⟩

theorem isConnected_conjOpen {U : Opens ℂ} (hU : IsConnected (U : Set ℂ)) : IsConnected (conjOpen U : Set ℂ) := by
  rw [conjOpen_eq_image]
  exact hU.image _ continuous_cj.continuousOn

theorem isStrong_conjAssignment {ξ : Set.Ioi (0 : ℝ)} {Q : ℝ} {D : DistC → LSCMetric} (hD : IsStrongLQGMetric ξ Q D) :
    IsStrongLQGMetric ξ Q (conjAssignment D) := by
  unfold SupercriticalLQGUniqueness.IsStrongLQGMetric
  refine ⟨measurable_conjMetric.comp (hD.1.comp measurable_conjDist), ?_, ?_, ?_, ?_, ?_⟩
  · intro Ω _ P _ h hh
    filter_upwards [hD.2.1 P _ (isGFFPlusCont_conjDist hh)] with ω hω
    exact isLengthSpace_conjMetric hω
  · intro Ω _ P _ h hh U
    obtain ⟨G, hGm, hG⟩ := hD.2.2.1 P _ (isGFFPlusCont_conjDist hh) (conjOpen U)
    refine ⟨fun k p => G (conjDistOn U k) (⟨cj p.1.1, cj_mem_conjOpen.2 p.1.2⟩, ⟨cj p.2.1, cj_mem_conjOpen.2 p.2.2⟩),
      measurable_pi_iff.2 fun p => (measurable_pi_apply _).comp (hGm.comp (measurable_conjDistOn U)), ?_⟩
    filter_upwards [hG] with ω hω
    funext p
    change (conjMetric (D (conjDist (h ω)))).internal U p = _
    rw [internal_conjMetric _ (U : Set ℂ) (conjOpen U : Set ℂ) (fun z => cj_mem_conjOpen), hω, restrictTo_conjDist]
  · intro Ω _ P _ h hh
    filter_upwards [hD.2.2.2.1 P _ (isGFFPlusCont_conjDist hh)] with ω hω f
    funext p
    change weylScale (ξ : ℝ) f (conjMetric (D (conjDist (h ω)))) p = conjMetric (D (conjDist (addFun (h ω) f))) p
    rw [weylScale_conjMetric (ξ : ℝ) _ (g := f.comp cjCM) (fun z => by simp only [ContinuousMap.comp_apply, cjCM_apply, cj_cj]),
      conjMetric_apply, conjDist_addFun]
    exact congrFun (hω (f.comp cjCM)) (cj p.1, cj p.2)
  · intro Ω _ P _ h hh r z
    filter_upwards [hD.2.2.2.2.1 P _ (isGFFPlusCont_conjDist hh) r (cj z)] with ω hω u v
    change (D (conjDist (h ω))).1 (cj ((r : ℝ) • u + z), cj ((r : ℝ) • v + z)) =
      (D (conjDist (addConst (scaleTranslateDist r z (h ω)) (Q * Real.log (r : ℝ))))).1 (cj u, cj v)
    have he : ∀ x : ℂ, cj ((r : ℝ) • x + z) = (r : ℝ) • cj x + cj z := fun x => by simp [cj]
    rw [conjDist_addConst, B2.Strong.scaleTranslateDist_eq_affineComp, conjDist_affineComp r.2,
      ← B2.Strong.scaleTranslateDist_eq_affineComp, he, he]
    exact hω (cj u) (cj v)
  · intro Ω _ P _ h hh U hU K₁ K₂ hc₁ hc₂ hn₁ hn₂ ht₁ ht₂ hs₁ hs₂ hd
    have hinj : Function.Injective cj := Complex.conjCLE.injective
    filter_upwards [hD.2.2.2.2.2 P _ (isGFFPlusCont_conjDist hh) (conjOpen U) (isConnected_conjOpen hU) (cj '' K₁) (cj '' K₂)
      (hc₁.image continuous_cj) (hc₂.image continuous_cj) (hn₁.image _ continuous_cj.continuousOn)
      (hn₂.image _ continuous_cj.continuousOn) (ht₁.image hinj) (ht₂.image hinj) (image_cj_props hs₁) (image_cj_props hs₂)
      (disjoint_image_of_injective hinj hd)] with ω hω
    unfold LSCMetric.internalSetDist at hω ⊢
    simp only [iInf_lt_iff] at hω ⊢
    obtain ⟨x, ⟨x', hx', hxe⟩, y, ⟨y', hy', hye⟩, hxy⟩ := hω
    refine ⟨⟨x', hs₁ hx'⟩, hx', ⟨y', hs₂ hy'⟩, hy', ?_⟩
    change (conjMetric (D (conjDist (h ω)))).internal U _ < ∞
    rw [internal_conjMetric _ (U : Set ℂ) (conjOpen U : Set ℂ) (fun z => cj_mem_conjOpen)]
    have h1 : (⟨cj x', cj_mem_conjOpen.2 (hs₁ hx')⟩ : (conjOpen U : Set ℂ)) = x := Subtype.ext hxe
    have h2 : (⟨cj y', cj_mem_conjOpen.2 (hs₂ hy')⟩ : (conjOpen U : Set ℂ)) = y := Subtype.ext hye
    rw [h1, h2]
    exact hxy

/-- Almost surely some pair of points has a positive finite distance. -/
theorem ae_exists_pos_finite {ξ : Set.Ioi (0 : ℝ)} {Q : ℝ} {D : DistC → LSCMetric} (hD : IsStrongLQGMetric ξ Q D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistC) (hh : IsGFFPlusCont h P) :
    ∀ᵐ ω ∂P, ∃ x y : ℂ, D (h ω) (x, y) ≠ 0 ∧ D (h ω) (x, y) ≠ ∞ := by
  have hfin := hD.2.2.2.2.2 P h hh ⊤ (by simpa using isConnected_univ) (Metric.closedBall 0 1) (Metric.closedBall 3 1)
    (isCompact_closedBall _ _) (isCompact_closedBall _ _)
    ((convex_closedBall _ _).isConnected ⟨0, by simp⟩) ((convex_closedBall _ _).isConnected ⟨3, by simp⟩)
    ⟨0, by simp, 1, by simp, by simp⟩ ⟨3, by simp, 4, by norm_num [Complex.dist_eq], by norm_num⟩
    (subset_univ _) (subset_univ _)
    (Metric.closedBall_disjoint_closedBall (by norm_num [Complex.dist_eq]))
  filter_upwards [hfin] with ω hω
  unfold LSCMetric.internalSetDist at hω
  simp only [iInf_lt_iff] at hω
  obtain ⟨x, hx, y, hy, hxy⟩ := hω
  refine ⟨x, y, fun h0 => ?_, ne_top_of_le_ne_top hxy.ne ?_⟩
  · have hxe : (x : ℂ) = y := (D (h ω)).isExtMetric.2.1 _ _ h0
    have hx' : (x : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := hx
    have hy' : (x : ℂ) ∈ Metric.closedBall (3 : ℂ) 1 := by rw [hxe]; exact hy
    exact (Metric.closedBall_disjoint_closedBall (x := (0 : ℂ)) (y := 3) (δ := 1) (ε := 1)
      (by norm_num [Complex.dist_eq])).le_bot ⟨hx', hy'⟩
  · rw [LSCMetric.internal_eq_internalEDist]
    exact LQGMetric.MetricGeometry.edist_le_internalEDist _ ((D (h ω)).pt x) ((D (h ω)).pt y)

/-- **Reflection covariance of the planar metric**, at every pair of points, for every `ξ > 0`. -/
theorem ae_conj_covariance (ξ : Set.Ioi (0 : ℝ)) (Q : ℝ) (hQ : IsLFPPExponent ξ Q) (D : DistC → LSCMetric)
    (hD : IsStrongLQGMetric ξ Q D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistC)
    (hh : IsGFFPlusCont h P) : ∀ᵐ ω ∂P, D (conjDist (h ω)) = conjMetric (D (h ω)) := by
  obtain ⟨C, hC, hEq⟩ := strongLQGMetric_unique ξ Q hQ D (conjAssignment D) hD (isStrong_conjAssignment hD)
  have h1 := hEq P h hh
  have h2 := hEq P _ (isGFFPlusCont_conjDist hh)
  have hC1 : C = 1 := by
    have : ∃ ω, (∃ x y : ℂ, D (h ω) (x, y) ≠ 0 ∧ D (h ω) (x, y) ≠ ∞) ∧
        (∀ u v : ℂ, conjAssignment D (h ω) (u, v) = ENNReal.ofReal C * D (h ω) (u, v)) ∧
        ∀ u v : ℂ, conjAssignment D (conjDist (h ω)) (u, v) = ENNReal.ofReal C * D (conjDist (h ω)) (u, v) := by
      have hall := (ae_exists_pos_finite hD P h hh).and (h1.and h2)
      exact hall.exists
    obtain ⟨ω, ⟨x, y, h0, ht⟩, e1, e2⟩ := this
    have e3 : D (h ω) (x, y) = ENNReal.ofReal C * D (conjDist (h ω)) (cj x, cj y) := by
      have h := e2 (cj x) (cj y)
      unfold conjAssignment at h
      rwa [conjDist_conjDist, conjMetric_apply, cj_cj, cj_cj] at h
    have e4 : D (conjDist (h ω)) (cj x, cj y) = ENNReal.ofReal C * D (h ω) (x, y) := e1 x y
    rw [e4, ← mul_assoc, ← ENNReal.ofReal_mul hC.le] at e3
    have e5 : ENNReal.ofReal (C * C) = 1 := by
      have := (ENNReal.mul_left_inj h0 ht (a := 1) (b := ENNReal.ofReal (C * C))).1 (by rw [one_mul]; exact e3)
      exact this.symm
    have e6 : C * C = 1 := by simpa using e5
    nlinarith
  subst hC1
  filter_upwards [h1] with ω e1
  apply Subtype.ext
  funext p
  have h := e1 (cj p.1) (cj p.2)
  unfold conjAssignment at h
  rw [conjMetric_apply, cj_cj, cj_cj, ENNReal.ofReal_one, one_mul] at h
  exact h

end AllChargeCovariance.Plane
