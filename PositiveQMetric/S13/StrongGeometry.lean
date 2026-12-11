import PositiveQMetric.S13.EscapeLaw
import PositiveQMetric.S13.Geodesics
import PositiveQMetric.S13.Completeness
import PositiveQMetric.S13.LocalVersion
import PositiveQMetric.Appendix.A12Field

/-!
# Geometry of an arbitrary strong assignment

Blueprint SV-13.8–SV-13.11, paper Lemma 13.1, text lines 2787–2816.
The four shared clauses are `Assembly.PreStrong`; the covariance clause is
given at arbitrary positive Q, since the shared `Assembly.ExactCovariance`
currently specializes Q to the LFPP exponent. There is no canonicality,
upper moment, finite-distance, or subcriticality assumption on the rule.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
open HigherDimLQGMetric
open HigherDimLQGMetric.DGZ (linfDist)
open HigherDimLFPP.DGZ (cbox obox)

namespace PositiveQMetric.S13

/-- SV-13.8–SV-13.10: all curves, bounded sets, finite components and finite
endpoint pairs are controlled on one event for the base field. -/
theorem ae_strong_geometry (p : Assembly.Parameters) (D : Assembly.Rule p)
    (hD : Assembly.PreStrong p D) {Q : ℝ} (hQ : 0 < Q)
    (hcov : ∀ r : Scale, ∀ᵐ h ∂normLGFLaw p.d, ∀ x y : Space p.d,
      D h (r.1 • x, r.1 • y) = D (addConst (affineComp r.1 0 h)
        (Q * Real.log r.1)) (x, y)) :
    ∀ᵐ h ∂normLGFLaw p.d,
      (∀ (P : ℝ → Space p.d) (a b : ℝ), (D h).toExtMetric.IsCurve P a b →
        (D h).toExtMetric.len P a b < ⊤ →
          Bornology.IsBounded (P '' Icc a b) ∧ ContinuousOn P (Icc a b)) ∧
      (∀ (x : Space p.d) (B : ℝ≥0∞), B < ⊤ →
        Bornology.IsBounded {y | D h (x, y) ≤ B}) ∧
      (∀ A : Set (Space p.d), (∃ B : ℝ≥0∞, B < ⊤ ∧
        ∀ x ∈ A, ∀ y ∈ A, D h (x, y) ≤ B) → Bornology.IsBounded A) ∧
      (∀ x : Space p.d, CompleteSpace ((D h).toExtMetric.Component x)) ∧
      (∀ x y : Space p.d, D h (x, y) < ⊤ →
        ∃ γ : ℝ → Space p.d, γ 0 = x ∧ γ (D h (x, y)).toReal = y ∧
          ContinuousOn γ (Icc 0 (D h (x, y)).toReal) ∧
          ∀ s ∈ Icc 0 (D h (x, y)).toReal, ∀ t ∈ Icc 0 (D h (x, y)).toReal,
            D h (γ s, γ t) = ENNReal.ofReal |s - t|) := by
  have hd : 2 ≤ p.d := by have := p.dimension; omega
  let := (normLGFLaw_spec_holds p.d hd).1
  have hbase := (normLGFLaw_spec_holds p.d hd).2.1
  obtain ⟨R, hR, hgap, hbarriers⟩ := ae_strong_sparse_crossings p D hD hQ hcov
  filter_upwards [hbarriers, hD.length (normLGFLaw p.d) id hbase.1.isLGFPlusCont] with h hb hL
  have hbar : SparseEscapeBarriers (D h) (linfDist 0) := by
    refine ⟨R, hR, hgap, hb.mono fun j hj => ?_⟩
    rwa [cross_eq_level_iInf _ _ (hgap j).1 (mul_pos two_pos (hgap j).1)] at hj
  have hballs := bounded_balls_of_sparseBarriers (D h) hL (linfDist 0)
    (HigherDimLQGMetric.DGZ.continuous_linfDist 0)
    (HigherDimLQGMetric.DGZ.linfDist_nonneg 0) (isCompact_linfDist_sublevel 0) hbar
  have hunit : ∀ x : Space p.d, Bornology.IsBounded {y | D h (x, y) ≤ 1} :=
    fun x => hballs x (by simp)
  exact ⟨fun P a b hP hlen => finiteCurve_euclideanContinuous (D h) (linfDist 0)
      (HigherDimLQGMetric.DGZ.continuous_linfDist 0)
      (HigherDimLQGMetric.DGZ.linfDist_nonneg 0) (isCompact_linfDist_sublevel 0) hbar hP hlen,
    fun x B hB => hballs x hB,
    fun A hA => bounded_sets_of_bounded_balls (D h) (fun x B hB => hballs x hB) hA,
    complete_component_of_bounded_unitBalls (D h) hunit,
    fun x y hfin => exists_unit_geodesic (D h) hL (fun x B hB => hballs x hB) hfin⟩

/-- SV-13.11: a fixed buffered shell has a positive finite crossing and a
version measurable with respect to the actual restricted field. The buffer
is fixed before the almost-sure quantifier. -/
theorem strong_cross_local_version (p : Assembly.Parameters) (D : Assembly.Rule p)
    (hD : Assembly.PreStrong p D) {Q : ℝ} (hQ : 0 < Q)
    (hcov : ∀ r : Scale, ∀ᵐ h ∂normLGFLaw p.d, ∀ x y : Space p.d,
      D h (r.1 • x, r.1 • y) = D (addConst (affineComp r.1 0 h)
        (Q * Real.log r.1)) (x, y))
    (z : Space p.d) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (U : TopologicalSpace.Opens (Space p.d)) (hU : cbox z b \ obox z a ⊆ U) :
    ∃ Y : Distribution p.d → ℝ≥0∞,
      Measurable[MeasurableSpace.comap (restrictTo U) inferInstance] Y ∧
      ∀ᵐ h ∂normLGFLaw p.d,
        0 < cross (D h).toExtMetric z a b ∧ cross (D h).toExtMetric z a b < ⊤ ∧
        cross (D h).toExtMetric z a b = internalCross (D h).toExtMetric U z a b ∧
        Y h = cross (D h).toExtMetric z a b := by
  have hd : 2 ≤ p.d := by have := p.dimension; omega
  let μ := normLGFLaw p.d
  let := (normLGFLaw_spec_holds p.d hd).1
  have hbase := (normLGFLaw_spec_holds p.d hd).2.1
  obtain ⟨F, _, hF⟩ := hD.locality μ id hbase.1.isLGFPlusCont U
  have hgeo := ae_strong_geometry p D hD hQ hcov
  have hL := hD.length μ id hbase.1.isLGFPlusCont
  let G : Set (Distribution p.d) := {h |
    (∀ (P : ℝ → Space p.d) (a b : ℝ), (D h).toExtMetric.IsCurve P a b →
      (D h).toExtMetric.len P a b < ⊤ → ContinuousOn P (Icc a b)) ∧
    (D h).toExtMetric.IsLength ∧
    ∀ p : U × U, Assembly.internal (D h) U p.1 p.2 = F (restrictTo U h) p}
  have hG : ∀ᵐ h ∂μ, h ∈ G := by
    filter_upwards [hgeo, hL, hF] with h hg hl hf
    exact ⟨fun P a b hP hlen => (hg.1 P a b hP hlen).2, hl, hf⟩
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hG)
  let S := Nᶜ
  have hS : MeasurableSet S := hNm.compl
  have hSae : ∀ᵐ h ∂μ, h ∈ S := by
    change ∀ᵐ h ∂μ, h ∉ N
    exact ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hN0)
  have hSG : ∀ h ∈ S, h ∈ G := by
    intro h hh
    by_contra hn
    exact hh (hN hn)
  have htrim : ∀ h ∈ S,
      cross (D h).toExtMetric z a b = internalCross (D h).toExtMetric U z a b := by
    intro h hh
    exact cross_eq_internalCross (D h) (hSG h hh).2.1
      (fun hp hl => (hSG h hh).1 _ _ _ hp hl) z hab U hU
  have hconst : ∀ h ∈ S, ∀ h' ∈ S, restrictTo U h = restrictTo U h' →
      cross (D h).toExtMetric z a b = cross (D h').toExtMetric z a b := by
    intro h hh h' hh' heq
    rw [htrim h hh, htrim h' hh']
    unfold internalCross ExtMetric.internalSetDist
    refine iInf_congr fun x => iInf_congr fun _ => iInf_congr fun y => iInf_congr fun _ => ?_
    exact ((hSG h hh).2.2 (x, y)).trans
      ((congrArg (fun t => F t (x, y)) heq).trans ((hSG h' hh').2.2 (x, y)).symm)
  obtain ⟨Y, hY, heq⟩ := local_version_of_fiber_const μ (restrictTo U)
    (measurable_restrictTo U) (fun h => cross (D h).toExtMetric z a b)
    (measurable_cross_rule p D hD.borel z a b) hS hSae hconst
  refine ⟨Y, hY, ?_⟩
  filter_upwards [hSae, heq,
    ae_cross_pos_finite p D hD μ id hbase.1.isLGFPlusCont z ha hab] with h hs hy hpos
  exact ⟨hpos.1, hpos.2, htrim h hs, hy⟩

end PositiveQMetric.S13

#print axioms PositiveQMetric.S13.ae_strong_geometry
#print axioms PositiveQMetric.S13.strong_cross_local_version
