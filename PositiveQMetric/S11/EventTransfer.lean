import PositiveQMetric.S11.Prop112Allowed
import PositiveQMetric.S14.CommonWeight
import PositiveQMetric.S12.PrelimitWeyl
import PositiveQMetric.S12.WeightedTopology

/-!
# Coarse transfer of Proposition 11.2's events (S11 form)

Proposition 11.2's success events transfer from the fine field to the actual field once the
smooth coarse correction is controlled. This is the "coarse transfer" clause of Lemma 2.9's label
systems (§2.4, (2.15)); restoring the coarse field multiplies the attachment/connector constant by
`e^{ξ · osc}` (PR-SV-14 finding F1). In S11's event vocabulary:

* `s11_attachment_weighted`, `s11_connector_weighted`: if a length metric `D` satisfies S11's
  attachment (resp. connector) event with constant `C₀`, and a positive continuous weight `w`
  satisfies `m ≤ w ≤ M` on a set containing the annular band and the working set, then the
  weighted metric `D.weighted w` satisfies the same event with constant `(M/m) C₀`.
* `contExtMetric_prelimit_addFun`: the normalized prelimit metric of `h + G` (continuous `G`) is the
  `e^{ξ (G ∗ ρ_ε)}`-weighting of that of `h` (from S12's prelimit Weyl identity).
* `s11_events_addFun`: hence S11's events for `h` with constant `C₀` and a mollified correction of
  oscillation `≤ M` on the band and working set give the events for `h + G` with constant
  `e^{ξ M} C₀`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
open HigherDimLQGMetric (addFun ofCont)
open LQGMetric.MetricGeometry

namespace PositiveQMetric.S11

variable {d : ℕ}

/-- A metric path of `D` read in the weighted metric. -/
def pathToWeighted (D : ExtMetric (Space d)) (hD : D.IsLength) (w : Space d → ℝ)
    (hw : Continuous (w ∘ D.val)) (hpos : ∀ x, 0 < w x) {x y : Space d}
    (γ : Path (D.pt x) (D.pt y)) : Path ((D.weighted w hw hpos).pt x) ((D.weighted w hw hpos).pt y) :=
  γ.map (ExtMetric.continuous_to_weighted D hD w hw hpos)

theorem pathCurve_pathToWeighted (D : ExtMetric (Space d)) (hD : D.IsLength) (w : Space d → ℝ)
    (hw : Continuous (w ∘ D.val)) (hpos : ∀ x, 0 < w x) {x y : Space d}
    (γ : Path (D.pt x) (D.pt y)) :
    pathCurve (D.weighted w hw hpos) (pathToWeighted D hD w hw hpos γ) = pathCurve D γ := by
  funext t
  have h1 : (pathToWeighted D hD w hw hpos γ).extend t =
      (D.weighted w hw hpos).pt (D.val (γ.extend t)) := rfl
  simp only [pathCurve, h1, ExtMetric.val_pt]

/-- Path lengths grow by at most the upper weight bound on the path's set. -/
theorem pathLength_pathToWeighted_le (D : ExtMetric (Space d)) (hD : D.IsLength)
    (w : Space d → ℝ) (hw : Continuous (w ∘ D.val)) (hpos : ∀ x, 0 < w x) {K : Set (Space d)}
    {M : ℝ} (hhi : ∀ x ∈ K, w x ≤ M) {x y : Space d} (γ : Path (D.pt x) (D.pt y))
    (hγ : ∀ u, D.val (γ u) ∈ K) :
    pathLength (pathToWeighted D hD w hw hpos γ) ≤ ENNReal.ofReal M * pathLength γ := by
  rw [← pathCurve_len, ← pathCurve_len, pathCurve_pathToWeighted]
  have hmaps : MapsTo (pathCurve D γ) (Icc 0 1) K := fun t _ => hγ _
  exact (S14.weighted_length_bounds D w hw hpos (m := 0) (fun x _ => (hpos x).le) hhi
    (pathCurve_isCurve D γ) hmaps).2

/-- Arms of the weighted metric are arms of the original metric, with original length at most
`1/m` times the weighted length. -/
theorem B_IsArm_of_weighted (D : ExtMetric (Space d)) (w : Space d → ℝ)
    (hw : Continuous (w ∘ D.val)) (hpos : ∀ x, 0 < w x) {inner outer : RationalCube d}
    {m : ℝ} (hm : 0 < m) (hlo : ∀ x ∈ B_band inner outer, m ≤ w x)
    {P : ℝ → Space d} {a b : ℝ} (hP : B_IsArm (D.weighted w hw hpos) inner outer P a b) :
    B_IsArm D inner outer P a b ∧
      D.len P a b ≤ ENNReal.ofReal (1 / m) * (D.weighted w hw hpos).len P a b := by
  obtain ⟨⟨hab, hcont⟩, hfin, hmaps, hends⟩ := hP
  have hcurve : D.IsCurve P a b :=
    ⟨hab, (D.continuous_from_weighted w hw hpos).comp_continuousOn hcont⟩
  have hlen := S14.original_length_le_weighted D w hw hpos hm hlo hcurve hmaps
  refine ⟨⟨hcurve, ?_, hmaps, hends⟩, hlen⟩
  exact hlen.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)

/-- **Attachment events transfer to a boundedly reweighted metric.** -/
theorem s11_attachment_weighted (D : ExtMetric (Space d)) (hD : D.IsLength) (w : Space d → ℝ)
    (hw : Continuous (w ∘ D.val)) (hpos : ∀ x, 0 < w x) {inner outer : RationalCube d}
    {K : Set (Space d)} {F : Finset (Fin d → ℚ)} {C0 : ℝ≥0} {m M : ℝ} (hm : 0 < m)
    (hlo : ∀ x ∈ B_band inner outer, m ≤ w x) (hhi : ∀ x ∈ K, w x ≤ M)
    (h : S11PrelimitAttachmentEvent D inner outer K F C0) :
    S11PrelimitAttachmentEvent (D.weighted w hw hpos) inner outer K F
      (Real.toNNReal (M / m) * C0) := by
  intro P a b hP ε hε
  obtain ⟨hPD, hlen⟩ := B_IsArm_of_weighted D w hw hpos hm hlo hP
  have hMpos : 0 < max M 1 := lt_max_of_lt_right one_pos
  obtain ⟨t, ht, q, hq, γ, hγK, hγ⟩ := h P a b hPD (ε / max M 1) (div_pos hε hMpos)
  refine ⟨t, ht, q, hq, pathToWeighted D hD w hw hpos γ, fun u => hγK u, ?_⟩
  have h1 := pathLength_pathToWeighted_le D hD w hw hpos hhi γ hγK
  have hMle : ENNReal.ofReal M ≤ ENNReal.ofReal (max M 1) := ENNReal.ofReal_le_ofReal (le_max_left _ _)
  calc pathLength (pathToWeighted D hD w hw hpos γ)
      ≤ ENNReal.ofReal M * pathLength γ := h1
    _ ≤ ENNReal.ofReal M * ((C0 : ℝ≥0∞) * D.len P a b + ENNReal.ofReal (ε / max M 1)) := by
        gcongr
    _ ≤ ENNReal.ofReal M * ((C0 : ℝ≥0∞) * (ENNReal.ofReal (1 / m) *
          (D.weighted w hw hpos).len P a b)) + ENNReal.ofReal (max M 1) *
            ENNReal.ofReal (ε / max M 1) := by
        rw [mul_add]
        gcongr
    _ = ((Real.toNNReal (M / m) * C0 : ℝ≥0) : ℝ≥0∞) * (D.weighted w hw hpos).len P a b +
          ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_mul hMpos.le, mul_div_cancel₀ _ hMpos.ne']
        congr 1
        rw [ENNReal.coe_mul, ← ENNReal.ofReal.eq_1, ← mul_assoc, ← mul_assoc]
        congr 1
        rw [mul_comm (ENNReal.ofReal M) (C0 : ℝ≥0∞), mul_assoc, ← ENNReal.ofReal_mul' (by
          positivity), mul_one_div, mul_comm]

/-- **Connector events transfer to a boundedly reweighted metric.** -/
theorem s11_connector_weighted (D : ExtMetric (Space d)) (hD : D.IsLength) (w : Space d → ℝ)
    (hw : Continuous (w ∘ D.val)) (hpos : ∀ x, 0 < w x) {inner outer : RationalCube d}
    {K : Set (Space d)} {C0 : ℝ≥0} {m M : ℝ} (hm : 0 < m)
    (hlo : ∀ x ∈ B_band inner outer, m ≤ w x) (hhi : ∀ x ∈ K, w x ≤ M)
    (h : S11PrelimitConnectorEvent D inner outer K C0) :
    S11PrelimitConnectorEvent (D.weighted w hw hpos) inner outer K
      (Real.toNNReal (M / m) * C0) := by
  intro P R a b c e hP hR ε hε
  obtain ⟨hPD, hlenP⟩ := B_IsArm_of_weighted D w hw hpos hm hlo hP
  obtain ⟨hRD, hlenR⟩ := B_IsArm_of_weighted D w hw hpos hm hlo hR
  have hMpos : 0 < max M 1 := lt_max_of_lt_right one_pos
  obtain ⟨s, hs, t, ht, γ, hγK, hγ⟩ := h P R a b c e hPD hRD (ε / max M 1) (div_pos hε hMpos)
  refine ⟨s, hs, t, ht, pathToWeighted D hD w hw hpos γ, fun u => hγK u, ?_⟩
  have h1 := pathLength_pathToWeighted_le D hD w hw hpos hhi γ hγK
  have hMle : ENNReal.ofReal M ≤ ENNReal.ofReal (max M 1) := ENNReal.ofReal_le_ofReal (le_max_left _ _)
  calc pathLength (pathToWeighted D hD w hw hpos γ)
      ≤ ENNReal.ofReal M * pathLength γ := h1
    _ ≤ ENNReal.ofReal M * ((C0 : ℝ≥0∞) * (D.len P a b + D.len R c e) +
          ENNReal.ofReal (ε / max M 1)) := by gcongr
    _ ≤ ENNReal.ofReal M * ((C0 : ℝ≥0∞) * (ENNReal.ofReal (1 / m) *
          ((D.weighted w hw hpos).len P a b + (D.weighted w hw hpos).len R c e))) +
          ENNReal.ofReal (max M 1) * ENNReal.ofReal (ε / max M 1) := by
        rw [mul_add, mul_add (ENNReal.ofReal (1 / m))]
        gcongr
    _ = ((Real.toNNReal (M / m) * C0 : ℝ≥0) : ℝ≥0∞) *
          ((D.weighted w hw hpos).len P a b + (D.weighted w hw hpos).len R c e) +
          ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_mul hMpos.le, mul_div_cancel₀ _ hMpos.ne']
        congr 1
        rw [ENNReal.coe_mul, ← ENNReal.ofReal.eq_1, ← mul_assoc, ← mul_assoc]
        congr 1
        rw [mul_comm (ENNReal.ofReal M) (C0 : ℝ≥0∞), mul_assoc, ← ENNReal.ofReal_mul' (by
          positivity), mul_one_div, mul_comm]

/-! ### The prelimit Weyl identity at the level of metrics -/

open Assembly in
/-- The normalized prelimit metric is F-0's normalized approximation with normalizer `a_ε`. -/
theorem contExtMetric_prelimit_eq_normalized (p : Parameters) (ε : Scale) (h : Distribution p.d) :
    contExtMetric (prelimitMetric p ε h) =
      normalizedApproximation p.ξ.1 p.ρ ε ⟨a p ε, a_pos p ε⟩ h := by
  ext z
  rw [normalizedApproximation_apply, contExtMetric_apply, ofReal_prelimitMetric]
  rfl

/-- **Prelimit Weyl identity (metric form).** The normalized approximation of `h + G` is the
`e^{ξ (G ∗ ρ_ε)}`-weighting of that of `h`. -/
theorem normalizedApproximation_addFun (ξ : ℝ) (ρ : Mollifier d) (ε c : Scale)
    (h : Distribution d) (G : C(Space d, ℝ))
    (hw : Continuous ((fun z => Real.exp (ξ * perturbationMollified ρ ε G z)) ∘
      (normalizedApproximation ξ ρ ε c h).val))
    (hpos : ∀ z, 0 < Real.exp (ξ * perturbationMollified ρ ε G z)) :
    normalizedApproximation ξ ρ ε c (addFun h G) =
      (normalizedApproximation ξ ρ ε c h).weighted
        (fun z => Real.exp (ξ * perturbationMollified ρ ε G z)) hw hpos := by
  ext z
  have hW := (normalizedApproximation ξ ρ ε c h).weighted_isLength
    (fun z => Real.exp (ξ * perturbationMollified ρ ε G z)) hw hpos
  rw [← ExtMetric.internal_univ _ hW z.1 z.2,
    normalizedApproximation_weighted_internal ξ ρ ε c h G isOpen_univ, normalizedApproximation_apply]
  rfl

open Assembly in
/-- The normalized prelimit metric of `h + G` is the `e^{ξ (G ∗ ρ_ε)}`-weighting of that of `h`. -/
theorem contExtMetric_prelimit_addFun (p : Parameters) (ε : Scale) (h : Distribution p.d)
    (G : C(Space p.d, ℝ))
    (hw : Continuous ((fun z => Real.exp (p.ξ.1 * perturbationMollified p.ρ ε G z)) ∘
      (contExtMetric (prelimitMetric p ε h)).val))
    (hpos : ∀ z, 0 < Real.exp (p.ξ.1 * perturbationMollified p.ρ ε G z)) :
    contExtMetric (prelimitMetric p ε (addFun h G)) =
      (contExtMetric (prelimitMetric p ε h)).weighted
        (fun z => Real.exp (p.ξ.1 * perturbationMollified p.ρ ε G z)) hw hpos := by
  have hw' : Continuous ((fun z => Real.exp (p.ξ.1 * perturbationMollified p.ρ ε G z)) ∘
      (normalizedApproximation p.ξ.1 p.ρ ε ⟨a p ε, a_pos p ε⟩ h).val) := by
    rw [← contExtMetric_prelimit_eq_normalized]; exact hw
  ext z
  rw [ExtMetric.weighted_apply, contExtMetric_prelimit_eq_normalized p ε h,
    contExtMetric_prelimit_eq_normalized p ε (addFun h G),
    normalizedApproximation_addFun p.ξ.1 p.ρ ε _ h G hw' hpos, ExtMetric.weighted_apply]

open Assembly in
/-- **Coarse transfer of S11's events (Proposition 11.2 / Lemma 2.9's transfer clause).** If the
normalized prelimit metric of `h` satisfies S11's attachment and connector events with constant
`C₀`, and the mollified correction `G ∗ ρ_ε` lies in `[lo, lo + M]` on the band and on the working
set, then the normalized prelimit metric of `h + G` satisfies them with constant `e^{ξ M} C₀`. -/
theorem s11_events_addFun (p : Parameters) (ε : Scale) (h : Distribution p.d)
    (G : C(Space p.d, ℝ)) {inner outer : RationalCube p.d} {K : Set (Space p.d)}
    {F : Finset (Fin p.d → ℚ)} {C0 : ℝ≥0} {lo M : ℝ}
    (hlo : ∀ x ∈ B_band inner outer, lo ≤ perturbationMollified p.ρ ε G x)
    (hhi : ∀ x ∈ K, perturbationMollified p.ρ ε G x ≤ lo + M)
    (hA : S11PrelimitAttachmentEvent (contExtMetric (prelimitMetric p ε h)) inner outer K F C0)
    (hC : S11PrelimitConnectorEvent (contExtMetric (prelimitMetric p ε h)) inner outer K C0) :
    S11PrelimitAttachmentEvent (contExtMetric (prelimitMetric p ε (addFun h G))) inner outer K F
        (Real.toNNReal (Real.exp (p.ξ.1 * M)) * C0) ∧
      S11PrelimitConnectorEvent (contExtMetric (prelimitMetric p ε (addFun h G))) inner outer K
        (Real.toNNReal (Real.exp (p.ξ.1 * M)) * C0) := by
  set D := contExtMetric (prelimitMetric p ε h) with hDdef
  have hDlen : D.IsLength := contExtMetric_isLength _ (prelimitMetric_isLength p ε h)
  let w : Space p.d → ℝ := fun z => Real.exp (p.ξ.1 * perturbationMollified p.ρ ε G z)
  have hw : Continuous (w ∘ D.val) :=
    (Real.continuous_exp.comp (continuous_const.mul
      (perturbationMollified p.ρ ε G).continuous)).comp (continuous_contExtMetric_val _)
  have hpos : ∀ z, 0 < w z := fun z => Real.exp_pos _
  have hξ : 0 ≤ p.ξ.1 := p.ξ.2.le
  have hwlo : ∀ x ∈ B_band inner outer, Real.exp (p.ξ.1 * lo) ≤ w x := fun x hx =>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hlo x hx) hξ)
  have hwhi : ∀ x ∈ K, w x ≤ Real.exp (p.ξ.1 * (lo + M)) := fun x hx =>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hhi x hx) hξ)
  have hratio : Real.exp (p.ξ.1 * (lo + M)) / Real.exp (p.ξ.1 * lo) = Real.exp (p.ξ.1 * M) := by
    rw [← Real.exp_sub]; congr 1; ring
  have heq := contExtMetric_prelimit_addFun p ε h G hw hpos
  rw [heq]
  have h1 := s11_attachment_weighted D hDlen w hw hpos (Real.exp_pos _) hwlo hwhi hA
  have h2 := s11_connector_weighted D hDlen w hw hpos (Real.exp_pos _) hwlo hwhi hC
  rw [hratio] at h1 h2
  exact ⟨h1, h2⟩

end PositiveQMetric.S11

#print axioms PositiveQMetric.S11.s11_attachment_weighted
#print axioms PositiveQMetric.S11.s11_connector_weighted
#print axioms PositiveQMetric.S11.contExtMetric_prelimit_addFun
#print axioms PositiveQMetric.S11.s11_events_addFun
