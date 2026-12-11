import PositiveQMetric.Bridges.IndepStrongTest
import PositiveQMetric.S14.BridgedStrongGeom
import PositiveQMetric.S14.BridgedStrongHind
import PositiveQMetric.S14.BridgedReplica

/-!
# INDEP-1 round 6: E-24's local mixed-success test for a strong competitor (ruling Q28)

I15's input R1 (`i15_R1_of_fineEdge`, PR-SV-14 round 7) needs
`E24MixedSuccessLocalTestInput p D Ecan a b` for **every strong competitor** `D` paired with the
canonical rule. The canonical-pair proof (`e24_mixedSuccessLocalTest_of_geometry`) used rational
density of both rules, which the paper does not claim for strong rules (PR-SV-14's F20). Here the
paper's own route, SV-14.16, is followed and no property of `D` beyond `PreStrong` is used:

1. **Pin removal.** With `g = h - h_r(z)` (recentred by the sphere average), Weyl's rule for a
   constant makes `D g = e^{-ξ h_r(z)} D h` and the same for `E`; mixed success is invariant under
   a common scaling (`MixedSuccess.scaleR`, `mixedSuccess_of_scaleR`).
2. **The middle event.** `G = {¬ StrongTest(D g, E g) at (ε/2, A/2)}` (curve codes, Lemma A.2's
   constrained costs on a compact exhaustion of the working annulus). Then
   `¬MS(ε, A) ⊆ G ⊆ ¬MS(ε/2, A/2)` a.s. (`mixedSuccess_of_strongTest`,
   `strongTest_of_mixedSuccess`; the second uses only that `E` is a length metric with bounded
   balls, which holds for every strong rule, `strong_ae_geometry`).
3. **Null-measurability.** `G` is the preimage of a projection of a Borel set of
   (A.4 metric codes) × (arm codes) under the Borel code map `h ↦ (epi D(g), epi E(g))`
   (Lemma A.8, `nullMeasurableSet_strongTest_failure`).
4. **Locality.** `PreStrong` locality makes the internal metrics of `D g` and `E g` on the
   working annulus functions of the recentred restriction; the test only sees those internal
   metrics (`strongTest_congr`); A.8's selection (`e24_localVersion_of_fiber`) gives a version
   measurable for the field on the annulus `ann(z, r/4, (3√d+2) r)` modulo constants.

Results: `strongMixedLocalTest_r`, `e24_mixedSuccessLocalTest_strongPair`
(`E24MixedSuccessLocalTestInput p D E (1/4) (3√d+2)` for `PreStrong D` and `Strong E`),
`i15_hloc_strong` (exactly the `hloc` hypothesis of `i15_R1_of_fineEdge`) and
`i15_R1_of_fineEdgeMoments` (I15's R1 with that hypothesis discharged).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric.Bridges

open Assembly S14 Interfaces

attribute [local instance] epigraphBorel

/-- Bounded balls survive a positive scaling. -/
theorem balls_scaleR {d : ℕ} {M : ExtMetric (Fin d → ℝ)} {l : ℝ} (hl : 0 < l)
    (hM : ∀ (x : Fin d → ℝ) (R : ℝ≥0∞), R < ⊤ → Bornology.IsBounded {y | M (x, y) ≤ R}) :
    ∀ (x : Fin d → ℝ) (R : ℝ≥0∞), R < ⊤ →
      Bornology.IsBounded {y | M.scaleR hl (x, y) ≤ R} := by
  intro x R hR
  have hl0 : ENNReal.ofReal l ≠ 0 := (ENNReal.ofReal_pos.2 hl).ne'
  refine (hM x (R / ENNReal.ofReal l) (ENNReal.div_lt_top hR.ne hl0)).subset fun y hy => ?_
  change ENNReal.ofReal l * M (x, y) ≤ R at hy
  change M (x, y) ≤ R / ENNReal.ofReal l
  rw [ENNReal.le_div_iff_mul_le (Or.inl hl0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact hy

/-- **E-24's sandwich for one annulus**, every `(ε, A)`, for a `PreStrong` rule `D` and a
`PreStrong` rule `E` with a.s. bounded balls. -/
theorem strongMixedLocalTest_r (p : Parameters) {D E : Rule p} (hDpre : PreStrong p D)
    (hEpre : PreStrong p E)
    (hEb : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (E h).toExtMetric)
    (ε A : ℝ) (z : Fin p.d → ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ F : Set (Distribution p.d),
      MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
        (fieldAnn z r : Set (Space p.d))] F ∧
      (∀ᵐ h ∂i11Law p, ¬ S14.MixedSuccess (S14.LSCMetric.toFin (D h)).toExtMetric
        (S14.LSCMetric.toFin (E h)).toExtMetric ε A 3 z r → h ∈ F) ∧
      (∀ᵐ h ∂i11Law p, h ∈ F → ¬ S14.MixedSuccess (S14.LSCMetric.toFin (D h)).toExtMetric
        (S14.LSCMetric.toFin (E h)).toExtMetric (ε / 2) (A / 2) 3 z r) := by
  set c : Distribution p.d → ℝ := fun h =>
    -HigherDimLQGMetric.sphereAvg h r (coordEquiv p.d z) with hcdef
  set gf : Distribution p.d → Distribution p.d := fun h =>
    HigherDimLQGMetric.addConst h (c h) with hgfdef
  have hcm : Measurable c :=
    (HigherDimLQGMetric.measurable_sphereAvg_left r (coordEquiv p.d z)).neg
  have hid := (i11_isNormalizedLGF_id p).1.isLGFPlusCont
  have hg : HigherDimLQGMetric.IsLGFPlusCont gf (i11Law p) := hid.addConst hcm
  obtain ⟨FD, -, hlocD⟩ := hDpre.locality (i11Law p) gf hg (workOpen z r)
  obtain ⟨FE, -, hlocE⟩ := hEpre.locality (i11Law p) gf hg (workOpen z r)
  -- the middle event, on the recentred field
  set G : Set (Distribution p.d) := {h | ¬ StrongTest
      (fun x y => (S14.LSCMetric.toFin (D (gf h))).toExtMetric (x, y))
      (fun x y => (S14.LSCMetric.toFin (E (gf h))).toExtMetric (x, y)) z r (ε / 2) (A / 2)}
    with hGdef
  have hGm : NullMeasurableSet G (i11Law p) := by
    have hσ : Measurable (fun h : Distribution p.d =>
        ((epi (D (gf h)), epi (E (gf h))) : SCodes p.d)) :=
      (hDpre.borel.comp hg.1).prodMk (hEpre.borel.comp hg.1)
    exact nullMeasurableSet_strongTest_failure (i11Law p) _ hσ z r (ε / 2) (A / 2)
  -- the good set: locality identities on the working annulus
  let Good : Distribution p.d → Prop := fun h =>
    (∀ q : (workOpen (d := p.d) z r) × (workOpen (d := p.d) z r),
      internal (D (gf h)) (workOpen (d := p.d) z r) q.1 q.2 =
        FD (HigherDimLQGMetric.restrictTo (workOpen z r) (gf h)) q) ∧
    (∀ q : (workOpen (d := p.d) z r) × (workOpen (d := p.d) z r),
      internal (E (gf h)) (workOpen (d := p.d) z r) q.1 q.2 =
        FE (HigherDimLQGMetric.restrictTo (workOpen z r) (gf h)) q)
  have hGood : ∀ᵐ h ∂i11Law p, Good h := by
    filter_upwards [hlocD, hlocE] with h h1 h2
    exact ⟨h1, h2⟩
  have hsame : ∀ (M : Rule p)
      (FM : HigherDimLQGMetric.DistOn (workOpen (d := p.d) z r) →
        ((workOpen (d := p.d) z r) × (workOpen (d := p.d) z r) → ℝ≥0∞))
      (h h' : Distribution p.d),
      (∀ q : (workOpen (d := p.d) z r) × (workOpen (d := p.d) z r),
        internal (M (gf h)) (workOpen (d := p.d) z r) q.1 q.2 =
          FM (HigherDimLQGMetric.restrictTo (workOpen z r) (gf h)) q) →
      (∀ q : (workOpen (d := p.d) z r) × (workOpen (d := p.d) z r),
        internal (M (gf h')) (workOpen (d := p.d) z r) q.1 q.2 =
          FM (HigherDimLQGMetric.restrictTo (workOpen z r) (gf h')) q) →
      HigherDimLQGMetric.restrictTo (workOpen z r) (gf h) =
        HigherDimLQGMetric.restrictTo (workOpen z r) (gf h') →
      E24SameInternal (S14.LSCMetric.toFin (M (gf h))).toExtMetric
        (S14.LSCMetric.toFin (M (gf h'))).toExtMetric (workingAnnulus z r) := by
    intro M FM h h' hh hh' hrec x hx y hy
    rw [internalEDist_toFin, internalEDist_toFin]
    have hx' : coordEquiv p.d x ∈ workOpen (d := p.d) z r := mem_image_of_mem _ hx
    have hy' : coordEquiv p.d y ∈ workOpen (d := p.d) z r := mem_image_of_mem _ hy
    have e1 := hh (⟨_, hx'⟩, ⟨_, hy'⟩)
    have e2 := hh' (⟨_, hx'⟩, ⟨_, hy'⟩)
    rw [hrec] at e1
    exact e1.trans e2.symm
  have hfib : ∀ h h' : Distribution p.d, Good h → Good h' →
      e24Recentered (workOpen z r) (coordEquiv p.d z) r h =
        e24Recentered (workOpen z r) (coordEquiv p.d z) r h' → (h ∈ G ↔ h' ∈ G) := by
    intro h h' hgh hgh' hrec
    have hrec' : HigherDimLQGMetric.restrictTo (workOpen z r) (gf h) =
        HigherDimLQGMetric.restrictTo (workOpen z r) (gf h') := hrec
    have hD := hsame D FD h h' hgh.1 hgh'.1 hrec'
    have hE := hsame E FE h h' hgh.2 hgh'.2 hrec'
    constructor
    · intro hn ht
      exact hn (strongTest_congr hr hD.symm hE.symm ht)
    · intro hn ht
      exact hn (strongTest_congr hr hD hE ht)
  obtain ⟨F, hFm, hFeq⟩ := e24_localVersion_of_fiber p (J := fieldAnn z r) (V := workOpen z r)
    (workOpen_le_fieldAnn z hr) (coordEquiv p.d z) hr (sphere_subset_fieldAnn z hr) G hGm Good
    hGood hfib
  -- Weyl's rule for the constant
  have hscale : ∀ (M : Rule p) (h : Distribution p.d),
      (∀ x y : Space p.d, M (HigherDimLQGMetric.addConst h (c h)) (x, y) =
        ENNReal.ofReal (Real.exp (p.ξ.1 * c h)) * M h (x, y)) →
      (S14.LSCMetric.toFin (M (gf h))).toExtMetric =
        (S14.LSCMetric.toFin (M h)).toExtMetric.scaleR (Real.exp_pos (p.ξ.1 * c h)) := by
    intro M h hw
    ext q
    exact hw _ _
  refine ⟨F, hFm, ?_, ?_⟩
  · filter_upwards [hFeq, ae_rule_addConst hDpre c, ae_rule_addConst hEpre c]
      with h hF hwd hwe hns
    have hmem : h ∈ G := by
      intro ht
      have hms := mixedSuccess_of_strongTest (S14.LSCMetric.toFin (D (gf h)))
        (S14.LSCMetric.toFin (E (gf h))) hr ht
      rw [hscale D h hwd, hscale E h hwe] at hms
      exact hns (mixedSuccess_of_scaleR _ hms)
    have e : (h ∈ G) = (h ∈ F) := hF
    rw [e] at hmem
    exact hmem
  · filter_upwards [hFeq, ae_rule_addConst hDpre c, ae_rule_addConst hEpre c, hEb,
      hEpre.length (i11Law p) gf hg] with h hF hwd hwe heb hlen hFh hms
    have e : (h ∈ G) = (h ∈ F) := hF
    have hG' : h ∈ G := by rw [e]; exact hFh
    apply hG'
    have hms' := hms.scaleR (Real.exp_pos (p.ξ.1 * c h))
    rw [← hscale D h hwd, ← hscale E h hwe] at hms'
    refine strongTest_of_mixedSuccess (S14.LSCMetric.toFin (D (gf h)))
      (S14.LSCMetric.toFin (E (gf h))) (isLength_toFin _ hlen) ?_ hr hms'
    rw [hscale E h hwe]
    exact balls_scaleR _ (balls_toFin (E h) heb)

/-- **E-24's sandwich-form locality input for a `PreStrong` rule paired with a strong rule**,
`a = 1/4`, `b = 3√d + 2`. No rational density, germ access or point finiteness of `D` is used. -/
theorem e24_mixedSuccessLocalTest_strongPair (p : Parameters) {D E : Rule p}
    (hDpre : PreStrong p D) (hE : Strong p E) :
    E24MixedSuccessLocalTestInput p D E (1 / 4) (mlB p.d) := by
  obtain ⟨α, -, hgeo⟩ := S14.strong_ae_geometry hE
  have hEb : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (E h).toExtMetric := by
    filter_upwards [hgeo] with h hh
    exact hh.1
  intro ε A z m
  exact strongMixedLocalTest_r p hDpre hE.2.1 hEb ε A z (r := (2⁻¹ : ℝ) ^ m) (by positivity)

/-- **Ruling Q28's statement**: exactly the hypothesis `hloc` of `i15_R1_of_fineEdge`, for every
strong competitor `D` paired with the canonical rule. -/
theorem i15_hloc_strong (p : Parameters) :
    ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → Normalized Ecan →
      ∀ D : Rule p, Strong p D →
        ∃ a b : ℝ, 0 < a ∧ a < b ∧ E24MixedSuccessLocalTestInput p D Ecan a b :=
  fun _ _ hE _ _ hD => ⟨1 / 4, mlB p.d, by norm_num, mlB_gt p.d,
    e24_mixedSuccessLocalTest_strongPair p hD.2.1 hE⟩

/-- **I15's input R1** with its local-test hypothesis discharged: only the canonical rule's
fine-edge moments remain. -/
theorem i15_R1_of_fineEdgeMoments (p : Parameters)
    (hmomE : ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → Normalized Ecan →
      ∀ _ : NeZero p.d, Nonempty (PowerFineEdgeMoments p Ecan)) :
    ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → Normalized Ecan →
      I15StrongProfileDenseInput p Ecan (i15PowerProfile p) :=
  S14.i15_R1_of_fineEdge p hmomE (i15_hloc_strong p)

end PositiveQMetric.Bridges

#print axioms PositiveQMetric.Bridges.strongMixedLocalTest_r
#print axioms PositiveQMetric.Bridges.e24_mixedSuccessLocalTest_strongPair
#print axioms PositiveQMetric.Bridges.i15_hloc_strong
#print axioms PositiveQMetric.Bridges.i15_R1_of_fineEdgeMoments
