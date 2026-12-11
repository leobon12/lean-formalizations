import PositiveQMetric.S16.RealizationInputs
import PositiveQMetric.S12.IntrinsicCompact
import PositiveQMetric.S12.IntrinsicLowerSemicontinuity
import PositiveQMetric.S12.OriginalSpaceExtraction

/-!
# Proposition 13.19 for the canonical limiting metric, from the landed §12

The canonical metric `E` of §13.6 is the limit `ρ.canonicalE hd` of a realization
`ρ : S11Realization d` of §§12.1–12.4 (PR-SV-11, commit e54312de3). Using the landed §§12.5–12.8
(PR-SV-12, commit 2caace072):

* `S16InternalLowerSemicontinuityInput` is Proposition 12.11 (SV-12.3,
  `lowerSemicontinuous_intrinsic`), whose two named inputs `MetricBallsBoundedInput` and
  `BoundedPathGermAccessInput` are the realization's `bounded_balls` (SV-11.15) and `germAccess`
  (Lemma 12.10, SV-11.23);
* `S16RationalBufferedBoxInput` follows from SV-12.2 (`intrinsic_closedCube_lt_top`) applied to
  the doubled rational cube; its `CompactPathExtractionInput` is
  `compactPathExtractionInput_of_epigraph` (SV-12.18) from the realization's epigraph convergence
  (Proposition 12.3), and its `FiniteRationalCubeCoordinateInput` (the retained prelimit internal
  rational-cube coordinates of the SV-11.1/11.2 extraction) is NOT a field or theorem of
  `S11Realization`; it is carried as the one named input.

The three other inputs were discharged in `RealizationInputs`. So Proposition 13.19 for the
canonical metric (`s16_signed_local_contract_canonical`) is conditional only on
`FiniteRationalCubeCoordinateInput ρ.Dext`.
-/

set_option autoImplicit false
noncomputable section
open Set Metric Filter Topology
open LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric

open HigherDimLFPP S11

namespace S11.S11Realization
variable {d : ℕ} (ρ : S11Realization d)

/-- `MetricBallsBoundedInput` (S12) for the realization metric: SV-11.15. -/
theorem s16_metricBallsBounded (hd : 0 < d) :
    MetricBallsBoundedInput (ρ.metric hd).toExtMetric :=
  fun x R hR => ρ.bounded_balls hd x R hR

/-- `BoundedPathGermAccessInput` (S12) for the realization metric: Lemma 12.10 (SV-11.23). -/
theorem s16_boundedPathGermAccess (hd : 3 ≤ d) :
    BoundedPathGermAccessInput (ρ.canonicalE hd) := by
  intro x hx U W hU hxU hW hxW T η hη
  obtain ⟨ρ', r, h1, h2, h3, hP⟩ := ρ.germAccess hd hx hU hxU hW hxW T hη
  refine ⟨ρ', r, h1, h2, h3, ?_⟩
  intro P a b hcurve hfin hT ⟨t, ht, hPt⟩ ⟨t', ht', hPt'⟩
  obtain ⟨y, ⟨s, hs, rfl⟩, hy, -, -, -, hint⟩ :=
    hP P a b hcurve hfin hT ⟨P t, ⟨t, ht, rfl⟩, hPt⟩ ⟨P t', ⟨t', ht', rfl⟩, hPt'⟩
  exact ⟨s, hs, hy, hint⟩

/-- `S16InternalLowerSemicontinuityInput` for the canonical metric: Proposition 12.11 (SV-12.3). -/
theorem s16_internalLsc (hd : 3 ≤ d) :
    S16InternalLowerSemicontinuityInput (ρ.canonicalE hd) :=
  fun _ hU => lowerSemicontinuous_intrinsic (ρ.metric (by omega))
    (ρ.s16_metricBallsBounded _) (ρ.s16_boundedPathGermAccess hd) hU

/-- `CompactPathExtractionInput` (S12) for the realization: SV-12.18 from Proposition 12.3. -/
theorem s16_compactPathExtraction (hd : 0 < d) :
    CompactPathExtractionInput ρ.Dext (ρ.metric hd).toExtMetric :=
  compactPathExtractionInput_of_epigraph (ρ.metric hd) ρ.Dext
    (fun n => continuous_contExtMetric_val (ρ.Dn n)) (ρ.lscTendsto hd)

/-- `S16RationalBufferedBoxInput` for the canonical metric: SV-12.2 on the doubled rational cube,
conditional on the retained cube coordinates `FiniteRationalCubeCoordinateInput ρ.Dext`. -/
theorem s16_rationalBufferedBox (hd : 3 ≤ d)
    (hcoord : FiniteRationalCubeCoordinateInput ρ.Dext) :
    S16RationalBufferedBoxInput (ρ.canonicalE hd) := by
  intro c r hr p q hp hq
  set E := ρ.canonicalE hd
  let c' : RationalCube d := (c, ⟨2 * r, by positivity⟩)
  have hrr : ((r : ℝ)) ≤ ((2 * r : ℚ) : ℝ) := by
    have : (0 : ℝ) < r := by exact_mod_cast hr
    push_cast; linarith
  have hp' : ratPt p ∈ c'.openSet := fun i => (hp i).trans_le hrr
  have hq' : ratPt q ∈ c'.openSet := fun i => (hq i).trans_le hrr
  have hfin := intrinsic_closedCube_lt_top ρ.Dext E hcoord
    (ρ.s16_compactPathExtraction (by omega)) c' p q hp' hq'
  set L := (E.internal (closure c'.openSet)
    (⟨ratPt p, subset_closure hp'⟩, ⟨ratPt q, subset_closure hq'⟩)).toReal with hLdef
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  have hδ : 0 < 2 * (L + 1) := by positivity
  have hle : E.internal (closure c'.openSet)
      (⟨ratPt p, subset_closure hp'⟩, ⟨ratPt q, subset_closure hq'⟩) ≤
      ENNReal.ofReal (2 * (L + 1) / 2) := by
    rw [show 2 * (L + 1) / 2 = L + 1 by ring, ← ENNReal.ofReal_toReal hfin.ne]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨Q, a, b, hQ, hQU, hQa, hQb, hQL⟩ :=
    s16_actual_path_of_internal_reserve E (closure c'.openSet) _ _ hδ hle
  obtain ⟨γ, hγr, hγl⟩ := s16_path_between_curve_points E hQ (s := a) (t := b)
    ⟨le_rfl, hQ.1⟩ ⟨hQ.1, le_rfl⟩
  refine ⟨γ.cast (congrArg E.pt hQa.symm) (congrArg E.pt hQb.symm), ?_, ?_⟩
  · intro t
    obtain ⟨v, hv, hve⟩ := hγr t
    have hmem : Q v ∈ c'.closedSet := c'.closure_subset_closedSet (hQU hv)
    have hcb : c'.closedSet = HigherDimLFPP.DGZ.cbox (ratPt c) (2 * r) := by
      simp [RationalCube.closedSet, c']
    change E.val (γ t) ∈ _
    rw [← hve]
    rw [hcb] at hmem
    exact hmem
  · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hγl.trans hQL.le)

end S11.S11Realization

/-- **Proposition 13.19 (SV-16.17) for the canonical limiting metric** `ρ.canonicalE hd` of a
§§12.1–12.4 realization, with every SV-16 input discharged by landed §12 theorems except the one
named input `FiniteRationalCubeCoordinateInput ρ.Dext` that the landed SV-12.2 consumes (the retained
prelimit internal rational-cube coordinates of the SV-11.1/11.2 extraction, which `S11Realization`
does not carry). -/
theorem s16_signed_local_contract_canonical {d : ℕ} (hd : 3 ≤ d) (ρ : S11Realization d)
    (hcoord : FiniteRationalCubeCoordinateInput ρ.Dext)
    (D : LSCMetric (Rd d))
    {cstar C : ℝ} (hcstar : 0 < cstar) (hcC : cstar < C)
    (hDE : ∀ x y, ENNReal.ofReal cstar * D (x, y) ≤ ρ.canonicalE hd (x, y))
    (hED : ∀ x y, ρ.canonicalE hd (x, y) ≤ ENNReal.ofReal C * D (x, y))
    {V U W : Set (Rd d)} (hO : IsOpen (V ∩ U)) (hOc : IsConnected (V ∩ U)) (hVW : V ⊆ W)
    {I : Type*} [Fintype I] [DecidableEq I]
    (S Fa : I → S16JoiningArc (ρ.canonicalE hd)) (α β : I → ℝ)
    (hαβ : ∀ i, 0 < α i ∧ α i < β i ∧ β i < 1)
    (p r : I → Fin d → ℚ) (hp : ∀ i, (Fa i).curve 1 = ratPt (p i))
    (hr : ∀ i, (S i).curve 1 = ratPt (r i))
    (hSO : ∀ i, (S i).carrier ⊆ V ∩ U) (hpO : ∀ i, ratPt (p i) ∈ V ∩ U)
    (hSS : Pairwise fun i j => Disjoint (S i).carrier (S j).carrier)
    (hFF : Pairwise fun i j => Disjoint (Fa i).carrier (Fa j).carrier)
    (hSF : ∀ i j, Disjoint (S i).carrier (Fa j).carrier)
    (aR : I → ℝ) {c₀ c₁ : ℝ} (hc₀₁ : c₀ < c₁) (haR : ∀ i, 0 < aR i)
    (hshort : ∀ i, (ρ.canonicalE hd).len (S i).curve (α i) (β i) < ENNReal.ofReal (c₀ * aR i))
    (hend : ∀ i, ENNReal.ofReal (aR i) < D ((S i).curve (α i), (S i).curve (β i)))
    {ξ A a ε₀ η₀ : ℝ} (hξ : 0 < ξ) (hA : 0 < A) (ha : 0 < a) (hε₀ : 0 < ε₀)
    (hη₀ : 0 ≤ η₀) (hreserve : 2 * η₀ < cstar * a / 4)
    {Contact : Type*} (leaf : Contact → I) (contact : Contact → Rd d)
    (access : ∀ x, Path ((ρ.canonicalE hd).pt (contact x)) ((ρ.canonicalE hd).pt (ratPt (p (leaf x)))))
    (haccess : ∀ x, pathLength (access x) ≤ ENNReal.ofReal η₀)
    (haccessRange : ∀ x t, (ρ.canonicalE hd).val (access x t) ∈ Vᶜ ∪ ⋃ i, (Fa i).carrier)
    (haccessW : ∀ x t, (ρ.canonicalE hd).val (access x t) ∈ W) :
    ∃ f : Rd d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ HasCompactSupport f ∧
      tsupport f ⊆ V ∩ U ∧
      ∃ (b Arest δ L_T : ℝ), 0 < b ∧ 0 ≤ Arest ∧ Arest = 2 * δ + L_T + 1 ∧
        (∀ x y : Contact, ∀ g : Rd d → ℝ, (∀ z ∈ W, g z = 0) →
          ∃ Q : Path (D.toExtMetric.pt (contact x)) (D.toExtMetric.pt (contact y)),
            (∀ t, D.toExtMetric.val (Q t) ∈ W) ∧
            D.toExtMetric.len (D.toExtMetric.val ∘ Q.extend) 0 1 ≠ ∞ ∧
            D.toExtMetric.weightedLen (fun z => Real.exp (-ξ * (f z + g z)))
              (D.toExtMetric.val ∘ Q.extend) 0 1 < ENNReal.ofReal (a / 2)) ∧
        (∀ (P : ℝ → Rd d) (p₀ p₁ : ℝ), p₀ ≤ p₁ → MapsTo P (Icc p₀ p₁) Vᶜ →
          D.toExtMetric.weightedLen (fun x => Real.exp (-ξ * f x)) P p₀ p₁ =
            D.toExtMetric.len P p₀ p₁) ∧
        (∀ (P : ℝ → Rd d) (p₀ p₁ : ℝ),
          S16BAdmissibleOriginalPath D.toExtMetric (fun x => Real.exp (-ξ * f x)) W A P p₀ p₁ →
          S16BActiveWitness D.toExtMetric (ρ.canonicalE hd) (fun x => Real.exp (-ξ * f x)) U b c₁ P p₀ p₁ ∨
            ∃ L : S16BOriginalLedger (ρ.canonicalE hd) P p₀ p₁, L.count ≤ Fintype.card I ∧
              L.Covers {x | 0 < f x} ∧ L.InRegion W ∧ L.insertedCost < ε₀) ∧
        (∀ (P : ℝ → Rd d) (p₀ p₁ : ℝ),
          S16BAdmissibleOriginalPath D.toExtMetric (fun x => Real.exp (-ξ * f x)) W A P p₀ p₁ →
          ∃ L : S16BOriginalLedger (ρ.canonicalE hd) P p₀ p₁, L.count ≤ 1 ∧
            L.Covers {x | 0 < f x} ∧ L.InRegion W ∧ L.insertedCost ≤ Arest) ∧
        S16BDisjointHybridStability D.toExtMetric (ρ.canonicalE hd) f W U {x | 0 < f x} ξ A b c₁ ε₀ δ L_T :=
  s16_signed_local_contract_realization hd ρ D (ρ.s16_rationalBufferedBox hd hcoord)
    (ρ.s16_internalLsc hd) hcstar hcC hDE hED hO hOc hVW S Fa α β hαβ p r hp hr hSO hpO hSS hFF
    hSF aR hc₀₁ haR hshort hend hξ hA ha hε₀ hη₀ hreserve leaf contact access haccess
    haccessRange haccessW

#print axioms S11.S11Realization.s16_internalLsc
#print axioms S11.S11Realization.s16_rationalBufferedBox
#print axioms s16_signed_local_contract_canonical

end PositiveQMetric
