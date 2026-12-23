import NonposCharge.Checks.S09
import NonposCharge.Proofs.S09LocB
import NonposCharge.Defs.Axioms
import PositiveQMetric.Appendix.A12Distance
import PositiveQMetric.S12.EnvelopeBorel
import PositiveQMetric.S01.Epigraph

/-!
# Lemma 14.2 (`lem:axstructure`): internal metrics on polycubes

* `measurable_fam_lsc`: `D ↦ D(·,·;F)` is a Borel map from the lsc metrics to `LSC(F)`.
* `fam_congr`: `D(·,·;U)` determines `D(·,·;F)` for `F ⊆ U`, for every extended metric.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

/-- The internal metric on a larger set determines the one on a smaller set: a path in `F` which has speed at most `1` for `D` has the same property for `D'`. -/
theorem intDist_le_of_internal_eq {D D' : ExtMetric (Space d)} {U F : Set (Space d)} (hF : F ⊆ U)
    (h : ∀ p : U × U, D.internal U p = D'.internal U p) (x y : Space d) : intDist D' F x y ≤ intDist D F x y := by
  refine le_of_forall_gt fun c hc => ?_
  obtain ⟨l, P, hl, hPF, h0, h1, hlc, hP⟩ := exists_unit_path hc
  have hPD : LipschitzOnWith 1 (D.pt ∘ P) (Icc 0 l) := lip_iff.2 hP
  have key : ∀ s ∈ Icc 0 l, ∀ s' ∈ Icc 0 l, s ≤ s' → D' (P s, P s') ≤ ENNReal.ofReal |s - s'| := fun s hs s' hs' hss => by
    have hsub : Icc s s' ⊆ Icc 0 l := Icc_subset_Icc hs.1 hs'.2
    let p : U × U := (⟨P s, hF (hPF hs)⟩, ⟨P s', hF (hPF hs')⟩)
    have h2 : intDist D U (P s) (P s') ≤ D.len P s s' :=
      intDist_le_len ⟨hss, hPD.continuousOn.mono hsub⟩ fun t ht => hF (hPF (hsub ht))
    have h3 := len_le_of_lip (hPD.mono hsub)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hss)]
    calc D' (P s, P s') ≤ D'.internal U p := D'.le_internal U p
      _ = D.internal U p := (h p).symm
      _ ≤ D.len P s s' := h2
      _ ≤ ENNReal.ofReal (s' - s) := h3
  have hP' : LipschitzOnWith 1 (D'.pt ∘ P) (Icc 0 l) := lip_iff.2 fun s hs s' hs' => by
    rcases le_total s s' with h | h
    · exact key s hs s' hs' h
    · rw [D'.comm, abs_sub_comm]; exact key s' hs' s hs h
  have h4 := intDist_le_len (D := D') ⟨hl, hP'.continuousOn⟩ hPF
  rw [h0, h1] at h4
  refine (h4.trans (len_le_of_lip hP')).trans_lt ?_
  rwa [sub_zero]

theorem fam_congr {D D' : ExtMetric (Space d)} {U : Set (Space d)} (F : Polycube d) (hF : (F : Set (Space d)) ⊆ U)
    (h : ∀ p : U × U, D.internal U p = D'.internal U p) : D.fam F = D'.fam F := by
  have he : D.internal F.1 = D'.internal F.1 := funext fun p =>
    le_antisymm (intDist_le_of_internal_eq hF (fun q => (h q).symm) p.1 p.2) (intDist_le_of_internal_eq hF h p.1 p.2)
  change epiOn F.1 (D.internal F.1) = epiOn F.1 (D'.internal F.1)
  rw [he]

/-- `(D, x, y) ↦ D(x,y;F)` is lsc on lsc metrics, for compact `F`. -/
theorem lsc_internal_joint {F : Set (Space d)} (hF : IsCompact F) :
    LowerSemicontinuous fun p : LSCMetric (Space d) × (Space d × Space d) => intDist p.1.toExtMetric F p.2.1 p.2.2 := by
  let m : LSCMetric (Space d) → EMetricSpace (Space d) := fun D => inferInstanceAs (EMetricSpace D.toExtMetric.Space)
  have hm : LowerSemicontinuous fun p : LSCMetric (Space d) × (Space d × Space d) =>
      Appendix.testedDistance (m p.1) p.2.1 p.2.2 :=
    Appendix.EpigraphFun.lowerSemicontinuous_eval.comp
      ((LSCMetric.isEmbedding_toEpigraph.continuous.comp continuous_fst).prodMk continuous_snd)
  have h := Appendix.lemmaA2_compact_internal_lsc m hm hF
  convert h using 2 with p
  change internalEDist (p.1.toExtMetric.pt '' F) _ _ = _
  congr 1
  ext x
  exact ⟨fun ⟨y, hy, he⟩ => he ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩

/-- `D ↦ D(·,·;F)` is a Borel map from the lsc metrics to `LSC(F)`. -/
theorem measurable_fam_lsc (F : Polycube d) : Measurable fun D : LSCMetric (Space d) => D.toExtMetric.fam F := by
  have hj := lsc_internal_joint F.isCompact
  have hf : LowerSemicontinuous fun q : LSCMetric (Space d) × (F.1 × F.1) => q.1.toExtMetric.fam F q.2 := by
    have h1 : LowerSemicontinuous fun q : LSCMetric (Space d) × (F.1 × F.1) =>
        intDist q.1.toExtMetric F q.2.1 q.2.2 := hj.comp (g := fun q : LSCMetric (Space d) × (F.1 × F.1) =>
          (q.1, ((q.2.1 : Space d), (q.2.2 : Space d)))) (by fun_prop)
    convert h1 using 2 with q
    exact epiOn_apply (hj.comp (g := fun p : F.1 × F.1 => (q.1, ((p.1 : Space d), (p.2 : Space d)))) (by fun_prop)) q.2
  refine S12.measurable_epigraphFun_of_compactMinima _ fun K hK => ?_
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have h2 := (Appendix.lowerSemicontinuous_iInf_compact_parameter
    (hf.comp (g := fun q : LSCMetric (Space d) × K => (q.1, (q.2 : F.1 × F.1))) (by fun_prop))).measurable
  simp only [iInf_subtype']
  exact h2

end NonposCharge.Proofs
