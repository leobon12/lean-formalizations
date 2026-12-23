import NonposCharge.Proofs.S10LocB
import NonposCharge.Proofs.S10LimD
import PositiveQMetric.S12.EnvelopeBorel

/-!
# Theorem 10.1 (`thm:local`), seventh part: the function `Ψ`

`psi M F (x,y) = sup_{F' ⋑ F} M^{F'}(x,y)`, (10.2). It is a Borel function of `M` (`measurable_psi`), and it gives the internal metrics of `famMet M` if (10.2) holds (`famMet_fam`).
Hence `M ↦ famMet M` is almost everywhere measurable (`aemeasurable_famMet`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.S10Loc

variable {d : ℕ}

/-- `F × F ⊆ F' × F'`. -/
def inclIn {F F' : Polycube d} (h : F.Inside F') (p : F.1 × F.1) : F'.1 × F'.1 :=
  (⟨p.1, interior_subset (h p.1.2)⟩, ⟨p.2, interior_subset (h p.2.2)⟩)

theorem continuous_inclIn {F F' : Polycube d} (h : F.Inside F') : Continuous (inclIn h) :=
  (Continuous.subtype_mk (continuous_subtype_val.comp continuous_fst) _).prodMk (Continuous.subtype_mk (continuous_subtype_val.comp continuous_snd) _)

theorem lsc_psi {Y : Type*} [TopologicalSpace Y] {F : Polycube d} {m : Y → FamLSC d} (hm : Continuous m) {q : Y → F.1 × F.1} (hq : Continuous q) :
    LowerSemicontinuous fun y => ⨆ (F' : Polycube d) (h : F.Inside F'), m y F' (inclIn h (q y)) :=
  lowerSemicontinuous_iSup fun F' => lowerSemicontinuous_iSup fun h =>
    (Appendix.EpigraphFun.lowerSemicontinuous_eval (X := F'.1 × F'.1)).comp
      (((continuous_apply F').comp hm).prodMk ((continuous_inclIn h).comp hq))

/-- (10.2) -/
def psi (M : FamLSC d) : FamLSC d := fun F =>
  ⟨fun p => ⨆ (F' : Polycube d) (h : F.Inside F'), M F' (inclIn h p), lsc_psi continuous_const continuous_id⟩

theorem measurable_psi : Measurable (psi : FamLSC d → FamLSC d) := by
  have := S10Lim.compactSpace_famLSC (d := d)
  have := S10Lim.metrizableSpace_famLSC (d := d)
  have := S10Lim.borelSpace_famLSC (d := d)
  refine measurable_pi_iff.2 fun F => S12.measurable_epigraphFun_of_compactMinima _ fun K hK => ?_
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have h1 : LowerSemicontinuous fun q : FamLSC d × K => ⨆ (F' : Polycube d) (h : F.Inside F'), q.1 F' (inclIn h q.2) :=
    lsc_psi continuous_fst (continuous_subtype_val.comp continuous_snd)
  have h2 := (Appendix.lowerSemicontinuous_iInf_compact_parameter h1).measurable
  simp only [iInf_subtype']
  exact h2

theorem famMet_fam {M : FamLSC d} (hr : IsLocallyRegular (famMet M)) (ho : IsOuterLimit (famMet M) M) : (famMet M).fam = psi M := by
  funext F
  refine Appendix.EpigraphFun.ext fun p => ?_
  rw [hr.fam_apply F p, ho F p]
  rfl

/-- `famMet` is measurable up to a null set. -/
theorem aemeasurable_famMet {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {m : Y → FamLSC d} (hm : Measurable m)
    (h : ∀ᵐ y ∂μ, IsLocallyRegular (famMet (m y)) ∧ (famMet (m y)).fam = psi (m y)) : AEMeasurable (fun y => famMet (m y)) μ := by
  classical
  obtain ⟨B, hB, hBm, hB0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  refine ⟨fun y => if y ∈ B then pathMet 1 0 else famMet (m y), measurable_extMetric_of_regular (fun y => ?_) ?_, ?_⟩
  · by_cases hy : y ∈ B
    · rw [ite_eq_left hy]; exact pathMet_isLocallyRegular 1 0
    · rw [ite_eq_right hy]; exact (not_not.1 fun h' => hy (hB h')).1
  · have h1 : (fun y => (if y ∈ B then pathMet 1 0 else famMet (m y)).fam) = fun y => if y ∈ B then (pathMet 1 0).fam else psi (m y) := by
      funext y
      by_cases hy : y ∈ B
      · rw [ite_eq_left hy, ite_eq_left hy]
      · rw [ite_eq_right hy, ite_eq_right hy]; exact (not_not.1 fun h' => hy (hB h')).2
    rw [h1]
    exact Measurable.ite hBm measurable_const (measurable_psi.comp hm)
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hB0] with y hy
    rw [ite_eq_right hy]

end NonposCharge.Proofs.S10Loc
