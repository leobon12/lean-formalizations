import ChargeContinuity.A5Code
import StrongConfluence.LemCode
import StrongConfluence.SucMeas

/-!
# `StA5`, part 4: codes for lsc metrics on `ℝ^d` and for elements of `LSC(F × F)`

* `rdist_metric`, `rdist_code`, `rdist_wd`, `rdist_intDist`: a random `LSCMetric`, a random element of `LSC(F × F)`, a random weighted metric `(e^φ M)(·,·;F)` and the internal metric `M(·,·;F)`, `F` compact, are random lsc distance functions, so `A5Code` applies;
* `measurable_intDist_compact`, `measurable_iInf_exh`, `aemeasurable_intDist_open`: `M(x,y;S)` is Borel in `(M,x,y)`; for open `S` it is the infimum `iInf_exh` over a fixed exhaustion, if `M` is locally regular.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace PositiveQMetric HigherDimLQGMetric NonposCharge StrongConfluence.Tkt
open scoped ENNReal unitInterval

namespace ChargeContinuity.A5

variable {d : ℕ} {Z : Type*} [MeasurableSpace Z]

instance secondCountable_metric : SecondCountableTopology (LSCMetric (Space d)) := StrongConfluence.Nrm.secondCountable_metrics (d := d)

instance secondCountable_lscOn (F : Closeds (Space d)) : SecondCountableTopology (LSCOn F) := StrongConfluence.Lem.secondCountable_code F

theorem lsc_eval_metric : LowerSemicontinuous fun p : LSCMetric (Space d) × (Space d × Space d) => p.1 p.2 :=
  Appendix.EpigraphFun.lowerSemicontinuous_eval.comp ((LSCMetric.isEmbedding_toEpigraph.continuous.comp continuous_fst).prodMk continuous_snd)

theorem lsc_eval_code (F : Closeds (Space d)) : LowerSemicontinuous fun p : LSCOn F × (F × F) => p.1 p.2 := Appendix.EpigraphFun.lowerSemicontinuous_eval

/-- a jointly lsc distance function is a random distance function of its record -/
theorem rdist_of_lsc {Y X : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace (Y × (X × X))] {G : Y × (X × X) → ℝ≥0∞} (hG : LowerSemicontinuous G) :
    RDist fun y p => G (y, p) := ⟨fun y => hG.comp (g := fun p => (y, p)) (by fun_prop), hG.measurable⟩

theorem rdist_metric {M : Z → LSCMetric (Space d)} (hM : Measurable M) : RDist fun z p => M z p := (rdist_of_lsc (lsc_eval_metric (d := d))).comp hM

theorem rdist_code {F : Closeds (Space d)} {e : Z → LSCOn F} (he : Measurable e) : RDist (Z := Z) (X := F) fun z (p : F × F) => e z p := by
  refine ⟨fun z => (e z).2, ?_⟩
  have h : Measurable fun q : Z × (F × F) => (e q.1, q.2) := (he.comp measurable_fst).prodMk measurable_snd
  exact (StrongConfluence.Lem.measurable_codeAt F).comp h

theorem rdist_wd {F : Set (Space d)} (hF : IsCompact F) {M : Z → LSCMetric (Space d)} (hM : Measurable M) {φ : Z → C(Space d, ℝ)} (hφ : Measurable φ) :
    RDist (Z := Z) (X := Space d) fun z (p : Space d × Space d) => StrongConfluence.Lem.wd F (M z) (φ z) p := by
  refine ⟨fun z => ?_, ?_⟩
  · have h : Continuous fun p : Space d × Space d => ((M z, φ z), p) := by fun_prop
    have h1 := (StrongConfluence.Lem.lsc_wd hF).comp h
    exact h1
  · have h : Measurable fun q : Z × (Space d × Space d) => ((M q.1, φ q.1), q.2) := ((hM.prodMk hφ).comp measurable_fst).prodMk measurable_snd
    have h1 := (StrongConfluence.Lem.measurable_wd hF).comp h
    exact h1

theorem rdist_intDist {F : Set (Space d)} (hF : IsCompact F) {M : Z → LSCMetric (Space d)} (hM : Measurable M) : RDist fun z (p : Space d × Space d) => intDist (M z).toExtMetric F p.1 p.2 :=
  (rdist_of_lsc (Proofs.lsc_internal_joint hF)).comp hM

/-! ### Internal distances -/

theorem measurable_intDist_compact {F : Set (Space d)} (hF : IsCompact F) {M : Z → LSCMetric (Space d)} (hM : Measurable M) {x y : Z → Space d} (hx : Measurable x) (hy : Measurable y) :
    Measurable fun z => intDist (M z).toExtMetric F (x z) (y z) := (rdist_intDist hF hM).apply hx hy

/-- a fixed exhaustion of an open set by compact sets -/
def exh {U : Set (Space d)} (hU : IsOpen U) : ℕ → Set (Space d) := (StrongConfluence.Suc.exists_exhaustion hU).choose

theorem isCompact_exh {U : Set (Space d)} (hU : IsOpen U) (n : ℕ) : IsCompact (exh hU n) := (StrongConfluence.Suc.exists_exhaustion hU).choose_spec.1 n

theorem exh_subset {U : Set (Space d)} (hU : IsOpen U) (n : ℕ) : exh hU n ⊆ U := (StrongConfluence.Suc.exists_exhaustion hU).choose_spec.2.1 n

theorem exists_subset_exh {U : Set (Space d)} (hU : IsOpen U) {K : Set (Space d)} (hK : IsCompact K) (hKU : K ⊆ U) : ∃ n, K ⊆ exh hU n := (StrongConfluence.Suc.exists_exhaustion hU).choose_spec.2.2 K hK hKU

/-- For open `U` and locally regular `M` (almost surely the case for a metric assignment), `M(x,y;U)` is the infimum over the exhaustion. -/
theorem iInf_exh {U : Set (Space d)} (hU : IsOpen U) {D : ExtMetric (Space d)} (hD : Reg D) (x y : Space d) : ⨅ n, intDist D (exh hU n) x y = intDist D U x y :=
  StrongConfluence.Suc.intDist_open (exh_subset hU) (fun _ hK hKU => exists_subset_exh hU hK hKU) hD x y

/-- the infimum over the exhaustion is Borel for ALL lsc metrics -/
theorem measurable_iInf_exh {U : Set (Space d)} (hU : IsOpen U) {M : Z → LSCMetric (Space d)} (hM : Measurable M) {x y : Z → Space d} (hx : Measurable x) (hy : Measurable y) :
    Measurable fun z => ⨅ n, intDist (M z).toExtMetric (exh hU n) (x z) (y z) := .iInf fun n => measurable_intDist_compact (isCompact_exh hU n) hM hx hy

/-- **`M(x,y;U)`, `U` open, for a random metric**: a.e. measurable. -/
theorem aemeasurable_intDist_open {U : Set (Space d)} (hU : IsOpen U) {P : Measure Z} {M : Z → LSCMetric (Space d)} (hM : AEMeasurable M P) (hreg : ∀ᵐ z ∂P, Reg (M z).toExtMetric) {x y : Z → Space d}
    (hx : AEMeasurable x P) (hy : AEMeasurable y P) : AEMeasurable (fun z => intDist (M z).toExtMetric U (x z) (y z)) P := by
  refine ⟨_, measurable_iInf_exh hU hM.measurable_mk hx.measurable_mk hy.measurable_mk, ?_⟩
  filter_upwards [hM.ae_eq_mk, hx.ae_eq_mk, hy.ae_eq_mk, hreg] with z h1 h2 h3 h4
  rw [← h1, ← h2, ← h3, iInf_exh hU h4]

end ChargeContinuity.A5
