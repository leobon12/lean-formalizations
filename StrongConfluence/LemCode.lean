import StrongConfluence.TktWeight
import StrongConfluence.NrmMeas
import NonposCharge.Proofs.S11WinA

/-!
# The code of an internal metric on a compact set, and its measurability

* `code F E : LSCOn F`: the lsc code of `(x,y) ↦ E^{[F]}(x,y)` on `F × F`; `F` closed. For the metrics `e^φ·M`, `M` an lsc metric of the class `Tkt.Reg`, `F` compact, nothing is lost: `code_apply_exp`.
* `wd F M φ x y`: the same numbers for ALL `M`, `φ` (`wd_eq`); jointly lsc in `(M, φ, x, y)` for compact `F` (`lsc_wd`), so Borel (`measurable_wd`); the code `wcode F (M,φ)` is a Borel function of `(M,φ)` (`measurable_wcode`).
* `measurable_infOn`: the infimum of a code over compact subsets, and its value at two points (`measurable_codeAt`), are Borel functions of the code.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric NonposCharge
open scoped ENNReal

namespace StrongConfluence.Lem

variable {d : ℕ}

/-- The lsc code of `E^{[F]}` on `F × F`. -/
def code (F : Closeds (Space d)) (E : ExtMetric (Space d)) : LSCOn F := epiOn F fun p => intDist E F p.1 p.2

/-- `(e^φ M)^{[F]}(x,y)`, for every `M` and `φ` -/
def wd (F : Set (Space d)) (M : LSCMetric (Space d)) (φ : C(Space d, ℝ)) (p : Space d × Space d) : ℝ≥0∞ := M.toExtMetric.weightedDistOn (fun x => Real.exp (φ x)) F p

theorem wd_eq {F : Set (Space d)} {M : LSCMetric (Space d)} (hM : Tkt.Reg M.toExtMetric) (φ : C(Space d, ℝ)) {x y : Space d} (hx : x ∈ F) (hy : y ∈ F) :
    wd F M φ (x, y) = intDist (weylMet M.toExtMetric fun x => Real.exp (φ x)) F x y := by
  have hw : Continuous ((fun x => Real.exp (φ x)) ∘ M.toExtMetric.val) := (Real.continuous_exp.comp φ.continuous).comp (IsLocallyRegular.continuous_val hM)
  rw [NonposCharge.Proofs.weylMet_eq hw fun _ => Real.exp_pos _]
  exact (M.toExtMetric.internal_weighted _ hw (fun _ => Real.exp_pos _) F ⟨x, hx⟩ ⟨y, hy⟩).symm

theorem wd_compare (F : Set (Space d)) (M : LSCMetric (Space d)) (φ ψ : C(Space d, ℝ)) {m : ℝ} (h : ∀ x ∈ F, |φ x - ψ x| ≤ m) (p : Space d × Space d) :
    ENNReal.ofReal (Real.exp (-m)) * wd F M ψ p ≤ wd F M φ p := by
  rw [wd, ← ExtMetric.weightedDistOn_const_mul _ _ _ _ (Real.exp_pos _)]
  refine ExtMetric.weightedDistOn_mono_weight _ F (fun x hx => ?_) p
  rw [← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (h x hx)).1])

/-- **Joint lower semicontinuity in the metric, the weight and the points.** -/
theorem lsc_wd {F : Set (Space d)} (hF : IsCompact F) : LowerSemicontinuous fun p : (LSCMetric (Space d) × C(Space d, ℝ)) × (Space d × Space d) => wd F p.1.1 p.1.2 p.2 := by
  have : CompactSpace F := isCompact_iff_compactSpace.1 hF
  have h0 : LowerSemicontinuous fun p : LSCMetric (Space d) × (Space d × Space d) => p.1.toExtMetric p.2 :=
    Appendix.EpigraphFun.lowerSemicontinuous_eval.comp ((LSCMetric.isEmbedding_toEpigraph.continuous.comp continuous_fst).prodMk continuous_snd)
  have hr : Continuous fun p : (LSCMetric (Space d) × C(Space d, ℝ)) × (Space d × Space d) => p.1.2.restrict F := (ContinuousMap.continuous_restrict F).comp (continuous_snd.comp continuous_fst)
  have h1 : ∀ ψ : C(Space d, ℝ), LowerSemicontinuous fun p : (LSCMetric (Space d) × C(Space d, ℝ)) × (Space d × Space d) =>
      ENNReal.ofReal (Real.exp (-‖p.1.2.restrict F - ψ.restrict F‖)) * wd F p.1.1 ψ p.2 := fun ψ => by
    have h2 := S17.lowerSemicontinuous_weightedDistOn_of_isCompact (fun M : LSCMetric (Space d) => M.toExtMetric) h0 (w := fun x => Real.exp (ψ x)) (Real.continuous_exp.comp ψ.continuous) (fun _ => Real.exp_pos _) hF
    refine NonposCharge.Proofs.Win.lsc_mul (Real.continuous_exp.comp (hr.sub continuous_const).norm.neg) (fun _ => Real.exp_pos _) ?_
    exact h2.comp (g := fun p : (LSCMetric (Space d) × C(Space d, ℝ)) × (Space d × Space d) => (p.1.1, p.2)) (by fun_prop)
  convert lowerSemicontinuous_iSup h1 using 2 with p
  refine le_antisymm (le_iSup_of_le p.1.2 ?_) (iSup_le fun ψ => wd_compare F _ _ _ (fun x hx => ?_) _)
  · rw [sub_self, norm_zero, neg_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul]
  · exact (p.1.2.restrict F - ψ.restrict F).norm_coe_le_norm ⟨x, hx⟩

theorem measurable_wd {F : Set (Space d)} (hF : IsCompact F) : Measurable fun p : (LSCMetric (Space d) × C(Space d, ℝ)) × (Space d × Space d) => wd F p.1.1 p.1.2 p.2 := by
  have := Nrm.secondCountable_metrics (d := d)
  exact (lsc_wd hF).measurable

/-- a map into the codes with a jointly lsc evaluation is Borel -/
theorem measurable_of_lsc {T : Type*} [TopologicalSpace T] [MeasurableSpace T] [OpensMeasurableSpace T] {F : Closeds (Space d)} {g : T → LSCOn F}
    (h : LowerSemicontinuous fun p : T × (F × F) => g p.1 p.2) : Measurable g := by
  have : LocallyCompactSpace F := F.isClosed.isClosedEmbedding_subtypeVal.locallyCompactSpace
  refine S12.measurable_epigraphFun_of_compactMinima g fun K hK => ?_
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have h1 := Appendix.lowerSemicontinuous_iInf_compact_parameter (S := T) (T := K) (f := fun p => g p.1 p.2.1) (h.comp (g := fun p : T × K => (p.1, (p.2 : F × F))) (by fun_prop))
  simp only [iInf_subtype] at h1
  exact h1.measurable

/-- the code of `(e^φ M)^{[F]}`, for every `M` and `φ` -/
def wcode (F : Closeds (Space d)) (p : LSCMetric (Space d) × C(Space d, ℝ)) : LSCOn F := epiOn F fun x => wd F p.1 p.2 (x.1, x.2)

theorem wcode_apply {F : Closeds (Space d)} (hF : IsCompact (F : Set (Space d))) (p : LSCMetric (Space d) × C(Space d, ℝ)) (x : F × F) : wcode F p x = wd F p.1 p.2 (x.1, x.2) :=
  epiOn_apply ((lsc_wd hF).comp (g := fun x : F × F => (p, ((x.1 : Space d), (x.2 : Space d)))) (by fun_prop)) x

theorem measurable_wcode {F : Closeds (Space d)} (hF : IsCompact (F : Set (Space d))) : Measurable (wcode F) := by
  have := Nrm.secondCountable_metrics (d := d)
  refine measurable_of_lsc ?_
  simp only [wcode_apply hF]
  exact (lsc_wd hF).comp (g := fun p : (LSCMetric (Space d) × C(Space d, ℝ)) × (F × F) => (p.1, ((p.2.1 : Space d), (p.2.2 : Space d)))) (by fun_prop)

theorem code_exp {F : Closeds (Space d)} {M : LSCMetric (Space d)} (hM : Tkt.Reg M.toExtMetric) (φ : C(Space d, ℝ)) : code F (weylMet M.toExtMetric fun x => Real.exp (φ x)) = wcode F (M, φ) := by
  rw [code, wcode]; congr 1; funext x; exact (wd_eq hM φ x.1.2 x.2.2).symm

/-- **The code of `(e^φ M)^{[F]}` has the values `(e^φ M)^{[F]}(x,y)`.** -/
theorem code_apply_exp {F : Closeds (Space d)} (hF : IsCompact (F : Set (Space d))) {M : LSCMetric (Space d)} (hM : Tkt.Reg M.toExtMetric) (φ : C(Space d, ℝ)) (x : F × F) :
    code F (weylMet M.toExtMetric fun x => Real.exp (φ x)) x = intDist (weylMet M.toExtMetric fun x => Real.exp (φ x)) F x.1 x.2 := by
  rw [code_exp hM, wcode_apply hF, wd_eq hM φ x.1.2 x.2.2]

/-! ### Functions of the code -/

theorem secondCountable_code (F : Closeds (Space d)) : SecondCountableTopology (LSCOn F) := by
  have := (lscOn_compact_metrizable F).1
  have := (lscOn_compact_metrizable F).2
  let _ := metrizableSpaceMetric (LSCOn F)
  infer_instance

theorem measurable_codeAt (F : Closeds (Space d)) : Measurable fun p : LSCOn F × (F × F) => p.1 p.2 := by
  have := secondCountable_code F
  exact (Appendix.EpigraphFun.lowerSemicontinuous_eval (X := F × F)).measurable

theorem measurable_infOn {F : Closeds (Space d)} {K : Set (F × F)} (hK : IsCompact K) : Measurable fun f : LSCOn F => ⨅ x ∈ K, f x := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have h1 := Appendix.lowerSemicontinuous_iInf_compact_parameter (S := LSCOn F) (T := K) (f := fun p => p.1 p.2.1)
    ((Appendix.EpigraphFun.lowerSemicontinuous_eval (X := F × F)).comp (g := fun p : LSCOn F × K => (p.1, (p.2 : F × F))) (by fun_prop))
  simp only [iInf_subtype] at h1
  exact h1.measurable

end StrongConfluence.Lem
