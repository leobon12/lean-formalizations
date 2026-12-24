import AlmostSureLFPP.BctCore
import AlmostSureLFPP.NerNear
import AlmostSureLFPP.ShlMain

/-!
# Step B2, measurability

Constrained distances of closed sets are Borel functions of the metric (compact constraints: `StrongConfluence.Rfp.measurable_out`; the open buffer is exhausted by compact sets). So `TPart D T C δ W` is a null-measurable event (`nullMeasurable_tpart`), for `D = D(h)` and `T` the path metric of a random
continuous function. This is what J16 needs.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace PositiveQMetric NonposCharge
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open HigherDimLQGMetric (IsNormalizedLGF)
open StrongConfluence.Tkt
open scoped ENNReal

namespace AlmostSureLFPP.Bct
open AlmostSureLFPP.Skel
variable {d : ℕ}

/-! ### Random metrics -/

/-- the path metric of `φ` as an lsc metric -/
def pM (ψ : ℝ) (φ : C(Space d, ℝ)) : LSCMetric (Space d) := ⟨pathMet ψ φ, (pathMet ψ φ).isExtMetric, (pLSC ψ φ).2⟩

theorem pM_toExt (ψ : ℝ) (φ : C(Space d, ℝ)) : (pM ψ φ).toExtMetric = pathMet ψ φ := rfl

theorem measurable_pM (ψ : ℝ) : Measurable (pM (d := d) ψ) := by
  let _ : MeasurableSpace (LSC d) := borel _
  have : BorelSpace (LSC d) := ⟨rfl⟩
  have hm := Ner.measurable_pLSC (d := d) ψ
  exact measurable_of_isOpen fun U hU => by
    obtain ⟨V, hV, rfl⟩ := (LSCMetric.isEmbedding_toEpigraph (α := Space d)).isInducing.isOpen_iff.1 hU
    exact hm (show MeasurableSet (V : Set (LSC d)) from hV.measurableSet)

/-- `g ↦ D_g` is Borel. -/
theorem measurable_metric {ψ q : ℝ} {D : Distribution d → LSCMetric (Space d)} (hD : IsLQGMetric ψ q D) : Measurable D := by
  cases hD with
  | plane _ hD =>
    rw [Shl.ofPlane_eq_carry]
    exact (StrongConfluence.Plane.measurable_pullM _).comp ((StrongConfluence.Lm2.measurable_ofPlanar.comp hD.1).comp Nzr.measurable_toPlane)
  | higher _ _ hD => exact hD.strong.measurable

/-! ### Constrained distances -/

section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem aemeasurable_crs {M : Ω → LSCMetric (Space d)} (hM : AEMeasurable M P) {K : Set (Space d)} (hK : IsCompact K) : AEMeasurable (fun ω => crs (M ω).toExtMetric K) P :=
  (StrongConfluence.Rfp.measurable_out hK (hK.isClosed.inter (isClosed_lsph _ _)) (hK.isClosed.inter (isClosed_lsph _ _)) inter_subset_left inter_subset_left).comp_aemeasurable hM

/-- an open constraint is a countable infimum of compact ones -/
theorem intSetDist_open {U : Set (Space d)} {F : ℕ → Set (Space d)} (h1 : ∀ n, F n ⊆ U) (h2 : ∀ K, IsCompact K → K ⊆ U → ∃ n, K ⊆ F n) {D : ExtMetric (Space d)} (hD : Reg D) (X Y : Set (Space d)) :
    intSetDist D U X Y = ⨅ n, intSetDist D (F n) (F n ∩ X) (F n ∩ Y) := by
  refine le_antisymm (le_iInf fun n => (intSetDist_anti (h1 n) _ _).trans (intSetDist_mono_sets inter_subset_right inter_subset_right)) (le_of_forall_gt fun c hc => ?_)
  obtain ⟨P, L, hP, h0, h3, hL⟩ := exists_arc_set_lt hc
  obtain ⟨n, hn⟩ := h2 _ (isCompact_Icc.image_of_continuousOn (hP.continuousOn hD)) (image_subset_iff.2 hP.mapsTo)
  have hP' := hP.of_mapsTo (image_subset_iff.1 hn)
  refine (iInf_le _ n).trans_lt (lt_of_le_of_lt ?_ hL)
  rw [← hP'.len]
  exact (iInf₂_le (P 0) ⟨hP'.mapsTo (left_mem_Icc.2 hP.1), h0⟩).trans ((iInf₂_le (P L) ⟨hP'.mapsTo (right_mem_Icc.2 hP.1), h3⟩).trans (intDist_le_len hP'.isCurve hP'.mapsTo))

theorem aemeasurable_buf {M : Ω → LSCMetric (Space d)} (hM : AEMeasurable M P) (hR : ∀ᵐ ω ∂P, Reg (M ω).toExtMetric) {X Y : Set (Space d)} (hX : IsClosed X) (hY : IsClosed Y) :
    AEMeasurable (fun ω => intSetDist (M ω).toExtMetric (buf 0 1) X Y) P := by
  obtain ⟨F, hF, h1, h2⟩ := StrongConfluence.Suc.exists_exhaustion (isOpen_buf (0 : Space d) 1)
  have h3 : AEMeasurable (fun ω => ⨅ n, intSetDist (M ω).toExtMetric (F n) (F n ∩ X) (F n ∩ Y)) P := AEMeasurable.iInf fun n =>
    (StrongConfluence.Rfp.measurable_out (hF n) ((hF n).isClosed.inter hX) ((hF n).isClosed.inter hY) inter_subset_left inter_subset_left).comp_aemeasurable hM
  exact h3.congr (hR.mono fun ω h => (intSetDist_open h1 h2 h X Y).symm)

theorem isClosed_nb {ρ : ℝ} {K : Set (Space d)} (hK : IsCompact K) : IsClosed (nb ρ K) := by
  have h1 : nb ρ K = (fun p : Space d × Space d => p.1 + p.2) '' (K ×ˢ cbox 0 ρ) := by
    ext x; constructor
    · rintro ⟨y, hy, hx⟩
      exact ⟨(y, x - y), ⟨hy, fun i => by simpa using hx i⟩, by simp⟩
    · rintro ⟨⟨y, u⟩, ⟨hy, hu⟩, rfl⟩
      exact ⟨y, hy, fun i => by simpa using hu i⟩
  rw [h1]
  exact ((hK.prod (isCompact_cbox _ _)).image (continuous_fst.add continuous_snd)).isClosed

theorem nullMeasurable_famC {F G : Ω → LSCMetric (Space d)} (hF : AEMeasurable F P) (hG : AEMeasurable G P) (hR : ∀ᵐ ω ∂P, Reg (G ω).toExtMetric) (C δ : ℝ) (W : Finset (Space d)) :
    NullMeasurableSet {ω | FamC (F ω).toExtMetric (G ω).toExtMetric C δ W} P := by
  simp only [FamC, ofPred_forall]
  refine NullMeasurableSet.biInter W.powerset.countable_toSet fun s _ => NullMeasurableSet.biInter W.powerset.countable_toSet fun s' _ => ?_
  exact nullMeasurableSet_le (aemeasurable_buf hG hR (isClosed_nb (isCompact_fam δ s)) (isClosed_nb (isCompact_fam δ s')))
    (((aemeasurable_crs hG (isCompact_fam δ s)).add (aemeasurable_crs hF (isCompact_fam δ s'))).const_mul _)

/-- **The event `TPart` is null-measurable.** -/
theorem nullMeasurable_tpart {M N : Ω → LSCMetric (Space d)} (hM : AEMeasurable M P) (hN : AEMeasurable N P) (hRM : ∀ᵐ ω ∂P, Reg (M ω).toExtMetric) (hRN : ∀ᵐ ω ∂P, Reg (N ω).toExtMetric) (C δ : ℝ) (W : Finset (Space d)) :
    NullMeasurableSet {ω | TPart (M ω).toExtMetric (N ω).toExtMetric C δ W} P := by
  have h1 := nullMeasurableSet_le (aemeasurable_const (b := ENNReal.ofReal C⁻¹)) (aemeasurable_crs hN (isCompact_shl 0 1))
  have h2 := nullMeasurableSet_le (aemeasurable_crs hN (isCompact_shl 0 1)) (aemeasurable_const (b := ENNReal.ofReal C))
  have h3 : NullMeasurableSet {ω | ∀ w ∈ solidCtr d, ∀ w' ∈ solidCtr d, intSetDist (N ω).toExtMetric (buf 0 1) (cbox w (1 / 16)) (cbox w' (1 / 16)) ≤ ENNReal.ofReal C} P := by
    simp only [ofPred_forall]
    exact NullMeasurableSet.biInter (finite_solidCtr d).countable fun w _ => NullMeasurableSet.biInter (finite_solidCtr d).countable fun w' _ =>
      nullMeasurableSet_le (aemeasurable_buf hN hRN (isCompact_cbox w _).isClosed (isCompact_cbox w' _).isClosed) aemeasurable_const
  convert ((h1.inter h2).inter h3).inter (((nullMeasurable_famC hN hN hRN C δ W).inter (nullMeasurable_famC hM hN hRN C δ W)).inter (nullMeasurable_famC hN hM hRM C δ W)) using 1
  ext ω
  exact ⟨fun h => ⟨⟨⟨h.1, h.2⟩, h.3⟩, ⟨h.4, h.5⟩, h.6⟩, fun h => ⟨h.1.1.1, h.1.1.2, h.1.2, h.2.1.1, h.2.1.2, h.2.2⟩⟩

end

end AlmostSureLFPP.Bct
