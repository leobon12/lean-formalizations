import ChargeContinuity.SkelCDef
import ChargeContinuity.A7Skel
import NonposCharge.Proofs.S14AxPath

/-!
# `StC3`, part 1: calculus of the weighted length measure `pathMeas` of a path

The weight `w` is any function here (no measurability is needed: only restrictions, shifts and reflections of the time occur).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory PositiveQMetric LQGMetric.MetricGeometry StrongConfluence
open StrongConfluence.Tkt (Reg)
open NonposCharge.Proofs (isCurve_continuousOn)
open ChargeContinuity.Skel (IsPath wlen)
open ChargeContinuity.Skel.Sec3 (pathMeas)
open scoped ENNReal

namespace ChargeContinuity.C3
variable {d : ℕ} {D : ExtMetric (Space d)} {w : Space d → ℝ} {P Q : ℝ → Space d} {u v s t m c : ℝ} {A : Set (Space d)}

/-- arclength on the time axis -/
def al (h : IsPath D P u v) : Measure ℝ := curveArclengthMeasure (D.pt ∘ P) h.curve.1 h.curve.2 h.finite

theorem al_restrict (h : IsPath D P u v) : (al h).restrict (Ioc u v) = al h := by
  unfold al curveArclengthMeasure
  rw [Measure.restrict_restrict measurableSet_Ioc, inter_self]

theorem al_Ioc (h : IsPath D P u v) (hs : u ≤ s) (hst : s ≤ t) (ht : t ≤ v) : al h (Ioc s t) = D.len P s t :=
  curveArclengthMeasure_Ioc _ _ _ _ ⟨hs, hst.trans ht⟩ ⟨hs.trans hst, ht⟩ hst

instance (h : IsPath D P u v) : IsFiniteMeasure (al h) := ⟨by
  have h1 : al h univ = D.len P u v := curveArclengthMeasure_univ _ _ _ _
  rw [h1]; exact lt_top_iff_ne_top.2 h.finite⟩

/-- a function on the time axis has the arclength measure of `P` if it is concentrated on `(u,v]` and gives the pieces their lengths -/
theorem arclen_unique (h : IsPath D P u v) {μ : Measure ℝ} [IsFiniteMeasure μ] (h0 : μ.restrict (Ioc u v) = μ)
    (h1 : ∀ s t, u ≤ s → s ≤ t → t ≤ v → μ (Ioc s t) = D.len P s t) : μ = al h := by
  refine Measure.ext_of_Ioc _ _ fun s t _ => ?_
  rw [← h0, ← al_restrict h, Measure.restrict_apply measurableSet_Ioc, Measure.restrict_apply measurableSet_Ioc, Ioc_inter_Ioc]
  rcases le_total (min t v) (max s u) with h3 | h3
  · rw [Ioc_eq_empty (not_lt.2 h3), measure_empty, measure_empty]
  · have h4 : u ≤ max s u := le_max_right _ _
    have h5 : min t v ≤ v := min_le_right _ _
    rw [h1 _ _ h4 h3 h5, al_Ioc h h4 h3 h5]

/-- arclength has no atoms -/
theorem arclen_singleton (h : IsPath D P u v) (x : ℝ) : al h {x} = 0 := by
  refine le_antisymm ((Measure.restrict_apply_le _ _).trans ?_) zero_le
  have hc : Continuous (curveArclengthClock (D.pt ∘ P) h.curve.1 h.curve.2 h.finite) :=
    (HigherDimLQGMetric.continuousOn_variationOnFromTo h.curve.1 h.curve.2 h.finite).comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun t => (projIcc u v h.curve.1 t).property
  rw [StieltjesFunction.measure_singleton, (hc.continuousAt.continuousWithinAt).leftLim_eq, sub_self, ENNReal.ofReal_zero]

open Classical in
/-- the weighted arclength on the time axis -/
def tm (D : ExtMetric (Space d)) (w : Space d → ℝ) (P : ℝ → Space d) (u v : ℝ) : Measure ℝ :=
  if h : IsPath D P u v then (al h).withDensity fun s => ENNReal.ofReal (w (P s)) else 0

theorem tm_eq (h : IsPath D P u v) : tm D w P u v = (al h).withDensity fun s => ENNReal.ofReal (w (P s)) := dite_eq_left h

theorem pathMeas_eq : pathMeas D w P u v = (tm D w P u v).map P := by
  by_cases h : IsPath D P u v
  · rw [pathMeas, dite_eq_left h, tm_eq h]; rfl
  · rw [pathMeas, dite_eq_right h, tm, dite_eq_right h, Measure.map_zero]

/-- a piece of a path -/
theorem tm_sub (h : IsPath D P u v) (hs : u ≤ s) (hst : s ≤ t) (ht : t ≤ v) : tm D w P s t = (tm D w P u v).restrict (Ioc s t) := by
  have h' := A7.isPath_sub h hs hst ht
  have h1 : al h' = (al h).restrict (Ioc s t) := NonposCharge.Proofs.arclengthMeasure_sub h.curve.1 h.curve.2 h.finite hs hst ht h'.curve.2 h'.finite
  rw [tm_eq h, tm_eq h', restrict_withDensity measurableSet_Ioc, h1]

theorem tm_self (h : IsPath D P u v) : (tm D w P u v).restrict (Ioc u v) = tm D w P u v := (tm_sub h le_rfl h.curve.1 le_rfl).symm

theorem aemeasurable_tm (hD : Reg D) (h : IsPath D P u v) : AEMeasurable P (tm D w P u v) := by
  have hc := isCurve_continuousOn hD h.curve
  rw [← tm_self h]
  exact (hc.mono Ioc_subset_Icc_self).aemeasurable measurableSet_Ioc

theorem pathMeas_apply (hD : Reg D) (h : IsPath D P u v) (hA : MeasurableSet A) : pathMeas D w P u v A = tm D w P u v (P ⁻¹' A) := by
  rw [pathMeas_eq, Measure.map_apply_of_aemeasurable (aemeasurable_tm hD h) hA]

theorem pathMeas_univ (hD : Reg D) (h : IsPath D P u v) : pathMeas D w P u v univ = wlen D w P u v := by
  rw [pathMeas_apply hD h MeasurableSet.univ, preimage_univ, tm_eq h, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, wlen, dite_eq_left h]; rfl

/-- the measure of a path lives on every measurable set which contains the path -/
theorem pathMeas_of_mapsTo (hD : Reg D) (h : IsPath D P u v) (hA : MeasurableSet A) (hPA : MapsTo P (Icc u v) A) : pathMeas D w P u v univ = pathMeas D w P u v A := by
  rw [pathMeas_apply hD h MeasurableSet.univ, pathMeas_apply hD h hA, preimage_univ, ← tm_self h, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Measure.restrict_apply' measurableSet_Ioc, inter_eq_right.2 (show Ioc u v ⊆ P ⁻¹' A from fun r hr => hPA (Ioc_subset_Icc_self hr))]

theorem pathMeas_inter (hD : Reg D) (h : IsPath D P u v) {B : Set (Space d)} (hA : MeasurableSet A) (hB : MeasurableSet B) (hPB : MapsTo P (Icc u v) B) :
    pathMeas D w P u v A = pathMeas D w P u v (A ∩ B) := by
  rw [pathMeas_apply hD h hA, pathMeas_apply hD h (hA.inter hB), ← tm_self h, Measure.restrict_apply' measurableSet_Ioc, Measure.restrict_apply' measurableSet_Ioc]
  congr 1; ext r
  exact ⟨fun hr => ⟨⟨hr.1, hPB (Ioc_subset_Icc_self hr.2)⟩, hr.2⟩, fun hr => ⟨hr.1.1, hr.2⟩⟩

theorem pathMeas_sub_le (hD : Reg D) (h : IsPath D P u v) (hs : u ≤ s) (hst : s ≤ t) (ht : t ≤ v) (hA : MeasurableSet A) : pathMeas D w P s t A ≤ pathMeas D w P u v A := by
  rw [pathMeas_apply hD h hA, pathMeas_apply hD (A7.isPath_sub h hs hst ht) hA, tm_sub h hs hst ht]
  exact Measure.restrict_apply_le _ _

theorem pathMeas_split (hD : Reg D) (h : IsPath D P u v) (hs : u ≤ m) (ht : m ≤ v) (hA : MeasurableSet A) : pathMeas D w P u v A = pathMeas D w P u m A + pathMeas D w P m v A := by
  rw [pathMeas_apply hD h hA, pathMeas_apply hD (A7.isPath_sub h le_rfl hs ht) hA, pathMeas_apply hD (A7.isPath_sub h hs ht le_rfl) hA, tm_sub h le_rfl hs ht, tm_sub h hs ht le_rfl,
    ← Measure.add_apply, ← Measure.restrict_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc, Ioc_union_Ioc_eq_Ioc hs ht, tm_self h]

/-- disjoint pieces of one path -/
theorem sum_pathMeas_le (hD : Reg D) (h : IsPath D P u v) (I : Finset (ℝ × ℝ)) (hI : ∀ e ∈ I, u ≤ e.1 ∧ e.1 ≤ e.2 ∧ e.2 ≤ v)
    (hd : (I : Set (ℝ × ℝ)).Pairwise fun e e' => Disjoint (Icc e.1 e.2) (Icc e'.1 e'.2)) (hA : MeasurableSet A) : ∑ e ∈ I, pathMeas D w P e.1 e.2 A ≤ pathMeas D w P u v A := by
  rw [pathMeas_apply hD h hA]
  have h1 : ∀ e ∈ I, pathMeas D w P e.1 e.2 A = (tm D w P u v).restrict (Ioc e.1 e.2) (P ⁻¹' A) := fun e he => by
    obtain ⟨a1, a2, a3⟩ := hI e he
    rw [pathMeas_apply hD (A7.isPath_sub h a1 a2 a3) hA, tm_sub h a1 a2 a3]
  rw [Finset.sum_congr rfl h1]
  have h2 := Measure.restrict_biUnion_finset (μ := tm D w P u v) (s := fun e : ℝ × ℝ => Ioc e.1 e.2) (T := I)
    (fun e he e' he' hne => (hd he he' hne).mono Ioc_subset_Icc_self Ioc_subset_Icc_self) fun e => measurableSet_Ioc
  rw [Measure.sum_fintype] at h2
  have h3 := congrArg (fun μ : Measure ℝ => μ (P ⁻¹' A)) h2
  simp only [Measure.coe_finsetSum, Finset.sum_apply] at h3
  rw [Finset.sum_coe_sort I fun e : ℝ × ℝ => (tm D w P u v).restrict (Ioc e.1 e.2) (P ⁻¹' A)] at h3
  rw [← h3]
  exact Measure.restrict_apply_le _ _

theorem isPath_congr (h : IsPath D P u v) (he : EqOn P Q (Icc u v)) : IsPath D Q u v :=
  ⟨⟨h.curve.1, h.curve.2.congr fun r hr => congrArg D.pt (he hr).symm⟩, by
    have h1 : D.len Q u v = D.len P u v := eVariationOn.eq_of_eqOn fun r hr => congrArg D.pt (he hr).symm
    rw [h1]; exact h.finite⟩

theorem pathMeas_congr (hD : Reg D) (h : IsPath D P u v) (he : EqOn P Q (Icc u v)) (hA : MeasurableSet A) : pathMeas D w Q u v A = pathMeas D w P u v A := by
  have h' := isPath_congr h he
  have h1 : tm D w Q u v = tm D w P u v := by
    have h2 : al h' = al h :=
      Tkt.arclength_congr _ _ _ _ _ fun s t hs _ ht => eVariationOn.eq_of_eqOn fun r hr => congrArg D.pt (he ⟨hs.trans hr.1, hr.2.trans ht⟩).symm
    rw [tm_eq h, tm_eq h', h2]
    refine withDensity_congr_ae ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun r hr => ?_))
    dsimp only; rw [he (Ioc_subset_Icc_self hr)]
  rw [pathMeas_apply hD h' hA, pathMeas_apply hD h hA, h1, ← tm_self h, Measure.restrict_apply' measurableSet_Ioc, Measure.restrict_apply' measurableSet_Ioc]
  congr 1; ext r
  exact and_congr_left fun hr => by rw [mem_preimage, mem_preimage, he (Ioc_subset_Icc_self hr)]

/-- change of the time by a measurable bijection `e`, once the lengths agree -/
theorem pathMeas_comp (hD : Reg D) {u' v' : ℝ} (e : ℝ ≃ᵐ ℝ) (h' : IsPath D (P ∘ e) u' v') (h : IsPath D P u v)
    (hm : (al h').map e = al h) (hA : MeasurableSet A) :
    pathMeas D w (P ∘ e) u' v' A = pathMeas D w P u v A := by
  have h1 : (tm D w (P ∘ e) u' v').map e = tm D w P u v := by
    rw [tm_eq h, tm_eq h', ← hm]
    ext B hB
    rw [e.map_apply, withDensity_apply _ (e.measurable hB), withDensity_apply _ hB, Measure.restrict_map e.measurable hB, lintegral_map_equiv]; rfl
  rw [pathMeas_apply hD h' hA, pathMeas_apply hD h hA, ← h1, e.map_apply]; rfl

theorem isPath_shift (h : IsPath D P u v) (c : ℝ) : IsPath D (fun r => P (r + c)) (u - c) (v - c) := by
  have hm : ∀ r ∈ Icc (u - c) (v - c), r + c ∈ Icc u v := fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
  refine ⟨⟨by linarith [h.curve.1], h.curve.2.comp (continuous_add_const c).continuousOn hm⟩, ?_⟩
  refine ne_top_of_le_ne_top h.finite ?_
  exact eVariationOn.comp_le_of_monotoneOn (D.pt ∘ P) (φ := fun r => r + c) (fun _ _ _ _ hh => by dsimp only; linarith) hm

theorem len_shift (P : ℝ → Space d) (c s t : ℝ) : D.len (fun r => P (r + c)) s t = D.len P (s + c) (t + c) := by
  change eVariationOn ((D.pt ∘ P) ∘ (· + c)) (Icc s t) = eVariationOn (D.pt ∘ P) (Icc (s + c) (t + c))
  rw [eVariationOn.comp_eq_of_monotoneOn _ _ fun _ _ _ _ h => add_le_add_left h c, image_add_const_Icc]

theorem pathMeas_shift (hD : Reg D) (h : IsPath D P u v) (c : ℝ) (hA : MeasurableSet A) : pathMeas D w (fun r => P (r + c)) (u - c) (v - c) A = pathMeas D w P u v A := by
  have h' : IsPath D (P ∘ MeasurableEquiv.addRight c) (u - c) (v - c) := isPath_shift h c
  refine pathMeas_comp hD (MeasurableEquiv.addRight c) h' h ?_ hA
  have hp : ∀ a b : ℝ, (MeasurableEquiv.addRight c : ℝ → ℝ) ⁻¹' Ioc a b = Ioc (a - c) (b - c) := fun a b => preimage_add_const_Ioc c a b
  refine arclen_unique h ?_ fun s t hs hst ht => ?_
  · rw [MeasurableEquiv.restrict_map, hp, al_restrict]
  · rw [MeasurableEquiv.map_apply, hp, al_Ioc h' (by linarith) (by linarith) (by linarith)]
    refine (len_shift P c (s - c) (t - c)).trans ?_
    rw [sub_add_cancel, sub_add_cancel]

theorem len_neg (P : ℝ → Space d) (s t : ℝ) : D.len (fun r => P (-r)) s t = D.len P (-t) (-s) := by
  change eVariationOn ((D.pt ∘ P) ∘ (- ·)) (Icc s t) = eVariationOn (D.pt ∘ P) (Icc (-t) (-s))
  rw [eVariationOn.comp_eq_of_antitoneOn _ _ fun _ _ _ _ h => neg_le_neg h, image_neg_Icc]

theorem isPath_neg (h : IsPath D P u v) : IsPath D (fun r => P (-r)) (-v) (-u) := by
  have hm : ∀ r ∈ Icc (-v) (-u), -r ∈ Icc u v := fun r hr => ⟨by linarith [hr.2], by linarith [hr.1]⟩
  refine ⟨⟨by linarith [h.curve.1], h.curve.2.comp continuous_neg.continuousOn hm⟩, ?_⟩
  rw [len_neg, neg_neg, neg_neg]; exact h.finite

theorem pathMeas_neg (hD : Reg D) (h : IsPath D P u v) (hA : MeasurableSet A) : pathMeas D w (fun r => P (-r)) (-v) (-u) A = pathMeas D w P u v A := by
  have h' : IsPath D (P ∘ MeasurableEquiv.neg ℝ) (-v) (-u) := isPath_neg h
  refine pathMeas_comp hD (MeasurableEquiv.neg ℝ) h' h ?_ hA
  have hp : ∀ a b : ℝ, (MeasurableEquiv.neg ℝ : ℝ → ℝ) ⁻¹' Ioc a b = Ico (-b) (-a) := fun a b => by
    ext r; change a < -r ∧ -r ≤ b ↔ -b ≤ r ∧ r < -a
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hae : ∀ a b : ℝ, Ico a b =ᵐ[al h'] Ioc a b := fun a b =>
    (Ioo_ae_eq_Ico' (arclen_singleton h' a)).symm.trans (Ioo_ae_eq_Ioc' (arclen_singleton h' b))
  refine arclen_unique h ?_ fun s t hs hst ht => ?_
  · rw [MeasurableEquiv.restrict_map, hp, Measure.restrict_congr_set (hae _ _), al_restrict]
  · rw [MeasurableEquiv.map_apply, hp, measure_congr (hae _ _), al_Ioc h' (by linarith) (by linarith) (by linarith)]
    refine (len_neg P (-t) (-s)).trans ?_
    rw [neg_neg, neg_neg]

end ChargeContinuity.C3
