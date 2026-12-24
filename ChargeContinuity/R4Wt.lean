import ChargeContinuity.SkelRTool
import ChargeContinuity.A6Main
import ChargeContinuity.C3Meas

/-!
# `StR4`, part 1: weighted lengths of `φ·M`, comparison of two weights, undoing a change of the weight

* `wlen_weyl`, `wdist_weyl`, `isMin_weyl`: with the weight `w` for the metric `φ·M` one has the weight `w φ` for `M`.
* `wlen_mono`, `wdist_le_intDist`: comparison of weights; a set on which the weight is `1`.
* `wlen_undo`: if `w ≤ w'` at all times outside finitely many visits to sets `B i`, and `w ≤ 1` during these visits, then `∫ w ≤ ∫ w' + ∑ spn (B i)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory PositiveQMetric StrongConfluence
open NonposCharge (intDist weylMet)
open StrongConfluence.Tkt (Reg)
open ChargeContinuity.Skel
open scoped ENNReal

namespace ChargeContinuity.R4
variable {d : ℕ} {M : ExtMetric (Space d)} {U V : Set (Space d)} {w w' φ : Space d → ℝ} {P Q : ℝ → Space d} {u v s t : ℝ}

theorem isPath_weyl (hM : Reg M) (hφ : Continuous φ) (hpos : ∀ x, 0 < φ x) : IsPath (weylMet M φ) P u v ↔ IsPath M P u v :=
  ⟨fun h => (fun h1 => ⟨h1.1, h1.2⟩) ((Tkt.weylMet_curve hM hφ hpos).1 ⟨h.1, h.2⟩), fun h => (fun h1 => ⟨h1.1, h1.2⟩) ((Tkt.weylMet_curve hM hφ hpos).2 ⟨h.1, h.2⟩)⟩

theorem wlen_weyl (hM : Reg M) (hφ : Continuous φ) (hpos : ∀ x, 0 < φ x) (hw : ContinuousOn w U) (hwp : ∀ x ∈ U, 0 < w x) (hP : IsPath M P u v) (hPU : MapsTo P (Icc u v) U) :
    wlen (weylMet M φ) w P u v = wlen M (fun x => w x * φ x) P u v := by
  obtain ⟨w', h1, h2, h3⟩ := A6.exists_ext_path hM hw hwp hP hPU
  have hP' := (isPath_weyl hM hφ hpos).2 hP
  rw [A6.wlen_congr hP' h3, A6.wlen_congr (w' := fun x => w' x * φ x) hP fun t ht => by rw [h3 t ht], A7.wlen_eq (hM.weyl hφ hpos) h1 h2 hP',
    A7.wlen_eq (w := fun x => w' x * φ x) hM (h1.mul hφ) (fun x => mul_pos (h2 x) (hpos x)) hP, Tkt.weylMet_mul hM hφ hpos h1 h2]

theorem wdist_weyl (hM : Reg M) (hφ : Continuous φ) (hpos : ∀ x, 0 < φ x) (hw : ContinuousOn w U) (hwp : ∀ x ∈ U, 0 < w x) (x y : Space d) :
    wdist (weylMet M φ) w U x y = wdist M (fun x => w x * φ x) U x y := by
  refine le_antisymm (le_iInf₂ fun P u => le_iInf₂ fun v hP => le_iInf₂ fun hm h0 => le_iInf fun h1 => ?_) (le_iInf₂ fun P u => le_iInf₂ fun v hP => le_iInf₂ fun hm h0 => le_iInf fun h1 => ?_)
  · rw [← h0, ← h1, ← wlen_weyl hM hφ hpos hw hwp hP hm]
    exact A6.wdist_le ((isPath_weyl hM hφ hpos).2 hP) hm
  · have hP' := (isPath_weyl hM hφ hpos).1 hP
    rw [← h0, ← h1, wlen_weyl hM hφ hpos hw hwp hP' hm]
    exact A6.wdist_le hP' hm

theorem isMin_weyl (hM : Reg M) (hφ : Continuous φ) (hpos : ∀ x, 0 < φ x) (hw : ContinuousOn w U) (hwp : ∀ x ∈ U, 0 < w x) (h : IsMin (weylMet M φ) w U P u v) :
    IsMin M (fun x => w x * φ x) U P u v := by
  have hP' := (isPath_weyl hM hφ hpos).1 h.toIsPath
  exact ⟨hP', h.mapsTo, by rw [← wlen_weyl hM hφ hpos hw hwp hP' h.mapsTo, h.eq, wdist_weyl hM hφ hpos hw hwp]⟩

theorem wlen_mono (hP : IsPath M P u v) (h : ∀ t ∈ Icc u v, w (P t) ≤ w' (P t)) : wlen M w P u v ≤ wlen M w' P u v := by
  rw [wlen, wlen, dite_eq_left hP, dite_eq_left hP]
  refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_))
  exact ENNReal.ofReal_le_ofReal (h t (Ioc_subset_Icc_self ht))

/-- on a part `V` of `U` with weight `1` the weighted distance is at most the internal distance -/
theorem wdist_le_intDist (hV : V ⊆ U) (h1 : ∀ x ∈ V, w x = 1) (x y : Space d) : wdist M w U x y ≤ intDist M V x y := by
  rw [← wdist_one]
  refine le_iInf₂ fun P u => le_iInf₂ fun v hP => le_iInf₂ fun hm h0 => le_iInf fun h2 => ?_
  rw [← h0, ← h2, A6.wlen_congr (w' := w) hP fun t ht => (h1 _ (hm ht)).symm]
  exact A6.wdist_le hP (hm.mono_right hV)

/-- the length between the first and the last visit: the visits are in this interval -/
theorem visits_subset (P : ℝ → Space d) (u v : ℝ) (F : Set (Space d)) : visits P u v F ⊆ Icc (sInf (visits P u v F)) (sSup (visits P u v F)) :=
  fun _ hs => ⟨csInf_le ⟨u, fun _ h => h.1.1⟩ hs, le_csSup ⟨v, fun _ h => h.1.2⟩ hs⟩

theorem visits_bds {F : Set (Space d)} (h : (visits P u v F).Nonempty) :
    u ≤ sInf (visits P u v F) ∧ sInf (visits P u v F) ≤ sSup (visits P u v F) ∧ sSup (visits P u v F) ≤ v :=
  ⟨le_csInf h fun _ h => h.1.1, csInf_le_csSup h ⟨u, fun _ h => h.1.1⟩ ⟨v, fun _ h => h.1.2⟩, csSup_le h fun _ h => h.1.2⟩

theorem spn_eq_len {F : Set (Space d)} (h : (visits P u v F).Nonempty) : spn M P u v F = M.len P (sInf (visits P u v F)) (sSup (visits P u v F)) := by
  rw [spn, ite_eq_left h]

theorem visits_compact {F : Set (Space d)} (hP : ContinuousOn P (Icc u v)) (hF : IsClosed F) : IsCompact (visits P u v F) :=
  isCompact_Icc.of_isClosed_subset (hP.preimage_isClosed_of_isClosed isClosed_Icc hF) fun _ h => h.1

theorem first_mem {F : Set (Space d)} (hP : ContinuousOn P (Icc u v)) (hF : IsClosed F) (h : (visits P u v F).Nonempty) : sInf (visits P u v F) ∈ visits P u v F :=
  (visits_compact hP hF).sInf_mem h

theorem last_mem {F : Set (Space d)} (hP : ContinuousOn P (Icc u v)) (hF : IsClosed F) (h : (visits P u v F).Nonempty) : sSup (visits P u v F) ∈ visits P u v F :=
  (visits_compact hP hF).sSup_mem h

/-- **undoing a change of the weight** -/
theorem wlen_undo {ι : Type*} (I : Finset ι) (B : ι → Set (Space d)) (hP : IsPath M P u v) (h : ∀ s ∈ Icc u v, w (P s) ≤ w' (P s) ∨ ∃ i ∈ I, P s ∈ B i ∧ w (P s) ≤ 1) :
    wlen M w P u v ≤ wlen M w' P u v + ∑ i ∈ I, spn M P u v (B i) := by
  classical
  rw [wlen, wlen, dite_eq_left hP, dite_eq_left hP]
  have key : ∀ J : Finset ι, ∀ f g : ℝ → ℝ≥0∞, (∀ᵐ s ∂(C3.al hP), f s ≤ g s + ∑ i ∈ J, (Icc (sInf (visits P u v (B i))) (sSup (visits P u v (B i)))).indicator (1 : ℝ → ℝ≥0∞) s) →
      ∫⁻ s, f s ∂(C3.al hP) ≤ ∫⁻ s, g s ∂(C3.al hP) + ∑ i ∈ J, ∫⁻ s, (Icc (sInf (visits P u v (B i))) (sSup (visits P u v (B i)))).indicator (1 : ℝ → ℝ≥0∞) s ∂(C3.al hP) := fun J f g hfg => by
    refine (lintegral_mono_ae hfg).trans (le_of_eq ?_)
    rw [lintegral_add_right _ (Finset.measurable_sum _ fun i _ => measurable_one.indicator measurableSet_Icc), lintegral_finsetSum _ fun i _ => measurable_one.indicator measurableSet_Icc]
  let J := I.filter fun i => (visits P u v (B i)).Nonempty
  refine (key J (fun s => ENNReal.ofReal (w (P s))) (fun s => ENNReal.ofReal (w' (P s))) ?_).trans ?_
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs => ?_)
    have hs' := Ioc_subset_Icc_self hs
    rcases h s hs' with h1 | ⟨i, hi, h1, h2⟩
    · exact (ENNReal.ofReal_le_ofReal h1).trans le_self_add
    · have hv : s ∈ visits P u v (B i) := ⟨hs', h1⟩
      refine le_trans ?_ (le_add_of_nonneg_left zero_le)
      refine le_trans ?_ (Finset.single_le_sum (f := fun i => (Icc (sInf (visits P u v (B i))) (sSup (visits P u v (B i)))).indicator (1 : ℝ → ℝ≥0∞) s) (fun _ _ => zero_le) (Finset.mem_filter.2 ⟨hi, ⟨s, hv⟩⟩))
      simp only [indicator_of_mem (visits_subset P u v (B i) hv), Pi.one_apply]
      exact (ENNReal.ofReal_le_ofReal h2).trans_eq ENNReal.ofReal_one
  · refine add_le_add le_rfl ((Finset.sum_le_sum fun i hi => ?_).trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ I)))
    have hn := (Finset.mem_filter.1 hi).2
    obtain ⟨h1, h2, h3⟩ := visits_bds hn
    rw [lintegral_indicator_one measurableSet_Icc, spn_eq_len hn, ← C3.al_Ioc hP h1 h2 h3, ← Ioc_insert_left h2, insert_eq]
    refine (measure_union_le _ _).trans ?_
    rw [C3.arclen_singleton, zero_add]

end ChargeContinuity.R4
