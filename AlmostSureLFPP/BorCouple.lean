import SupercriticalLQGUniqueness.B2.DG20Lim.SkUpgradeUniversal

/-!
# Step C11: the coupling

`couple`: for measurable functions `C n` of the planar field with values in a compact Polish space there is, along a subsequence, a coupling on a standard Borel space with `hN n → h'` in the topology of distributions and `C (s n) (hN n) → Z`, all fields with the law of the normalized field.
(Prokhorov and Skorokhod; the text follows `SupercriticalLQGUniqueness.B2.DG20Lim.SkUpgradeUniversal`, where `C n` is a special function.)
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set LQGMetric
open SupercriticalLQGUniqueness SupercriticalLQGUniqueness.B2.DG20Lim
open scoped ENNReal

namespace AlmostSureLFPP.Bor

theorem couple {T : Type} [TopologicalSpace T] [PolishSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T] (C : ℕ → DistC → T) (hC : ∀ n, Measurable (C n)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (_ : StandardBorelSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P') (hN : ℕ → Ω' → DistC) (h' : Ω' → DistC) (Z : Ω' → T),
      (∀ n, Measurable (hN n)) ∧ Measurable Z ∧ (∀ n, P'.map (hN n) = normGFFLaw) ∧ IsNormalizedWholePlaneGFF h' P' ∧
      (∀ᵐ ω ∂P', Tendsto (fun n => hN n ω) atTop (𝓝 (h' ω))) ∧ ∀ᵐ ω ∂P', Tendsto (fun n => C (s n) (hN n ω)) atTop (𝓝 (Z ω)) := by
  haveI : IsProbabilityMeasure normGFFLaw := B2.PfeAxioms.normalized_canonical_model.1
  obtain ⟨s, hs, ρ, hlim, hmarg⟩ := LQGMetric.DFGPS.L217.exists_limit_coupling (P := normGFFLaw) measurable_fieldCoords hC (IsTightMeasureSet.of_compactSpace)
  obtain ⟨Ω', mΩ', sbΩ', P', hP', Y, Ylim, hY, hYlim, hYlaw, hYlimLaw, hYconv⟩ := LQGMetric.DFGPS.L217.exists_skorokhod_representation_sb hlim
  have hG : ∀ n, Measurable fun g => (fieldCoords g, C (s n) g) := fun n => measurable_fieldCoords.prodMk (hC _)
  have hdec : Measurable (fun q : FieldCoords => pairJInv ⊤ q.1) := (measurable_pairJInv ⊤).comp measurable_fst
  have hid : (fun q : FieldCoords => pairJInv ⊤ q.1) ∘ fieldCoords = id := funext fun g => pairJInv_pairJ ⊤ g
  have hlim1 : P'.map (fun ω => (Ylim ω).1) = normGFFLaw.map fieldCoords := by
    rw [← hmarg, ← hYlimLaw, Measure.map_map measurable_fst hYlim]; rfl
  have hY1 : ∀ n, P'.map (fun ω => (Y n ω).1) = normGFFLaw.map fieldCoords := fun n => by
    have h1 : P'.map (fun ω => (Y n ω).1) = (P'.map (Y n)).map Prod.fst := (Measure.map_map measurable_fst (hY n)).symm
    rw [h1, hYlaw n]
    exact Measure.map_map measurable_fst (hG n)
  have hdecm : ∀ {W : Ω' → FieldCoords}, Measurable W → P'.map W = normGFFLaw.map fieldCoords → P'.map (fun ω => pairJInv ⊤ (W ω).1) = normGFFLaw := fun {W} hW h1 => by
    have h2 : P'.map (fun ω => pairJInv ⊤ (W ω).1) = (P'.map W).map (fun q : FieldCoords => pairJInv ⊤ q.1) := (Measure.map_map hdec hW).symm
    rw [h2, h1, Measure.map_map hdec measurable_fieldCoords, hid, Measure.map_id]
  have hpj : ∀ {W : Ω' → FieldCoords}, Measurable W → P'.map W = normGFFLaw.map fieldCoords → ∀ᵐ ω ∂P', pairJ ⊤ (pairJInv ⊤ (W ω).1) = (W ω).1 := fun {W} hW h1 => by
    refine ae_pairJ_pairJInv_eq_of_law P' normGFFLaw (fun ω => (W ω).1) (measurable_fst.comp hW) id measurable_id ?_
    have h2 : P'.map (fun ω => (W ω).1) = (P'.map W).map Prod.fst := (Measure.map_map measurable_fst hW).symm
    rw [h2, h1]
    exact Measure.map_map measurable_fst measurable_fieldCoords
  -- the coordinates are functions of the field
  let S : ℕ → Set (FieldCoords × T) := fun n => {y | y = (fieldCoords (pairJInv ⊤ y.1.1), C (s n) (pairJInv ⊤ y.1.1))}
  have hdec' : Measurable fun y : FieldCoords × T => pairJInv ⊤ y.1.1 := hdec.comp measurable_fst
  have hS : ∀ n, MeasurableSet (S n) := fun n => measurableSet_eq_fun measurable_id ((hG n).comp hdec')
  have hgr : ∀ n, ∀ᵐ ω ∂P', Y n ω ∈ S n := fun n => by
    have h1 : ∀ᵐ y ∂(P'.map (Y n)), y ∈ S n := by
      rw [hYlaw n]
      refine (ae_map_iff (p := fun y => y ∈ S n) (hG n).aemeasurable (hS n)).2 (Eventually.of_forall fun g => ?_)
      change (fieldCoords g, C (s n) g) = (fieldCoords (pairJInv ⊤ (pairJ ⊤ g)), C (s n) (pairJInv ⊤ (pairJ ⊤ g)))
      rw [pairJInv_pairJ]
    exact (ae_map_iff (p := fun y => y ∈ S n) (hY n).aemeasurable (hS n)).1 h1
  let Fin : Set FieldCoords := {q | ∀ k, ∃ N, q.2 (k, N) < ⊤}
  have hFinM : MeasurableSet Fin := by
    simp only [Fin, Set.ofPred_forall, Set.ofPred_exists]
    exact MeasurableSet.iInter fun k => MeasurableSet.iUnion fun N => measurableSet_lt ((measurable_pi_apply (k, N)).comp measurable_snd) measurable_const
  have hFin : ∀ᵐ ω ∂P', (Ylim ω).1 ∈ Fin := by
    have h1 : ∀ᵐ q ∂(P'.map (fun ω => (Ylim ω).1)), q ∈ Fin := by
      rw [hlim1]
      exact (ae_map_iff (p := fun q => q ∈ Fin) measurable_fieldCoords.aemeasurable hFinM).2 (Eventually.of_forall fun g k => exists_ordCoord_lt_top g k)
    exact (ae_map_iff (p := fun q => q ∈ Fin) (measurable_fst.comp hYlim).aemeasurable hFinM).1 h1
  refine ⟨s, hs, Ω', mΩ', sbΩ', P', hP', fun n ω => pairJInv ⊤ (Y n ω).1.1, fun ω => pairJInv ⊤ (Ylim ω).1.1, fun ω => (Ylim ω).2, fun n => hdec'.comp (hY n), measurable_snd.comp hYlim,
    fun n => hdecm (measurable_fst.comp (hY n)) (hY1 n), ?_, ?_, ?_⟩
  · refine normalizedGFF_of_law_eq (id : DistC → DistC) B2.PfeAxioms.normalized_canonical_model.2 _ (hdec'.comp hYlim) ?_
    rw [Measure.map_id]; exact hdecm (measurable_fst.comp hYlim) hlim1
  · filter_upwards [hFin, ae_all_iff.2 hgr, ae_all_iff.2 fun n => hpj (measurable_fst.comp (hY n)) (hY1 n), hpj (measurable_fst.comp hYlim) hlim1] with ω h1 h2 h3 h4
    refine tendsto_distC_of_ordCoords (u := fun n => (Y n ω).1.2) (u₀ := (Ylim ω).1.2) (fun n => ?_) (((continuous_snd.comp continuous_fst).tendsto (Ylim ω)).comp (hYconv ω)) h1 ?_
    · have h5 : Y n ω = _ := h2 n
      exact congrArg (fun y : FieldCoords × T => y.1.2) h5
    · have h6 := ((continuous_fst.comp continuous_fst).tendsto (Ylim ω)).comp (hYconv ω)
      refine (h6.congr fun n => (h3 n).symm).trans (le_of_eq ?_)
      exact congrArg 𝓝 h4.symm
  · filter_upwards [ae_all_iff.2 hgr] with ω h2
    refine ((continuous_snd.tendsto (Ylim ω)).comp (hYconv ω)).congr fun n => ?_
    have h5 : Y n ω = _ := h2 n
    exact congrArg Prod.snd h5

end AlmostSureLFPP.Bor
