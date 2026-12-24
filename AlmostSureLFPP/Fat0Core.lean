import Mathlib

/-!
# J16: events which happen infinitely often, and the descent of a property to the law

`compl_le` is the general form of `Skel.StJ16` (any measure, `∃ᶠ n` instead of `∀ᶠ n` in the hypothesis), `le_nullMeasurable` the form for null-measurable events,
`exists_subseq` the subsequence (depending on `ω`), `ae_map_of_ae` the transfer to the law.
-/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace AlmostSureLFPP.Fat0

variable {Ω : Type*} [MeasurableSpace Ω]

omit [MeasurableSpace Ω] in
/-- the complement of `⋂_J limsup_n A n J` as an increasing union -/
theorem compl_eq (A : ℕ → ℕ → Set Ω) (hA : ∀ n, Antitone (A n)) :
    {ω | ∀ J, ∃ᶠ n in atTop, ω ∈ A n J}ᶜ = ⋃ N : ℕ, ⋂ n ≥ N, (A n N)ᶜ := by
  ext ω
  simp only [mem_compl_iff, mem_ofPred_eq, not_forall, not_frequently, eventually_atTop, mem_iUnion, mem_iInter]
  constructor
  · rintro ⟨J, N, h⟩
    exact ⟨max J N, fun n hn hω => h n ((le_max_right _ _).trans hn) (hA n (le_max_left _ _) hω)⟩
  · rintro ⟨N, h⟩
    exact ⟨N, N, h⟩

/-- **J16**, outer measure of the complements; it is enough that the bound holds for infinitely many `n` (for each `J`). -/
theorem compl_le (P : Measure Ω) (A : ℕ → ℕ → Set Ω) (q : ℝ≥0∞) (hA : ∀ n, Antitone (A n))
    (h : ∀ J, ∃ᶠ n in atTop, P (A n J)ᶜ ≤ q) : P {ω | ∀ J, ∃ᶠ n in atTop, ω ∈ A n J}ᶜ ≤ q := by
  have hm : Monotone fun N : ℕ => ⋂ n ≥ N, (A n N)ᶜ := by
    intro N M hNM ω hω
    simp only [mem_iInter, mem_compl_iff] at hω ⊢
    exact fun n hn h' => hω n (hNM.trans hn) (hA n hNM h')
  rw [compl_eq A hA, hm.measure_iUnion]
  refine iSup_le fun N => ?_
  obtain ⟨n, hn, hq⟩ := frequently_atTop.1 (h N) N
  exact (measure_mono (iInter₂_subset n hn)).trans hq

/-- the limit event is null-measurable if the events are -/
theorem nullMeasurableSet_limit {P : Measure Ω} {A : ℕ → ℕ → Set Ω} (hm : ∀ n J, NullMeasurableSet (A n J) P) :
    NullMeasurableSet {ω | ∀ J, ∃ᶠ n in atTop, ω ∈ A n J} P := by
  have : {ω | ∀ J, ∃ᶠ n in atTop, ω ∈ A n J} = ⋂ J : ℕ, ⋂ N : ℕ, ⋃ n ≥ N, A n J := by
    ext ω
    simp only [mem_ofPred_eq, frequently_atTop, mem_iInter, mem_iUnion, exists_prop]
  rw [this]
  exact .iInter fun J => .iInter fun N => .iUnion fun n => .iUnion fun _ => hm n J

/-- **J16 for null-measurable events**: `P (A n J) ≥ p` for infinitely many `n` (each `J`) gives `P (⋂_J limsup_n A n J) ≥ p`. -/
theorem le_nullMeasurable (P : Measure Ω) [IsProbabilityMeasure P] (A : ℕ → ℕ → Set Ω) (p : ℝ≥0∞) (hA : ∀ n, Antitone (A n))
    (hm : ∀ n J, NullMeasurableSet (A n J) P) (h : ∀ J, ∃ᶠ n in atTop, p ≤ P (A n J)) :
    p ≤ P {ω | ∀ J, ∃ᶠ n in atTop, ω ∈ A n J} := by
  have hp : p ≤ 1 := by
    obtain ⟨n, hn⟩ := (h 0).exists
    exact hn.trans prob_le_one
  have key := compl_le P A (1 - p) hA fun J => (h J).mono fun n hn => by
    rw [prob_compl_eq_one_sub₀ (hm n J)]
    exact tsub_le_tsub_left hn 1
  rw [prob_compl_eq_one_sub₀ (nullMeasurableSet_limit hm)] at key
  exact (ENNReal.sub_le_sub_iff_left hp ENNReal.one_ne_top).1 key

omit [MeasurableSpace Ω] in
/-- at a sample of the limit event there is one subsequence `n_0 < n_1 < …` with `ω ∈ A n_k J` for all `J ≤ k` -/
theorem exists_subseq {A : ℕ → ℕ → Set Ω} (hA : ∀ n, Antitone (A n)) {ω : Ω} (h : ∀ J, ∃ᶠ n in atTop, ω ∈ A n J) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, ∀ J ≤ k, ω ∈ A (φ k) J := by
  obtain ⟨φ, hφ, h'⟩ := extraction_forall_of_frequently h
  exact ⟨φ, hφ, fun k J hJ => hA _ hJ (h' k)⟩

/-- **Descent to the law**: if the sample space is standard Borel and the diagonal of the target is measurable, a property `p`
(no measurability of `p`) which holds at `H ω` for almost every `ω` holds for almost every `g` under the law of `H`. -/
theorem ae_map_of_ae [StandardBorelSpace Ω] {β : Type*} [MeasurableSpace β] [MeasurableEq β] (P : Measure Ω) [IsFiniteMeasure P]
    {H : Ω → β} (hH : AEMeasurable H P) {p : β → Prop} (h : ∀ᵐ ω ∂P, p (H ω)) : ∀ᵐ g ∂(P.map H), p g := by
  wlog hH' : Measurable H generalizing H
  · rw [Measure.map_congr hH.ae_eq_mk]
    refine this hH.measurable_mk.aemeasurable ?_ hH.measurable_mk
    filter_upwards [h, hH.ae_eq_mk] with ω h1 h2
    rwa [← h2]
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · rw [Measure.eq_zero_of_isEmpty P]
    simp
  have hd : (P.map H) ⊗ₘ condDistrib id H P = P.map fun ω => (H ω, ω) := compProd_map_condDistrib hH'.aemeasurable aemeasurable_id
  have hpair : Measurable fun ω => (H ω, ω) := hH'.prodMk measurable_id
  have h1 : ∀ᵐ x ∂((P.map H) ⊗ₘ condDistrib id H P), H x.2 = x.1 := by
    rw [hd, ae_map_iff hpair.aemeasurable (p := fun x : β × Ω => H x.2 = x.1)
      (measurableSet_eq_fun (hH'.comp measurable_snd) measurable_fst)]
    exact ae_of_all _ fun _ => rfl
  have h2 : ∀ᵐ x ∂((P.map H) ⊗ₘ condDistrib id H P), p (H x.2) := by
    rw [hd]
    have : Measure.map Prod.snd (P.map fun ω => (H ω, ω)) = P := by
      rw [Measure.map_map measurable_snd hpair]
      exact Measure.map_id
    rw [← this] at h
    exact ae_of_ae_map measurable_snd.aemeasurable h
  filter_upwards [Measure.ae_ae_of_ae_compProd (h1.and h2)] with g hg
  obtain ⟨ω, e, hω⟩ := hg.exists
  exact e ▸ hω

/-- the same for a variable `h` on another (arbitrary) probability space with the law of `H` -/
theorem ae_of_map_eq [StandardBorelSpace Ω] {β Ω' : Type*} [MeasurableSpace β] [MeasurableEq β] [MeasurableSpace Ω'] {P : Measure Ω}
    [IsFiniteMeasure P] {P' : Measure Ω'} {H : Ω → β} (hH : AEMeasurable H P) {h : Ω' → β} (hh : AEMeasurable h P') (e : P'.map h = P.map H)
    {p : β → Prop} (hp : ∀ᵐ ω ∂P, p (H ω)) : ∀ᵐ ω ∂P', p (h ω) :=
  ae_of_ae_map hh (e ▸ ae_map_of_ae P hH hp)

end AlmostSureLFPP.Fat0
