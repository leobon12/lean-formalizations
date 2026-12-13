import LocalMeasureNonexistence.Adm.Basic

/-!
# INFU: the universal infinite alternative (packet P-LM-INFU)

LM: `source/higher-dimensional-local-measure-nonexistence.pdf`, end of the proof of Theorem 1.2 (`.txt` l. 521–527): for
an admissible field `h` on a domain `U`, take a countable cover of `U` by relatively compact neighbourhoods on which
`Law(h) ≪ Law(X)`; in the infinite case locality and absolute continuity force infinite mass on every member of a countable
basis subordinate to this cover, and every nonempty open subset of `U` contains one such basis element.

Plan `planning/PACKETS-LM.md`, card INFU; the headline `altInf_of_hat` is copied byte-for-byte from the normative probe
`planning/drafts/PLAN-LM/Probe.lean` (l. 458–461). Closes `LM:thm1.2#universal-infinite` (the headline is its contract).
Inputs: ADM (`isAdmissible_hat`, `map_restrictTo_hatField`, `measurable_hatField`, `exists_ratBall_cover`,
`ae_assignment_mem_of_map_ac`), Mathlib.

Proof. (1) On every domain `B`, `ĥ|_B` gives infinite total mass a.s. (locality of `ĥ` on `ℝ^d` with `V = B`, and the
hypothesis on the open set `B ⊆ ℝ^d`). (2) For a rational ball `B ≤ U` with `Law(h|_B) ≪ Law(Ĥ|_B)`, law transfer gives
`m^B_{h|_B}(B) = ∞` a.s., and locality of `h` gives `m^U_h(B) = ∞` a.s. (3) Countably many rational balls: a.s. all of
them at once; every nonempty open `O ⊆ U` contains one of them (`exists_ratBall_cover`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal
open HigherDimLQGMetric
open HigherDimLFPP (Rd)

namespace LocalMeasureNonexistence.Final

variable {d : ℕ}

/-- `hatP d` is a probability measure (local copy; `normLGFLaw_spec`). -/
private theorem infu_isProbabilityMeasure_hatP (hd : 2 ≤ d) : IsProbabilityMeasure (hatP d) := by
  have := (normLGFLaw_spec d hd).1
  rw [hatP]
  infer_instance

/-- The points of `U` lying in a subdomain `V ≤ U` are the image of `V` under the inclusion. -/
private theorem infu_image_univ_eq {U V : TopologicalSpace.Opens (Rd d)} (hVU : V ≤ U) :
    (fun x : V => (⟨x.1, hVU x.2⟩ : U)) '' univ = {y : U | (y : Rd d) ∈ V} := by
  ext y
  simp only [image_univ, mem_range, mem_ofPred_eq]
  constructor
  · rintro ⟨x, rfl⟩; exact x.2
  · intro hy; exact ⟨⟨y.1, hy⟩, rfl⟩

/-- INFU step (1) (LM l. 504–513, in the infinite case): on every domain `B`, the reference field restricted to `B` gives
infinite total mass, `hatP`-a.s. -/
theorem ae_hat_restrict_univ_eq_top (hd : 2 ≤ d) (m : Assignment d) (hloc : IsLocal hd m)
    (hinf : ∀ᵐ p ∂(hatP d), ∀ O : Set (univD d).1, IsOpen O → O.Nonempty →
      m (univD d) (restrictTo (univD d).1 (hatField p)) O = ∞) (B : Domain d) :
    ∀ᵐ p ∂(hatP d), m B (restrictTo B.1 (hatField p)) univ = ∞ := by
  have := infu_isProbabilityMeasure_hatP hd
  have hle : B.1 ≤ (univD d).1 := le_top
  have hl := hloc (univD d) (hatP d) (fun p => restrictTo (univD d).1 (hatField p)) (Adm.isAdmissible_hat hd (univD d))
    B hle
  have hopen : IsOpen {y : (univD d).1 | (y : Rd d) ∈ B.1} := B.1.isOpen.preimage continuous_subtype_val
  have hne : ({y : (univD d).1 | (y : Rd d) ∈ B.1}).Nonempty := by
    obtain ⟨x, hx⟩ := B.2.nonempty
    exact ⟨⟨x, hle hx⟩, hx⟩
  filter_upwards [hl, hinf] with p hp hq
  have h1 := hp univ MeasurableSet.univ
  rw [infu_image_univ_eq hle, hq _ hopen hne, restrictOn_restrictTo hle] at h1
  exact h1.symm

/-- INFU step (2) (LM l. 521–526): if `h` is admissible on `U`, `B ≤ U` is a domain and `Law(h|_B) ≪ Law(Ĥ|_B)`, then
`m^U_h(B) = ∞` almost surely. -/
theorem ae_eq_top_of_map_ac (hd : 2 ≤ d) (m : Assignment d) (hm : ∀ U, Measurable (m U)) (hloc : IsLocal hd m)
    (hinf : ∀ᵐ p ∂(hatP d), ∀ O : Set (univD d).1, IsOpen O → O.Nonempty →
      m (univD d) (restrictTo (univD d).1 (hatField p)) O = ∞)
    (U : Domain d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → DistOn U.1) (hadm : IsAdmissible hd U.1 P h) (B : Domain d) (hle : B.1 ≤ U.1)
    (hac : P.map (fun ω => restrictOn hle (h ω)) ≪ (hatHLaw d hd).map (restrictTo B.1)) :
    ∀ᵐ ω ∂P, m U (h ω) {y : U.1 | (y : Rd d) ∈ B.1} = ∞ := by
  have hS : MeasurableSet {μ : Measure B.1 | μ univ = ∞} :=
    Measure.measurable_coe MeasurableSet.univ (measurableSet_singleton ∞)
  have hac' : P.map (fun ω => restrictOn hle (h ω)) ≪
      (hatP d).map (fun p => restrictTo B.1 (hatField p)) := by
    rwa [Adm.map_restrictTo_hatField hd B.1]
  have htr := Adm.ae_assignment_mem_of_map_ac m B (hm B)
    ((measurable_restrictOn hle).comp hadm.1).aemeasurable
    ((measurable_restrictTo B.1).comp Adm.measurable_hatField).aemeasurable hac' hS
    (ae_hat_restrict_univ_eq_top hd m hloc hinf B)
  filter_upwards [htr, hloc U P h hadm B hle] with ω hω hl
  have h1 := hl univ MeasurableSet.univ
  rw [infu_image_univ_eq hle] at h1
  rw [h1]
  exact hω

/-- INFU (`LM:thm1.2#universal-infinite`): the infinite alternative from `ĥ`. -/
theorem altInf_of_hat (hd : 2 ≤ d) (m : Assignment d) (hm : ∀ U, Measurable (m U)) (hloc : IsLocal hd m)
    (hinf : ∀ᵐ p ∂(hatP d), ∀ O : Set (univD d).1, IsOpen O → O.Nonempty →
      m (univD d) (restrictTo (univD d).1 (hatField p)) O = ∞) : AltInf hd m := by
  intro U Ω _ P _ h hadm
  -- (3) all the (countably many) good rational balls at once
  have hall : ∀ᵐ ω ∂P, ∀ k : ℕ × ℕ, (∃ hle : (ratBallD d k.1 k.2).1 ≤ U.1,
      P.map (fun ω => restrictOn hle (h ω)) ≪ (hatHLaw d hd).map (restrictTo (ratBallD d k.1 k.2).1)) →
      m U (h ω) {y : U.1 | (y : Rd d) ∈ (ratBallD d k.1 k.2).1} = ∞ := by
    refine ae_all_iff.2 fun k => ?_
    by_cases hk : ∃ hle : (ratBallD d k.1 k.2).1 ≤ U.1,
        P.map (fun ω => restrictOn hle (h ω)) ≪ (hatHLaw d hd).map (restrictTo (ratBallD d k.1 k.2).1)
    · obtain ⟨hle, hac⟩ := hk
      filter_upwards [ae_eq_top_of_map_ac hd m hm hloc hinf U P h hadm (ratBallD d k.1 k.2) hle hac]
        with ω hω _ using hω
    · exact Eventually.of_forall fun ω hk' => absurd hk' hk
  filter_upwards [hall] with ω hω
  intro O hO hne
  obtain ⟨x, hx⟩ := hne
  obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.1 hO
  obtain ⟨i, j, hle, hxB, hBO, -, -, hac⟩ := Adm.exists_ratBall_cover hd hadm x.2 hO' hx
  refine measure_mono_top (fun y hy => ?_) (hω (i, j) ⟨hle, hac⟩)
  exact hBO hy

end LocalMeasureNonexistence.Final
