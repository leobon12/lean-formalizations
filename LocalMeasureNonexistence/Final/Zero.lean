import LocalMeasureNonexistence.Adm.Basic

/-!
# ZERO: the zero alternative (a) of Theorem 1.2 from the reference field (packet P-LM-ZERO)

LM: `source/higher-dimensional-local-measure-nonexistence.pdf`, §5.2 (`.txt` l. 517–520: "If instead `m^{ℝ^d}_X = 0`
almost surely, locality immediately gives the same zero statement for the assignment to `X` on every deterministic
subdomain"; l. 521–524: "let `h` be any admissible field on any domain `U`. Take a countable cover of `U` … In the zero
case, locality and absolute continuity force zero mass on each member of the cover, hence on `U`"). Plan
`planning/PACKETS-LM.md`, card ZERO; the headline `altZero_of_hat` is copied byte-for-byte from the normative probe
`planning/drafts/PLAN-LM/Probe.lean` (l. 453–455).

Route GCR B1: the reference field is `ĥ` on `hatP` (law `hatHLaw`), not `X`; admissibility is relative to `hatHLaw` itself.

Graph nodes closed here:
* `LM:thm1.2#zero-case` — `zero_case_hat` (every deterministic subdomain `V`; locality for `ĥ` on `ℝ^d`).
* `LM:thm1.2#universal-zero` — the headline `altZero_of_hat` (its contract is exactly `AltZero`): ADM's countable cover
  `exists_countable_ratBall_cover`, law transfer `ae_assignment_mem_of_map_ac`, locality for `h` on `U`, countable
  subadditivity.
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

/-- `hatP d` is a probability measure (`normLGFLaw_spec` and `gaussianReal`). -/
private theorem isProbabilityMeasure_hatP_zero (hd : 2 ≤ d) : IsProbabilityMeasure (hatP d) := by
  have := (normLGFLaw_spec d hd).1
  rw [hatP]
  infer_instance

/-- **Zero case on every subdomain** (`LM:thm1.2#zero-case`, contract `lm.thm1.2#zero-case`; LM l. 517–520, route GCR B1:
`ĥ` on `hatP` in place of `X`): if `m^{ℝ^d}_{ĥ} = 0` almost surely, then for every deterministic domain `V`,
`m^V_{ĥ|_V} = 0` almost surely (locality (2) for the admissible `ĥ` on `ℝ^d` and the subdomain `V`). -/
theorem zero_case_hat (hd : 2 ≤ d) (m : Assignment d) (hloc : IsLocal hd m)
    (h0 : ∀ᵐ p ∂(hatP d), m (univD d) (restrictTo (univD d).1 (hatField p)) = 0) (V : Domain d) :
    ∀ᵐ p ∂(hatP d), m V (restrictTo V.1 (hatField p)) = 0 := by
  have := isProbabilityMeasure_hatP_zero hd
  have hVU : V.1 ≤ (univD d).1 := fun _ _ => trivial
  have hl := hloc (univD d) (hatP d) (fun p => restrictTo (univD d).1 (hatField p))
    (Adm.isAdmissible_hat hd (univD d)) V hVU
  filter_upwards [hl, h0] with p hp hp0
  have h1 := hp univ MeasurableSet.univ
  rw [hp0, Measure.coe_zero, Pi.zero_apply, restrictOn_restrictTo hVU] at h1
  exact Measure.measure_univ_eq_zero.1 h1.symm

/-- ZERO (`LM:thm1.2#zero-case`, `#cover`, `#universal-zero`): the zero alternative from `ĥ`.

Closes `LM:thm1.2#universal-zero` (contract `lm.thm1.2#universal-zero`; LM l. 521–524): for `h` admissible on `U`, ADM's
countable cover by rational balls `B_k ≤ U` with `Law(h|_{B_k}) ≪ Law(Ĥ|_{B_k})`; `m^{B_k}_{ĥ|_{B_k}} = 0` a.s.
(`zero_case_hat`) transfers to `m^{B_k}_{h|_{B_k}} = 0` a.s.; locality gives `m^U_h(B_k) = 0` a.s.; one null set for the
countably many `k`, and countable subadditivity gives `m^U_h(U) = 0`. -/
theorem altZero_of_hat (hd : 2 ≤ d) (m : Assignment d) (hm : ∀ U, Measurable (m U)) (hloc : IsLocal hd m)
    (h0 : ∀ᵐ p ∂(hatP d), m (univD d) (restrictTo (univD d).1 (hatField p)) = 0) : AltZero hd m := by
  intro U Ω _ P _ h hadm
  obtain ⟨s, hs, hsac, hcov⟩ := Adm.exists_countable_ratBall_cover hd hadm
  -- zero mass of each member of the cover
  have hk : ∀ k ∈ s, ∀ᵐ ω ∂P,
      m U (h ω) {x : U.1 | (x : Rd d) ∈ (ratBallD d k.1 k.2).1} = 0 := by
    intro k hks
    obtain ⟨hle, hac⟩ := hsac k hks
    set B : Domain d := ratBallD d k.1 k.2 with hB
    have hS : MeasurableSet {μ : Measure B.1 | μ univ = 0} :=
      Measure.measurable_coe MeasurableSet.univ (measurableSet_singleton 0)
    have hac' : P.map (fun ω => restrictOn hle (h ω)) ≪
        (hatP d).map (fun p => restrictTo B.1 (hatField p)) := by
      rw [Adm.map_restrictTo_hatField hd B.1]; exact hac
    have hB0 : ∀ᵐ ω ∂P, m B (restrictOn hle (h ω)) ∈ {μ : Measure B.1 | μ univ = 0} :=
      Adm.ae_assignment_mem_of_map_ac m B (hm B) ((measurable_restrictOn hle).comp hadm.1).aemeasurable
        ((measurable_restrictTo B.1).comp Adm.measurable_hatField).aemeasurable hac' hS
        (by
          filter_upwards [zero_case_hat hd m hloc h0 B] with p hp
          change m B (restrictTo B.1 (hatField p)) univ = 0
          rw [hp, Measure.coe_zero, Pi.zero_apply])
    filter_upwards [hloc U P h hadm B hle, hB0] with ω hω hω0
    have h1 := hω univ MeasurableSet.univ
    rw [show m B (restrictOn hle (h ω)) univ = 0 from hω0] at h1
    refine measure_mono_null (fun x hx => ?_) h1
    exact ⟨⟨x.1, hx⟩, mem_univ _, rfl⟩
  have hall : ∀ᵐ ω ∂P, ∀ k ∈ s, m U (h ω) {x : U.1 | (x : Rd d) ∈ (ratBallD d k.1 k.2).1} = 0 :=
    (ae_ball_iff hs).2 hk
  filter_upwards [hall] with ω hω
  have hsub : (univ : Set U.1) ⊆ ⋃ k ∈ s, {x : U.1 | (x : Rd d) ∈ (ratBallD d k.1 k.2).1} := by
    intro x _
    have hx : (x : Rd d) ∈ ⋃ k ∈ s, ((ratBallD d k.1 k.2).1 : Set (Rd d)) := by
      rw [hcov]; exact x.2
    obtain ⟨k, hks, hxk⟩ := mem_iUnion₂.1 hx
    exact mem_iUnion₂.2 ⟨k, hks, hxk⟩
  have hnull : m U (h ω) univ = 0 :=
    measure_mono_null hsub ((measure_biUnion_null_iff hs).2 hω)
  exact Measure.measure_univ_eq_zero.1 hnull

end LocalMeasureNonexistence.Final
