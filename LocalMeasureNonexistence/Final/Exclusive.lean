import LocalMeasureNonexistence.Adm.Basic

/-!
# FINAL: exclusivity of (a) and (b), and the corollary (packet P-LM-FINAL)

LM: `source/higher-dimensional-local-measure-nonexistence.pdf`, Theorem 1.2 (`.txt` l. 75–76: "exactly one of the following
alternatives holds"; l. 84: "In particular, there is no nonzero, locally finite assignment satisfying these axioms"). Plan
`planning/PACKETS-LM.md`, card FINAL; both headlines are copied byte-for-byte from the normative probe
`planning/drafts/PLAN-LM/Probe.lean` (l. 464–465, l. 468–469).

Route GCR B1 (companions AM-GCRLM1-07/08 of `planning/graph/GCR-LM-1.md`): the witness is the reference field `ĥ` on `hatP`
over the nonempty domain `ℝ^d` (`univD d`), admissible by ADM's `isAdmissible_hat`; the stationary field `X` is not used.

Graph nodes:
* `LM:thm1.2#exclusive` — the headline `not_altZero_and_altInf` (its contract is exactly the headline).
* `LM:thm1.2#corollary` — the headline `not_altInf_and_locFin` excludes (b); the node's contract ("a.s. locally finite for
  every admissible field ⇒ (a)") is `altZero_of_allLocFin_of_or` here from the dichotomy, and unconditionally in
  `Final/Main.lean` once the case split (`LM:thm1.2#case-split`) is available.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal
open HigherDimLQGMetric
open HigherDimLFPP (Rd)

namespace LocalMeasureNonexistence.Final

variable {d : ℕ}

/-- `hatP d` is a probability measure (local copy of PALM's `isProbabilityMeasure_hatP`; PALM is not a predecessor). -/
private theorem exclusive_isProbabilityMeasure_hatP (hd : 2 ≤ d) : IsProbabilityMeasure (hatP d) := by
  have := (normLGFLaw_spec d hd).1
  rw [hatP]
  infer_instance

/-- The point `0` of the whole-space domain `ℝ^d` (so `ℝ^d` is a nonempty domain, `LM:s4-domains`). -/
private def exclusive_zeroPt (d : ℕ) : (univD d).1 := ⟨0, trivial⟩

/-- FINAL (`LM:thm1.2#exclusive`): (a) and (b) exclude each other (witness `ĥ` on `ℝ^d`).

Closes `LM:thm1.2#exclusive` (contract `lm.thm1.2#exclusive`, v2 under AM-GCRLM1-07: witness `ĥ` in place of `X`; LM
l. 75–76): `ĥ|_{ℝ^d}` is admissible on `ℝ^d` (`Adm.isAdmissible_hat`); (a) gives `m^{ℝ^d}_{ĥ} = 0` a.s. and (b) gives
`m^{ℝ^d}_{ĥ}(ℝ^d) = ∞` a.s., and two almost sure events of a probability measure meet. -/
theorem not_altZero_and_altInf (hd : 2 ≤ d) (m : Assignment d) : ¬ (AltZero hd m ∧ AltInf hd m) := by
  rintro ⟨h0, hinf⟩
  have := exclusive_isProbabilityMeasure_hatP hd
  have hA := Adm.isAdmissible_hat hd (univD d)
  obtain ⟨p, hp0, hpinf⟩ := ((h0 (univD d) (hatP d) _ hA).and (hinf (univD d) (hatP d) _ hA)).exists
  have h := hpinf univ isOpen_univ ⟨exclusive_zeroPt d, mem_univ _⟩
  rw [hp0, Measure.coe_zero, Pi.zero_apply] at h
  exact ENNReal.zero_ne_top h

/-- FINAL (`LM:thm1.2#corollary`): (b) is incompatible with a.s. local finiteness.

Step of `LM:thm1.2#corollary` (contract `lm.thm1.2#corollary`, edge `LM:def1.1` of AM-GCRLM1-08; LM l. 84 "it remains to
exclude (b)"): on the admissible `ĥ|_{ℝ^d}`, a.s. `m^{ℝ^d}_{ĥ}` is locally finite, so the point `0` has an open neighbourhood
`O` of finite mass (Mathlib `Measure.exists_isOpen_measure_lt_top`), while (b) gives `m^{ℝ^d}_{ĥ}(O) = ∞`. -/
theorem not_altInf_and_locFin (hd : 2 ≤ d) (m : Assignment d) : ¬ (AltInf hd m ∧ AllLocFin hd m) := by
  rintro ⟨hinf, hfin⟩
  have := exclusive_isProbabilityMeasure_hatP hd
  have hA := Adm.isAdmissible_hat hd (univD d)
  obtain ⟨p, hpinf, hpfin⟩ := ((hinf (univD d) (hatP d) _ hA).and (hfin (univD d) (hatP d) _ hA)).exists
  obtain ⟨O, hxO, hO, hOlt⟩ := Measure.exists_isOpen_measure_lt_top
    (m (univD d) (restrictTo (univD d).1 (hatField p))) (exclusive_zeroPt d)
  exact hOlt.ne (hpinf O hO ⟨_, hxO⟩)

/-- Node contract of `LM:thm1.2#corollary` (contract `lm.thm1.2#corollary` v1; LM l. 84, convention C9) from the dichotomy:
if (a) or (b) holds (`LM:thm1.2#case-split`) and the assignment is a.s. locally finite for every admissible field on every
domain, then (a) holds (`not_altInf_and_locFin` excludes (b)). -/
theorem altZero_of_allLocFin_of_or (hd : 2 ≤ d) (m : Assignment d) (hdich : AltZero hd m ∨ AltInf hd m)
    (hfin : AllLocFin hd m) : AltZero hd m :=
  hdich.resolve_right fun h => not_altInf_and_locFin hd m ⟨h, hfin⟩

end LocalMeasureNonexistence.Final
