import LocalMeasureNonexistence.Final.Zero
import LocalMeasureNonexistence.Final.Infinite
import LocalMeasureNonexistence.Final.Exclusive

/-!
# FINAL: Theorem 1.2 from the headlines (packet P-LM-FINAL)

LM: `source/higher-dimensional-local-measure-nonexistence.pdf`, Theorem 1.2 (`.txt` l. 50–84) and its proof (§5.2,
l. 489–527). Plan `planning/PACKETS-LM.md`, card FINAL and §6 (final assembly); the composition is the body of the probe's
`theorem12_plan` (`planning/drafts/PLAN-LM/Probe.lean`), which is machine-checked there against
`type_of% @LocalMeasureNonexistence.theorem12`.

This module never imports the frozen anchor `Frozen/Theorem12.lean` or its provider (quarantine; at seal the provider imports
this module). The statement of `theorem12_main_of` is therefore the anchor's statement written out: its binders and
conclusion are a byte-for-byte copy of the anchor's (`hloc`, `hcov` as in DEFS's `IsLocal`, `IsCovariant`, which are literal
copies), preceded by the early-start hypothesis `hXINF`. Scratch `planning/drafts/P-LM-FINAL/Compose.lean` checks
`theorem12_main_of hXINF : type_of% @LocalMeasureNonexistence.theorem12`.

**Early start (rule D-6).** XINF (`Root/Infinite.lean`: `hat_inf_of_not_zero`) has not landed. Every declaration below that
needs it takes the hypothesis `hXINF` = exactly XINF's probe statement (probe l. 443–448). When XINF lands, the plug is
`theorem12_main := theorem12_main_of (fun {d} => Root.hat_inf_of_not_zero)` (same for the two node forms), rehearsed in
`planning/drafts/P-LM-FINAL/Compose.lean`. `_of` helpers close nothing.

Graph nodes (early-start forms):
* `LM:thm1.2#case-split` — `altZero_or_altInf_of`.
* `LM:thm1.2#corollary` — `allLocFin_imp_altZero_of` (headline step in `Final/Exclusive.lean`).
* `LM:thm1.2` — `theorem12_main_of`.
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

-- the named binders of `hXINF` copy XINF's probe statement verbatim (unused-variable lint off)
set_option linter.unusedVariables false in
/-- Early-start form of graph node `LM:thm1.2#case-split` (contract `lm.thm1.2#case-split`, v2 under GCR C8 /
AM-GCRLM1-01: split on `ĥ` in place of `X`; LM l. 490–527): (a) or (b) holds, the same alternative for every domain and
every admissible field. Case `m^{ℝ^d}_{ĥ} = 0` a.s.: ZERO's `altZero_of_hat` gives (a). Otherwise XINF (hypothesis `hXINF`)
gives `m^{ℝ^d}_{ĥ}(O) = ∞` a.s. for every nonempty open `O`, and INFU's `altInf_of_hat` gives (b). Hypothesis `hXINF` = the
probe statement of XINF's `hat_inf_of_not_zero`. -/
theorem altZero_or_altInf_of
    (hXINF : ∀ (hd : 2 ≤ d) (Q : ℝ) (hQ : 0 < Q) (hQd : Q < Real.sqrt (2 * d)) (m : Assignment d)
      (hm : ∀ U, Measurable (m U)) (hloc : IsLocal hd m) (hcov : IsCovariant hd Q m)
      (hpos : ¬ ∀ᵐ p ∂(hatP d), m (univD d) (restrictTo (univD d).1 (hatField p)) = 0),
      ∀ᵐ p ∂(hatP d), ∀ O : Set (univD d).1, IsOpen O → O.Nonempty →
        m (univD d) (restrictTo (univD d).1 (hatField p)) O = ∞)
    (hd : 2 ≤ d) (Q : ℝ) (hQ : 0 < Q) (hQd : Q < Real.sqrt (2 * d)) (m : Assignment d)
    (hm : ∀ U, Measurable (m U)) (hloc : IsLocal hd m) (hcov : IsCovariant hd Q m) :
    AltZero hd m ∨ AltInf hd m := by
  by_cases h0 : ∀ᵐ p ∂(hatP d), m (univD d) (restrictTo (univD d).1 (hatField p)) = 0
  · exact Or.inl (altZero_of_hat hd m hm hloc h0)
  · exact Or.inr (altInf_of_hat hd m hm hloc (hXINF hd Q hQ hQd m hm hloc hcov h0))

-- the named binders of `hXINF` copy XINF's probe statement verbatim (unused-variable lint off)
set_option linter.unusedVariables false in
/-- Early-start form of graph node `LM:thm1.2#corollary` (contract `lm.thm1.2#corollary` v1, edge `LM:def1.1` of
AM-GCRLM1-08; LM l. 84, convention C9): under the axioms, an assignment that is a.s. locally finite for every admissible
field on every domain is the zero alternative (a). The dichotomy `altZero_or_altInf_of` and `not_altInf_and_locFin`
(through `altZero_of_allLocFin_of_or`). Hypothesis `hXINF` = the probe statement of XINF's `hat_inf_of_not_zero`. -/
theorem allLocFin_imp_altZero_of
    (hXINF : ∀ (hd : 2 ≤ d) (Q : ℝ) (hQ : 0 < Q) (hQd : Q < Real.sqrt (2 * d)) (m : Assignment d)
      (hm : ∀ U, Measurable (m U)) (hloc : IsLocal hd m) (hcov : IsCovariant hd Q m)
      (hpos : ¬ ∀ᵐ p ∂(hatP d), m (univD d) (restrictTo (univD d).1 (hatField p)) = 0),
      ∀ᵐ p ∂(hatP d), ∀ O : Set (univD d).1, IsOpen O → O.Nonempty →
        m (univD d) (restrictTo (univD d).1 (hatField p)) O = ∞)
    (hd : 2 ≤ d) (Q : ℝ) (hQ : 0 < Q) (hQd : Q < Real.sqrt (2 * d)) (m : Assignment d)
    (hm : ∀ U, Measurable (m U)) (hloc : IsLocal hd m) (hcov : IsCovariant hd Q m) :
    AllLocFin hd m → AltZero hd m :=
  altZero_of_allLocFin_of_or hd m (altZero_or_altInf_of hXINF hd Q hQ hQd m hm hloc hcov)

-- the named binders of `hXINF` copy XINF's probe statement verbatim (unused-variable lint off)
set_option linter.unusedVariables false in
/-- Early-start form of FINAL's `theorem12_main` (graph root `LM:thm1.2`, contract `lm.LocalMeasureNonexistence.theorem12`
v1; LM Theorem 1.2, l. 50–84, proof l. 489–527): the frozen anchor's statement (binders and conclusion copied byte-for-byte
from `Frozen/Theorem12.lean`), from the hypothesis `hXINF` = the probe statement of XINF's `hat_inf_of_not_zero`
(quantified over `d`). The body is the probe's `theorem12_plan`: the case split (ZERO, XINF, INFU) gives (a) or (b);
`not_altZero_and_altInf` makes it `Xor` (`LM:thm1.2#exclusive`); `not_altInf_and_locFin` gives the corollary
(`LM:thm1.2#corollary`). -/
theorem theorem12_main_of
    (hXINF : ∀ {d : ℕ} (hd : 2 ≤ d) (Q : ℝ) (hQ : 0 < Q) (hQd : Q < Real.sqrt (2 * d)) (m : Assignment d)
      (hm : ∀ U, Measurable (m U)) (hloc : IsLocal hd m) (hcov : IsCovariant hd Q m)
      (hpos : ¬ ∀ᵐ p ∂(hatP d), m (univD d) (restrictTo (univD d).1 (hatField p)) = 0),
      ∀ᵐ p ∂(hatP d), ∀ O : Set (univD d).1, IsOpen O → O.Nonempty →
        m (univD d) (restrictTo (univD d).1 (hatField p)) O = ∞)
    (d : ℕ) (hd : 2 ≤ d) (Q : ℝ) (hQ : 0 < Q) (hQd : Q < Real.sqrt (2 * d))
    (m : (U : Domain d) → DistOn U.1 → Measure U.1)
    (hm : ∀ U : Domain d, Measurable (m U))
    (hloc : ∀ (U : Domain d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (h : Ω → DistOn U.1), IsAdmissible hd U.1 P h →
      ∀ (V : Domain d) (hVU : V.1 ≤ U.1), ∀ᵐ ω ∂P, ∀ A : Set V.1, MeasurableSet A →
        m U (h ω) ((fun x : V.1 => (⟨x.1, hVU x.2⟩ : U.1)) '' A) =
          m V (restrictOn hVU (h ω)) A)
    (hcov : ∀ (U : Domain d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (h : Ω → DistOn U.1), IsAdmissible hd U.1 P h →
      ∀ (Ũ : Domain d) (a : Rd d) (r : ℝ) (hr : 0 < r) (hf : ∀ x ∈ Ũ.1, r • x + a ∈ U.1),
      ∀ᵐ ω ∂P, ∀ A : Set Ũ.1, MeasurableSet A →
        m Ũ (restrictOn (V := Ũ.1) (U := preOpens r a U.1) hf (distAffine hr.ne' a (h ω)) +
            Distribution.ofFun Ũ.1 (fun _ => Q * Real.log r) volume ⊤) A =
          m U (h ω) ((fun x : Ũ.1 => (⟨r • x.1 + a, hf x.1 x.2⟩ : U.1)) '' A)) :
    Xor
      (∀ (U : Domain d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → DistOn U.1), IsAdmissible hd U.1 P h → ∀ᵐ ω ∂P, m U (h ω) = 0)
      (∀ (U : Domain d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → DistOn U.1), IsAdmissible hd U.1 P h →
          ∀ᵐ ω ∂P, ∀ O : Set U.1, IsOpen O → O.Nonempty → m U (h ω) O = ∞) ∧
    ((∀ (U : Domain d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → DistOn U.1), IsAdmissible hd U.1 P h →
          ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (m U (h ω))) →
      ∀ (U : Domain d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → DistOn U.1), IsAdmissible hd U.1 P h → ∀ᵐ ω ∂P, m U (h ω) = 0) := by
  have hdich : AltZero hd m ∨ AltInf hd m := by
    by_cases h0 : ∀ᵐ p ∂(hatP d), m (univD d) (restrictTo (univD d).1 (hatField p)) = 0
    · exact Or.inl (altZero_of_hat hd m hm hloc h0)
    · exact Or.inr (altInf_of_hat hd m hm hloc (hXINF hd Q hQ hQd m hm hloc hcov h0))
  refine ⟨?_, ?_⟩
  · rcases hdich with h | h
    · exact Or.inl ⟨h, fun h' => not_altZero_and_altInf hd m ⟨h, h'⟩⟩
    · exact Or.inr ⟨h, fun h' => not_altZero_and_altInf hd m ⟨h', h⟩⟩
  · intro hfin
    rcases hdich with h | h
    · exact h
    · exact absurd ⟨h, hfin⟩ (not_altInf_and_locFin hd m)

end LocalMeasureNonexistence.Final
