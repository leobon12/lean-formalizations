import PositiveQMetric.Prelim.E24StrongLabels
import PositiveQMetric.Interfaces.I15S21Xfer

/-!
# E-24 round 5: IF-15's input R3 in IF-15's exact form

IF-15 (`Interfaces/I15S21.lean`, `I15S21Sublevel`/`I15S21SublevelD3` and their weaker levels) asks,
for a canonical strong `Ecan`, a strong competitor `Dcomp` and the optimal constant `C`
(`I15OptimalConstant`), the conjunct

`E24DenseLabelConcentrationInput (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
  (fun g => (Ecan g).toExtMetric) (s21Unit p) C aH AH pStar`

for the existential's `aH, AH, pStar`. `e24_i15_R3` gives it for all small `aH` and `pStar` and
every `AH`. The only input is the canonical rule's bounded metric balls
(`I13CanonicalBoundedBallsInput`), which the plan-of-record transfer bundle `XferS11InputsA`
supplies (`e24_i15_R3_xferA`). The optimal-constant hypothesis is used only through its
comparison `Ecan ≤ C · Dcomp`. Normalization and the positive-probability template are not used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory

namespace PositiveQMetric

open Assembly Interfaces

/-- §21's unit is §13's raw unit at the power profile. -/
theorem e24_s21Unit_eq (p : Parameters) : s21Unit p = i11RawUnit p (e24PowerProfile p) := rfl

/-- **IF-15's R3**, from bounded balls of canonical rules. For a canonical strong `Ecan`, a strong
competitor `Dcomp` and an optimal constant `C`, there are `aH₀, p₀ > 0` such that the dense label
concentration of the pair (competitor, canonical) in `s21Unit` at comparison constant `C` holds for
every `aH ∈ (0, aH₀]`, every `pStar ≤ p₀` and every cap `AH`. -/
theorem e24_i15_R3 (p : Parameters) (hBB : I13CanonicalBoundedBallsInput p) {Ecan Dcomp : Rule p}
    (hCan : Canonical p Ecan) (hE : Strong p Ecan) (hD : Strong p Dcomp) {C : ℝ}
    (hopt : I15OptimalConstant p Ecan Dcomp C) :
    ∃ aH₀ pS₀ : ℝ, 0 < aH₀ ∧ 0 < pS₀ ∧ ∀ aH pStar AH : ℝ, 0 < aH → aH ≤ aH₀ → pStar ≤ pS₀ →
      E24DenseLabelConcentrationInput (HigherDimLQGMetric.normLGFLaw p.d)
        (fun g => (Dcomp g).toExtMetric) (fun g => (Ecan g).toExtMetric) (s21Unit p) C aH AH
        pStar := by
  obtain ⟨aH₀, pS₀, h1, h2, h⟩ :=
    e24_denseLabels_strongPair p hD hE (hBB Ecan hCan) (C := C) hopt.2.1
  exact ⟨aH₀, pS₀, h1, h2, fun aH pStar AH ha hle hp => h aH pStar C AH ha hle hp⟩

/-- **IF-15's R3 on the plan of record**: from the transfer bundle `XferS11InputsA` (which
`sv01_21_theorem_1_2_open5A` builds from the fields `convBernstein` and `prop112`). -/
theorem e24_i15_R3_xferA (p : Parameters) (xfer : XferS11InputsA p) {Ecan Dcomp : Rule p}
    (hCan : Canonical p Ecan) (hE : Strong p Ecan) (hD : Strong p Dcomp) {C : ℝ}
    (hopt : I15OptimalConstant p Ecan Dcomp C) :
    ∃ aH₀ pS₀ : ℝ, 0 < aH₀ ∧ 0 < pS₀ ∧ ∀ aH pStar AH : ℝ, 0 < aH → aH ≤ aH₀ → pStar ≤ pS₀ →
      E24DenseLabelConcentrationInput (HigherDimLQGMetric.normLGFLaw p.d)
        (fun g => (Dcomp g).toExtMetric) (fun g => (Ecan g).toExtMetric) (s21Unit p) C aH AH
        pStar :=
  e24_i15_R3 p (I13CanonicalBoundedBallsInput_holdsA xfer) hCan hE hD hopt

/-- The same from the earlier bundle `XferS11Inputs`. -/
theorem e24_i15_R3_xfer (p : Parameters) (xfer : XferS11Inputs p) {Ecan Dcomp : Rule p}
    (hCan : Canonical p Ecan) (hE : Strong p Ecan) (hD : Strong p Dcomp) {C : ℝ}
    (hopt : I15OptimalConstant p Ecan Dcomp C) :
    ∃ aH₀ pS₀ : ℝ, 0 < aH₀ ∧ 0 < pS₀ ∧ ∀ aH pStar AH : ℝ, 0 < aH → aH ≤ aH₀ → pStar ≤ pS₀ →
      E24DenseLabelConcentrationInput (HigherDimLQGMetric.normLGFLaw p.d)
        (fun g => (Dcomp g).toExtMetric) (fun g => (Ecan g).toExtMetric) (s21Unit p) C aH AH
        pStar :=
  e24_i15_R3 p (I13CanonicalBoundedBallsInput_holds xfer) hCan hE hD hopt

/-- **R3 at every place IF-15's per-template data asks for it** (the quantifier prefix of
`I15S21SublevelD3Inputs`, `I15S21SublevelInputs`, `I15S21Inputs`), with the first conjuncts of the
existential (`0 < aH`, `2 aH ≤ AH`, `0 < pStar`) satisfiable together with it: any `AH ≥ 2 aH`
and any `pStar ∈ (0, p₀]` work. -/
theorem e24_i15_R3_all (p : Parameters) (xfer : XferS11InputsA p) :
    ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → Normalized Ecan →
      ∀ Dcomp : Rule p, Strong p Dcomp → ∀ C : ℝ, I15OptimalConstant p Ecan Dcomp C →
        ∀ τ, 0 < HigherDimLQGMetric.normLGFLaw p.d (i15S21Template p Ecan Dcomp C τ) →
          ∃ aH₀ pS₀ : ℝ, 0 < aH₀ ∧ 0 < pS₀ ∧ ∀ aH pStar AH : ℝ, 0 < aH → aH ≤ aH₀ →
            pStar ≤ pS₀ →
            E24DenseLabelConcentrationInput (HigherDimLQGMetric.normLGFLaw p.d)
              (fun g => (Dcomp g).toExtMetric) (fun g => (Ecan g).toExtMetric) (s21Unit p) C aH
              AH pStar :=
  fun _ hCan hE _ _ hD _ hopt _ _ => e24_i15_R3_xferA p xfer hCan hE hD hopt

end PositiveQMetric
