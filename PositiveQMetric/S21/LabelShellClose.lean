import PositiveQMetric.S21.LabelShell
import PositiveQMetric.S19.S19U3
import PositiveQMetric.S19.S19SV132
import PositiveQMetric.S19.S19SV133

/-!
# T4-ShellClose: the label certificate's thin-shell clause, unconditionally

Assembly of T4-ShellProb (`t21r5_labelShellProb_holds`, `t21r5_labelShellProb_uniform`,
`S21/LabelShell.lean`) with the three §19 inputs of Lemma 13.36, all now proved for a canonical strong
rule:

* U3, local reconstruction: `s19_u3_holds` (`S19/S19U3.lean`);
* SV-13.2, (13.1) on the patch templates: `s19_sv132_holds` (`S19/S19SV132.lean`);
* SV-13.3, the deterministic-point moment: `s19_sv133_holds` (`S19/S19SV133.lean`), packaged with the
  other two by `s19sv133_t4ShellInputsAt`.

The named hypothesis `T4ShellLemma1336Inputs p Ecan r₀` of T4-ShellProb is discharged for every
`0 ≤ r₀ < 15/4` with the explicit admissible family `t4spR r₀` (`t4sp_lemma1336Inputs_of_explicit`),
at the configuration `(0, 1)`.

Main results:
* `t4sc_inputsAt_holds`: `T4ShellInputsAt` at `(0, 1)` for every admissible family;
* `t4sc_lemma1336Inputs_holds`: `T4ShellLemma1336Inputs p Ecan r₀` for `0 ≤ r₀ < 15/4`;
* `t21r5_labelShellProb_unconditional`: `T21R5LabelShellProb p Ecan Dcomp C r₀`, no named hypothesis;
* `t21r5_labelShellProb_uniform_unconditional`: the uniform form (any prescribed `cR > 0`);
* `t21r5_labelShellProb_design_unconditional`: the design instance `r₀ = 3`.
-/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open Assembly HigherDimLQGMetric

/-- **Lemma 13.36's inputs at the configuration `(0, 1)`, for every admissible shell family**, for a
canonical strong rule: U3 (`s19_u3_holds`), SV-13.2 (`s19_sv132_holds` at `z = 0`, `ρ = 1`) and SV-13.3
(inside `s19sv133_t4ShellInputsAt`). -/
theorem t4sc_inputsAt_holds (p : Parameters) (Ecan : Rule p) (hcan : Canonical p Ecan)
    (hE : Strong p Ecan) (r : ℕ → ℝ) {a : ℝ} (n₀ : ℕ) (hr0 : 0 < r 0) (hmono : Monotone r)
    (hgap : ∀ j, a * (1 / 2 : ℝ) ^ j ≤ r (j + 1) - r j) (hn₀ : 16 * (1 / 2 : ℝ) ^ n₀ ≤ a) :
    T4ShellInputsAt p Ecan r n₀ hr0 hmono hgap hn₀ 0 one_pos :=
  s19sv133_t4ShellInputsAt p hcan hE r n₀ hr0 hmono hgap hn₀ (s19_u3_holds hE)
    (s19_sv132_holds p Ecan hcan hE r n₀ hr0 hmono hgap hn₀ 0 one_pos)

/-- **T4-ShellProb's named hypothesis holds** for a canonical strong rule and every `0 ≤ r₀ < 15/4`
(explicit family `t4spR r₀`, inputs from `t4sc_inputsAt_holds`). -/
theorem t4sc_lemma1336Inputs_holds (p : Parameters) (Ecan : Rule p) (hcan : Canonical p Ecan)
    (hE : Strong p Ecan) {r₀ : ℝ} (h0 : 0 ≤ r₀) (h : r₀ < 15 / 4) :
    T4ShellLemma1336Inputs p Ecan r₀ :=
  t4sp_lemma1336Inputs_of_explicit p Ecan h0 h
    (t4sc_inputsAt_holds p Ecan hcan hE (t4spR r₀) (t4spN r₀) (t4spR_pos h0 h) (t4spR_mono h)
      (t4spR_gap r₀) (t4spN_spec h))

/-- **T4-ShellClose: the label certificate's thin-shell clause (b) holds with high probability,
unconditionally.** For a canonical strong rule `Ecan`, a strong competitor `Dcomp` with almost surely
`Ecan ≤ C · Dcomp`, and every `0 ≤ r₀ < 15/4`: `T21R5LabelShellProb p Ecan Dcomp C r₀`.
(`t21r5_labelShellProb_holds` with `T4ShellLemma1336Inputs` discharged by `t4sc_lemma1336Inputs_holds`.) -/
theorem t21r5_labelShellProb_unconditional (p : Parameters) (Ecan Dcomp : Rule p)
    (hcan : Canonical p Ecan) (hE : Strong p Ecan) (hD : Strong p Dcomp) {C : ℝ}
    (hEC : ∀ᵐ g ∂(normLGFLaw p.d), ∀ x y : Space p.d,
      (Ecan g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp g).toExtMetric (x, y))
    {r₀ : ℝ} (h0 : 0 ≤ r₀) (h : r₀ < 15 / 4) :
    T21R5LabelShellProb p Ecan Dcomp C r₀ :=
  t21r5_labelShellProb_holds p Ecan Dcomp hE hD hEC (t4sc_lemma1336Inputs_holds p Ecan hcan hE h0 h)

/-- **The uniform form, unconditionally** (`t21r5_labelShellProb_uniform` without `hin`): for every
prescribed shortcut ratio `cR > 0`, an arm charge `εA > 0` and strictly increasing relative radii `Rsh`
in `(r₀, 15/4)` are fixed before the failure probability `pb`; only the quantile `Hr` depends on `pb`. -/
theorem t21r5_labelShellProb_uniform_unconditional (p : Parameters) (Ecan Dcomp : Rule p)
    (hcan : Canonical p Ecan) (hE : Strong p Ecan) (hD : Strong p Dcomp) {C : ℝ}
    (hEC : ∀ᵐ g ∂(normLGFLaw p.d), ∀ x y : Space p.d,
      (Ecan g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp g).toExtMetric (x, y))
    {r₀ : ℝ} (h0 : 0 ≤ r₀) (h : r₀ < 15 / 4) {cR : ℝ} (hcR : 0 < cR) :
    ∃ (εA : ℝ) (Rsh : ℕ → ℝ), 0 < εA ∧ StrictMono Rsh ∧ (∀ k, r₀ < Rsh k ∧ Rsh k < 15 / 4) ∧
      ∀ pb : ℝ, 0 < pb → ∃ Hr : ℝ, ∀ (z : Space p.d) (j : ℤ),
        normLGFLaw p.d {g | ¬ S21BShellContract (Dcomp g).toExtMetric (Ecan g).toExtMetric z
          (fun k => (64 : ℝ) ^ j * Rsh k) εA (s21Unit p ((64 : ℝ) ^ j) z g) (εA / (cR + εA)) Hr} ≤
          ENNReal.ofReal pb :=
  t21r5_labelShellProb_uniform p Ecan Dcomp hE hD hEC
    (t4sc_lemma1336Inputs_holds p Ecan hcan hE h0 h) hcR

/-- **The design instance `r₀ = 3`, unconditionally** (`t21r5_labelShellProb_design` with its input
discharged). -/
theorem t21r5_labelShellProb_design_unconditional (p : Parameters) (Ecan Dcomp : Rule p)
    (hcan : Canonical p Ecan) (hE : Strong p Ecan) (hD : Strong p Dcomp) {C : ℝ}
    (hEC : ∀ᵐ g ∂(normLGFLaw p.d), ∀ x y : Space p.d,
      (Ecan g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp g).toExtMetric (x, y)) :
    T21R5LabelShellProb p Ecan Dcomp C 3 :=
  t21r5_labelShellProb_unconditional p Ecan Dcomp hcan hE hD hEC (by norm_num) (by norm_num)

end PositiveQMetric

#print axioms PositiveQMetric.t4sc_inputsAt_holds
#print axioms PositiveQMetric.t4sc_lemma1336Inputs_holds
#print axioms PositiveQMetric.t21r5_labelShellProb_unconditional
#print axioms PositiveQMetric.t21r5_labelShellProb_uniform_unconditional
#print axioms PositiveQMetric.t21r5_labelShellProb_design_unconditional
