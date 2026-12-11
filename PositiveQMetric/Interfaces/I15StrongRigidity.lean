import PositiveQMetric.Interfaces.I15Inputs
import PositiveQMetric.Interfaces.I15Translation
import PositiveQMetric.S21.Uniqueness

/-!
# I15: uniqueness among every strong assignment (Theorem 13.46)

Assembly row I15 (`planning/ASSEMBLY.md`): Theorem 13.46, paper pp. 95–98, text
lines 5041–5143. For a canonical normalized strong rule `Ecan` and an arbitrary
strong rule `Dcomp`, the proof composes these landed results:
1. SV-14.21 (Corollary 13.9): `S14.canonical_le_strong`, through
   `s21_upperComparison_of_S14`, gives a finite deterministic comparison constant.
2. SV-21.4: `s21_optimal_upper_constant_strong` (inside
   `s21_competitor_eq_const_mul`) gives the attained positive optimal constant `C`.
3. SV-21.8, first paragraph: `s21_rational_pair_localization` covers every strict
   discrepancy (including `D = ∞`) by countably many rational-pair templates.
4. SV-21.5 (Lemma 13.44) at the macro radius `1`, from Lemma 2.9's labels and
   SV-21.3's good-time envelope (`i15UniformWitness_of_labels_envelope`; SV-21.4's
   witness recentred at `0` and the radius transfer by exact covariance are proved in
   `I15Translation.lean` and `I15Dilation.lean`). SV-21.18: each positive-probability
   template yields SV-21.18's suppression data
   (`i15_suppressionData`, from Lemma 13.44 and the counting inputs), which are
   contradictory (`s21_suppressionData_false`); so every template is null.
5. SV-21.19: `E = C D` on all pairs a.s., then `D = C⁻¹ E` on every probability
   space with a normalized field, on one event for every continuous Weyl
   perturbation (`s21_competitor_eq_const_mul`); Lemma 13.34 (interface I13) fixes
   the scalar to one for a normalized competitor (`s21_scalar_eq_one_of_normalized`).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.Interfaces

open Assembly

/-- SV-21.18's premises from Lemma 13.44 at the macro radius `R` and the counting
inputs at the same cap, failure level and radius: exactly the data
`S21SuppressionData`, at center `0` with the literal unit `s_R(0)`. -/
theorem i15_suppressionData (p : Parameters) (Ecan Dcomp : Rule p) {C AH pStar R : ℝ}
    (hp : 0 < pStar)
    (huni : ∀ c : ℝ, C / 2 ≤ c → c < C →
      ENNReal.ofReal pStar ≤ i15Law p
        {g | CappedWitness (i15Metric Dcomp g) (i15Metric Ecan g) 0 R c (i15Unit p R g) AH})
    (hcount : I15CountingInput p Ecan Dcomp C AH pStar R) :
    S21SuppressionData (i15Law p) (i15Metric Dcomp) (i15Metric Ecan) C := by
  obtain ⟨ι, β, menu, bins, event, bad, A, q, r, k, a, εMax, γ, v₀, cCount, CM, CB, Cmoment,
    Ecost, hεM, hγ, hv₀, hc, hCM, hCB, hCm, hdec, hmenu, hbins, hq, hA, htr, hbad, hpoint,
    hmom⟩ := hcount
  exact ⟨0, R, AH, pStar, i15Unit p R, ι, β, menu, bins, event, bad, A, q, r, k, a, εMax, γ,
    v₀, cCount, CM, CB, Cmoment, Ecost, hp, huni, hεM, hγ,
    hv₀, hc, hCM, hCB, hCm, hdec, hmenu, hbins, hq, hA, htr, hbad, hpoint, hmom⟩

/-- **Theorem 13.46 for one pair.** A strong competitor of a canonical strong rule
is a deterministic positive multiple of it: on all pairs under the pinned law,
and on every probability space carrying a normalized field, on one event for
every continuous Weyl perturbation. -/
theorem i15_pair (p : Parameters) (Ecan Dcomp : Rule p) (hCan : Canonical p Ecan)
    (hE : Strong p Ecan) (hD : Strong p Dcomp) (hcan : I15CanonicalInputs p Ecan)
    (hpair : I15PairInputs p Ecan Dcomp) :
    ∃ c : ℝ, 0 < c ∧
      (∀ᵐ g ∂i15Law p, ∀ x y, Dcomp g (x, y) = ENNReal.ofReal c * Ecan g (x, y)) ∧
      WeylEquivalent Dcomp Ecan c := by
  obtain ⟨⟨cE, U, K₁, K₂, hcE, hU, hK₁, hK₂, hQuant, hDense⟩, hrat⟩ := hcan
  obtain ⟨hwit, hcount⟩ := hpair
  have hupper := s21_upperComparison_of_S14 p Ecan Dcomp hCan hE hD cE hcE U K₁ K₂
    hU hK₁ hK₂ hQuant hDense
  exact s21_competitor_eq_const_mul p Ecan Dcomp hE.2.1 hD.2.1 hupper
    (fun C τ => s21RationalPairTemplate (i15Metric Dcomp) (i15Metric Ecan) C τ)
    (fun C hC _ _ => s21_rational_pair_localization (i15Law p) (fun g => Dcomp g)
      (i15Metric Ecan) hC hrat)
    (fun C hC hcomp hopt τ hτ => by
      obtain ⟨aH, AH, pStar, haH, hAH2, hp, hlabel, hspan⟩ := hwit C ⟨hC, hcomp, hopt⟩
      obtain ⟨aH', AH', pStar', haH', hAH2', hp', huni⟩ :=
        i15UniformWitness_of_labels_envelope p Ecan Dcomp hE hD ⟨hC, hcomp, hopt⟩ haH hAH2 hp
          hlabel hspan
      exact i15_suppressionData p Ecan Dcomp hp' huni
        (hcount C ⟨hC, hcomp, hopt⟩ τ hτ AH' pStar' (by linarith) hp'))

/-- **Interface I15 (Theorem 13.46).** Every strong assignment is a deterministic
positive multiple of the canonical normalized strong assignment, on one event for
every continuous Weyl perturbation, on every probability space carrying a
normalized field; a normalized competitor has scalar one. Inputs: interface I13
(Lemma 13.34, the unique median) and the named section inputs `I15SectionInputs`
(`I15Inputs.lean`). -/
theorem i15_holds (p : Parameters) (hI13 : ReferenceLawStatement p)
    (hin : I15SectionInputs p) : StrongRigidityStatement p := by
  intro Ecan hCan hE hNE Dcomp hD
  obtain ⟨hcan, hpairs⟩ := hin Ecan hCan hE hNE
  obtain ⟨c, hc, hbase, hweyl⟩ := i15_pair p Ecan Dcomp hCan hE hD hcan (hpairs Dcomp hD)
  refine ⟨⟨c, hc, hweyl⟩, fun hND => ?_⟩
  have hlaw := hI13 Ecan hCan hE.2.1 hE.2.2
  have h1 := s21_scalar_eq_one_of_normalized p Ecan Dcomp hlaw hNE hND hc hbase
  subst h1
  intro Ω _ P _ h hh
  exact hweyl P h hh

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.i15_suppressionData
#print axioms PositiveQMetric.Interfaces.i15_pair
#print axioms PositiveQMetric.Interfaces.i15_holds
