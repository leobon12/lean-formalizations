import PositiveQMetric.S21.T21R5R4FProbesB
import PositiveQMetric.S21.T21R5R4Meas
import PositiveQMetric.S20.S20SpanCapR
import PositiveQMetric.S20.S20L1339A
import PositiveQMetric.S20.S20L1339B

/-!
# F3-Tail (1/6): field 3's remaining inputs `T21R5F3Remaining`

Field 3's tail provider (`t21r5r4f_tailFieldBands_of_inputs`, `S21/F3Tail.lean`) discharges
`Interfaces.T21R5TailFieldBandsR4F` from proved theorems and from the two statements collected
in `T21R5F3Remaining`, which are not proved anywhere in the project:

1. **`l1339`**: Lemma 13.39 in local form, `S20NormalizedLocalDetourTemplateInput p` (S20-Block's
   form; route A gives it from `S20L1339ACore p`, `s20NormalizedLocalDetourTemplateInput_of_core`;
   route B is equivalent to it, `t20b_fiberDetourTemplateInput_iff`).
2. **`familyLocal`** (R7-F3Final's §20 export gaps I1 + I2, `S20Prop1342LocalExport`): given
   Lemma 13.39, Proposition 13.42 at labels (the conclusion of
   `s20_prop1342_atLabels_template_spanCapR`) with two more exports — (I1) a positive lower bound
   of every profile of the family on the plateau `{17/10 ≤ ‖·‖_∞ ≤ 23/10}`, and (I2) at every label
   `(z, r)` the construction event is a.e. equal to an event of the field on the label's wide
   domain `t21r5w2VB p.d 5 z r` modulo constants. I1 and I2 are one field because both constrain
   the same existentially chosen family and events (a separate I2 about "the family of I1" cannot
   be stated).

This file also defines the provider's step data `f3tData` (member `κ`'s profiles on the collar-gap
zone, the rules' endpoint problem, the grid colouring with `m = 31`, an exceptional set `N`) and the
insertion clause for it in three nested forms — `F3TailInsertionInput` (all of
`T21R5cSubsetRest'`), `F3TailInsertionCore` (its gain and fresh-contact conjuncts) and
`F3TailFreshInput` (the fresh contacts alone) — which are proved in `F3TailInsertion`,
`F3TailGain` and `F3TailFresh`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S19 LQGMetric.MetricGeometry

/-! ### The step data -/

open Classical in
/-- The step profile of label `i` at the member-indexed bin `b = ((n, j), κ)`: member `κ`'s profile
moved to `(i, j)` on the collar-gap zone, `0` off it (the field inputs' `f`-tie). -/
def f3tF (p : Parameters) {nF : ℕ} (Fam : Fin nF → T21R5ProfileShape p.d) (γ₁ γ₂ : ℝ)
    (b : (ℕ × ℤ) × Fin nF) (i : Space p.d) : Space p.d → ℝ :=
  if i ∈ t21r5r4Zone p γ₁ γ₂ b.1 then (Fam b.2).atLabel i b.1.2 else fun _ => 0

theorem f3tF_continuous (p : Parameters) {nF : ℕ} (Fam : Fin nF → T21R5ProfileShape p.d)
    (γ₁ γ₂ : ℝ) (b : (ℕ × ℤ) × Fin nF) (i : Space p.d) : Continuous (f3tF p Fam γ₁ γ₂ b i) := by
  unfold f3tF
  split_ifs
  · exact (Fam b.2).cont.comp (by fun_prop)
  · exact continuous_const

/-- The counting shift `f_Z = Σ_{i∈Z} f_i` as a continuous function. -/
def f3tFz (p : Parameters) {nF : ℕ} (Fam : Fin nF → T21R5ProfileShape p.d) (γ₁ γ₂ : ℝ)
    (b : (ℕ × ℤ) × Fin nF) (Z : Finset (Space p.d)) : C(Space p.d, ℝ) :=
  ⟨fun x => ∑ i ∈ Z, f3tF p Fam γ₁ γ₂ b i x,
    continuous_finsetSum _ fun i _ => f3tF_continuous p Fam γ₁ γ₂ b i⟩

open Classical in
/-- **The provider's step data at `(ε, e, b)`** with exceptional set `N`: the rules' endpoint
problem (competitor `Dcomp`, canonical `Ecan`, capped constraint, the menu endpoint sets of `e` at
accuracy `ε^bexp/16`, macro unit `s21Unit p 1 0`, error `ε^bexp`), member `b.2`'s profiles on the
collar-gap zone with the working balls `{‖·−i‖_∞ < 4·64^{b.1.2}}` as regions, the sphere units
capped at `2qS`, and the grid colouring with `m = 31`. -/
def f3tData (p : Parameters) (Ecan Dcomp : Rule p) {nF : ℕ} (Fam : Fin nF → T21R5ProfileShape p.d)
    (γ₁ γ₂ gain bexp : ℝ) (V₁ V₂ U₁ U₂ : Set (Space p.d)) (ε : ℝ)
    (e : (Fin p.d → ℚ) × (Fin p.d → ℚ)) (b : (ℕ × ℤ) × Fin nF) (N : Set (DistRd p.d)) :
    T21R5cFieldData p.d where
  Dm G := (Dcomp G).toExtMetric
  Em G := (Ecan G).toExtMetric
  Dz Z G := (Dcomp (addFun G (-(f3tFz p Fam γ₁ γ₂ b Z)))).toExtMetric
  K := cappedConstraint (0 : Space p.d) 1
  K₁f G := s21EndpointSet (Ecan G).toExtMetric V₁ U₁ (HigherDimLFPP.ratPt e.1)
    (ε ^ bexp / 16 * s21Unit p 1 0 G)
  K₂f G := s21EndpointSet (Ecan G).toExtMetric V₂ U₂ (HigherDimLFPP.ratPt e.2)
    (ε ^ bexp / 16 * s21Unit p 1 0 G)
  Sf G := s21Unit p 1 0 G
  sf j G := min (s21Unit p ((64 : ℝ) ^ b.1.2) j G) (2 * (2 : ℝ)⁻¹ ^ b.1.1 * s21Unit p 1 0 G)
  ξ := p.ξ.1
  gain := gain
  δ := ε ^ bexp
  f := f3tF p Fam γ₁ γ₂ b
  R i := if i ∈ t21r5r4Zone p γ₁ γ₂ b.1 then
    {y | cubicalRadius (y - i) < 4 * (64 : ℝ) ^ b.1.2} else ∅
  Fz := f3tFz p Fam γ₁ γ₂ b
  col := t21r5cGridCol p.d 31 ((64 : ℝ) ^ b.1.2 / 4)
  N := N

/-! ### Field 3's remaining inputs -/

/-- **I1 + I2: Proposition 13.42 at labels with the plateau bound and the annular construction
event** (R7-F3Final §5). Given Lemma 13.39 in local form, for field 3's pair and every ratio chain
`τ-ratio < c₀ < c_A < c₁` and level `pr < 1`: there is a gain `> 0` such that for every prescribed
inactive budget `ε > 0` a finite family of pure profiles on `s20chO` with a common threshold
`b > 0` and

* (I1) a common positive lower bound `cpl` of its profiles on the plateau
  `{17/10 ≤ ‖·‖_∞ ≤ 23/10}` (`s20chKpl`; true for §20's construction, whose final weights stay
  below the baseline weight `w₀ = 1/2` there), and
* (I2) at every label `(z, r)` an event `Ev` of probability `> pr` that is a.e. equal to an event
  of the field on the wide label domain `t21r5w2VB p.d 5 z r` modulo constants (the paper's
  "construction event", 4953–4954, determined by the annulus; T3c-CertDensity Finding 2),

on which some member works at the label (`T21R5S20Works`, verbatim the per-profile conclusion of
`s20_prop1342_atLabels`). Without (I1) and (I2) this is
`s20_prop1342_atLabels_template_spanCapR`. -/
def S20Prop1342LocalExport (p : Parameters) : Prop :=
  S20NormalizedLocalDetourTemplateInput p →
  ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → Normalized Ecan →
  ∀ Dcomp : Rule p, Strong p Dcomp → ∀ C : ℝ, I15OptimalConstant p Ecan Dcomp C →
  ∀ τ, 0 < normLGFLaw p.d (i15S21Template p Ecan Dcomp C τ) →
  ∀ c₀ cA c₁ : ℝ, ((τ.2.2.1 : ℚ) : ℝ) < c₀ → 0 < cA → c₀ < cA → cA < c₁ →
  ∀ pr : ℝ≥0∞, pr < 1 →
    ∃ gain : ℝ, 0 < gain ∧ ∀ ε : ℝ, 0 < ε →
      ∃ (profiles : Finset (S20.PureProfile (s20chO p.d))) (b cpl : ℝ), 0 < b ∧ 0 < cpl ∧
        (∀ f ∈ profiles, ∀ y : Space p.d, 17 / 10 ≤ cubicalRadius y →
          cubicalRadius y ≤ 23 / 10 → cpl ≤ f.1 y) ∧
        ∀ (z : Space p.d) (r : ℝ) (hr : 0 < r), ∃ Ev : Set (Distribution p.d),
          (∃ E : Set (Distribution p.d),
            MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
              (t21r5w2VB p.d 5 z r : Set (Space p.d))] E ∧ Ev =ᵐ[normLGFLaw p.d] E) ∧
          pr < normLGFLaw p.d Ev ∧
          ∀ g ∈ Ev, ∃ f ∈ profiles, T21R5S20Works p Ecan Dcomp f gain c₁ b ε g z r hr

/-- The bins' exponent `B₀ = 2ξQ + ξ(2d+6)` of the field inputs. -/
def f3tB₀ (p : Parameters) : ℝ := 2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6)

/-- The bins' threshold exponent `θ₀` of the field inputs. -/
def f3tθ₀ (C κ lam : ℝ) : ℝ := Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2

open Classical in
/-- **The insertion clause at one field `g`** (the conclusion of the field inputs' insertion
clause for the provider's step data, read at `g`): for all bin data `V` of the member-indexed bin
`b`, every subset `V'` of labels certified for the bin's member and every nonempty monochromatic
`I ⊆ V'`, the lower-count inputs `T21R5cSubsetRest'` hold for `f3tData` (its exceptional set is not
read by them). -/
def f3tInsAt (p : Parameters) (Ecan Dcomp : Rule p) (C β₁ β₁' β₂ β₂' γ₁ γ₂ a₁ b₁ a₂ b₂ : ℝ)
    {nF : ℕ} (Fam : Fin nF → T21R5ProfileShape p.d)
    (gain εA cR Hr c₁ b₀ ε₀ AH ℓ₀ ρm r₁ r₂ ε : ℝ) (Rsh : ℕ → ℝ)
    (Work : Distribution p.d → Space p.d → ℤ → Prop) (Jf : ℝ → Set ℤ)
    (e : (Fin p.d → ℚ) × (Fin p.d → ℚ)) (b : (ℕ × ℤ) × Fin nF) (g : Distribution p.d) : Prop :=
  ∀ V V' : Finset (Space p.d), V ⊆ s21BinUniverse p.d b.1 → V' ⊆ V →
    T21R5SaBinDataM p (Dcomp g).toExtMetric (Ecan g).toExtMetric g (Work g) C
      (ε ^ (f3tB₀ p + 1) / 16) (ε ^ (f3tB₀ p + 1)) ℓ₀ AH ρm r₁ r₂ (Jf ε)
      (t2attBand p.d β₁ β₁') (t2attBand p.d β₂ β₂') (t2attBand p.d a₁ b₁) (t2attBand p.d a₂ b₂)
      e b.1 V →
    (∀ j ∈ V', T21R5MemberCert p (Fam b.2) (Dcomp g).toExtMetric (Ecan g).toExtMetric g
      gain c₁ b₀ ε₀ j b.1.2) →
    ∀ I ⊆ V', I.Nonempty → (∃ c, ∀ x ∈ I, t21r5cGridCol p.d 31 ((64 : ℝ) ^ b.1.2 / 4) x = c) →
      T21R5cSubsetRest' (f3tData p Ecan Dcomp Fam γ₁ γ₂ gain (f3tB₀ p + 1)
          (t2attBand p.d β₁ β₁') (t2attBand p.d β₂ β₂') (t2attBand p.d a₁ b₁)
          (t2attBand p.d a₂ b₂) ε e b ∅)
        ((2 : ℝ)⁻¹ ^ b.1.1) cR εA (εA / (cR + εA)) Hr ε₀ c₁ b₀
        (fun _ k => (64 : ℝ) ^ b.1.2 * Rsh k) g I

/-- **SV-21.10–.13 for the provider's step data** (the insertion clause of
`T21R5cFieldInputsR4F`): for field 3's pair, the band collars, the certificate constants, a
family with common outer radius, any `Work` whose labels carry `T21R5LabelCertF`, any call
`γ₁ < r₁ < r₂ < γ₂`, any scale `ε` below `1/64` and the zone margins, and any member-indexed bin of
`s21Bins` at `ε`: almost surely `f3tInsAt` holds — for all bin data `V` with a subset `V'` of
labels certified for the bin's member and every nonempty monochromatic `I ⊆ V'`, the lower-count
inputs `T21R5cSubsetRest'`: continuity and closed endpoint sets, finite distance, the gain
`gain·|I|·q·S` (SV-21.10), positivity, the labels' thin-shell contracts at `sf` (R3c) and the fresh
contacts of inactive labels (SV-21.11). -/
def F3TailInsertionInput (p : Parameters) : Prop :=
  ∀ (Ecan Dcomp : Rule p), Canonical p Ecan → Strong p Ecan → Normalized Ecan → Strong p Dcomp →
  ∀ C : ℝ, I15OptimalConstant p Ecan Dcomp C →
  ∀ (β₁ β₁' β₂ β₂' γ₁ γ₂ a₁ b₁ a₂ b₂ κ lam : ℝ) {nF : ℕ} (Fam : Fin nF → T21R5ProfileShape p.d)
    (Wc : Distribution p.d → Space p.d → ℤ → Prop)
    (ρS ρX gain aX εA cR Hr c₁ b₀ ε₀ AH ℓ₀ ρm r₁ r₂ ε : ℝ) (Rsh : ℕ → ℝ)
    (Work : Distribution p.d → Space p.d → ℤ → Prop) (Jf : ℝ → Set ℤ)
    (e : (Fin p.d → ℚ) × (Fin p.d → ℚ)) (b : (ℕ × ℤ) × Fin nF),
  -- the bundle's collars and constants
  65 / 64 ≤ β₁ → β₁ < β₁' → β₁' < b₁ → b₁ ≤ γ₁ → γ₁ < γ₂ → γ₂ ≤ a₂ → a₂ < β₂ → β₂ < β₂' →
  β₂' ≤ 127 / 64 → 1 / 4 ≤ a₁ → a₁ < β₁ → β₂' < b₂ → b₂ ≤ 4 → 0 < κ → 1 < lam → 0 < AH →
  0 < aX → 0 < εA → 0 < cR → cR < C → 0 ≤ Hr → 0 ≤ c₁ → c₁ < C → 0 < b₀ → 0 < gain →
  C * gain ≤ 1 + (1 - εA / (cR + εA)) * Hr → 0 ≤ ε₀ → ε₀ < C * gain / 16 →
  StrictMono Rsh → (∀ k, 3 < Rsh k ∧ Rsh k < 15 / 4) → (∀ κ', (Fam κ').ρ₂ = ρS) →
  ρS < Rsh 0 → ρS < ρX → ρX < 4 →
  (∀ g z j, Work g z j → T21R5LabelCertF p ρS ρX Wc (Dcomp g).toExtMetric (Ecan g).toExtMetric
    g aX εA (εA / (cR + εA)) Hr Rsh z j) →
  -- the tail's call and the scale
  0 < ℓ₀ → 0 < ρm → γ₁ < r₁ → r₁ < r₂ → r₂ < γ₂ →
  0 < ε → ε < 1 / 64 → 9 * ε ≤ 2 * (r₁ - γ₁) → 9 * ε ≤ 2 * (γ₂ - r₂) →
  2 * ε ≤ min 1 (C * gain / 4) →
  b.1 ∈ s21Bins (f3tB₀ p) (f3tθ₀ C κ lam) ε →
  ∀ᵐ g ∂(normLGFLaw p.d), f3tInsAt p Ecan Dcomp C β₁ β₁' β₂ β₂' γ₁ γ₂ a₁ b₁ a₂ b₂ Fam
    gain εA cR Hr c₁ b₀ ε₀ AH ℓ₀ ρm r₁ r₂ ε Rsh Work Jf e b g

/-! ### The insertion clause cut down to its gain and fresh-contact conjuncts -/

/-- **The two open conjuncts of `T21R5cSubsetRest'`** (verbatim its fourth and seventh conjuncts,
for every continuity witness `hw` of the discount weights): the multi-label gain
`L_I ≤ L − gain·|I|·q·S` (SV-21.10, Theorem 13.46's insertion step) and the fresh contacts of the
inactive labels of every original competitor of every `Z ⊆ I` (SV-21.11, the paper's 5094–5100).
The other five conjuncts (continuity, closed endpoint sets, finite `∅`-distance, positivity, the
labels' thin-shell contracts) are proved for the provider's step data
(`f3t_insertionInput_of_core`, `S21/F3TailInsertion.lean`). -/
def F3TailGainFresh {d : ℕ} (X : T21R5cFieldData d) (q ε₀ c₁ b₀ : ℝ) (g : DistRd d)
    (I : Finset (Space d)) : Prop :=
  ∀ hw : ∀ J, Continuous (s21DiscountWeight X.ξ X.f J ∘ (X.Dm g).val),
    (s21DiscountedDist (X.Dm g) X.ξ X.f X.K (X.K₁f g) (X.K₂f g) I).toReal ≤
      (s21SetDist (X.Dm g) X.K (X.K₁f g) (X.K₂f g)).toReal - X.gain * I.card * q * X.Sf g ∧
    (∀ Z ⊆ I, ∀ O : OriginalPath
        ((X.Dm g).weighted (s21DiscountWeight X.ξ X.f Z) (hw Z) (fun _ => Real.exp_pos _)),
      (∀ t ∈ Icc (0 : ℝ) O.duration, O.curve t ∈ X.K) → O.curve 0 ∈ X.K₁f g →
      O.curve O.duration ∈ X.K₂f g →
      ∀ j ∈ Z \ s21BActiveSet (X.Em g) X.ξ c₁ (b₀ * q * X.Sf g) X.f X.R Z O.curve O.duration,
        ∀ hy : HybridCurve O (X.Em g), hy.Fresh (X.R j) →
          S21_11FreshContactsInput (X.Em g) hy.curve O.duration ε₀ (X.sf j g) (X.R j)
            (s21BSupp X.f j))

open Classical in
/-- **The gain/fresh core at one field `g`**: `f3tInsAt` with the conclusion `T21R5cSubsetRest'` cut
down to its two open conjuncts `F3TailGainFresh` (same premises: the bin data `V`, the subset `V'`
of labels certified for the bin's member, a nonempty monochromatic `I ⊆ V'`). -/
def f3tCoreAt (p : Parameters) (Ecan Dcomp : Rule p) (C β₁ β₁' β₂ β₂' γ₁ γ₂ a₁ b₁ a₂ b₂ : ℝ)
    {nF : ℕ} (Fam : Fin nF → T21R5ProfileShape p.d)
    (gain c₁ b₀ ε₀ AH ℓ₀ ρm r₁ r₂ ε : ℝ)
    (Work : Distribution p.d → Space p.d → ℤ → Prop) (Jf : ℝ → Set ℤ)
    (e : (Fin p.d → ℚ) × (Fin p.d → ℚ)) (b : (ℕ × ℤ) × Fin nF) (g : Distribution p.d) : Prop :=
  ∀ V V' : Finset (Space p.d), V ⊆ s21BinUniverse p.d b.1 → V' ⊆ V →
    T21R5SaBinDataM p (Dcomp g).toExtMetric (Ecan g).toExtMetric g (Work g) C
      (ε ^ (f3tB₀ p + 1) / 16) (ε ^ (f3tB₀ p + 1)) ℓ₀ AH ρm r₁ r₂ (Jf ε)
      (t2attBand p.d β₁ β₁') (t2attBand p.d β₂ β₂') (t2attBand p.d a₁ b₁) (t2attBand p.d a₂ b₂)
      e b.1 V →
    (∀ j ∈ V', T21R5MemberCert p (Fam b.2) (Dcomp g).toExtMetric (Ecan g).toExtMetric g
      gain c₁ b₀ ε₀ j b.1.2) →
    ∀ I ⊆ V', I.Nonempty → (∃ c, ∀ x ∈ I, t21r5cGridCol p.d 31 ((64 : ℝ) ^ b.1.2 / 4) x = c) →
      F3TailGainFresh (f3tData p Ecan Dcomp Fam γ₁ γ₂ gain (f3tB₀ p + 1)
          (t2attBand p.d β₁ β₁') (t2attBand p.d β₂ β₂') (t2attBand p.d a₁ b₁)
          (t2attBand p.d a₂ b₂) ε e b ∅)
        ((2 : ℝ)⁻¹ ^ b.1.1) ε₀ c₁ b₀ g I

/-- **SV-21.10 + SV-21.11 for the provider's step data** (the core of the insertion clause of
`T21R5cFieldInputsR4F`): `F3TailInsertionInput` with the same premises and the conclusion cut down
to the multi-label gain and the fresh contacts (`f3tCoreAt`). -/
def F3TailInsertionCore (p : Parameters) : Prop :=
  ∀ (Ecan Dcomp : Rule p), Canonical p Ecan → Strong p Ecan → Normalized Ecan → Strong p Dcomp →
  ∀ C : ℝ, I15OptimalConstant p Ecan Dcomp C →
  ∀ (β₁ β₁' β₂ β₂' γ₁ γ₂ a₁ b₁ a₂ b₂ κ lam : ℝ) {nF : ℕ} (Fam : Fin nF → T21R5ProfileShape p.d)
    (Wc : Distribution p.d → Space p.d → ℤ → Prop)
    (ρS ρX gain aX εA cR Hr c₁ b₀ ε₀ AH ℓ₀ ρm r₁ r₂ ε : ℝ) (Rsh : ℕ → ℝ)
    (Work : Distribution p.d → Space p.d → ℤ → Prop) (Jf : ℝ → Set ℤ)
    (e : (Fin p.d → ℚ) × (Fin p.d → ℚ)) (b : (ℕ × ℤ) × Fin nF),
  -- the bundle's collars and constants
  65 / 64 ≤ β₁ → β₁ < β₁' → β₁' < b₁ → b₁ ≤ γ₁ → γ₁ < γ₂ → γ₂ ≤ a₂ → a₂ < β₂ → β₂ < β₂' →
  β₂' ≤ 127 / 64 → 1 / 4 ≤ a₁ → a₁ < β₁ → β₂' < b₂ → b₂ ≤ 4 → 0 < κ → 1 < lam → 0 < AH →
  0 < aX → 0 < εA → 0 < cR → cR < C → 0 ≤ Hr → 0 ≤ c₁ → c₁ < C → 0 < b₀ → 0 < gain →
  C * gain ≤ 1 + (1 - εA / (cR + εA)) * Hr → 0 ≤ ε₀ → ε₀ < C * gain / 16 →
  StrictMono Rsh → (∀ k, 3 < Rsh k ∧ Rsh k < 15 / 4) → (∀ κ', (Fam κ').ρ₂ = ρS) →
  ρS < Rsh 0 → ρS < ρX → ρX < 4 →
  (∀ g z j, Work g z j → T21R5LabelCertF p ρS ρX Wc (Dcomp g).toExtMetric (Ecan g).toExtMetric
    g aX εA (εA / (cR + εA)) Hr Rsh z j) →
  -- the tail's call and the scale
  0 < ℓ₀ → 0 < ρm → γ₁ < r₁ → r₁ < r₂ → r₂ < γ₂ →
  0 < ε → ε < 1 / 64 → 9 * ε ≤ 2 * (r₁ - γ₁) → 9 * ε ≤ 2 * (γ₂ - r₂) →
  2 * ε ≤ min 1 (C * gain / 4) →
  b.1 ∈ s21Bins (f3tB₀ p) (f3tθ₀ C κ lam) ε →
  ∀ᵐ g ∂(normLGFLaw p.d), f3tCoreAt p Ecan Dcomp C β₁ β₁' β₂ β₂' γ₁ γ₂ a₁ b₁ a₂ b₂ Fam
    gain c₁ b₀ ε₀ AH ℓ₀ ρm r₁ r₂ ε Work Jf e b g

/-! ### The insertion clause cut down to the fresh contacts -/

/-- **The fresh contacts of the inactive labels** (SV-21.11, verbatim the seventh conjunct of
`T21R5cSubsetRest'`, for every continuity witness `hw`): for every `Z ⊆ I` and every original
competitor `O` of the `Z`-discounted metric from `K₁` to `K₂` inside `K`, every label of `Z` that is
inactive along `O` and every hybrid of `O` fresh at the label's working region has its fresh
contacts (`S21_11FreshContactsInput`, budget `ε₀·sf`). -/
def F3TailFresh {d : ℕ} (X : T21R5cFieldData d) (q ε₀ c₁ b₀ : ℝ) (g : DistRd d)
    (I : Finset (Space d)) : Prop :=
  ∀ hw : ∀ J, Continuous (s21DiscountWeight X.ξ X.f J ∘ (X.Dm g).val),
    ∀ Z ⊆ I, ∀ O : OriginalPath
        ((X.Dm g).weighted (s21DiscountWeight X.ξ X.f Z) (hw Z) (fun _ => Real.exp_pos _)),
      (∀ t ∈ Icc (0 : ℝ) O.duration, O.curve t ∈ X.K) → O.curve 0 ∈ X.K₁f g →
      O.curve O.duration ∈ X.K₂f g →
      ∀ j ∈ Z \ s21BActiveSet (X.Em g) X.ξ c₁ (b₀ * q * X.Sf g) X.f X.R Z O.curve O.duration,
        ∀ hy : HybridCurve O (X.Em g), hy.Fresh (X.R j) →
          S21_11FreshContactsInput (X.Em g) hy.curve O.duration ε₀ (X.sf j g) (X.R j)
            (s21BSupp X.f j)

open Classical in
/-- **The fresh-contact core at one field `g`**: `f3tCoreAt` with the conclusion cut down to the
fresh contacts `F3TailFresh` (the multi-label gain is proved, `f3t_insertionCore_of_fresh`). -/
def f3tFreshAt (p : Parameters) (Ecan Dcomp : Rule p) (C β₁ β₁' β₂ β₂' γ₁ γ₂ a₁ b₁ a₂ b₂ : ℝ)
    {nF : ℕ} (Fam : Fin nF → T21R5ProfileShape p.d)
    (gain c₁ b₀ ε₀ AH ℓ₀ ρm r₁ r₂ ε : ℝ)
    (Work : Distribution p.d → Space p.d → ℤ → Prop) (Jf : ℝ → Set ℤ)
    (e : (Fin p.d → ℚ) × (Fin p.d → ℚ)) (b : (ℕ × ℤ) × Fin nF) (g : Distribution p.d) : Prop :=
  ∀ V V' : Finset (Space p.d), V ⊆ s21BinUniverse p.d b.1 → V' ⊆ V →
    T21R5SaBinDataM p (Dcomp g).toExtMetric (Ecan g).toExtMetric g (Work g) C
      (ε ^ (f3tB₀ p + 1) / 16) (ε ^ (f3tB₀ p + 1)) ℓ₀ AH ρm r₁ r₂ (Jf ε)
      (t2attBand p.d β₁ β₁') (t2attBand p.d β₂ β₂') (t2attBand p.d a₁ b₁) (t2attBand p.d a₂ b₂)
      e b.1 V →
    (∀ j ∈ V', T21R5MemberCert p (Fam b.2) (Dcomp g).toExtMetric (Ecan g).toExtMetric g
      gain c₁ b₀ ε₀ j b.1.2) →
    ∀ I ⊆ V', I.Nonempty → (∃ c, ∀ x ∈ I, t21r5cGridCol p.d 31 ((64 : ℝ) ^ b.1.2 / 4) x = c) →
      F3TailFresh (f3tData p Ecan Dcomp Fam γ₁ γ₂ gain (f3tB₀ p + 1)
          (t2attBand p.d β₁ β₁') (t2attBand p.d β₂ β₂') (t2attBand p.d a₁ b₁)
          (t2attBand p.d a₂ b₂) ε e b ∅)
        ((2 : ℝ)⁻¹ ^ b.1.1) ε₀ c₁ b₀ g I

/-- **SV-21.11 for the provider's step data** (the last core of the insertion clause of
`T21R5cFieldInputsR4F`): `F3TailInsertionInput` with the same premises and the conclusion cut down
to the fresh contacts of the inactive labels (`f3tFreshAt`). -/
def F3TailFreshInput (p : Parameters) : Prop :=
  ∀ (Ecan Dcomp : Rule p), Canonical p Ecan → Strong p Ecan → Normalized Ecan → Strong p Dcomp →
  ∀ C : ℝ, I15OptimalConstant p Ecan Dcomp C →
  ∀ (β₁ β₁' β₂ β₂' γ₁ γ₂ a₁ b₁ a₂ b₂ κ lam : ℝ) {nF : ℕ} (Fam : Fin nF → T21R5ProfileShape p.d)
    (Wc : Distribution p.d → Space p.d → ℤ → Prop)
    (ρS ρX gain aX εA cR Hr c₁ b₀ ε₀ AH ℓ₀ ρm r₁ r₂ ε : ℝ) (Rsh : ℕ → ℝ)
    (Work : Distribution p.d → Space p.d → ℤ → Prop) (Jf : ℝ → Set ℤ)
    (e : (Fin p.d → ℚ) × (Fin p.d → ℚ)) (b : (ℕ × ℤ) × Fin nF),
  -- the bundle's collars and constants
  65 / 64 ≤ β₁ → β₁ < β₁' → β₁' < b₁ → b₁ ≤ γ₁ → γ₁ < γ₂ → γ₂ ≤ a₂ → a₂ < β₂ → β₂ < β₂' →
  β₂' ≤ 127 / 64 → 1 / 4 ≤ a₁ → a₁ < β₁ → β₂' < b₂ → b₂ ≤ 4 → 0 < κ → 1 < lam → 0 < AH →
  0 < aX → 0 < εA → 0 < cR → cR < C → 0 ≤ Hr → 0 ≤ c₁ → c₁ < C → 0 < b₀ → 0 < gain →
  C * gain ≤ 1 + (1 - εA / (cR + εA)) * Hr → 0 ≤ ε₀ → ε₀ < C * gain / 16 →
  StrictMono Rsh → (∀ k, 3 < Rsh k ∧ Rsh k < 15 / 4) → (∀ κ', (Fam κ').ρ₂ = ρS) →
  ρS < Rsh 0 → ρS < ρX → ρX < 4 →
  (∀ g z j, Work g z j → T21R5LabelCertF p ρS ρX Wc (Dcomp g).toExtMetric (Ecan g).toExtMetric
    g aX εA (εA / (cR + εA)) Hr Rsh z j) →
  -- the tail's call and the scale
  0 < ℓ₀ → 0 < ρm → γ₁ < r₁ → r₁ < r₂ → r₂ < γ₂ →
  0 < ε → ε < 1 / 64 → 9 * ε ≤ 2 * (r₁ - γ₁) → 9 * ε ≤ 2 * (γ₂ - r₂) →
  2 * ε ≤ min 1 (C * gain / 4) →
  b.1 ∈ s21Bins (f3tB₀ p) (f3tθ₀ C κ lam) ε →
  ∀ᵐ g ∂(normLGFLaw p.d), f3tFreshAt p Ecan Dcomp C β₁ β₁' β₂ β₂' γ₁ γ₂ a₁ b₁ a₂ b₂ Fam
    gain c₁ b₀ ε₀ AH ℓ₀ ρm r₁ r₂ ε Work Jf e b g

/-- **Field 3's remaining inputs** (this structure is field 3's open-inputs list): Lemma 13.39 in
local form, and §20's export of Proposition 13.42 at labels with the plateau bound and the annular
construction event (R7-F3Final's I1 + I2). Everything else in `Interfaces.T21R5TailFieldBandsR4F`
— including the whole insertion clause SV-21.10–.13 for the provider's step data
(`f3t_insertionInput_of_core`, `f3t_insertionCore_of_fresh`, `f3t_freshInput_holds`) — is
discharged from proved theorems (`t21r5r4f_tailFieldBands_of_inputs`). -/
structure T21R5F3Remaining (p : Parameters) : Prop where
  /-- Lemma 13.39 in local form (S20-Block; from `S20L1339ACore p` by route A, equivalent to route
  B's `T20BFiberDetourTemplateInput p`). -/
  l1339 : S20NormalizedLocalDetourTemplateInput p
  /-- R7-F3Final's §20 export gaps I1 (plateau bound) and I2 (locality of the construction event),
  given Lemma 13.39. -/
  familyLocal : S20Prop1342LocalExport p

end PositiveQMetric
