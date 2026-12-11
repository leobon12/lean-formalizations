import PositiveQMetric.S01.Asm6S10LimitPowerFine
import PositiveQMetric.Bridges.IndepStrongLocalTest
import PositiveQMetric.Prelim.E24I15Labels
import PositiveQMetric.S21.T21R2I15
import PositiveQMetric.S21.T21R4

/-!
# ASM-6: interface I15 (`strongRigidity`) on the plan of record, inputs R1–R4 and R6 discharged

IF-15's sharpest consumer `t21r2_i15_sublevel_xferA` (all `d`; R2 = SV-21.3's sublevel input already
discharged by T21-R2) asks, for every canonical, strong, normalized `Ecan`:

* **R1** `I15StrongProfileDenseInput p Ecan (i15PowerProfile p)`: here from PR-SV-10's power-profile
  fine-edge moments on the A-form bundle (`s10l_i15_powerFineEdgeA6`, the generated A-copy of
  `s10l_i15_powerFineEdge`) and INDEP-1's local test for strong competitors (`i15_hloc_strong`), via
  `i15_R1_of_fineEdge`;
* for every strong competitor `Dcomp`, optimal constant `C` and positive-probability field-local
  template `τ`, PR-SV-21's data `I15S21Sublevel p Ecan Dcomp C`. Its conjuncts:
  - **R3** (dense labels) from E-24's `e24_i15_R3_xferA`, for all `aH ≤ aH₀`, `pStar ≤ pS₀`, every `AH`;
  - **R6** (constants) from PR-SV-21's `s21_constants_order_annular` (`pH, ℓ, κc`, then `b` after the
    moment bound, then `AH₀` after `Λ`), `δ₀ = 1`;
  - **R4** (`S21ChainCoreMoments`, every `ρ`) from T21-R4's `t21r4_chainCoreMoments_canonical` and its
    named input `T21R4Input p`;
  - **R7** (`S21UnitWindowDecoupling`) from PR-SV-21's `s21_unitWindowDecoupling_d3` when `d ≤ 3`
    (`asm6_unitWindow_d3`), and from the named input `Asm6UnitWindowField` when `d ≥ 4`;
  - **R5** (`S21TransferCountData`) from the named input `Asm6TransferCountField`, which may use the
    canonical slack density at the chosen `AH` (produced here from R2, R4, R6, R7 by
    `s21_canonicalDensity_actual_annularMetric`, exactly as T21-R5's `t21r5_sublevel` does).

Both named per-template inputs are demanded only under the premise of a positive-probability strict
discrepancy template at an optimal constant (`s21_localTemplateEvent_discrepancy`), which is false
when Theorem 13.46 holds; they are implied by their global forms (`asm6_unitWindowField_of_global`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.Interfaces

open Assembly HigherDimLQGMetric

/-- **I15's input R5 (SV-21.6/.9 with SV-21.10–.17), per template.** For every canonical, strong,
normalized `Ecan`, strong competitor `Dcomp`, optimal constant `C` and positive-probability
field-local template, for every connector coefficient `κc > 0`, cap threshold `AH₀` and level
`pS₀ > 0`, there are a cap `AH ≥ AH₀` and a level `pStar ∈ (0, pS₀]` at which SV-21.3's canonical
slack density (with `κc`) gives `S21TransferCountData` for the pair (competitor, canonical) at `C`,
centre `0`, radius `1`, unit `s21Unit p 1 0` — the last conjunct of IF-15's `I15S21Sublevel`.
T21-R5's `t21r5_transferCountData` (uncommitted, `S21/T21R5.lean`) has exactly this shape for every
`pStar > 0` at every `AH` where its named hypothesis `T21R5Input p Ecan Dcomp C AH` holds.
Owner: **T21-R5 / PR-SV-21** (PR-SV-21-B's §21 counting chain). -/
def Asm6TransferCountField (p : Parameters) : Prop :=
  ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → Normalized Ecan →
    ∀ Dcomp : Rule p, Strong p Dcomp → ∀ C : ℝ, I15OptimalConstant p Ecan Dcomp C →
      ∀ τ, 0 < normLGFLaw p.d (i15S21Template p Ecan Dcomp C τ) →
        ∀ κc AH₀ pS₀ : ℝ, 0 < κc → 0 < pS₀ →
          ∃ AH pStar : ℝ, AH₀ ≤ AH ∧ 0 < pStar ∧ pStar ≤ pS₀ ∧
            (S21CanonicalSlackDensity (normLGFLaw p.d) (fun g => (Ecan g).toExtMetric) (s21Unit p)
                (fun R g => s21Unit p R 0 g) C (C / 2) κc 64 AH →
              S21TransferCountData (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
                (fun g => (Ecan g).toExtMetric) C 0 1 AH pStar (s21Unit p 1 0))

/-- **I15's input R7 (unit-window decoupling, `d ≥ 4`), per template.** Under the same premises as
`Asm6TransferCountField`, when `d ≥ 4`: constants `Λ ≥ s21UnitLambda p ℓu pu`, `ℓu > 0`, `pu > 0`
with `S21UnitWindowDecoupling p Λ ℓu pu`. For `d ≤ 3` it is proved (`asm6_unitWindow_d3`); the
global form implies it (`asm6_unitWindowField_of_global`). Owner: **PR-SV-21** (ruling Q28's R7 task). -/
def Asm6UnitWindowField (p : Parameters) : Prop :=
  ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → Normalized Ecan →
    ∀ Dcomp : Rule p, Strong p Dcomp → ∀ C : ℝ, I15OptimalConstant p Ecan Dcomp C →
      ∀ τ, 0 < normLGFLaw p.d (i15S21Template p Ecan Dcomp C τ) → 4 ≤ p.d →
        ∃ (Λ pu : ℝ) (ℓu : ℕ), 0 < ℓu ∧ 0 < pu ∧ s21UnitLambda p ℓu pu ≤ Λ ∧
          S21UnitWindowDecoupling p Λ ℓu pu

/-- The global decoupling statement gives the per-template field. -/
theorem asm6_unitWindowField_of_global (p : Parameters)
    (h : 4 ≤ p.d → ∃ (Λ pu : ℝ) (ℓu : ℕ), 0 < ℓu ∧ 0 < pu ∧ s21UnitLambda p ℓu pu ≤ Λ ∧
      S21UnitWindowDecoupling p Λ ℓu pu) : Asm6UnitWindowField p :=
  fun _ _ _ _ _ _ _ _ _ _ hd => h hd

/-- **R7 for `d ≤ 3`** (PR-SV-21's `s21_unit_constants_d3` and `s21_unitWindowDecoupling_d3`). -/
theorem asm6_unitWindow_d3 (p : Parameters) (hd3 : p.d ≤ 3) :
    ∃ (Λ pu : ℝ) (ℓu : ℕ), 0 < ℓu ∧ 0 < pu ∧ s21UnitLambda p ℓu pu ≤ Λ ∧
      S21UnitWindowDecoupling p Λ ℓu pu := by
  obtain ⟨pu, ℓu, hℓu, hpu, hLu, hΛ⟩ := s21_unit_constants_d3 p
  exact ⟨s21UnitLambda p ℓu pu, pu, ℓu, hℓu, by linarith, le_rfl,
    s21_unitWindowDecoupling_d3 p hd3 (hΛ _ le_rfl) hpu ℓu hℓu hLu⟩

/-- **PR-SV-21's per-template data `I15S21Sublevel`** from the transfer bundle, T21-R4's input
and the two per-template inputs: R3 (E-24), R4 (T21-R4), R6 (PR-SV-21's choices), R7 (proved for
`d ≤ 3`), R5 with the canonical slack density supplied. -/
theorem asm6_i15Sublevel (p : Parameters) (xfer : XferS11InputsA p) (h4 : T21R4Input p)
    (h5 : Asm6TransferCountField p) (h7 : Asm6UnitWindowField p) {Ecan : Rule p}
    (hCan : Canonical p Ecan) (hS : Strong p Ecan) (hN : Normalized Ecan) {Dcomp : Rule p}
    (hD : Strong p Dcomp) {C : ℝ} (hopt : I15OptimalConstant p Ecan Dcomp C) {τ}
    (hτ : 0 < normLGFLaw p.d (i15S21Template p Ecan Dcomp C τ)) :
    I15S21Sublevel p Ecan Dcomp C := by
  have hC : 0 < C := hopt.1
  -- R3
  obtain ⟨aH₀, pS₀, haH₀, hpS₀, hlab⟩ := e24_i15_R3_xferA p xfer hCan hS hD hopt
  -- R6: `pH`, `ℓ`, `κc`, the rates, and the later choices of `b` and `AH₀`
  obtain ⟨pH, ℓ, hpH, hℓ, hL, κc, hκc, hrate, hβ, hbch⟩ := s21_constants_order_annular p hC
  -- R4, with `δ₀ = 1`
  obtain ⟨M', hM', hmom⟩ :=
    t21r4_chainCoreMoments_canonical p h4 Ecan hCan hS hC hκc 1 ℓ (by linarith : (0 : ℝ) ≤ pH)
  obtain ⟨b, hb, hcapb, hAHch⟩ :=
    hbch (s21RetainedMomentBound p pH ℓ M') (s21RetainedMomentBound_lt_top p pH ℓ hM')
  -- R7
  obtain ⟨Λ, pu, ℓu, hℓu, hpu, hΛ, hdec⟩ : ∃ (Λ pu : ℝ) (ℓu : ℕ), 0 < ℓu ∧ 0 < pu ∧
      s21UnitLambda p ℓu pu ≤ Λ ∧ S21UnitWindowDecoupling p Λ ℓu pu := by
    rcases le_or_gt p.d 3 with hd3 | hd4
    · exact asm6_unitWindow_d3 p hd3
    · exact h7 Ecan hCan hS hN Dcomp hD C hopt τ hτ (by omega)
  obtain ⟨AH₁, hAH₁⟩ := hAHch Λ
  -- R5 at a cap above both thresholds and a level below E-24's
  obtain ⟨AH, pStar, hAHge, hpStar, hpStarle, hTC⟩ :=
    h5 Ecan hCan hS hN Dcomp hD C hopt τ hτ κc (max AH₁ (2 * aH₀)) pS₀ hκc hpS₀
  have hAH : Λ * (1 + (Real.exp (b + Real.log ((C - C / 2 + κc) / κc)) - 1) /
      (C - C / 2 + κc)) ≤ AH := hAH₁ AH ((le_max_left _ _).trans hAHge)
  have hsub := t21r2_localSublevel p Ecan hCan hS
  have hcan := s21_canonicalDensity_actual_annularMetric p hS.1.le Ecan hS
    (fun s x y => s21LscEval s (x, y)) (s21_lscCode_ev_lsc p.d) hC hκc one_pos hℓ hpH hL hM' hb
    hcapb (fun ρ hρ => s21_chainAnnularMetricLocality_of_sublevel p Ecan hρ hsub (hmom ρ hρ))
    hrate hβ hAH hℓu hpu hΛ hdec
  exact ⟨aH₀, AH, pStar, κc, 1, pH, b, Λ, pu, ℓ, ℓu, M', haH₀,
    (le_max_right _ _).trans hAHge, hpStar, hκc, hlab aH₀ pStar AH haH₀ le_rfl hpStarle,
    one_pos, hℓ, hpH, hL, hM', hb, hcapb, hmom, hrate, hβ, hAH, hℓu, hpu, hΛ, hdec, hTC hcan⟩

/-- **Theorem 1.2's field `strongRigidity` (I15, Theorem 13.46)** from the A-form transfer bundle,
`UniformEstimates`, T21-R4's named input and the two per-template inputs R5, R7. -/
theorem asm6_strongRigidity (p : Parameters) (xfer : XferS11InputsA p) (est : UniformEstimates p)
    (h4 : T21R4Input p) (h5 : Asm6TransferCountField p) (h7 : Asm6UnitWindowField p) :
    StrongRigidityStatement p :=
  t21r2_i15_sublevel_xferA p xfer fun Ecan hCan hS hN =>
    ⟨S14.i15_R1_of_fineEdge p (S14.s10l_i15_powerFineEdgeA6 p xfer est)
        (Bridges.i15_hloc_strong p) Ecan hCan hS hN,
      fun _ hD _ hopt _ hτ => asm6_i15Sublevel p xfer h4 h5 h7 hCan hS hN hD hopt hτ⟩

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.asm6_unitWindowField_of_global
#print axioms PositiveQMetric.Interfaces.asm6_unitWindow_d3
#print axioms PositiveQMetric.Interfaces.asm6_i15Sublevel
#print axioms PositiveQMetric.Interfaces.asm6_strongRigidity
