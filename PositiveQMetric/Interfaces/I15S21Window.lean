import PositiveQMetric.S21.T21R7W
import PositiveQMetric.S01.Asm6I15

/-!
# I15 with the unit-ratio window in place of R7 (T21-R7W)

IF-15's sublevel form `I15S21Sublevel` asks, as input R7, for the decoupling
`S21UnitWindowDecoupling p Λ ℓu pu` (with `s21UnitLambda p ℓu pu ≤ Λ`), which T21-R7 showed is out
of reach for `d ≥ 4`. Its only consumer is `s21_unitRatioWindow_of_lambda`, which turns it into the
window `S21UnitRatioWindow p Λ`; T21-R7W proves that window in every dimension for
`Λ ≥ t21r7wLambda p` (`t21r7w_unitRatioWindow_of_le`). This file restates I15 accordingly:

* `I15S21SublevelW`: `I15S21Sublevel` with the four R7 conjuncts
  (`0 < ℓu ∧ 0 < pu ∧ s21UnitLambda p ℓu pu ≤ Λ ∧ S21UnitWindowDecoupling p Λ ℓu pu`) replaced by
  the threshold `t21r7wLambda p ≤ Λ`; all other conjuncts verbatim;
* `i15S21_components_of_sublevelW`: PR-SV-21's reductions (sublevel → annular metric → annular →
  local field → versions → components), composed, with the window from T21-R7W;
* `i15_holds_s21_sublevelW_xferA`: **I15 (`StrongRigidityStatement p`) from the transfer bundle and
  the restated data, every `d ≥ 3`, no decoupling hypothesis** (R2 discharged by T21-R2's
  `t21r2_localSublevel`, as in `t21r2_i15_sublevel_xferA`);
* `i15w_canonicalDensity_annularMetric`: the canonical slack density (input to R5) with the window
  in place of R7 (the same chain as `s21_canonicalDensity_actual_annularMetric`);
* `i15w_asm6_strongRigidity`: ASM-6's route to `strongRigidity` (`asm6_strongRigidity`) **without its
  R7 field `Asm6UnitWindowField`** — so the field `unitWindow` of `Theorem12OpenInputs6` is not
  needed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open scoped ENNReal

namespace PositiveQMetric.Interfaces

open Assembly HigherDimLQGMetric

/-- PR-SV-21's version inputs from the sublevel data (its reductions, composed, with the
lower-semicontinuous code `S21LscCode`). -/
theorem i15w_versionInputs {p : Parameters} {Ecan : Rule p} {C κc δ₀ pH : ℝ} {ℓ : ℕ}
    {M' : ℝ≥0∞} (hsub : S21LocalSublevelInput p Ecan) (hpH : 1 < pH) (hℓ : 0 < ℓ)
    (hL : s21AnnularL p.d pH ≤ ℓ)
    (hmom : ∀ ρ : ℝ, 0 < ρ → S21ChainCoreMoments p Ecan C κc δ₀ ρ ℓ pH M') :
    ∀ ρ : ℝ, 0 < ρ →
      S21ChainCoreVersionInputs p Ecan C κc δ₀ ρ ℓ pH (s21RetainedMomentBound p pH ℓ M') :=
  fun ρ hρ => s21_versionInputs_of_localFieldInputs p Ecan hρ (by linarith)
    (fun s x y => s21LscEval s (x, y)) (s21_lscCode_ev_lsc p.d)
    (s21_localFieldInputs_of_annular p Ecan hpH hℓ hL hρ _
      (s21_chainAnnularLocality_of_metric p Ecan hρ _
        (s21_chainAnnularMetricLocality_of_sublevel p Ecan hρ hsub (hmom ρ hρ))))

/-- **I15's per-template data with the unit-ratio window threshold in place of R7**:
`I15S21Sublevel` with its R7 conjuncts replaced by `t21r7wLambda p ≤ Λ`. -/
def I15S21SublevelW (p : Parameters) (Ecan Dcomp : Rule p) (C : ℝ) : Prop :=
  ∃ (aH AH pStar κc δ₀ pH b Λ : ℝ) (ℓ : ℕ) (M' : ℝ≥0∞),
    0 < aH ∧ 2 * aH ≤ AH ∧ 0 < pStar ∧ 0 < κc ∧
    E24DenseLabelConcentrationInput (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
      (fun g => (Ecan g).toExtMetric) (s21Unit p) C aH AH pStar ∧
    -- locality of the annular cores, retained cores (block inequality: Lemma 2.3; unit ratios: proved)
    0 < δ₀ ∧ 0 < ℓ ∧ 1 < pH ∧ s21AnnularL p.d pH ≤ ℓ ∧ M' < ⊤ ∧ 0 ≤ b ∧
    1 + Real.exp (-b) * ((2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3 + 1) *
      (2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3) * (1 + s21RetainedMomentBound p pH ℓ M')).toReal ≤
        Real.exp (pH * (ℓ : ℝ)) ∧
    (∀ ρ : ℝ, 0 < ρ → S21ChainCoreMoments p Ecan C κc δ₀ ρ ℓ pH M') ∧
    -- the drift and terminal rates (small connector coefficient `κc`)
    1 + 2 * p.d * Real.log 64 ≤
      Real.log ((C - C / 2 + κc) / κc) * (1 / 160) - (s21GaussKappa p pH ℓ + 1) / 3 ∧
    1 + 2 * p.d * Real.log 64 + 1 ≤
      2 * Real.log ((C - C / 2 + κc) / κc) / p.ξ.1 - 2 * (Q p + 1) * Real.log 64 ∧
    -- `AH` dominates the unit ratio times the drift cap
    Λ * (1 + (Real.exp (b + Real.log ((C - C / 2 + κc) / κc)) - 1) / (C - C / 2 + κc)) ≤ AH ∧
    -- the unit-ratio window threshold (window proved in every `d`: `t21r7w_unitRatioWindow_of_le`)
    t21r7wLambda p ≤ Λ ∧
    S21TransferCountData (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
      (fun g => (Ecan g).toExtMetric) C 0 1 AH pStar (s21Unit p 1 0)

/-- **The components-level data from the restated sublevel data, every `d`.** -/
theorem i15S21_components_of_sublevelW {p : Parameters} (hQ : 0 ≤ Q p) {Ecan Dcomp : Rule p}
    {C : ℝ} (hC : 0 < C) (hsub : S21LocalSublevelInput p Ecan)
    (h : I15S21SublevelW p Ecan Dcomp C) : I15S21Components p Ecan Dcomp C := by
  obtain ⟨aH, AH, pStar, κc, δ₀, pH, b, Λ, ℓ, M', haH, hAH2, hpStar, hκc, hlabel, hδ₀, hℓ, hpH,
    hLℓ, hM', hb, hcapb, hmom, hrate, hβ, hAH, hΛ, htc⟩ := h
  exact ⟨aH, AH, pStar, κc, haH, hAH2, hpStar, hκc.le, hlabel,
    s21_coreEnvComponents_versions p Ecan (by linarith : C / 2 < C) hκc hδ₀ hℓ (by linarith)
      (s21RetainedMomentBound_lt_top p pH ℓ hM') hb hcapb hrate hβ hAH
      (i15w_versionInputs hsub hpH hℓ hLℓ hmom) (t21r7w_unitRatioWindow_of_le p hQ hΛ), htc⟩

/-- IF-15's sharpest per-rule inputs with the window threshold in place of R7 (and R2 discharged
by T21-R2): for every canonical, strong, normalized `Ecan`, input R1 and, against every strong
competitor, optimal constant and positive-probability template, `I15S21SublevelW`. -/
def I15S21SublevelWInputs (p : Parameters) : Prop :=
  ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → Normalized Ecan →
    I15StrongProfileDenseInput p Ecan (i15PowerProfile p) ∧
      ∀ Dcomp : Rule p, Strong p Dcomp → ∀ C : ℝ, I15OptimalConstant p Ecan Dcomp C →
        ∀ τ, 0 < normLGFLaw p.d (i15S21Template p Ecan Dcomp C τ) →
          I15S21SublevelW p Ecan Dcomp C

/-- **Interface I15 (Theorem 13.46) from the transfer bundle and the restated data, every `d`**:
no unit-window decoupling and no dimension hypothesis. -/
theorem i15_holds_s21_sublevelW_xferA (p : Parameters) (xfer : XferS11InputsA p)
    (hin : I15S21SublevelWInputs p) : StrongRigidityStatement p :=
  i15_holds_s21_xferA p xfer fun Ecan hCan hE hNE =>
    ⟨(hin Ecan hCan hE hNE).1, fun Dcomp hD C hopt τ hτ =>
      i15S21_components_of_sublevelW hE.1.le hopt.1 (t21r2_localSublevel p Ecan hCan hE)
        ((hin Ecan hCan hE hNE).2 Dcomp hD C hopt τ hτ)⟩

/-- **The canonical slack density with the window in place of R7** (every `d`): the chain of
`s21_canonicalDensity_actual_annularMetric` with T21-R7W's window. -/
theorem i15w_canonicalDensity_annularMetric (p : Parameters) (hQ : 0 ≤ Q p) (Ecan : Rule p)
    (hEs : Strong p Ecan) {C AH κc δ₀ pH b Λ : ℝ} {ℓ : ℕ} {M' : ℝ≥0∞}
    (hC : 0 < C) (hκc : 0 < κc) (hδ₀ : 0 < δ₀) (hℓ : 0 < ℓ) (hpH : 1 < pH)
    (hL : s21AnnularL p.d pH ≤ ℓ) (hM' : M' < ⊤) (hb : 0 ≤ b)
    (hcapb : 1 + Real.exp (-b) * ((2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3 + 1) *
      (2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3) * (1 + s21RetainedMomentBound p pH ℓ M')).toReal ≤
        Real.exp (pH * (ℓ : ℝ)))
    (hsub : S21LocalSublevelInput p Ecan)
    (hmom : ∀ ρ : ℝ, 0 < ρ → S21ChainCoreMoments p Ecan C κc δ₀ ρ ℓ pH M')
    (hrate : 1 + 2 * p.d * Real.log 64 ≤
      Real.log ((C - C / 2 + κc) / κc) * (1 / 160) - (s21GaussKappa p pH ℓ + 1) / 3)
    (hβ : 1 + 2 * p.d * Real.log 64 + 1 ≤
      2 * Real.log ((C - C / 2 + κc) / κc) / p.ξ.1 - 2 * (Q p + 1) * Real.log 64)
    (hAH : Λ * (1 + (Real.exp (b + Real.log ((C - C / 2 + κc) / κc)) - 1) / (C - C / 2 + κc)) ≤
      AH)
    (hΛ : t21r7wLambda p ≤ Λ) :
    S21CanonicalSlackDensity (normLGFLaw p.d) (fun g => (Ecan g).toExtMetric) (s21Unit p)
      (fun R g => s21Unit p R 0 g) C (C / 2) κc 64 AH := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  have := (s21_normLGFLaw_isLGFPlusCont hd2).1
  have hcomps := s21_coreEnvComponents_versions p Ecan (by linarith : C / 2 < C) hκc hδ₀ hℓ
    (by linarith) (s21RetainedMomentBound_lt_top p pH ℓ hM') hb hcapb hrate hβ hAH
    (i15w_versionInputs hsub hpH hℓ hL hmom) (t21r7w_unitRatioWindow_of_le p hQ hΛ)
  exact s21_canonical_density_of_sites _ _ _ _
    (s21_siteChainDensity_of_coreEnv (normLGFLaw p.d) (fun g => (Ecan g).toExtMetric)
      (s21Unit p) (fun R g => s21Unit p R 0 g) hC (by linarith : C / 2 < C) hκc.le
      (s21_ae_continuous_val p Ecan hEs) (fun r hr z g => s21Unit_pos p hr z g)
      (s21_coreEnvDensity_of_components _ _ _ _ hcomps))

/-- **ASM-6's per-template data in the restated form, with no R7 input**: as
`asm6_i15Sublevel`, with `Λ = t21r7wLambda p` and the canonical slack density from
`i15w_canonicalDensity_annularMetric`. -/
theorem i15w_asm6_i15SublevelW (p : Parameters) (xfer : XferS11InputsA p) (h4 : T21R4Input p)
    (h5 : Asm6TransferCountField p) {Ecan : Rule p}
    (hCan : Canonical p Ecan) (hS : Strong p Ecan) (hN : Normalized Ecan) {Dcomp : Rule p}
    (hD : Strong p Dcomp) {C : ℝ} (hopt : I15OptimalConstant p Ecan Dcomp C) {τ}
    (hτ : 0 < normLGFLaw p.d (i15S21Template p Ecan Dcomp C τ)) :
    I15S21SublevelW p Ecan Dcomp C := by
  have hC : 0 < C := hopt.1
  -- R3
  obtain ⟨aH₀, pS₀, haH₀, hpS₀, hlab⟩ := e24_i15_R3_xferA p xfer hCan hS hD hopt
  -- R6
  obtain ⟨pH, ℓ, hpH, hℓ, hL, κc, hκc, hrate, hβ, hbch⟩ := s21_constants_order_annular p hC
  -- R4, with `δ₀ = 1`
  obtain ⟨M', hM', hmom⟩ :=
    t21r4_chainCoreMoments_canonical p h4 Ecan hCan hS hC hκc 1 ℓ (by linarith : (0 : ℝ) ≤ pH)
  obtain ⟨b, hb, hcapb, hAHch⟩ :=
    hbch (s21RetainedMomentBound p pH ℓ M') (s21RetainedMomentBound_lt_top p pH ℓ hM')
  -- the window threshold in place of R7
  set Λ := t21r7wLambda p
  obtain ⟨AH₁, hAH₁⟩ := hAHch Λ
  -- R5 at a cap above both thresholds and a level below E-24's
  obtain ⟨AH, pStar, hAHge, hpStar, hpStarle, hTC⟩ :=
    h5 Ecan hCan hS hN Dcomp hD C hopt τ hτ κc (max AH₁ (2 * aH₀)) pS₀ hκc hpS₀
  have hAH : Λ * (1 + (Real.exp (b + Real.log ((C - C / 2 + κc) / κc)) - 1) /
      (C - C / 2 + κc)) ≤ AH := hAH₁ AH ((le_max_left _ _).trans hAHge)
  have hsub := t21r2_localSublevel p Ecan hCan hS
  have hcan := i15w_canonicalDensity_annularMetric p hS.1.le Ecan hS hC hκc one_pos hℓ hpH hL hM'
    hb hcapb hsub hmom hrate hβ hAH le_rfl
  exact ⟨aH₀, AH, pStar, κc, 1, pH, b, Λ, ℓ, M', haH₀,
    (le_max_right _ _).trans hAHge, hpStar, hκc, hlab aH₀ pStar AH haH₀ le_rfl hpStarle,
    one_pos, hℓ, hpH, hL, hM', hb, hcapb, hmom, hrate, hβ, hAH, le_rfl, hTC hcan⟩

/-- **Theorem 1.2's field `strongRigidity` (I15) without the R7 field**: from the A-form transfer
bundle, `UniformEstimates`, T21-R4's named input and the per-template R5 input only
(`asm6_strongRigidity` minus `Asm6UnitWindowField`), every `d ≥ 3`. -/
theorem i15w_asm6_strongRigidity (p : Parameters) (xfer : XferS11InputsA p)
    (est : UniformEstimates p) (h4 : T21R4Input p) (h5 : Asm6TransferCountField p) :
    StrongRigidityStatement p :=
  i15_holds_s21_sublevelW_xferA p xfer fun Ecan hCan hS hN =>
    ⟨S14.i15_R1_of_fineEdge p (S14.s10l_i15_powerFineEdgeA6 p xfer est)
        (Bridges.i15_hloc_strong p) Ecan hCan hS hN,
      fun _ hD _ hopt _ hτ => i15w_asm6_i15SublevelW p xfer h4 h5 hCan hS hN hD hopt hτ⟩

/-- `asm6_strongRigidity`'s R7 field is implied outright for the restated route: the strong
rigidity statement from ASM-6's inputs holds whatever `Asm6UnitWindowField` says. -/
theorem i15w_asm6_strongRigidity_of_asm6 (p : Parameters) (xfer : XferS11InputsA p)
    (est : UniformEstimates p) (h4 : T21R4Input p) (h5 : Asm6TransferCountField p)
    (_h7 : Asm6UnitWindowField p) : StrongRigidityStatement p :=
  i15w_asm6_strongRigidity p xfer est h4 h5

end PositiveQMetric.Interfaces

#print axioms PositiveQMetric.Interfaces.i15S21_components_of_sublevelW
#print axioms PositiveQMetric.Interfaces.i15_holds_s21_sublevelW_xferA
#print axioms PositiveQMetric.Interfaces.i15w_canonicalDensity_annularMetric
#print axioms PositiveQMetric.Interfaces.i15w_asm6_i15SublevelW
#print axioms PositiveQMetric.Interfaces.i15w_asm6_strongRigidity
