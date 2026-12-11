import PositiveQMetric.S21.T21R5R4A
import PositiveQMetric.S21.T21R5R4Profile
import PositiveQMetric.S21.B_EventShift2
import PositiveQMetric.S20.B_Inputs

/-!
# R5-F3Bundle: field 3's complete retype (QAUDIT-9 §G, ruling Q39), with T2's attachment retype

`T21R5InputR4` is `T21R5InputR3` with every retype of QAUDIT-9 §G2 and T2's attachment retype:

* **F3-U** (§G2.1): `V_i ⊆ U_i`, `U₁ ⊆ {ρ ≤ γ₁}`, `U₂ ⊆ {γ₂ ≤ ρ}` replace the collars' `γ`-clauses;
* **T2** (`S21/T21R5R3Attach.lean`, orchestrator addendum item 1): the attachment conjuncts are
  `T21R5MenuInput` of `T21R5MidContact` (T2's, verbatim);
* **R1′** (§G2.2): the middle shell `γ₁ < r₁ < r₂ < γ₂` is quantified with `ℓ₀, ρm`, and the output map's
  premise is `T21R5SaBinDataM`;
* **R4** (§G2.3): a profile shape `P : T21R5ProfileShape p.d` (repaired, `S21/T21R5R4Profile.lean`) and
  the certificate constants before `Work`, and the clause `hcert` after `∃ Work`;
* **R5 + R3c** (§G2.4–2.5): the field-level event `T21R5cFieldData.event'` (shell contract + own-region
  charge, `s21BOutputEvent'` of `S21/B_EventShell.lean`), `T21R5cShiftRest'` (charged visited count)
  and `T21R5cSubsetRest'` (thin-shell contract instead of the restoration clause).

**Why there is no bridge `T21R5InputR4 → T21R5InputR3` (or `→ T21R5InputR3A`).** R1′ makes the
output map's premise *stronger* (`T21R5SaBinDataM → T21R5cBinData`, not conversely), so R4's `hmap`
asks *less* than R3's and dropping `hcert` does not give R3's `hmap`. The consumer is re-run instead
on the event with the minimizer and the shell (`T21R5cShellNMM`, `S21/T21R5R4M.lean`; T2's chain in
`S21/T21R5R4A.lean`): `T21R5InputR4 → T21R5InputR3AM` (drop `hcert`, the shape and its constants;
F3-U gives the old collar clauses) and `t21r5_transferCountDataR3AM`. Named target:
`t21r5_transferCountDataR4`, with the conclusion of `t21r5_transferCountDataR3` (verbatim).
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S15 S19 LQGMetric.MetricGeometry
open HigherDimLQGMetric.DGZ (linfDist)

/-! ### The label certificate (R4, QAUDIT-9 §G2.3; clause (a) on the inner annulus) -/

/-- **The label certificate at `(z, j)` in the field `g`** (QAUDIT-9 §G2.3, the paper's local events
of a label): (a) the lower crossing of the profile's **inner** annulus `{ρ₁' ≤ ‖·−z‖_∞/64^j ≤ ρ₂'}`
(quantile `aG`; repair: §G2.3 states it on `(ρ₁, ρ₂)`, but the gain uses the annulus where
`prof ≥ c₀`); (b) Lemma 13.36–13.37's thin-shell contract with the discounted series at most `Hr`
(R3c's `S21BShellContract`, shells `64^j · Rsh k`, arm charge `εA`, `qR = εA/(cR + εA)`);
(c) Prop. 13.42's chronological contract for the label's profile on its working ball
`{‖·−z‖_∞ < 4·64^j}` with path buffer `U_c = {64^j < ‖·−z‖_∞ < 15/4·64^j}`, active ratio `c₁`,
threshold `b₀·s_j`, inactive cost `ε₀·s_j`, where `s_j = s21Unit p (64^j) z g`. -/
def T21R5LabelCert (p : Parameters) (P : T21R5ProfileShape p.d) (D E : ExtMetric (Space p.d))
    (g : Distribution p.d) (aG εA cR qR Hr c₁ b₀ ε₀ : ℝ) (Rsh : ℕ → ℝ) (z : Space p.d) (j : ℤ) :
    Prop :=
  (∀ x y : Space p.d, cubicalRadius (x - z) ≤ P.ρ₁' * (64 : ℝ) ^ j →
      P.ρ₂' * (64 : ℝ) ^ j ≤ cubicalRadius (y - z) →
      ENNReal.ofReal (aG * s21Unit p ((64 : ℝ) ^ j) z g) ≤ E (x, y)) ∧
  S21BShellContract D E z (fun k => (64 : ℝ) ^ j * Rsh k) εA (s21Unit p ((64 : ℝ) ^ j) z g) qR Hr ∧
  S20.ChronologicalContract E D (fun _ => 1) (P.atLabel z j)
    {y | (64 : ℝ) ^ j < cubicalRadius (y - z) ∧ cubicalRadius (y - z) < 15 / 4 * (64 : ℝ) ^ j}
    {y | cubicalRadius (y - z) < 4 * (64 : ℝ) ^ j} c₁ (b₀ * s21Unit p ((64 : ℝ) ^ j) z g)
    (ε₀ * s21Unit p ((64 : ℝ) ^ j) z g)

/-! ### The bundle -/

open Classical in
/-- **The tail of `T21R5InputR4`** (`T21R5R3TailM`, i.e. T2's tail with R1′, plus R4's clause
`hcert`: every working label carries the certificate `T21R5LabelCert` at the shape `P` and the
constants fixed before `Work`). -/
def T21R5R4Tail (p : Parameters) (Ecan Dcomp : Rule p) (C AH γ₁ γ₂ : ℝ)
    (V₁ V₂ U₁ U₂ : Set (Space p.d)) (κ lam a bexp : ℝ)
    (P : T21R5ProfileShape p.d) (aG εA cR qR Hr c₁ b₀ ε₀ : ℝ) (Rsh : ℕ → ℝ) : Prop :=
  ∀ (ℓ₀ ρm Ecost r₁ r₂ : ℝ) (W₁ W₂ : ℝ → Finset (Fin p.d → ℚ)), 0 < ℓ₀ → 0 < ρm →
    γ₁ < r₁ → r₁ < r₂ → r₂ < γ₂ →
    ∃ (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ) (Jf : ℝ → Set ℤ) (εS : ℝ),
      0 < εS ∧ T21R5DenseWorkingAt (normLGFLaw p.d) Work G 1 ∧
      -- R4 (QAUDIT-9 §G2.3): every working label carries the certificate at the fixed shape `P`
      (∀ g z j, Work g z j → T21R5LabelCert p P (Dcomp g).toExtMetric (Ecan g).toExtMetric g
        aG εA cR qR Hr c₁ b₀ ε₀ Rsh z j) ∧
      (∀ ε : ℝ, 0 < ε → ε < 1 / 64 → Jf ε ⊆ HigherDimLQGMetric.scaleWin ε 1 ∧ Jf ε ⊆ G ∧
        (1 / 4 : ℝ) * (HigherDimLQGMetric.scaleWin ε 1).ncard < (Jf ε).ncard) ∧
      (∀ g z j, Work g z j → z ∈ (gridIndex p.d (⌈4 / ((64 : ℝ) ^ j / 4)⌉₊ + 1)).image
        (gridPoint ((64 : ℝ) ^ j / 4))) ∧
      (∀ ηU : ℝ, 0 < ηU → ∃ εU : ℝ, 0 < εU ∧ ∀ ε ∈ Ioo 0 εU, normLGFLaw p.d
        {g | ¬ S21UpperEnv p (Ecan g).toExtMetric g (Work g) C κ lam a ρm (Jf ε)} ≤
          ENNReal.ofReal ηU) ∧
      ∃ (r k : ℕ)
        (Ev : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × ℤ → Finset (Space p.d) → Set (DistRd p.d))
        (F : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × ℤ → Finset (Space p.d) → C(Space p.d, ℝ))
        (M α H K κ₂ : ℝ), 1 ≤ k ∧ 0 < α ∧ α < 1 ∧ 0 ≤ K ∧ 0 ≤ κ₂ ∧ (37 : ℝ) ^ p.d ≤ H ∧
        0 ≤ α * κ₂ * (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) -
          2 * (p.d : ℝ) * (1 - α) ∧
        Ecost < (α * κ₂ * (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) -
          2 * (p.d : ℝ) * (1 - α)) * (r : ℝ) ∧
        -- SV-21.10–.13: the output map on the full bin data (T21-R5c, (13.25) on hand)
        (∀ ε ∈ Ioo 0 εS, ∀ g e b (V : Finset (Space p.d)),
          e ∈ W₁ ε ×ˢ W₂ ε →
          b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6))
            (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) ε →
          V ⊆ s21BinUniverse p.d b → 2 * k ≤ V.card →
          T21R5SaBinDataM p (Dcomp g).toExtMetric (Ecan g).toExtMetric g (Work g) C
            (ε ^ bexp / 16) (ε ^ bexp) ℓ₀ AH ρm r₁ r₂ (Jf ε) V₁ V₂ U₁ U₂ e b V →
          ∃ out : Finset (Space p.d) → Finset (Space p.d), ∀ I ∈ V.powersetCard k,
            out I ⊆ I ∧ r ≤ (out I).card ∧ id g ∈ Ev ε e b (out I)) ∧
        -- SV-21.17: null-measurability of the output events
        (∀ ε e b Z, NullMeasurableSet (Ev ε e b Z) ((normLGFLaw p.d).map id)) ∧
        -- SV-21.17: invariance of the output events under the pinning constant
        (∀ ε ∈ Ioo 0 εS, ∀ e ∈ W₁ ε ×ˢ W₂ ε,
          ∀ b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6))
            (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) ε,
          ∀ m ∈ Finset.Icc r k, ∀ᵐ g ∂normLGFLaw p.d,
          ∀ Z ∈ (s21BinUniverse p.d b).powersetCard m,
            (shiftNorm (id g) (F ε e b Z) ∈ Ev ε e b Z ↔
              addFun (id g) (F ε e b Z) ∈ Ev ε e b Z)) ∧
        -- SV-21.17: Cameron–Martin bound of the counting shifts
        (∀ ε e b Z, IsCMBounded (F ε e b Z) M) ∧
        -- SV-21.14–.16: the shifted count
        (∀ ε ∈ Ioo 0 εS, ∀ e ∈ W₁ ε ×ˢ W₂ ε,
          ∀ b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6))
            (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) ε,
          ∀ m ∈ Finset.Icc r k, ∀ᵐ g ∂normLGFLaw p.d,
          ((((s21BinUniverse p.d b).powersetCard m).filter
              (fun Z => addFun (id g) (F ε e b Z) ∈ Ev ε e b Z)).card : ℝ) ≤
            K * ((2 : ℝ)⁻¹ ^ b.1) ^ (-((m : ℝ) - ⌈κ₂ * m⌉₊)))

open Classical in
/-- **Field 3's transfer-count bundle after QAUDIT-9 §G (ruling Q39), with T2's attachment
retype**: `T21R5InputR3A`'s geometry with F3-U (buffers inside the collar bands), T2's attachment
conjuncts (`T21R5MenuInput` of `T21R5MidContact`) verbatim, the profile shape `P` and the
certificate constants (R4) before the tail, and the tail `T21R5R4Tail` (R1′ + `hcert`). -/
def T21R5InputR4 (p : Parameters) (Ecan Dcomp : Rule p) (C AH : ℝ) : Prop :=
  ∃ (β₁ β₁' β₂ β₂' γ₁ γ₂ : ℝ) (V₁ V₂ U₁ U₂ : Set (Space p.d)) (κ lam a bexp : ℝ)
    (P : T21R5ProfileShape p.d) (aG εA cR qR Hr c₁ b₀ ε₀ : ℝ) (Rsh : ℕ → ℝ),
    1 ≤ β₁ ∧ β₁ < β₁' ∧ β₁' < β₂ ∧ β₂ < β₂' ∧ β₂' ≤ 2 ∧ 0 < γ₁ ∧ γ₁ < γ₂ ∧
    (∀ x : Space p.d, β₁ * 1 ≤ cubicalRadius (x - 0) → cubicalRadius (x - 0) ≤ β₁' * 1 →
      x ∈ V₁) ∧
    (∀ x : Space p.d, β₂ * 1 ≤ cubicalRadius (x - 0) → cubicalRadius (x - 0) ≤ β₂' * 1 →
      x ∈ V₂) ∧
    -- F3-U (QAUDIT-9 §G2.1): the buffers inside the collar bands
    V₁ ⊆ U₁ ∧ V₂ ⊆ U₂ ∧
    (∀ x ∈ U₁, cubicalRadius (x - 0) ≤ γ₁ * 1) ∧
    (∀ x ∈ U₂, γ₂ * 1 ≤ cubicalRadius (x - 0)) ∧
    IsCompact V₁ ∧ IsCompact V₂ ∧ IsCompact U₁ ∧ IsCompact U₂ ∧
    V₁ ⊆ cappedConstraint 0 1 ∧ V₂ ⊆ cappedConstraint 0 1 ∧
    U₁ ⊆ cappedConstraint 0 1 ∧ U₂ ⊆ cappedConstraint 0 1 ∧
    1 ≤ bexp ∧ 0 < κ ∧ 1 < lam ∧ 0 < a ∧
    -- R4 (QAUDIT-9 §G2.3): the certificate's constants
    0 < aG ∧ 0 < εA ∧ 0 < cR ∧ cR < C ∧ qR = εA / (cR + εA) ∧ 0 ≤ Hr ∧ 0 ≤ c₁ ∧ c₁ < C ∧
    0 < b₀ ∧ 0 ≤ ε₀ ∧ StrictMono Rsh ∧ (∀ k, 3 < Rsh k ∧ Rsh k < 15 / 4) ∧
    -- T2: polynomial `Ecan`-menus for the one-path two-sided good contacts of each collar
    T21R5MenuInput (normLGFLaw p.d) (fun ω => (Ecan ω).toExtMetric) U₁ (s21Unit p 1 0)
      (fun ω x => T21R5MidContact (Dcomp ω).toExtMetric (Ecan ω).toExtMetric 1 C
        (AH * s21Unit p 1 0 ω) V₁ x) ∧
    T21R5MenuInput (normLGFLaw p.d) (fun ω => (Ecan ω).toExtMetric) U₂ (s21Unit p 1 0)
      (fun ω x => T21R5MidContact (Dcomp ω).toExtMetric (Ecan ω).toExtMetric 1 C
        (AH * s21Unit p 1 0 ω) V₂ x) ∧
    T21R5R4Tail p Ecan Dcomp C AH γ₁ γ₂ V₁ V₂ U₁ U₂ κ lam a bexp P aG εA cR qR Hr c₁ b₀ ε₀ Rsh

/-! ### The bridge to the re-run consumer and the named target -/

/-- **R4's tail gives the M-tail** (drop `hcert`). -/
theorem t21r5r4_tailM_of_R4Tail {p : Parameters} {Ecan Dcomp : Rule p} {C AH γ₁ γ₂ : ℝ}
    {V₁ V₂ U₁ U₂ : Set (Space p.d)} {κ lam a bexp : ℝ} {P : T21R5ProfileShape p.d}
    {aG εA cR qR Hr c₁ b₀ ε₀ : ℝ} {Rsh : ℕ → ℝ}
    (h : T21R5R4Tail p Ecan Dcomp C AH γ₁ γ₂ V₁ V₂ U₁ U₂ κ lam a bexp P aG εA cR qR Hr c₁ b₀ ε₀
      Rsh) :
    T21R5R3TailM p Ecan Dcomp C AH γ₁ γ₂ V₁ V₂ U₁ U₂ κ lam a bexp := by
  intro ℓ₀ ρm Ecost r₁ r₂ W₁ W₂ hℓ₀ hρm h1 h2 h3
  obtain ⟨Work, G, Jf, εS, hεS, hdense, -, rest⟩ := h ℓ₀ ρm Ecost r₁ r₂ W₁ W₂ hℓ₀ hρm h1 h2 h3
  exact ⟨Work, G, Jf, εS, hεS, hdense, rest⟩

/-- **The bridge `T21R5InputR4 → T21R5InputR3AM`**: drop `hcert`, the shape and its constants; F3-U
gives the collar clauses `V₁ ≤ γ₁`, `γ₂ ≤ V₂` (through `V_i ⊆ U_i`); T2's attachment conjuncts
verbatim. -/
theorem t21r5r4_inputR3AM_of_R4 {p : Parameters} {Ecan Dcomp : Rule p} {C AH : ℝ}
    (h : T21R5InputR4 p Ecan Dcomp C AH) : T21R5InputR3AM p Ecan Dcomp C AH := by
  obtain ⟨β₁, β₁', β₂, β₂', γ₁, γ₂, V₁, V₂, U₁, U₂, κ, lam, a, bexp, P, aG, εA, cR, qR, Hr, c₁,
    b₀, ε₀, Rsh, hβ₁, hβ₁', hβ₁₂, hβ₂, hβ₂', hγ₁, hγ, hV₁, hV₂, hVU₁, hVU₂, hU₁γ, hU₂γ, hV₁c, hV₂c,
    hU₁c, hU₂c, hV₁K, hV₂K, hU₁, hU₂, hbexp, hκ, hlam, ha, -, -, -, -, -, -, -, -, -, -, -, -,
    hatt₁, hatt₂, htail⟩ := h
  exact ⟨β₁, β₁', β₂, β₂', γ₁, γ₂, V₁, V₂, U₁, U₂, κ, lam, a, bexp, hβ₁, hβ₁', hβ₁₂, hβ₂, hβ₂',
    hγ₁, hγ, hV₁, hV₂, fun x hx => hU₁γ x (hVU₁ hx), fun x hx => hU₂γ x (hVU₂ hx), hV₁c, hV₂c,
    hU₁c, hU₂c, hV₁K, hV₂K, hU₁, hU₂, hbexp, hκ, hlam, ha, hatt₁, hatt₂,
    t21r5r4_tailM_of_R4Tail htail⟩

/-- **Named target: `S21TransferCountData` in IF-15's consumer form from `T21R5InputR4`** (the
conclusion and binders of `t21r5_transferCountDataR3`, verbatim): through
`t21r5r4_inputR3AM_of_R4` and the re-run consumer `t21r5_transferCountDataR3AM`. -/
theorem t21r5_transferCountDataR4 (p : Parameters) (Ecan Dcomp : Rule p) (hE : Strong p Ecan)
    {C AH pStar κc : ℝ} (hC : 0 < C) (hAH : 0 < AH) (hpStar : 0 < pStar) (hκc : 0 ≤ κc)
    (hcomp : ∀ᵐ g ∂normLGFLaw p.d, ∀ x y,
      (Ecan g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp g).toExtMetric (x, y))
    (hcan : S21CanonicalSlackDensity (normLGFLaw p.d) (fun ω => (Ecan ω).toExtMetric)
      (s21Unit p) (fun R g => s21Unit p R 0 g) C (C / 2) κc 64 AH)
    (hin : T21R5InputR4 p Ecan Dcomp C AH) :
    S21TransferCountData (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
      (fun g => (Ecan g).toExtMetric) C 0 1 AH pStar (s21Unit p 1 0) :=
  t21r5_transferCountDataR3AM p Ecan Dcomp hE hC hAH hpStar hκc hcomp hcan
    (t21r5r4_inputR3AM_of_R4 hin)

/-! ### T2's discharge of the attachment conjuncts, for `T21R5InputR4` -/

/-- **T2 discharges both attachment conjuncts of `T21R5InputR4` at band collars** (copy of
`t2att_inputR3A_of_tail_bands` with F3-U): collars `V_i = {β_i ≤ ρ ≤ β_i'}` and buffer bands
`U_i = {a_i ≤ ρ ≤ b_i}` with `65/64 ≤ β₁`, `a₁ < β₁ < β₁' < b₁ ≤ γ₁ < γ₂ ≤ a₂ < β₂ < β₂' < b₂`,
`β₂' ≤ 127/64`, `1/4 ≤ a₁`, `b₂ ≤ 4` (F3-U: `b₁ ≤ γ₁`, `γ₂ ≤ a₂`); the attachment conjuncts by
`t2att_midMenuInput_band` (T2), so the bundle follows from its tail, the shape and its constants. -/
theorem t21r5r4_inputR4_of_tail_bands (p : Parameters) {Ecan Dcomp : Rule p}
    (hcan : Canonical p Ecan) (hE : Strong p Ecan) {C AH : ℝ} (hC : 0 < C)
    (hcomp : ∀ᵐ g ∂normLGFLaw p.d, ∀ x y,
      (Ecan g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp g).toExtMetric (x, y))
    {β₁ β₁' β₂ β₂' γ₁ γ₂ a₁ b₁ a₂ b₂ : ℝ} (h65 : 65 / 64 ≤ β₁) (hβ₁ : β₁ < β₁')
    (hβ₁b : β₁' < b₁) (hb₁γ : b₁ ≤ γ₁) (hγ : γ₁ < γ₂) (hγa₂ : γ₂ ≤ a₂) (ha₂β : a₂ < β₂)
    (hβ₂ : β₂ < β₂') (h127 : β₂' ≤ 127 / 64) (ha₁ : 1 / 4 ≤ a₁) (ha₁β : a₁ < β₁)
    (hb₂β : β₂' < b₂) (hb₂ : b₂ ≤ 4)
    {κ lam a bexp : ℝ} (hbexp : 1 ≤ bexp) (hκ : 0 < κ) (hlam : 1 < lam) (ha : 0 < a)
    (P : T21R5ProfileShape p.d) {aG εA cR qR Hr c₁ b₀ ε₀ : ℝ} {Rsh : ℕ → ℝ}
    (haG : 0 < aG) (hεA : 0 < εA) (hcR : 0 < cR) (hcRC : cR < C) (hqR : qR = εA / (cR + εA))
    (hHr : 0 ≤ Hr) (hc₁ : 0 ≤ c₁) (hc₁C : c₁ < C) (hb₀ : 0 < b₀) (hε₀ : 0 ≤ ε₀)
    (hRsh : StrictMono Rsh) (hRsh' : ∀ k, 3 < Rsh k ∧ Rsh k < 15 / 4)
    (htail : T21R5R4Tail p Ecan Dcomp C AH γ₁ γ₂ (t2attBand p.d β₁ β₁') (t2attBand p.d β₂ β₂')
      (t2attBand p.d a₁ b₁) (t2attBand p.d a₂ b₂) κ lam a bexp P aG εA cR qR Hr c₁ b₀ ε₀ Rsh) :
    T21R5InputR4 p Ecan Dcomp C AH := by
  refine ⟨β₁, β₁', β₂, β₂', γ₁, γ₂, t2attBand p.d β₁ β₁', t2attBand p.d β₂ β₂',
    t2attBand p.d a₁ b₁, t2attBand p.d a₂ b₂, κ, lam, a, bexp, P, aG, εA, cR, qR, Hr, c₁, b₀, ε₀,
    Rsh, by linarith, hβ₁, by linarith, hβ₂, by linarith, by linarith, hγ, ?_, ?_, ?_, ?_, ?_, ?_,
    t2att_band_isCompact (by linarith) (by linarith),
    t2att_band_isCompact (by linarith) (by linarith),
    t2att_band_isCompact ha₁ (by linarith), t2att_band_isCompact (by linarith) hb₂, ?_, ?_, ?_, ?_,
    hbexp, hκ, hlam, ha, haG, hεA, hcR, hcRC, hqR, hHr, hc₁, hc₁C, hb₀, hε₀, hRsh, hRsh',
    t2att_midMenuInput_band p hcan hE hC hcomp ha₁ ha₁β h65 hβ₁.le (by linarith) hβ₁b
      (by linarith),
    t2att_midMenuInput_band p hcan hE hC hcomp (by linarith) ha₂β (by linarith) hβ₂.le h127 hb₂β
      hb₂,
    htail⟩
  · intro x h1 h2; exact ⟨by linarith, by linarith⟩
  · intro x h1 h2; exact ⟨by linarith, by linarith⟩
  · intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro x hx; linarith [hx.2]
  · intro x hx; linarith [hx.1]
  · intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- **Probe (F3-U is compatible with T2's collars)**: T2's fixed collars `t2attV_i` and buffers
`t2attU_i` (`γ₁ = 23/16`, `γ₂ = 25/16`) satisfy F3-U, so the bundle follows from its tail there. -/
theorem t21r5r4_inputR4_of_tail (p : Parameters) {Ecan Dcomp : Rule p}
    (hcan : Canonical p Ecan) (hE : Strong p Ecan) {C AH : ℝ} (hC : 0 < C)
    (hcomp : ∀ᵐ g ∂normLGFLaw p.d, ∀ x y,
      (Ecan g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp g).toExtMetric (x, y))
    {κ lam a bexp : ℝ} (hbexp : 1 ≤ bexp) (hκ : 0 < κ) (hlam : 1 < lam) (ha : 0 < a)
    (P : T21R5ProfileShape p.d) {aG εA cR qR Hr c₁ b₀ ε₀ : ℝ} {Rsh : ℕ → ℝ}
    (haG : 0 < aG) (hεA : 0 < εA) (hcR : 0 < cR) (hcRC : cR < C) (hqR : qR = εA / (cR + εA))
    (hHr : 0 ≤ Hr) (hc₁ : 0 ≤ c₁) (hc₁C : c₁ < C) (hb₀ : 0 < b₀) (hε₀ : 0 ≤ ε₀)
    (hRsh : StrictMono Rsh) (hRsh' : ∀ k, 3 < Rsh k ∧ Rsh k < 15 / 4)
    (htail : T21R5R4Tail p Ecan Dcomp C AH (23 / 16) (25 / 16) (t2attV₁ p.d) (t2attV₂ p.d)
      (t2attU₁ p.d) (t2attU₂ p.d) κ lam a bexp P aG εA cR qR Hr c₁ b₀ ε₀ Rsh) :
    T21R5InputR4 p Ecan Dcomp C AH :=
  t21r5r4_inputR4_of_tail_bands p hcan hE hC hcomp (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbexp hκ hlam ha P haG hεA hcR hcRC
    hqR hHr hc₁ hc₁C hb₀ hε₀ hRsh hRsh' htail

/-! ### The field-level retypes (R5 + R3c) -/

/-- **The coloured output event with the shell contract and the own-region charge** (R3c + R5;
copy of `T21R5cFieldData.event`, `S21/T21R5c.lean:1270`): the labels are the sites (`zc = id`),
with shells `Rsh j`, radii `rad j`, charge annulus `(ρ₁, ρ₂)` and charge constant `aD`. -/
def T21R5cFieldData.event' {d : ℕ} (X : T21R5cFieldData d) (C c₁ b₀ q κ cR εA qR Hr : ℝ)
    (Rsh : Space d → ℕ → ℝ) (rad : Space d → ℝ) (ρ₁ ρ₂ aD : ℝ)
    (Z : Finset (Space d)) : Set (DistRd d) :=
  {G | (∃ c, ∀ x ∈ Z, X.col x = c) ∧
    G ∈ s21BOutputEvent' X.Dm X.Em X.Dz X.K X.K₁f X.K₂f X.Sf X.sf X.ξ C c₁ b₀ X.gain q X.δ κ cR
      εA qR Hr X.f X.R id Rsh rad ρ₁ ρ₂ aD Z}

open Classical in
/-- **`T21R5cShiftRest` with the charged visited count** (R5; copy, `S21/T21R5c.lean:1317`): the
hypothesis is on the retyped event, and only the visited labels that pay their own-region
`D_h`-crossing are counted. -/
def T21R5cShiftRest' {d : ℕ} (X : T21R5cFieldData d) (C c₁ b₀ q κ cR εA qR Hr AV : ℝ)
    (Rsh : Space d → ℕ → ℝ) (rad : Space d → ℝ) (ρ₁ ρ₂ aD : ℝ)
    (U : Finset (Space d)) (h : DistRd d) : Prop :=
  Continuous (X.Em h).val ∧
  (∀ Z ⊆ U, (∃ c, ∀ x ∈ Z, X.col x = c) →
    X.K₁f (addFun h (X.Fz Z)) = X.K₁f h ∧ X.K₂f (addFun h (X.Fz Z)) = X.K₂f h) ∧
  ((∃ Z ⊆ U, Z.Nonempty ∧
      addFun h (X.Fz Z) ∈ X.event' C c₁ b₀ q κ cR εA qR Hr Rsh rad ρ₁ ρ₂ aD Z) →
  ∃ O : OriginalPath (X.Dm h),
    O.duration = (s21SetDist (X.Dm h) X.K (X.K₁f h) (X.K₂f h)).toReal ∧ 0 < O.duration ∧
    (∀ t ∈ Icc (0 : ℝ) O.duration, O.curve t ∈ X.K) ∧ O.curve 0 ∈ X.K₁f h ∧
    O.curve O.duration ∈ X.K₂f h ∧
    ((U.filter fun i => (∃ t ∈ Icc (0 : ℝ) O.duration, 0 < X.f i (O.curve t)) ∧
        S21BOwnCharge (X.Dm h) i (rad i) ρ₁ ρ₂ (aD * q * X.Sf h) (X.R i)).card : ℝ) ≤ AV / q)

open Classical in
/-- **`T21R5cSubsetRest` with R3c** (copy, `S21/T21R5c.lean:1767`): the restoration conjunct (for
every subset, every minimizer and every label) is replaced by each label's thin-shell contract at
`g` (certificate clause (b)). -/
def T21R5cSubsetRest' {d : ℕ} (X : T21R5cFieldData d) (q cR εA qR Hr ε₀ c₁ b₀ : ℝ)
    (Rsh : Space d → ℕ → ℝ) (g : DistRd d) (I : Finset (Space d)) : Prop :=
  Continuous (X.Dm g).val ∧ ∀ hw : ∀ J, Continuous (s21DiscountWeight X.ξ X.f J ∘ (X.Dm g).val),
    IsClosed (X.K₁f g) ∧ IsClosed (X.K₂f g) ∧
    s21DiscountedDist (X.Dm g) X.ξ X.f X.K (X.K₁f g) (X.K₂f g) ∅ < ⊤ ∧
    (s21DiscountedDist (X.Dm g) X.ξ X.f X.K (X.K₁f g) (X.K₂f g) I).toReal ≤
      (s21SetDist (X.Dm g) X.K (X.K₁f g) (X.K₂f g)).toReal - X.gain * I.card * q * X.Sf g ∧
    (∀ Z ⊆ I, 0 < (s21DiscountedDist (X.Dm g) X.ξ X.f X.K (X.K₁f g) (X.K₂f g) Z).toReal) ∧
    -- R3c (QAUDIT-9 §G2.5): the labels' thin-shell contracts replace the restoration clause
    (∀ j ∈ I, S21BShellContract (X.Dm g) (X.Em g) j (Rsh j) εA (X.sf j g) qR Hr) ∧
    (∀ Z ⊆ I, ∀ O : OriginalPath
        ((X.Dm g).weighted (s21DiscountWeight X.ξ X.f Z) (hw Z) (fun _ => Real.exp_pos _)),
      (∀ t ∈ Icc (0 : ℝ) O.duration, O.curve t ∈ X.K) → O.curve 0 ∈ X.K₁f g →
      O.curve O.duration ∈ X.K₂f g →
      ∀ j ∈ Z \ s21BActiveSet (X.Em g) X.ξ c₁ (b₀ * q * X.Sf g) X.f X.R Z O.curve O.duration,
        ∀ hy : HybridCurve O (X.Em g), hy.Fresh (X.R j) →
          S21_11FreshContactsInput (X.Em g) hy.curve O.duration ε₀ (X.sf j g) (X.R j)
            (s21BSupp X.f j))

open Classical in
/-- **The zone of a bin** (QAUDIT-9 §G2.3): the sites of the bin's universe whose working ball
`{‖·−i‖_∞ < 4·64^{b.2}}` lies in the transfer's middle shell `{r₁ < ‖·‖_∞ < r₂}`. -/
noncomputable def t21r5r4Zone (p : Parameters) (r₁ r₂ : ℝ) (b : ℕ × ℤ) : Finset (Space p.d) :=
  (s21BinUniverse p.d b).filter fun i => ∀ y : Space p.d,
    cubicalRadius (y - i) < 4 * (64 : ℝ) ^ b.2 →
      r₁ < cubicalRadius (y - 0) ∧ cubicalRadius (y - 0) < r₂

open Classical in
/-- **`T21R5cFieldInputs` with QAUDIT-9 §G** (copy, `S21/T21R5c.lean:2157`): the shell `(r₁, r₂)`, the
shape `P` and the certificate constants `aG εA cR qR Hr c₁ b₀ ε₀ Rsh` are parameters (no longer
existential); new existential `aD > 0` (the charge constant); the output events are `event'` at
shells `64^{b.2}·Rsh k`, radius `64^{b.2}` and the certificate's annulus `(ρ₁', ρ₂')`; the profiles and
regions are the shape's on the zone and `0`, `∅` off it; `rad j = 64^{b.2}`; SV-21.14 is
`T21R5cShiftRest'` (charged count); the insertion clause has the premise `T21R5SaBinDataM` (R1′) and
the conclusion `T21R5cSubsetRest'` (R3c). -/
def T21R5cFieldInputsR4 (p : Parameters) (Ecan Dcomp : Rule p) (C AH κ lam bexp ℓ₀ ρm r₁ r₂ : ℝ)
    (W₁ W₂ : ℝ → Finset (Fin p.d → ℚ)) (V₁ V₂ U₁ U₂ : Set (Space p.d))
    (Work : Distribution p.d → Space p.d → ℤ → Prop) (Jf : ℝ → Set ℤ) (εS : ℝ)
    (P : T21R5ProfileShape p.d) (aG εA cR qR Hr c₁ b₀ ε₀ : ℝ) (Rsh : ℕ → ℝ) : Prop :=
  ∃ (X : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × ℤ → T21R5cFieldData p.d)
    (m : ℕ) (AV gain aD : ℝ),
    0 < C ∧ 0 ≤ c₁ ∧ c₁ < C ∧ 0 < cR ∧ cR < C ∧ qR < 1 ∧ 0 ≤ Hr ∧ 0 < b₀ ∧
    0 < gain ∧ C * gain ≤ 1 + (1 - qR) * Hr ∧ 0 ≤ AV ∧ 0 ≤ ε₀ ∧ ε₀ < C * gain / 16 ∧
    0 < aG ∧ 0 < aD ∧
    -- the error exponent beats the bins: `δ/q ≤ 2 εS^(bexp - B₀)` (`t21r5c_error_le`)
    0 ≤ 2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6) ∧
    2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6) ≤ bexp ∧ εS ≤ 1 ∧
    2 * εS ^ (bexp - (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6))) ≤ min 1 (C * gain / 4) ∧
    (∀ ε e b Z, NullMeasurableSet ((X ε e b).N ∪ (X ε e b).event' C c₁ b₀ ((2 : ℝ)⁻¹ ^ b.1)
      (C * gain / (4 * (1 + (1 - qR) * Hr))) cR εA qR Hr (fun _ k => (64 : ℝ) ^ b.2 * Rsh k)
      (fun _ => (64 : ℝ) ^ b.2) P.ρ₁' P.ρ₂' aD Z) ((normLGFLaw p.d).map id)) ∧
    -- the profiles: continuous and uniformly Cameron–Martin bounded; the shifts are their sums
    (∃ M₁, 0 ≤ M₁ ∧ ∀ ε e b i, Continuous ((X ε e b).f i) ∧ IsCMBounded ((X ε e b).f i) M₁) ∧
    (∀ ε e b Z x, (X ε e b).Fz Z x = ∑ i ∈ Z, (X ε e b).f i x) ∧
    ∀ ε ∈ Ioo 0 εS, ∀ e ∈ W₁ ε ×ˢ W₂ ε,
      ∀ b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6))
        (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) ε,
      -- the data at every field are the rules' endpoint problem
      (∀ G, (X ε e b).Dm G = (Dcomp G).toExtMetric) ∧
      (∀ G, (X ε e b).Em G = (Ecan G).toExtMetric) ∧
      (X ε e b).K = cappedConstraint (0 : Space p.d) 1 ∧
      (∀ G, (X ε e b).K₁f G = s21EndpointSet (Ecan G).toExtMetric V₁ U₁
        (HigherDimLFPP.ratPt e.1) (ε ^ bexp / 16 * s21Unit p 1 0 G)) ∧
      (∀ G, (X ε e b).K₂f G = s21EndpointSet (Ecan G).toExtMetric V₂ U₂
        (HigherDimLFPP.ratPt e.2) (ε ^ bexp / 16 * s21Unit p 1 0 G)) ∧
      (∀ G, (X ε e b).Sf G = s21Unit p 1 0 G) ∧ (X ε e b).δ = ε ^ bexp ∧
      (X ε e b).gain = gain ∧
      -- R4 (QAUDIT-9 §G2.3): the step data are tied to the shape on the zone
      (∀ i, (X ε e b).f i =
        if i ∈ t21r5r4Zone p r₁ r₂ b then P.atLabel i b.2 else fun _ => 0) ∧
      (∀ i, (X ε e b).R i = if i ∈ t21r5r4Zone p r₁ r₂ b then
        {y | cubicalRadius (y - i) < 4 * (64 : ℝ) ^ b.2} else ∅) ∧
      (∀ Z G, (X ε e b).Dz Z G = (Dcomp (addFun G (-(X ε e b).Fz Z))).toExtMetric) ∧
      -- the deterministic hypotheses of the shifted count
      (∀ i x, 0 ≤ (X ε e b).f i x) ∧ (∀ i, s21BSupp (X ε e b).f i ⊆ (X ε e b).R i) ∧
      (∀ i ∈ s21BinUniverse p.d b, (X ε e b).R i ⊆ (X ε e b).K) ∧
      -- the colours are the grid residues mod `m+1`; each region is near its label
      (X ε e b).col = t21r5cGridCol p.d m ((64 : ℝ) ^ b.2 / 4) ∧
      (∀ i ∈ s21BinUniverse p.d b, ∀ y ∈ (X ε e b).R i, ∀ l,
        |y l - i l| < (m + 1) * ((64 : ℝ) ^ b.2 / 4) / 2) ∧
      -- the rules' exponent
      (X ε e b).ξ = p.ξ.1 ∧
      -- SV-21.14 (beyond what the rules supply) and the visited count, almost surely
      (∀ᵐ h ∂normLGFLaw p.d,
        T21R5cShiftRest' (X ε e b) C c₁ b₀ ((2 : ℝ)⁻¹ ^ b.1) (C * gain / (4 * (1 + (1 - qR) * Hr)))
          cR εA qR Hr AV (fun _ k => (64 : ℝ) ^ b.2 * Rsh k) (fun _ => (64 : ℝ) ^ b.2) P.ρ₁' P.ρ₂'
          aD (s21BinUniverse p.d b) h) ∧
      -- the exceptional set is null; the shifts have zero unit-sphere mean
      normLGFLaw p.d (X ε e b).N = 0 ∧
      (∀ Z ⊆ s21BinUniverse p.d b, ∫ u, (X ε e b).Fz Z u ∂(unitSphereProb p.d) = 0) ∧
      -- the local units are sphere units capped at `2qS`; monochromatic shifts have zero mean on
      -- the spheres
      -- (QAUDIT-9 §G2.3, §G3: `rad j = 64^{b.2}`)
      ((∀ j G, (X ε e b).sf j G =
          min (s21Unit p ((64 : ℝ) ^ b.2) j G) (2 * (2 : ℝ)⁻¹ ^ b.1 * s21Unit p 1 0 G)) ∧
        ∀ Z ⊆ s21BinUniverse p.d b, (∃ c, ∀ x ∈ Z, (X ε e b).col x = c) →
          ∀ j ∈ Z, ∫ u, (X ε e b).Fz Z (j + (64 : ℝ) ^ b.2 • u) ∂(unitSphereProb p.d) = 0) ∧
      -- SV-21.10–.13's lower-count inputs on the full bin data, except (13.38)
      (∀ g (V : Finset (Space p.d)), V ⊆ s21BinUniverse p.d b →
        T21R5SaBinDataM p (Dcomp g).toExtMetric (Ecan g).toExtMetric g (Work g) C
          (ε ^ bexp / 16) (ε ^ bexp) ℓ₀ AH ρm r₁ r₂ (Jf ε) V₁ V₂ U₁ U₂ e b V →
          id g ∉ (X ε e b).N →
        ∀ I ⊆ V, I.Nonempty → (∃ c, ∀ x ∈ I, (X ε e b).col x = c) →
          T21R5cSubsetRest' (X ε e b) ((2 : ℝ)⁻¹ ^ b.1) cR εA qR Hr ε₀ c₁ b₀
            (fun _ k => (64 : ℝ) ^ b.2 * Rsh k) g I)

/-- **The field-level bridge (R3c)**: at a field `G` with the side conditions of
`s21B_outputEvent_of_shell` (the labels are the sites, `zc = id`), the retyped coloured event lies
in the old one. -/
theorem t21r5r4_event'_subset {d : ℕ} (X : T21R5cFieldData d)
    {C c₁ b₀ q κ cR εA qR Hr ρ₁ ρ₂ aD : ℝ} {Rsh : Space d → ℕ → ℝ} {rad Rinf : Space d → ℝ}
    {Z : Finset (Space d)} {G : DistRd d}
    (hElsc : LowerSemicontinuous (fun p : Space d × Space d => X.Em G p))
    (hs : ∀ j ∈ Z, 0 < X.sf j G) (hεA : 0 < εA) (hc : 0 < cR) (hqR : qR = εA / (cR + εA))
    (hHr : 0 ≤ Hr) (hRsh : ∀ j ∈ Z, StrictMono (Rsh j)) (hRinf : ∀ j ∈ Z, ∀ k, Rsh j k < Rinf j)
    (hwork : ∀ j ∈ Z, ∀ x, Rsh j 0 ≤ linfDist j x → linfDist j x < Rinf j → x ∈ X.R j)
    (hsupp : ∀ j ∈ Z, ∀ x ∈ s21BSupp X.f j, linfDist j x < Rsh j 0)
    (hend : ∀ j ∈ Z, ∀ x ∈ X.K₁f G ∪ X.K₂f G, Rinf j < linfDist j x)
    (h : G ∈ X.event' C c₁ b₀ q κ cR εA qR Hr Rsh rad ρ₁ ρ₂ aD Z) :
    G ∈ X.event C c₁ b₀ q κ cR qR Hr Z :=
  ⟨h.1, s21B_outputEvent_of_shell (Rinf := Rinf) hElsc hs hεA hc hqR hHr hRsh hRinf hwork hsupp
    hend h.2⟩

open Classical in
/-- **R5's direction**: `T21R5cShiftRest'` asks less than `T21R5cShiftRest` wherever the retyped
events lie in the old ones (e.g. by `t21r5r4_event'_subset`): the hypothesis is on a smaller event
and the charged visited labels are among the visited ones. -/
theorem t21r5r4_shiftRest'_of_shiftRest {d : ℕ} (X : T21R5cFieldData d)
    {C c₁ b₀ q κ cR εA qR Hr AV ρ₁ ρ₂ aD : ℝ} {Rsh : Space d → ℕ → ℝ} {rad : Space d → ℝ}
    {U : Finset (Space d)} {h : DistRd d}
    (hev : ∀ Z ⊆ U, X.event' C c₁ b₀ q κ cR εA qR Hr Rsh rad ρ₁ ρ₂ aD Z ⊆
      X.event C c₁ b₀ q κ cR qR Hr Z)
    (hS : T21R5cShiftRest X C c₁ b₀ q κ cR qR Hr AV U h) :
    T21R5cShiftRest' X C c₁ b₀ q κ cR εA qR Hr AV Rsh rad ρ₁ ρ₂ aD U h := by
  obtain ⟨hc, hK, hO⟩ := hS
  refine ⟨hc, hK, fun ⟨Z, hZU, hZne, hZ⟩ => ?_⟩
  obtain ⟨O, h1, h2, h3, h4, h5, hcard⟩ := hO ⟨Z, hZU, hZne, hev Z hZU hZ⟩
  refine ⟨O, h1, h2, h3, h4, h5, le_trans ?_ hcard⟩
  refine Nat.cast_le.mpr (Finset.card_le_card fun i hi => ?_)
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, hi.2.1⟩

/-! ### Probes (QAUDIT-9 §G1's four probes on the new structure) -/

/-- **Vacuity probe (`prof ≡ 0`)**: the zero profile is not a shape (`c₀ > 0` on the inner
annulus), for `d ≥ 1`. -/
theorem t21r5r4_profileShape_prof_ne_zero {d : ℕ} (hd : 1 ≤ d) (P : T21R5ProfileShape d) :
    P.prof ≠ 0 := by
  intro h0
  have hr := t21r5r4_cubicalRadius_smul_single (d := d) ⟨0, hd⟩ P.ρ₁'
  have hρ : 0 < P.ρ₁' := by linarith [P.one_lt, P.lt_inner]
  have := P.lower (P.ρ₁' • EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)) (by rw [hr, abs_of_pos hρ])
    (by rw [hr, abs_of_pos hρ]; exact P.inner_lt.le)
  rw [h0, Pi.zero_apply] at this
  linarith [P.c₀_pos]

/-- **Vacuity probe (`Hr`)**: a certificate forces `1 ≤ Hr` (clause (b);
`s21B_not_shellContract_of_lt_one`), so with dense working labels the bundle's `0 ≤ Hr` is in effect
`1 ≤ Hr`; large `Hr` is tied to the gain in `T21R5cFieldInputs`. -/
theorem t21r5r4_labelCert_one_le_Hr {p : Parameters} {P : T21R5ProfileShape p.d}
    {D E : ExtMetric (Space p.d)} {g : Distribution p.d} {aG εA cR qR Hr c₁ b₀ ε₀ : ℝ}
    {Rsh : ℕ → ℝ} {z : Space p.d} {j : ℤ}
    (h : T21R5LabelCert p P D E g aG εA cR qR Hr c₁ b₀ ε₀ Rsh z j) : 1 ≤ Hr :=
  not_lt.mp fun hlt => s21B_not_shellContract_of_lt_one hlt h.2.1

/-- **Degenerate probe (`Z = ∅`)**: the retyped coloured event and the old one coincide (the shell,
charge and restoration clauses are vacuous). -/
theorem t21r5r4_event'_empty {d : ℕ} (X : T21R5cFieldData d)
    {C c₁ b₀ q κ cR εA qR Hr ρ₁ ρ₂ aD : ℝ} {Rsh : Space d → ℕ → ℝ} {rad : Space d → ℝ} :
    X.event' C c₁ b₀ q κ cR εA qR Hr Rsh rad ρ₁ ρ₂ aD ∅ = X.event C c₁ b₀ q κ cR qR Hr ∅ := by
  ext G
  exact and_congr Iff.rfl s21B_outputPred'_empty_iff

/-- **Quantifier-order probe**: the shape and the certificate constants are fixed before the
transfer's `ℓ₀, ρm, r₁, r₂` and the menus, and those before `Work`; every working label of every field
carries the certificate at that shape. -/
theorem t21r5r4_cert_of_input {p : Parameters} {Ecan Dcomp : Rule p} {C AH : ℝ}
    (h : T21R5InputR4 p Ecan Dcomp C AH) :
    ∃ (P : T21R5ProfileShape p.d) (aG εA cR qR Hr c₁ b₀ ε₀ : ℝ) (Rsh : ℕ → ℝ) (γ₁ γ₂ : ℝ),
      γ₁ < γ₂ ∧ ∀ (ℓ₀ ρm _Ecost r₁ r₂ : ℝ) (_W₁ _W₂ : ℝ → Finset (Fin p.d → ℚ)), 0 < ℓ₀ →
        0 < ρm →
        γ₁ < r₁ → r₁ < r₂ → r₂ < γ₂ →
        ∃ (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ),
          T21R5DenseWorkingAt (normLGFLaw p.d) Work G 1 ∧
          ∀ g z j, Work g z j → T21R5LabelCert p P (Dcomp g).toExtMetric (Ecan g).toExtMetric g
            aG εA cR qR Hr c₁ b₀ ε₀ Rsh z j := by
  obtain ⟨β₁, β₁', β₂, β₂', γ₁, γ₂, V₁, V₂, U₁, U₂, κ, lam, a, bexp, P, aG, εA, cR, qR, Hr, c₁,
    b₀, ε₀, Rsh, -, -, -, -, -, -, hγ, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, htail⟩ := h
  refine ⟨P, aG, εA, cR, qR, Hr, c₁, b₀, ε₀, Rsh, γ₁, γ₂, hγ,
    fun ℓ₀ ρm Ecost r₁ r₂ W₁ W₂ h1 h2 h3 h4 h5 => ?_⟩
  obtain ⟨Work, G, Jf, εS, -, hdense, hcert, -⟩ := htail ℓ₀ ρm Ecost r₁ r₂ W₁ W₂ h1 h2 h3 h4 h5
  exact ⟨Work, G, hdense, hcert⟩

namespace Interfaces

/-- **Field 3's retyped field** (`T21R5InputFieldR3A` with `T21R5InputR4`): for every canonical,
strong, normalized `Ecan`, strong competitor, optimal constant and positive-probability template,
caps `AH` above any threshold at which `T21R5InputR4` holds. -/
def T21R5InputFieldR4 (p : Parameters) : Prop :=
  ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → Normalized Ecan →
    ∀ Dcomp : Rule p, Strong p Dcomp → ∀ C : ℝ, I15OptimalConstant p Ecan Dcomp C →
      ∀ τ, 0 < normLGFLaw p.d (i15S21Template p Ecan Dcomp C τ) →
        ∀ AH₀ : ℝ, ∃ AH : ℝ, AH₀ ≤ AH ∧ 0 < AH ∧ T21R5InputR4 p Ecan Dcomp C AH

/-- The field form of the bridge (`t21r5r4_inputR3AM_of_R4`). -/
theorem t21r5r4_inputFieldR3AM_of_R4 (p : Parameters) (h : T21R5InputFieldR4 p) :
    T21R5InputFieldR3AM p := by
  intro Ecan hCan hE hN Dcomp hD C hopt τ hτ AH₀
  obtain ⟨AH, h1, h2, hin⟩ := h Ecan hCan hE hN Dcomp hD C hopt τ hτ AH₀
  exact ⟨AH, h1, h2, t21r5r4_inputR3AM_of_R4 hin⟩

/-- **The retyped field as `Theorem12OpenInputs6.transferCount`**: `T21R5InputFieldR4` gives
`Asm6TransferCountField` (through `t21r5r4a_asm6TransferCountField`). -/
theorem t21r5r4_asm6TransferCountField (p : Parameters) (h : T21R5InputFieldR4 p) :
    Asm6TransferCountField p :=
  t21r5r4a_asm6TransferCountField p (t21r5r4_inputFieldR3AM_of_R4 p h)

/-- **Field 3 after T2 and QAUDIT-9 §G, at band collars**: what remains of `T21R5InputFieldR4` once T2
has discharged the attachment conjuncts — caps `A_H` above any threshold, band collars and buffers
with F3-U, the shape and the certificate constants, and the tail `T21R5R4Tail` (T3 + T4). -/
def T21R5TailFieldBandsR4 (p : Parameters) : Prop :=
  ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → Normalized Ecan →
    ∀ Dcomp : Rule p, Strong p Dcomp → ∀ C : ℝ, I15OptimalConstant p Ecan Dcomp C →
      ∀ τ, 0 < normLGFLaw p.d (i15S21Template p Ecan Dcomp C τ) →
        ∀ AH₀ : ℝ, ∃ AH : ℝ, AH₀ ≤ AH ∧ 0 < AH ∧
          ∃ (β₁ β₁' β₂ β₂' γ₁ γ₂ a₁ b₁ a₂ b₂ κ lam a bexp : ℝ) (P : T21R5ProfileShape p.d)
            (aG εA cR qR Hr c₁ b₀ ε₀ : ℝ) (Rsh : ℕ → ℝ),
          65 / 64 ≤ β₁ ∧ β₁ < β₁' ∧ β₁' < b₁ ∧ b₁ ≤ γ₁ ∧ γ₁ < γ₂ ∧ γ₂ ≤ a₂ ∧ a₂ < β₂ ∧
          β₂ < β₂' ∧ β₂' ≤ 127 / 64 ∧ 1 / 4 ≤ a₁ ∧ a₁ < β₁ ∧ β₂' < b₂ ∧ b₂ ≤ 4 ∧
          1 ≤ bexp ∧ 0 < κ ∧ 1 < lam ∧ 0 < a ∧
          0 < aG ∧ 0 < εA ∧ 0 < cR ∧ cR < C ∧ qR = εA / (cR + εA) ∧ 0 ≤ Hr ∧ 0 ≤ c₁ ∧ c₁ < C ∧
          0 < b₀ ∧ 0 ≤ ε₀ ∧ StrictMono Rsh ∧ (∀ k, 3 < Rsh k ∧ Rsh k < 15 / 4) ∧
          T21R5R4Tail p Ecan Dcomp C AH γ₁ γ₂ (t2attBand p.d β₁ β₁') (t2attBand p.d β₂ β₂')
            (t2attBand p.d a₁ b₁) (t2attBand p.d a₂ b₂) κ lam a bexp P aG εA cR qR Hr c₁ b₀ ε₀ Rsh

/-- **T2's discharge for `T21R5InputR4` in field form** (`t21r5r4_inputR4_of_tail_bands`). -/
theorem t21r5r4_inputFieldR4_of_tailFieldBandsR4 (p : Parameters) (h : T21R5TailFieldBandsR4 p) :
    T21R5InputFieldR4 p := by
  intro Ecan hCan hE hN Dcomp hD C hopt τ hτ AH₀
  obtain ⟨AH, h1, h2, β₁, β₁', β₂, β₂', γ₁, γ₂, a₁, b₁, a₂, b₂, κ, lam, a, bexp, P, aG, εA, cR, qR,
    Hr, c₁, b₀, ε₀, Rsh, h65, hβ₁, hβ₁b, hb₁γ, hγ, hγa₂, ha₂β, hβ₂, h127, ha₁, ha₁β, hb₂β, hb₂,
    hbexp, hκ, hlam, ha, haG, hεA, hcR, hcRC, hqR, hHr, hc₁, hc₁C, hb₀, hε₀, hRsh, hRsh',
    htail⟩ := h Ecan hCan hE hN Dcomp hD C hopt τ hτ AH₀
  exact ⟨AH, h1, h2, t21r5r4_inputR4_of_tail_bands p hCan hE hopt.1 hopt.2.1 h65 hβ₁ hβ₁b hb₁γ
    hγ hγa₂ ha₂β hβ₂ h127 ha₁ ha₁β hb₂β hb₂ hbexp hκ hlam ha P haG hεA hcR hcRC hqR hHr hc₁ hc₁C
    hb₀ hε₀ hRsh hRsh' htail⟩

/-- **T2's discharge for `T21R5InputR4` in `Theorem12OpenInputs6`'s form, any band collars**. -/
theorem t21r5r4_asm6TransferCountField_of_tailFieldBandsR4 (p : Parameters)
    (h : T21R5TailFieldBandsR4 p) : Asm6TransferCountField p :=
  t21r5r4_asm6TransferCountField p (t21r5r4_inputFieldR4_of_tailFieldBandsR4 p h)

end Interfaces

end PositiveQMetric

#print axioms PositiveQMetric.t21r5r4_tailM_of_R4Tail
#print axioms PositiveQMetric.t21r5r4_inputR3AM_of_R4
#print axioms PositiveQMetric.t21r5_transferCountDataR4
#print axioms PositiveQMetric.t21r5r4_inputR4_of_tail_bands
#print axioms PositiveQMetric.t21r5r4_inputR4_of_tail
#print axioms PositiveQMetric.t21r5r4_event'_subset
#print axioms PositiveQMetric.t21r5r4_shiftRest'_of_shiftRest
#print axioms PositiveQMetric.t21r5r4_profileShape_prof_ne_zero
#print axioms PositiveQMetric.t21r5r4_labelCert_one_le_Hr
#print axioms PositiveQMetric.t21r5r4_event'_empty
#print axioms PositiveQMetric.t21r5r4_cert_of_input
#print axioms PositiveQMetric.Interfaces.t21r5r4_inputFieldR3AM_of_R4
#print axioms PositiveQMetric.Interfaces.t21r5r4_asm6TransferCountField
#print axioms PositiveQMetric.Interfaces.t21r5r4_inputFieldR4_of_tailFieldBandsR4
#print axioms PositiveQMetric.Interfaces.t21r5r4_asm6TransferCountField_of_tailFieldBandsR4
