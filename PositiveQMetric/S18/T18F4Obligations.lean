import PositiveQMetric.S18.PathInsertFieldDC5
import PositiveQMetric.S18.T18O10Shell
import PositiveQMetric.S18.T18O8F4
import PositiveQMetric.S18.T18O6F4
import PositiveQMetric.S18.T18CoreBuilderC4
import PositiveQMetric.S01.OpenInputs10

/-!
# R8-F4Final: field 4's Lean recount — the obligations O1–O15 and O16's assembly

QAUDIT-9 §I10 lists field 4's remaining proof obligations O1–O16. This file states each of O1–O15 as
one `Prop` (`T18F4O2 … T18F4O15`; O1 is `T18Lemma1328`, `T18WorkR5.lean`), bundles them in the
structure **`T18F4Obligations p`**, and proves

* **`s18_asm5PairPredecessorField_of_obligations`** `(p) (hQ : 0 < Q p) (h : T18F4Obligations p)
  (h16 : T18F4O16 p) : S01.ASM5PairPredecessorField p` — O16's assembly: the field theorem
  `s18_asm5PairPredecessorField_of_pathMenusPdC5` at T1's collar menus (`t08ga_hmenu`), with every
  other input discharged as in recount 10. `T18F4O16 p` is O16 itself: the measurability of event 4's
  span event (`S18SpanClauseNullMeas`) and the assembly of the C5 record data from O1–O15
  (`T18F4Obligations p → T12F4RecordDataC5 p`, §I's `t12F4RecordData_holds`).
* Discharged here (re-pointing only): **O6** by O6-F4's `t18c5_hobl_of_cert` (O6-F4's repaired
  statement), **O7** from O6 (`(h − F) + F = h`), **O8** by O8-F4's `t18o8_discountedGeodesic_coreSpan_ann`
  (O8 as typed in §I10 is false, O8-F4's one-hypothesis repair `hg : h ∈ s18GoodField p D` is the
  statement used), **O10** by `t18pdc3a_shellDensityL_R` (7dbbc8480), **O14** by D4-LedgerC4's
  `t18pdd_hlabLCV_E4` (event 4 = event 3 ∩ the span event, `i11SpanEvent_capped`). The constructor
  `T18F4Obligations.of_open` takes the ten open obligations only.
* O11–O13 (§I10 gives no Lean form) are stated on the C4 link's objects retyped to C5: the core
  builder `T18PDc3cCoreBuilderC5` (R-W's `t18WorkR4` → `t18WorkR5`, plus O9-F4's restriction of the
  labels to span-envelope levels and §I's mesoscopic separation), its premises, its field, the harms
  input with `T18ArmEnvC5`, the discounted span input, and the survivor's span event
  `T18SurvivorSpanEventC5` (event 4's span event at every output of the heavy bin).
* O9 is in O9-F4's density form (`t18ExChainD`); O2 carries the repair `ρc < 1/4` (O2 is still FALSE
  for rules with singular points, O2-F4: `T18ArmEnvC5` needs a redesign); O15 asks
  `ℓ > 0` (otherwise `t18ExMac` is empty); `t18ExR5_hEx` assembles `hEx` from O9, the shell bound and
  O15.
-/

set_option autoImplicit false

noncomputable section

namespace PositiveQMetric

open Set MeasureTheory Filter Topology
open scoped _root_.ENNReal _root_.NNReal
open Assembly Interfaces HigherDimLQGMetric
open LQGMetric.MetricGeometry

section
-- the statements name every hypothesis for documentation; most names are not referenced
set_option linter.unusedVariables false

/-! ## The C4 link's objects retyped to C5 (for O11–O13) -/

/-- **The core builder at one realization, C5** (`T18PDc3cCoreBuilderC4` with R-W's predicate
`t18WorkR4` replaced by `t18WorkR5` (label constants `K`), and two more premises on the label set:
O9-F4's span-envelope levels of a nearby chain centre, and §I O11's mesoscopic separation). -/
def T18PDc3cCoreBuilderC5 (p : Parameters) (D E : Rule p) [DecidableEq (T18C4Lab p.d)]
    (ω : Distribution p.d) (R : ℝ) (k r : ℕ) (f : T18C4Lab p.d → Space p.d → ℝ)
    (Sel : Distribution p.d → C(unitInterval, Space p.d))
    (x y : cappedConstraint (0 : Space p.d) R) {nc J : ℕ}
    (Fb : ℕ × Fin nc × Fin J × ℕ → Finset (T18C4Lab p.d) → C(Space p.d, ℝ)) (c : ℝ → ℝ)
    (θb bA : ℕ × Fin nc × Fin J × ℕ → ℝ) (U : T18C4Lab p.d → Set (Space p.d)) (c₁ κ C δ : ℝ)
    (aD : ℝ) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (aH : ℝ) (K : T18C5Consts) (εc AHc : ℝ) (N₀ : ℕ)
    (Work : Space p.d → ℤ → Prop) (G : Set ℤ) (AH ε Cw bw r₀ : ℝ) (N n : ℕ)
    (P : ℝ → Space p.d) (L u v : ℝ)
    (Bins : Finset (ℕ × Fin nc × Fin J × ℕ))
    (grid : ℕ × Fin nc × Fin J × ℕ → Finset (T18C4Lab p.d)) (profL : T18C4Lab p.d → Fin J)
    (B₀ v₀ wm a Ccmp Lc : ℝ) : Prop :=
  0 ≤ u → u < v → v ≤ L →
  (∀ τ ∈ Icc u v, 11 * R / 8 ≤ cubicalRadius (P τ) ∧ cubicalRadius (P τ) ≤ 13 * R / 8) →
  ∀ b ∈ Bins, ∀ S0 : Finset (T18C4Lab p.d), S0 ⊆ grid b →
    v₀ / (Real.log ε⁻¹) ^ 2 ≤ (S0.card : ℝ) * assemblyQ b →
    2 * k ≤ S0.card →
    2 * ⌊(Cw / (1 + Cw)) ^ n * L / (a * assemblyQ b * i11RawUnit p c R 0 ω)⌋₊ * (k * (k - 1)) + 1 ≤
      S0.card →
    ε ^ (B₀ + 1) / assemblyQ b ≤ Ccmp * (a / 2) / 4 →
    a / 2 * k * assemblyQ b * i11RawUnit p c R 0 ω ≤ Lc →
    (∀ i ∈ S0, ∃ t ∈ Icc (u + (v - u) / 4) (u + 3 * (v - u) / 4),
      T18PDc3aLabelAt (D ω).toExtMetric (fun r z => i11RawUnit p c r z ω) Work (fun _ z => z) G
        aH AH ε R Cw bw r₀ N n P L u v t i.2.1 i.1) →
    (∀ i ∈ S0, t18WorkR5 p D E c aH K Θ ω i.1 i.2.1) →
    (∀ i ∈ S0, ω ∈ t18Cert D E t18c4zR t18c4radR (t18c4Θ Θ) i) →
    (∀ i ∈ S0, ∀ i' ∈ S0, i.2.1 = i'.2.1 ∧ profL i = profL i') →
    (∀ i ∈ S0, ∀ i' ∈ S0, i ≠ i' →
      wm * ((64 : ℝ) ^ (i.2.1 + 1) + (64 : ℝ) ^ (i'.2.1 + 1)) < cubicalRadius (i.1 - i'.1)) →
    (∀ i ∈ S0, assemblyQ b * i11RawUnit p c R 0 ω ≤ i11RawUnit p c ((64 : ℝ) ^ (i.2.1 + 1)) i.1 ω ∧
      i11RawUnit p c ((64 : ℝ) ^ (i.2.1 + 1)) i.1 ω ≤ 2 * assemblyQ b * i11RawUnit p c R 0 ω) →
    -- O9-F4's repair: the labels sit at span-envelope levels of a nearby chain centre
    (∀ i ∈ S0, ∃ x' ∈ t18ChainGridD p ε R, cubicalRadius (i.1 - x') ≤ ε ^ 2 * R / 2 ∧
      t18ChainEnv p D c εc AHc R ω x' (t18MesoLevel R N₀) (i.2.1 + 1)) →
    -- §I O11's mesoscopic separation
    (∀ i ∈ S0, ∀ i' ∈ S0, i ≠ i' → 2 * t18MesoRadius R N₀ ≤ cubicalRadius (i.1 - i'.1)) →
    ∃ Lc' : S18SurvivorLabelCoreRWSPd p D E ω R k r (assemblyQ b) f Sel x y (Fb b) c (θb b) U
        (bA b) c₁ κ C δ,
      Lc'.S0 = S0 ∧ (∀ i ∈ S0, Lc'.z i = t18c4zR i ∧ Lc'.rad i = t18c4radR i) ∧ aD ≤ Lc'.a ∧
        (2 + Lc'.gm) * Lc'.radM ≤ Lc'.Hsep

/-- The C5 builder's premises on a label set (`T18CoreBuilderPremC4` retyped as the builder). -/
def T18CoreBuilderPremC5 (p : Parameters) (D E : Rule p) (ω : Distribution p.d) (R : ℝ) (k : ℕ)
    (c : ℝ → ℝ) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (aH : ℝ) (K : T18C5Consts) (εc AHc : ℝ) (N₀ : ℕ)
    (Work : Space p.d → ℤ → Prop) (G : Set ℤ) (AH ε Cw bw r₀ : ℝ) (N n : ℕ)
    (P : ℝ → Space p.d) (L u v : ℝ) {nc J : ℕ} (b : ℕ × Fin nc × Fin J × ℕ)
    (S0 gridb : Finset (T18C4Lab p.d)) (profL : T18C4Lab p.d → Fin J)
    (B₀ v₀ wm a Ccmp Lc : ℝ) : Prop :=
  S0 ⊆ gridb ∧
  v₀ / (Real.log ε⁻¹) ^ 2 ≤ (S0.card : ℝ) * assemblyQ b ∧
  2 * k ≤ S0.card ∧
  2 * ⌊(Cw / (1 + Cw)) ^ n * L / (a * assemblyQ b * i11RawUnit p c R 0 ω)⌋₊ * (k * (k - 1)) + 1 ≤
    S0.card ∧
  ε ^ (B₀ + 1) / assemblyQ b ≤ Ccmp * (a / 2) / 4 ∧
  a / 2 * k * assemblyQ b * i11RawUnit p c R 0 ω ≤ Lc ∧
  (∀ i ∈ S0, ∃ t ∈ Icc (u + (v - u) / 4) (u + 3 * (v - u) / 4),
    T18PDc3aLabelAt (D ω).toExtMetric (fun r z => i11RawUnit p c r z ω) Work (fun _ z => z) G
      aH AH ε R Cw bw r₀ N n P L u v t i.2.1 i.1) ∧
  (∀ i ∈ S0, t18WorkR5 p D E c aH K Θ ω i.1 i.2.1) ∧
  (∀ i ∈ S0, ω ∈ t18Cert D E t18c4zR t18c4radR (t18c4Θ Θ) i) ∧
  (∀ i ∈ S0, ∀ i' ∈ S0, i.2.1 = i'.2.1 ∧ profL i = profL i') ∧
  (∀ i ∈ S0, ∀ i' ∈ S0, i ≠ i' →
    wm * ((64 : ℝ) ^ (i.2.1 + 1) + (64 : ℝ) ^ (i'.2.1 + 1)) < cubicalRadius (i.1 - i'.1)) ∧
  (∀ i ∈ S0, assemblyQ b * i11RawUnit p c R 0 ω ≤ i11RawUnit p c ((64 : ℝ) ^ (i.2.1 + 1)) i.1 ω ∧
    i11RawUnit p c ((64 : ℝ) ^ (i.2.1 + 1)) i.1 ω ≤ 2 * assemblyQ b * i11RawUnit p c R 0 ω) ∧
  (∀ i ∈ S0, ∃ x' ∈ t18ChainGridD p ε R, cubicalRadius (i.1 - x') ≤ ε ^ 2 * R / 2 ∧
    t18ChainEnv p D c εc AHc R ω x' (t18MesoLevel R N₀) (i.2.1 + 1)) ∧
  (∀ i ∈ S0, ∀ i' ∈ S0, i ≠ i' → 2 * t18MesoRadius R N₀ ≤ cubicalRadius (i.1 - i'.1))

/-- **The core builder at every realization of `hlabCR`, C5** (`T18PDc3cCoreBuilderFieldC4` with
`T18PDc3cCoreBuilderC5`). -/
def T18PDc3cCoreBuilderFieldC5 (p : Parameters) (D E : Rule p) [DecidableEq (T18C4Lab p.d)]
    (c : ℝ → ℝ) (AUp ARev pRev : ℝ) (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (C B₀ : ℝ) (M : ℕ) [NeZero M] (J : ℕ) (θ₀ : ℝ)
    (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) →
      ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) × Fin J × ℕ → Finset (T18C4Lab p.d))
    (f : T18C4Lab p.d → Space p.d → ℝ) (U : T18C4Lab p.d → Set (Space p.d))
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) ×
      Fin J × ℕ → ℕ → Finset (T18C4Lab p.d) → C(Space p.d, ℝ))
    (σ : ℤ) (r k : ℕ) (θ v₀ κ : ℝ)
    (θb bA : ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) × Fin J × ℕ → ℝ) (c₁ εMax₀ : ℝ)
    (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (aD : ℝ)
    (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ) (Lcap ρ : ℝ)
    (Ex : ℝ → ℝ → Set (Distribution p.d)) (aH : ℝ) (K : T18C5Consts) (εc AHc : ℝ) (N₀ : ℕ) (Cw bw r₁ : ℝ) (n N : ℝ → ℕ)
    (profL : T18C4Lab p.d → Fin J) (wm a : ℝ) : Prop :=
  ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel → ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R,
    S18ScaleDensityAt θ (t18pdaProfLevels p D E c ARev pRev σ) ε R →
    ∀ ω ∈ menuNearMaxEvent (i11Metric D) (i11Metric E) (fun R h => i11RawUnit p c R 0 h) C AUp
      (fun ε => s18RecW Wm₁ C (ε ^ (B₀ + 1))) (fun ε => s18RecW Wm₂ C (ε ^ (B₀ + 1))) pt₁ pt₂
      (fun ε => ε ^ (B₀ + 1)) (s18RecEta B₀ C) ε R,
    ω ∉ t18pdbBadL (i11Metric D) (i11RawUnit p c) Work G AUp Lcap ρ ε R ∪ Ex ε R →
    ω ∈ s18GoodSet p D E C →
    ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
    (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R)
        (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤
      ENNReal.ofReal ((AUp + 2 * s18RecEta B₀ C ε) * i11RawUnit p c R 0 ω) →
    ENNReal.ofReal C * (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R)
        (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤
      (i11Metric E ω).internal (cappedConstraint (0 : Space p.d) R)
        (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) +
        ENNReal.ofReal (ε ^ (B₀ + 1) * i11RawUnit p c R 0 ω) →
    ∀ u v : ℝ,
    T18PDc3cCoreBuilderC5 p D E ω R k r f (Sel R e) ⟨pt₁ R e.1, hpt₁ R hR e.1⟩
      ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ (fun b Z => F ε R e b Z.card Z) c θb bA U c₁ κ C
      (ε ^ (B₀ + 1)) aD Θ aH K εc AHc N₀ (Work ω) G AUp ε Cw bw (r₁ * R) (N ε) (n ε)
      (s18CommonUnitPath D (Sel R e) (cappedConstraint (0 : Space p.d) R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω)
      (s18CommonLength D (cappedConstraint (0 : Space p.d) R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω) u v
      (assemblyBins (Fintype.card (Fin p.d → ZMod M)) J B₀ θ₀ ε) (grid ε R e) profL B₀ v₀ wm a C
      (s18CommonLength D (cappedConstraint (0 : Space p.d) R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω)

/-- **The harms input, C5** (`T18HarmsInputC4` with the label's arm environment `T18ArmEnvC5` at the
datum's `K`, and the collector ball `s18CBall z (K.ρc r)`). -/
def T18HarmsInputC5 (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (K : T18C5Consts)
    (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) : Prop :=
  ∀ ω ∈ s18GoodField p D, ∀ i : T18C4Lab p.d,
    T18ArmEnvC5 p D c K (t18c4Θ Θ i).K i.1 (t18c4radR i) ω →
    ∀ (R L : ℝ) (Q : ℝ → cappedConstraint (0 : Space p.d) R),
    ConstrainedGeodesic (D ω).toExtMetric (cappedConstraint (0 : Space p.d) R) Q 0 L →
    HasUnitSpeedOn ((D ω).toExtMetric.pt ∘ fun τ => (Q τ : Space p.d)) (Icc 0 L) →
    ContinuousOn (fun τ => (Q τ : Space p.d)) (Icc 0 L) →
    K.ρc * t18c4radR i < cubicalRadius ((Q 0 : Space p.d) - i.1) →
    K.ρc * t18c4radR i < cubicalRadius ((Q L : Space p.d) - i.1) →
    ∀ τ ∈ Ioo 0 L, (Q τ : Space p.d) ∈ s18CBall i.1 (K.ρc * t18c4radR i) →
    ∀ σ, 0 ≤ σ → σ < τ → (∀ s ∈ Ico σ τ, (Q s : Space p.d) ∉ s18CBall i.1 (K.ρc * t18c4radR i)) →
      ∃ PQ, (ω, PQ) ∈ t18pdc3bEligible D (t18c4radR i) i.1 (t18c4Θ Θ i) ∧
        PQ.1.1 0 = (Q τ : Space p.d) ∧
        PQ.2.1 1 = (fun s => (Q s : Space p.d))
          (s18pdLastVisit (fun s => (Q s : Space p.d)) L (s18CBall i.1 (K.ρc * t18c4radR i)))

/-- **The discounted span input, C5** (`T18DiscountedSpanInputC4` with the C5 premises): the core's
`hinter`, `hspanS`, `hAΛ` for the heavy bin's labels. -/
def T18DiscountedSpanInputC5 (p : Parameters) (D E : Rule p) [DecidableEq (T18C4Lab p.d)]
    (c : ℝ → ℝ) (AUp ARev pRev : ℝ) (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (C B₀ : ℝ) (M : ℕ) [NeZero M] (J : ℕ) (θ₀ : ℝ)
    (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) →
      ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) × Fin J × ℕ → Finset (T18C4Lab p.d))
    (f : T18C4Lab p.d → Space p.d → ℝ)
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) ×
      Fin J × ℕ → ℕ → Finset (T18C4Lab p.d) → C(Space p.d, ℝ))
    (σ : ℤ) (k : ℕ) (θ v₀ εMax₀ : ℝ)
    (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d)
    (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ) (Lcap ρ : ℝ)
    (Ex : ℝ → ℝ → Set (Distribution p.d)) (aH : ℝ) (K : T18C5Consts) (εc AHc : ℝ) (N₀ : ℕ) (Cw bw r₁ : ℝ) (n N : ℝ → ℕ)
    (profL : T18C4Lab p.d → Fin J) (wm a ρc fb : ℝ) : Prop :=
  ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel → ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R,
    S18ScaleDensityAt θ (t18pdaProfLevels p D E c ARev pRev σ) ε R →
    ∀ ω ∈ menuNearMaxEvent (i11Metric D) (i11Metric E) (fun R h => i11RawUnit p c R 0 h) C AUp
      (fun ε => s18RecW Wm₁ C (ε ^ (B₀ + 1))) (fun ε => s18RecW Wm₂ C (ε ^ (B₀ + 1))) pt₁ pt₂
      (fun ε => ε ^ (B₀ + 1)) (s18RecEta B₀ C) ε R,
    ω ∉ t18pdbBadL (i11Metric D) (i11RawUnit p c) Work G AUp Lcap ρ ε R ∪ Ex ε R →
    ω ∈ s18GoodSet p D E C →
    ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
    (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R)
        (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤
      ENNReal.ofReal ((AUp + 2 * s18RecEta B₀ C ε) * i11RawUnit p c R 0 ω) →
    ENNReal.ofReal C * (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R)
        (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤
      (i11Metric E ω).internal (cappedConstraint (0 : Space p.d) R)
        (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) +
        ENNReal.ofReal (ε ^ (B₀ + 1) * i11RawUnit p c R 0 ω) →
    ∀ u v : ℝ, 0 ≤ u → u < v →
    v ≤ s18CommonLength D (cappedConstraint (0 : Space p.d) R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω →
    (∀ τ ∈ Icc u v,
      11 * R / 8 ≤ cubicalRadius (s18CommonUnitPath D (Sel R e) (cappedConstraint (0 : Space p.d) R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω τ) ∧
      cubicalRadius (s18CommonUnitPath D (Sel R e) (cappedConstraint (0 : Space p.d) R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω τ) ≤ 13 * R / 8) →
    ∀ b ∈ assemblyBins (Fintype.card (Fin p.d → ZMod M)) J B₀ θ₀ ε,
    ∀ S0 : Finset (T18C4Lab p.d),
    T18CoreBuilderPremC5 p D E ω R k c Θ aH K εc AHc N₀ (Work ω) G AUp ε Cw bw (r₁ * R) (N ε) (n ε)
      (s18CommonUnitPath D (Sel R e) (cappedConstraint (0 : Space p.d) R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω)
      (s18CommonLength D (cappedConstraint (0 : Space p.d) R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω) u v b S0 (grid ε R e b) profL
      B₀ v₀ wm a C
      (s18CommonLength D (cappedConstraint (0 : Space p.d) R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω) →
    T18CoreSpanAtC4 p D ω f (Sel R e) (fun Z => F ε R e b Z.card Z) Θ S0 ((2 + ρc) * (ε * R))
      (Real.exp (p.ξ.1 * fb))

/-- **The survivor's span event, C5** (O11's conclusion; `hlabCR`'s fifth conjunct): at every
antecedent of `hlabCR` and every label set of a bin satisfying the C5 builder's premises, every
output `F_Z`, `Z ⊆ S0`, of the survivor lies in event 4's span event (span, non-interleaving, unit
bin) with the span constant `K.Λ'` and the windows `(t18c4Θ Θ i).base.W`. -/
def T18SurvivorSpanEventC5 (p : Parameters) (D E : Rule p) [DecidableEq (T18C4Lab p.d)]
    (c : ℝ → ℝ) (AUp ARev pRev : ℝ) (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d)
    (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R)
    (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R)
    (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (C B₀ : ℝ) (M : ℕ) [NeZero M] (J : ℕ) (θ₀ : ℝ)
    (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) →
      ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) × Fin J × ℕ → Finset (T18C4Lab p.d))
    (f : T18C4Lab p.d → Space p.d → ℝ)
    (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) ×
      Fin J × ℕ → ℕ → Finset (T18C4Lab p.d) → C(Space p.d, ℝ))
    (σ : ℤ) (k : ℕ) (θ v₀ εMax₀ : ℝ)
    (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d)
    (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ) (Lcap ρ : ℝ)
    (Ex : ℝ → ℝ → Set (Distribution p.d)) (aH : ℝ) (K : T18C5Consts) (εc AHc : ℝ) (N₀ : ℕ) (Cw bw r₁ : ℝ) (n N : ℝ → ℕ)
    (profL : T18C4Lab p.d → Fin J) (wm a : ℝ) : Prop :=
  ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel → ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R,
    S18ScaleDensityAt θ (t18pdaProfLevels p D E c ARev pRev σ) ε R →
    ∀ ω ∈ menuNearMaxEvent (i11Metric D) (i11Metric E) (fun R h => i11RawUnit p c R 0 h) C AUp
      (fun ε => s18RecW Wm₁ C (ε ^ (B₀ + 1))) (fun ε => s18RecW Wm₂ C (ε ^ (B₀ + 1))) pt₁ pt₂
      (fun ε => ε ^ (B₀ + 1)) (s18RecEta B₀ C) ε R,
    ω ∉ t18pdbBadL (i11Metric D) (i11RawUnit p c) Work G AUp Lcap ρ ε R ∪ Ex ε R →
    ω ∈ s18GoodSet p D E C →
    ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
    (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R)
        (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤
      ENNReal.ofReal ((AUp + 2 * s18RecEta B₀ C ε) * i11RawUnit p c R 0 ω) →
    ENNReal.ofReal C * (i11Metric D ω).internal (cappedConstraint (0 : Space p.d) R)
        (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) ≤
      (i11Metric E ω).internal (cappedConstraint (0 : Space p.d) R)
        (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) +
        ENNReal.ofReal (ε ^ (B₀ + 1) * i11RawUnit p c R 0 ω) →
    ∀ u v : ℝ, 0 ≤ u → u < v →
    v ≤ s18CommonLength D (cappedConstraint (0 : Space p.d) R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω →
    (∀ τ ∈ Icc u v,
      11 * R / 8 ≤ cubicalRadius (s18CommonUnitPath D (Sel R e) (cappedConstraint (0 : Space p.d) R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω τ) ∧
      cubicalRadius (s18CommonUnitPath D (Sel R e) (cappedConstraint (0 : Space p.d) R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω τ) ≤ 13 * R / 8) →
    ∀ b ∈ assemblyBins (Fintype.card (Fin p.d → ZMod M)) J B₀ θ₀ ε,
    ∀ S0 : Finset (T18C4Lab p.d),
    T18CoreBuilderPremC5 p D E ω R k c Θ aH K εc AHc N₀ (Work ω) G AUp ε Cw bw (r₁ * R) (N ε) (n ε)
      (s18CommonUnitPath D (Sel R e) (cappedConstraint (0 : Space p.d) R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω)
      (s18CommonLength D (cappedConstraint (0 : Space p.d) R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω) u v b S0 (grid ε R e b) profL
      B₀ v₀ wm a C
      (s18CommonLength D (cappedConstraint (0 : Space p.d) R)
        ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω) →
    ∀ Z ⊆ S0, ω ∈ i11SpanEvent p D (Sel R e) Z (F ε R e b Z.card Z)
      (cappedConstraint (0 : Space p.d) R) ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ c R
      t18c4zR t18c4radR K.Λ' (assemblyQ b) (fun i => (t18c4Θ Θ i).base.W)

/-! ## The obligations O2–O15 -/

/-- **O2 — the arm-environment marginal** (QAUDIT-9 §I10 O2). R8 repair: `ρc < 1/4` — the
contract's band (`a_f < ρc`, `2ρc < b_f < 1/2`) admits no `K` with `K.ρc = ρc` otherwise. Even so
O2 is FALSE for rules with singular points (O2-F4, 2453f3065: clause (iii) of `T18ArmEnvC5` forces
finite distances; F4-Arms's warnings apply to clause (i)); `T18ArmEnvC5` needs O2-F4's redesign. -/
def T18F4O2 (p : Parameters) : Prop :=
  0 < Q p → ∀ {D : Rule p}, Canonical p D → PreStrong p D → ∀ (c : ℝ → ℝ),
    I11RescalingProfile p D c → ∀ ρc : ℝ, 0 < ρc → ρc < 1 / 4 →
    ∀ q₃ : ℝ, 0 < q₃ → ∃ K : T18C5Consts, K.ρc = ρc ∧ ∀ (Kc : Space p.d → ℤ → Set (Space p.d)),
      (∀ z J, {w | ρc * (64 : ℝ) ^ J ≤ cubicalRadius (w - z) ∧
        cubicalRadius (w - z) ≤ 2 * ρc * (64 : ℝ) ^ J} ⊆ Kc z J) →
      ∀ J : ℤ, J ∈ t18pdbGoodLevels p q₃
        (fun h z J => T18ArmEnvC5 p D c K (Kc z J) z ((64 : ℝ) ^ J) h)

/-- **O3 — locality and null-measurability of `t18WorkR5`** (QAUDIT-9 §I10 O3, verbatim). -/
def T18F4O3 (p : Parameters) : Prop :=
  ∀ {D E : Rule p}, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ (c : ℝ → ℝ) (aH : ℝ) (K : T18C5Consts) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d),
    (∀ z J k, T18C5Ctr p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (Θ z J k).base.f (Θ z J k).base.U
      (Θ z J k).base.c1) →
    T18PDbWorkingLocality p (K.a_f / 128) 128 (t18WorkR5 p D E c aH K Θ)

/-- **O4 — the union lemma for an arbitrary local `Work`** (QAUDIT-9 §I10 O4, verbatim). -/
def T18F4O4 (p : Parameters) : Prop :=
  0 < Q p → S15.T13ACMPrelimitAnnulusMoments p → ∀ {a b : ℝ}, 0 < a → a < 1 → 1 < b →
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E →
      PreStrong p E → ∀ c : ℝ → ℝ, (∀ r, 0 ≤ c r) → I11RescalingProfile p E c →
      ∃ AH₀ : ℝ, 0 < AH₀ ∧ ∀ AUp : ℝ, AH₀ ≤ AUp →
        ∀ Work : Distribution p.d → Space p.d → ℤ → Prop, T18PDbWorkingLocality p a b Work →
        ∀ pUp : ℝ, 0 < pUp → ∀ Lcap ρ : ℝ, 0 < ρ →
        ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (Ex : ℝ → ℝ → Set (Distribution p.d)) (εMax₀ : ℝ), εMax₀ ≤ ε₀ →
          (∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R → (i11Law p).real (Ex ε R) ≤ pUp / 48) →
          ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, 0 < R →
            (i11Law p).real (t18pdbBadL (i11Metric D) (i11RawUnit p c) Work
              (t18pdbGoodLevels p q₀ Work) AUp Lcap ρ ε R ∪ Ex ε R) ≤ pUp / 24

/-- **O5 — L4: designated arms from the environment** (QAUDIT-9 §I10 O5; the path is the unit-speed
parametrization `P t = γ (t / L)` of `T18UnitSpeedGeodesic`). -/
def T18F4O5 (p : Parameters) : Prop :=
  ∀ (D : Rule p) (c : ℝ → ℝ) (K : T18C5Consts) (θ : T18PDc3bArmData p.d) (z : Space p.d) (r : ℝ),
    0 < r → T18C5Ctr p.ξ.1 c K θ z r θ.base.f θ.base.U θ.base.c1 →
    ∀ h : Distribution p.d, T18ArmEnvC5 p D c K θ.K z r h →
    ∀ (γ : C(unitInterval, Space p.d)) (L : ℝ),
      T18UnitSpeedGeodesic (D (t18wlRec r z h)).toExtMetric γ L →
      let P : ℝ → Space p.d := fun t => IccExtend zero_le_one γ (t / L)
      K.ρc * r < cubicalRadius (P 0 - z) →
      ∀ τ ∈ Ioo 0 L, cubicalRadius (P τ - z) = K.ρc * r →
      ∀ σ, 0 ≤ σ → σ < τ → (∀ s ∈ Ico σ τ, cubicalRadius (P s - z) ≠ K.ρc * r) →
      ∃ PQ, (h, PQ) ∈ t18pdc3bEligible D r z θ ∧ PQ.1.1 0 = P τ ∧
        PQ.2.1 1 = P (s18pdLastVisit P L {w | cubicalRadius (w - z) = K.ρc * r})

/-- **O6 — L2: certificate → ledger obligation** (QAUDIT-9 §I10 O6 in O6-F4's repaired form: §I10's
`localAdmissibleCodes … → localPathObligation …` is an implication between sets and is typed here as
the inclusion at the base field `ω` for each code `P`; it needs good base fields, `F = f` on the data
region `θ.B` (not only on `θ.Ui`) and the factor `e^{ξ fb}` on the two restoration budgets). -/
def T18F4O6 (p : Parameters) : Prop :=
  ∀ {D E : Rule p}, Canonical p D → Canonical p E →
    ∀ (c : ℝ → ℝ) (K : T18C5Consts) (θ : T18PDc3bArmData p.d) (z : Space p.d) (r : ℝ), 0 < r →
    T18C5Ctr p.ξ.1 c K θ z r θ.base.f θ.base.U θ.base.c1 →
    ∀ ω : Distribution p.d, ω ∈ s18GoodField p D → ω ∈ s18GoodField p E →
    ∀ F : C(Space p.d, ℝ), (∀ w ∈ θ.base.B, F w = θ.base.f w) →
      (∀ w ∈ Metric.sphere z r, F w = 0) →
    ∀ fb : ℝ, (∀ k, ∀ w ∈ θ.base.buffers k, -fb ≤ θ.base.f w) →
    addFun ω F ∈ t18pdc3bEvent D E r z θ →
    ∀ P : C(unitInterval, Space p.d),
      (ω, P) ∈ S17.localAdmissibleCodes D E (fun _ => 1) θ.base.B θ.base.W
        (K.A' * i11RawUnit p c r z ω) →
      (ω, P) ∈ S17.localPathObligation D E (fun _ => 1) θ.base.U (K.b' * i11RawUnit p c r z ω)
        θ.base.c1 θ.base.f θ.base.buffers
        (ENNReal.ofReal (Real.exp (p.ξ.1 * fb) * (K.rI * i11RawUnit p c r z ω)))
        (ENNReal.ofReal (Real.exp (p.ξ.1 * fb) * (K.rG * i11RawUnit p c r z ω)))

/-- **O6 is proved** (O6-F4, `t18c5_hobl_of_cert`, `S18/T18O6F4.lean`). -/
theorem t18F4_o6 (p : Parameters) : T18F4O6 p := by
  intro D E hD hE c K θ z r hr hctr ω hωD hωE F hFB hFS fb hfb hcert
  exact t18c5_hobl_of_cert p hD hE c K θ z r hr hctr ω hωD hωE F hFB hFS hfb hcert

/-- **O7 — the survivor's `hpath`/`thr` from the certificate at `h`** (QAUDIT-9 §I10 O7: O6 at the
output field, `ω := h − F`). -/
def T18F4O7 (p : Parameters) : Prop :=
  ∀ {D E : Rule p}, Canonical p D → Canonical p E →
    ∀ (c : ℝ → ℝ) (K : T18C5Consts) (θ : T18PDc3bArmData p.d) (z : Space p.d) (r : ℝ), 0 < r →
    T18C5Ctr p.ξ.1 c K θ z r θ.base.f θ.base.U θ.base.c1 →
    ∀ (h : Distribution p.d) (F : C(Space p.d, ℝ)),
    addFun h (-F) ∈ s18GoodField p D → addFun h (-F) ∈ s18GoodField p E →
    (∀ w ∈ θ.base.B, F w = θ.base.f w) → (∀ w ∈ Metric.sphere z r, F w = 0) →
    ∀ fb : ℝ, (∀ k, ∀ w ∈ θ.base.buffers k, -fb ≤ θ.base.f w) →
    h ∈ t18pdc3bEvent D E r z θ →
    ∀ P : C(unitInterval, Space p.d),
      (addFun h (-F), P) ∈ S17.localAdmissibleCodes D E (fun _ => 1) θ.base.B θ.base.W
        (K.A' * i11RawUnit p c r z (addFun h (-F))) →
      (addFun h (-F), P) ∈ S17.localPathObligation D E (fun _ => 1) θ.base.U
        (K.b' * i11RawUnit p c r z (addFun h (-F))) θ.base.c1 θ.base.f θ.base.buffers
        (ENNReal.ofReal (Real.exp (p.ξ.1 * fb) * (K.rI * i11RawUnit p c r z (addFun h (-F)))))
        (ENNReal.ofReal (Real.exp (p.ξ.1 * fb) * (K.rG * i11RawUnit p c r z (addFun h (-F)))))

/-- **O7 from O6** (`(h − F) + F = h`). -/
theorem t18F4_o7_of_o6 (p : Parameters) (h6 : T18F4O6 p) : T18F4O7 p := by
  intro D E hD hE c K θ z r hr hctr h F hgD hgE hFB hFS fb hfb hcert
  have e : addFun (addFun h (-F)) F = h := by simpa using addFun_neg h (-F)
  exact h6 hD hE c K θ z r hr hctr (addFun h (-F)) hgD hgE F hFB hFS fb hfb (by rw [e]; exact hcert)

/-- **O7 is proved.** -/
theorem t18F4_o7 (p : Parameters) : T18F4O7 p := t18F4_o7_of_o6 p (t18F4_o6 p)

section
open S15 HigherDimLFPP.DGZ

/-- **O8 — the annular nested recurrence at a discounted geodesic** (QAUDIT-9 §I10 O8 with O8-F4's
repair `hg : h ∈ s18GoodField p D`; O8 as typed is false, `t18o8_asTyped_false`). -/
def T18F4O8 (p : Parameters) : Prop :=
  ∀ (D : Rule p) (hD : Canonical p D) (h : Distribution p.d) (hg : h ∈ s18GoodField p D) (F : C(Space p.d, ℝ)) (Kg : Set (Space p.d)) (hKg : IsClosed Kg) (x : Space p.d) (ρ : ℕ → ℝ) (hρ : ∀ k, ρ (k + 1) ≤ ρ k) (hρ0 : ∀ k, 0 < ρ k) (U : ℕ → Set (Space p.d)) (hUK : ∀ k, U k ⊆ Kg) (hKU : ∀ k, S15.annulusBox x (ρ (k + 1)) (ρ k) ∩ Kg ⊆ U k) (hF0 : ∀ k, ∀ w ∈ U k, F w = 0) {ε : ℝ} (hε : 0 ≤ ε) (sU Y : ℕ → ℝ) (hsU : ∀ k, 0 < sU k) (hY : ∀ k, 0 ≤ Y k) (hcore : ∀ k, localCoreExcess (localRho (D h).toExtMetric (U k))
      (S15.annulusBox x (ρ (k + 1)) (ρ k) ∩ Kg)
      (cbox x (ρ (k + 1))) (obox x (ρ k)) ε (sU k) ≤ ENNReal.ofReal (Y k)) {P : ℝ → Space p.d} {L : ℝ} (hP : (D (addFun h (-F))).toExtMetric.IsCurve P 0 L) (hambient : ContinuousOn P (Icc 0 L)) (hspd : ∀ u v, 0 ≤ u → u ≤ v → v ≤ L →
      (D (addFun h (-F))).toExtMetric.len P u v = ENNReal.ofReal (v - u)) (hgeo : ConstrainedTimeGeodesic (D (addFun h (-F))).toExtMetric Kg P L) (hPK : MapsTo P (Icc 0 L) Kg) (hend : ∀ k, P 0 ∉ obox x (ρ k) ∧ P L ∉ obox x (ρ k)) (n : ℕ),
    S15.visitSpan P L (cbox x (ρ n)) ≤
      (ε / (1 + ε)) ^ n * S15.visitSpan P L (cbox x (ρ 0)) +
        ∑ j ∈ Finset.range n, (ε / (1 + ε)) ^ (n - 1 - j) * (sU j * Y j)

/-- **O8 is proved** (O8-F4, `S18/T18O8F4.lean`). -/
theorem t18F4_o8 (p : Parameters) : T18F4O8 p := by
  intro D hD h hg F Kg hKg x ρ hρ hρ0 U hUK hKU hF0 ε hε sU Y hsU hY hcore P L hP hambient hspd hgeo hPK hend n
  exact @t18o8_discountedGeodesic_coreSpan_ann p D hD h hg F Kg hKg x ρ hρ hρ0 U hUK hKU hF0 ε hε sU Y hsU hY hcore P L hP hambient hspd hgeo hPK hend n

end

/-- **O9 — the probability of the chain event, density form** (QAUDIT-9 §I10 O9 with O9-F4's repair:
§I's `t18ExChain` budget is false, `t18ExChain_real_le_false`; the density form `t18ExChainD` asks
15/16 of the window levels per centre to carry the discounted span envelope). -/
def T18F4O9 (p : Parameters) : Prop :=
  0 < Q p → S15.T13ACMPrelimitAnnulusMoments p → ∀ {D : Rule p}, Canonical p D → PreStrong p D →
    ∀ (c : ℝ → ℝ), I11RescalingProfile p D c →
    ∀ εc : ℝ, 0 < εc → ∃ AHc : ℝ, ∀ N : ℕ, ∀ pUp : ℝ, 0 < pUp → ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε ∈ Ioo 0 ε₀, ∀ R : ℝ, 0 < R →
        (i11Law p).real (t18ExChainD p D c εc AHc N ε R) ≤ pUp / 192

/-- **O10 — `t18ExShellL`'s density with the local buffer** (QAUDIT-9 §I10 O10, verbatim). -/
def T18F4O10 (p : Parameters) : Prop :=
  ∀ (hQ : 0 < Q p),
    ∃ C b r₁ lam θ : ℝ, ∃ k₀ : ℕ, 0 < C ∧ 1 < b ∧ 0 < r₁ ∧ b * r₁ ≤ 1 / 16 ∧ 1 ≤ lam ∧ 0 < θ ∧
      ∀ q > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ E' : Rule p, Canonical p E' → PreStrong p E' → ∀ R > 0,
        (i11Law p).real {h | ¬ ∀ w, R ≤ cubicalRadius w → cubicalRadius w ≤ 2 * R →
          ⌈θ * N⌉₊ - k₀ ≤ ((Finset.range N).filter
            (fun k => t18sdShellGood (i11Metric E' h) (cappedConstraint 0 R) C b (r₁ * R) lam w
              k)).card} ≤ q

/-- **O10 is proved** (O10-ShellLoc, 7dbbc8480). -/
theorem t18F4_o10 (p : Parameters) : T18F4O10 p := fun hQ => t18pdc3a_shellDensityL_R p hQ

/-- **O11 — the survivor's outputs lie in event 4's span event** (QAUDIT-9 §I10 O11, on F4-Link's
objects: for the C5 working predicate, the C5 contract and a common event containing the density-form
chain event, `T18SurvivorSpanEventC5` holds). -/
def T18F4O11 (p : Parameters) : Prop :=
  ∀ (D E : Rule p) [DecidableEq (T18C4Lab p.d)] (c : ℝ → ℝ) (AUp ARev pRev : ℝ) (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d) (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R) (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R) (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (C B₀ : ℝ) (M : ℕ) [NeZero M] (J : ℕ) (θ₀ : ℝ) (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) →
      ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) × Fin J × ℕ → Finset (T18C4Lab p.d)) (f : T18C4Lab p.d → Space p.d → ℝ) (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) ×
      Fin J × ℕ → ℕ → Finset (T18C4Lab p.d) → C(Space p.d, ℝ)) (σ : ℤ) (k : ℕ) (θ v₀ εMax₀ : ℝ) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ) (Lcap ρ : ℝ) (Ex : ℝ → ℝ → Set (Distribution p.d)) (aH : ℝ) (K : T18C5Consts) (εc AHc : ℝ) (N₀ : ℕ) (Cw bw r₁ : ℝ) (n N : ℝ → ℕ) (profL : T18C4Lab p.d → Fin J) (wm a : ℝ) (hWork5 : ∀ ω z j, Work ω z j → t18WorkR5 p D E c aH K Θ ω z j) (hctr : ∀ z J k, T18C5Ctr p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (Θ z J k).base.f (Θ z J k).base.U
      (Θ z J k).base.c1) (hExC : ∀ ε R, t18ExChainD p D c εc AHc N₀ ε R ⊆ Ex ε R),
    T18SurvivorSpanEventC5 p D E c AUp ARev pRev pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ C B₀ M J θ₀ grid f F σ k θ v₀ εMax₀ Θ Work G Lcap ρ Ex aH K εc AHc N₀ Cw bw r₁ n N profL wm a

/-- **O12 — `hAΛ`, `hspanS`, `hinter`** (QAUDIT-9 §I10 O12: from O11's span event at the outputs
and the contract, the core's discounted span input `T18DiscountedSpanInputC5`). -/
def T18F4O12 (p : Parameters) : Prop :=
  ∀ (D E : Rule p) [DecidableEq (T18C4Lab p.d)] (c : ℝ → ℝ) (AUp ARev pRev : ℝ) (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d) (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R) (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R) (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (C B₀ : ℝ) (M : ℕ) [NeZero M] (J : ℕ) (θ₀ : ℝ) (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) →
      ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) × Fin J × ℕ → Finset (T18C4Lab p.d)) (f : T18C4Lab p.d → Space p.d → ℝ) (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) ×
      Fin J × ℕ → ℕ → Finset (T18C4Lab p.d) → C(Space p.d, ℝ)) (σ : ℤ) (k : ℕ) (θ v₀ εMax₀ : ℝ) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ) (Lcap ρ : ℝ) (Ex : ℝ → ℝ → Set (Distribution p.d)) (aH : ℝ) (K : T18C5Consts) (εc AHc : ℝ) (N₀ : ℕ) (Cw bw r₁ : ℝ) (n N : ℝ → ℕ) (profL : T18C4Lab p.d → Fin J) (wm a ρc fb : ℝ) (hctr : ∀ z J k, T18C5Ctr p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (Θ z J k).base.f (Θ z J k).base.U
      (Θ z J k).base.c1),
    T18SurvivorSpanEventC5 p D E c AUp ARev pRev pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ C B₀ M J θ₀ grid f F σ k θ v₀ εMax₀ Θ Work G Lcap ρ Ex aH K εc AHc N₀ Cw bw r₁ n N profL wm a →
    T18DiscountedSpanInputC5 p D E c AUp ARev pRev pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ C B₀ M J θ₀ grid f F σ k θ v₀ εMax₀ Θ Work G Lcap ρ Ex aH K εc AHc N₀ Cw bw r₁ n N profL wm a ρc fb

/-- **O13 — the core builder, C5** (QAUDIT-9 §I10 O13: F4-CoreBuilder's
`t18pdc3c_coreBuilderFieldC4_holds` retyped to C5 — the C5 builder field from the harms input with
`T18ArmEnvC5`, the discounted span input, the C5 working predicate and contract, and F4-CoreBuilder's
design hypotheses). -/
def T18F4O13 (p : Parameters) : Prop :=
  ∀ (D E : Rule p) [DecidableEq (T18C4Lab p.d)] (c : ℝ → ℝ) (hcpos : ∀ R, 0 < R → 0 < c R) (AUp ARev pRev : ℝ) (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d) (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R) (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R) (hband₁ : ∀ R, 0 < R → ∀ q, cubicalRadius (pt₁ R q) ≤ 5 * R / 4) (hband₂ : ∀ R, 0 < R → ∀ q, 7 * R / 4 ≤ cubicalRadius (pt₂ R q)) (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (C B₀ : ℝ) (M : ℕ) [NeZero M] (J : ℕ) (θ₀ : ℝ) (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) →
      ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) × Fin J × ℕ → Finset (T18C4Lab p.d)) (f : T18C4Lab p.d → Space p.d → ℝ) (U : T18C4Lab p.d → Set (Space p.d)) (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) ×
      Fin J × ℕ → ℕ → Finset (T18C4Lab p.d) → C(Space p.d, ℝ)) (σ : ℤ) (r k : ℕ) (θ v₀ κ : ℝ) (θb bA : ℕ × Fin (Fintype.card (Fin p.d → ZMod M)) × Fin J × ℕ → ℝ) (c₁ εMax₀ : ℝ) (Θ : Space p.d → ℤ → ℕ → T18PDc3bArmData p.d) (aD : ℝ) (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ) (Lcap ρ : ℝ) (Ex : ℝ → ℝ → Set (Distribution p.d)) (aH : ℝ) (K : T18C5Consts) (εc AHc : ℝ) (N₀ : ℕ) (Cw bw r₁ : ℝ) (n N : ℝ → ℕ) (profL : T18C4Lab p.d → Fin J) (wm a : ℝ) (ρc fb bl Arest₀ inact₀ H₀ ArestL inactL : ℝ) (hεw : ∀ ε ∈ Ioo 0 εMax₀, wm * ε ≤ 1 / 16) (hε48 : ∀ ε ∈ Ioo 0 εMax₀, 48 * ε ≤ 1) (hwin : ∀ ε ∈ Ioo 0 εMax₀, (2 + 2 * ρc) * ε ≤ r₁ / bw ^ N ε) (hk : 1 ≤ k) (ha : 0 < a) (haD : aD ≤ a) (haH : a ≤ aH) (hC : 0 < C) (hθb : ∀ b, θb b = a / 2 * k * assemblyQ b) (hρc2 : 2 ≤ ρc) (hρcw : ρc ≤ wm) (hH₀ : 1 ≤ H₀) (hArest0 : 0 ≤ Arest₀) (hArestH : Arest₀ ≤ H₀) (hinact0 : 0 ≤ inact₀) (hinactH : inact₀ ≤ H₀) (hinact : inact₀ < C * (a / 2) / 16) (hr : (r : ℝ) ≤ min (1 / 2) (C * (a / 2) / (8 * H₀)) * k) (hκ : κ ≤ min (1 / 2) (C * (a / 2) / (8 * H₀))) (hfb : ∀ i z, |f i z| ≤ fb) (hF : ∀ ε R e b m Z z, F ε R e b m Z z = ∑ i ∈ Z, f i z) (hsupp : ∀ i, tsupport (f i) ⊆ {w | cubicalRadius (w - t18c4zR i) < t18c4radR i}) (hUsub : ∀ i, U i ⊆ s18CBall (t18c4zR i) (wm * t18c4radR i)) (hΘw : ∀ i w, (t18c4Θ Θ i).base.w.toContinuousMap w = Real.exp (-p.ξ.1 * f i w)) (hΘUi : ∀ i, (t18c4Θ Θ i).base.Ui ⊆ s18CBall (t18c4zR i) (wm * t18c4radR i)) (hΘU : ∀ i, (t18c4Θ Θ i).base.U ⊆ U i) (hΘc1 : ∀ i, (t18c4Θ Θ i).base.c1 ≤ c₁) (hΘf : ∀ i x, (t18c4Θ Θ i).base.f x ≤ 0 → f i x ≤ 0) (hΘa : ∀ i, 0 ≤ (t18c4Θ Θ i).base.a ∧ (t18c4Θ Θ i).base.a ≤ aH * c (t18c4radR i)) (hbl : 0 ≤ bl) (hbA : ∀ b, bA b ≤ bl * assemblyQ b) (hΘb : ∀ i, bl * c (t18c4radR i) ≤ (t18c4Θ Θ i).base.b) (hΘW : ∀ i, IsOpen (t18c4Θ Θ i).base.W ∧
      (t18c4Θ Θ i).base.W ⊆ {w | cubicalRadius (w - t18c4zR i) < ρc * t18c4radR i}) (hposW : ∀ i w, 0 < f i w → w ∈ (t18c4Θ Θ i).base.W) (hΘbuf : ∀ i m, (t18c4Θ Θ i).base.buffers m ⊆ s18CBall (t18c4zR i) (wm * t18c4radR i)) (hinactL : 0 ≤ inactL ∧ inactL ≤ inact₀) (hArestL : 0 ≤ ArestL ∧ ArestL ≤ Arest₀) (hΘrI : ∀ i, (t18c4Θ Θ i).base.rInactive ≤ ENNReal.ofReal (inactL * c (t18c4radR i))) (hΘrG : ∀ i, (t18c4Θ Θ i).base.rGeneral ≤ ENNReal.ofReal (ArestL * c (t18c4radR i))) (hharmsIn : T18HarmsInputC5 p D c K Θ) (hspanIn : T18DiscountedSpanInputC5 p D E c AUp ARev pRev pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ C B₀ M J
      θ₀ grid f F σ k θ v₀ εMax₀ Θ Work G Lcap ρ Ex aH K εc AHc N₀ Cw bw r₁ n N profL wm a ρc fb) (hWork5 : ∀ ω z j, Work ω z j → t18WorkR5 p D E c aH K Θ ω z j) (hctr : ∀ z J k, T18C5Ctr p.ξ.1 c K (Θ z J k) z ((64 : ℝ) ^ J) (Θ z J k).base.f (Θ z J k).base.U
      (Θ z J k).base.c1),
    T18PDc3cCoreBuilderFieldC5 p D E c AUp ARev pRev pt₁ pt₂ hpt₁ hpt₂ Wm₁ Wm₂ C B₀ M J θ₀ grid f
      U F σ r k θ v₀ κ θb bA c₁ εMax₀ Θ aD Work G Lcap ρ Ex aH K εc AHc N₀ Cw bw r₁ n N profL wm a

open Classical in
/-- **O14 — the ledger core at a.e. `ω`** (QAUDIT-9 §I10 O14, in D4-LedgerC4's form for the event
`event 3 ∩ t18LedgerSpanEvent` = event 4). -/
def T18F4O14 (p : Parameters) : Prop :=
  ∀ (D E : Rule p) (c : ℝ → ℝ) (AUp ARev pRev : ℝ) (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d) (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (C : ℝ) (hpt₁ : ∀ R, 0 < R → ∀ q, pt₁ R q ∈ cappedConstraint (0 : Space p.d) R) (hpt₂ : ∀ R, 0 < R → ∀ q, pt₂ R q ∈ cappedConstraint (0 : Space p.d) R) (B₀ : ℝ) {Lab : Type} [instLab : DecidableEq Lab] (nc J : ℕ) (θ₀ : ℝ) (grid : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → Finset Lab) (f : Lab → Space p.d → ℝ) (U : Lab → Set (Space p.d)) (F : ℝ → ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × Fin nc × Fin J × ℕ → ℕ → Finset Lab →
      C(Space p.d, ℝ)) (σ : ℤ) (r k : ℕ) (θ κ : ℝ) (θb bA : ℕ × Fin nc × Fin J × ℕ → ℝ) (c₁ bl Arest H₀ εMax₀ : ℝ) (zR : Lab → Space p.d) (radR : Lab → ℝ) (Θ : Lab → T18PDc3bArmData p.d) (aD : ℝ) (hgDae : ∀ᵐ ω ∂(i11Law p), ω ∈ s18GoodField p D) (hgEae : ∀ᵐ ω ∂(i11Law p), ω ∈ s18GoodField p E) (hfinae : ∀ R : ℝ, ∀ hR : 0 < R, ∀ e : (Fin p.d → ℚ) × (Fin p.d → ℚ), ∀ᵐ ω ∂(i11Law p),
      (D ω).toExtMetric.internal (cappedConstraint (0 : Space p.d) R)
        (⟨pt₁ R e.1, hpt₁ R hR e.1⟩, ⟨pt₂ R e.2, hpt₂ R hR e.2⟩) < ⊤) (hcpos : ∀ R, 0 < R → 0 < c R) (hc : ∀ r, 0 ≤ c r) (gm wm : ℝ) (hgm : 2 ≤ gm) (hgw : gm ≤ wm) (hradR : ∀ i, 0 < radR i) (hsuppR : ∀ i, tsupport (f i) ⊆ {w | cubicalRadius (w - zR i) < radR i}) (hsep : ∀ ε R e b, ∀ i ∈ grid ε R e b, ∀ j ∈ grid ε R e b, i ≠ j →
      wm * (radR i + radR j) < cubicalRadius (zR i - zR j)) (hUsub : ∀ j, U j ⊆ s18CBall (zR j) (wm * radR j)) (hlo : ∀ ε R e b, ∀ i ∈ grid ε R e b, R / 4 + wm * radR i ≤ cubicalRadius (zR i - 0)) (hhi : ∀ ε R e b, ∀ i ∈ grid ε R e b, cubicalRadius (zR i - 0) + wm * radR i ≤ 4 * R) (hposf : ∀ i w, 0 < f i w → cubicalRadius (w - zR i) < radR i / 2) (hxfar : ∀ ε R e b, ∀ i ∈ grid ε R e b, wm * radR i < cubicalRadius (pt₁ R e.1 - zR i)) (hyfar : ∀ ε R e b, ∀ i ∈ grid ε R e b, wm * radR i < cubicalRadius (pt₂ R e.2 - zR i)) (hyfar3 : ∀ ε R e b, ∀ i ∈ grid ε R e b, 3 * radR i ≤ cubicalRadius (pt₂ R e.2 - zR i)) (hvanR : ∀ ε R e b, ∀ i ∈ grid ε R e b, ∀ u : Space p.d, ‖u‖ = 1 →
      f i ((0 : Space p.d) + R • u) = 0) (hFsum : ∀ ε R e b m Z w, F ε R e b m Z w = ∑ i ∈ Z, f i w) (hbA : ∀ b, bl * assemblyQ b ≤ bA b) (hWopen : ∀ i, IsOpen (Θ i).base.W) (hWsub : ∀ i, (Θ i).base.W ⊆ s18CBall (zR i) (wm * radR i)) (hBsub : ∀ i, (Θ i).base.B ⊆ s18CBall (zR i) (wm * radR i)) (hbufB : ∀ i k, (Θ i).base.buffers k ⊆ (Θ i).base.B) (hbufK : ∀ ε R e b, ∀ i ∈ grid ε R e b, ∀ k,
      (Θ i).base.buffers k ⊆ cappedConstraint (0 : Space p.d) R) (hbuff : ∀ i k, ∀ w ∈ (Θ i).base.buffers k, f i w ≤ 0) (hposW : ∀ i w, 0 < f i w → w ∈ (Θ i).base.W) (hw : ∀ i w, (Θ i).base.w.toContinuousMap w = Real.exp (-p.ξ.1 * f i w)) (hfΘ : ∀ i w, (Θ i).base.f w ≤ 0 → f i w ≤ 0) (fb : ℝ) (hfb : ∀ i w, -fb ≤ f i w) (Λ' : ℝ) (hΛ' : 0 ≤ Λ') (hAΘ : ∀ i, Λ' * c (radR i) ≤ (Θ i).base.A) (rGL : ℝ) (hrGL : 0 ≤ rGL) (hrGΘ : ∀ i, (Θ i).base.rGeneral ≤ ENNReal.ofReal (rGL * c (radR i))) (hrGA : Real.exp (p.ξ.1 * fb) * rGL ≤ Arest) (hUoth : ∀ i j, i ≠ j → ∀ (k : ℕ) (j' : Fin k), U j ⊆ (Θ i).base.other k j') (hAUp : 0 < AUp) (haD : 0 < aD) (hH₀ : ∀ ε ∈ Ioo 0 εMax₀, (AUp + 2 * s18RecEta B₀ C ε) / aD ≤ H₀),
    ∀ Sel, S18RecordSelector p D pt₁ pt₂ Sel → ∀ ε ∈ Ioo 0 εMax₀, ∀ R : ℝ, ∀ hR : 0 < R,
      S18ScaleDensityAt θ (t18pdaProfLevels p D E c ARev pRev σ) ε R →
      ∀ e ∈ s18RecW Wm₁ C (ε ^ (B₀ + 1)) ×ˢ s18RecW Wm₂ C (ε ^ (B₀ + 1)),
      ∀ b ∈ assemblyBins nc J B₀ θ₀ ε, ∀ m ∈ Finset.Icc r k, ∀ᵐ ω ∂(i11Law p),
      let fam := ((grid ε R e b).powersetCard m).filter (fun Z => addFun ω (F ε R e b m Z) ∈
        i11FullOutputEvent3 p D E (Sel R e) f U Z (F ε R e b m Z) (cappedConstraint 0 R)
          ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ c R (θb b) (bA b) c₁
          ⌈κ * (m : ℝ)⌉₊ C (ε ^ (B₀ + 1))
          (AUp + 2 * s18RecEta B₀ C ε) zR radR aD (assemblyQ b) (t18Cert D E zR radR Θ) ∩
        t18LedgerSpanEvent p D (Sel R e) R ⟨pt₁ R e.1, hpt₁ R hR e.1⟩ ⟨pt₂ R e.2, hpt₂ R hR e.2⟩
          (fun i => (Θ i).base.W) zR radR c Λ' (assemblyQ b) Z (F ε R e b m Z))
      Nonempty (S18LedgerLabelCoreWV p D E (Sel R e) R ⟨pt₁ R e.1, hpt₁ R hR e.1⟩
        ⟨pt₂ R e.2, hpt₂ R hR e.2⟩ ω U f
        (fam.biUnion id) fam (i11RawUnit p c R 0) (bA b) ⌈κ * (m : ℝ)⌉₊ (assemblyQ b)
        (ε ^ (B₀ + 1)) C c₁ Arest bl H₀ (F ε R e b m) c)

/-- **O14 is proved** (D4-LedgerC4, `t18pdd_hlabLCV_E4`). -/
theorem t18F4_o14 (p : Parameters) : T18F4O14 p := by
  intro D E c AUp ARev pRev pt₁ pt₂ Wm₁ Wm₂ C hpt₁ hpt₂ B₀ Lab instLab nc J θ₀ grid f U F σ r k θ κ θb bA c₁ bl Arest H₀ εMax₀ zR radR Θ aD hgDae hgEae hfinae hcpos hc gm wm hgm hgw hradR hsuppR hsep hUsub hlo hhi hposf hxfar hyfar hyfar3 hvanR hFsum hbA hWopen hWsub hBsub hbufB hbufK hbuff hposW hw hfΘ fb hfb Λ' hΛ' hAΘ rGL hrGL hrGΘ hrGA hUoth hAUp haD hH₀
  exact @t18pdd_hlabLCV_E4 p D E c AUp ARev pRev pt₁ pt₂ Wm₁ Wm₂ C hpt₁ hpt₂ B₀ Lab instLab nc J θ₀ grid f U F σ r k θ κ θb bA c₁ bl Arest H₀ εMax₀ zR radR Θ aD hgDae hgEae hfinae hcpos hc gm wm hgm hgw hradR hsuppR hsep hUsub hlo hhi hposf hxfar hyfar hyfar3 hvanR hFsum hbA hWopen hWsub hBsub hbufB hbufK hbuff hposW hw hfΘ fb hfb Λ' hΛ' hAΘ rGL hrGL hrGΘ hrGA hUoth hAUp haD hH₀

/-- **O15 — `hEx` for the macro member** (QAUDIT-9 §I10 O15: the scaled crossing of the middle
shell at the origin; `0 < ℓ` is required — with `ℓ ≤ 0` the event `t18ExMac` is empty). The shell
member is O10, the chain member O9, the lower unit range D3c-hlo; `t18ExR5_hEx` assembles them. -/
def T18F4O15 (p : Parameters) : Prop :=
  0 < Q p → ∀ {D : Rule p}, Canonical p D → PreStrong p D → ∀ (c : ℝ → ℝ),
    I11RescalingProfile p D c → ∀ pUp : ℝ, 0 < pUp → ∃ ℓ : ℝ, 0 < ℓ ∧
      ∀ R : ℝ, 0 < R → (i11Law p).real (t18ExMac p D c ℓ R) ≤ pUp / 192

/-- **`hEx` for `t18ExR5`** (O15's assembly; the C5 copy of `t18ExR4_hEx`): bounds `pUp/192` on the
macro, shell and chain members and D3c-hlo's bound give the record's `pUp/48`. -/
theorem t18ExR5_hEx (p : Parameters) (hQ : 0 ≤ Q p) (D : Rule p) {E : Rule p} {c : ℝ → ℝ}
    (hprof : I11RescalingProfile p E c) (hratio : T18PDc3cProfileLowerRatio p c)
    (ℓ C b r₀ lam : ℝ) (n₁ n₂ N₁ : ℕ) (N₂ : ℝ → ℕ) (εc AHc : ℝ) (N : ℕ) {pUp ε₁ : ℝ}
    (hpUp : 0 < pUp) (hε₁ : 0 < ε₁)
    (hMac : ∀ R : ℝ, 0 < R → (i11Law p).real (t18ExMac p D c ℓ R) ≤ pUp / 192)
    (hShell : ∀ ε ∈ Ioo 0 ε₁, ∀ R : ℝ, 0 < R →
      (i11Law p).real (t18ExShellL p D C b r₀ lam n₁ n₂ N₁ (N₂ ε) R) ≤ pUp / 192)
    (hChain : ∀ ε ∈ Ioo 0 ε₁, ∀ R : ℝ, 0 < R →
      (i11Law p).real (t18ExChainD p D c εc AHc N ε R) ≤ pUp / 192) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀, ∀ R : ℝ, 0 < R →
      (i11Law p).real (t18ExR5 p D c ℓ C b r₀ lam n₁ n₂ N₁ (N₂ ε) εc AHc N (t18pdc3cB0 p) ε R) ≤
        pUp / 48 := by
  obtain ⟨ε₂, hε₂, H⟩ := t18pdc3c_hlo_event_real p hQ hprof hratio (pUp / 192) (by positivity)
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε R hR => ?_⟩
  have hε1 : ε ∈ Ioo 0 ε₁ := ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  exact t18ExR5_real_le p D c ℓ C b r₀ lam n₁ n₂ N₁ (N₂ ε) εc AHc N _ ε R pUp (hMac R hR)
    (hShell ε hε1 R hR) (hChain ε hε1 R hR) (H ε hε.1 (hε.2.trans_le (min_le_right _ _)) R hR)

end

/-! ## Field 4's Lean recount -/

/-- **Field 4's Lean recount** (QAUDIT-9 §I10, ruling Q50, with the repairs of O8-F4, O9-F4 and
D4-LedgerC4): one field per obligation O1–O15. -/
structure T18F4Obligations (p : Parameters) : Prop where
  /-- O1 — Lemma 13.28, existential over contract-satisfying label data (§I4). -/
  o1 : T18Lemma1328 p
  /-- O2 — the arm-environment marginal. -/
  o2 : T18F4O2 p
  /-- O3 — locality and null-measurability of `t18WorkR5`. -/
  o3 : T18F4O3 p
  /-- O4 — the union lemma for an arbitrary local `Work`. -/
  o4 : T18F4O4 p
  /-- O5 — L4 on the C5 contract. -/
  o5 : T18F4O5 p
  /-- O6 — L2: certificate → ledger obligation (proved: `t18F4_o6`). -/
  o6 : T18F4O6 p
  /-- O7 — the survivor's `hpath`/`thr` (proved: `t18F4_o7`). -/
  o7 : T18F4O7 p
  /-- O8 — the annular recurrence at a discounted geodesic (proved: `t18F4_o8`). -/
  o8 : T18F4O8 p
  /-- O9 — the chain event's probability, density form. -/
  o9 : T18F4O9 p
  /-- O10 — the local-buffer shell density (proved: `t18F4_o10`). -/
  o10 : T18F4O10 p
  /-- O11 — the survivor's outputs in event 4's span event. -/
  o11 : T18F4O11 p
  /-- O12 — the core's `hAΛ`, `hspanS`, `hinter`. -/
  o12 : T18F4O12 p
  /-- O13 — the core builder, C5. -/
  o13 : T18F4O13 p
  /-- O14 — the ledger core (proved: `t18F4_o14`). -/
  o14 : T18F4O14 p
  /-- O15 — `hEx`'s macro member. -/
  o15 : T18F4O15 p

/-- **The recount from the open obligations**: O6, O7, O8, O10 and O14 are proved. -/
theorem T18F4Obligations.of_open (p : Parameters) (o1 : T18Lemma1328 p) (o2 : T18F4O2 p)
    (o3 : T18F4O3 p) (o4 : T18F4O4 p) (o5 : T18F4O5 p) (o9 : T18F4O9 p) (o11 : T18F4O11 p)
    (o12 : T18F4O12 p) (o13 : T18F4O13 p) (o15 : T18F4O15 p) : T18F4Obligations p :=
  ⟨o1, o2, o3, o4, o5, t18F4_o6 p, t18F4_o7 p, t18F4_o8 p, o9, t18F4_o10 p, o11, o12, o13,
    t18F4_o14 p, o15⟩

/-! ## O16: the assembly -/

/-- **Field 4's C5 record data at T1's collar menus** (`T12F4RecordData` with the C5 record): the
`hdata` hypothesis of `s18_asm5PairPredecessorField_of_pathMenusPdC5`, verbatim, with the collar
points and sets of `t08ga_hmenu`. -/
def T12F4RecordDataC5 (p : Parameters) : Prop :=
  ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
    ∀ c : ℝ → ℝ, (∀ r, 0 ≤ c r) → I11RescalingProfile p E c →
    ∀ p₀ A₀ : ℝ, 0 < p₀ → 0 < A₀ →
    ∃ AUp pUp ARev pRev : ℝ, A₀ ≤ AUp ∧ 0 < pUp ∧ pUp ≤ p₀ ∧ A₀ ≤ ARev ∧ 0 < pRev ∧
      pRev ≤ p₀ ∧ ∀ (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (Cm K₀ δ₀ : ℝ),
        S18MenuOutputG p D c AUp pUp (t08gaPt₁ p D c) (t08gaPt₂ p D c) (t08gaU₁ p D c)
          (t08gaU₂ p D c) Wm₁ Wm₂ Cm K₀ δ₀ →
        ∀ b₂ : ℝ, (i11Upper p D E)⁻¹ < b₂ → i11Upper p E D / 2 ≤ b₂ → b₂ < i11Upper p E D →
        S18PairPredecessorDataRPdC5 p D E c AUp pUp ARev pRev (t08gaPt₁ p D c) (t08gaPt₂ p D c)
          (t08gaU₁ p D c) (t08gaU₂ p D c) Wm₁ Wm₂ Cm K₀ δ₀ b₂

/-- **O16** (QAUDIT-9 §I10): the null-measurability of event 4's span event and the assembly of the
C5 record data from the obligations (§I's `s18_measurableSet_spanClause` and
`t12F4RecordData_holds`). -/
def T18F4O16 (p : Parameters) : Prop :=
  S18SpanClauseNullMeas p ∧ (T18F4Obligations p → T12F4RecordDataC5 p)

/-- **The field `pairPredecessors` from the C5 record data at T1's menus** (the inputs other than
the record and the span-event measurability are discharged as in recount 10). -/
theorem s18_asm5PairPredecessorField_of_recordDataC5 (p : Parameters) (hQ : 0 < Q p)
    (hspanM : S18SpanClauseNullMeas p) (h : T12F4RecordDataC5 p) :
    S01.ASM5PairPredecessorField p :=
  s18_asm5PairPredecessorField_of_pathMenusPdC5 p hspanM
    (I13CanonicalBoundedBallsInput_holdsA (t18pdbc_xferA p hQ))
    (S15.t13acm_pairCor139A p (t18pdbc_xferA p hQ) (s09_uniformEstimates_holds p hQ))
    (t08gaPt₁ p) (t08gaPt₂ p) (t08gaU₁ p) (t08gaU₂ p) (t08ga_hmenu p hQ) h

/-- **R8-F4Final: field 4 from its Lean recount** (O16's assembly): the obligations O1–O15 and O16
give `ASM5PairPredecessorField p`. -/
theorem s18_asm5PairPredecessorField_of_obligations (p : Parameters) (hQ : 0 < Q p)
    (h : T18F4Obligations p) (h16 : T18F4O16 p) : S01.ASM5PairPredecessorField p :=
  s18_asm5PairPredecessorField_of_recordDataC5 p hQ h16.1 (h16.2 h)

/-- The same from the ten open obligations (O6, O7, O8, O10, O14 proved). -/
theorem s18_asm5PairPredecessorField_of_openObligations (p : Parameters) (hQ : 0 < Q p)
    (o1 : T18Lemma1328 p) (o2 : T18F4O2 p) (o3 : T18F4O3 p) (o4 : T18F4O4 p) (o5 : T18F4O5 p)
    (o9 : T18F4O9 p) (o11 : T18F4O11 p) (o12 : T18F4O12 p) (o13 : T18F4O13 p)
    (o15 : T18F4O15 p) (h16 : T18F4O16 p) : S01.ASM5PairPredecessorField p :=
  s18_asm5PairPredecessorField_of_obligations p hQ
    (T18F4Obligations.of_open p o1 o2 o3 o4 o5 o9 o11 o12 o13 o15) h16

end PositiveQMetric

end

#print axioms PositiveQMetric.T18PDc3cCoreBuilderC5
#print axioms PositiveQMetric.T18CoreBuilderPremC5
#print axioms PositiveQMetric.T18PDc3cCoreBuilderFieldC5
#print axioms PositiveQMetric.T18HarmsInputC5
#print axioms PositiveQMetric.T18DiscountedSpanInputC5
#print axioms PositiveQMetric.T18SurvivorSpanEventC5
#print axioms PositiveQMetric.T18F4O2
#print axioms PositiveQMetric.T18F4O3
#print axioms PositiveQMetric.T18F4O4
#print axioms PositiveQMetric.T18F4O5
#print axioms PositiveQMetric.T18F4O6
#print axioms PositiveQMetric.t18F4_o6
#print axioms PositiveQMetric.T18F4O7
#print axioms PositiveQMetric.t18F4_o7_of_o6
#print axioms PositiveQMetric.t18F4_o7
#print axioms PositiveQMetric.T18F4O8
#print axioms PositiveQMetric.t18F4_o8
#print axioms PositiveQMetric.T18F4O9
#print axioms PositiveQMetric.T18F4O10
#print axioms PositiveQMetric.t18F4_o10
#print axioms PositiveQMetric.T18F4O11
#print axioms PositiveQMetric.T18F4O12
#print axioms PositiveQMetric.T18F4O13
#print axioms PositiveQMetric.T18F4O14
#print axioms PositiveQMetric.t18F4_o14
#print axioms PositiveQMetric.T18F4O15
#print axioms PositiveQMetric.t18ExR5_hEx
#print axioms PositiveQMetric.T18F4Obligations
#print axioms PositiveQMetric.T18F4Obligations.of_open
#print axioms PositiveQMetric.T12F4RecordDataC5
#print axioms PositiveQMetric.T18F4O16
#print axioms PositiveQMetric.s18_asm5PairPredecessorField_of_recordDataC5
#print axioms PositiveQMetric.s18_asm5PairPredecessorField_of_obligations
#print axioms PositiveQMetric.s18_asm5PairPredecessorField_of_openObligations
