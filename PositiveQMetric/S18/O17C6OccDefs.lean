import PositiveQMetric.S18.T18O2F4

/-!
# O17C6-Occ: the statement of field 4's obligation O17C6 (QAUDIT-9 §J3, §J8 item 10)

R9-C6 had not landed `T18C6Consts`/`T18OccClauseC6` when this packet started (HEAD b3948ab46), so
the three definitions of QAUDIT-9 §J that O17C6 uses are copied verbatim here under the prefix
`t18o17_` (only the names change):

* `t18o17_T18C6Consts` = §J1's `T18C6Consts`;
* `t18o17_T18OccClauseC6` = §J3's `T18OccClauseC6`;
* `t18o17_T18F4O17C6` = §J8's `T18F4O17C6` (the target, exactly as typed).

Bridge once R9-C6 lands: a `T18C6Consts` record maps field-for-field to `t18o17_T18C6Consts`, and the
clause and the obligation are then equal by `rfl`.

The corrected form (`t18o17_T18OccClauseInC6`, `t18o17_T18F4O17C6In`) is stated in the last section;
it is proved in `O17C6Occ.lean` (`t18o17_F4O17C6In_holds`). Report: `planning/reports/O17C6-Occ.md`.
-/

set_option autoImplicit false

noncomputable section

namespace PositiveQMetric

open Set MeasureTheory
open scoped _root_.ENNReal
open Assembly Interfaces HigherDimLQGMetric

/-! ## §J verbatim, prefixed -/

/-- §J1's `T18C6Consts`, verbatim (C6 constants: `T18C5Consts` with the band inverted, collar
outside the bump, `ρc = 2`, and two clauses that block degenerate arm classes). -/
structure t18o17_T18C6Consts where
  a_f : ℝ
  b_f : ℝ
  ρc : ℝ
  Hm : ℝ
  αm : ℝ
  βm : ℝ
  ℓm : ℝ
  ℓp : ℝ
  a' : ℝ
  b' : ℝ
  A' : ℝ
  rI : ℝ
  rG : ℝ
  Λ' : ℝ
  wm : ℝ
  h_af   : 0 < a_f
  h_band : a_f < 1 / 2 ∧ ρc = 2 ∧ 2 * ρc < b_f ∧ b_f ≤ wm
  h_mod  : 0 < Hm ∧ 0 < αm ∧ αm ≤ 1 ∧ 0 < βm
  h_clk  : 0 < ℓm ∧ ℓm ≤ ℓp
  h_nondeg : ρc < Hm * ℓp ^ αm
  h_thr  : 0 < a' ∧ 0 < b' ∧ 0 < A' ∧ 0 < rI ∧ 0 < rG
  h_span : Λ' ≤ A'
  h_wm   : 2 * ρc ≤ wm

/-- §J3's `T18OccClauseC6`, verbatim: the paper's closed occupation condition at collar points,
two-sided, in label units. -/
def t18o17_T18OccClauseC6 (p : Parameters) (c : ℝ → ℝ) (K : t18o17_T18C6Consts) (z : Space p.d)
    (r : ℝ) (ω : Distribution p.d) (P : ℝ → Space p.d) (L : ℝ) : Prop :=
  ∀ τ ∈ Icc 0 L, P τ ∈ t18o2Col K.ρc z r → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    (∀ t ∈ Icc τ L, (∀ s ∈ Icc τ t, ‖P s - P τ‖ ≤ δ * r) →
        t - τ ≤ K.Hm * i11RawUnit p c r z ω * δ ^ K.βm) ∧
    (∀ t ∈ Icc 0 τ, (∀ s ∈ Icc t τ, ‖P s - P τ‖ ≤ δ * r) →
        τ - t ≤ K.Hm * i11RawUnit p c r z ω * δ ^ K.βm)

/-- **§J8's obligation O17C6, exactly as typed** (the occupation clause's probability, density
form): every constrained geodesic whose `4r`-ball visit span is `≤ AH u` and whose ends are far
satisfies the occupation clause at `(z, r)`, outside probability `q₅`. -/
def t18o17_T18F4O17C6 (p : Parameters) : Prop :=
  0 < Q p → ∀ {D : Rule p}, Canonical p D → PreStrong p D → ∀ (c : ℝ → ℝ), I11RescalingProfile p D c →
  ∀ (AH : ℝ), 0 < AH → ∀ q₅ : ℝ, 0 < q₅ → ∃ Hm βm : ℝ, 0 < Hm ∧ 0 < βm ∧
  ∀ K : t18o17_T18C6Consts, K.ρc = 2 → K.Hm = Hm → K.βm = βm → ∀ r : ℝ, 0 < r → ∀ z : Space p.d,
    i11Law p {ω | ¬ ∀ (R L : ℝ) (Q : ℝ → cappedConstraint (0 : Space p.d) R),
      ConstrainedGeodesic (D ω).toExtMetric (cappedConstraint (0 : Space p.d) R) Q 0 L →
      HasUnitSpeedOn ((D ω).toExtMetric.pt ∘ fun τ => (Q τ : Space p.d)) (Icc 0 L) →
      (∀ τ₁ ∈ Icc 0 L, ∀ τ₂ ∈ Icc 0 L, cubicalRadius ((Q τ₁ : Space p.d) - z) ≤ 4 * r →
        cubicalRadius ((Q τ₂ : Space p.d) - z) ≤ 4 * r → τ₂ - τ₁ ≤ AH * i11RawUnit p c r z ω) →
      R / 16 < cubicalRadius ((Q 0 : Space p.d) - z) → R / 16 < cubicalRadius ((Q L : Space p.d) - z) →
      t18o17_T18OccClauseC6 p c K z r ω (fun τ => (Q τ : Space p.d)) L} ≤ ENNReal.ofReal q₅

/-! ## The corrected form -/

/-- **The occupation clause at the inner part of the collar** (`2r ≤ ρ ≤ 5r/2`): §J3's clause at
the collar points `P τ` with `cubicalRadius (P τ - z) ≤ 5r/2`. The consumers of §J (the arm codes
of `T18PDc3bModulusC6`; O5C6 "at the contact and the last exit") use the clause only at the
contact and the last exit, both on the collar's inner level `ρ = ρc r = 2r`. -/
def t18o17_T18OccClauseInC6 (p : Parameters) (c : ℝ → ℝ) (K : t18o17_T18C6Consts) (z : Space p.d)
    (r : ℝ) (ω : Distribution p.d) (P : ℝ → Space p.d) (L : ℝ) : Prop :=
  ∀ τ ∈ Icc 0 L, P τ ∈ t18o2Col K.ρc z r → cubicalRadius (P τ - z) ≤ 5 * r / 2 →
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    (∀ t ∈ Icc τ L, (∀ s ∈ Icc τ t, ‖P s - P τ‖ ≤ δ * r) →
        t - τ ≤ K.Hm * i11RawUnit p c r z ω * δ ^ K.βm) ∧
    (∀ t ∈ Icc 0 τ, (∀ s ∈ Icc t τ, ‖P s - P τ‖ ≤ δ * r) →
        τ - t ≤ K.Hm * i11RawUnit p c r z ω * δ ^ K.βm)

/-- **O17C6, corrected form.** §J8's statement with three changes, each needed by the proof and
harmless for the consumer (labels at mesoscopic scale `r ≪ R` with `R ≤ |z|_∞ ≤ 2R`):
* the clause at the inner part of the collar only (`t18o17_T18OccClauseInC6`, `ρ ≤ 5r/2`);
* the ends lie outside the `4r`-box (`4r < |end - z|_∞`; implied by the typed `R/16`-far ends when
  `64 r ≤ R`, and it is the core's own `hxfar`/`hyfar` at `gm = 2`);
* the `4r`-box about `z` lies in the geodesic's constraint `K_{0,R}` (the all-arm connectors near
  the label must be admissible competitors of the constrained geodesic). -/
def t18o17_T18F4O17C6In (p : Parameters) : Prop :=
  0 < Q p → ∀ {D : Rule p}, Canonical p D → PreStrong p D → ∀ (c : ℝ → ℝ), I11RescalingProfile p D c →
  ∀ (AH : ℝ), 0 < AH → ∀ q₅ : ℝ, 0 < q₅ → ∃ Hm βm : ℝ, 0 < Hm ∧ 0 < βm ∧
  ∀ K : t18o17_T18C6Consts, K.ρc = 2 → K.Hm = Hm → K.βm = βm → ∀ r : ℝ, 0 < r → ∀ z : Space p.d,
    i11Law p {ω | ¬ ∀ (R L : ℝ) (Q : ℝ → cappedConstraint (0 : Space p.d) R),
      ConstrainedGeodesic (D ω).toExtMetric (cappedConstraint (0 : Space p.d) R) Q 0 L →
      HasUnitSpeedOn ((D ω).toExtMetric.pt ∘ fun τ => (Q τ : Space p.d)) (Icc 0 L) →
      (∀ τ₁ ∈ Icc 0 L, ∀ τ₂ ∈ Icc 0 L, cubicalRadius ((Q τ₁ : Space p.d) - z) ≤ 4 * r →
        cubicalRadius ((Q τ₂ : Space p.d) - z) ≤ 4 * r → τ₂ - τ₁ ≤ AH * i11RawUnit p c r z ω) →
      R / 16 < cubicalRadius ((Q 0 : Space p.d) - z) → R / 16 < cubicalRadius ((Q L : Space p.d) - z) →
      4 * r < cubicalRadius ((Q 0 : Space p.d) - z) → 4 * r < cubicalRadius ((Q L : Space p.d) - z) →
      (∀ w : Space p.d, cubicalRadius (w - z) ≤ 4 * r → w ∈ cappedConstraint (0 : Space p.d) R) →
      t18o17_T18OccClauseInC6 p c K z r ω (fun τ => (Q τ : Space p.d)) L} ≤ ENNReal.ofReal q₅

/-- The corrected clause is the restriction of §J's clause: §J's clause implies it. -/
theorem t18o17_occClauseIn_of_occClause {p : Parameters} {c : ℝ → ℝ} {K : t18o17_T18C6Consts}
    {z : Space p.d} {r : ℝ} {ω : Distribution p.d} {P : ℝ → Space p.d} {L : ℝ}
    (h : t18o17_T18OccClauseC6 p c K z r ω P L) : t18o17_T18OccClauseInC6 p c K z r ω P L :=
  fun τ hτ hcol _ δ hδ hδ1 => h τ hτ hcol δ hδ hδ1

/-- The corrected obligation is weaker than §J8's: the typed form implies it. -/
theorem t18o17_F4O17C6In_of_F4O17C6 {p : Parameters} (h : t18o17_T18F4O17C6 p) :
    t18o17_T18F4O17C6In p := by
  intro hQ D hD hDpre c hc AH hAH q₅ hq₅
  obtain ⟨Hm, βm, hHm, hβm, hK⟩ := h hQ hD hDpre c hc AH hAH q₅ hq₅
  refine ⟨Hm, βm, hHm, hβm, fun K hρ hH hβ r hr z => le_trans (measure_mono ?_) (hK K hρ hH hβ r hr z)⟩
  intro ω hω hall
  apply hω
  intro R L Q hg hu hspan h0 hL _ _ _
  exact t18o17_occClauseIn_of_occClause (hall R L Q hg hu hspan h0 hL)

end PositiveQMetric

#print axioms PositiveQMetric.t18o17_occClauseIn_of_occClause
#print axioms PositiveQMetric.t18o17_F4O17C6In_of_F4O17C6
