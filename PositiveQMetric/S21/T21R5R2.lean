import PositiveQMetric.S21.T21R5W
import PositiveQMetric.S08.PathAttachGeodesic
import PositiveQMetric.S18.PathContactNotRefuted

/-!
# T21-R5R2: `S21TransferCountData` from the repaired bundle `T21R5InputR2`

`T21R5InputR` (`S21/T21R5R.lean`) was refuted twice, and T08-PA showed that the first repair
suggested for it fails as well:
* **T21-R5A** (`S21/T21R5A.lean`): its attachment is stated at `S21GoodContact`, which admits the
  zero-length geodesic, so every collar point is a contact (`t21r5A_target_iff_region`). That is
  false where the collar has singular points (`t21r5A_target_false_of_singular`).
* **T21-R5W** (`S21/T21R5W.lean`): its working field is PR-SV-18's dense input for **every**
  radius. This contradicts grid-supported labels (`t21r5w_dense_grid_false`).
* **T08-PA** (`S08/PathAttachThick.lean`): attachment at **one-sided** crossing/path contacts fails
  for `Q² < d − 1`, because such contacts can be thick points. The class repairs to **two-sided**
  contacts, i.e. points of the parent geodesic of a capped witness (`S08GeodesicContact`), where
  Lemma 13.13's occupation bound excludes thick points.

`T21R5InputR2` differs from `T21R5InputR` in three conjuncts and keeps the rest verbatim:
1. **Attachment at two-sided good contacts.** `T21R5GeoContact D E 1 C (A_H s) V` is a good contact
   (`S21GoodContact`) that is also a point of a `K_{0,1}`-geodesic from `{ρ = 1/2}` to `{ρ = 3}` of
   `D`-length `≤ A_H s` (`S08GeodesicContact`).
   - The attachment uses δ-indexed vertex sets (`T21R5AttachmentInputR`).
   - The consumer only accesses points of the parent of a capped witness, so it needs nothing more
     (`t21r5r2_menu_data_of_cappedWitness`, via `s08pa_geodesicContact_of_parent`).
2. **The working field at radius one only** (`T21R5DenseWorkingAt … 1`). This is the only radius
   the consumer uses.
3. **The upper-range environment as an event of small probability.**
   - It is stated as `∀ η_U > 0, ∃ ε_U > 0, ∀ ε < ε_U, P{¬ S21UpperEnv} ≤ η_U` instead of holding
     for every field.
   - Its failure joins the bad set (`t21r5r2_transferCountData_assembled`).

Results:
- `t21r5_transferCountDataR2` proves `S21TransferCountData` in IF-15's consumer form from
  `T21R5InputR2`.
- The `Interfaces` section restates IF-15's `I15S21Sublevel(D3)` and `Asm6TransferCountField` for it.

Why none of the four refutations applies (`### Non-refutation`):
* **T21-R5a.** The vertex sets move with `δ`, as in T21-R5R.
* **T21-R5A.**
  - Two-sided contacts are nonsingular for `D` (`t21r5r2_geodesicContact_nonsingular`) and, under
    `E ≤ C D`, for `E` (`t21r5r2_geoContact_nonsingular`).
  - Limits of two-sided contacts are nonsingular too
    (`t21r5r2_geodesicContact_closure_nonsingular`).
  - So a singular point is never a contact (`t21r5r2_singular_not_geoContact`).
* **T08-PA.**
  - Escaping a ball around a two-sided contact costs at most the parent's visit span of that ball
    (`t21r5r2_escape_le_visitSpan`).
  - So once Lemma 13.13 bounds the span, T08-PA's barrier cannot hold
    (`t21r5r2_no_barrier_of_visitSpan`).
* **T21-R5W.** The radius-one working field, the dense level sets and the grid support hold
  together for the grid-site labels (`t21r5r2_working_consistent`). The grid-site good levels of
  those labels are all levels (`t21r5r2_gridGoodLevels_univ`).

Each changed conjunct is implied by the old one (`t21r5r2_of_inputR`), so the repair only weakens
the bundle.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly HigherDimLQGMetric S15


/-! ### The two-sided contact class and its attachment property -/

/-- **Two-sided good contact** (the paper's eligible contacts, text 3469–3478; T08-PA's repair
class). `x` is a good contact of the competitor `A` in the collar `V` (`S21GoodContact`, SV-21.2)
and lies on a Euclidean-continuous `K_{0,R}`-geodesic of `A`-length `≤ L` from `{ρ = R/2}` to
`{ρ = 3R}` (`S08GeodesicContact`). -/
def T21R5GeoContact {d : ℕ} (A B : ExtMetric (Space d)) (R C L : ℝ) (V : Set (Space d))
    (x : Space d) : Prop :=
  S21GoodContact A B (cappedConstraint 0 R) V C x ∧ S08GeodesicContact A R L x

/-- The attachment property at two-sided good contacts: `S21GoodContactAttachment` restricted to
`T21R5GeoContact`. Every such contact reaches some menu point of `M` at `E(·,·;U)` cost at most
`r`. -/
def T21R5GeoAttachment {d : ℕ} (A B : ExtMetric (Space d)) (R C L r : ℝ)
    (V U M : Set (Space d)) : Prop :=
  ∀ x, T21R5GeoContact A B R C L V x → ∃ q ∈ M, x ∈ s21EndpointSet B V U q r

/-- Rational accesses of all two-sided good contacts give the attachment property. -/
theorem t21r5r2_attachment_of_access {d : ℕ} (A B : ExtMetric (Space d)) (R C L r : ℝ)
    (V U : Set (Space d)) (W : Finset (Fin d → ℚ))
    (h : ∀ x, T21R5GeoContact A B R C L V x → ∃ v ∈ W, RationalAccess B U x v r) :
    T21R5GeoAttachment A B R C L r V U (HigherDimLFPP.ratPt '' (W : Set (Fin d → ℚ))) := by
  intro x hx
  obtain ⟨v, hv, hxU, hvU, hacc⟩ := h x hx
  exact ⟨HigherDimLFPP.ratPt v, ⟨v, hv, rfl⟩, hx.1.1, hacc⟩

/-- The old attachment property (`S21GoodContactAttachment`) gives the new one. -/
theorem t21r5r2_geoAttachment_of_goodContact {d : ℕ} {A B : ExtMetric (Space d)} {R C L r : ℝ}
    {V U M : Set (Space d)}
    (h : S21GoodContactAttachment A B (cappedConstraint 0 R) V U M C r) :
    T21R5GeoAttachment A B R C L r V U M := by
  rintro x ⟨⟨hxV, L', Q, hgeo, hunit, t, ht, hgood, rfl⟩, -⟩
  exact h L' Q hgeo hunit t ht hgood hxV


open LQGMetric.MetricGeometry in
/-- `s21_menu_data_of_cappedWitness` with the attachment at two-sided good contacts
(`T21R5GeoAttachment`): the two accessed contacts are points of the capped witness's parent
(`s08pa_geodesicContact_of_parent`). -/
theorem t21r5r2_menu_data_of_cappedWitness {d : ℕ} (A B : ExtMetric (Space d))
    {R C u s AH a₀ ℓ₀ η δ β₁ β₁' β₂ β₂' : ℝ}
    (hR : 0 < R) (hC : 0 < C) (hs : 0 < s) (huC : u ≤ C)
    (hβ₁ : 1 ≤ β₁) (hβ₁' : β₁ < β₁') (hβ₁₂ : β₁' < β₂) (hβ₂ : β₂ < β₂') (hβ₂' : β₂' ≤ 2)
    (hη : 0 ≤ η) (hbad : (C - u) * AH * 10 < C * a₀) (hδ : (C - u) * AH + 4 * η ≤ δ)
    {V₁ V₂ U₁ U₂ M₁ M₂ : Set (Space d)}
    (hV₁ : ∀ x : Space d, β₁ * R ≤ cubicalRadius (x - 0) → cubicalRadius (x - 0) ≤ β₁' * R →
      x ∈ V₁)
    (hV₂ : ∀ x : Space d, β₂ * R ≤ cubicalRadius (x - 0) → cubicalRadius (x - 0) ≤ β₂' * R →
      x ∈ V₂)
    (hU₁ : U₁ ⊆ cappedConstraint 0 R) (hU₂ : U₂ ⊆ cappedConstraint 0 R)
    (hcomp : ∀ x y, B (x, y) ≤ ENNReal.ofReal C * A (x, y))
    (hcross₁ : ∀ x y : cappedConstraint (0 : Space d) R,
      cubicalRadius ((x : Space d) - 0) = β₁ * R → cubicalRadius ((y : Space d) - 0) = β₁' * R →
        ENNReal.ofReal (a₀ * s) ≤ A.internal (cappedConstraint 0 R) (x, y))
    (hcross₂ : ∀ x y : cappedConstraint (0 : Space d) R,
      cubicalRadius ((x : Space d) - 0) = β₂ * R → cubicalRadius ((y : Space d) - 0) = β₂' * R →
        ENNReal.ofReal (a₀ * s) ≤ A.internal (cappedConstraint 0 R) (x, y))
    (hsep : ∀ x ∈ V₁, ∀ y ∈ V₂, ENNReal.ofReal (ℓ₀ * s) ≤
      LQGMetric.MetricGeometry.internalEDist (A.pt '' cappedConstraint 0 R) (A.pt x) (A.pt y))
    (hatt₁ : T21R5GeoAttachment A B R C (AH * s) (η * s) V₁ U₁ M₁)
    (hatt₂ : T21R5GeoAttachment A B R C (AH * s) (η * s) V₂ U₂ M₂)
    (hW : CappedWitness A B 0 R u s AH) :
    S21MenuEndpointData A B (cappedConstraint 0 R) V₁ V₂ U₁ U₂ M₁ M₂ C s η δ ℓ₀ AH := by
  set K := cappedConstraint (0 : Space d) R with hK
  obtain ⟨a, b, P, u', v', hab, hgeo, hunit, hcont, hlenb, hPa, hPb, hau, huv, hvb, hPu, hPv,
    hband, hratio⟩ := hW
  have hlenab : A.len (fun t => (P t : Space d)) a b = ENNReal.ofReal (b - a) :=
    curveLength_of_hasUnitSpeedOn_Icc hunit ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have hfin : A.internal K (P a, P b) ≠ ⊤ := by
    rw [← hgeo.2, hlenab]; exact ENNReal.ofReal_ne_top
  have hsub : ConstrainedGeodesic A K P u' v' :=
    constrained_geodesic_subconstraint A (subset_refl K) P hgeo hfin hau huv.le hvb
  set L₀ := v' - u' with hL₀def
  let Q : ℝ → K := fun t => P (t + u')
  have hQgeo : ConstrainedGeodesic A K Q 0 L₀ := constrainedGeodesic_shift A K hsub
  have hQunit : HasUnitSpeedOn (A.pt ∘ fun t => (Q t : Space d)) (Icc 0 L₀) := by
    have h1 : HasUnitSpeedOn (A.pt ∘ fun t => (P t : Space d)) (Icc (0 + u') (L₀ + u')) := by
      rw [zero_add, hL₀def, sub_add_cancel]
      exact hasUnitSpeedOn_mono_Icc hunit hau hvb
    exact PositiveQMetric.hasUnitSpeedOn_comp_add h1
  have hL₀ : 0 < L₀ := by rw [hL₀def]; linarith
  have hL₀AH : L₀ ≤ AH * s := by rw [hL₀def]; linarith
  have hCu : 0 ≤ C - u := by linarith
  have e0 : Q 0 = P u' := by show P (0 + u') = P u'; rw [zero_add]
  have eL : Q L₀ = P v' := by show P (v' - u' + u') = P v'; rw [sub_add_cancel]
  -- near-maximality of the middle piece
  have hlenuv : A.len (fun t => (P t : Space d)) u' v' = ENNReal.ofReal L₀ :=
    curveLength_of_hasUnitSpeedOn_Icc hunit ⟨hau, huv.le.trans hvb⟩
      ⟨hau.trans huv.le, hvb⟩ huv.le
  have hfinQ : ∀ x ∈ Icc 0 L₀, ∀ y ∈ Icc 0 L₀, B.internal K (Q x, Q y) ≠ ⊤ :=
    fun x hx y hy => s21_subarc_internal_ne_top A B K Q hC hcomp hQgeo.1 hQunit hx hy
  have hfinB : B.internal K (Q 0, Q L₀) ≠ ⊤ :=
    hfinQ 0 ⟨le_rfl, hL₀.le⟩ L₀ ⟨hL₀.le, le_rfl⟩
  set Δ := (C - u) * L₀ with hΔdef
  have hΔ : 0 ≤ Δ := mul_nonneg hCu hL₀.le
  have hnear : C * L₀ - Δ ≤ (B.internal K (Q 0, Q L₀)).toReal := by
    have hu0 : 0 ≤ u * L₀ ∨ u * L₀ < 0 := le_or_gt 0 (u * L₀)
    have hlt : ENNReal.ofReal (u * L₀) < B.internal K (Q 0, Q L₀) := by
      rw [e0, eL, ENNReal.ofReal_mul' hL₀.le]
      rw [hlenuv] at hratio
      exact hratio
    have : u * L₀ ≤ (B.internal K (Q 0, Q L₀)).toReal := by
      rcases hu0 with h0 | h0
      · exact ((ENNReal.ofReal_lt_iff_lt_toReal h0 hfinB).mp hlt).le
      · exact h0.le.trans ENNReal.toReal_nonneg
    have e : C * L₀ - (C - u) * L₀ = u * L₀ := by ring
    rw [hΔdef, e]; exact this
  -- the bad times
  have hBad := badTimes_volume_le_of_unitSpeed A B K Q hC hΔ (by positivity : (0 : ℝ) < C / 2)
    hcomp hQgeo.1 hQunit hnear
  have hAH0 : 0 ≤ AH := by
    by_contra hneg
    push Not at hneg
    have : AH * s < 0 := mul_neg_of_neg_of_pos hneg hs
    linarith
  have ha₀s : 0 < a₀ * s := by
    have h1 : 0 ≤ (C - u) * AH * 10 := by positivity
    have ha₀ : 0 < a₀ := by
      by_contra hle
      push Not at hle
      have : C * a₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hC.le hle
      linarith
    positivity
  have hBad' : volume (s21_badTimes B K Q L₀ hfinQ C (C / 2)) < ENNReal.ofReal (a₀ * s) := by
    refine hBad.trans_lt ((ENNReal.ofReal_lt_ofReal_iff ha₀s).mpr ?_)
    have hΔle : Δ ≤ (C - u) * (AH * s) := mul_le_mul_of_nonneg_left hL₀AH hCu
    have h2 : (C - u) * AH * 10 * s < C * a₀ * s := mul_lt_mul_of_pos_right hbad hs
    rw [div_lt_iff₀ (by positivity)]
    calc 5 * Δ ≤ 5 * ((C - u) * (AH * s)) := by linarith
      _ = (C - u) * AH * 10 * s / 2 := by ring
      _ < C * a₀ * s / 2 := by linarith
      _ = a₀ * s * (C / 2) := by ring
  -- the radius along the middle piece
  have hQc : ContinuousOn (fun t => (Q t : Space d)) (Icc 0 L₀) :=
    hcont.comp (continuous_id.add continuous_const).continuousOn
      (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hρc : ContinuousOn (fun t => cubicalRadius ((Q t : Space d) - 0)) (Icc 0 L₀) :=
    (continuous_cubicalRadius.comp (continuous_sub_right (0 : Space d))).comp_continuousOn hQc
  have hρ0 : cubicalRadius ((Q 0 : Space d) - 0) = R := by rw [e0]; exact hPu
  have hρL : cubicalRadius ((Q L₀ : Space d) - 0) = 2 * R := by rw [eL]; exact hPv
  have hcl (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ L₀) :
      A.internal K (Q x, Q y) ≤ ENNReal.ofReal (y - x) :=
    calc A.internal K (Q x, Q y) ≤ A.len (fun t => (Q t : Space d)) x y :=
          A.internal_le_len K ⟨hxy, hQgeo.1.2.mono (Icc_subset_Icc hx hy)⟩
            (fun t _ => (Q t).property)
      _ = ENNReal.ofReal (y - x) :=
          curveLength_of_hasUnitSpeedOn hQunit ⟨hx, hxy.trans hy⟩ ⟨hx.trans hxy, hy⟩
  -- first band
  have hRβ : ∀ {x y : ℝ}, x < y → x * R < y * R := fun h => mul_lt_mul_of_pos_right h hR
  have ha₁ : cubicalRadius ((Q 0 : Space d) - 0) ≤ β₁ * R := by
    rw [hρ0]; exact le_mul_of_one_le_left hR.le hβ₁
  have hb₁ : β₁' * R ≤ cubicalRadius ((Q L₀ : Space d) - 0) := by
    rw [hρL]; exact mul_le_mul_of_nonneg_right (by linarith) hR.le
  obtain ⟨τ₁, τ₂, h0τ₁, hτ₁₂, hτ₂L, hρτ₁, hρτ₂, hband₁⟩ :=
    s21_band_crossing (f := fun t => cubicalRadius ((Q t : Space d) - 0))
      (c₁ := β₁ * R) (c₂ := β₁' * R) hL₀.le hρc ha₁ (hRβ hβ₁') hb₁
  have hρτ₂' : cubicalRadius ((Q τ₂ : Space d) - 0) = β₁' * R := hρτ₂
  -- second band
  have ha₂ : cubicalRadius ((Q τ₂ : Space d) - 0) ≤ β₂ * R := by
    rw [hρτ₂']; exact (hRβ hβ₁₂).le
  have hb₂ : β₂' * R ≤ cubicalRadius ((Q L₀ : Space d) - 0) := by
    rw [hρL]; exact mul_le_mul_of_nonneg_right hβ₂' hR.le
  obtain ⟨τ₃, τ₄, hτ₂₃, hτ₃₄, hτ₄L, hρτ₃, hρτ₄, hband₂⟩ :=
    s21_band_crossing (f := fun t => cubicalRadius ((Q t : Space d) - 0))
      (c₁ := β₂ * R) (c₂ := β₂' * R) hτ₂L
      (hρc.mono (Icc_subset_Icc (h0τ₁.trans hτ₁₂.le) le_rfl)) ha₂ (hRβ hβ₂) hb₂
  have hρτ₃' : cubicalRadius ((Q τ₃ : Space d) - 0) = β₂ * R := hρτ₃
  have hτ₂₃' : τ₂ < τ₃ := lt_of_le_of_ne hτ₂₃ fun h => by
    rw [h, hρτ₃'] at hρτ₂'
    have := hRβ hβ₁₂
    linarith
  have hlen1 : a₀ * s ≤ τ₂ - τ₁ := by
    have h := (hcross₁ (Q τ₁) (Q τ₂) hρτ₁ hρτ₂).trans
      (hcl τ₁ τ₂ h0τ₁ hτ₁₂.le hτ₂L)
    exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp h
  have hlen2 : a₀ * s ≤ τ₄ - τ₃ := by
    have h := (hcross₂ (Q τ₃) (Q τ₄) hρτ₃ hρτ₄).trans
      (hcl τ₃ τ₄ (h0τ₁.trans (hτ₁₂.le.trans hτ₂₃)) hτ₃₄.le hτ₄L)
    exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp h
  obtain ⟨t₁, t₂, ht₁₂, hb₁, hb₂, ht₁I, ht₂I, hx₁V, hx₂V⟩ :=
    s21_good_contacts_in_bands (fun t => (Q t : Space d))
      (s21_badTimes B K Q L₀ hfinQ C (C / 2)) hτ₂₃'
      (fun t ht => hV₁ _ (hband₁ t ht).1 (hband₁ t ht).2)
      (fun t ht => hV₂ _ (hband₂ t ht).1 (hband₂ t ht).2) hlen1 hlen2 hBad'
  have ht₁0 : 0 ≤ t₁ := h0τ₁.trans ht₁I.1
  have ht₂L : t₂ ≤ L₀ := ht₂I.2.trans hτ₄L
  have hg₁ := s21_goodTime_of_not_bad B K Q hfinQ hb₁
  have hg₂ := s21_goodTime_of_not_bad B K Q hfinQ hb₂
  have ht₁L : t₁ ≤ L₀ := ht₁₂.le.trans ht₂L
  have ht₂0 : 0 ≤ t₂ := ht₁0.trans ht₁₂.le
  have hgeo₁ : S08GeodesicContact A R (AH * s) (Q t₁ : Space d) :=
    s08pa_geodesicContact_of_parent A hab hgeo hunit hcont hlenb hPa hPb (t := t₁ + u')
      ⟨by linarith, by linarith⟩
  have hgeo₂ : S08GeodesicContact A R (AH * s) (Q t₂ : Space d) :=
    s08pa_geodesicContact_of_parent A hab hgeo hunit hcont hlenb hPa hPb (t := t₂ + u')
      ⟨by linarith, by linarith⟩
  obtain ⟨q₁, hq₁, hx₁⟩ := hatt₁ (Q t₁ : Space d)
    ⟨⟨hx₁V, L₀, Q, hQgeo, hQunit, t₁, ⟨ht₁0, ht₁L⟩, hg₁, rfl⟩, hgeo₁⟩
  obtain ⟨q₂, hq₂, hx₂⟩ := hatt₂ (Q t₂ : Space d)
    ⟨⟨hx₂V, L₀, Q, hQgeo, hQunit, t₂, ⟨ht₂0, ht₂L⟩, hg₂, rfl⟩, hgeo₂⟩
  have hδ' : Δ + 4 * (η * s) ≤ δ * s := by
    have hΔle : Δ ≤ (C - u) * (AH * s) := mul_le_mul_of_nonneg_left hL₀AH hCu
    have h2 : ((C - u) * AH + 4 * η) * s ≤ δ * s := mul_le_mul_of_nonneg_right hδ hs.le
    calc Δ + 4 * (η * s) ≤ (C - u) * (AH * s) + 4 * (η * s) := by linarith
      _ = ((C - u) * AH + 4 * η) * s := by ring
      _ ≤ δ * s := h2
  obtain ⟨hLle, hdisp⟩ := s21_endpoint_problem_display A B K Q (S := s) hC hΔ hcomp hQgeo.1
    hQunit hnear hU₁ hU₂ ht₁0 ht₁₂ ht₂L hx₁ hx₂ (mul_nonneg hη hs.le) hδ'
  refine ⟨q₁, hq₁, q₂, hq₂, s21_setDist_lower_of_crossing A B K hsep, ?_, hdisp⟩
  exact hLle.trans (ENNReal.ofReal_le_ofReal (by linarith))

/-! ### The working-label field at one radius (T21-R5W's repair F1) -/

/-- **PR-SV-18's dense working-label input at the single radius `R`**. This is
`S18DenseWorkingLabelConcentrationInput` with its `∀ R` fixed to `R`. The consumer uses it only at
the radius of the endpoint problem, `R = 1`. T21-R5W shows that the all-radius form contradicts
grid-supported labels (`t21r5w_dense_grid_false`). -/
def T21R5DenseWorkingAt {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Work : Ω → Space d → ℤ → Prop) (G : Set ℤ) (R : ℝ) : Prop :=
  ∃ Cw aw : ℝ, 0 < aw ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 64 → ∀ J : Set ℤ,
    J ⊆ HigherDimLQGMetric.scaleWin ε R → J ⊆ G →
    (1 / 4 : ℝ) * ((HigherDimLQGMetric.scaleWin ε R).ncard : ℝ) < (J.ncard : ℝ) →
    P {ω | ¬ ∀ x ∈ cappedConstraint (0 : Space d) R,
      J.ncard ≤ 2 * {j ∈ J | ∃ z : Space d, cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧
        Work ω z j}.ncard} ≤ ENNReal.ofReal (Cw * Real.exp (-aw * J.ncard))

/-- The all-radius dense input gives the input at every single radius. -/
theorem t21r5r2_denseAt_of_dense {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Work : Ω → Space d → ℤ → Prop} {G : Set ℤ} {R : ℝ} (hR : 0 < R)
    (h : S18DenseWorkingLabelConcentrationInput P Work G) : T21R5DenseWorkingAt P Work G R := by
  obtain ⟨Cw, aw, haw, hW⟩ := h
  exact ⟨Cw, aw, haw, hW R hR⟩


/-- `t21r5_env_shell_dense` at one radius: **the dense working-label input at the radius `R` of the
endpoint problem** (`T21R5DenseWorkingAt`) and
`S21CanonicalSlackDensity` give the visited-mass property on crossing intervals
(`T21R5VisitedMassPropertyShell`) outside probability `Cw e^{-aw|J|} + Cs e^{-as|Win|}`. -/
theorem t21r5r2_env_shell_dense {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (D E : Ω → ExtMetric (Space d)) (s : ℝ → Space d → Ω → ℝ)
    (S : ℝ → Ω → ℝ) (Work : Ω → Space d → ℤ → Prop) (G : Set ℤ)
    {C κc outerRatio AH : ℝ} (hAH : 0 < AH) (hC : 0 < C) (hκc : 0 ≤ κc)
    (hratio : 1 < outerRatio)
    {R : ℝ} (hR : 0 < R) (hworkI : T21R5DenseWorkingAt P Work G R)
    (hcan : S21CanonicalSlackDensity P E s S C (C / 2) κc outerRatio AH)
    {A ρ : ℝ} (hA : 0 < A) (hρ : 0 < ρ) :
    ∃ Cw aw Cs as : ℝ, 0 < aw ∧ 0 < as ∧ ∀ η : ℝ, 0 < η → η < 1 / 64 →
      (∀ j ∈ HigherDimLQGMetric.scaleWin η R, (64 : ℝ) ^ j / 2 ≤ ρ * R) →
      ∀ J : Set ℤ, J ⊆ HigherDimLQGMetric.scaleWin η R → J ⊆ G →
        (1 / 4 : ℝ) * (HigherDimLQGMetric.scaleWin η R).ncard < J.ncard →
        P {ω | ¬ T21R5VisitedMassPropertyShell (D ω) (E ω) (fun r z => s r z ω) (Work ω) R C AH J
            (A * S R ω) ρ} ≤
          ENNReal.ofReal (Cw * Real.exp (-aw * J.ncard)) +
            ENNReal.ofReal (Cs * Real.exp (-as * (HigherDimLQGMetric.scaleWin η R).ncard)) := by
  obtain ⟨Cw, aw, haw, hW⟩ := hworkI
  obtain ⟨Cs, as, has, hS⟩ := s21_competitor_envelope_of_canonical P D E s S hC
    (by linarith : C / 2 < C) hκc hratio hcan hA hρ
  refine ⟨Cw, aw, Cs, as, haw, has, ?_⟩
  intro η hη0 hη1 hsmall J hJW hJG hJcard
  have hWfin := HigherDimLQGMetric.s4c_scaleWin_finite hη0 hR
  set F₁ := {ω | ¬ ∀ x ∈ cappedConstraint (0 : Space d) R,
    J.ncard ≤ 2 * {j ∈ J | ∃ z : Space d, cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧
      Work ω z j}.ncard}
  set F₂ := {ω | ¬ ((∀ x y, E ω (x, y) ≤ ENNReal.ofReal C * D ω (x, y)) →
      ∀ (L : ℝ) (Q : ℝ → cappedConstraint (0 : Space d) R),
      L ≤ A * S R ω →
      ConstrainedGeodesic (D ω) (cappedConstraint (0 : Space d) R) Q 0 L →
      HasUnitSpeedOn ((D ω).pt ∘ fun t => (Q t : Space d)) (Icc 0 L) →
      ContinuousOn (fun t => (Q t : Space d)) (Icc 0 L) →
      ∀ t ∈ Icc 0 L, S21GoodTime (E ω) (cappedConstraint (0 : Space d) R) Q L C (C / 2) t →
        2 * ρ * R ≤ cubicalRadius ((Q t : Space d) - (Q 0 : Space d)) →
        2 * ρ * R ≤ cubicalRadius ((Q t : Space d) - (Q L : Space d)) →
        16 * {j ∈ HigherDimLQGMetric.scaleWin η R |
          ¬ SpanGood (fun r z => s r z ω) AH (fun τ => (Q τ : Space d)) L (Q t)
            ((64 : ℝ) ^ j)}.ncard ≤ (HigherDimLQGMetric.scaleWin η R).ncard)}
  have hsub : {ω | ¬ T21R5VisitedMassPropertyShell (D ω) (E ω) (fun r z => s r z ω) (Work ω) R C AH J
      (A * S R ω) ρ} ⊆ F₁ ∪ F₂ := by
    intro ω hω
    by_contra hnot
    simp only [mem_union, not_or] at hnot
    obtain ⟨h₁, h₂⟩ := hnot
    have hwork : ∀ x ∈ cappedConstraint (0 : Space d) R,
        J.ncard ≤ 2 * {j ∈ J | ∃ z : Space d, cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧
          Work ω z j}.ncard := by
      by_contra h; exact h₁ h
    have henv := not_not.mp h₂
    apply hω
    intro hcomp L a b Q hL hLmax ha hab hb hgeo hunit hcont hBad hfar
    obtain ⟨F, h1, h2, h3, h4⟩ := t21r5_visited_mass_of_working_labels_shell
      (cappedConstraint (0 : Space d) R)
      (fun r z => s r z ω) (Work ω) hAH ha hab hb (fun t => (Q t : Space d)) hcont (fun t => (Q t).2)
      _ hBad (HigherDimLQGMetric.scaleWin η R) J hWfin hJW hJcard hwork
      (fun t ht hgood => henv hcomp L Q hLmax hgeo hunit hcont t
        ⟨by linarith [ht.1], by linarith [ht.2]⟩ (not_not.mp hgood)
        (hfar t ht).1 (hfar t ht).2)
    exact ⟨F, h1, h2, h3, fun i hi => by
      obtain ⟨t, ht, hb, hz⟩ := h4 i hi
      exact ⟨t, ht, not_not.mp hb, hz⟩⟩
  calc P {ω | ¬ T21R5VisitedMassPropertyShell (D ω) (E ω) (fun r z => s r z ω) (Work ω) R C AH J
        (A * S R ω) ρ}
      ≤ P (F₁ ∪ F₂) := measure_mono hsub
    _ ≤ P F₁ + P F₂ := measure_union_le _ _
    _ ≤ _ := add_le_add (hW η hη0 hη1 J hJW hJG hJcard) (hS R hR η hη0 hη1 hsmall)

/-- `t21r5r_visited_event_shell` with the attachment at **two-sided good contacts**
(`T21R5GeoContact`, cost `A_H S`). -/
theorem t21r5r2_visited_event_shell {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D E : Ω → LSCMetric (Space d)) (S : Ω → ℝ) (hS : ∀ ω, 0 < S ω)
    (sLoc : ℝ → Space d → Ω → ℝ)
    {R C AH β₁ β₁' β₂ β₂' γ₁ γ₂ : ℝ}
    (hR : 0 < R) (hC : 0 < C) (hAH : 0 < AH)
    (hβ₁ : 1 ≤ β₁) (hβ₁' : β₁ < β₁') (hβ₁₂ : β₁' < β₂) (hβ₂ : β₂ < β₂') (hβ₂' : β₂' ≤ 2)
    (hγ₁ : 0 < γ₁) (hγ : γ₁ < γ₂)
    {V₁ V₂ U₁ U₂ : Set (Space d)}
    (hV₁ : ∀ x : Space d, β₁ * R ≤ cubicalRadius (x - 0) → cubicalRadius (x - 0) ≤ β₁' * R →
      x ∈ V₁)
    (hV₂ : ∀ x : Space d, β₂ * R ≤ cubicalRadius (x - 0) → cubicalRadius (x - 0) ≤ β₂' * R →
      x ∈ V₂)
    (hV₁γ : ∀ x ∈ V₁, cubicalRadius (x - 0) ≤ γ₁ * R)
    (hV₂γ : ∀ x ∈ V₂, γ₂ * R ≤ cubicalRadius (x - 0))
    (hV₁c : IsCompact V₁) (hV₂c : IsCompact V₂) (hU₁c : IsCompact U₁) (hU₂c : IsCompact U₂)
    (hV₁K : V₁ ⊆ cappedConstraint 0 R) (hV₂K : V₂ ⊆ cappedConstraint 0 R)
    (hU₁ : U₁ ⊆ cappedConstraint 0 R) (hU₂ : U₂ ⊆ cappedConstraint 0 R)
    (hshell : T21R5ShellCrossingAtZero P (fun ω => (E ω).toExtMetric) S)
    (hcomp : ∀ᵐ ω ∂P, ∀ x y,
      (E ω).toExtMetric (x, y) ≤ ENNReal.ofReal C * (D ω).toExtMetric (x, y))
    (hatt₁ : T21R5AttachmentInputR P (fun ω => (E ω).toExtMetric) U₁ S
      (fun ω x => T21R5GeoContact (D ω).toExtMetric (E ω).toExtMetric R C (AH * S ω)
        V₁ x))
    (hatt₂ : T21R5AttachmentInputR P (fun ω => (E ω).toExtMetric) U₂ S
      (fun ω x => T21R5GeoContact (D ω).toExtMetric (E ω).toExtMetric R C (AH * S ω)
        V₂ x))
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ℓ₀ ρm K₁ Cm₁ K₂ Cm₂ δ₀ : ℝ, 0 < ℓ₀ ∧ 0 < ρm ∧ 0 < δ₀ ∧ ∀ δ ∈ Ioo 0 δ₀,
      ∃ W₁ W₂ : Finset (Fin d → ℚ),
      (W₁.card : ℝ) ≤ Cm₁ * (δ / 16) ^ (-K₁) ∧ (W₂.card : ℝ) ≤ Cm₂ * (δ / 16) ^ (-K₂) ∧
      ∃ (u : ℝ) (bad : Set Ω), C / 2 ≤ u ∧ u < C ∧ P bad ≤ ENNReal.ofReal ρ ∧
        ∀ (Work : Ω → Space d → ℤ → Prop) (J : Set ℤ),
          {ω | CappedWitness (D ω).toExtMetric (E ω).toExtMetric 0 R u (S ω) AH} ⊆
          bad ∪ {ω | ¬ T21R5VisitedMassPropertyShell (D ω).toExtMetric (E ω).toExtMetric
              (fun r z => sLoc r z ω) (Work ω) R C AH J (AH * S ω) ρm} ∪
            {ω | T21R5VisitedMenuDataShell (D ω).toExtMetric (E ω).toExtMetric
              (fun r z => sLoc r z ω) (Work ω) R C (S ω) (δ / 16) ℓ₀ AH ρm J V₁ V₂ U₁ U₂
              (HigherDimLFPP.ratPt '' (W₁ : Set (Fin d → ℚ)))
              (HigherDimLFPP.ratPt '' (W₂ : Set (Fin d → ℚ)))} := by
  have hβ₁0 : 0 < β₁ := by linarith
  have hβ₂0 : 0 < β₂ := by linarith
  -- the crossing part first (fixes `a₀`, `ℓ₀` before `δ`)
  obtain ⟨a₀, ℓ₀, ha₀, hℓ₀, hprob⟩ := t21r5_menu_crossing_prob P (fun ω => (D ω).toExtMetric)
    (fun ω => (E ω).toExtMetric) S (fun ω => (hS ω).le) hR hC hβ₁0 hβ₁' hβ₂0 hβ₂ hγ₁ hγ hV₁γ
    hV₂γ hshell hcomp (q := ρ / 12) (by positivity)
  -- the middle shell `{r₁ ≤ ρ ≤ r₂}` and its crossing quantile (repair 2)
  set r₁ := γ₁ * R + (γ₂ * R - γ₁ * R) / 4 with hr₁
  set r₂ := γ₂ * R - (γ₂ * R - γ₁ * R) / 4 with hr₂
  have hγR : γ₁ * R < γ₂ * R := mul_lt_mul_of_pos_right hγ hR
  have hγ₁R : 0 < γ₁ * R := mul_pos hγ₁ hR
  have hr : r₁ < r₂ := by linarith
  obtain ⟨b₄, hb₄, h₄⟩ := hshell (ρ / 4) (by positivity) r₁ r₂ (by linarith) hr
  set ℓ₁ := b₄ / C with hℓ₁
  have hℓ₁0 : 0 < ℓ₁ := by positivity
  set ρm := (γ₂ - γ₁) / 16 with hρm
  have hρm0 : 0 < ρm := by rw [hρm]; linarith
  have hρmR : 2 * ρm * R = (γ₂ * R - γ₁ * R) / 8 := by rw [hρm]; ring
  have hV₁r : ∀ x ∈ V₁, cubicalRadius (x - 0) + 2 * ρm * R < r₁ := by
    intro x hx; have := hV₁γ x hx; rw [hρmR]; linarith
  have hV₂r : ∀ x ∈ V₂, r₂ + 2 * ρm * R < cubicalRadius (x - 0) := by
    intro x hx; have := hV₂γ x hx; rw [hρmR]; linarith
  have hρR : 0 ≤ ρm * R := by positivity
  have hB (V : Set (Space d)) : ∀ ω x, T21R5GeoContact (D ω).toExtMetric (E ω).toExtMetric
      R C (AH * S ω) V x → cubicalRadius x ≤ 4 * R := by
    rintro ω x ⟨⟨-, L, Q, -, -, t, -, -, rfl⟩, -⟩
    have h := (Q t).2.2
    rwa [sub_zero] at h
  obtain ⟨K₁, Cm₁, δ₁, hδ₁, -, hmenu₁⟩ := t21r5r_contact_menus P
    (fun ω => (E ω).toExtMetric) U₁ S _ (by positivity) (hB V₁) hatt₁ (ζ := ρ / 4) (by positivity)
  obtain ⟨K₂, Cm₂, δ₂, hδ₂, -, hmenu₂⟩ := t21r5r_contact_menus P
    (fun ω => (E ω).toExtMetric) U₂ S _ (by positivity) (hB V₂) hatt₂ (ζ := ρ / 4) (by positivity)
  refine ⟨min ℓ₀ (2 * ℓ₁), ρm, K₁, Cm₁, K₂, Cm₂, min (16 * min δ₁ δ₂) (C * ℓ₁ / 320),
    lt_min hℓ₀ (by positivity), hρm0, lt_min (by positivity) (by positivity), ?_⟩
  intro δ hδ
  have hδ0 : 0 < δ := hδ.1
  have hδa : δ < 16 * min δ₁ δ₂ := hδ.2.trans_le (min_le_left _ _)
  have hδb : δ < C * ℓ₁ / 320 := hδ.2.trans_le (min_le_right _ _)
  have hδm : δ / 16 < min δ₁ δ₂ := by linarith
  obtain ⟨W₁, hW₁, hP₁⟩ := hmenu₁ (δ / 16) ⟨by positivity, hδm.trans_le (min_le_left _ _)⟩
  obtain ⟨W₂, hW₂, hP₂⟩ := hmenu₂ (δ / 16) ⟨by positivity, hδm.trans_le (min_le_right _ _)⟩
  obtain ⟨u, hu1, hu2, hbad, hδu⟩ := s21_menu_threshold (η := δ / 16) (δ := δ) hC hAH ha₀
    (by linarith)
  set Bc := {ω | ¬ S21MenuCrossingEvent (D ω).toExtMetric (E ω).toExtMetric R C (S ω) a₀ ℓ₀
    β₁ β₁' β₂ β₂' V₁ V₂}
  set A₁ := {ω | ¬ ∀ x, T21R5GeoContact (D ω).toExtMetric (E ω).toExtMetric
    R C (AH * S ω) V₁ x → ∃ v ∈ W₁, RationalAccess (E ω).toExtMetric U₁ x v (δ / 16 * S ω)}
  set A₂ := {ω | ¬ ∀ x, T21R5GeoContact (D ω).toExtMetric (E ω).toExtMetric
    R C (AH * S ω) V₂ x → ∃ v ∈ W₂, RationalAccess (E ω).toExtMetric U₂ x v (δ / 16 * S ω)}
  set F₄ := {ω | ∃ x y : Space d, cubicalRadius (x - 0) ≤ r₁ ∧ r₂ ≤ cubicalRadius (y - 0) ∧
    (E ω).toExtMetric (x, y) < ENNReal.ofReal (b₄ * S ω)} with hF₄
  refine ⟨W₁, W₂, hW₁, hW₂, u, Bc ∪ (A₁ ∪ A₂) ∪ F₄, hu1, hu2, ?_, ?_⟩
  · calc P (Bc ∪ (A₁ ∪ A₂) ∪ F₄) ≤ P Bc + (P A₁ + P A₂) + P F₄ :=
          (measure_union_le _ _).trans (add_le_add
            ((measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))) le_rfl)
      _ ≤ ENNReal.ofReal (3 * (ρ / 12)) + (ENNReal.ofReal (ρ / 4) + ENNReal.ofReal (ρ / 4)) +
            ENNReal.ofReal (ρ / 4) :=
          add_le_add (add_le_add hprob (add_le_add hP₁ hP₂)) h₄
      _ = ENNReal.ofReal ρ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  · intro Work J ω hω
    by_cases hb : ω ∈ Bc ∪ (A₁ ∪ A₂) ∪ F₄
    · exact Or.inl (Or.inl hb)
    by_cases hv : T21R5VisitedMassPropertyShell (D ω).toExtMetric (E ω).toExtMetric
        (fun r z => sLoc r z ω) (Work ω) R C AH J (AH * S ω) ρm
    swap
    · exact Or.inl (Or.inr hv)
    right
    simp only [mem_union, not_or] at hb
    obtain ⟨⟨hcω, h₁, h₂⟩, h₄ω⟩ := hb
    have hcr : S21MenuCrossingEvent (D ω).toExtMetric (E ω).toExtMetric R C (S ω) a₀ ℓ₀
        β₁ β₁' β₂ β₂' V₁ V₂ := by
      by_contra h; exact hcω h
    obtain ⟨hc1, hc2, hc3, hc4⟩ := hcr
    have hat₁ := t21r5r2_attachment_of_access (D ω).toExtMetric (E ω).toExtMetric
      R C (AH * S ω) (δ / 16 * S ω) V₁ U₁ W₁ (by by_contra h; exact h₁ h)
    have hat₂ := t21r5r2_attachment_of_access (D ω).toExtMetric (E ω).toExtMetric
      R C (AH * S ω) (δ / 16 * S ω) V₂ U₂ W₂ (by by_contra h; exact h₂ h)
    have hdata := t21r5r2_menu_data_of_cappedWitness (D ω).toExtMetric (E ω).toExtMetric hR hC
      (hS ω) hu2.le hβ₁ hβ₁' hβ₁₂ hβ₂ hβ₂' (by positivity) hbad hδu hV₁ hV₂ hU₁ hU₂ hc1 hc2 hc3
      hc4 hat₁ hat₂ hω
    have hcross : ∀ x y : Space d, cubicalRadius (x - 0) ≤ r₁ → r₂ ≤ cubicalRadius (y - 0) →
        ENNReal.ofReal (ℓ₁ * S ω) ≤ (D ω).toExtMetric (x, y) := by
      intro x y hx hy
      have hE : ¬ (E ω).toExtMetric (x, y) < ENNReal.ofReal (b₄ * S ω) :=
        fun hlt => h₄ω ⟨x, y, hx, hy, hlt⟩
      calc ENNReal.ofReal (ℓ₁ * S ω) = ENNReal.ofReal (b₄ * S ω / C) := by
            rw [hℓ₁, div_mul_eq_mul_div]
        _ ≤ (D ω).toExtMetric (x, y) := s21_lower_of_comparison hC (not_lt.mp hE) (hc1 x y)
    exact t21r5_visited_mass_of_menu_endpoint_shell (D ω) (E ω) (fun r z => sLoc r z ω) (Work ω)
      J hC (hS ω) hAH hℓ₀ hδ0.le (by linarith) (min_le_left _ _) (min_le_right _ _) hr hρR
      hV₁c hV₂c hU₁c hU₂c hV₁K hV₂K hV₁r hV₂r hcross hc1 hdata hv

/-- `t21r5r_transfer_fields_shell` with the attachment at two-sided good contacts and the
working-label field at the radius `R` of the endpoint problem only (`T21R5DenseWorkingAt`). -/
theorem t21r5r2_transfer_fields_shell {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D E : Ω → LSCMetric (Space d)) (Sfun : ℝ → Ω → ℝ)
    (sLoc : ℝ → Space d → Ω → ℝ)
    {R C AH β₁ β₁' β₂ β₂' γ₁ γ₂ : ℝ}
    (hR : 0 < R) (hC : 0 < C) (hAH : 0 < AH) (hS : ∀ ω, 0 < Sfun R ω)
    (hβ₁ : 1 ≤ β₁) (hβ₁' : β₁ < β₁') (hβ₁₂ : β₁' < β₂) (hβ₂ : β₂ < β₂') (hβ₂' : β₂' ≤ 2)
    (hγ₁ : 0 < γ₁) (hγ : γ₁ < γ₂)
    {V₁ V₂ U₁ U₂ : Set (Space d)}
    (hV₁ : ∀ x : Space d, β₁ * R ≤ cubicalRadius (x - 0) → cubicalRadius (x - 0) ≤ β₁' * R →
      x ∈ V₁)
    (hV₂ : ∀ x : Space d, β₂ * R ≤ cubicalRadius (x - 0) → cubicalRadius (x - 0) ≤ β₂' * R →
      x ∈ V₂)
    (hV₁γ : ∀ x ∈ V₁, cubicalRadius (x - 0) ≤ γ₁ * R)
    (hV₂γ : ∀ x ∈ V₂, γ₂ * R ≤ cubicalRadius (x - 0))
    (hV₁c : IsCompact V₁) (hV₂c : IsCompact V₂) (hU₁c : IsCompact U₁) (hU₂c : IsCompact U₂)
    (hV₁K : V₁ ⊆ cappedConstraint 0 R) (hV₂K : V₂ ⊆ cappedConstraint 0 R)
    (hU₁ : U₁ ⊆ cappedConstraint 0 R) (hU₂ : U₂ ⊆ cappedConstraint 0 R)
    (hshell : T21R5ShellCrossingAtZero P (fun ω => (E ω).toExtMetric) (Sfun R))
    (hcomp : ∀ᵐ ω ∂P, ∀ x y,
      (E ω).toExtMetric (x, y) ≤ ENNReal.ofReal C * (D ω).toExtMetric (x, y))
    (hatt₁ : T21R5AttachmentInputR P (fun ω => (E ω).toExtMetric) U₁ (Sfun R)
      (fun ω x => T21R5GeoContact (D ω).toExtMetric (E ω).toExtMetric R C (AH * Sfun R ω)
        V₁ x))
    (hatt₂ : T21R5AttachmentInputR P (fun ω => (E ω).toExtMetric) U₂ (Sfun R)
      (fun ω x => T21R5GeoContact (D ω).toExtMetric (E ω).toExtMetric R C (AH * Sfun R ω)
        V₂ x))
    {κc outerRatio : ℝ} (hκc : 0 ≤ κc) (hratio : 1 < outerRatio)
    (hcan : S21CanonicalSlackDensity P (fun ω => (E ω).toExtMetric) sLoc Sfun C (C / 2) κc
      outerRatio AH)
    {p₀ b : ℝ} (hp₀ : 0 < p₀) (hb : 1 ≤ b) :
    ∃ (εMax CM Ecost ℓ₀ ρm : ℝ) (W₁ W₂ : ℝ → Finset (Fin d → ℚ)) (u : ℝ → ℝ),
      0 < εMax ∧ 0 < ℓ₀ ∧ 0 < ρm ∧
      (∀ ε ∈ Ioo 0 εMax,
        (((W₁ ε ×ˢ W₂ ε).card : ℕ) : ℝ) ≤ CM * ε ^ (-Ecost) ∧ C / 2 ≤ u ε ∧ u ε < C) ∧
      ∀ (Work : Ω → Space d → ℤ → Prop) (G : Set ℤ), T21R5DenseWorkingAt P Work G R →
        ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε ∈ Ioo 0 ε₁,
          ∀ J : Set ℤ, J ⊆ HigherDimLQGMetric.scaleWin ε R → J ⊆ G →
          (1 / 4 : ℝ) * (HigherDimLQGMetric.scaleWin ε R).ncard < J.ncard →
          ∃ B : Set Ω, P.real B ≤ p₀ ∧
            {ω | CappedWitness (D ω).toExtMetric (E ω).toExtMetric 0 R (u ε) (Sfun R ω) AH} ⊆
              B ∪
            {ω | T21R5VisitedMenuDataShell (D ω).toExtMetric (E ω).toExtMetric (fun r z => sLoc r z ω)
              (Work ω) R C (Sfun R ω) (ε ^ b / 16) ℓ₀ AH ρm J V₁ V₂ U₁ U₂
              (HigherDimLFPP.ratPt '' (W₁ ε : Set (Fin d → ℚ)))
              (HigherDimLFPP.ratPt '' (W₂ ε : Set (Fin d → ℚ)))} := by
  obtain ⟨ℓ₀, ρm, K₁, Cm₁, K₂, Cm₂, δ₀, hℓ₀, hρm, hδ₀, hmain⟩ := t21r5r2_visited_event_shell P D E
    (Sfun R) hS
    sLoc hR hC hAH hβ₁ hβ₁' hβ₁₂ hβ₂ hβ₂' hγ₁ hγ hV₁ hV₂ hV₁γ hV₂γ hV₁c hV₂c hU₁c hU₂c hV₁K hV₂K
    hU₁ hU₂ hshell hcomp hatt₁ hatt₂ (ρ := p₀ / 4) (by positivity)
  choose! W₁ W₂ hW₁ hW₂ u bad hu1 hu2 hbad hincl using hmain
  set εMax := min (1 / 2) δ₀ with hεMax
  have hεMax0 : 0 < εMax := lt_min (by norm_num) hδ₀
  have hδε : ∀ ε ∈ Ioo 0 εMax, ε ^ b ∈ Ioo 0 δ₀ := by
    intro ε hε
    have hε0 : 0 < ε := hε.1
    have hε1 : ε < 1 := hε.2.trans_le ((min_le_left _ _).trans (by norm_num))
    have hεb : ε ^ b ≤ ε := by
      calc ε ^ b ≤ ε ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hε0 hε1.le hb
        _ = ε := Real.rpow_one ε
    exact ⟨Real.rpow_pos_of_pos hε0 _, hεb.trans_lt (hε.2.trans_le (min_le_right _ _))⟩
  refine ⟨εMax, |Cm₁| * |Cm₂| * 16 ^ (K₁ + K₂), b * (K₁ + K₂), ℓ₀, ρm, fun ε => W₁ (ε ^ b),
    fun ε => W₂ (ε ^ b), fun ε => u (ε ^ b), hεMax0, hℓ₀, hρm, fun ε hε => ?_, ?_⟩
  · have hε0 : 0 < ε := hε.1
    have hδ := hδε ε hε
    refine ⟨?_, hu1 _ hδ, hu2 _ hδ⟩
    have hc1 := hW₁ _ hδ
    have hc2 := hW₂ _ hδ
    have hpow : ∀ K : ℝ, (ε ^ b / 16) ^ (-K) = 16 ^ K * ε ^ (-(b * K)) := by
      intro K
      rw [Real.div_rpow (Real.rpow_pos_of_pos hε0 _).le (by norm_num), ← Real.rpow_mul hε0.le,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 16), div_eq_mul_inv, inv_inv, mul_comm]
      ring_nf
    rw [Finset.card_product]
    push_cast
    rw [hpow] at hc1 hc2
    have hb1 : ((W₁ (ε ^ b)).card : ℝ) ≤ |Cm₁| * (16 ^ K₁ * ε ^ (-(b * K₁))) :=
      hc1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    have hb2 : ((W₂ (ε ^ b)).card : ℝ) ≤ |Cm₂| * (16 ^ K₂ * ε ^ (-(b * K₂))) :=
      hc2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    calc ((W₁ (ε ^ b)).card : ℝ) * ((W₂ (ε ^ b)).card : ℝ)
        ≤ (|Cm₁| * (16 ^ K₁ * ε ^ (-(b * K₁)))) * (|Cm₂| * (16 ^ K₂ * ε ^ (-(b * K₂)))) :=
          mul_le_mul hb1 hb2 (Nat.cast_nonneg _) (by positivity)
      _ = |Cm₁| * |Cm₂| * 16 ^ (K₁ + K₂) * ε ^ (-(b * (K₁ + K₂))) := by
          rw [Real.rpow_add (by norm_num), show -(b * (K₁ + K₂)) = -(b * K₁) + -(b * K₂) by ring,
            Real.rpow_add hε0]
          ring
  · intro Work G hdense
    obtain ⟨Cw, aw, Cs, as, haw, has, henv⟩ := t21r5r2_env_shell_dense P
      (fun ω => (D ω).toExtMetric) (fun ω => (E ω).toExtMetric) sLoc Sfun Work G hAH hC hκc
      hratio hR hdense hcan hAH hρm
    set Cw' := max Cw 1 with hCw'
    set Cs' := max Cs 1 with hCs'
    have hCw'0 : 0 < Cw' := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hCs'0 : 0 < Cs' := lt_of_lt_of_le one_pos (le_max_right _ _)
    set N := max 0 (max (4 * Real.log (4 * Cw' / p₀) / aw) (Real.log (4 * Cs' / p₀) / as))
      with hN
    have hN0 : 0 ≤ N := le_max_left _ _
    set η₀ := min (1 / 64) (min (2 * ρm) ((64 : ℝ) ^ (-(N + 1)))) with hη₀
    have hη₀pos : 0 < η₀ :=
      lt_min (by norm_num) (lt_min (by positivity) (Real.rpow_pos_of_pos (by norm_num) _))
    refine ⟨min εMax η₀, lt_min hεMax0 hη₀pos, fun ε hε J hJW hJG hJcard => ?_⟩
    have hεM : ε ∈ Ioo 0 εMax := ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
    have hδ := hδε ε hεM
    have hη0 : 0 < ε := hε.1
    have hηη₀ : ε < η₀ := hε.2.trans_le (min_le_right _ _)
    have hη64 : ε < 1 / 64 := hηη₀.trans_le (min_le_left _ _)
    have hηρ : ε < 2 * ρm := hηη₀.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hηN : ε < (64 : ℝ) ^ (-(N + 1)) :=
      hηη₀.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hsmall : ∀ j ∈ HigherDimLQGMetric.scaleWin ε R, (64 : ℝ) ^ j / 2 ≤ ρm * R := by
      intro j hj
      have hup : (64 : ℝ) ^ j ≤ ε * R := hj.2
      have : ε * R ≤ 2 * ρm * R := mul_le_mul_of_nonneg_right hηρ.le hR.le
      linarith
    have hbad' := henv ε hη0 hη64 hsmall J hJW hJG hJcard
    set Bad' := {ω | ¬ T21R5VisitedMassPropertyShell (D ω).toExtMetric (E ω).toExtMetric
      (fun r z => sLoc r z ω) (Work ω) R C AH J (AH * Sfun R ω) ρm} with hBad'
    have hWlong : N < ((HigherDimLQGMetric.scaleWin ε R).ncard : ℝ) :=
      scaleWin_long hη0 hη64 hR hηN
    have hJlong : N / 4 < (J.ncard : ℝ) := by linarith
    have hw : Cw * Real.exp (-aw * J.ncard) ≤ p₀ / 4 := by
      have e1 : Real.log (4 * Cw' / p₀) ≤ aw * J.ncard := by
        have : 4 * Real.log (4 * Cw' / p₀) / aw ≤ N := (le_max_left _ _).trans (le_max_right _ _)
        rw [div_le_iff₀ haw] at this
        nlinarith
      have e2 : Real.exp (-aw * J.ncard) ≤ p₀ / (4 * Cw') := by
        rw [show p₀ / (4 * Cw') = Real.exp (-Real.log (4 * Cw' / p₀)) by
          rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp]
        exact Real.exp_le_exp.mpr (by linarith)
      calc Cw * Real.exp (-aw * J.ncard) ≤ Cw' * Real.exp (-aw * J.ncard) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
        _ ≤ Cw' * (p₀ / (4 * Cw')) := mul_le_mul_of_nonneg_left e2 hCw'0.le
        _ = p₀ / 4 := by field_simp
    have hs : Cs * Real.exp (-as * (HigherDimLQGMetric.scaleWin ε R).ncard) ≤ p₀ / 4 := by
      have e1 : Real.log (4 * Cs' / p₀) ≤ as * (HigherDimLQGMetric.scaleWin ε R).ncard := by
        have : Real.log (4 * Cs' / p₀) / as ≤ N := (le_max_right _ _).trans (le_max_right _ _)
        rw [div_le_iff₀ has] at this
        nlinarith
      have e2 : Real.exp (-as * (HigherDimLQGMetric.scaleWin ε R).ncard) ≤ p₀ / (4 * Cs') := by
        rw [show p₀ / (4 * Cs') = Real.exp (-Real.log (4 * Cs' / p₀)) by
          rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp]
        exact Real.exp_le_exp.mpr (by linarith)
      calc Cs * Real.exp (-as * (HigherDimLQGMetric.scaleWin ε R).ncard)
          ≤ Cs' * Real.exp (-as * (HigherDimLQGMetric.scaleWin ε R).ncard) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
        _ ≤ Cs' * (p₀ / (4 * Cs')) := mul_le_mul_of_nonneg_left e2 hCs'0.le
        _ = p₀ / 4 := by field_simp
    refine ⟨bad (ε ^ b) ∪ Bad', ?_, fun ω hω => ?_⟩
    · have h1 : P (bad (ε ^ b) ∪ Bad') ≤ ENNReal.ofReal p₀ := by
        calc P (bad (ε ^ b) ∪ Bad') ≤ P (bad (ε ^ b)) + P Bad' := measure_union_le _ _
          _ ≤ ENNReal.ofReal (p₀ / 4) + (ENNReal.ofReal (p₀ / 4) + ENNReal.ofReal (p₀ / 4)) :=
              add_le_add (hbad _ hδ) (hbad'.trans (add_le_add
                (ENNReal.ofReal_le_ofReal hw) (ENNReal.ofReal_le_ofReal hs)))
          _ ≤ ENNReal.ofReal p₀ := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity),
                ← ENNReal.ofReal_add (by positivity) (by positivity)]
              exact ENNReal.ofReal_le_ofReal (by linarith)
      exact ENNReal.toReal_le_of_le_ofReal hp₀.le h1
    · rcases hincl _ hδ Work J hω with (hb | hv) | hd
      · exact Or.inl (Or.inl hb)
      · exact Or.inl (Or.inr hv)
      · exact Or.inr hd

open Classical in
/-- `t21r5_transferCountData_assembled` with the **upper-range environment as an event of small
probability** (`P{¬ S21UpperEnv} ≤ η_U`, joining the failure set) instead of a property of every
field. -/
theorem t21r5r2_transferCountData_assembled (p : Parameters) (hQ : 0 ≤ Q p) (Dc Ec : Rule p)
    (Work : Distribution p.d → Space p.d → ℤ → Prop)
    {C AH pStar κ lam a ρm ℓ₀ θ₀ p₀ η ηU εMax CM Ecost M α H K κ₂ : ℝ} {r k : ℕ}
    {V₁ V₂ U₁ U₂ : Set (Space p.d)}
    (W₁ W₂ : ℝ → Finset (Fin p.d → ℚ)) (uf δf : ℝ → ℝ) (Jf : ℝ → Set ℤ)
    (Ev : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × ℤ → Finset (Space p.d) → Set (DistRd p.d))
    (F : ℝ → (Fin p.d → ℚ) × (Fin p.d → ℚ) → ℕ × ℤ → Finset (Space p.d) → C(Space p.d, ℝ))
    (hk : 1 ≤ k) (hC : 0 < C) (hκ : 0 < κ) (hlam : 1 < lam) (ha : 0 < a) (hℓ₀ : 0 < ℓ₀)
    (hAH : 0 < AH) (hθ₀ : 0 < θ₀) (hη : 0 ≤ η) (hηU : 0 ≤ ηU)
    (hp₀η : p₀ + η + ηU ≤ pStar / 4)
    (hεMax : 0 < εMax) (hCM : 0 ≤ CM)
    (hα0 : 0 < α) (hα1 : α < 1) (hK : 0 ≤ K) (hκ₂ : 0 ≤ κ₂)
    (hγ : 0 ≤ α * κ₂ * θ₀ - 2 * (p.d : ℝ) * (1 - α))
    (hdecay : Ecost < (α * κ₂ * θ₀ - 2 * (p.d : ℝ) * (1 - α)) * (r : ℝ))
    (hH : (37 : ℝ) ^ p.d ≤ H)
    (hCE : ∀ᵐ g ∂normLGFLaw p.d, ∀ x y,
      (Ec g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dc g).toExtMetric (x, y))
    -- this packet's per-scale outputs
    (hmenu : ∀ ε ∈ Ioo 0 εMax, (((W₁ ε ×ˢ W₂ ε).card : ℕ) : ℝ) ≤ CM * ε ^ (-Ecost))
    (hT : ∀ ε ∈ Ioo 0 εMax, C / 2 ≤ uf ε ∧ uf ε < C ∧ ∃ B : Set (Distribution p.d),
      (normLGFLaw p.d).real B ≤ p₀ ∧
      {g | CappedWitness (Dc g).toExtMetric (Ec g).toExtMetric 0 1 (uf ε) (s21Unit p 1 0 g) AH} ⊆
        B ∪ {g | T21R5VisitedMenuDataShell (Dc g).toExtMetric (Ec g).toExtMetric
          (fun r z => s21Unit p r z g) (Work g) 1 C (s21Unit p 1 0 g) (δf ε) ℓ₀ AH ρm (Jf ε)
          V₁ V₂ U₁ U₂ (HigherDimLFPP.ratPt '' (W₁ ε : Set (Fin p.d → ℚ)))
          (HigherDimLFPP.ratPt '' (W₂ ε : Set (Fin p.d → ℚ)))})
    (hJ : ∀ ε ∈ Ioo 0 εMax, Jf ε ⊆ HigherDimLQGMetric.scaleWin ε 1)
    (hlow : ∀ ε ∈ Ioo 0 εMax, normLGFLaw p.d {g | ∃ r : ℝ, ε ^ 2 ≤ r ∧ r ≤ 1 ∧
        ∃ z : Space p.d, cubicalRadius z ≤ 5 ∧
        s21Unit p r z g < r ^ (p.ξ.1 * Q p) * ε ^ (p.ξ.1 * (2 * p.d + 6)) * s21Unit p 1 0 g} ≤
      ENNReal.ofReal η)
    (hside : ∀ ε ∈ Ioo 0 εMax, ε ≤ Real.exp (-1) ∧ 3 * ε * lam ≤ ρm ∧
      AH / (a / C * (κ / (C - C / 2 + κ))) * (3 / ρm) ^
        (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam)) *
        ε ^ (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam)) ≤ ε ^ θ₀)
    (henv : ∀ ε ∈ Ioo 0 εMax, normLGFLaw p.d
      {g | ¬ S21UpperEnv p (Ec g).toExtMetric g (Work g) C κ lam a ρm (Jf ε)} ≤ ENNReal.ofReal ηU)
    (hgrid : ∀ g z j, Work g z j → z ∈ (gridIndex p.d (⌈4 / ((64 : ℝ) ^ j / 4)⌉₊ + 1)).image
      (gridPoint ((64 : ℝ) ^ j / 4)))
    -- PR-SV-21-B's SV-21.10–.17 conclusions for these objects
    (hmap : ∀ ε ∈ Ioo 0 εMax, ∀ g e b (V : Finset (Space p.d)),
      e ∈ W₁ ε ×ˢ W₂ ε → b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6)) θ₀ ε →
      V ⊆ s21BinUniverse p.d b → 2 * k ≤ V.card →
      S21VisitedBinData p (Dc g).toExtMetric (Ec g).toExtMetric g (Work g) (δf ε) ℓ₀ AH (Jf ε)
        V₁ V₂ U₁ U₂ e b V →
      ∃ out : Finset (Space p.d) → Finset (Space p.d), ∀ I ∈ V.powersetCard k,
        out I ⊆ I ∧ r ≤ (out I).card ∧ id g ∈ Ev ε e b (out I))
    (hEv : ∀ ε e b Z, NullMeasurableSet (Ev ε e b Z) ((normLGFLaw p.d).map id))
    (hinv : ∀ ε ∈ Ioo 0 εMax, ∀ e ∈ W₁ ε ×ˢ W₂ ε,
      ∀ b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6)) θ₀ ε, ∀ m ∈ Finset.Icc r k,
      ∀ᵐ g ∂normLGFLaw p.d, ∀ Z ∈ (s21BinUniverse p.d b).powersetCard m,
        (shiftNorm (id g) (F ε e b Z) ∈ Ev ε e b Z ↔ addFun (id g) (F ε e b Z) ∈ Ev ε e b Z))
    (hF : ∀ ε e b Z, IsCMBounded (F ε e b Z) M)
    (hshift : ∀ ε ∈ Ioo 0 εMax, ∀ e ∈ W₁ ε ×ˢ W₂ ε,
      ∀ b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6)) θ₀ ε, ∀ m ∈ Finset.Icc r k,
      ∀ᵐ g ∂normLGFLaw p.d,
      ((((s21BinUniverse p.d b).powersetCard m).filter
          (fun Z => addFun (id g) (F ε e b Z) ∈ Ev ε e b Z)).card : ℝ) ≤
        K * ((2 : ℝ)⁻¹ ^ b.1) ^ (-((m : ℝ) - ⌈κ₂ * m⌉₊))) :
    S21TransferCountData (normLGFLaw p.d) (fun g => (Dc g).toExtMetric)
      (fun g => (Ec g).toExtMetric) C 0 1 AH pStar (s21Unit p 1 0) := by
  classical
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, hnorm, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  set B₀ := 2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6) with hB₀def
  have hB₀0 : 0 ≤ B₀ := add_nonneg (mul_nonneg (by norm_num) (mul_nonneg p.ξ.2.le hQ))
    (mul_nonneg p.ξ.2.le (by positivity))
  obtain ⟨ε₁, CB₀, hε₁, hε₁h, hCB₀, hbinsF⟩ := s21_bins_fields (θ₀ := θ₀) hB₀0 p.d
  set CB := CB₀ + 1 with hCBdef
  have hCB : 0 < CB := by linarith
  set v₀ := 7 * ℓ₀ / (48 * AH) / (2 * CB) with hv₀def
  have hv₀ : 0 < v₀ := by positivity
  obtain ⟨ε₂, hε₂, hε₂1, hv1⟩ := s21_v_le_one hv₀
  obtain ⟨ε₃, hε₃, htwo⟩ := s21_class_bin_two_k hv₀ hθ₀ k (B₀ := B₀)
  set εM := min εMax (min ε₁ (min ε₂ ε₃)) with hεM
  have hεM0 : 0 < εM := lt_min hεMax (lt_min hε₁ (lt_min hε₂ hε₃))
  have hεM1 : εM ≤ 1 := (min_le_right _ _).trans ((min_le_left _ _).trans (hε₁h.trans (by norm_num)))
  have hsub : ∀ ε ∈ Ioo 0 εM, ε ∈ Ioo 0 εMax := fun ε hε =>
    ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  have hsub1 : ∀ ε ∈ Ioo 0 εM, ε ∈ Ioo 0 ε₁ := fun ε hε =>
    ⟨hε.1, hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hsub2 : ∀ ε ∈ Ioo 0 εM, ε ∈ Ioo 0 ε₂ := fun ε hε =>
    ⟨hε.1, hε.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
  have hsub3 : ∀ ε ∈ Ioo 0 εM, ε < ε₃ := fun ε hε =>
    hε.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  -- the transfer failure sets
  have hT' : ∀ ε : ℝ, ∃ B : Set (Distribution p.d), ε ∈ Ioo 0 εMax →
      (normLGFLaw p.d).real B ≤ p₀ ∧
      {g | CappedWitness (Dc g).toExtMetric (Ec g).toExtMetric 0 1 (uf ε) (s21Unit p 1 0 g) AH} ⊆
        B ∪ {g | T21R5VisitedMenuDataShell (Dc g).toExtMetric (Ec g).toExtMetric
          (fun r z => s21Unit p r z g) (Work g) 1 C (s21Unit p 1 0 g) (δf ε) ℓ₀ AH ρm (Jf ε)
          V₁ V₂ U₁ U₂ (HigherDimLFPP.ratPt '' (W₁ ε : Set (Fin p.d → ℚ)))
          (HigherDimLFPP.ratPt '' (W₂ ε : Set (Fin p.d → ℚ)))} := by
    intro ε
    by_cases hε : ε ∈ Ioo 0 εMax
    · obtain ⟨-, -, B, hB, hW⟩ := hT ε hε
      exact ⟨B, fun _ => ⟨hB, hW⟩⟩
    · exact ⟨∅, fun h => absurd h hε⟩
  choose Bf hBf using hT'
  set Lo : ℝ → Set (Distribution p.d) := fun ε => {g | ∃ r : ℝ, ε ^ 2 ≤ r ∧ r ≤ 1 ∧
      ∃ z : Space p.d, cubicalRadius z ≤ 5 ∧
      s21Unit p r z g < r ^ (p.ξ.1 * Q p) * ε ^ (p.ξ.1 * (2 * p.d + 6)) * s21Unit p 1 0 g}
    with hLo
  set Cm := {g : Distribution p.d | ∀ x y,
      (Ec g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dc g).toExtMetric (x, y)} with hCm
  have hCm0 : normLGFLaw p.d Cmᶜ = 0 := ae_iff.mp hCE
  set event : ℝ → Set (Distribution p.d) := fun ε => {g | ∃ e ∈ W₁ ε ×ˢ W₂ ε,
      ∃ b ∈ s21Bins B₀ θ₀ ε, ∃ V ⊆ s21BinUniverse p.d b,
        v₀ / (Real.log ε⁻¹) ^ 2 ≤ (V.card : ℝ) * (2 : ℝ)⁻¹ ^ b.1 ∧
        S21VisitedBinData p (Dc g).toExtMetric (Ec g).toExtMetric g (Work g) (δf ε) ℓ₀ AH (Jf ε)
          V₁ V₂ U₁ U₂ e b V} with hevent
  set Up : ℝ → Set (Distribution p.d) := fun ε =>
    {g | ¬ S21UpperEnv p (Ec g).toExtMetric g (Work g) C κ lam a ρm (Jf ε)} with hUp
  set bad : ℝ → Set (Distribution p.d) := fun ε => Bf ε ∪ Lo ε ∪ Cmᶜ ∪ Up ε with hbad
  refine s21B_transferCountData_of_steps_ae hd2 (normLGFLaw p.d) id hnorm
    (fun g => (Dc g).toExtMetric) (fun g => (Ec g).toExtMetric) C 0 1 AH pStar (s21Unit p 1 0)
    (fun ε => W₁ ε ×ˢ W₂ ε) (fun ε => s21Bins B₀ θ₀ ε) (fun _ _ b => s21BinUniverse p.d b) Ev F
    (fun _ b => (2 : ℝ)⁻¹ ^ b.1) event bad r k 2 hk (εMax := εM) (v₀ := v₀) (CM := CM) (CB := CB)
    (M := M) (α := α) (H := H) (K := K) (κ₂ := κ₂) (θ₀ := θ₀) (Ecost := Ecost)
    hεM0 hεM1 hv₀ hCM hCB.le hα0 hα1 (le_trans (one_le_pow₀ (by norm_num)) hH) hK hκ₂ hθ₀.le hγ hdecay
    (fun ε hε => hmenu ε (hsub ε hε))
    (fun ε hε => ((hbinsF ε (hsub1 ε hε)).1).trans (by
      apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
    (fun ε hε => hv1 ε (hsub2 ε hε))
    (fun ε hε b hb => ((hbinsF ε (hsub1 ε hε)).2 b hb).1)
    ?_ ?_ ?_ hEv
    (fun ε hε e he b hb m hm => hinv ε (hsub ε hε) e he b hb m hm) hF
    (fun ε hε e he b hb => le_trans ((hbinsF ε (hsub1 ε hε)).2 b hb).2
      (mul_le_mul_of_nonneg_right hH (Real.rpow_nonneg hε.1.le _)))
    (fun ε hε e he b hb m hm => hshift ε (hsub ε hε) e he b hb m hm)
  · -- htransfer
    intro ε hε
    obtain ⟨hu1, hu2, -⟩ := hT ε (hsub ε hε)
    refine ⟨uf ε, hu1, hu2, fun g hg => ?_⟩
    obtain ⟨-, hW⟩ := hBf ε (hsub ε hε)
    rcases hW hg with hb | hv
    · exact Or.inl (Or.inl (Or.inl (Or.inl hb)))
    by_cases hlo : g ∈ Lo ε
    · exact Or.inl (Or.inl (Or.inl (Or.inr hlo)))
    by_cases hcm : g ∈ Cm
    swap
    · exact Or.inl (Or.inl (Or.inr hcm))
    by_cases hup : g ∈ Up ε
    · exact Or.inl (Or.inr hup)
    have henvg : S21UpperEnv p (Ec g).toExtMetric g (Work g) C κ lam a ρm (Jf ε) := by
      by_contra h; exact hup h
    right
    obtain ⟨hεe, hρ, habs⟩ := hside ε (hsub ε hε)
    obtain ⟨e, he, b, hb, V, hVU, hvb, hdata⟩ := t21r5_visited_bin_data p hQ (Dc g).toExtMetric
      (Ec g).toExtMetric g (Work g) (Jf ε) (W₁ ε) (W₂ ε) hC hε.1 hεe hκ hlam ha hℓ₀ hAH hθ₀.le hCB
      hcm (hJ ε (hsub ε hε)) hρ habs hlo henvg (hgrid g)
      ((hbinsF ε (hsub1 ε hε)).1.trans (by
        apply mul_le_mul_of_nonneg_right (by linarith) (by positivity))) hv
    refine ⟨e, he, b, hb, V, hVU, ?_, hdata⟩
    have hS : 0 < s21Unit p 1 0 g := s21Unit_pos p one_pos 0 g
    have heq : 7 * ℓ₀ / (48 * AH) * s21Unit p 1 0 g / (2 * s21Unit p 1 0 g * CB) = v₀ := by
      rw [hv₀def]; field_simp
    rw [heq] at hvb
    exact hvb
  · -- hbad
    intro ε hε
    have h1 : (normLGFLaw p.d).real (bad ε) ≤
        (normLGFLaw p.d).real (Bf ε) + (normLGFLaw p.d).real (Lo ε) +
          (normLGFLaw p.d).real Cmᶜ + (normLGFLaw p.d).real (Up ε) :=
      (measureReal_union_le _ _).trans (add_le_add ((measureReal_union_le _ _).trans
        (add_le_add (measureReal_union_le _ _) le_rfl)) le_rfl)
    have h2 := (hBf ε (hsub ε hε)).1
    have h3 : (normLGFLaw p.d).real (Lo ε) ≤ η :=
      ENNReal.toReal_le_of_le_ofReal hη (hlow ε (hsub ε hε))
    have h4 : (normLGFLaw p.d).real Cmᶜ = 0 := by
      simp only [Measure.real, hCm0, ENNReal.toReal_zero]
    have h5 : (normLGFLaw p.d).real (Up ε) ≤ ηU :=
      ENNReal.toReal_le_of_le_ofReal hηU (henv ε (hsub ε hε))
    linarith
  · -- hout
    intro ε hε g hg
    obtain ⟨e, he, b, hb, V, hVU, hvb, hdata⟩ := hg
    have h2k : 2 * k ≤ V.card := htwo ε hε.1 (hsub3 ε hε) (s21WinFinset ε) b hb V.card hvb
    obtain ⟨out, hout⟩ := hmap ε (hsub ε hε) g e b V he hb hVU h2k hdata
    exact ⟨e, he, b, hb, V, hVU, hvb, h2k, out, hout⟩

/-! ### The repaired bundle and the target -/

open Classical in
/-- **The repaired bundle `T21R5InputR2`.** It is `T21R5InputR` (canonical rule `Ecan`,
competitor `Dcomp`, optimal constant `C`, cap `AH`; no dependence on `p_*`) with three conjuncts
repaired:

* **The attachment** (SV-21.6 / SV-18.3; Prop. 11.2 / Lemma 12.9 / Lemma 13.13 / Prop. 3.3).
  - It is demanded only at the **two-sided good contacts** of the competitor
    (`T21R5GeoContact … 1 C (AH * s) V_i`).
  - These are good contacts lying on a `K_{0,1}`-geodesic of length `≤ A_H s` from `{ρ = 1/2}` to
    `{ρ = 3}`: the parent of a capped witness, as in T08-PA's repair `S08GeodesicContact`.
  - The vertex sets are δ-indexed.
* **The working-label field** (Lemma 2.9 / PR-SV-18) is required at the radius of the endpoint
  problem only (`T21R5DenseWorkingAt … 1`; T21-R5W's F1).
  - The good-level set `G` stays existential. It need not be the every-site level set that
    T21-R5W's F2 shows is empty for grid labels.
* **The upper-range environment** (SV-21.9) is required as an event whose failure has probability
  tending to zero as `ε → 0` (T21-R5W's F3, option (b)), not for every field.

The geometry, the constants and SV-21.10–.17's step conclusions are verbatim those of
`T21R5InputRW`. -/
def T21R5InputR2 (p : Parameters) (Ecan Dcomp : Rule p) (C AH : ℝ) : Prop :=
  ∃ (β₁ β₁' β₂ β₂' γ₁ γ₂ : ℝ) (V₁ V₂ U₁ U₂ : Set (Space p.d)) (κ lam a bexp : ℝ),
    1 ≤ β₁ ∧ β₁ < β₁' ∧ β₁' < β₂ ∧ β₂ < β₂' ∧ β₂' ≤ 2 ∧ 0 < γ₁ ∧ γ₁ < γ₂ ∧
    (∀ x : Space p.d, β₁ * 1 ≤ cubicalRadius (x - 0) → cubicalRadius (x - 0) ≤ β₁' * 1 →
      x ∈ V₁) ∧
    (∀ x : Space p.d, β₂ * 1 ≤ cubicalRadius (x - 0) → cubicalRadius (x - 0) ≤ β₂' * 1 →
      x ∈ V₂) ∧
    (∀ x ∈ V₁, cubicalRadius (x - 0) ≤ γ₁ * 1) ∧
    (∀ x ∈ V₂, γ₂ * 1 ≤ cubicalRadius (x - 0)) ∧
    IsCompact V₁ ∧ IsCompact V₂ ∧ IsCompact U₁ ∧ IsCompact U₂ ∧
    V₁ ⊆ cappedConstraint 0 1 ∧ V₂ ⊆ cappedConstraint 0 1 ∧
    U₁ ⊆ cappedConstraint 0 1 ∧ U₂ ⊆ cappedConstraint 0 1 ∧
    1 ≤ bexp ∧ 0 < κ ∧ 1 < lam ∧ 0 < a ∧
    -- SV-21.6 / SV-18.3: the local core attachment of the competitor's two-sided good contacts
    -- (points of a capped witness's parent, T08-PA) in each buffer, δ-indexed vertex sets
    T21R5AttachmentInputR (normLGFLaw p.d) (fun ω => (Ecan ω).toExtMetric) U₁ (s21Unit p 1 0)
      (fun ω x => T21R5GeoContact (Dcomp ω).toExtMetric (Ecan ω).toExtMetric 1 C
        (AH * s21Unit p 1 0 ω) V₁ x) ∧
    T21R5AttachmentInputR (normLGFLaw p.d) (fun ω => (Ecan ω).toExtMetric) U₂ (s21Unit p 1 0)
      (fun ω x => T21R5GeoContact (Dcomp ω).toExtMetric (Ecan ω).toExtMetric 1 C
        (AH * s21Unit p 1 0 ω) V₂ x) ∧
    -- SV-21.9's working labels and SV-21.10–.17, once `ℓ₀`, `ρm`, `Ecost` and the menus are fixed
    ∀ (ℓ₀ ρm Ecost : ℝ) (W₁ W₂ : ℝ → Finset (Fin p.d → ℚ)), 0 < ℓ₀ → 0 < ρm →
      ∃ (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ) (Jf : ℝ → Set ℤ) (εS : ℝ),
        0 < εS ∧ T21R5DenseWorkingAt (normLGFLaw p.d) Work G 1 ∧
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
          -- SV-21.10–.13: the output map on the visited bin data
          (∀ ε ∈ Ioo 0 εS, ∀ g e b (V : Finset (Space p.d)),
            e ∈ W₁ ε ×ˢ W₂ ε →
            b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6))
              (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2) ε →
            V ⊆ s21BinUniverse p.d b → 2 * k ≤ V.card →
            S21VisitedBinData p (Dcomp g).toExtMetric (Ecan g).toExtMetric g (Work g)
              (ε ^ bexp / 16) ℓ₀ AH (Jf ε) V₁ V₂ U₁ U₂ e b V →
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

/-- **T21-R5R2: `S21TransferCountData` in IF-15's consumer form from the repaired bundle
`T21R5InputR2`**, for every `p_* > 0`, from the strength of the canonical rule (shell quantile,
`t21r5a_shellZero_strong`), the comparison `E ≤ C D`, SV-21.3's canonical density (`hcan`) and
`T21R5InputR2`. -/
theorem t21r5_transferCountDataR2 (p : Parameters) (Ecan Dcomp : Rule p) (hE : Strong p Ecan)
    {C AH pStar κc : ℝ} (hC : 0 < C) (hAH : 0 < AH) (hpStar : 0 < pStar) (hκc : 0 ≤ κc)
    (hcomp : ∀ᵐ g ∂normLGFLaw p.d, ∀ x y,
      (Ecan g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp g).toExtMetric (x, y))
    (hcan : S21CanonicalSlackDensity (normLGFLaw p.d) (fun ω => (Ecan ω).toExtMetric)
      (s21Unit p) (fun R g => s21Unit p R 0 g) C (C / 2) κc 64 AH)
    (hin : T21R5InputR2 p Ecan Dcomp C AH) :
    S21TransferCountData (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
      (fun g => (Ecan g).toExtMetric) C 0 1 AH pStar (s21Unit p 1 0) := by
  have hQ : 0 ≤ Q p := hE.1.le
  have hshell := t21r5a_shellZero_strong p hE
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, -, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  obtain ⟨β₁, β₁', β₂, β₂', γ₁, γ₂, V₁, V₂, U₁, U₂, κ, lam, a, bexp, hβ₁, hβ₁', hβ₁₂, hβ₂, hβ₂',
    hγ₁, hγ, hV₁, hV₂, hV₁γ, hV₂γ, hV₁c, hV₂c, hU₁c, hU₂c, hV₁K, hV₂K, hU₁, hU₂, hbexp, hκ,
    hlam, ha, hatt₁, hatt₂, hsteps⟩ := hin
  obtain ⟨ε₁, CM, Ecost, ℓ₀, ρm, W₁, W₂, uf, hε₁, hℓ₀, hρm, hTF, hTW⟩ := t21r5r2_transfer_fields_shell
    (normLGFLaw p.d) Dcomp Ecan (fun R g => s21Unit p R 0 g) (s21Unit p) one_pos hC hAH
    (fun g => s21Unit_pos p one_pos 0 g) hβ₁ hβ₁' hβ₁₂ hβ₂ hβ₂' hγ₁ hγ hV₁ hV₂ hV₁γ hV₂γ hV₁c hV₂c
    hU₁c hU₂c hV₁K hV₂K hU₁ hU₂ hshell hcomp
    hatt₁ hatt₂
    hκc (by norm_num : (1 : ℝ) < 64) hcan (p₀ := pStar / 8) (by positivity) hbexp
  obtain ⟨Work, G, Jf, εS, hεS, hdense, hJf, hgrid, henv, r, k, Ev, F, M, α, H, K, κ₂, hk, hα0,
    hα1, hK, hκ₂, hH, hγ', hdecay, hmap, hEv, hinv, hF, hshift⟩ :=
    hsteps ℓ₀ ρm Ecost W₁ W₂ hℓ₀ hρm
  obtain ⟨εU, hεU, henvU⟩ := henv (pStar / 16) (by positivity)
  obtain ⟨ε₄, hε₄, hTJ⟩ := hTW Work G hdense
  obtain ⟨ε₂, hε₂, hlowS⟩ := s21_unit_lower_range_small_B p (B := 5) (by norm_num) (pStar / 16)
    (by positivity)
  obtain ⟨ε₃, hε₃, hsideS⟩ := s21_bin_constants_small hC hκ hlam ha hρm hAH
  set εV := min εS εU with hεV
  have hεV0 : 0 < εV := lt_min hεS hεU
  set εM := min ε₁ (min ε₄ (min εV (min ε₂ (min ε₃ (1 / 64))))) with hεM
  have hεM0 : 0 < εM :=
    lt_min hε₁ (lt_min hε₄ (lt_min hεV0 (lt_min hε₂ (lt_min hε₃ (by norm_num)))))
  have h1 : ∀ ε ∈ Ioo 0 εM, ε ∈ Ioo 0 ε₁ := fun ε hε =>
    ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  have h4 : ∀ ε ∈ Ioo 0 εM, ε ∈ Ioo 0 ε₄ := fun ε hε =>
    ⟨hε.1, hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hSV : ∀ ε ∈ Ioo 0 εM, ε < εV := fun ε hε =>
    hε.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hS' : ∀ ε ∈ Ioo 0 εM, ε ∈ Ioo 0 εS := fun ε hε =>
    ⟨hε.1, (hSV ε hε).trans_le (min_le_left _ _)⟩
  have hU' : ∀ ε ∈ Ioo 0 εM, ε ∈ Ioo 0 εU := fun ε hε =>
    ⟨hε.1, (hSV ε hε).trans_le (min_le_right _ _)⟩
  have h2 : ∀ ε ∈ Ioo 0 εM, ε < ε₂ := fun ε hε =>
    hε.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have h3 : ∀ ε ∈ Ioo 0 εM, ε < ε₃ := fun ε hε =>
    hε.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have h64 : ∀ ε ∈ Ioo 0 εM, ε < 1 / 64 := fun ε hε =>
    hε.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  have hq0 : 0 < κ / (C - C / 2 + κ) := div_pos hκ (by linarith)
  have hq1 : κ / (C - C / 2 + κ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hθ₀ : 0 < Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam) / 2 := by
    have := Real.log_pos (one_lt_inv₀ hq0 |>.mpr hq1)
    have := Real.log_pos hlam
    positivity
  exact t21r5r2_transferCountData_assembled p hQ Dcomp Ecan Work W₁ W₂ uf (fun ε => ε ^ bexp / 16)
    Jf Ev F (CM := max CM 0)
    hk hC hκ hlam ha hℓ₀ hAH hθ₀ (by positivity : (0 : ℝ) ≤ pStar / 16)
    (by positivity : (0 : ℝ) ≤ pStar / 16)
    (by linarith : pStar / 8 + pStar / 16 + pStar / 16 ≤ pStar / 4) hεM0 (le_max_right _ _) hα0 hα1 hK hκ₂
    hγ' hdecay hH hcomp
    (fun ε hε => ((hTF ε (h1 ε hε)).1).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hε.1.le _)))
    (fun ε hε => by
      obtain ⟨-, hu1, hu2⟩ := hTF ε (h1 ε hε)
      obtain ⟨hJW, hJG, hJd⟩ := hJf ε hε.1 (h64 ε hε)
      exact ⟨hu1, hu2, hTJ ε (h4 ε hε) (Jf ε) hJW hJG hJd⟩)
    (fun ε hε => (hJf ε hε.1 (h64 ε hε)).1)
    (fun ε hε => hlowS ε hε.1 (h2 ε hε))
    (fun ε hε => hsideS ε hε.1 (h3 ε hε))
    (fun ε hε => henvU ε (hU' ε hε)) hgrid
    (fun ε hε g e b V he hb hV h2k hd => hmap ε (hS' ε hε) g e b V he hb hV h2k hd) hEv
    (fun ε hε e he b hb m hm => hinv ε (hS' ε hε) e he b hb m hm) hF
    (fun ε hε e he b hb m hm => hshift ε (hS' ε hε) e he b hb m hm)

/-! ### Non-refutation

The four refutations and why they do not apply:
* **T21-R5a.** It needs fixed vertex sets. The vertex sets here are δ-indexed.
* **T21-R5A.** It needs a singular point among the contacts. Here contacts are nonsingular, and so
  are their limits.
* **T08-PA.** It needs contacts behind an escape barrier (thick points). For two-sided contacts the
  escape cost is at most the parent's visit span of the ball, which Lemma 13.13 bounds.
* **T21-R5W.** It needs the all-radius working field. The radius-one field is consistent with grid
  labels.

Finally, the repair only weakens the bundle (`t21r5r2_of_inputR`). -/

/-- The two endpoints of a geodesic contact's parent: on `{ρ = R/2}` and on `{ρ = 3R}`, both at
`D`-distance `≤ L` from the contact. -/
theorem t21r5r2_geodesicContact_partners {d : ℕ} (D : ExtMetric (Space d)) {R L : ℝ}
    {x : Space d} (h : S08GeodesicContact D R L x) :
    ∃ u w : Space d, u ∈ cappedConstraint (0 : Space d) R ∧ w ∈ cappedConstraint (0 : Space d) R ∧
      cubicalRadius (u - 0) = R / 2 ∧ cubicalRadius (w - 0) = 3 * R ∧
      D (u, x) ≤ ENNReal.ofReal L ∧ D (x, w) ≤ ENNReal.ofReal L := by
  obtain ⟨a, b, P, hab, hgeo, hcont, hlen, hPa, hPb, t, ht, rfl⟩ := h
  have hcurve₁ : D.IsCurve (fun s => (P s : Space d)) a t :=
    ⟨ht.1, hgeo.1.2.mono (Icc_subset_Icc le_rfl ht.2)⟩
  have hcurve₂ : D.IsCurve (fun s => (P s : Space d)) t b :=
    ⟨ht.2, hgeo.1.2.mono (Icc_subset_Icc ht.1 le_rfl)⟩
  refine ⟨P a, P b, (P a).2, (P b).2, hPa, hPb, ?_, ?_⟩
  · exact (D.le_internal _ _).trans ((D.internal_le_len _ hcurve₁ fun s _ => (P s).2).trans
      ((s08pa_len_sub_le D _ le_rfl ht.2).trans hlen))
  · exact (D.le_internal _ _).trans ((D.internal_le_len _ hcurve₂ fun s _ => (P s).2).trans
      ((s08pa_len_sub_le D _ ht.1 le_rfl).trans hlen))

/-- A point with finite distance to points of two different spheres is nonsingular. -/
theorem t21r5r2_nonsingular_of_partners {d : ℕ} (D : ExtMetric (Space d)) {R : ℝ} (hR : 0 < R)
    {x u w : Space d} (hu : cubicalRadius (u - 0) = R / 2) (hw : cubicalRadius (w - 0) = 3 * R)
    (hux : D (u, x) < ⊤) (hxw : D (x, w) < ⊤) : D.Nonsingular x := by
  by_cases hwx : w = x
  · refine ⟨u, ?_, ?_⟩
    · intro hux'
      rw [hux', ← hwx, hw] at hu
      linarith
    · change D (x, u) < ⊤
      rw [D.comm]
      exact hux
  · exact ⟨w, hwx, hxw⟩

/-- **Two-sided contacts are nonsingular** (`R > 0`): the contact has finite distance to the two
endpoints of its parent, and the endpoints lie on different spheres. -/
theorem t21r5r2_geodesicContact_nonsingular {d : ℕ} (D : ExtMetric (Space d)) {R L : ℝ}
    (hR : 0 < R) {x : Space d} (h : S08GeodesicContact D R L x) : D.Nonsingular x := by
  obtain ⟨u, w, -, -, hu, hw, hux, hxw⟩ := t21r5r2_geodesicContact_partners D h
  exact t21r5r2_nonsingular_of_partners D hR hu hw (hux.trans_lt ENNReal.ofReal_lt_top)
    (hxw.trans_lt ENNReal.ofReal_lt_top)

/-- Nonsingularity transfers along a comparison `E ≤ c D`. -/
theorem t21r5r2_nonsingular_of_comp {d : ℕ} {D E : ExtMetric (Space d)} {c : ℝ}
    (hcomp : ∀ x y, E (x, y) ≤ ENNReal.ofReal c * D (x, y)) {x : Space d}
    (h : D.Nonsingular x) : E.Nonsingular x := by
  obtain ⟨y, hyx, hfin⟩ := h
  exact ⟨y, hyx, (hcomp x y).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)⟩

/-- **Two-sided good contacts are nonsingular for the access metric** `B` when `B ≤ c A`. -/
theorem t21r5r2_geoContact_nonsingular {d : ℕ} {A B : ExtMetric (Space d)} {R C L c : ℝ}
    (hR : 0 < R) (hcomp : ∀ x y, B (x, y) ≤ ENNReal.ofReal c * A (x, y))
    {V : Set (Space d)} {x : Space d} (h : T21R5GeoContact A B R C L V x) : B.Nonsingular x :=
  t21r5r2_nonsingular_of_comp hcomp (t21r5r2_geodesicContact_nonsingular A hR h.2)

/-- **The nonsingular-limit lemma**: for a lower semicontinuous metric `D` and `R > 0`, every limit
of two-sided contacts of cost `L` is nonsingular. The endpoints of the parents lie in the compact
`K_{0,R}` on the spheres `{ρ = R/2}` and `{ρ = 3R}`, and lower semicontinuity bounds the limit's
distances to the limits of the endpoints by `L`. -/
theorem t21r5r2_geodesicContact_closure_nonsingular {d : ℕ} (D : LSCMetric (Space d)) {R L : ℝ}
    (hR : 0 < R) {y : Space d}
    (hy : y ∈ closure {x | S08GeodesicContact D.toExtMetric R L x}) :
    D.toExtMetric.Nonsingular y := by
  obtain ⟨x, hxS, hxy⟩ := mem_closure_iff_seq_limit.mp hy
  have hpc := fun n => t21r5r2_geodesicContact_partners D.toExtMetric (hxS n)
  choose u w huK hwK hu hw hux hxw using hpc
  obtain ⟨⟨u', w'⟩, -, φ, hφ, hlim⟩ :=
    ((PositiveQMetric.isCompact_cappedConstraint (0 : Space d) R).prod
      (PositiveQMetric.isCompact_cappedConstraint (0 : Space d) R)).tendsto_subseq
      (x := fun n => (u n, w n)) (fun n => ⟨huK n, hwK n⟩)
  have hulim : Tendsto (fun n => u (φ n)) atTop (𝓝 u') :=
    (continuous_fst.tendsto _).comp hlim
  have hwlim : Tendsto (fun n => w (φ n)) atTop (𝓝 w') :=
    (continuous_snd.tendsto _).comp hlim
  have hxlim : Tendsto (fun n => x (φ n)) atTop (𝓝 y) := hxy.comp hφ.tendsto_atTop
  have hu' : cubicalRadius (u' - 0) = R / 2 :=
    s18_cubicalRadius_of_tendsto (x := fun n => u (φ n)) (fun n => hu (φ n)) hulim
  have hw' : cubicalRadius (w' - 0) = 3 * R :=
    s18_cubicalRadius_of_tendsto (x := fun n => w (φ n)) (fun n => hw (φ n)) hwlim
  have h1 : D.toExtMetric (u', y) ≤ ENNReal.ofReal L := by
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨n, hn⟩ := ((hulim.prodMk_nhds hxlim).eventually
      (D.lowerSemicontinuous (u', y) _ hlt)).exists
    exact absurd (hux (φ n)) (not_le.mpr hn)
  have h2 : D.toExtMetric (y, w') ≤ ENNReal.ofReal L := by
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨n, hn⟩ := ((hxlim.prodMk_nhds hwlim).eventually
      (D.lowerSemicontinuous (y, w') _ hlt)).exists
    exact absurd (hxw (φ n)) (not_le.mpr hn)
  exact t21r5r2_nonsingular_of_partners D.toExtMetric hR hu' hw'
    (h1.trans_lt ENNReal.ofReal_lt_top) (h2.trans_lt ENNReal.ofReal_lt_top)

/-- **T21-R5A's premise fails**: under `B ≤ c A` (`R > 0`), a `B`-singular point is never a
two-sided good contact. So the attachment conjunct is never demanded at the singular collar
points of `t21r5A_target_false_of_singular`. -/
theorem t21r5r2_singular_not_geoContact {d : ℕ} {A B : ExtMetric (Space d)} {R C L c : ℝ}
    (hR : 0 < R) (hcomp : ∀ x y, B (x, y) ≤ ENNReal.ofReal c * A (x, y))
    {V : Set (Space d)} {x : Space d} (hsing : ¬ B.Nonsingular x) :
    ¬ T21R5GeoContact A B R C L V x :=
  fun h => hsing (t21r5r2_geoContact_nonsingular hR hcomp h)

/-- The cubical radius of `x - x` is zero. -/
theorem t21r5r2_cubicalRadius_self {d : ℕ} (x : Space d) : cubicalRadius (x - x) = 0 := by
  rw [sub_self]
  unfold cubicalRadius
  have h : (fun i : Fin d => (0 : Space d) i) = 0 := by ext i; simp
  rw [h, norm_zero]

open LQGMetric.MetricGeometry in
/-- **Escape from a two-sided contact costs at most the parent's visit span**. Let `P` be a
Euclidean-continuous unit-speed `D`-curve on `[a, b]` and `t ∈ [a, b]`, with the endpoint `P b` at
cubical distance `≥ r` from `P t`. If every two visit times of the closed ball `B(P t, r)` are
within `M` of each other (Lemma 13.13's occupation bound), then some point `y` of the `r`-sphere
about `P t` has `D(P t, y) ≤ M`. -/
theorem t21r5r2_escape_le_visitSpan {d : ℕ} (D : ExtMetric (Space d)) {K : Set (Space d)}
    {P : ℝ → K} {a b t r M : ℝ} (hcurve : D.IsCurve (fun τ => (P τ : Space d)) a b)
    (hunit : HasUnitSpeedOn (D.pt ∘ fun τ => (P τ : Space d)) (Icc a b))
    (hcont : ContinuousOn (fun τ => (P τ : Space d)) (Icc a b)) (ht : t ∈ Icc a b)
    (hr : 0 ≤ r) (hb : r ≤ cubicalRadius ((P b : Space d) - (P t : Space d)))
    (hspan : ∀ τ₁ ∈ Icc a b, ∀ τ₂ ∈ Icc a b, cubicalRadius ((P τ₁ : Space d) - (P t : Space d)) ≤ r →
      cubicalRadius ((P τ₂ : Space d) - (P t : Space d)) ≤ r → τ₂ - τ₁ ≤ M) :
    ∃ y : Space d, cubicalRadius (y - (P t : Space d)) = r ∧
      D ((P t : Space d), y) ≤ ENNReal.ofReal M := by
  have hf : ContinuousOn (fun τ => cubicalRadius ((P τ : Space d) - (P t : Space d))) (Icc t b) :=
    ((continuous_cubicalRadius.comp (continuous_sub_right ((P t : Space d)))).comp_continuousOn
      hcont).mono (Icc_subset_Icc ht.1 le_rfl)
  have h0 : cubicalRadius ((P t : Space d) - (P t : Space d)) = 0 :=
    t21r5r2_cubicalRadius_self _
  obtain ⟨t', ht', ht'r⟩ : r ∈ (fun τ => cubicalRadius ((P τ : Space d) - (P t : Space d))) '' Icc t b :=
    intermediate_value_Icc ht.2 hf ⟨by rw [h0]; exact hr, hb⟩
  have hcurve' : D.IsCurve (fun τ => (P τ : Space d)) t t' :=
    ⟨ht'.1, hcurve.2.mono (Icc_subset_Icc ht.1 ht'.2)⟩
  have hlen : D.len (fun τ => (P τ : Space d)) t t' = ENNReal.ofReal (t' - t) :=
    curveLength_of_hasUnitSpeedOn_Icc hunit ht ⟨ht.1.trans ht'.1, ht'.2⟩ ht'.1
  have hle : t' - t ≤ M :=
    hspan t ht t' ⟨ht.1.trans ht'.1, ht'.2⟩ (by rw [h0]; exact hr) ht'r.le
  refine ⟨P t', ht'r, ?_⟩
  calc D ((P t : Space d), (P t' : Space d)) ≤ D.internal K (P t, P t') :=
        D.le_internal K (P t, P t')
    _ ≤ D.len (fun τ => (P τ : Space d)) t t' := D.internal_le_len K hcurve' fun s _ => (P s).2
    _ = ENNReal.ofReal (t' - t) := hlen
    _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal hle

/-- **T08-PA's barrier fails at two-sided contacts.** T08-PA's thick-point refutation
(`s08pa_le_internal_of_sphere`, `S08PAThickContactGeom`) needs contacts `x` with
`m ≤ D(x, y)` for every `y` on a sphere about `x`, with `m = 2δs`. At a point of a parent whose
visit span of that ball is `< m`, no such barrier holds. -/
theorem t21r5r2_no_barrier_of_visitSpan {d : ℕ} (D : ExtMetric (Space d)) {K : Set (Space d)}
    {P : ℝ → K} {a b t r M m : ℝ} (hcurve : D.IsCurve (fun τ => (P τ : Space d)) a b)
    (hunit : HasUnitSpeedOn (D.pt ∘ fun τ => (P τ : Space d)) (Icc a b))
    (hcont : ContinuousOn (fun τ => (P τ : Space d)) (Icc a b)) (ht : t ∈ Icc a b)
    (hr : 0 ≤ r) (hb : r ≤ cubicalRadius ((P b : Space d) - (P t : Space d)))
    (hspan : ∀ τ₁ ∈ Icc a b, ∀ τ₂ ∈ Icc a b, cubicalRadius ((P τ₁ : Space d) - (P t : Space d)) ≤ r →
      cubicalRadius ((P τ₂ : Space d) - (P t : Space d)) ≤ r → τ₂ - τ₁ ≤ M) (hMm : M < m) :
    ¬ ∀ y : Space d, cubicalRadius (y - (P t : Space d)) = r →
      ENNReal.ofReal m ≤ D ((P t : Space d), y) := by
  intro hbar
  obtain ⟨y, hy, hle⟩ := t21r5r2_escape_le_visitSpan D hcurve hunit hcont ht hr hb hspan
  have hM0 : 0 ≤ M := by
    have h0 : cubicalRadius ((P t : Space d) - (P t : Space d)) ≤ r := by
      rw [t21r5r2_cubicalRadius_self]; exact hr
    have := hspan t ht t ht h0 h0
    linarith
  have hlt : ENNReal.ofReal M < ENNReal.ofReal m :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hMm
  exact absurd ((hbar y hy).trans hle) (not_le.mpr hlt)

/-- **T21-R5W's refutation does not apply.** Take the grid-site labels (every site of the level-`j`
grid works at level `j`, on every field), `G = ℤ` and `Jf ε = Win(ε, 1)`. Then:
* the radius-one working field holds, with an empty failure event;
* the level sets are admissible;
* the labels are grid-supported.

T21-R5W shows that the all-radius field contradicts the last two (`t21r5w_dense_grid_false`). -/
theorem t21r5r2_working_consistent {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) :
    T21R5DenseWorkingAt P (fun _ z j => z ∈ t21r5wGrid d j) univ 1 ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 / 64 →
      HigherDimLQGMetric.scaleWin ε 1 ⊆ HigherDimLQGMetric.scaleWin ε 1 ∧
      HigherDimLQGMetric.scaleWin ε 1 ⊆ (univ : Set ℤ) ∧
      (1 / 4 : ℝ) * (HigherDimLQGMetric.scaleWin ε 1).ncard <
        (HigherDimLQGMetric.scaleWin ε 1).ncard) ∧
    (∀ (_ω : Ω) (z : Space d) (j : ℤ), z ∈ t21r5wGrid d j →
      z ∈ (gridIndex d (⌈4 / ((64 : ℝ) ^ j / 4)⌉₊ + 1)).image (gridPoint ((64 : ℝ) ^ j / 4))) := by
  refine ⟨⟨1, 1, one_pos, fun ε _ _ J _ _ _ => ?_⟩, fun ε hε hε64 => ⟨subset_rfl, subset_univ _, ?_⟩,
    fun _ _ _ h => h⟩
  · refine (measure_mono (t := ∅) ?_).trans (by simp)
    intro ω hω
    change ¬ _ at hω
    apply hω
    intro x hx
    have hJeq : {j ∈ J | ∃ z : Space d, cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧
        z ∈ t21r5wGrid d j} = J :=
      Set.ext fun j => ⟨fun h => h.1, fun hj => ⟨hj, by
        obtain ⟨z, hz, hlt⟩ := t21r5w_grid_covers_unit j hx
        exact ⟨z, hlt, hz⟩⟩⟩
    show J.ncard ≤ 2 * {j ∈ J | ∃ z : Space d, cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 ∧
        z ∈ t21r5wGrid d j}.ncard
    rw [hJeq]
    omega
  · have h64 : (64 : ℝ) ^ (-((0 : ℝ) + 1)) = 1 / 64 := by
      rw [zero_add, Real.rpow_neg_one]; norm_num
    have hpos := scaleWin_long (N := 0) hε hε64 one_pos (by rw [h64]; exact hε64)
    linarith

/-- **Good levels over grid sites** (T21-R5W's repair F2): levels at which every site of the
level grid fails to work with probability `≤ q₀`. -/
def T21R5GridGoodLevels {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Work : Ω → Space d → ℤ → Prop) (q₀ : ℝ) : Set ℤ :=
  {j | ∀ z ∈ t21r5wGrid d j, P {ω | ¬ Work ω z j} ≤ ENNReal.ofReal q₀}

/-- For the grid-site labels every level is a grid good level, in contrast to the every-site
levels, which are empty (`t21r5w_allSiteLevels_grid_empty`). -/
theorem t21r5r2_gridGoodLevels_univ {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (q₀ : ℝ) : T21R5GridGoodLevels P (fun _ z j => z ∈ t21r5wGrid d j) q₀ = univ :=
  by
  refine eq_univ_of_forall fun j z hz => (measure_mono (t := ∅) ?_).trans (by simp)
  intro ω hω
  change ¬ _ at hω
  exact hω hz

/-- The old upper-environment conjunct (every field) gives the new one (small probability). -/
theorem t21r5r2_upperEnv_small_of_all {p : Parameters} {Ecan : Rule p}
    {Work : Distribution p.d → Space p.d → ℤ → Prop} {C κ lam a ρm εS : ℝ} {Jf : ℝ → Set ℤ}
    (hεS : 0 < εS)
    (h : ∀ ε ∈ Ioo 0 εS, ∀ g, S21UpperEnv p (Ecan g).toExtMetric g (Work g) C κ lam a ρm (Jf ε)) :
    ∀ ηU : ℝ, 0 < ηU → ∃ εU : ℝ, 0 < εU ∧ ∀ ε ∈ Ioo 0 εU, normLGFLaw p.d
      {g | ¬ S21UpperEnv p (Ecan g).toExtMetric g (Work g) C κ lam a ρm (Jf ε)} ≤
        ENNReal.ofReal ηU :=
  fun _ _ => ⟨εS, hεS, fun ε hε => by
    refine (measure_mono (t := ∅) ?_).trans (by simp)
    intro g hg
    change ¬ _ at hg
    exact hg (h ε hε g)⟩

/-- **The repair only weakens the bundle**: `T21R5InputR` gives `T21R5InputR2`. Every changed
conjunct is implied by the old one: the attachment is antitone in the contact class, the
all-radius working field gives the radius-one field, and "every field" gives "small
probability". -/
theorem t21r5r2_of_inputR {p : Parameters} {Ecan Dcomp : Rule p} {C AH : ℝ}
    (h : T21R5InputR p Ecan Dcomp C AH) : T21R5InputR2 p Ecan Dcomp C AH := by
  obtain ⟨β₁, β₁', β₂, β₂', γ₁, γ₂, V₁, V₂, U₁, U₂, κ, lam, a, bexp, hβ₁, hβ₁', hβ₁₂, hβ₂, hβ₂',
    hγ₁, hγ, hV₁, hV₂, hV₁γ, hV₂γ, hV₁c, hV₂c, hU₁c, hU₂c, hV₁K, hV₂K, hU₁, hU₂, hbexp, hκ,
    hlam, ha, hatt₁, hatt₂, hsteps⟩ := h
  refine ⟨β₁, β₁', β₂, β₂', γ₁, γ₂, V₁, V₂, U₁, U₂, κ, lam, a, bexp, hβ₁, hβ₁', hβ₁₂, hβ₂, hβ₂',
    hγ₁, hγ, hV₁, hV₂, hV₁γ, hV₂γ, hV₁c, hV₂c, hU₁c, hU₂c, hV₁K, hV₂K, hU₁, hU₂, hbexp, hκ,
    hlam, ha, t21r5r_attachR_mono (fun _ _ hx => hx.1) hatt₁,
    t21r5r_attachR_mono (fun _ _ hx => hx.1) hatt₂, fun ℓ₀ ρm Ecost W₁ W₂ hℓ₀ hρm => ?_⟩
  obtain ⟨Work, G, Jf, εS, hεS, hdense, hJf, hgrid, henv, hrest⟩ :=
    hsteps ℓ₀ ρm Ecost W₁ W₂ hℓ₀ hρm
  exact ⟨Work, G, Jf, εS, hεS, t21r5r2_denseAt_of_dense one_pos hdense, hJf, hgrid,
    t21r5r2_upperEnv_small_of_all hεS henv, hrest⟩


/-! ### IF-15's and `Theorem12OpenInputs6`'s consumer forms for `T21R5InputR2` -/

namespace Interfaces

/-- IF-15's `I15S21Sublevel` (all `d`) with its last conjunct `S21TransferCountData` replaced by
T21-R5's named hypothesis `T21R5InputR2` (every other conjunct verbatim). -/
def T21R5SublevelR2 (p : Parameters) (Ecan Dcomp : Rule p) (C : ℝ) : Prop :=
        ∃ (aH AH pStar κc δ₀ pH b Λ pu : ℝ) (ℓ ℓu : ℕ) (M' : ℝ≥0∞),
          0 < aH ∧ 2 * aH ≤ AH ∧ 0 < pStar ∧ 0 < κc ∧
          E24DenseLabelConcentrationInput (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
            (fun g => (Ecan g).toExtMetric) (s21Unit p) C aH AH pStar ∧
          0 < δ₀ ∧ 0 < ℓ ∧ 1 < pH ∧ s21AnnularL p.d pH ≤ ℓ ∧ M' < ⊤ ∧ 0 ≤ b ∧
          1 + Real.exp (-b) * ((2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3 + 1) *
            (2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3) * (1 + s21RetainedMomentBound p pH ℓ M')).toReal ≤
              Real.exp (pH * (ℓ : ℝ)) ∧
          (∀ ρ : ℝ, 0 < ρ → S21ChainCoreMoments p Ecan C κc δ₀ ρ ℓ pH M') ∧
          1 + 2 * p.d * Real.log 64 ≤
            Real.log ((C - C / 2 + κc) / κc) * (1 / 160) - (s21GaussKappa p pH ℓ + 1) / 3 ∧
          1 + 2 * p.d * Real.log 64 + 1 ≤
            2 * Real.log ((C - C / 2 + κc) / κc) / p.ξ.1 - 2 * (Q p + 1) * Real.log 64 ∧
          Λ * (1 + (Real.exp (b + Real.log ((C - C / 2 + κc) / κc)) - 1) / (C - C / 2 + κc)) ≤
            AH ∧
          0 < ℓu ∧ 0 < pu ∧ s21UnitLambda p ℓu pu ≤ Λ ∧ S21UnitWindowDecoupling p Λ ℓu pu ∧
          T21R5InputR2 p Ecan Dcomp C AH

/-- IF-15's `I15S21SublevelD3` (`d ≤ 3`) with `S21TransferCountData` replaced by `T21R5InputR2`. -/
def T21R5SublevelR2D3 (p : Parameters) (Ecan Dcomp : Rule p) (C : ℝ) : Prop :=
        ∃ (aH AH pStar κc δ₀ pH b Λ pu : ℝ) (ℓ ℓu : ℕ) (M' : ℝ≥0∞),
          0 < aH ∧ 2 * aH ≤ AH ∧ 0 < pStar ∧ 0 < κc ∧
          E24DenseLabelConcentrationInput (normLGFLaw p.d) (fun g => (Dcomp g).toExtMetric)
            (fun g => (Ecan g).toExtMetric) (s21Unit p) C aH AH pStar ∧
          0 < δ₀ ∧ 0 < ℓ ∧ 1 < pH ∧ s21AnnularL p.d pH ≤ ℓ ∧ M' < ⊤ ∧ 0 ≤ b ∧
          1 + Real.exp (-b) * ((2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3 + 1) *
            (2 : ℝ≥0∞) ^ (pH * (ℓ : ℝ) * 3) * (1 + s21RetainedMomentBound p pH ℓ M')).toReal ≤
              Real.exp (pH * (ℓ : ℝ)) ∧
          (∀ ρ : ℝ, 0 < ρ → S21ChainCoreMoments p Ecan C κc δ₀ ρ ℓ pH M') ∧
          1 + 2 * p.d * Real.log 64 ≤
            Real.log ((C - C / 2 + κc) / κc) * (1 / 160) - (s21GaussKappa p pH ℓ + 1) / 3 ∧
          1 + 2 * p.d * Real.log 64 + 1 ≤
            2 * Real.log ((C - C / 2 + κc) / κc) / p.ξ.1 - 2 * (Q p + 1) * Real.log 64 ∧
          Λ * (1 + (Real.exp (b + Real.log ((C - C / 2 + κc) / κc)) - 1) / (C - C / 2 + κc)) ≤
            AH ∧
          0 < ℓu ∧ 1 < pu ∧ s21UnitL p.d pu ≤ ℓu ∧ s21UnitLambda p ℓu pu ≤ Λ ∧
          T21R5InputR2 p Ecan Dcomp C AH

/-- **R5 in IF-15's exact form (all `d`)**: `T21R5SublevelR2` gives `I15S21Sublevel`; its last
conjunct `S21TransferCountData` is `t21r5_transferCountDataR2`, with the canonical density from the
bundle's own SV-21.3 data (`s21_canonicalDensity_actual_annularMetric`). -/
theorem t21r5_sublevelR2 {p : Parameters} {Ecan Dcomp : Rule p} {C : ℝ} (hE : Strong p Ecan)
    (hopt : I15OptimalConstant p Ecan Dcomp C) (hsub : S21LocalSublevelInput p Ecan)
    (h : T21R5SublevelR2 p Ecan Dcomp C) : I15S21Sublevel p Ecan Dcomp C := by
  obtain ⟨aH, AH, pStar, κc, δ₀, pH, b, Λ, pu, ℓ, ℓu, M', haH, hAH2, hpStar, hκc, hlabel, hδ₀,
    hℓ, hpH, hLℓ, hM', hb, hcapb, hmom, hrate, hβ, hAH, hℓu, hpu, hΛ, hdec, hT⟩ := h
  have hcan := s21_canonicalDensity_actual_annularMetric p hE.1.le Ecan hE
    (fun s x y => s21LscEval s (x, y)) (s21_lscCode_ev_lsc p.d) hopt.1 hκc hδ₀ hℓ hpH hLℓ hM' hb
    hcapb (fun ρ hρ => s21_chainAnnularMetricLocality_of_sublevel p Ecan hρ hsub (hmom ρ hρ))
    hrate hβ hAH hℓu hpu hΛ hdec
  exact ⟨aH, AH, pStar, κc, δ₀, pH, b, Λ, pu, ℓ, ℓu, M', haH, hAH2, hpStar, hκc, hlabel, hδ₀,
    hℓ, hpH, hLℓ, hM', hb, hcapb, hmom, hrate, hβ, hAH, hℓu, hpu, hΛ, hdec,
    t21r5_transferCountDataR2 p Ecan Dcomp hE hopt.1 (by linarith) hpStar hκc.le hopt.2.1 hcan
      hT⟩

/-- **R5 in IF-15's exact form (`d ≤ 3`)**: `T21R5SublevelR2D3` gives `I15S21SublevelD3`. -/
theorem t21r5_sublevelR2D3 {p : Parameters} (hd3 : p.d ≤ 3) {Ecan Dcomp : Rule p} {C : ℝ}
    (hE : Strong p Ecan) (hopt : I15OptimalConstant p Ecan Dcomp C)
    (hsub : S21LocalSublevelInput p Ecan) (h : T21R5SublevelR2D3 p Ecan Dcomp C) :
    I15S21SublevelD3 p Ecan Dcomp C := by
  obtain ⟨aH, AH, pStar, κc, δ₀, pH, b, Λ, pu, ℓ, ℓu, M', haH, hAH2, hpStar, hκc, hlabel, hδ₀,
    hℓ, hpH, hLℓ, hM', hb, hcapb, hmom, hrate, hβ, hAH, hℓu, hpu, hLu, hΛ, hT⟩ := h
  have hcan := s21_canonicalDensity_actual_annularMetric_d3 p hE.1.le hd3 Ecan hE
    (fun s x y => s21LscEval s (x, y)) (s21_lscCode_ev_lsc p.d) hopt.1 hκc hδ₀ hℓ hpH hLℓ hM' hb
    hcapb (fun ρ hρ => s21_chainAnnularMetricLocality_of_sublevel p Ecan hρ hsub (hmom ρ hρ))
    hrate hβ hAH hℓu hpu hLu hΛ
  exact ⟨aH, AH, pStar, κc, δ₀, pH, b, Λ, pu, ℓ, ℓu, M', haH, hAH2, hpStar, hκc, hlabel, hδ₀,
    hℓ, hpH, hLℓ, hM', hb, hcapb, hmom, hrate, hβ, hAH, hℓu, hpu, hLu, hΛ,
    t21r5_transferCountDataR2 p Ecan Dcomp hE hopt.1 (by linarith) hpStar hκc.le hopt.2.1 hcan
      hT⟩

/-- IF-15's `I15S21SublevelInputs` with `T21R5SublevelR2` in place of `I15S21Sublevel`. -/
def T21R5SublevelR2Inputs (p : Parameters) : Prop :=
  ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → Normalized Ecan →
    I15StrongProfileDenseInput p Ecan (i15PowerProfile p) ∧ S21LocalSublevelInput p Ecan ∧
      ∀ Dcomp : Rule p, Strong p Dcomp → ∀ C : ℝ, I15OptimalConstant p Ecan Dcomp C →
        ∀ τ, 0 < normLGFLaw p.d (i15S21Template p Ecan Dcomp C τ) →
          T21R5SublevelR2 p Ecan Dcomp C

/-- IF-15's `I15S21SublevelD3Inputs` with `T21R5SublevelR2D3` in place of `I15S21SublevelD3`. -/
def T21R5SublevelR2D3Inputs (p : Parameters) : Prop :=
  ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → Normalized Ecan →
    I15StrongProfileDenseInput p Ecan (i15PowerProfile p) ∧ S21LocalSublevelInput p Ecan ∧
      ∀ Dcomp : Rule p, Strong p Dcomp → ∀ C : ℝ, I15OptimalConstant p Ecan Dcomp C →
        ∀ τ, 0 < normLGFLaw p.d (i15S21Template p Ecan Dcomp C τ) →
          T21R5SublevelR2D3 p Ecan Dcomp C

theorem t21r5_sublevelR2Inputs {p : Parameters} (h : T21R5SublevelR2Inputs p) :
    I15S21SublevelInputs p := fun Ecan hCan hE hNE => by
  obtain ⟨hdense, hsub, hdata⟩ := h Ecan hCan hE hNE
  exact ⟨hdense, hsub, fun Dcomp hD C hopt τ hτ =>
    t21r5_sublevelR2 hE hopt hsub (hdata Dcomp hD C hopt τ hτ)⟩

theorem t21r5_sublevelR2D3Inputs {p : Parameters} (hd3 : p.d ≤ 3) (h : T21R5SublevelR2D3Inputs p) :
    I15S21SublevelD3Inputs p := fun Ecan hCan hE hNE => by
  obtain ⟨hdense, hsub, hdata⟩ := h Ecan hCan hE hNE
  exact ⟨hdense, hsub, fun Dcomp hD C hopt τ hτ =>
    t21r5_sublevelR2D3 hd3 hE hopt hsub (hdata Dcomp hD C hopt τ hτ)⟩

/-- **Theorem 1.2's field `strongRigidity` with R5 replaced by `T21R5InputR2`** (all `d`):
`i15_holds_s21_sublevel_xferA` with `I15S21SublevelInputs` from `T21R5SublevelR2Inputs`. -/
theorem t21r5r2_i15_holds_sublevel_xferA (p : Parameters) (xfer : XferS11InputsA p)
    (hin : T21R5SublevelR2Inputs p) : StrongRigidityStatement p :=
  i15_holds_s21_sublevel_xferA p xfer (t21r5_sublevelR2Inputs hin)

/-- The same for `d ≤ 3` (`i15_holds_s21_sublevel_d3_xferA`). -/
theorem t21r5r2_i15_holds_sublevel_d3_xferA (p : Parameters) (hd3 : p.d ≤ 3)
    (xfer : XferS11InputsA p) (hin : T21R5SublevelR2D3Inputs p) : StrongRigidityStatement p :=
  i15_holds_s21_sublevel_d3_xferA p hd3 xfer (t21r5_sublevelR2D3Inputs hd3 hin)

/-- **T21-R5's named hypothesis in the per-template form of `Theorem12OpenInputs6`'s field
`transferCount`**: for every canonical, strong, normalized `Ecan`, strong competitor `Dcomp`,
optimal constant `C` and positive-probability template, there are caps `AH` above any threshold
at which `T21R5InputR2` holds (it does not involve `κc` or `p_*`). -/
def T21R5InputFieldR2 (p : Parameters) : Prop :=
  ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → Normalized Ecan →
    ∀ Dcomp : Rule p, Strong p Dcomp → ∀ C : ℝ, I15OptimalConstant p Ecan Dcomp C →
      ∀ τ, 0 < normLGFLaw p.d (i15S21Template p Ecan Dcomp C τ) →
        ∀ AH₀ : ℝ, ∃ AH : ℝ, AH₀ ≤ AH ∧ 0 < AH ∧ T21R5InputR2 p Ecan Dcomp C AH

/-- **R5 as `Theorem12OpenInputs6.transferCount`**: `T21R5InputFieldR2` gives
`Asm6TransferCountField` (with `pStar := pS₀`), by `t21r5_transferCountDataR2`. -/
theorem t21r5r2_asm6TransferCountField (p : Parameters) (h : T21R5InputFieldR2 p) :
    Asm6TransferCountField p := by
  intro Ecan hCan hE hN Dcomp hD C hopt τ hτ κc AH₀ pS₀ hκc hpS₀
  obtain ⟨AH, hAH₀, hAH, hin⟩ := h Ecan hCan hE hN Dcomp hD C hopt τ hτ AH₀
  exact ⟨AH, pS₀, hAH₀, hpS₀, le_rfl, fun hcan =>
    t21r5_transferCountDataR2 p Ecan Dcomp hE hopt.1 hAH hpS₀ hκc.le hopt.2.1 hcan hin⟩

end Interfaces


end PositiveQMetric

#print axioms PositiveQMetric.t21r5r2_attachment_of_access
#print axioms PositiveQMetric.t21r5r2_geoAttachment_of_goodContact
#print axioms PositiveQMetric.t21r5r2_menu_data_of_cappedWitness
#print axioms PositiveQMetric.t21r5r2_denseAt_of_dense
#print axioms PositiveQMetric.t21r5r2_env_shell_dense
#print axioms PositiveQMetric.t21r5r2_visited_event_shell
#print axioms PositiveQMetric.t21r5r2_transfer_fields_shell
#print axioms PositiveQMetric.t21r5r2_transferCountData_assembled
#print axioms PositiveQMetric.t21r5_transferCountDataR2
#print axioms PositiveQMetric.t21r5r2_geodesicContact_partners
#print axioms PositiveQMetric.t21r5r2_nonsingular_of_partners
#print axioms PositiveQMetric.t21r5r2_geodesicContact_nonsingular
#print axioms PositiveQMetric.t21r5r2_nonsingular_of_comp
#print axioms PositiveQMetric.t21r5r2_geoContact_nonsingular
#print axioms PositiveQMetric.t21r5r2_geodesicContact_closure_nonsingular
#print axioms PositiveQMetric.t21r5r2_singular_not_geoContact
#print axioms PositiveQMetric.t21r5r2_cubicalRadius_self
#print axioms PositiveQMetric.t21r5r2_escape_le_visitSpan
#print axioms PositiveQMetric.t21r5r2_no_barrier_of_visitSpan
#print axioms PositiveQMetric.t21r5r2_working_consistent
#print axioms PositiveQMetric.t21r5r2_gridGoodLevels_univ
#print axioms PositiveQMetric.t21r5r2_upperEnv_small_of_all
#print axioms PositiveQMetric.t21r5r2_of_inputR
#print axioms PositiveQMetric.Interfaces.t21r5_sublevelR2
#print axioms PositiveQMetric.Interfaces.t21r5_sublevelR2D3
#print axioms PositiveQMetric.Interfaces.t21r5_sublevelR2Inputs
#print axioms PositiveQMetric.Interfaces.t21r5_sublevelR2D3Inputs
#print axioms PositiveQMetric.Interfaces.t21r5r2_i15_holds_sublevel_xferA
#print axioms PositiveQMetric.Interfaces.t21r5r2_i15_holds_sublevel_d3_xferA
#print axioms PositiveQMetric.Interfaces.t21r5r2_asm6TransferCountField
