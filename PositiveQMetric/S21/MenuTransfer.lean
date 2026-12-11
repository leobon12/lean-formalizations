import PositiveQMetric.S21.EndpointProblems
import PositiveQMetric.S21.UniformWitness
import PositiveQMetric.S18.NormalizedExit
import PositiveQMetric.S18.SiteParent
import PositiveQMetric.S18.CappedToBuffered
import PositiveQMetric.S18.ContactMenus

/-!
# SV-21.6: from a near-maximal capped witness to a menu endpoint problem

Lemma 13.45 / (13.38), paper p. 96 (blueprint SV-21.6, "On `G_δ`, every
sufficiently near-maximal capped witness supplies a pair `q_i ∈ Q_i(δ)` such that
its compact endpoint sets `K_i(h) = {x ∈ V_i : E_h(x,q_i;U_i) ≤ ηS_h}` satisfy
(13.38)"). This file proves that sentence deterministically, on any realization
with the defining properties of the common event `G_δ`:

* the comparison `E ≤ C D`;
* crossing lower bounds `a₀S` for two separated radial bands inside the middle
  shell, and the collar separation `ℓ₀S` (Lemma 13.2's crossing quantiles);
* the attachment of every *good* contact (SV-21.2 with `α = C/2`) of a unit-speed
  constrained competitor geodesic in a collar `V_i` to some menu point `q_i ∈ Q_i`
  at `E(·,·;U_i)` cost `≤ ηS` (SV-21.3's attachments and the menus after 13.29).

Main results:
* `s21_band_crossing`: a continuous radius passing from `≤ c₁` to `≥ c₂` has a
  crossing interval with endpoints on the two levels and values in `[c₁,c₂]`;
* `s21_menu_data_of_cappedWitness`: the middle piece of the capped witness is a
  unit-speed constrained geodesic with defect `Δ = (C-u)L₀ ≤ (C-u)A_H S`; two good
  contacts lie in the bands (bad measure `≤ 10Δ/C < a₀S`), are attached to menu
  points, and (13.38) holds with `ℓ₀S ≤ L ≤ A_H S`;
* `s21_menu_threshold`: a threshold `u ∈ [C/2, C)` meeting both reserves;
* `s21_capped_menu_transfer`: event level, `{capped witness at u} ⊆ bad ∪ menu event`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

/-- **Band crossing** for a continuous function on an interval. -/
theorem s21_band_crossing {f : ℝ → ℝ} {a b c₁ c₂ : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (ha : f a ≤ c₁) (hc : c₁ < c₂) (hb : c₂ ≤ f b) :
    ∃ τ₁ τ₂ : ℝ, a ≤ τ₁ ∧ τ₁ < τ₂ ∧ τ₂ ≤ b ∧ f τ₁ = c₁ ∧ f τ₂ = c₂ ∧
      ∀ t ∈ Icc τ₁ τ₂, c₁ ≤ f t ∧ f t ≤ c₂ := by
  set S₂ := Icc a b ∩ f ⁻¹' Ici c₂ with hS₂
  have hS₂c : IsClosed S₂ := hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hbS₂ : b ∈ S₂ := ⟨⟨hab, le_rfl⟩, hb⟩
  have hS₂bdd : BddBelow S₂ := ⟨a, fun t ht => ht.1.1⟩
  set τ₂ := sInf S₂ with hτ₂
  have hτ₂mem : τ₂ ∈ S₂ := hS₂c.csInf_mem ⟨b, hbS₂⟩ hS₂bdd
  have haτ₂ : a ≤ τ₂ := hτ₂mem.1.1
  have hτ₂b : τ₂ ≤ b := hτ₂mem.1.2
  have hbelow : ∀ t ∈ Icc a b, t < τ₂ → f t < c₂ := by
    intro t ht htlt
    by_contra hge
    push_neg at hge
    exact absurd (csInf_le hS₂bdd ⟨ht, hge⟩) (not_le.mpr htlt)
  have hfτ₂ : f τ₂ = c₂ := by
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc haτ₂
      (hf.mono (Icc_subset_Icc le_rfl hτ₂b)) ⟨ha.trans hc.le, hτ₂mem.2⟩
    have htS : t ∈ S₂ := ⟨⟨ht.1, ht.2.trans hτ₂b⟩, by
      show c₂ ≤ f t
      rw [hft]⟩
    have htτ : t = τ₂ := le_antisymm ht.2 (csInf_le hS₂bdd htS)
    rw [← htτ, hft]
  set S₁ := Icc a τ₂ ∩ f ⁻¹' Iic c₁ with hS₁
  have hS₁c : IsClosed S₁ :=
    (hf.mono (Icc_subset_Icc le_rfl hτ₂b)).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_Iic
  have haS₁ : a ∈ S₁ := ⟨⟨le_rfl, haτ₂⟩, ha⟩
  have hS₁bdd : BddAbove S₁ := ⟨τ₂, fun t ht => ht.1.2⟩
  set τ₁ := sSup S₁ with hτ₁
  have hτ₁mem : τ₁ ∈ S₁ := hS₁c.csSup_mem ⟨a, haS₁⟩ hS₁bdd
  have haτ₁ : a ≤ τ₁ := hτ₁mem.1.1
  have hτ₁τ₂ : τ₁ ≤ τ₂ := hτ₁mem.1.2
  have hfτ₁ : f τ₁ = c₁ := by
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hτ₁τ₂
      (hf.mono (Icc_subset_Icc haτ₁ hτ₂b)) ⟨hτ₁mem.2, hc.le.trans hfτ₂.ge⟩
    have htS : t ∈ S₁ := ⟨⟨haτ₁.trans ht.1, ht.2⟩, by
      show f t ≤ c₁
      rw [hft]⟩
    have htτ : t = τ₁ := le_antisymm (le_csSup hS₁bdd htS) ht.1
    rw [← htτ, hft]
  have habove : ∀ t ∈ Icc a τ₂, τ₁ < t → c₁ < f t := by
    intro t ht htlt
    by_contra hle
    push_neg at hle
    exact absurd (le_csSup hS₁bdd ⟨ht, hle⟩) (not_le.mpr htlt)
  have hlt : τ₁ < τ₂ := lt_of_le_of_ne hτ₁τ₂ fun h => by
    rw [h, hfτ₂] at hfτ₁
    exact hc.ne' hfτ₁
  refine ⟨τ₁, τ₂, haτ₁, hlt, hτ₂b, hfτ₁, hfτ₂, fun t ht => ⟨?_, ?_⟩⟩
  · rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h, hfτ₁]
    · exact (habove t ⟨haτ₁.trans ht.1, ht.2⟩ h).le
  · rcases eq_or_lt_of_le ht.2 with h | h
    · rw [h, hfτ₂]
    · exact (hbelow t ⟨haτ₁.trans ht.1, ht.2.trans hτ₂b⟩ h).le

/-- The attachment property of the common event (SV-21.3 attachments and the
menus after 13.29): every good contact (SV-21.2, `α = C/2`) in the collar `V` of a
unit-speed constrained competitor geodesic is attached to some menu point of `M`
at `E(·,·;U)` cost at most `r`. -/
def S21GoodContactAttachment {d : ℕ} (A B : ExtMetric (Space d)) (K V U M : Set (Space d))
    (C r : ℝ) : Prop :=
  ∀ (L : ℝ) (Q : ℝ → K), ConstrainedGeodesic A K Q 0 L →
    HasUnitSpeedOn (A.pt ∘ fun t => (Q t : Space d)) (Icc 0 L) →
    ∀ t ∈ Icc 0 L, S21GoodTime B K Q L C (C / 2) t → (Q t : Space d) ∈ V →
      ∃ q ∈ M, (Q t : Space d) ∈ s21EndpointSet B V U q r

/-- The SV-21.6 menu endpoint data for one realization: a menu pair whose
endpoint sets satisfy `ℓ₀S ≤ L ≤ A_H S` and (13.38), `L = D[K](K₁,K₂)`. -/
def S21MenuEndpointData {d : ℕ} (A B : ExtMetric (Space d)) (K : Set (Space d))
    (V₁ V₂ U₁ U₂ M₁ M₂ : Set (Space d)) (C s η δ ℓ₀ AH : ℝ) : Prop :=
  ∃ q₁ ∈ M₁, ∃ q₂ ∈ M₂,
    ENNReal.ofReal (ℓ₀ * s) ≤ s21SetDist A K (s21EndpointSet B V₁ U₁ q₁ (η * s))
        (s21EndpointSet B V₂ U₂ q₂ (η * s)) ∧
      s21SetDist A K (s21EndpointSet B V₁ U₁ q₁ (η * s))
        (s21EndpointSet B V₂ U₂ q₂ (η * s)) ≤ ENNReal.ofReal (AH * s) ∧
      ENNReal.ofReal (C * (s21SetDist A K (s21EndpointSet B V₁ U₁ q₁ (η * s))
          (s21EndpointSet B V₂ U₂ q₂ (η * s))).toReal - δ * s) ≤
        s21SetDist B K (s21EndpointSet B V₁ U₁ q₁ (η * s)) (s21EndpointSet B V₂ U₂ q₂ (η * s))

/-- **SV-21.6, deterministic transfer.** -/
theorem s21_menu_data_of_cappedWitness {d : ℕ} (A B : ExtMetric (Space d))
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
      internalEDist (A.pt '' cappedConstraint 0 R) (A.pt x) (A.pt y))
    (hatt₁ : S21GoodContactAttachment A B (cappedConstraint 0 R) V₁ U₁ M₁ C (η * s))
    (hatt₂ : S21GoodContactAttachment A B (cappedConstraint 0 R) V₂ U₂ M₂ C (η * s))
    (hW : CappedWitness A B 0 R u s AH) :
    S21MenuEndpointData A B (cappedConstraint 0 R) V₁ V₂ U₁ U₂ M₁ M₂ C s η δ ℓ₀ AH := by
  set K := cappedConstraint (0 : Space d) R with hK
  obtain ⟨a, b, P, u', v', hab, hgeo, hunit, hcont, hlenb, -, -, hau, huv, hvb, hPu, hPv,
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
    push_neg at hneg
    have : AH * s < 0 := mul_neg_of_neg_of_pos hneg hs
    linarith
  have ha₀s : 0 < a₀ * s := by
    have h1 : 0 ≤ (C - u) * AH * 10 := by positivity
    have ha₀ : 0 < a₀ := by
      by_contra hle
      push_neg at hle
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
  obtain ⟨q₁, hq₁, hx₁⟩ := hatt₁ L₀ Q hQgeo hQunit t₁ ⟨ht₁0, ht₁₂.le.trans ht₂L⟩ hg₁ hx₁V
  obtain ⟨q₂, hq₂, hx₂⟩ := hatt₂ L₀ Q hQgeo hQunit t₂ ⟨ht₁0.trans ht₁₂.le, ht₂L⟩ hg₂ hx₂V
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

/-- A threshold meeting both reserves of SV-21.6. -/
theorem s21_menu_threshold {C AH a₀ η δ : ℝ} (hC : 0 < C) (hAH : 0 < AH) (ha₀ : 0 < a₀)
    (hηδ : 4 * η < δ) :
    ∃ u : ℝ, C / 2 ≤ u ∧ u < C ∧ (C - u) * AH * 10 < C * a₀ ∧ (C - u) * AH + 4 * η ≤ δ := by
  set θ := min (C / 2) (min (C * a₀ / (20 * AH)) ((δ - 4 * η) / AH)) with hθ
  have hθpos : 0 < θ := lt_min (by positivity) (lt_min (by positivity)
    (div_pos (by linarith) hAH))
  have h1 : θ ≤ C / 2 := min_le_left _ _
  have h2 : θ ≤ C * a₀ / (20 * AH) := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : θ ≤ (δ - 4 * η) / AH := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨C - θ, by linarith, by linarith, ?_, ?_⟩
  · have : θ * AH ≤ C * a₀ / 20 := by
      rw [le_div_iff₀ (by positivity)] at h2; linarith
    nlinarith [mul_pos hC ha₀]
  · have : θ * AH ≤ δ - 4 * η := by
      rw [le_div_iff₀ hAH] at h3; exact h3
    nlinarith

/-- **SV-21.6, event level**: outside a failure set `bad` whose complement has the
defining properties of the common event, the capped-witness event at a threshold
`u` meeting both reserves lies in the menu endpoint event. -/
theorem s21_capped_menu_transfer {d : ℕ} {Ω : Type*} (D E : Ω → ExtMetric (Space d))
    (s : Ω → ℝ) {R C u AH a₀ ℓ₀ η δ β₁ β₁' β₂ β₂' : ℝ}
    (hR : 0 < R) (hC : 0 < C) (huC : u ≤ C)
    (hβ₁ : 1 ≤ β₁) (hβ₁' : β₁ < β₁') (hβ₁₂ : β₁' < β₂) (hβ₂ : β₂ < β₂') (hβ₂' : β₂' ≤ 2)
    (hη : 0 ≤ η) (hbad : (C - u) * AH * 10 < C * a₀) (hδ : (C - u) * AH + 4 * η ≤ δ)
    {V₁ V₂ U₁ U₂ M₁ M₂ : Set (Space d)}
    (hV₁ : ∀ x : Space d, β₁ * R ≤ cubicalRadius (x - 0) → cubicalRadius (x - 0) ≤ β₁' * R →
      x ∈ V₁)
    (hV₂ : ∀ x : Space d, β₂ * R ≤ cubicalRadius (x - 0) → cubicalRadius (x - 0) ≤ β₂' * R →
      x ∈ V₂)
    (hU₁ : U₁ ⊆ cappedConstraint 0 R) (hU₂ : U₂ ⊆ cappedConstraint 0 R)
    (bad : Set Ω)
    (hgood : ∀ ω, ω ∉ bad → 0 < s ω ∧
      (∀ x y, E ω (x, y) ≤ ENNReal.ofReal C * D ω (x, y)) ∧
      (∀ x y : cappedConstraint (0 : Space d) R,
        cubicalRadius ((x : Space d) - 0) = β₁ * R → cubicalRadius ((y : Space d) - 0) = β₁' * R →
          ENNReal.ofReal (a₀ * s ω) ≤ (D ω).internal (cappedConstraint 0 R) (x, y)) ∧
      (∀ x y : cappedConstraint (0 : Space d) R,
        cubicalRadius ((x : Space d) - 0) = β₂ * R → cubicalRadius ((y : Space d) - 0) = β₂' * R →
          ENNReal.ofReal (a₀ * s ω) ≤ (D ω).internal (cappedConstraint 0 R) (x, y)) ∧
      (∀ x ∈ V₁, ∀ y ∈ V₂, ENNReal.ofReal (ℓ₀ * s ω) ≤
        internalEDist ((D ω).pt '' cappedConstraint 0 R) ((D ω).pt x) ((D ω).pt y)) ∧
      S21GoodContactAttachment (D ω) (E ω) (cappedConstraint 0 R) V₁ U₁ M₁ C (η * s ω) ∧
      S21GoodContactAttachment (D ω) (E ω) (cappedConstraint 0 R) V₂ U₂ M₂ C (η * s ω)) :
    {ω | CappedWitness (D ω) (E ω) 0 R u (s ω) AH} ⊆ bad ∪
      {ω | S21MenuEndpointData (D ω) (E ω) (cappedConstraint 0 R) V₁ V₂ U₁ U₂ M₁ M₂ C (s ω)
        η δ ℓ₀ AH} := by
  intro ω hω
  by_cases hb : ω ∈ bad
  · exact Or.inl hb
  · obtain ⟨hs, hcomp, hc₁, hc₂, hsep, ha₁, ha₂⟩ := hgood ω hb
    exact Or.inr (s21_menu_data_of_cappedWitness (D ω) (E ω) hR hC hs huC hβ₁ hβ₁' hβ₁₂ hβ₂
      hβ₂' hη hbad hδ hV₁ hV₂ hU₁ hU₂ hcomp hc₁ hc₂ hsep ha₁ ha₂ hω)

/-- `E ≥ m` and `E ≤ C D` give `D ≥ m / C`. -/
theorem s21_lower_of_comparison {X : Type*} {E D : ExtMetric X} {C m : ℝ} (hC : 0 < C)
    {x y : X} (hE : ENNReal.ofReal m ≤ E (x, y))
    (hcomp : E (x, y) ≤ ENNReal.ofReal C * D (x, y)) :
    ENNReal.ofReal (m / C) ≤ D (x, y) := by
  have hC0 : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.mpr hC).ne'
  have hCt : ENNReal.ofReal C ≠ ⊤ := ENNReal.ofReal_ne_top
  rcases le_or_gt m 0 with hm | hm
  · rw [ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg hm hC.le)]
    exact bot_le
  · have h1 : ENNReal.ofReal C * ENNReal.ofReal (m / C) = ENNReal.ofReal m := by
      rw [← ENNReal.ofReal_mul hC.le, mul_div_cancel₀ m hC.ne']
    have h2 : ENNReal.ofReal C * ENNReal.ofReal (m / C) ≤ ENNReal.ofReal C * D (x, y) := by
      rw [h1]; exact hE.trans hcomp
    exact (ENNReal.mul_le_mul_iff_right hC0 hCt).mp h2

/-- The crossing part of SV-21.6's common event `G_δ` for one realization:
the comparison, the two band crossings and the collar separation. -/
def S21MenuCrossingEvent {d : ℕ} (A B : ExtMetric (Space d)) (R C s a₀ ℓ₀ β₁ β₁' β₂ β₂' : ℝ)
    (V₁ V₂ : Set (Space d)) : Prop :=
  (∀ x y, B (x, y) ≤ ENNReal.ofReal C * A (x, y)) ∧
  (∀ x y : cappedConstraint (0 : Space d) R,
    cubicalRadius ((x : Space d) - 0) = β₁ * R → cubicalRadius ((y : Space d) - 0) = β₁' * R →
      ENNReal.ofReal (a₀ * s) ≤ A.internal (cappedConstraint 0 R) (x, y)) ∧
  (∀ x y : cappedConstraint (0 : Space d) R,
    cubicalRadius ((x : Space d) - 0) = β₂ * R → cubicalRadius ((y : Space d) - 0) = β₂' * R →
      ENNReal.ofReal (a₀ * s) ≤ A.internal (cappedConstraint 0 R) (x, y)) ∧
  (∀ x ∈ V₁, ∀ y ∈ V₂, ENNReal.ofReal (ℓ₀ * s) ≤
    internalEDist (A.pt '' cappedConstraint 0 R) (A.pt x) (A.pt y))

/-- **SV-21.6, the crossing part of the common event**, from Lemma 13.2's
canonical shell-crossing quantiles (S18's `S18ShellCrossingQuantileInput`, applied
to the canonical metric) and the comparison `E ≤ C D`: outside probability `3q`
the competitor crosses both bands in time `≥ a₀S` and the collars are
`ℓ₀S`-separated. -/
theorem s21_menu_crossing_prob {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (D E : Ω → ExtMetric (Space d)) (s : Ω → ℝ) (hs : ∀ ω, 0 ≤ s ω)
    {R C β₁ β₁' β₂ β₂' γ₁ γ₂ : ℝ}
    (hR : 0 < R) (hC : 0 < C) (hβ₁ : 0 < β₁) (hβ₁' : β₁ < β₁') (hβ₂ : 0 < β₂)
    (hβ₂' : β₂ < β₂') (hγ₁ : 0 < γ₁) (hγ : γ₁ < γ₂)
    {V₁ V₂ : Set (Space d)} (hV₁ : ∀ x ∈ V₁, cubicalRadius (x - 0) ≤ γ₁ * R)
    (hV₂ : ∀ x ∈ V₂, γ₂ * R ≤ cubicalRadius (x - 0))
    (hshell : S18ShellCrossingQuantileInput P E s)
    (hcomp : ∀ᵐ ω ∂P, ∀ x y, E ω (x, y) ≤ ENNReal.ofReal C * D ω (x, y))
    {q : ℝ} (hq : 0 < q) :
    ∃ a₀ ℓ₀ : ℝ, 0 < a₀ ∧ 0 < ℓ₀ ∧
      P {ω | ¬ S21MenuCrossingEvent (D ω) (E ω) R C (s ω) a₀ ℓ₀ β₁ β₁' β₂ β₂' V₁ V₂} ≤
        ENNReal.ofReal (3 * q) := by
  obtain ⟨b₁, hb₁, h₁⟩ := hshell q hq (β₁ * R) (β₁' * R) (by positivity)
    (mul_lt_mul_of_pos_right hβ₁' hR)
  obtain ⟨b₂, hb₂, h₂⟩ := hshell q hq (β₂ * R) (β₂' * R) (by positivity)
    (mul_lt_mul_of_pos_right hβ₂' hR)
  obtain ⟨b₃, hb₃, h₃⟩ := hshell q hq (γ₁ * R) (γ₂ * R) (by positivity)
    (mul_lt_mul_of_pos_right hγ hR)
  refine ⟨min b₁ b₂ / C, b₃ / C, by positivity, by positivity, ?_⟩
  set N := {ω | ¬ ∀ x y, E ω (x, y) ≤ ENNReal.ofReal C * D ω (x, y)} with hNdef
  have hN : P N = 0 := by rw [ae_iff] at hcomp; exact hcomp
  set F₁ := {ω | ∃ x y : Space d, cubicalRadius (x - 0) ≤ β₁ * R ∧
    β₁' * R ≤ cubicalRadius (y - 0) ∧ E ω (x, y) < ENNReal.ofReal (b₁ * s ω)} with hF₁
  set F₂ := {ω | ∃ x y : Space d, cubicalRadius (x - 0) ≤ β₂ * R ∧
    β₂' * R ≤ cubicalRadius (y - 0) ∧ E ω (x, y) < ENNReal.ofReal (b₂ * s ω)} with hF₂
  set F₃ := {ω | ∃ x y : Space d, cubicalRadius (x - 0) ≤ γ₁ * R ∧
    γ₂ * R ≤ cubicalRadius (y - 0) ∧ E ω (x, y) < ENNReal.ofReal (b₃ * s ω)} with hF₃
  have hlow (ω : Ω) (b : ℝ) (x y : Space d) (hnot : ¬ E ω (x, y) < ENNReal.ofReal (b * s ω))
      (hc : E ω (x, y) ≤ ENNReal.ofReal C * D ω (x, y)) :
      ENNReal.ofReal (b * s ω / C) ≤ D ω (x, y) :=
    s21_lower_of_comparison hC (not_lt.mp hnot) hc
  have hsub : {ω | ¬ S21MenuCrossingEvent (D ω) (E ω) R C (s ω) (min b₁ b₂ / C) (b₃ / C)
      β₁ β₁' β₂ β₂' V₁ V₂} ⊆ N ∪ F₁ ∪ F₂ ∪ F₃ := by
    intro ω hω
    by_contra hnot
    simp only [mem_union, not_or] at hnot
    obtain ⟨⟨⟨hNω, hF₁ω⟩, hF₂ω⟩, hF₃ω⟩ := hnot
    have hc : ∀ x y, E ω (x, y) ≤ ENNReal.ofReal C * D ω (x, y) := by
      by_contra h; exact hNω h
    apply hω
    refine ⟨hc, ?_, ?_, ?_⟩
    · intro x y hx hy
      have hE : ¬ E ω ((x : Space d), (y : Space d)) < ENNReal.ofReal (b₁ * s ω) :=
        fun hlt => hF₁ω ⟨x, y, hx.le, hy.ge, hlt⟩
      calc ENNReal.ofReal (min b₁ b₂ / C * s ω) ≤ ENNReal.ofReal (b₁ * s ω / C) := by
            apply ENNReal.ofReal_le_ofReal
            rw [div_mul_eq_mul_div]
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (min_le_left _ _) (hs ω)) hC.le
        _ ≤ D ω ((x : Space d), (y : Space d)) := hlow ω b₁ x y hE (hc x y)
        _ ≤ (D ω).internal (cappedConstraint 0 R) (x, y) := (D ω).le_internal _ (x, y)
    · intro x y hx hy
      have hE : ¬ E ω ((x : Space d), (y : Space d)) < ENNReal.ofReal (b₂ * s ω) :=
        fun hlt => hF₂ω ⟨x, y, hx.le, hy.ge, hlt⟩
      calc ENNReal.ofReal (min b₁ b₂ / C * s ω) ≤ ENNReal.ofReal (b₂ * s ω / C) := by
            apply ENNReal.ofReal_le_ofReal
            rw [div_mul_eq_mul_div]
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (min_le_right _ _) (hs ω)) hC.le
        _ ≤ D ω ((x : Space d), (y : Space d)) := hlow ω b₂ x y hE (hc x y)
        _ ≤ (D ω).internal (cappedConstraint 0 R) (x, y) := (D ω).le_internal _ (x, y)
    · intro x hx y hy
      have hE : ¬ E ω (x, y) < ENNReal.ofReal (b₃ * s ω) :=
        fun hlt => hF₃ω ⟨x, y, hV₁ x hx, hV₂ y hy, hlt⟩
      calc ENNReal.ofReal (b₃ / C * s ω) = ENNReal.ofReal (b₃ * s ω / C) := by
            rw [div_mul_eq_mul_div]
        _ ≤ D ω (x, y) := hlow ω b₃ x y hE (hc x y)
        _ ≤ internalEDist ((D ω).pt '' cappedConstraint 0 R) ((D ω).pt x) ((D ω).pt y) :=
            edist_le_internalEDist ((D ω).pt '' cappedConstraint 0 R) ((D ω).pt x) ((D ω).pt y)
  calc P {ω | ¬ S21MenuCrossingEvent (D ω) (E ω) R C (s ω) (min b₁ b₂ / C) (b₃ / C)
        β₁ β₁' β₂ β₂' V₁ V₂} ≤ P (N ∪ F₁ ∪ F₂ ∪ F₃) := measure_mono hsub
    _ ≤ P N + P F₁ + P F₂ + P F₃ := by
        refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
        refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
        exact measure_union_le _ _
    _ ≤ 0 + ENNReal.ofReal q + ENNReal.ofReal q + ENNReal.ofReal q := by
        rw [hN]
        exact add_le_add (add_le_add (add_le_add le_rfl (h₁ 0)) (h₂ 0)) (h₃ 0)
    _ = ENNReal.ofReal (3 * q) := by
        rw [zero_add, ← ENNReal.ofReal_add hq.le hq.le, ← ENNReal.ofReal_add (by positivity) hq.le]
        congr 1; ring

/-- **SV-21.6 with the crossing part of the common event discharged**: for every
tolerance `q`, there are a threshold `u ∈ [C/2, C)`, a separation `ℓ₀ > 0` and a
failure set of probability at most `3q` plus the attachment failure, outside
which every capped witness at `u` yields menu endpoint data with (13.38). The
remaining input is the attachment property (SV-21.3 attachments and the menus
after 13.29) outside `badAtt`. -/
theorem s21_capped_menu_transfer_prob {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (D E : Ω → ExtMetric (Space d)) (s : Ω → ℝ) (hs : ∀ ω, 0 < s ω)
    {R C AH η δ β₁ β₁' β₂ β₂' γ₁ γ₂ : ℝ}
    (hR : 0 < R) (hC : 0 < C) (hAH : 0 < AH) (hη : 0 ≤ η) (hηδ : 4 * η < δ)
    (hβ₁ : 1 ≤ β₁) (hβ₁' : β₁ < β₁') (hβ₁₂ : β₁' < β₂) (hβ₂ : β₂ < β₂') (hβ₂' : β₂' ≤ 2)
    (hγ₁ : 0 < γ₁) (hγ : γ₁ < γ₂)
    {V₁ V₂ U₁ U₂ M₁ M₂ : Set (Space d)}
    (hV₁ : ∀ x : Space d, β₁ * R ≤ cubicalRadius (x - 0) → cubicalRadius (x - 0) ≤ β₁' * R →
      x ∈ V₁)
    (hV₂ : ∀ x : Space d, β₂ * R ≤ cubicalRadius (x - 0) → cubicalRadius (x - 0) ≤ β₂' * R →
      x ∈ V₂)
    (hV₁γ : ∀ x ∈ V₁, cubicalRadius (x - 0) ≤ γ₁ * R)
    (hV₂γ : ∀ x ∈ V₂, γ₂ * R ≤ cubicalRadius (x - 0))
    (hU₁ : U₁ ⊆ cappedConstraint 0 R) (hU₂ : U₂ ⊆ cappedConstraint 0 R)
    (hshell : S18ShellCrossingQuantileInput P E s)
    (hcomp : ∀ᵐ ω ∂P, ∀ x y, E ω (x, y) ≤ ENNReal.ofReal C * D ω (x, y))
    (badAtt : Set Ω)
    (hatt : ∀ ω, ω ∉ badAtt →
      S21GoodContactAttachment (D ω) (E ω) (cappedConstraint 0 R) V₁ U₁ M₁ C (η * s ω) ∧
      S21GoodContactAttachment (D ω) (E ω) (cappedConstraint 0 R) V₂ U₂ M₂ C (η * s ω))
    {q : ℝ} (hq : 0 < q) :
    ∃ (u ℓ₀ : ℝ) (bad : Set Ω), C / 2 ≤ u ∧ u < C ∧ 0 < ℓ₀ ∧
      P bad ≤ ENNReal.ofReal (3 * q) + P badAtt ∧
      {ω | CappedWitness (D ω) (E ω) 0 R u (s ω) AH} ⊆ bad ∪
        {ω | S21MenuEndpointData (D ω) (E ω) (cappedConstraint 0 R) V₁ V₂ U₁ U₂ M₁ M₂ C (s ω)
          η δ ℓ₀ AH} := by
  have hβ₁0 : 0 < β₁ := by linarith
  have hβ₂0 : 0 < β₂ := by linarith
  obtain ⟨a₀, ℓ₀, ha₀, hℓ₀, hprob⟩ := s21_menu_crossing_prob P D E s (fun ω => (hs ω).le) hR hC
    hβ₁0 hβ₁' hβ₂0 hβ₂ hγ₁ hγ hV₁γ hV₂γ hshell hcomp hq
  obtain ⟨u, hu1, hu2, hbad, hδ⟩ := s21_menu_threshold hC hAH ha₀ hηδ
  set Bc := {ω | ¬ S21MenuCrossingEvent (D ω) (E ω) R C (s ω) a₀ ℓ₀ β₁ β₁' β₂ β₂' V₁ V₂}
  refine ⟨u, ℓ₀, Bc ∪ badAtt, hu1, hu2, hℓ₀, (measure_union_le _ _).trans
    (add_le_add hprob le_rfl), ?_⟩
  have htr := s21_capped_menu_transfer D E s (u := u) (AH := AH) (a₀ := a₀) (ℓ₀ := ℓ₀)
    (η := η) (δ := δ) hR hC hu2.le hβ₁ hβ₁' hβ₁₂ hβ₂ hβ₂' hη hbad hδ hV₁ hV₂ hU₁ hU₂
    (Bc ∪ badAtt) (fun ω hω => by
      simp only [mem_union, not_or] at hω
      obtain ⟨hcω, hattω⟩ := hω
      have hcr : S21MenuCrossingEvent (D ω) (E ω) R C (s ω) a₀ ℓ₀ β₁ β₁' β₂ β₂' V₁ V₂ := by
        by_contra h; exact hcω h
      obtain ⟨h1, h2, h3, h4⟩ := hcr
      obtain ⟨h5, h6⟩ := hatt ω hattω
      exact ⟨hs ω, h1, h2, h3, h4, h5, h6⟩)
  exact htr

/-- A good contact in the collar `V`: the time-`t` point of a unit-speed
constrained competitor geodesic in `K`, `t` good in SV-21.2 with `α = C/2`. -/
def S21GoodContact {d : ℕ} (A B : ExtMetric (Space d)) (K V : Set (Space d)) (C : ℝ)
    (x : Space d) : Prop :=
  x ∈ V ∧ ∃ (L : ℝ) (Q : ℝ → K), ConstrainedGeodesic A K Q 0 L ∧
    HasUnitSpeedOn (A.pt ∘ fun t => (Q t : Space d)) (Icc 0 L) ∧
    ∃ t ∈ Icc 0 L, S21GoodTime B K Q L C (C / 2) t ∧ (Q t : Space d) = x

/-- Rational accesses of all good contacts give the attachment property. -/
theorem s21_attachment_of_access {d : ℕ} (A B : ExtMetric (Space d)) (K V U : Set (Space d))
    (C r : ℝ) (W : Finset (Fin d → ℚ))
    (h : ∀ x, S21GoodContact A B K V C x → ∃ v ∈ W, RationalAccess B U x v r) :
    S21GoodContactAttachment A B K V U (HigherDimLFPP.ratPt '' (W : Set (Fin d → ℚ))) C r := by
  intro L Q hgeo hunit t ht hgood hxV
  obtain ⟨v, hv, hx, hvU, hacc⟩ := h (Q t) ⟨hxV, L, Q, hgeo, hunit, t, ht, hgood, rfl⟩
  exact ⟨HigherDimLFPP.ratPt v, ⟨v, hv, rfl⟩, hxV, hacc⟩

/-- **Lemma 13.45's common event (SV-21.6)**, from S18's named inputs: for every
tolerance `ρ`, polynomial deterministic rational menus `W_i` (`#W_i ≤ C (δ/16)^{-K}`,
S18's SV-18.3 construction `exists_polynomial_contact_menus`), a threshold
`u ∈ [C/2, C)` and a failure set of probability `≤ ρ` outside which every capped
witness at `u` gives a menu pair whose endpoint sets (attachment cost `(δ/16)S`)
satisfy `ℓ₀S ≤ L ≤ A_H S` and (13.38) at accuracy `δS`. Inputs: Lemma 13.2's
canonical shell-crossing quantiles (`S18ShellCrossingQuantileInput`) and the core
attachment input (`S18LocalCoreAttachmentInput`: Prop. 11.2 / Lemma 12.9, the
occupation bound, Prop. 3.3) for the canonical metric and the competitor's good
contacts — whose occupation clause is SV-21.3's good-time occupation. -/
theorem s21_menu_transfer_of_inputs {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D E : Ω → ExtMetric (Space d)) (s : Ω → ℝ) (hs : ∀ ω, 0 < s ω)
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
    (hU₁ : U₁ ⊆ cappedConstraint 0 R) (hU₂ : U₂ ⊆ cappedConstraint 0 R)
    (hshell : S18ShellCrossingQuantileInput P E s)
    (hcomp : ∀ᵐ ω ∂P, ∀ x y, E ω (x, y) ≤ ENNReal.ofReal C * D ω (x, y))
    (hatt₁ : S18LocalCoreAttachmentInput P E U₁ s
      (fun ω x => S21GoodContact (D ω) (E ω) (cappedConstraint 0 R) V₁ C x))
    (hatt₂ : S18LocalCoreAttachmentInput P E U₂ s
      (fun ω x => S21GoodContact (D ω) (E ω) (cappedConstraint 0 R) V₂ C x))
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ K₁ Cm₁ K₂ Cm₂ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Ioo 0 δ₀, ∃ W₁ W₂ : Finset (Fin d → ℚ),
      (W₁.card : ℝ) ≤ Cm₁ * (δ / 16) ^ (-K₁) ∧ (W₂.card : ℝ) ≤ Cm₂ * (δ / 16) ^ (-K₂) ∧
      ∃ (u ℓ₀ : ℝ) (bad : Set Ω), C / 2 ≤ u ∧ u < C ∧ 0 < ℓ₀ ∧ P bad ≤ ENNReal.ofReal ρ ∧
        {ω | CappedWitness (D ω) (E ω) 0 R u (s ω) AH} ⊆ bad ∪
          {ω | S21MenuEndpointData (D ω) (E ω) (cappedConstraint 0 R) V₁ V₂ U₁ U₂
            (HigherDimLFPP.ratPt '' (W₁ : Set (Fin d → ℚ)))
            (HigherDimLFPP.ratPt '' (W₂ : Set (Fin d → ℚ))) C (s ω) (δ / 16) δ ℓ₀ AH} := by
  have hB (V : Set (Space d)) : ∀ ω x,
      S21GoodContact (D ω) (E ω) (cappedConstraint 0 R) V C x → cubicalRadius x ≤ 4 * R := by
    rintro ω x ⟨-, L, Q, -, -, t, -, -, rfl⟩
    have h := (Q t).2.2
    rwa [sub_zero] at h
  obtain ⟨K₁, Cm₁, δ₁, hδ₁, -, hmenu₁⟩ := exists_polynomial_contact_menus P E U₁ s _
    (by positivity) (hB V₁) hatt₁ (ζ := ρ / 3) (by positivity)
  obtain ⟨K₂, Cm₂, δ₂, hδ₂, -, hmenu₂⟩ := exists_polynomial_contact_menus P E U₂ s _
    (by positivity) (hB V₂) hatt₂ (ζ := ρ / 3) (by positivity)
  refine ⟨K₁, Cm₁, K₂, Cm₂, 16 * min δ₁ δ₂, by positivity, ?_⟩
  intro δ hδ
  have hδ0 : 0 < δ := hδ.1
  have hδm : δ / 16 < min δ₁ δ₂ := by have := hδ.2; linarith
  obtain ⟨W₁, hW₁, hP₁⟩ := hmenu₁ (δ / 16) ⟨by positivity, hδm.trans_le (min_le_left _ _)⟩
  obtain ⟨W₂, hW₂, hP₂⟩ := hmenu₂ (δ / 16) ⟨by positivity, hδm.trans_le (min_le_right _ _)⟩
  set A₁ := {ω | ¬ ∀ x, S21GoodContact (D ω) (E ω) (cappedConstraint 0 R) V₁ C x →
    ∃ v ∈ W₁, RationalAccess (E ω) U₁ x v (δ / 16 * s ω)} with hA₁
  set A₂ := {ω | ¬ ∀ x, S21GoodContact (D ω) (E ω) (cappedConstraint 0 R) V₂ C x →
    ∃ v ∈ W₂, RationalAccess (E ω) U₂ x v (δ / 16 * s ω)} with hA₂
  have hatt : ∀ ω, ω ∉ A₁ ∪ A₂ →
      S21GoodContactAttachment (D ω) (E ω) (cappedConstraint 0 R) V₁ U₁
        (HigherDimLFPP.ratPt '' (W₁ : Set (Fin d → ℚ))) C (δ / 16 * s ω) ∧
      S21GoodContactAttachment (D ω) (E ω) (cappedConstraint 0 R) V₂ U₂
        (HigherDimLFPP.ratPt '' (W₂ : Set (Fin d → ℚ))) C (δ / 16 * s ω) := by
    intro ω hω
    simp only [mem_union, not_or] at hω
    obtain ⟨h₁, h₂⟩ := hω
    refine ⟨s21_attachment_of_access _ _ _ _ _ _ _ W₁ ?_,
      s21_attachment_of_access _ _ _ _ _ _ _ W₂ ?_⟩
    · by_contra hc; exact h₁ hc
    · by_contra hc; exact h₂ hc
  obtain ⟨u, ℓ₀, bad, hu1, hu2, hℓ₀, hbad, hincl⟩ := s21_capped_menu_transfer_prob P D E s hs
    (η := δ / 16) (δ := δ) hR hC hAH (by positivity) (by linarith) hβ₁ hβ₁' hβ₁₂ hβ₂ hβ₂'
    hγ₁ hγ hV₁ hV₂ hV₁γ hV₂γ hU₁ hU₂ hshell hcomp (A₁ ∪ A₂) hatt (q := ρ / 9) (by positivity)
  refine ⟨W₁, W₂, hW₁, hW₂, u, ℓ₀, bad, hu1, hu2, hℓ₀, ?_, hincl⟩
  calc P bad ≤ ENNReal.ofReal (3 * (ρ / 9)) + P (A₁ ∪ A₂) := hbad
    _ ≤ ENNReal.ofReal (3 * (ρ / 9)) + (ENNReal.ofReal (ρ / 3) + ENNReal.ofReal (ρ / 3)) :=
        add_le_add le_rfl ((measure_union_le _ _).trans (add_le_add hP₁ hP₂))
    _ = ENNReal.ofReal ρ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

end PositiveQMetric

#print axioms PositiveQMetric.s21_band_crossing
#print axioms PositiveQMetric.s21_menu_data_of_cappedWitness
#print axioms PositiveQMetric.s21_menu_threshold
#print axioms PositiveQMetric.s21_capped_menu_transfer
#print axioms PositiveQMetric.s21_lower_of_comparison
#print axioms PositiveQMetric.s21_menu_crossing_prob
#print axioms PositiveQMetric.s21_capped_menu_transfer_prob
#print axioms PositiveQMetric.s21_attachment_of_access
#print axioms PositiveQMetric.s21_menu_transfer_of_inputs
