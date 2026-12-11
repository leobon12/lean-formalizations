import PositiveQMetric.S21.LabelEndpoints
import PositiveQMetric.S21.CanonicalEnvelope
import PositiveQMetric.S21.VisitedEndpoint
import PositiveQMetric.S21.VisitedEvent

/-!
# SV-21.9: the visited-mass environment from the canonical density

`S21VisitedMassProperty` needs the competitor span envelope at *all* good central
times (`S21GoodTimeSpanEnvelope`, SV-21-internal). Here the property is restricted
to geodesics of length `≤ L_max` whose central points are at cubical distance
`≥ 2ρR` from both endpoints (`S21VisitedMassPropertyFar`); its environment event is
then bounded by S18's working-label input and the **canonical** density
`S21CanonicalSlackDensity` (through `s21_competitor_envelope_of_canonical`), which
SV-21.3 reduces to S15-type inputs. The far condition holds on an internal-metric
modulus event (`s21_far_of_modulus`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open HigherDimLQGMetric

/-- SV-21.9's visited-mass property for geodesics of length `≤ Lmax` with central
points far from the endpoints, given the comparison `B ≤ C A`. -/
def S21VisitedMassPropertyFar {d : ℕ} (A B : ExtMetric (Space d)) (s : ℝ → Space d → ℝ)
    (Work : Space d → ℤ → Prop) (R C AH : ℝ) (J : Set ℤ) (Lmax ρ : ℝ) : Prop :=
  (∀ x y, B (x, y) ≤ ENNReal.ofReal C * A (x, y)) →
  ∀ (L : ℝ) (Q : ℝ → cappedConstraint (0 : Space d) R), 0 < L → L ≤ Lmax →
    ConstrainedGeodesic A (cappedConstraint (0 : Space d) R) Q 0 L →
    HasUnitSpeedOn (A.pt ∘ fun t => (Q t : Space d)) (Icc 0 L) →
    ContinuousOn (fun t => (Q t : Space d)) (Icc 0 L) →
    volume {t | ¬ S21GoodTime B (cappedConstraint (0 : Space d) R) Q L C (C / 2) t} ≤
      ENNReal.ofReal (L / 32) →
    (∀ t ∈ Icc (L / 4) (3 * L / 4), 2 * ρ * R ≤ cubicalRadius ((Q t : Space d) - (Q 0 : Space d)) ∧
      2 * ρ * R ≤ cubicalRadius ((Q t : Space d) - (Q L : Space d))) →
    ∃ F : Finset (ℤ × Space d), (∀ i ∈ F, i.1 ∈ J ∧ Work i.2 i.1) ∧
      (∀ i ∈ F, ∀ i' ∈ F, i ≠ i' →
        Disjoint (Icc (sInf (s21VisitSet (fun t => (Q t : Space d)) L ((64 : ℝ) ^ i.1) i.2))
            (sSup (s21VisitSet (fun t => (Q t : Space d)) L ((64 : ℝ) ^ i.1) i.2)))
          (Icc (sInf (s21VisitSet (fun t => (Q t : Space d)) L ((64 : ℝ) ^ i'.1) i'.2))
            (sSup (s21VisitSet (fun t => (Q t : Space d)) L ((64 : ℝ) ^ i'.1) i'.2)))) ∧
      7 * L / (48 * AH) < ∑ i ∈ F, s ((64 : ℝ) ^ i.1) i.2 ∧
      (∀ i ∈ F, ∃ t ∈ Icc (L / 4) (3 * L / 4),
        S21GoodTime B (cappedConstraint (0 : Space d) R) Q L C (C / 2) t ∧
        cubicalRadius ((Q t : Space d) - i.2) < (64 : ℝ) ^ i.1 / 2)

/-- **SV-21.9's environment from the canonical density**: S18's working-label input
and `S21CanonicalSlackDensity` give the far visited-mass property outside probability
`Cw e^{-aw|J|} + Cs e^{-as|Win|}`. -/
theorem s21_visited_mass_environment_far {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (D E : Ω → ExtMetric (Space d)) (s : ℝ → Space d → Ω → ℝ)
    (S : ℝ → Ω → ℝ) (Work : Ω → Space d → ℤ → Prop) (G : Set ℤ)
    {C κc outerRatio AH : ℝ} (hAH : 0 < AH) (hC : 0 < C) (hκc : 0 ≤ κc)
    (hratio : 1 < outerRatio)
    (hworkI : S18WorkingLabelConcentrationInput P Work G)
    (hcan : S21CanonicalSlackDensity P E s S C (C / 2) κc outerRatio AH)
    {A ρ : ℝ} (hA : 0 < A) (hρ : 0 < ρ) :
    ∃ Cw aw Cs as : ℝ, 0 < aw ∧ 0 < as ∧ ∀ R : ℝ, 0 < R → ∀ η : ℝ, 0 < η → η < 1 / 64 →
      (∀ j ∈ HigherDimLQGMetric.scaleWin η R, (64 : ℝ) ^ j / 2 ≤ ρ * R) →
      ∀ J : Set ℤ, J ⊆ HigherDimLQGMetric.scaleWin η R → J ⊆ G →
        (1 / 4 : ℝ) * (HigherDimLQGMetric.scaleWin η R).ncard < J.ncard →
        P {ω | ¬ S21VisitedMassPropertyFar (D ω) (E ω) (fun r z => s r z ω) (Work ω) R C AH J
            (A * S R ω) ρ} ≤
          ENNReal.ofReal (Cw * Real.exp (-aw * J.ncard)) +
            ENNReal.ofReal (Cs * Real.exp (-as * (HigherDimLQGMetric.scaleWin η R).ncard)) := by
  obtain ⟨Cw, aw, haw, hW⟩ := hworkI
  obtain ⟨Cs, as, has, hS⟩ := s21_competitor_envelope_of_canonical P D E s S hC
    (by linarith : C / 2 < C) hκc hratio hcan hA hρ
  refine ⟨Cw, aw, Cs, as, haw, has, ?_⟩
  intro R hR η hη0 hη1 hsmall J hJW hJG hJcard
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
  have hsub : {ω | ¬ S21VisitedMassPropertyFar (D ω) (E ω) (fun r z => s r z ω) (Work ω) R C AH J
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
    intro hcomp L Q hL hLmax hgeo hunit hcont hBad hfar
    obtain ⟨F, h1, h2, h3, h4⟩ := s21_visited_mass_of_working_labels_gt
      (cappedConstraint (0 : Space d) R)
      (fun r z => s r z ω) (Work ω) hAH hL (fun t => (Q t : Space d)) hcont (fun t => (Q t).2)
      _ hBad (HigherDimLQGMetric.scaleWin η R) J hWfin hJW hJcard hwork
      (fun t ht hgood => henv hcomp L Q hLmax hgeo hunit hcont t
        ⟨by linarith [ht.1, hL], by linarith [ht.2, hL]⟩ (not_not.mp hgood)
        (hfar t ht).1 (hfar t ht).2)
    exact ⟨F, h1, h2, h3, fun i hi => by
      obtain ⟨t, ht, hb, hz⟩ := h4 i hi
      exact ⟨t, ht, not_not.mp hb, hz⟩⟩
  calc P {ω | ¬ S21VisitedMassPropertyFar (D ω) (E ω) (fun r z => s r z ω) (Work ω) R C AH J
        (A * S R ω) ρ}
      ≤ P (F₁ ∪ F₂) := measure_mono hsub
    _ ≤ P F₁ + P F₂ := measure_union_le _ _
    _ ≤ _ := add_le_add (hW R hR η hη0 hη1 J hJW hJG) (hS R hR η hη0 hη1 hsmall)

/-- **Visited mass on the endpoint problem from the far property** and the internal-metric
modulus event at scale `2ρR` (threshold `ℓ₀S/4`). -/
theorem s21_visited_mass_of_menu_data_far {d : ℕ} (A : LSCMetric (Space d))
    (B : ExtMetric (Space d)) (s : ℝ → Space d → ℝ) (Work : Space d → ℤ → Prop)
    {R C S δ ℓ₀ AH : ℝ} (J : Set ℤ) (hC : 0 < C) (hS : 0 < S) (hℓ₀ : 0 < ℓ₀) (hδ0 : 0 ≤ δ)
    (hδ : 320 * δ ≤ C * ℓ₀)
    {K₁ K₂ : Set (Space d)} (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂)
    (hK₁K : K₁ ⊆ cappedConstraint 0 R) (hK₂K : K₂ ⊆ cappedConstraint 0 R)
    (hcomp : ∀ x y, B (x, y) ≤ ENNReal.ofReal C * A.toExtMetric (x, y))
    (hlow : ENNReal.ofReal (ℓ₀ * S) ≤ s21SetDist A.toExtMetric (cappedConstraint 0 R) K₁ K₂)
    (hup : s21SetDist A.toExtMetric (cappedConstraint 0 R) K₁ K₂ ≤ ENNReal.ofReal (AH * S))
    (hdisp : ENNReal.ofReal (C * (s21SetDist A.toExtMetric (cappedConstraint 0 R) K₁ K₂).toReal -
      δ * S) ≤ s21SetDist B (cappedConstraint 0 R) K₁ K₂)
    {ρ : ℝ}
    (hmod : ∀ x y : cappedConstraint (0 : Space d) R,
      cubicalRadius ((x : Space d) - (y : Space d)) ≤ 2 * ρ * R →
      A.toExtMetric.internal (cappedConstraint (0 : Space d) R) (x, y) <
        ENNReal.ofReal (ℓ₀ * S / 4))
    (hvis : S21VisitedMassPropertyFar A.toExtMetric B s Work R C AH J (AH * S) ρ) :
    ∃ (L : ℝ) (Q : ℝ → cappedConstraint (0 : Space d) R), ℓ₀ * S ≤ L ∧ L ≤ AH * S ∧
      (Q 0 : Space d) ∈ K₁ ∧ (Q L : Space d) ∈ K₂ ∧
      ConstrainedGeodesic A.toExtMetric (cappedConstraint 0 R) Q 0 L ∧
      HasUnitSpeedOn (A.toExtMetric.pt ∘ fun t => (Q t : Space d)) (Icc 0 L) ∧
      ContinuousOn (fun t => (Q t : Space d)) (Icc 0 L) ∧
      (∀ t ∈ Icc (L / 4) (3 * L / 4),
        2 * ρ * R < cubicalRadius ((Q t : Space d) - (Q 0 : Space d)) ∧
        2 * ρ * R < cubicalRadius ((Q t : Space d) - (Q L : Space d))) ∧
      ∃ F : Finset (ℤ × Space d), (∀ i ∈ F, i.1 ∈ J ∧ Work i.2 i.1) ∧
        (∀ i ∈ F, ∀ i' ∈ F, i ≠ i' →
          Disjoint (Icc (sInf (s21VisitSet (fun t => (Q t : Space d)) L ((64 : ℝ) ^ i.1) i.2))
              (sSup (s21VisitSet (fun t => (Q t : Space d)) L ((64 : ℝ) ^ i.1) i.2)))
            (Icc (sInf (s21VisitSet (fun t => (Q t : Space d)) L ((64 : ℝ) ^ i'.1) i'.2))
              (sSup (s21VisitSet (fun t => (Q t : Space d)) L ((64 : ℝ) ^ i'.1) i'.2)))) ∧
        7 * L / (48 * AH) < ∑ i ∈ F, s ((64 : ℝ) ^ i.1) i.2 ∧
        (∀ i ∈ F, ∃ t ∈ Icc (L / 4) (3 * L / 4),
          S21GoodTime B (cappedConstraint (0 : Space d) R) Q L C (C / 2) t ∧
          cubicalRadius ((Q t : Space d) - i.2) < (64 : ℝ) ^ i.1 / 2) := by
  set K := cappedConstraint (0 : Space d) R with hKdef
  set Ld := s21SetDist A.toExtMetric K K₁ K₂ with hLd
  have hfin : Ld < ⊤ := hup.trans_lt ENNReal.ofReal_lt_top
  have hLlow : ℓ₀ * S ≤ Ld.toReal := by
    have := ENNReal.toReal_mono hfin.ne hlow
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hLup : Ld.toReal ≤ AH * S := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hup
    have hAH : 0 ≤ AH * S := by
      by_contra hneg
      push_neg at hneg
      rw [ENNReal.ofReal_of_nonpos hneg.le] at hup
      have : Ld = 0 := le_antisymm hup bot_le
      rw [this] at hlow
      have h0 := (ENNReal.ofReal_eq_zero.mp (le_antisymm hlow bot_le))
      nlinarith [mul_pos hℓ₀ hS]
    rwa [ENNReal.toReal_ofReal hAH] at h
  have hLpos : 0 < Ld.toReal := lt_of_lt_of_le (mul_pos hℓ₀ hS) hLlow
  obtain ⟨Q, hQ0, hQL, hgeo, hunit, hcont⟩ := s21_exists_unitSpeed_setGeodesic A
    (s21_cappedConstraint_isCompact R) hK₁ hK₂ hK₁K hK₂K hfin hLpos
  set L := Ld.toReal with hL
  -- near-maximality of the minimizer
  have hfinB : ∀ x ∈ Icc 0 L, ∀ y ∈ Icc 0 L, B.internal K (Q x, Q y) ≠ ⊤ :=
    fun x hx y hy => s21_subarc_internal_ne_top A.toExtMetric B K Q hC hcomp hgeo.1 hunit hx hy
  have hnear : C * L - δ * S ≤ (B.internal K (Q 0, Q L)).toReal := by
    have h1 : s21SetDist B K K₁ K₂ ≤ B.internal K (Q 0, Q L) :=
      (iInf₂_le _ hQ0).trans (iInf₂_le _ hQL)
    have h2 := ENNReal.toReal_mono (hfinB 0 ⟨le_rfl, hLpos.le⟩ L ⟨hLpos.le, le_rfl⟩)
      (hdisp.trans h1)
    have h3 : C * L - δ * S ≤ (ENNReal.ofReal (C * L - δ * S)).toReal := by
      rw [ENNReal.toReal_ofReal']; exact le_max_left _ _
    exact h3.trans h2
  have hBad := badTimes_volume_le_of_unitSpeed A.toExtMetric B K Q hC (by positivity : 0 ≤ δ * S)
    (by positivity : (0 : ℝ) < C / 2) hcomp hgeo.1 hunit hnear
  have hBad' : volume {t | ¬ S21GoodTime B K Q L C (C / 2) t} ≤ ENNReal.ofReal (L / 32) := by
    refine (measure_mono fun t ht => ?_).trans (hBad.trans (ENNReal.ofReal_le_ofReal ?_))
    · by_contra hb
      exact ht (s21_goodTime_of_not_bad B K Q hfinB hb)
    · rw [div_le_iff₀ (by positivity)]
      have : 320 * δ * S ≤ C * ℓ₀ * S := mul_le_mul_of_nonneg_right hδ hS.le
      nlinarith
  have hfar := s21_far_of_modulus A.toExtMetric K Q hgeo hunit
    (by linarith : ℓ₀ * S / 4 ≤ L / 4) hmod
  obtain ⟨F, hF1, hF2, hF3, hF4⟩ := hvis hcomp L Q hLpos hLup hgeo hunit hcont hBad'
    (fun t ht => ⟨(hfar t ht).1.le, (hfar t ht).2.le⟩)
  exact ⟨L, Q, hLlow, hLup, hQ0, hQL, hgeo, hunit, hcont, hfar, F, hF1, hF2, hF3, hF4⟩

/-- `S21VisitedMenuData` with, for each visited label, a good central time whose point is
within `64^j/2` of the site. -/
def S21VisitedMenuDataFar {d : ℕ} (A B : ExtMetric (Space d)) (sLoc : ℝ → Space d → ℝ)
    (Work : Space d → ℤ → Prop) (R C S η ℓ₀ AH ρ : ℝ) (J : Set ℤ)
    (V₁ V₂ U₁ U₂ M₁ M₂ : Set (Space d)) : Prop :=
  ∃ q₁ ∈ M₁, ∃ q₂ ∈ M₂, ∃ (L : ℝ) (Q : ℝ → cappedConstraint (0 : Space d) R),
    ℓ₀ * S ≤ L ∧ L ≤ AH * S ∧
    (Q 0 : Space d) ∈ s21EndpointSet B V₁ U₁ q₁ (η * S) ∧
    (Q L : Space d) ∈ s21EndpointSet B V₂ U₂ q₂ (η * S) ∧
    ConstrainedGeodesic A (cappedConstraint 0 R) Q 0 L ∧
    HasUnitSpeedOn (A.pt ∘ fun t => (Q t : Space d)) (Icc 0 L) ∧
    ContinuousOn (fun t => (Q t : Space d)) (Icc 0 L) ∧
    (∀ t ∈ Icc (L / 4) (3 * L / 4),
      2 * ρ * R < cubicalRadius ((Q t : Space d) - (Q 0 : Space d)) ∧
      2 * ρ * R < cubicalRadius ((Q t : Space d) - (Q L : Space d))) ∧
    ∃ F : Finset (ℤ × Space d), (∀ i ∈ F, i.1 ∈ J ∧ Work i.2 i.1) ∧
      (∀ i ∈ F, ∀ i' ∈ F, i ≠ i' →
        Disjoint (Icc (sInf (s21VisitSet (fun t => (Q t : Space d)) L ((64 : ℝ) ^ i.1) i.2))
            (sSup (s21VisitSet (fun t => (Q t : Space d)) L ((64 : ℝ) ^ i.1) i.2)))
          (Icc (sInf (s21VisitSet (fun t => (Q t : Space d)) L ((64 : ℝ) ^ i'.1) i'.2))
            (sSup (s21VisitSet (fun t => (Q t : Space d)) L ((64 : ℝ) ^ i'.1) i'.2)))) ∧
      7 * L / (48 * AH) < ∑ i ∈ F, sLoc ((64 : ℝ) ^ i.1) i.2 ∧
      (∀ i ∈ F, ∃ t ∈ Icc (L / 4) (3 * L / 4),
        S21GoodTime B (cappedConstraint (0 : Space d) R) Q L C (C / 2) t ∧
        cubicalRadius ((Q t : Space d) - i.2) < (64 : ℝ) ^ i.1 / 2)

/-- Far variant of `s21_visited_mass_of_menu_endpoint`. -/
theorem s21_visited_mass_of_menu_endpoint_far {d : ℕ} (A B : LSCMetric (Space d))
    (sLoc : ℝ → Space d → ℝ) (Work : Space d → ℤ → Prop) {R C S η δ ℓ₀ AH : ℝ} (J : Set ℤ)
    (hC : 0 < C) (hS : 0 < S) (hℓ₀ : 0 < ℓ₀) (hδ0 : 0 ≤ δ) (hδ : 320 * δ ≤ C * ℓ₀)
    {V₁ V₂ U₁ U₂ M₁ M₂ : Set (Space d)} (hV₁c : IsCompact V₁) (hV₂c : IsCompact V₂)
    (hU₁c : IsCompact U₁) (hU₂c : IsCompact U₂)
    (hV₁K : V₁ ⊆ cappedConstraint 0 R) (hV₂K : V₂ ⊆ cappedConstraint 0 R)
    (hcomp : ∀ x y, B.toExtMetric (x, y) ≤ ENNReal.ofReal C * A.toExtMetric (x, y))
    (hdata : S21MenuEndpointData A.toExtMetric B.toExtMetric (cappedConstraint 0 R) V₁ V₂ U₁ U₂
      M₁ M₂ C S η δ ℓ₀ AH)
    {ρ : ℝ}
    (hmod : ∀ x y : cappedConstraint (0 : Space d) R,
      cubicalRadius ((x : Space d) - (y : Space d)) ≤ 2 * ρ * R →
      A.toExtMetric.internal (cappedConstraint (0 : Space d) R) (x, y) <
        ENNReal.ofReal (ℓ₀ * S / 4))
    (hvis : S21VisitedMassPropertyFar A.toExtMetric B.toExtMetric sLoc Work R C AH J (AH * S) ρ) :
    ∃ q₁ ∈ M₁, ∃ q₂ ∈ M₂, ∃ (L : ℝ) (Q : ℝ → cappedConstraint (0 : Space d) R),
      ℓ₀ * S ≤ L ∧ L ≤ AH * S ∧
      (Q 0 : Space d) ∈ s21EndpointSet B.toExtMetric V₁ U₁ q₁ (η * S) ∧
      (Q L : Space d) ∈ s21EndpointSet B.toExtMetric V₂ U₂ q₂ (η * S) ∧
      ConstrainedGeodesic A.toExtMetric (cappedConstraint 0 R) Q 0 L ∧
      HasUnitSpeedOn (A.toExtMetric.pt ∘ fun t => (Q t : Space d)) (Icc 0 L) ∧
      ContinuousOn (fun t => (Q t : Space d)) (Icc 0 L) ∧
      (∀ t ∈ Icc (L / 4) (3 * L / 4),
        2 * ρ * R < cubicalRadius ((Q t : Space d) - (Q 0 : Space d)) ∧
        2 * ρ * R < cubicalRadius ((Q t : Space d) - (Q L : Space d))) ∧
      ∃ F : Finset (ℤ × Space d), (∀ i ∈ F, i.1 ∈ J ∧ Work i.2 i.1) ∧
        (∀ i ∈ F, ∀ i' ∈ F, i ≠ i' →
          Disjoint (Icc (sInf (s21VisitSet (fun t => (Q t : Space d)) L ((64 : ℝ) ^ i.1) i.2))
              (sSup (s21VisitSet (fun t => (Q t : Space d)) L ((64 : ℝ) ^ i.1) i.2)))
            (Icc (sInf (s21VisitSet (fun t => (Q t : Space d)) L ((64 : ℝ) ^ i'.1) i'.2))
              (sSup (s21VisitSet (fun t => (Q t : Space d)) L ((64 : ℝ) ^ i'.1) i'.2)))) ∧
        7 * L / (48 * AH) < ∑ i ∈ F, sLoc ((64 : ℝ) ^ i.1) i.2 ∧
        (∀ i ∈ F, ∃ t ∈ Icc (L / 4) (3 * L / 4),
          S21GoodTime B.toExtMetric (cappedConstraint (0 : Space d) R) Q L C (C / 2) t ∧
          cubicalRadius ((Q t : Space d) - i.2) < (64 : ℝ) ^ i.1 / 2) := by
  obtain ⟨q₁, hq₁, q₂, hq₂, hlow, hup, hdisp⟩ := hdata
  have hK₁ := (s21EndpointSet_isCompact_of_compact B hV₁c hU₁c q₁ (η * S)).isClosed
  have hK₂ := (s21EndpointSet_isCompact_of_compact B hV₂c hU₂c q₂ (η * S)).isClosed
  obtain ⟨L, Q, h1, h2, h3, h4, h5, h6, h9, h8, h7⟩ := s21_visited_mass_of_menu_data_far A B.toExtMetric
    sLoc Work J hC hS hℓ₀ hδ0 hδ hK₁ hK₂ ((s21EndpointSet_subset _ _ _ _ _).trans hV₁K)
    ((s21EndpointSet_subset _ _ _ _ _).trans hV₂K) hcomp hlow hup hdisp hmod hvis
  exact ⟨q₁, hq₁, q₂, hq₂, L, Q, h1, h2, h3, h4, h5, h6, h9, h8, h7⟩

/-- **SV-21.6 + SV-21.9, event level, with the canonical-density environment**: as
`s21_visited_event_of_inputs`, with the far visited-mass property and the internal-metric
modulus event at scale `2ρ_m R` (threshold `ℓ₀S/4`) in place of `S21VisitedMassProperty`. -/
theorem s21_visited_event_of_inputs_far {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D E : Ω → LSCMetric (Space d)) (S : Ω → ℝ) (hS : ∀ ω, 0 < S ω)
    (sLoc : ℝ → Space d → Ω → ℝ) (Work : Ω → Space d → ℤ → Prop)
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
    (hshell : S18ShellCrossingQuantileInput P (fun ω => (E ω).toExtMetric) S)
    (hcomp : ∀ᵐ ω ∂P, ∀ x y,
      (E ω).toExtMetric (x, y) ≤ ENNReal.ofReal C * (D ω).toExtMetric (x, y))
    (hatt₁ : S18LocalCoreAttachmentInput P (fun ω => (E ω).toExtMetric) U₁ S
      (fun ω x => S21GoodContact (D ω).toExtMetric (E ω).toExtMetric
        (cappedConstraint 0 R) V₁ C x))
    (hatt₂ : S18LocalCoreAttachmentInput P (fun ω => (E ω).toExtMetric) U₂ S
      (fun ω x => S21GoodContact (D ω).toExtMetric (E ω).toExtMetric
        (cappedConstraint 0 R) V₂ C x))
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ℓ₀ K₁ Cm₁ K₂ Cm₂ δ₀ : ℝ, 0 < ℓ₀ ∧ 0 < δ₀ ∧ ∀ δ ∈ Ioo 0 δ₀,
      ∃ W₁ W₂ : Finset (Fin d → ℚ),
      (W₁.card : ℝ) ≤ Cm₁ * (δ / 16) ^ (-K₁) ∧ (W₂.card : ℝ) ≤ Cm₂ * (δ / 16) ^ (-K₂) ∧
      ∃ (u : ℝ) (bad : Set Ω), C / 2 ≤ u ∧ u < C ∧ P bad ≤ ENNReal.ofReal ρ ∧
        ∀ (ρm : ℝ) (J : Set ℤ),
          {ω | CappedWitness (D ω).toExtMetric (E ω).toExtMetric 0 R u (S ω) AH} ⊆
          bad ∪ {ω | ¬ S21VisitedMassPropertyFar (D ω).toExtMetric (E ω).toExtMetric
              (fun r z => sLoc r z ω) (Work ω) R C AH J (AH * S ω) ρm} ∪
            {ω | ¬ ∀ x y : cappedConstraint (0 : Space d) R,
              cubicalRadius ((x : Space d) - (y : Space d)) ≤ 2 * ρm * R →
              (D ω).toExtMetric.internal (cappedConstraint (0 : Space d) R) (x, y) <
                ENNReal.ofReal (ℓ₀ * S ω / 4)} ∪
            {ω | S21VisitedMenuDataFar (D ω).toExtMetric (E ω).toExtMetric (fun r z => sLoc r z ω)
              (Work ω) R C (S ω) (δ / 16) ℓ₀ AH ρm J V₁ V₂ U₁ U₂
              (HigherDimLFPP.ratPt '' (W₁ : Set (Fin d → ℚ)))
              (HigherDimLFPP.ratPt '' (W₂ : Set (Fin d → ℚ)))} := by
  have hβ₁0 : 0 < β₁ := by linarith
  have hβ₂0 : 0 < β₂ := by linarith
  -- the crossing part first (fixes `a₀`, `ℓ₀` before `δ`)
  obtain ⟨a₀, ℓ₀, ha₀, hℓ₀, hprob⟩ := s21_menu_crossing_prob P (fun ω => (D ω).toExtMetric)
    (fun ω => (E ω).toExtMetric) S (fun ω => (hS ω).le) hR hC hβ₁0 hβ₁' hβ₂0 hβ₂ hγ₁ hγ hV₁γ
    hV₂γ hshell hcomp (q := ρ / 9) (by positivity)
  have hB (V : Set (Space d)) : ∀ ω x, S21GoodContact (D ω).toExtMetric (E ω).toExtMetric
      (cappedConstraint 0 R) V C x → cubicalRadius x ≤ 4 * R := by
    rintro ω x ⟨-, L, Q, -, -, t, -, -, rfl⟩
    have h := (Q t).2.2
    rwa [sub_zero] at h
  obtain ⟨K₁, Cm₁, δ₁, hδ₁, -, hmenu₁⟩ := exists_polynomial_contact_menus P
    (fun ω => (E ω).toExtMetric) U₁ S _ (by positivity) (hB V₁) hatt₁ (ζ := ρ / 3) (by positivity)
  obtain ⟨K₂, Cm₂, δ₂, hδ₂, -, hmenu₂⟩ := exists_polynomial_contact_menus P
    (fun ω => (E ω).toExtMetric) U₂ S _ (by positivity) (hB V₂) hatt₂ (ζ := ρ / 3) (by positivity)
  refine ⟨ℓ₀, K₁, Cm₁, K₂, Cm₂, min (16 * min δ₁ δ₂) (C * ℓ₀ / 320), hℓ₀,
    lt_min (by positivity) (by positivity), ?_⟩
  intro δ hδ
  have hδ0 : 0 < δ := hδ.1
  have hδa : δ < 16 * min δ₁ δ₂ := hδ.2.trans_le (min_le_left _ _)
  have hδb : δ < C * ℓ₀ / 320 := hδ.2.trans_le (min_le_right _ _)
  have hδm : δ / 16 < min δ₁ δ₂ := by linarith
  obtain ⟨W₁, hW₁, hP₁⟩ := hmenu₁ (δ / 16) ⟨by positivity, hδm.trans_le (min_le_left _ _)⟩
  obtain ⟨W₂, hW₂, hP₂⟩ := hmenu₂ (δ / 16) ⟨by positivity, hδm.trans_le (min_le_right _ _)⟩
  obtain ⟨u, hu1, hu2, hbad, hδu⟩ := s21_menu_threshold (η := δ / 16) (δ := δ) hC hAH ha₀
    (by linarith)
  set Bc := {ω | ¬ S21MenuCrossingEvent (D ω).toExtMetric (E ω).toExtMetric R C (S ω) a₀ ℓ₀
    β₁ β₁' β₂ β₂' V₁ V₂}
  set A₁ := {ω | ¬ ∀ x, S21GoodContact (D ω).toExtMetric (E ω).toExtMetric
    (cappedConstraint 0 R) V₁ C x → ∃ v ∈ W₁, RationalAccess (E ω).toExtMetric U₁ x v (δ / 16 * S ω)}
  set A₂ := {ω | ¬ ∀ x, S21GoodContact (D ω).toExtMetric (E ω).toExtMetric
    (cappedConstraint 0 R) V₂ C x → ∃ v ∈ W₂, RationalAccess (E ω).toExtMetric U₂ x v (δ / 16 * S ω)}
  refine ⟨W₁, W₂, hW₁, hW₂, u, Bc ∪ (A₁ ∪ A₂), hu1, hu2, ?_, ?_⟩
  · calc P (Bc ∪ (A₁ ∪ A₂)) ≤ P Bc + (P A₁ + P A₂) :=
          (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
      _ ≤ ENNReal.ofReal (3 * (ρ / 9)) + (ENNReal.ofReal (ρ / 3) + ENNReal.ofReal (ρ / 3)) :=
          add_le_add hprob (add_le_add hP₁ hP₂)
      _ = ENNReal.ofReal ρ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  · intro ρm J ω hω
    by_cases hb : ω ∈ Bc ∪ (A₁ ∪ A₂)
    · exact Or.inl (Or.inl (Or.inl hb))
    by_cases hv : S21VisitedMassPropertyFar (D ω).toExtMetric (E ω).toExtMetric
        (fun r z => sLoc r z ω) (Work ω) R C AH J (AH * S ω) ρm
    swap
    · exact Or.inl (Or.inl (Or.inr hv))
    by_cases hm : ∀ x y : cappedConstraint (0 : Space d) R,
        cubicalRadius ((x : Space d) - (y : Space d)) ≤ 2 * ρm * R →
        (D ω).toExtMetric.internal (cappedConstraint (0 : Space d) R) (x, y) <
          ENNReal.ofReal (ℓ₀ * S ω / 4)
    swap
    · exact Or.inl (Or.inr hm)
    right
    simp only [mem_union, not_or] at hb
    obtain ⟨hcω, h₁, h₂⟩ := hb
    have hcr : S21MenuCrossingEvent (D ω).toExtMetric (E ω).toExtMetric R C (S ω) a₀ ℓ₀
        β₁ β₁' β₂ β₂' V₁ V₂ := by
      by_contra h; exact hcω h
    obtain ⟨hc1, hc2, hc3, hc4⟩ := hcr
    have hat₁ := s21_attachment_of_access (D ω).toExtMetric (E ω).toExtMetric
      (cappedConstraint 0 R) V₁ U₁ C (δ / 16 * S ω) W₁ (by by_contra h; exact h₁ h)
    have hat₂ := s21_attachment_of_access (D ω).toExtMetric (E ω).toExtMetric
      (cappedConstraint 0 R) V₂ U₂ C (δ / 16 * S ω) W₂ (by by_contra h; exact h₂ h)
    have hdata := s21_menu_data_of_cappedWitness (D ω).toExtMetric (E ω).toExtMetric hR hC
      (hS ω) hu2.le hβ₁ hβ₁' hβ₁₂ hβ₂ hβ₂' (by positivity) hbad hδu hV₁ hV₂ hU₁ hU₂ hc1 hc2 hc3
      hc4 hat₁ hat₂ hω
    exact s21_visited_mass_of_menu_endpoint_far (D ω) (E ω) (fun r z => sLoc r z ω) (Work ω) J
      hC (hS ω) hℓ₀ hδ0.le (by linarith) hV₁c hV₂c hU₁c hU₂c hV₁K hV₂K hc1 hdata hm hv

/-- **Internal-metric modulus input** (tightness of the internal metric of `K_{0,R}` at
small scales relative to the unit `S`): for every `ℓ, ζ > 0` there is `ρ_m > 0` such
that, outside probability `ζ`, points of `K_{0,R}` at cubical distance `≤ 2ρ_m R` are at
`K`-internal distance `< ℓS/4`. -/
def S21InternalModulusInput {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (D : Ω → ExtMetric (Space d)) (S : Ω → ℝ) (R : ℝ) : Prop :=
  ∀ ℓ : ℝ, 0 < ℓ → ∀ ζ : ℝ, 0 < ζ → ∃ ρm : ℝ, 0 < ρm ∧
    P {ω | ¬ ∀ x y : cappedConstraint (0 : Space d) R,
      cubicalRadius ((x : Space d) - (y : Space d)) ≤ 2 * ρm * R →
      (D ω).internal (cappedConstraint (0 : Space d) R) (x, y) < ENNReal.ofReal (ℓ * S ω / 4)} ≤
      ENNReal.ofReal ζ

/-- **SV-21.6 + SV-21.9 transfer with the canonical environment** (the form of
SV-21.18's `htransfer`/`hbad`): near-maximal capped witnesses lie in a menu endpoint
problem with visited labels, outside a failure of probability
`≤ 2ρ + Cw e^{-aw|J|} + Cs e^{-as|Win|}`, from S18's crossing, attachment and
working-label inputs, the canonical density and the internal-metric modulus input. -/
theorem s21_visited_transfer_canonical {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D E : Ω → LSCMetric (Space d)) (Sfun : ℝ → Ω → ℝ)
    (sLoc : ℝ → Space d → Ω → ℝ) (Work : Ω → Space d → ℤ → Prop)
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
    (hshell : S18ShellCrossingQuantileInput P (fun ω => (E ω).toExtMetric) (Sfun R))
    (hcomp : ∀ᵐ ω ∂P, ∀ x y,
      (E ω).toExtMetric (x, y) ≤ ENNReal.ofReal C * (D ω).toExtMetric (x, y))
    (hatt₁ : S18LocalCoreAttachmentInput P (fun ω => (E ω).toExtMetric) U₁ (Sfun R)
      (fun ω x => S21GoodContact (D ω).toExtMetric (E ω).toExtMetric
        (cappedConstraint 0 R) V₁ C x))
    (hatt₂ : S18LocalCoreAttachmentInput P (fun ω => (E ω).toExtMetric) U₂ (Sfun R)
      (fun ω x => S21GoodContact (D ω).toExtMetric (E ω).toExtMetric
        (cappedConstraint 0 R) V₂ C x))
    (G : Set ℤ) (hworkI : S18WorkingLabelConcentrationInput P Work G)
    {κc outerRatio : ℝ} (hκc : 0 ≤ κc) (hratio : 1 < outerRatio)
    (hcan : S21CanonicalSlackDensity P (fun ω => (E ω).toExtMetric) sLoc Sfun C (C / 2) κc
      outerRatio AH)
    (hmodI : S21InternalModulusInput P (fun ω => (D ω).toExtMetric) (Sfun R) R)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ℓ₀ K₁ Cm₁ K₂ Cm₂ δ₀ ρm Cw aw Cs as : ℝ, 0 < ℓ₀ ∧ 0 < δ₀ ∧ 0 < ρm ∧ 0 < aw ∧ 0 < as ∧
      ∀ δ ∈ Ioo 0 δ₀, ∃ W₁ W₂ : Finset (Fin d → ℚ),
      (W₁.card : ℝ) ≤ Cm₁ * (δ / 16) ^ (-K₁) ∧ (W₂.card : ℝ) ≤ Cm₂ * (δ / 16) ^ (-K₂) ∧
      ∃ (u : ℝ) (bad : Set Ω), C / 2 ≤ u ∧ u < C ∧ P bad ≤ ENNReal.ofReal ρ + ENNReal.ofReal ρ ∧
        ∀ η : ℝ, 0 < η → η < 1 / 64 →
          (∀ j ∈ HigherDimLQGMetric.scaleWin η R, (64 : ℝ) ^ j / 2 ≤ ρm * R) →
          ∀ J : Set ℤ, J ⊆ HigherDimLQGMetric.scaleWin η R → J ⊆ G →
          (1 / 4 : ℝ) * (HigherDimLQGMetric.scaleWin η R).ncard < J.ncard →
          ∃ bad' : Set Ω, P bad' ≤ ENNReal.ofReal (Cw * Real.exp (-aw * J.ncard)) +
              ENNReal.ofReal (Cs * Real.exp (-as * (HigherDimLQGMetric.scaleWin η R).ncard)) ∧
            {ω | CappedWitness (D ω).toExtMetric (E ω).toExtMetric 0 R u (Sfun R ω) AH} ⊆
              bad ∪ bad' ∪
            {ω | S21VisitedMenuDataFar (D ω).toExtMetric (E ω).toExtMetric (fun r z => sLoc r z ω)
              (Work ω) R C (Sfun R ω) (δ / 16) ℓ₀ AH ρm J V₁ V₂ U₁ U₂
              (HigherDimLFPP.ratPt '' (W₁ : Set (Fin d → ℚ)))
              (HigherDimLFPP.ratPt '' (W₂ : Set (Fin d → ℚ)))}  := by
  obtain ⟨ℓ₀, K₁, Cm₁, K₂, Cm₂, δ₀, hℓ₀, hδ₀, hmain⟩ := s21_visited_event_of_inputs_far P D E
    (Sfun R) hS sLoc Work hR hC hAH hβ₁ hβ₁' hβ₁₂ hβ₂ hβ₂' hγ₁ hγ hV₁ hV₂ hV₁γ hV₂γ hV₁c hV₂c hU₁c
    hU₂c hV₁K hV₂K hU₁ hU₂ hshell hcomp hatt₁ hatt₂ hρ
  obtain ⟨ρm, hρm, hmodP⟩ := hmodI ℓ₀ hℓ₀ ρ hρ
  obtain ⟨Cw, aw, Cs, as, haw, has, henv⟩ := s21_visited_mass_environment_far P
    (fun ω => (D ω).toExtMetric) (fun ω => (E ω).toExtMetric) sLoc Sfun Work G hAH hC hκc hratio
    hworkI hcan hAH hρm
  refine ⟨ℓ₀, K₁, Cm₁, K₂, Cm₂, δ₀, ρm, Cw, aw, Cs, as, hℓ₀, hδ₀, hρm, haw, has, fun δ hδ => ?_⟩
  obtain ⟨W₁, W₂, h1, h2, u, bad, hu1, hu2, hbad, hincl⟩ := hmain δ hδ
  set Mod := {ω | ¬ ∀ x y : cappedConstraint (0 : Space d) R,
    cubicalRadius ((x : Space d) - (y : Space d)) ≤ 2 * ρm * R →
    (D ω).toExtMetric.internal (cappedConstraint (0 : Space d) R) (x, y) <
      ENNReal.ofReal (ℓ₀ * Sfun R ω / 4)} with hMod
  refine ⟨W₁, W₂, h1, h2, u, bad ∪ Mod, hu1, hu2,
    (measure_union_le _ _).trans (add_le_add hbad hmodP), ?_⟩
  intro η hη0 hη1 hsmall J hJW hJG hJcard
  refine ⟨_, henv R hR η hη0 hη1 hsmall J hJW hJG hJcard, ?_⟩
  intro ω hω
  rcases hincl ρm J hω with ((hb | hv) | hm) | hd
  · exact Or.inl (Or.inl (Or.inl hb))
  · exact Or.inl (Or.inr hv)
  · exact Or.inl (Or.inl (Or.inr hm))
  · exact Or.inr hd

/-- **The transfer with small failure** (SV-21.18's `hbad` form): for every `p₀ > 0`
there are `ℓ₀, δ₀, η₀ > 0` such that for every `δ < δ₀` (polynomial menus) and every
window `η < η₀` with an admissible level set `J` of density `> 1/4`, near-maximal capped
witnesses lie in the visited menu-data event outside probability `p₀`. -/
theorem s21_visited_transfer_small {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D E : Ω → LSCMetric (Space d)) (Sfun : ℝ → Ω → ℝ)
    (sLoc : ℝ → Space d → Ω → ℝ) (Work : Ω → Space d → ℤ → Prop)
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
    (hshell : S18ShellCrossingQuantileInput P (fun ω => (E ω).toExtMetric) (Sfun R))
    (hcomp : ∀ᵐ ω ∂P, ∀ x y,
      (E ω).toExtMetric (x, y) ≤ ENNReal.ofReal C * (D ω).toExtMetric (x, y))
    (hatt₁ : S18LocalCoreAttachmentInput P (fun ω => (E ω).toExtMetric) U₁ (Sfun R)
      (fun ω x => S21GoodContact (D ω).toExtMetric (E ω).toExtMetric
        (cappedConstraint 0 R) V₁ C x))
    (hatt₂ : S18LocalCoreAttachmentInput P (fun ω => (E ω).toExtMetric) U₂ (Sfun R)
      (fun ω x => S21GoodContact (D ω).toExtMetric (E ω).toExtMetric
        (cappedConstraint 0 R) V₂ C x))
    (G : Set ℤ) (hworkI : S18WorkingLabelConcentrationInput P Work G)
    {κc outerRatio : ℝ} (hκc : 0 ≤ κc) (hratio : 1 < outerRatio)
    (hcan : S21CanonicalSlackDensity P (fun ω => (E ω).toExtMetric) sLoc Sfun C (C / 2) κc
      outerRatio AH)
    (hmodI : S21InternalModulusInput P (fun ω => (D ω).toExtMetric) (Sfun R) R)
    {p₀ : ℝ} (hp₀ : 0 < p₀) :
    ∃ ℓ₀ K₁ Cm₁ K₂ Cm₂ δ₀ η₀ ρm : ℝ, 0 < ℓ₀ ∧ 0 < δ₀ ∧ 0 < η₀ ∧ 0 < ρm ∧
      ∀ δ ∈ Ioo 0 δ₀, ∃ W₁ W₂ : Finset (Fin d → ℚ),
      (W₁.card : ℝ) ≤ Cm₁ * (δ / 16) ^ (-K₁) ∧ (W₂.card : ℝ) ≤ Cm₂ * (δ / 16) ^ (-K₂) ∧
      ∃ u : ℝ, C / 2 ≤ u ∧ u < C ∧
        ∀ η : ℝ, 0 < η → η < η₀ →
          ∀ J : Set ℤ, J ⊆ HigherDimLQGMetric.scaleWin η R → J ⊆ G →
          (1 / 4 : ℝ) * (HigherDimLQGMetric.scaleWin η R).ncard < J.ncard →
          ∃ B : Set Ω, P B ≤ ENNReal.ofReal p₀ ∧
            {ω | CappedWitness (D ω).toExtMetric (E ω).toExtMetric 0 R u (Sfun R ω) AH} ⊆
              B ∪
            {ω | S21VisitedMenuDataFar (D ω).toExtMetric (E ω).toExtMetric (fun r z => sLoc r z ω)
              (Work ω) R C (Sfun R ω) (δ / 16) ℓ₀ AH ρm J V₁ V₂ U₁ U₂
              (HigherDimLFPP.ratPt '' (W₁ : Set (Fin d → ℚ)))
              (HigherDimLFPP.ratPt '' (W₂ : Set (Fin d → ℚ)))}   := by
  obtain ⟨ℓ₀, K₁, Cm₁, K₂, Cm₂, δ₀, ρm, Cw, aw, Cs, as, hℓ₀, hδ₀, hρm, haw, has, hmain⟩ :=
    s21_visited_transfer_canonical P D E Sfun sLoc Work hR hC hAH hS hβ₁ hβ₁' hβ₁₂ hβ₂ hβ₂' hγ₁ hγ
      hV₁ hV₂ hV₁γ hV₂γ hV₁c hV₂c hU₁c hU₂c hV₁K hV₂K hU₁ hU₂ hshell hcomp hatt₁ hatt₂ G hworkI hκc
      hratio hcan hmodI (ρ := p₀ / 4) (by positivity)
  set Cw' := max Cw 1 with hCw'
  set Cs' := max Cs 1 with hCs'
  have hCw'0 : 0 < Cw' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hCs'0 : 0 < Cs' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set N := max 0 (max (4 * Real.log (4 * Cw' / p₀) / aw) (Real.log (4 * Cs' / p₀) / as)) with hN
  have hN0 : 0 ≤ N := le_max_left _ _
  set η₀ := min (1 / 64) (min (2 * ρm) ((64 : ℝ) ^ (-(N + 1)))) with hη₀
  have hη₀pos : 0 < η₀ :=
    lt_min (by norm_num) (lt_min (by positivity) (Real.rpow_pos_of_pos (by norm_num) _))
  refine ⟨ℓ₀, K₁, Cm₁, K₂, Cm₂, δ₀, η₀, ρm, hℓ₀, hδ₀, hη₀pos, hρm, fun δ hδ => ?_⟩
  obtain ⟨W₁, W₂, h1, h2, u, bad, hu1, hu2, hbad, hrest⟩ := hmain δ hδ
  refine ⟨W₁, W₂, h1, h2, u, hu1, hu2, fun η hη0 hηη₀ J hJW hJG hJcard => ?_⟩
  have hη64 : η < 1 / 64 := hηη₀.trans_le (min_le_left _ _)
  have hηρ : η < 2 * ρm := hηη₀.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hηN : η < (64 : ℝ) ^ (-(N + 1)) := hηη₀.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hsmall : ∀ j ∈ HigherDimLQGMetric.scaleWin η R, (64 : ℝ) ^ j / 2 ≤ ρm * R := by
    intro j hj
    have hup : (64 : ℝ) ^ j ≤ η * R := hj.2
    have : η * R ≤ 2 * ρm * R := mul_le_mul_of_nonneg_right hηρ.le hR.le
    linarith
  obtain ⟨bad', hbad', hincl⟩ := hrest η hη0 hη64 hsmall J hJW hJG hJcard
  refine ⟨bad ∪ bad', ?_, fun ω hω => ?_⟩
  · have hWlong : N < ((HigherDimLQGMetric.scaleWin η R).ncard : ℝ) := scaleWin_long hη0 hη64 hR hηN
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
    have hs : Cs * Real.exp (-as * (HigherDimLQGMetric.scaleWin η R).ncard) ≤ p₀ / 4 := by
      have e1 : Real.log (4 * Cs' / p₀) ≤ as * (HigherDimLQGMetric.scaleWin η R).ncard := by
        have : Real.log (4 * Cs' / p₀) / as ≤ N := (le_max_right _ _).trans (le_max_right _ _)
        rw [div_le_iff₀ has] at this
        nlinarith
      have e2 : Real.exp (-as * (HigherDimLQGMetric.scaleWin η R).ncard) ≤ p₀ / (4 * Cs') := by
        rw [show p₀ / (4 * Cs') = Real.exp (-Real.log (4 * Cs' / p₀)) by
          rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp]
        exact Real.exp_le_exp.mpr (by linarith)
      calc Cs * Real.exp (-as * (HigherDimLQGMetric.scaleWin η R).ncard)
          ≤ Cs' * Real.exp (-as * (HigherDimLQGMetric.scaleWin η R).ncard) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
        _ ≤ Cs' * (p₀ / (4 * Cs')) := mul_le_mul_of_nonneg_left e2 hCs'0.le
        _ = p₀ / 4 := by field_simp
    calc P (bad ∪ bad') ≤ P bad + P bad' := measure_union_le _ _
      _ ≤ (ENNReal.ofReal (p₀ / 4) + ENNReal.ofReal (p₀ / 4)) +
          (ENNReal.ofReal (p₀ / 4) + ENNReal.ofReal (p₀ / 4)) :=
          add_le_add hbad (hbad'.trans (add_le_add (ENNReal.ofReal_le_ofReal hw)
            (ENNReal.ofReal_le_ofReal hs)))
      _ = ENNReal.ofReal p₀ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  · rcases hincl hω with (hb | hb') | hd
    · exact Or.inl (Or.inl hb)
    · exact Or.inl (Or.inr hb')
    · exact Or.inr hd

/-- **SV-21.18's transfer fields in the backward prover's parameterization**: with
menu accuracy `δ = ε^b` (`b ≥ 1`, the paper's `ε^{B₀+1}`) and window `Win(ε,R)`, the
rational menu pairs `W₁(ε) × W₂(ε)` have `≤ CM ε^{-Ecost}` elements, a threshold
`u(ε) ∈ [C/2, C)` is fixed, and near-maximal capped witnesses lie in the visited
menu-data event outside real probability `p₀` — the `hmenu`, `htransfer`, `hbad`
(`p₀ = p_*/4`) of `s21B_transferCountData_of_steps_ae`. -/
theorem s21_transfer_fields {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D E : Ω → LSCMetric (Space d)) (Sfun : ℝ → Ω → ℝ)
    (sLoc : ℝ → Space d → Ω → ℝ) (Work : Ω → Space d → ℤ → Prop)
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
    (hshell : S18ShellCrossingQuantileInput P (fun ω => (E ω).toExtMetric) (Sfun R))
    (hcomp : ∀ᵐ ω ∂P, ∀ x y,
      (E ω).toExtMetric (x, y) ≤ ENNReal.ofReal C * (D ω).toExtMetric (x, y))
    (hatt₁ : S18LocalCoreAttachmentInput P (fun ω => (E ω).toExtMetric) U₁ (Sfun R)
      (fun ω x => S21GoodContact (D ω).toExtMetric (E ω).toExtMetric
        (cappedConstraint 0 R) V₁ C x))
    (hatt₂ : S18LocalCoreAttachmentInput P (fun ω => (E ω).toExtMetric) U₂ (Sfun R)
      (fun ω x => S21GoodContact (D ω).toExtMetric (E ω).toExtMetric
        (cappedConstraint 0 R) V₂ C x))
    (G : Set ℤ) (hworkI : S18WorkingLabelConcentrationInput P Work G)
    {κc outerRatio : ℝ} (hκc : 0 ≤ κc) (hratio : 1 < outerRatio)
    (hcan : S21CanonicalSlackDensity P (fun ω => (E ω).toExtMetric) sLoc Sfun C (C / 2) κc
      outerRatio AH)
    (hmodI : S21InternalModulusInput P (fun ω => (D ω).toExtMetric) (Sfun R) R)
    {p₀ b : ℝ} (hp₀ : 0 < p₀) (hb : 1 ≤ b) :
    ∃ (εMax CM Ecost ℓ₀ ρm : ℝ) (W₁ W₂ : ℝ → Finset (Fin d → ℚ)) (u : ℝ → ℝ), 0 < εMax ∧ 0 < ℓ₀ ∧
      0 < ρm ∧
      ∀ ε ∈ Ioo 0 εMax,
        (((W₁ ε ×ˢ W₂ ε).card : ℕ) : ℝ) ≤ CM * ε ^ (-Ecost) ∧ C / 2 ≤ u ε ∧ u ε < C ∧
        ∀ J : Set ℤ, J ⊆ HigherDimLQGMetric.scaleWin ε R → J ⊆ G →
          (1 / 4 : ℝ) * (HigherDimLQGMetric.scaleWin ε R).ncard < J.ncard →
          ∃ B : Set Ω, P.real B ≤ p₀ ∧
            {ω | CappedWitness (D ω).toExtMetric (E ω).toExtMetric 0 R (u ε) (Sfun R ω) AH} ⊆
              B ∪
            {ω | S21VisitedMenuDataFar (D ω).toExtMetric (E ω).toExtMetric (fun r z => sLoc r z ω)
              (Work ω) R C (Sfun R ω) (ε ^ b / 16) ℓ₀ AH ρm J V₁ V₂ U₁ U₂
              (HigherDimLFPP.ratPt '' (W₁ ε : Set (Fin d → ℚ)))
              (HigherDimLFPP.ratPt '' (W₂ ε : Set (Fin d → ℚ)))}    := by
  obtain ⟨ℓ₀, K₁, Cm₁, K₂, Cm₂, δ₀, η₀, ρm, hℓ₀, hδ₀, hη₀, hρm, hmain⟩ :=
    s21_visited_transfer_small P D E Sfun sLoc Work hR hC hAH hS hβ₁ hβ₁' hβ₁₂ hβ₂ hβ₂' hγ₁ hγ
      hV₁ hV₂ hV₁γ hV₂γ hV₁c hV₂c hU₁c hU₂c hV₁K hV₂K hU₁ hU₂ hshell hcomp hatt₁ hatt₂ G hworkI hκc
      hratio hcan hmodI hp₀
  choose! W₁ W₂ hW₁ hW₂ u hu1 hu2 hrest using hmain
  set εMax := min (1 / 2) (min δ₀ η₀) with hεMax
  have hεMax0 : 0 < εMax := lt_min (by norm_num) (lt_min hδ₀ hη₀)
  refine ⟨εMax, |Cm₁| * |Cm₂| * 16 ^ (K₁ + K₂), b * (K₁ + K₂), ℓ₀, ρm, fun ε => W₁ (ε ^ b),
    fun ε => W₂ (ε ^ b), fun ε => u (ε ^ b), hεMax0, hℓ₀, hρm, fun ε hε => ?_⟩
  have hε0 : 0 < ε := hε.1
  have hε1 : ε < 1 := hε.2.trans_le ((min_le_left _ _).trans (by norm_num))
  have hεb : ε ^ b ≤ ε := by
    calc ε ^ b ≤ ε ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hε0 hε1.le hb
      _ = ε := Real.rpow_one ε
  have hδ : ε ^ b ∈ Ioo 0 δ₀ := ⟨Real.rpow_pos_of_pos hε0 _,
    hεb.trans_lt (hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _)))⟩
  have hη : ε < η₀ := hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨?_, hu1 _ hδ, hu2 _ hδ, fun J hJW hJG hJcard => ?_⟩
  · -- the menu count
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
  · obtain ⟨B, hB, hincl⟩ := hrest _ hδ ε hε0 hη J hJW hJG hJcard
    exact ⟨B, ENNReal.toReal_le_of_le_ofReal hp₀.le hB, hincl⟩

end PositiveQMetric

#print axioms PositiveQMetric.s21_visited_mass_environment_far
#print axioms PositiveQMetric.s21_visited_mass_of_menu_data_far
#print axioms PositiveQMetric.s21_visited_mass_of_menu_endpoint_far
#print axioms PositiveQMetric.s21_visited_event_of_inputs_far
#print axioms PositiveQMetric.s21_visited_transfer_canonical
#print axioms PositiveQMetric.s21_visited_transfer_small
#print axioms PositiveQMetric.s21_transfer_fields

namespace PositiveQMetric

/-- **The modulus input from a tight random Hölder constant** (Lemma 2.6 form): if
`D_K(x,y) ≤ X(ω) · cr(x−y)^β · S(ω)` on `K_{0,R}` for a random `X` with `P(X ≥ t) → 0`
(for every `ζ` some `t` with `P(X ≥ t) ≤ ζ`), then `S21InternalModulusInput` holds. -/
theorem s21_modulus_of_holder {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (D : Ω → ExtMetric (Space d)) (S : Ω → ℝ) (hS : ∀ ω, 0 < S ω) {R β : ℝ} (hR : 0 < R)
    (hβ : 0 < β) (X : Ω → ℝ)
    (hhol : ∀ ω, ∀ x y : cappedConstraint (0 : Space d) R,
      (D ω).internal (cappedConstraint (0 : Space d) R) (x, y) ≤
        ENNReal.ofReal (X ω * cubicalRadius ((x : Space d) - (y : Space d)) ^ β * S ω))
    (htight : ∀ ζ : ℝ, 0 < ζ → ∃ t : ℝ, 0 < t ∧ P {ω | t ≤ X ω} ≤ ENNReal.ofReal ζ) :
    S21InternalModulusInput P D S R := by
  intro ℓ hℓ ζ hζ
  obtain ⟨t, ht, hP⟩ := htight ζ hζ
  -- choose `ρm` with `t (2ρm R)^β < ℓ/4`
  set δ := (ℓ / (8 * t)) ^ (1 / β) with hδ
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
  have hδβ : δ ^ β = ℓ / (8 * t) := by
    rw [hδ, ← Real.rpow_mul (by positivity), one_div_mul_cancel hβ.ne', Real.rpow_one]
  refine ⟨δ / (2 * R), by positivity, (measure_mono ?_).trans hP⟩
  intro ω hω
  simp only [Set.mem_setOf_eq] at hω ⊢
  by_contra hlt
  push_neg at hlt
  apply hω
  intro x y hxy
  have hxy' : cubicalRadius ((x : Space d) - (y : Space d)) ≤ δ := by
    have : 2 * (δ / (2 * R)) * R = δ := by field_simp
    linarith
  have hcr0 : 0 ≤ cubicalRadius ((x : Space d) - (y : Space d)) := norm_nonneg _
  have hpow : cubicalRadius ((x : Space d) - (y : Space d)) ^ β ≤ δ ^ β :=
    Real.rpow_le_rpow hcr0 hxy' hβ.le
  have hX0 : X ω < t := hlt
  refine lt_of_le_of_lt (hhol ω x y) ?_
  have hS0 := hS ω
  rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  by_cases hXn : X ω ≤ 0
  · have : X ω * cubicalRadius ((x : Space d) - (y : Space d)) ^ β * S ω ≤ 0 := by
      have h1 : 0 ≤ cubicalRadius ((x : Space d) - (y : Space d)) ^ β := by positivity
      nlinarith [mul_nonneg h1 hS0.le]
    have : 0 < ℓ * S ω / 4 := by positivity
    linarith
  · push_neg at hXn
    calc X ω * cubicalRadius ((x : Space d) - (y : Space d)) ^ β * S ω
        ≤ t * δ ^ β * S ω := by gcongr
      _ = ℓ / 8 * S ω := by rw [hδβ]; field_simp
      _ < ℓ * S ω / 4 := by nlinarith

end PositiveQMetric

#print axioms PositiveQMetric.s21_modulus_of_holder
