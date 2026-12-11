import PositiveQMetric.S21.VisitedEndpoint

/-!
# SV-21.6 + SV-21.9 at the event level

Blueprint SV-21.9: "On the common good environment and an endpoint problem
(13.38), there is … a random visited set … The common environment failure has
probability at most a prescribed `ρ>0`, independently of the menu pair."

`s21_visited_event_of_inputs`: from S18's named inputs (Lemma 13.2's canonical
shell-crossing quantiles, the core-attachment input for the competitor's good
contacts, Lemma 2.9's working-label concentration) and SV-21.3's good-time span
envelope: for every `ρ > 0` there are a separation `ℓ₀ > 0`, menu exponents and
`δ₀ > 0` such that for every `δ < δ₀` there are deterministic rational menus of
size `≤ C(δ/16)^{-K}`, a threshold `u ∈ [C/2, C)` and a failure set of
probability `≤ ρ` outside which, on the working-label environment (failure
`≤ Cw e^{-aw|J|} + Cs e^{-as|Win|}`), every capped witness at `u` gives a menu
pair, its arclength minimizer between the endpoint sets, of length in
`[ℓ₀S, A_H S]`, and working labels with disjoint visit intervals and unit mass
`> 7L/(48A_H)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

/-- The SV-21.9 visited conclusion for one realization. -/
def S21VisitedMenuData {d : ℕ} (A B : ExtMetric (Space d)) (sLoc : ℝ → Space d → ℝ)
    (Work : Space d → ℤ → Prop) (R C S η ℓ₀ AH : ℝ) (J : Set ℤ)
    (V₁ V₂ U₁ U₂ M₁ M₂ : Set (Space d)) : Prop :=
  ∃ q₁ ∈ M₁, ∃ q₂ ∈ M₂, ∃ (L : ℝ) (Q : ℝ → cappedConstraint (0 : Space d) R),
    ℓ₀ * S ≤ L ∧ L ≤ AH * S ∧
    (Q 0 : Space d) ∈ s21EndpointSet B V₁ U₁ q₁ (η * S) ∧
    (Q L : Space d) ∈ s21EndpointSet B V₂ U₂ q₂ (η * S) ∧
    ConstrainedGeodesic A (cappedConstraint 0 R) Q 0 L ∧
    HasUnitSpeedOn (A.pt ∘ fun t => (Q t : Space d)) (Icc 0 L) ∧
    ∃ F : Finset (ℤ × Space d), (∀ i ∈ F, i.1 ∈ J ∧ Work i.2 i.1) ∧
      (∀ i ∈ F, ∀ i' ∈ F, i ≠ i' →
        Disjoint (Icc (sInf (s21VisitSet (fun t => (Q t : Space d)) L ((64 : ℝ) ^ i.1) i.2))
            (sSup (s21VisitSet (fun t => (Q t : Space d)) L ((64 : ℝ) ^ i.1) i.2)))
          (Icc (sInf (s21VisitSet (fun t => (Q t : Space d)) L ((64 : ℝ) ^ i'.1) i'.2))
            (sSup (s21VisitSet (fun t => (Q t : Space d)) L ((64 : ℝ) ^ i'.1) i'.2)))) ∧
      7 * L / (48 * AH) < ∑ i ∈ F, sLoc ((64 : ℝ) ^ i.1) i.2

/-- **SV-21.6 + SV-21.9, event level.** -/
theorem s21_visited_event_of_inputs {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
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
        ∀ (J : Set ℤ), {ω | CappedWitness (D ω).toExtMetric (E ω).toExtMetric 0 R u (S ω) AH} ⊆
          bad ∪ {ω | ¬ S21VisitedMassProperty (D ω).toExtMetric (E ω).toExtMetric
              (fun r z => sLoc r z ω) (Work ω) R C AH J} ∪
            {ω | S21VisitedMenuData (D ω).toExtMetric (E ω).toExtMetric (fun r z => sLoc r z ω)
              (Work ω) R C (S ω) (δ / 16) ℓ₀ AH J V₁ V₂ U₁ U₂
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
  · intro J ω hω
    by_cases hb : ω ∈ Bc ∪ (A₁ ∪ A₂)
    · exact Or.inl (Or.inl hb)
    by_cases hv : S21VisitedMassProperty (D ω).toExtMetric (E ω).toExtMetric
        (fun r z => sLoc r z ω) (Work ω) R C AH J
    swap
    · exact Or.inl (Or.inr hv)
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
    exact s21_visited_mass_of_menu_endpoint (D ω) (E ω) (fun r z => sLoc r z ω) (Work ω) J hC
      (hS ω) hℓ₀ hδ0.le (by linarith) hV₁c hV₂c hU₁c hU₂c hV₁K hV₂K hc1 hdata hv

end PositiveQMetric

#print axioms PositiveQMetric.s21_visited_event_of_inputs
