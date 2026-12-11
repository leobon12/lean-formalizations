import PositiveQMetric.S21.T21R5Sa

/-!
# R1′ (QAUDIT-9 §G2.2; ruling Q39): the transfer-count consumer on the bin data with the minimizer

Task R5-F3Bundle, helper file. R1′ (T4a's repair, adopted by Q39) requires the output map `hmap`
only on `T21R5SaBinDataM` (`S21/T21R5Sa.lean:247`): T21-R5c's full bin data plus the conjunct
`L = D[K](K₁,K₂)` (the curve is the attained minimizer of (13.38)) and the location of each label's
good time in the middle shell `{r₁ < ‖·‖_∞ < r₂}`. Since the premise of `hmap` grows, a bundle with
R1′ asks **less** than `T21R5InputR3`, so the consumer `t21r5_transferCountDataR3` cannot be reused
through a bridge `→ T21R5InputR3`; its transfer chain must hand `hmap` the stronger data. The
transfer already builds it (`t21r5sa_visited_mass_of_menu_data_shellM`); this file keeps it along
the chain. Every theorem below is a copy of a landed one with the event changed (diffs in the
report `planning/reports/R5-F3Bundle.md`):

* `T21R5VisitedMenuDataShellM` (copy of `T21R5VisitedMenuDataShell`, `S21/T21R5.lean:343`) and
  `t21r5r4_visited_mass_of_menu_endpoint_shellM` (copy of
  `t21r5_visited_mass_of_menu_endpoint_shell`, `S21/T21R5.lean:977`): the visited menu data with
  `L = D[K](K₁,K₂)` and the middle-shell location;
* `T21R5cShellNMM` (copy of `T21R5cShellNM`, `S21/T21R5c.lean:78`);
* `t21r5r4_visited_event_shell`, `t21r5r4_transfer_fields_shell`,
  `t21r5r4_transferCountData_assembled` (copies of the `t21r5r3_` versions, `S21/T21R5R3.lean`),
  `t21r5r4_visited_bin_data` (copy of `t21r5c_visited_bin_data`, producing `T21R5SaBinDataM`);
* `T21R5InputR3M`: `T21R5InputR3` with R1′ only (the quantifier gains the shell radii
  `γ₁ < r₁ < r₂ < γ₂`, `hmap`'s premise is `T21R5SaBinDataM`);
* `t21r5_transferCountDataR3M`: `t21r5_transferCountDataR3`'s conclusion from `T21R5InputR3M`
  (the transfer's shell is `r₁ = γ₁ + (γ₂−γ₁)/4`, `r₂ = γ₂ − (γ₂−γ₁)/4`);
* `t21r5_inputR3M_of_R3`: `T21R5InputR3 → T21R5InputR3M` (R3M asks less).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly HigherDimLQGMetric S15 LQGMetric.MetricGeometry

/-! ### The visited menu data with the minimizer and the middle shell -/

/-- **`T21R5VisitedMenuDataShell` with the minimizer and the middle shell** (R1′): verbatim, plus
`L = D[K](K₁,K₂)` for the endpoint sets of `q₁, q₂` and, at each label's good time,
`r₁ < ‖Q t‖_∞ < r₂`. -/
def T21R5VisitedMenuDataShellM {d : ℕ} (A B : ExtMetric (Space d)) (sLoc : ℝ → Space d → ℝ)
    (Work : Space d → ℤ → Prop) (R C S η ℓ₀ AH ρ r₁ r₂ : ℝ) (J : Set ℤ)
    (V₁ V₂ U₁ U₂ M₁ M₂ : Set (Space d)) : Prop :=
  ∃ q₁ ∈ M₁, ∃ q₂ ∈ M₂, ∃ (L : ℝ) (Q : ℝ → cappedConstraint (0 : Space d) R),
    ℓ₀ * S ≤ L ∧ L ≤ AH * S ∧
    L = (s21SetDist A (cappedConstraint 0 R) (s21EndpointSet B V₁ U₁ q₁ (η * S))
      (s21EndpointSet B V₂ U₂ q₂ (η * S))).toReal ∧
    (Q 0 : Space d) ∈ s21EndpointSet B V₁ U₁ q₁ (η * S) ∧
    (Q L : Space d) ∈ s21EndpointSet B V₂ U₂ q₂ (η * S) ∧
    ConstrainedGeodesic A (cappedConstraint 0 R) Q 0 L ∧
    HasUnitSpeedOn (A.pt ∘ fun t => (Q t : Space d)) (Icc 0 L) ∧
    ContinuousOn (fun t => (Q t : Space d)) (Icc 0 L) ∧
    ∃ F : Finset (ℤ × Space d), (∀ i ∈ F, i.1 ∈ J ∧ Work i.2 i.1) ∧
      (∀ i ∈ F, ∀ i' ∈ F, i ≠ i' →
        Disjoint (Icc (sInf (s21VisitSet (fun t => (Q t : Space d)) L ((64 : ℝ) ^ i.1) i.2))
            (sSup (s21VisitSet (fun t => (Q t : Space d)) L ((64 : ℝ) ^ i.1) i.2)))
          (Icc (sInf (s21VisitSet (fun t => (Q t : Space d)) L ((64 : ℝ) ^ i'.1) i'.2))
            (sSup (s21VisitSet (fun t => (Q t : Space d)) L ((64 : ℝ) ^ i'.1) i'.2)))) ∧
      7 * (ℓ₀ * S) / (48 * AH) < ∑ i ∈ F, sLoc ((64 : ℝ) ^ i.1) i.2 ∧
      (∀ i ∈ F, ∃ t ∈ Icc 0 L,
        S21GoodTime B (cappedConstraint (0 : Space d) R) Q L C (C / 2) t ∧
        2 * ρ * R < cubicalRadius ((Q t : Space d) - (Q 0 : Space d)) ∧
        2 * ρ * R < cubicalRadius ((Q t : Space d) - (Q L : Space d)) ∧
        r₁ < cubicalRadius ((Q t : Space d) - 0) ∧ cubicalRadius ((Q t : Space d) - 0) < r₂ ∧
        cubicalRadius ((Q t : Space d) - i.2) < (64 : ℝ) ^ i.1 / 2)

/-- The new data refine the old (`T21R5VisitedMenuDataShellM → T21R5VisitedMenuDataShell`). -/
theorem t21r5r4_menuDataShell_of_M {d : ℕ} {A B : ExtMetric (Space d)} {sLoc : ℝ → Space d → ℝ}
    {Work : Space d → ℤ → Prop} {R C S η ℓ₀ AH ρ r₁ r₂ : ℝ} {J : Set ℤ}
    {V₁ V₂ U₁ U₂ M₁ M₂ : Set (Space d)}
    (h : T21R5VisitedMenuDataShellM A B sLoc Work R C S η ℓ₀ AH ρ r₁ r₂ J V₁ V₂ U₁ U₂ M₁ M₂) :
    T21R5VisitedMenuDataShell A B sLoc Work R C S η ℓ₀ AH ρ J V₁ V₂ U₁ U₂ M₁ M₂ := by
  obtain ⟨q₁, hq₁, q₂, hq₂, L, Q, h1, h2, -, h3, h4, h5, h6, h7, F, hF1, hF2, hF3, hF4⟩ := h
  refine ⟨q₁, hq₁, q₂, hq₂, L, Q, h1, h2, h3, h4, h5, h6, h7, F, hF1, hF2, hF3, fun i hi => ?_⟩
  obtain ⟨t, ht, k1, k2, k3, -, -, k4⟩ := hF4 i hi
  exact ⟨t, ht, k1, k2, k3, k4⟩

/-- **Copy of `t21r5_visited_mass_of_menu_endpoint_shell`** (`S21/T21R5.lean:977`) through
`t21r5sa_visited_mass_of_menu_data_shellM`, keeping `L = D[K](K₁,K₂)` and the middle shell. -/
theorem t21r5r4_visited_mass_of_menu_endpoint_shellM {d : ℕ} (A B : LSCMetric (Space d))
    (sLoc : ℝ → Space d → ℝ) (Work : Space d → ℤ → Prop)
    {R C S η δ ℓ₀ ℓ₁ ℓ' AH ρ r₁ r₂ : ℝ} (J : Set ℤ)
    (hC : 0 < C) (hS : 0 < S) (hAH : 0 < AH) (hℓ₀ : 0 < ℓ₀) (hδ0 : 0 ≤ δ)
    (hδ : 320 * δ ≤ C * ℓ₁) (hℓ'₀ : ℓ' ≤ ℓ₀) (hℓ'₁ : ℓ' ≤ 2 * ℓ₁) (hr : r₁ < r₂)
    (hρR : 0 ≤ ρ * R)
    {V₁ V₂ U₁ U₂ M₁ M₂ : Set (Space d)} (hV₁c : IsCompact V₁) (hV₂c : IsCompact V₂)
    (hU₁c : IsCompact U₁) (hU₂c : IsCompact U₂)
    (hV₁K : V₁ ⊆ cappedConstraint 0 R) (hV₂K : V₂ ⊆ cappedConstraint 0 R)
    (hV₁r : ∀ x ∈ V₁, cubicalRadius (x - 0) + 2 * ρ * R < r₁)
    (hV₂r : ∀ x ∈ V₂, r₂ + 2 * ρ * R < cubicalRadius (x - 0))
    (hcross : ∀ x y : Space d, cubicalRadius (x - 0) ≤ r₁ → r₂ ≤ cubicalRadius (y - 0) →
      ENNReal.ofReal (ℓ₁ * S) ≤ A.toExtMetric (x, y))
    (hcomp : ∀ x y, B.toExtMetric (x, y) ≤ ENNReal.ofReal C * A.toExtMetric (x, y))
    (hdata : S21MenuEndpointData A.toExtMetric B.toExtMetric (cappedConstraint 0 R) V₁ V₂ U₁ U₂
      M₁ M₂ C S η δ ℓ₀ AH)
    (hvis : T21R5VisitedMassPropertyShell A.toExtMetric B.toExtMetric sLoc Work R C AH J
      (AH * S) ρ) :
    T21R5VisitedMenuDataShellM A.toExtMetric B.toExtMetric sLoc Work R C S η ℓ' AH ρ r₁ r₂ J
      V₁ V₂ U₁ U₂ M₁ M₂ := by
  obtain ⟨q₁, hq₁, q₂, hq₂, hlow, hup, hdisp⟩ := hdata
  have hK₁ := (s21EndpointSet_isCompact_of_compact B hV₁c hU₁c q₁ (η * S)).isClosed
  have hK₂ := (s21EndpointSet_isCompact_of_compact B hV₂c hU₂c q₂ (η * S)).isClosed
  have hs₁ : s21EndpointSet B.toExtMetric V₁ U₁ q₁ (η * S) ⊆ V₁ := s21EndpointSet_subset _ _ _ _ _
  have hs₂ : s21EndpointSet B.toExtMetric V₂ U₂ q₂ (η * S) ⊆ V₂ := s21EndpointSet_subset _ _ _ _ _
  obtain ⟨L, Q, h1, h2, hL, h3, h4, h5, h6, h7, F, hF1, hF2, hF3, hF4⟩ :=
    t21r5sa_visited_mass_of_menu_data_shellM A B.toExtMetric sLoc Work J hC hS hAH hℓ₀ hδ0 hδ
      hℓ'₀ hℓ'₁ hr hρR hK₁ hK₂ (hs₁.trans hV₁K) (hs₂.trans hV₂K) (fun x hx => hV₁r x (hs₁ hx))
      (fun x hx => hV₂r x (hs₂ hx)) hcross hcomp hlow hup hdisp hvis
  exact ⟨q₁, hq₁, q₂, hq₂, L, Q, h1, h2, hL, h3, h4, h5, h6, h7, F, hF1, hF2, hF3, hF4⟩

/-- **`T21R5cShellNM` with the minimizer and the middle shell** (copy, `S21/T21R5c.lean:78`):
the visited menu data is `T21R5VisitedMenuDataShellM` at the shell `(r₁, r₂)`. -/
def T21R5cShellNMM {d : ℕ} (A B : ExtMetric (Space d)) (sLoc : ℝ → Space d → ℝ)
    (Work : Space d → ℤ → Prop) (R C S η δ ℓ₀ AH ρ r₁ r₂ : ℝ) (J : Set ℤ)
    (V₁ V₂ U₁ U₂ M₁ M₂ : Set (Space d)) : Prop :=
  ∃ q₁ ∈ M₁, ∃ q₂ ∈ M₂,
    (∀ x y, B (x, y) ≤ ENNReal.ofReal C * A (x, y)) ∧
    s21SetDist A (cappedConstraint 0 R) (s21EndpointSet B V₁ U₁ q₁ (η * S))
        (s21EndpointSet B V₂ U₂ q₂ (η * S)) ≤ ENNReal.ofReal (AH * S) ∧
    ENNReal.ofReal (C * (s21SetDist A (cappedConstraint 0 R) (s21EndpointSet B V₁ U₁ q₁ (η * S))
        (s21EndpointSet B V₂ U₂ q₂ (η * S))).toReal - δ * S) ≤
      s21SetDist B (cappedConstraint 0 R) (s21EndpointSet B V₁ U₁ q₁ (η * S))
        (s21EndpointSet B V₂ U₂ q₂ (η * S)) ∧
    T21R5VisitedMenuDataShellM A B sLoc Work R C S η ℓ₀ AH ρ r₁ r₂ J V₁ V₂ U₁ U₂ {q₁} {q₂}

/-! ### The transfer chain on the event with the minimizer (copies of R3's) -/

/-- **Copy of `t21r5r3_visited_event_shell`** (`S21/T21R5R3.lean:51`) on the event
`T21R5cShellNMM` at the transfer's middle shell `r₁ = γ₁R + (γ₂R−γ₁R)/4`, `r₂ = γ₂R − (γ₂R−γ₁R)/4`;
the only changed line is the last, through `t21r5r4_visited_mass_of_menu_endpoint_shellM`. -/
theorem t21r5r4_visited_event_shell {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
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
            {ω | T21R5cShellNMM (D ω).toExtMetric (E ω).toExtMetric
              (fun r z => sLoc r z ω) (Work ω) R C (S ω) (δ / 16) δ ℓ₀ AH ρm
              (γ₁ * R + (γ₂ * R - γ₁ * R) / 4) (γ₂ * R - (γ₂ * R - γ₁ * R) / 4) J V₁ V₂ U₁ U₂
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
    obtain ⟨q₁, hq₁, q₂, hq₂, hlo, hup, hdisp⟩ := hdata
    exact ⟨q₁, hq₁, q₂, hq₂, hc1, hup, hdisp,
      t21r5r4_visited_mass_of_menu_endpoint_shellM (D ω) (E ω) (fun r z => sLoc r z ω) (Work ω)
      J hC (hS ω) hAH hℓ₀ hδ0.le (by linarith) (min_le_left _ _) (min_le_right _ _) hr hρR
      hV₁c hV₂c hU₁c hU₂c hV₁K hV₂K hV₁r hV₂r hcross hc1
      ⟨q₁, Set.mem_singleton q₁, q₂, Set.mem_singleton q₂, hlo, hup, hdisp⟩ hv⟩

/-- **Copy of `t21r5r3_transfer_fields_shell`** (`S21/T21R5R3.lean:192`) on the event
`T21R5cShellNMM` at the transfer's middle shell (proof verbatim, through
`t21r5r4_visited_event_shell`). -/
theorem t21r5r4_transfer_fields_shell {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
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
            {ω | T21R5cShellNMM (D ω).toExtMetric (E ω).toExtMetric (fun r z => sLoc r z ω)
              (Work ω) R C (Sfun R ω) (ε ^ b / 16) (ε ^ b) ℓ₀ AH ρm
              (γ₁ * R + (γ₂ * R - γ₁ * R) / 4) (γ₂ * R - (γ₂ * R - γ₁ * R) / 4) J V₁ V₂ U₁ U₂
              (HigherDimLFPP.ratPt '' (W₁ ε : Set (Fin d → ℚ)))
              (HigherDimLFPP.ratPt '' (W₂ ε : Set (Fin d → ℚ)))} := by
  obtain ⟨ℓ₀, ρm, K₁, Cm₁, K₂, Cm₂, δ₀, hℓ₀, hρm, hδ₀, hmain⟩ := t21r5r4_visited_event_shell P D E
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

/-- **Copy of `t21r5c_visited_bin_data`** (`S21/T21R5c.lean:146`) on `T21R5cShellNMM`: the
bin data with the minimizer, `T21R5SaBinDataM`. -/
theorem t21r5r4_visited_bin_data (p : Parameters) (hQ : 0 ≤ Q p) (D E : ExtMetric (Space p.d))
    (g : Distribution p.d) (Work : Space p.d → ℤ → Prop)
    {C ε κ lam a ρm η δ ℓ₀ AH θ₀ CB r₁ r₂ : ℝ} (J : Set ℤ) {V₁ V₂ U₁ U₂ : Set (Space p.d)}
    (W₁ W₂ : Finset (Fin p.d → ℚ))
    (hC : 0 < C) (hε : 0 < ε) (hεe : ε ≤ Real.exp (-1)) (hκ : 0 < κ) (hlam : 1 < lam)
    (ha : 0 < a) (hℓ₀ : 0 < ℓ₀) (hAH : 0 < AH) (hθ₀ : 0 ≤ θ₀) (hCB : 0 < CB)
    (hCE : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y))
    (hJ : J ⊆ HigherDimLQGMetric.scaleWin ε 1) (hρm : 3 * ε * lam ≤ ρm)
    (habsorb : AH / (a / C * (κ / (C - C / 2 + κ))) * (3 / ρm) ^
        (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam)) *
        ε ^ (Real.log (κ / (C - C / 2 + κ))⁻¹ / (2 * Real.log lam)) ≤ ε ^ θ₀)
    (hlow : g ∉ {g | ∃ r : ℝ, ε ^ 2 ≤ r ∧ r ≤ 1 ∧ ∃ z : Space p.d, cubicalRadius z ≤ 5 ∧
          s21Unit p r z g < r ^ (p.ξ.1 * Q p) * ε ^ (p.ξ.1 * (2 * p.d + 6)) * s21Unit p 1 0 g})
    (henv : S21UpperEnv p E g Work C κ lam a ρm J)
    (hgrid : ∀ z j, Work z j → z ∈ (gridIndex p.d (⌈4 / ((64 : ℝ) ^ j / 4)⌉₊ + 1)).image
      (gridPoint ((64 : ℝ) ^ j / 4)))
    (hcount : ((s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6)) θ₀ ε).card : ℝ) ≤
      CB * (Real.log ε⁻¹) ^ (2 : ℕ))
    (hvmd : T21R5cShellNMM D E (fun r z => s21Unit p r z g) Work 1 C (s21Unit p 1 0 g) η δ ℓ₀
      AH ρm r₁ r₂ J V₁ V₂ U₁ U₂ (HigherDimLFPP.ratPt '' (W₁ : Set (Fin p.d → ℚ)))
      (HigherDimLFPP.ratPt '' (W₂ : Set (Fin p.d → ℚ)))) :
    ∃ e ∈ W₁ ×ˢ W₂, ∃ b ∈ s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6)) θ₀ ε,
      ∃ V ⊆ s21BinUniverse p.d b,
        7 * ℓ₀ / (48 * AH) * s21Unit p 1 0 g / (2 * s21Unit p 1 0 g * CB) /
            (Real.log ε⁻¹) ^ 2 ≤ (V.card : ℝ) * (2 : ℝ)⁻¹ ^ b.1 ∧
        T21R5SaBinDataM p D E g Work C η δ ℓ₀ AH ρm r₁ r₂ J V₁ V₂ U₁ U₂ e b V := by
  classical
  obtain ⟨q₁, hq₁, q₂, hq₂, hcmp, hup, hdisp, hshell⟩ := hvmd
  obtain ⟨q₁', hq₁', q₂', hq₂', L, Qp, hL1, hL2, hLeq, hQ0, hQL, hgeo, hunit, hcont, F, hF1, hF2,
    hF3, hF4M⟩ := hshell
  have hF4 : ∀ i ∈ F, ∃ t ∈ Icc 0 L,
      S21GoodTime E (cappedConstraint (0 : Space p.d) 1) Qp L C (C / 2) t ∧
      2 * ρm * 1 < cubicalRadius ((Qp t : Space p.d) - (Qp 0 : Space p.d)) ∧
      2 * ρm * 1 < cubicalRadius ((Qp t : Space p.d) - (Qp L : Space p.d)) ∧
      cubicalRadius ((Qp t : Space p.d) - i.2) < (64 : ℝ) ^ i.1 / 2 := fun i hi => by
    obtain ⟨t, ht, k1, k2, k3, -, -, k4⟩ := hF4M i hi
    exact ⟨t, ht, k1, k2, k3, k4⟩
  rw [Set.mem_singleton_iff] at hq₁' hq₂'
  subst hq₁' hq₂'
  obtain ⟨v₁, hv₁, rfl⟩ := hq₁
  obtain ⟨v₂, hv₂, rfl⟩ := hq₂
  have hWfin := HigherDimLQGMetric.s4c_scaleWin_finite hε one_pos
  have hS : 0 < s21Unit p 1 0 g := s21Unit_pos p one_pos 0 g
  have hε1 : ε < 1 := lt_of_le_of_lt hεe (by
    have := Real.exp_lt_exp.mpr (show (-1 : ℝ) < 0 by norm_num); rwa [Real.exp_zero] at this)
  obtain ⟨b, hb, hvb, -⟩ := t21r5_class_bin_of_labels p hQ D E g Work J hC hε hεe hκ hlam ha hℓ₀ hAH
    hθ₀ hCE hJ hρm habsorb hlow henv Qp hL1 hL2 hgeo hunit hcont F hF1 hF3 hF4 hWfin
  rw [← s21Bins_eq hε] at hb hvb
  set cls : ℤ × Space p.d → ℕ × ℤ := fun i => (⌈Real.logb 2 (s21Unit p ((64 : ℝ) ^ i.1) i.2 g /
    s21Unit p 1 0 g)⁻¹⌉₊, i.1) with hcls
  set V := (F.filter (fun i => cls i = b)).image Prod.snd with hV
  have hVcard : V.card = (F.filter (fun i => cls i = b)).card :=
    s21_class_sites_card F cls (fun _ => rfl) b
  refine ⟨(v₁, v₂), Finset.mem_product.mpr ⟨hv₁, hv₂⟩, b, hb, V, ?_, ?_,
    ⟨hcmp, hup, hdisp, L, Qp, hL1, hL2, hLeq, hQ0, hQL, hgeo, hunit, hcont, F, hF1, hF2, hF4M, rfl⟩⟩
  · intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hiF, hib⟩ := Finset.mem_filter.mp hi
    have h2 : i.1 = b.2 := by rw [← hib]
    have := hgrid i.2 i.1 (hF1 i hiF).2
    simp only [s21BinUniverse]
    rw [← h2]; exact this
  · have hnb : 0 < (s21Bins (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6)) θ₀ ε).card :=
      Finset.card_pos.mpr ⟨b, hb⟩
    rw [hVcard]
    exact s21_class_v_bound (by positivity) hS hCB hε hε1 hnb hcount hvb


open Classical in
/-- **Copy of `t21r5r3_transferCountData_assembled`** (`S21/T21R5R3.lean:360`) on the event
`T21R5cShellNMM`, with the output map `hmap` required only on `T21R5SaBinDataM` (R1′). -/
theorem t21r5r4_transferCountData_assembled (p : Parameters) (hQ : 0 ≤ Q p) (Dc Ec : Rule p)
    (Work : Distribution p.d → Space p.d → ℤ → Prop)
    {C AH pStar κ lam a ρm ℓ₀ θ₀ p₀ η ηU εMax CM Ecost M α H K κ₂ r₁ r₂ : ℝ} {r k : ℕ}
    {V₁ V₂ U₁ U₂ : Set (Space p.d)}
    (W₁ W₂ : ℝ → Finset (Fin p.d → ℚ)) (uf δf Δf : ℝ → ℝ) (Jf : ℝ → Set ℤ)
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
        B ∪ {g | T21R5cShellNMM (Dc g).toExtMetric (Ec g).toExtMetric
          (fun r z => s21Unit p r z g) (Work g) 1 C (s21Unit p 1 0 g) (δf ε) (Δf ε) ℓ₀ AH ρm r₁ r₂
          (Jf ε)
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
      T21R5SaBinDataM p (Dc g).toExtMetric (Ec g).toExtMetric g (Work g) C (δf ε) (Δf ε) ℓ₀ AH ρm
        r₁ r₂ (Jf ε)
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
        B ∪ {g | T21R5cShellNMM (Dc g).toExtMetric (Ec g).toExtMetric
          (fun r z => s21Unit p r z g) (Work g) 1 C (s21Unit p 1 0 g) (δf ε) (Δf ε) ℓ₀ AH ρm r₁ r₂
          (Jf ε)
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
        T21R5SaBinDataM p (Dc g).toExtMetric (Ec g).toExtMetric g (Work g) C (δf ε) (Δf ε) ℓ₀ AH ρm
        r₁ r₂ (Jf ε)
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
    obtain ⟨e, he, b, hb, V, hVU, hvb, hdata⟩ := t21r5r4_visited_bin_data p hQ (Dc g).toExtMetric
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

/-! ### R1′ alone: the bundle and the consumer -/

open Classical in
/-- **R1′ alone: `T21R5InputR3M`.** Verbatim `T21R5InputR3` except: the quantifier of the step
part gains the middle-shell radii `γ₁ < r₁ < r₂ < γ₂` (QAUDIT-9 §G2.2), and the output map `hmap`
is required only on `T21R5SaBinDataM … ρm r₁ r₂ …` (T21-R5c's full bin data plus
`L = D[K](K₁,K₂)` and the labels' good times in the middle shell). -/
def T21R5InputR3M (p : Parameters) (Ecan Dcomp : Rule p) (C AH : ℝ) : Prop :=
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
    ∀ (ℓ₀ ρm Ecost r₁ r₂ : ℝ) (W₁ W₂ : ℝ → Finset (Fin p.d → ℚ)), 0 < ℓ₀ → 0 < ρm →
      γ₁ < r₁ → r₁ < r₂ → r₂ < γ₂ →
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

/-- **`t21r5_transferCountDataR3`'s conclusion from `T21R5InputR3M`** (copy of
`t21r5_transferCountDataR3`, `S21/T21R5R3.lean:636`): the transfer runs on `T21R5cShellNMM`
(`t21r5r4_transfer_fields_shell`), the step part is taken at the transfer's middle shell
`r₁ = γ₁ + (γ₂−γ₁)/4`, `r₂ = γ₂ − (γ₂−γ₁)/4`, and the assembly hands `hmap` the bin data with the
minimizer (`t21r5r4_transferCountData_assembled`). -/
theorem t21r5_transferCountDataR3M (p : Parameters) (Ecan Dcomp : Rule p) (hE : Strong p Ecan)
    {C AH pStar κc : ℝ} (hC : 0 < C) (hAH : 0 < AH) (hpStar : 0 < pStar) (hκc : 0 ≤ κc)
    (hcomp : ∀ᵐ g ∂normLGFLaw p.d, ∀ x y,
      (Ecan g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp g).toExtMetric (x, y))
    (hcan : S21CanonicalSlackDensity (normLGFLaw p.d) (fun ω => (Ecan ω).toExtMetric)
      (s21Unit p) (fun R g => s21Unit p R 0 g) C (C / 2) κc 64 AH)
    (hin : T21R5InputR3M p Ecan Dcomp C AH) :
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
  obtain ⟨ε₁, CM, Ecost, ℓ₀, ρm, W₁, W₂, uf, hε₁, hℓ₀, hρm, hTF, hTW⟩ := t21r5r4_transfer_fields_shell
    (normLGFLaw p.d) Dcomp Ecan (fun R g => s21Unit p R 0 g) (s21Unit p) one_pos hC hAH
    (fun g => s21Unit_pos p one_pos 0 g) hβ₁ hβ₁' hβ₁₂ hβ₂ hβ₂' hγ₁ hγ hV₁ hV₂ hV₁γ hV₂γ hV₁c hV₂c
    hU₁c hU₂c hV₁K hV₂K hU₁ hU₂ hshell hcomp
    hatt₁ hatt₂
    hκc (by norm_num : (1 : ℝ) < 64) hcan (p₀ := pStar / 8) (by positivity) hbexp
  obtain ⟨Work, G, Jf, εS, hεS, hdense, hJf, hgrid, henv, r, k, Ev, F, M, α, H, K, κ₂, hk, hα0,
    hα1, hK, hκ₂, hH, hγ', hdecay, hmap, hEv, hinv, hF, hshift⟩ :=
    hsteps ℓ₀ ρm Ecost (γ₁ * 1 + (γ₂ * 1 - γ₁ * 1) / 4) (γ₂ * 1 - (γ₂ * 1 - γ₁ * 1) / 4) W₁ W₂ hℓ₀
      hρm (by linarith) (by linarith) (by linarith)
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
  exact t21r5r4_transferCountData_assembled p hQ Dcomp Ecan Work W₁ W₂ uf (fun ε => ε ^ bexp / 16)
    (fun ε => ε ^ bexp)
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

/-- **R3M asks less than R3**: `T21R5InputR3` gives `T21R5InputR3M` (the shell radii are
ignored and `hmap`'s premise is weakened by `t21r5sa_binData_of_binDataM`). -/
theorem t21r5_inputR3M_of_R3 {p : Parameters} {Ecan Dcomp : Rule p} {C AH : ℝ}
    (h : T21R5InputR3 p Ecan Dcomp C AH) : T21R5InputR3M p Ecan Dcomp C AH := by
  obtain ⟨β₁, β₁', β₂, β₂', γ₁, γ₂, V₁, V₂, U₁, U₂, κ, lam, a, bexp, hβ₁, hβ₁', hβ₁₂, hβ₂, hβ₂',
    hγ₁, hγ, hV₁, hV₂, hV₁γ, hV₂γ, hV₁c, hV₂c, hU₁c, hU₂c, hV₁K, hV₂K, hU₁, hU₂, hbexp, hκ,
    hlam, ha, hatt₁, hatt₂, hsteps⟩ := h
  refine ⟨β₁, β₁', β₂, β₂', γ₁, γ₂, V₁, V₂, U₁, U₂, κ, lam, a, bexp, hβ₁, hβ₁', hβ₁₂, hβ₂, hβ₂',
    hγ₁, hγ, hV₁, hV₂, hV₁γ, hV₂γ, hV₁c, hV₂c, hU₁c, hU₂c, hV₁K, hV₂K, hU₁, hU₂, hbexp, hκ,
    hlam, ha, hatt₁, hatt₂, fun ℓ₀ ρm Ecost _ _ W₁ W₂ hℓ₀ hρm _ _ _ => ?_⟩
  obtain ⟨Work, G, Jf, εS, hεS, hdense, hJf, hgrid, henv, r, k, Ev, F, M, α, H, K, κ₂, hk, hα0,
    hα1, hK, hκ₂, hH, hγ', hdecay, hmap, hEv, hinv, hF, hshift⟩ :=
    hsteps ℓ₀ ρm Ecost W₁ W₂ hℓ₀ hρm
  exact ⟨Work, G, Jf, εS, hεS, hdense, hJf, hgrid, henv, r, k, Ev, F, M, α, H, K, κ₂, hk, hα0,
    hα1, hK, hκ₂, hH, hγ', hdecay,
    fun ε hε g e b V he hb hV h2k hd => hmap ε hε g e b V he hb hV h2k (t21r5sa_binData_of_binDataM hd),
    hEv, hinv, hF, hshift⟩

end PositiveQMetric

#print axioms PositiveQMetric.t21r5r4_menuDataShell_of_M
#print axioms PositiveQMetric.t21r5r4_visited_mass_of_menu_endpoint_shellM
#print axioms PositiveQMetric.t21r5r4_visited_event_shell
#print axioms PositiveQMetric.t21r5r4_transfer_fields_shell
#print axioms PositiveQMetric.t21r5r4_visited_bin_data
#print axioms PositiveQMetric.t21r5r4_transferCountData_assembled
#print axioms PositiveQMetric.t21r5_transferCountDataR3M
#print axioms PositiveQMetric.t21r5_inputR3M_of_R3
