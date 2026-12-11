import PositiveQMetric.S17.Sufficiency

/-!
# SV-17.12 (finding F1): strict gate charts instead of carrier-free contact sets

Definition 13.24(2) (paper p. 73, text lines 3893–3925) and the blueprint's SV-17.12 ask the outer
contact compact set of every leaf gate to be disjoint from the positive carrier `Z`.

* `gateChart_not_disjoint_carrier` (the counterexample of F1, in Lean form): a universal gate chart
  meets `Z` as soon as one short original arm runs inside `Z` from outside the gate buffer into
  its hole. In Prop. 13.19's construction the weight is `λ < 1` on the whole tree, so `f > 0` on
  every stub, and a stub enters its leaf hole from the inner body: the literal fields are
  incompatible with the source construction.
* The correction: `StrictGateAccess` only asks the contact to be *different from the arm's hole
  endpoint*. This is what Lemma 13.25's bracketing uses, it holds for finite unions of point
  charts whose contacts lie in annular bands (`strictGateAccess_biUnion`), and it imposes no
  condition relating contacts to `Z`.
-/

set_option autoImplicit false
noncomputable section

open Set

namespace PositiveQMetric.S17

/-- F1, Lean form: a gate chart (`GateAccessProperty`) cannot have contact set disjoint from a
set `Z` containing an admissible original arm that enters the hole from outside the buffer. -/
theorem gateChart_not_disjoint_carrier {X : Type*} [TopologicalSpace X] {E : ExtMetric X}
    {outer hole Γ Z : Set X} {T : ℝ} (hchart : GateAccessProperty E outer hole Γ T)
    {P : ℝ → X} {a b : ℝ} (hab : a ≤ b) (hPc : ContinuousOn P (Icc a b))
    (hP : E.IsCurve P a b) (hlen : E.len P a b ≤ ENNReal.ofReal T)
    (hPa : P a ∉ outer) (hPb : P b ∈ hole) (hin : MapsTo P (Ioc a b) outer)
    (hZ : MapsTo P (Icc a b) Z) : ¬ Disjoint Γ Z := by
  intro hd
  obtain ⟨s, hs, hsΓ⟩ := hchart P a b hab hPc hP hlen (Or.inl ⟨hPa, hPb, hin⟩)
  exact Set.disjoint_left.mp hd hsΓ (hZ hs)

/-- F1 in the construction's terms: if the profile is positive along the arm (weight
`e^{-ξ f} < 1` there, as on Prop. 13.19's tree) and `{f > 0} ⊆ Z`, the chart's contact set
meets `Z`. -/
theorem gateChart_not_disjoint_carrier_of_weight {X : Type*} [TopologicalSpace X]
    {E : ExtMetric X} {outer hole Γ Z : Set X} {T ξ : ℝ} (f : X → ℝ) (hξ : 0 < ξ)
    (hfZ : ∀ x, 0 < f x → x ∈ Z) (hchart : GateAccessProperty E outer hole Γ T)
    {P : ℝ → X} {a b : ℝ} (hab : a ≤ b) (hPc : ContinuousOn P (Icc a b))
    (hP : E.IsCurve P a b) (hlen : E.len P a b ≤ ENNReal.ofReal T)
    (hPa : P a ∉ outer) (hPb : P b ∈ hole) (hin : MapsTo P (Ioc a b) outer)
    (hw : ∀ r ∈ Icc a b, Real.exp (-ξ * f (P r)) < 1) : ¬ Disjoint Γ Z := by
  refine gateChart_not_disjoint_carrier hchart hab hPc hP hlen hPa hPb hin fun r hr => hfZ _ ?_
  have h : -ξ * f (P r) < 0 := Real.exp_lt_one_iff.mp (hw r hr)
  nlinarith

/-- The strict gate chart: every admissible original arm between the outside of the buffer and
the hole has a contact in `Γ` at a time different from its hole endpoint. -/
def StrictGateAccess {X : Type*} [TopologicalSpace X] (E : ExtMetric X)
    (outer hole Γ : Set X) (T : ℝ) : Prop :=
  ∀ (P : ℝ → X) (a b : ℝ), a ≤ b → ContinuousOn P (Icc a b) → E.IsCurve P a b →
    E.len P a b ≤ ENNReal.ofReal T →
    ((P a ∉ outer ∧ P b ∈ hole ∧ MapsTo P (Ioc a b) outer) → ∃ s ∈ Ico a b, P s ∈ Γ) ∧
    ((P a ∈ hole ∧ P b ∉ outer ∧ MapsTo P (Ico a b) outer) → ∃ s ∈ Ioc a b, P s ∈ Γ)

/-- A chart whose contact set avoids its own hole is strict. -/
theorem GateAccessProperty.strict {X : Type*} [TopologicalSpace X] {E : ExtMetric X}
    {outer hole Γ : Set X} {T : ℝ} (h : GateAccessProperty E outer hole Γ T)
    (hd : Disjoint Γ hole) : StrictGateAccess E outer hole Γ T := by
  intro P a b hab hPc hP hlen
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · obtain ⟨s, hs, hsΓ⟩ := h P a b hab hPc hP hlen (Or.inl hc)
    refine ⟨s, ⟨hs.1, lt_of_le_of_ne hs.2 ?_⟩, hsΓ⟩
    rintro rfl
    exact Set.disjoint_left.mp hd hsΓ hc.2.1
  · obtain ⟨s, hs, hsΓ⟩ := h P a b hab hPc hP hlen (Or.inr hc)
    refine ⟨s, ⟨lt_of_le_of_ne hs.1 ?_, hs.2⟩, hsΓ⟩
    rintro rfl
    exact Set.disjoint_left.mp hd hsΓ hc.1

/-- A strict chart is a chart. -/
theorem StrictGateAccess.gate {X : Type*} [TopologicalSpace X] {E : ExtMetric X}
    {outer hole Γ : Set X} {T : ℝ} (h : StrictGateAccess E outer hole Γ T) :
    GateAccessProperty E outer hole Γ T := by
  intro P a b hab hPc hP hlen hc
  rcases hc with hc | hc
  · obtain ⟨s, hs, hsΓ⟩ := (h P a b hab hPc hP hlen).1 hc
    exact ⟨s, Ico_subset_Icc_self hs, hsΓ⟩
  · obtain ⟨s, hs, hsΓ⟩ := (h P a b hab hPc hP hlen).2 hc
    exact ⟨s, Ioc_subset_Icc_self hs, hsΓ⟩

/-- Enlarging the contact set keeps a strict chart. -/
theorem StrictGateAccess.mono {X : Type*} [TopologicalSpace X] {E : ExtMetric X}
    {outer hole Γ Γ' : Set X} {T : ℝ} (h : StrictGateAccess E outer hole Γ T) (hΓ : Γ ⊆ Γ') :
    StrictGateAccess E outer hole Γ' T := by
  intro P a b hab hPc hP hlen
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · obtain ⟨s, hs, hsΓ⟩ := (h P a b hab hPc hP hlen).1 hc
    exact ⟨s, hs, hΓ hsΓ⟩
  · obtain ⟨s, hs, hsΓ⟩ := (h P a b hab hPc hP hlen).2 hc
    exact ⟨s, hs, hΓ hsΓ⟩

/-- Lemma 13.12's finite cover in strict form: point charts whose contact sets avoid their own
holes (the annular bands lie outside the inner cubes) give a strict chart for the union of the
holes. The contacts of one point chart may lie in the hole of another. -/
theorem strictGateAccess_biUnion {X ι : Type*} [TopologicalSpace X] {E : ExtMetric X}
    {outer : Set X} {T : ℝ} (F : Set ι) (hole Γ : ι → Set X) (Γ' : Set X)
    (hΓ : ∀ x ∈ F, Γ x ⊆ Γ') (hd : ∀ x ∈ F, Disjoint (Γ x) (hole x))
    (hchart : ∀ x ∈ F, GateAccessProperty E outer (hole x) (Γ x) T) :
    StrictGateAccess E outer (⋃ x ∈ F, hole x) Γ' T := by
  intro P a b hab hPc hP hlen
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · obtain ⟨x, hx, hb⟩ : ∃ x ∈ F, P b ∈ hole x := by simpa using hc.2.1
    obtain ⟨s, hs, hsΓ⟩ := ((hchart x hx).strict (hd x hx) P a b hab hPc hP hlen).1
      ⟨hc.1, hb, hc.2.2⟩
    exact ⟨s, hs, hΓ x hx hsΓ⟩
  · obtain ⟨x, hx, ha⟩ : ∃ x ∈ F, P a ∈ hole x := by simpa using hc.1
    obtain ⟨s, hs, hsΓ⟩ := ((hchart x hx).strict (hd x hx) P a b hab hPc hP hlen).2
      ⟨ha, hc.2.1, hc.2.2⟩
    exact ⟨s, hs, hΓ x hx hsΓ⟩

end PositiveQMetric.S17

#print axioms PositiveQMetric.S17.gateChart_not_disjoint_carrier
#print axioms PositiveQMetric.S17.gateChart_not_disjoint_carrier_of_weight
#print axioms PositiveQMetric.S17.GateAccessProperty.strict
#print axioms PositiveQMetric.S17.StrictGateAccess.gate
#print axioms PositiveQMetric.S17.StrictGateAccess.mono
#print axioms PositiveQMetric.S17.strictGateAccess_biUnion
