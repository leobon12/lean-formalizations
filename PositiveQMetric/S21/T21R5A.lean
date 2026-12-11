import PositiveQMetric.S21.T21R5R

/-!
# T21-R5A: the good-contact attachment `T21R5AttachmentInputR` — FALSE as typed

Target (T21-R5R, 145aecfbd): the attachment conjuncts of `T21R5InputRW`,
```
T21R5AttachmentInputR (normLGFLaw p.d) (fun ω => (Ecan ω).toExtMetric) U (s21Unit p 1 0)
  (fun ω x => S21GoodContact (Dcomp ω).toExtMetric (Ecan ω).toExtMetric (cappedConstraint 0 1) V C x)
```
for the canonical rule and every strong competitor.

**Finding.** The good-contact class is not a restriction: `S21GoodContact A B K V C x` holds for
**every** `x ∈ V ∩ K`, every pair of metrics and every `C`, through the degenerate geodesic
`L = 0`, `Q ≡ x` on `[0, 0]` (`t21r5A_goodContact_of_mem`):
* `ConstrainedGeodesic A K Q 0 0`: a constant curve, of length `0 = A.internal K (x, x)`;
* `HasUnitSpeedOn _ (Icc 0 0)`: `Icc 0 0` is a singleton (`hasConstantSpeedOnWith_of_subsingleton`);
* `S21GoodTime B K Q 0 C (C/2) 0`: the only bracketing interval is `[0, 0]`.

Since `V_i ⊆ cappedConstraint 0 1` in the bundle, the target **is** the region form
(`t21r5A_target_iff_region`), which T21-R5R itself showed false at singular points
(`t21r5r_regionR_false_of_singular`). Hence (`t21r5A_target_false_of_singular`) the target fails as
soon as, with positive probability, `V` contains an irrational singular point of the canonical
metric — the supercritical range, where singular points are dense; the bundles `T21R5InputRW`,
`T21R5InputR` are then uninhabited (`t21r5A_not_inputRW_of_singularBands`) and
`T21R5InputFieldR` holds only vacuously (`t21r5A_inputFieldR_vacuous`). The deterministic
`t21r5A_band_singular_of_dense` derives the band hypothesis from dense singular points with
nonsingular rational points.

Ruling Q32's restriction to "the contacts a proof actually uses" therefore has to exclude short
(in particular degenerate) geodesics: the paper's class (text 3469–3478) is the eligible contacts
of **bounded original geodesics with a fixed cubical collector**, whose Euclidean limits are
nonsingular.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly HigherDimLQGMetric S15

/-! ### Every collar point is a good contact -/

/-- **Every point of `V ∩ K` is a good contact** (for every pair of metrics `A`, `B` and every
`C`): the constant curve at `x` on `[0, 0]` is a unit-speed constrained `A`-geodesic in `K`, and
`t = 0` is a good time for `B` (its only bracketing interval is `[0, 0]`). -/
theorem t21r5A_goodContact_of_mem {d : ℕ} (A B : ExtMetric (Space d)) {K V : Set (Space d)}
    (C : ℝ) {x : Space d} (hxV : x ∈ V) (hxK : x ∈ K) : S21GoodContact A B K V C x := by
  refine ⟨hxV, 0, fun _ => ⟨x, hxK⟩, ⟨⟨le_rfl, continuousOn_const⟩, ?_⟩, ?_, 0,
    ⟨le_rfl, le_rfl⟩, ?_, rfl⟩
  · rw [ExtMetric.len_self, ExtMetric.internal_self]
  · exact hasConstantSpeedOnWith_of_subsingleton _
      (by rw [Icc_self]; exact subsingleton_singleton) 1
  · intro a b ha hat htb hb
    have ha0 : a = 0 := le_antisymm hat ha
    have hb0 : b = 0 := le_antisymm hb htb
    subst ha0
    subst hb0
    simp

/-- **The good-contact class is the region** whenever `V ⊆ K`. -/
theorem t21r5A_goodContact_iff {d : ℕ} (A B : ExtMetric (Space d)) {K V : Set (Space d)}
    (C : ℝ) (hVK : V ⊆ K) (x : Space d) : S21GoodContact A B K V C x ↔ x ∈ V :=
  ⟨fun h => h.1, fun h => t21r5A_goodContact_of_mem A B C h (hVK h)⟩

/-- **The δ-indexed attachment at good contacts is the δ-indexed region form** (`V ⊆ K`). -/
theorem t21r5A_attachR_goodContact_iff_region {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A B : Ω → ExtMetric (Space d)) (U : Set (Space d)) (s : Ω → ℝ)
    {K V : Set (Space d)} (C : ℝ) (hVK : V ⊆ K) :
    T21R5AttachmentInputR P A U s (fun ω x => S21GoodContact (B ω) (A ω) K V C x) ↔
      T21R5AttachmentInputR P A U s (fun _ x => x ∈ V) :=
  ⟨t21r5r_attachR_mono (fun ω _ hx => t21r5A_goodContact_of_mem (B ω) (A ω) C hx (hVK hx)),
    t21r5r_attachR_mono (fun _ _ hx => hx.1)⟩

/-- **The target, in its exact form, is the region form** (`V ⊆ cappedConstraint 0 1`, as in
the bundle), for every pair of rules and every `C`. -/
theorem t21r5A_target_iff_region (p : Parameters) (Ecan Dcomp : Rule p) (C : ℝ)
    {U V : Set (Space p.d)} (hVK : V ⊆ cappedConstraint 0 1) :
    T21R5AttachmentInputR (normLGFLaw p.d) (fun ω => (Ecan ω).toExtMetric) U (s21Unit p 1 0)
        (fun ω x => S21GoodContact (Dcomp ω).toExtMetric (Ecan ω).toExtMetric
          (cappedConstraint 0 1) V C x) ↔
      T21R5AttachmentInputR (normLGFLaw p.d) (fun ω => (Ecan ω).toExtMetric) U (s21Unit p 1 0)
        (fun _ x => x ∈ V) :=
  t21r5A_attachR_goodContact_iff_region _ _ _ _ _ C hVK

/-! ### Refutation at irrational singular points -/

/-- An irrational singular point is at infinite internal distance from every rational point. -/
theorem t21r5A_internal_top_of_singular {d : ℕ} (A : ExtMetric (Space d)) (U : Set (Space d))
    {x : Space d} (hsing : ¬ A.Nonsingular x)
    (hirr : ∀ v : Fin d → ℚ, HigherDimLFPP.ratPt v ≠ x)
    (hx : x ∈ U) (v : Fin d → ℚ) (hv : HigherDimLFPP.ratPt v ∈ U) :
    A.internal U (⟨x, hx⟩, ⟨HigherDimLFPP.ratPt v, hv⟩) = ⊤ := by
  have hD : A (x, HigherDimLFPP.ratPt v) = ⊤ := by
    by_contra hne
    exact hsing ⟨HigherDimLFPP.ratPt v, hirr v, lt_top_iff_ne_top.mpr hne⟩
  have h := A.le_internal U (⟨x, hx⟩, ⟨HigherDimLFPP.ratPt v, hv⟩)
  simp only at h
  rw [hD] at h
  exact top_le_iff.mp h

/-- **General refutation**: on a probability space, if with positive (outer) probability the
bounded region `V ⊆ K` contains an irrational singular point of `A ω`, the δ-indexed attachment
at the good contacts fails, for every competitor `B`, buffer `U`, unit `s` and `C`. -/
theorem t21r5A_attachR_goodContact_false {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (A B : Ω → ExtMetric (Space d))
    (U : Set (Space d)) (s : Ω → ℝ) {K V : Set (Space d)} (C : ℝ) (hVK : V ⊆ K) {Bd : ℝ}
    (hB0 : 0 ≤ Bd) (hB : ∀ x ∈ V, cubicalRadius x ≤ Bd)
    (hsing : 0 < P {ω | ∃ x ∈ V, ¬ (A ω).Nonsingular x ∧
      ∀ v : Fin d → ℚ, HigherDimLFPP.ratPt v ≠ x}) :
    ¬ T21R5AttachmentInputR P A U s (fun ω x => S21GoodContact (B ω) (A ω) K V C x) := by
  rw [t21r5A_attachR_goodContact_iff_region P A B U s C hVK]
  set S := {ω | ∃ x ∈ V, ¬ (A ω).Nonsingular x ∧ ∀ v : Fin d → ℚ, HigherDimLFPP.ratPt v ≠ x}
    with hS
  have hfin : P S ≠ ⊤ := measure_ne_top P S
  refine t21r5r_regionR_false_of_singular P A U V s hB0 hB (p₀ := (P S).toReal)
    (ENNReal.toReal_pos hsing.ne' hfin) ?_
  rw [ENNReal.ofReal_toReal hfin]
  apply measure_mono
  rintro ω ⟨x, hxV, hns, hirr⟩
  exact ⟨x, hxV, fun hx v hv => t21r5A_internal_top_of_singular (A ω) U hns hirr hx v hv⟩

/-- **Null form**: the δ-indexed attachment at good contacts forces the region to contain a.s. no
irrational singular point. -/
theorem t21r5A_attachR_goodContact_singular_null {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (A B : Ω → ExtMetric (Space d))
    (U : Set (Space d)) (s : Ω → ℝ) {K V : Set (Space d)} (C : ℝ) (hVK : V ⊆ K) {Bd : ℝ}
    (hB0 : 0 ≤ Bd) (hB : ∀ x ∈ V, cubicalRadius x ≤ Bd)
    (h : T21R5AttachmentInputR P A U s (fun ω x => S21GoodContact (B ω) (A ω) K V C x)) :
    P {ω | ∃ x ∈ V, ¬ (A ω).Nonsingular x ∧ ∀ v : Fin d → ℚ, HigherDimLFPP.ratPt v ≠ x} = 0 := by
  by_contra hne
  exact t21r5A_attachR_goodContact_false P A B U s C hVK hB0 hB (pos_iff_ne_zero.mpr hne) h

/-- **The target is false at an irrational singular point of the collar**: for every pair of
rules, every `C`, every buffer `U` and every collar `V ⊆ cappedConstraint 0 1`, if with positive
probability `V` contains an irrational singular point of the canonical metric, the target
conjunct (exact form) fails. -/
theorem t21r5A_target_false_of_singular (p : Parameters) (Ecan Dcomp : Rule p) (C : ℝ)
    {U V : Set (Space p.d)} (hVK : V ⊆ cappedConstraint 0 1)
    (hsing : 0 < normLGFLaw p.d {ω | ∃ x ∈ V, ¬ (Ecan ω).toExtMetric.Nonsingular x ∧
      ∀ v : Fin p.d → ℚ, HigherDimLFPP.ratPt v ≠ x}) :
    ¬ T21R5AttachmentInputR (normLGFLaw p.d) (fun ω => (Ecan ω).toExtMetric) U (s21Unit p 1 0)
      (fun ω x => S21GoodContact (Dcomp ω).toExtMetric (Ecan ω).toExtMetric
        (cappedConstraint 0 1) V C x) := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  have := (s21_normLGFLaw_isLGFPlusCont hd2).1
  refine t21r5A_attachR_goodContact_false _ _ _ U _ C hVK (Bd := 4) (by norm_num) ?_ hsing
  intro x hx
  have h := (hVK hx).2
  rwa [sub_zero, mul_one] at h

/-! ### The bundle -/

/-- **Irrational singular points in every band** `{β ≤ ρ ≤ β'}` (`1 ≤ β < β'`) of the canonical
metric, with positive probability (the supercritical range, where singular points are dense:
`t21r5A_singularBands_of_dense`). -/
def T21R5ASingularBands (p : Parameters) (Ecan : Rule p) : Prop :=
  ∀ β β' : ℝ, 1 ≤ β → β < β' → 0 < normLGFLaw p.d {ω | ∃ x : Space p.d,
    β ≤ cubicalRadius (x - 0) ∧ cubicalRadius (x - 0) ≤ β' ∧
    ¬ (Ecan ω).toExtMetric.Nonsingular x ∧ ∀ v : Fin p.d → ℚ, HigherDimLFPP.ratPt v ≠ x}

/-- **The repaired bundle is uninhabited when the bands carry irrational singular points**, for
every competitor, constants and working-label field: its first attachment conjunct is the region
form on `V₁ ⊇ {β₁ ≤ ρ ≤ β₁'}`. -/
theorem t21r5A_not_inputRW_of_singularBands {p : Parameters} {Ecan Dcomp : Rule p} {C AH : ℝ}
    {WL : (Distribution p.d → Space p.d → ℤ → Prop) → Set ℤ → Prop}
    (hsing : T21R5ASingularBands p Ecan) : ¬ T21R5InputRW p Ecan Dcomp C AH WL := by
  rintro ⟨β₁, β₁', β₂, β₂', γ₁, γ₂, V₁, V₂, U₁, U₂, κ, lam, a, bexp, hβ₁, hβ₁', -, -, -, -, -,
    hV₁, -, -, -, -, -, -, -, hV₁K, -, -, -, -, -, -, -, hatt₁, -⟩
  refine t21r5A_target_false_of_singular p Ecan Dcomp C hV₁K ?_ hatt₁
  refine lt_of_lt_of_le (hsing β₁ β₁' hβ₁ hβ₁') (measure_mono ?_)
  rintro ω ⟨x, h1, h2, hns, hirr⟩
  exact ⟨x, hV₁ x (by rwa [mul_one]) (by rwa [mul_one]), hns, hirr⟩

/-- `T21R5InputR` is uninhabited when the bands carry irrational singular points. -/
theorem t21r5A_not_inputR_of_singularBands {p : Parameters} {Ecan Dcomp : Rule p} {C AH : ℝ}
    (hsing : T21R5ASingularBands p Ecan) : ¬ T21R5InputR p Ecan Dcomp C AH :=
  t21r5A_not_inputRW_of_singularBands hsing

/-- **`T21R5InputFieldR` holds only vacuously** at a canonical rule whose bands carry irrational
singular points: every positive-probability template is excluded. -/
theorem t21r5A_inputFieldR_vacuous {p : Parameters} (h : Interfaces.T21R5InputFieldR p)
    (Ecan : Rule p) (hcan : Canonical p Ecan) (hEs : Strong p Ecan) (hEn : Normalized Ecan)
    (hsing : T21R5ASingularBands p Ecan) (Dcomp : Rule p) (hDs : Strong p Dcomp) (C : ℝ)
    (hopt : Interfaces.I15OptimalConstant p Ecan Dcomp C) (τ) :
    normLGFLaw p.d (Interfaces.i15S21Template p Ecan Dcomp C τ) = 0 := by
  by_contra hne
  obtain ⟨AH, -, -, hin⟩ :=
    h Ecan hcan hEs hEn Dcomp hDs C hopt τ (pos_iff_ne_zero.mpr hne) 0
  exact t21r5A_not_inputR_of_singularBands hsing hin

/-! ### Dense singular points give the band hypothesis -/

/-- **Deterministic**: if every closed cubical ball of positive radius contains a singular point
of `A` and every rational point is nonsingular, every band `{β ≤ ρ ≤ β'}` (`0 ≤ β < β'`) contains
an irrational singular point. -/
theorem t21r5A_band_singular_of_dense {d : ℕ} [NeZero d] (A : ExtMetric (Space d))
    (hdense : ∀ z : Space d, ∀ r : ℝ, 0 < r →
      ∃ u : Space d, cubicalRadius (u - z) ≤ r ∧ ¬ A.Nonsingular u)
    (hrat : ∀ v : Fin d → ℚ, A.Nonsingular (HigherDimLFPP.ratPt v))
    {β β' : ℝ} (hβ : 0 ≤ β) (hββ' : β < β') :
    ∃ x : Space d, β ≤ cubicalRadius (x - 0) ∧ cubicalRadius (x - 0) ≤ β' ∧
      ¬ A.Nonsingular x ∧ ∀ v : Fin d → ℚ, HigherDimLFPP.ratPt v ≠ x := by
  set m : ℝ := (β + β') / 2 with hm
  set r : ℝ := (β' - β) / 2 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  have hm0 : 0 ≤ m := by rw [hm]; linarith
  set z : Space d := WithLp.toLp 2 (fun _ : Fin d => m) with hz
  obtain ⟨u, hu, hns⟩ := hdense z r hr0
  have hzn : ‖fun i : Fin d => z i‖ = m := by
    have hfun : (fun i : Fin d => z i) = fun _ => m := rfl
    rw [hfun, pi_norm_const, Real.norm_eq_abs, abs_of_nonneg hm0]
  have hsub : (fun i : Fin d => (u - z) i) = (fun i : Fin d => u i) - fun i : Fin d => z i := by
    funext i
    simp
  have hur : ‖(fun i : Fin d => u i) - fun i : Fin d => z i‖ ≤ r := by
    have h := hu
    simp only [cubicalRadius] at h
    rwa [hsub] at h
  have h1 := norm_sub_norm_le (fun i : Fin d => u i) (fun i : Fin d => z i)
  have h2 := norm_sub_norm_le (fun i : Fin d => z i) (fun i : Fin d => u i)
  rw [norm_sub_rev] at h2
  have hu0 : cubicalRadius (u - 0) = ‖fun i : Fin d => u i‖ := by
    rw [sub_zero]; rfl
  refine ⟨u, ?_, ?_, hns, fun v hv => hns (hv ▸ hrat v)⟩
  · rw [hu0]; rw [hzn] at h2; linarith
  · rw [hu0]; rw [hzn] at h1; linarith

/-- **The band hypothesis from dense singular points**: if, with positive probability, the
singular points of the canonical metric are dense (every closed cubical ball of positive radius
contains one) and every rational point is nonsingular, then `T21R5ASingularBands` holds. -/
theorem t21r5A_singularBands_of_dense (p : Parameters) (Ecan : Rule p)
    (h : 0 < normLGFLaw p.d {ω | (∀ z : Space p.d, ∀ r : ℝ, 0 < r →
      ∃ u : Space p.d, cubicalRadius (u - z) ≤ r ∧ ¬ (Ecan ω).toExtMetric.Nonsingular u) ∧
      ∀ v : Fin p.d → ℚ, (Ecan ω).toExtMetric.Nonsingular (HigherDimLFPP.ratPt v)}) :
    T21R5ASingularBands p Ecan := by
  have : NeZero p.d := ⟨by have := p.dimension; omega⟩
  intro β β' hβ hββ'
  refine lt_of_lt_of_le h (measure_mono ?_)
  rintro ω ⟨hdense, hrat⟩
  exact t21r5A_band_singular_of_dense _ hdense hrat (by linarith) hββ'

end PositiveQMetric

#print axioms PositiveQMetric.t21r5A_goodContact_of_mem
#print axioms PositiveQMetric.t21r5A_goodContact_iff
#print axioms PositiveQMetric.t21r5A_attachR_goodContact_iff_region
#print axioms PositiveQMetric.t21r5A_target_iff_region
#print axioms PositiveQMetric.t21r5A_internal_top_of_singular
#print axioms PositiveQMetric.t21r5A_attachR_goodContact_false
#print axioms PositiveQMetric.t21r5A_attachR_goodContact_singular_null
#print axioms PositiveQMetric.t21r5A_target_false_of_singular
#print axioms PositiveQMetric.t21r5A_not_inputRW_of_singularBands
#print axioms PositiveQMetric.t21r5A_not_inputR_of_singularBands
#print axioms PositiveQMetric.t21r5A_inputFieldR_vacuous
#print axioms PositiveQMetric.t21r5A_band_singular_of_dense
#print axioms PositiveQMetric.t21r5A_singularBands_of_dense
