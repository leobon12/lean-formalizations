import AllChargeCovariance.PlaneExists
import AllChargeCovariance.StatementCheckForms

/-!
# The coordinate change from its local form (every dimension)

`coordinateChange_of_local`: for a whole-space rule `D` with `NiceRule` (measurable, topology finer than the Euclidean one, pathwise local) the whole assertion
`CoordinateChange D q` of Theorem 1.1, with (4), (5), (6), all open sets and all locally admissible fields, follows from two inputs:
`TransportAdmissible E q` (the field `h^φ` is locally admissible) and `LocalRule D q` (the distances correspond on small charts).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter
open PositiveQMetric LQGMetric.MetricGeometry
open scoped Distributions ENNReal Topology

namespace AllChargeCovariance.Plane

attribute [local instance] cylinder

/-- **Admissibility of the transported field**: `h^φ = h ∘ φ⁻¹ + q log λ_{φ⁻¹}` is locally admissible. This is a statement on the field only. -/
def TransportAdmissible (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] (q : ℝ) : Prop :=
  ∀ {U V : Opens E} (φ : ConformalDiffeo U V) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → 𝓓'(U, ℝ)),
    IsLocallyAdmissible P h → IsLocallyAdmissible P fun ω => confPush q φ (h ω)

/-- **The coordinate change on small charts.** Near every point there are arbitrarily small open `B`, with open image `B' = φ(B)`, such that: if `h|_B = g|_B` and `h^φ|_{B'} = g'|_{B'}` with
admissible `g`, `g'` on the same space, then `D_g(x, y; B) = D_{g'}(φ x, φ y; B')` almost surely for all `x, y ∈ B`. -/
def LocalRule {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] (D : 𝓓'((⊤ : Opens E), ℝ) → LSCMetric E) (q : ℝ) : Prop :=
  ∀ {U V : Opens E} (φ : ConformalDiffeo U V) (x : E), x ∈ U → ∀ O : Opens E, x ∈ O → ∃ B B' : Opens E, x ∈ B ∧ B ≤ O ∧ B ≤ U ∧ B' ≤ V ∧ φ.toFun '' B = B' ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → 𝓓'(U, ℝ)) (g g' : Ω → 𝓓'((⊤ : Opens E), ℝ)), Measurable h → IsAdmissible g P → IsAdmissible g' P →
      (∀ᵐ ω ∂P, restr B (h ω) = restr B (g ω)) → (∀ᵐ ω ∂P, restr B' (confPush q φ (h ω)) = restr B' (g' ω)) →
        ∀ᵐ ω ∂P, ∀ x ∈ B, ∀ y ∈ B, intDist (D (g ω)).toExtMetric B x y = intDist (D (g' ω)).toExtMetric B' (φ.toFun x) (φ.toFun y)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]

theorem Coupled.mono {U W W' : Opens E} (hW : W' ≤ W) (hWU : W ≤ U) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → 𝓓'(U, ℝ)} (hc : Coupled W P h) : Coupled W' P h := by
  obtain ⟨Ω', i, P', π, g, hπ, hg, he⟩ := hc
  exact ⟨Ω', i, P', π, g, hπ, hg, he.mono fun ω h1 => by rw [← ST.restr_restr hW hWU, h1, ST.restr_restr hW le_top]⟩

theorem measurable_confPush (q : ℝ) {U V : Opens E} (φ : ConformalDiffeo U V) {Ω : Type*} [MeasurableSpace Ω] {h : Ω → 𝓓'(U, ℝ)} (hm : Measurable h) :
    Measurable fun ω => confPush q φ (h ω) :=
  ST.measurable_cylinder_iff.2 fun ψ => (ST.measurable_cylinder_iff.1 hm (φ.symm.pushTest ψ)).add_const _

theorem pt_symm_pt {U V : Opens E} (φ : ConformalDiffeo U V) (x : U) : φ.symm.pt (φ.pt x) = x := Subtype.ext (φ.left_inv x x.2)

theorem pt_pt_symm {U V : Opens E} (φ : ConformalDiffeo U V) (y : V) : φ.pt (φ.symm.pt y) = y := Subtype.ext (φ.right_inv y y.2)

/-- Deterministic: two length metrics which correspond on every member of a cover correspond. -/
theorem dist_le_of_cover {X Y ι : Type*} [TopologicalSpace X] {d : ExtMetric X} {d' : ExtMetric Y} (hd : d.IsLength) (hc : CurvesCont d univ) {T : ι → Set X} (hT : ∀ i, IsOpen (T i))
    (hcov : ∀ x, ∃ i, x ∈ T i) (e : X → Y) (h : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, d' (e x, e y) ≤ intDist d (T i) x y) (x y : X) : d' (e x, e y) ≤ d (x, y) := by
  rw [← intDist_univ hd]
  refine le_intDist_of_cover (E := fun x y => d' (e x, e y)) hc hT (fun x _ => mem_iUnion.2 (hcov x)) (fun _ _ _ => d'.triangle _ _ _) (fun i a ha b hb => ?_) x y
  rw [univ_inter] at ha hb ⊢
  exact h i a ha b hb

variable [IsLocallyFiniteMeasure (volume : Measure E)] (SB : ∀ U : Opens E, StandardBorelSpace 𝓓'(U, ℝ))
include SB

/-- **(4) from its local form.** -/
theorem eq4_of_local {D : 𝓓'((⊤ : Opens E), ℝ) → LSCMetric E} {q : ℝ} (hA : TransportAdmissible E q) (hL : LocalRule D q) {U V : Opens E} (φ : ConformalDiffeo U V)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → 𝓓'(U, ℝ)) (hh : IsLocallyAdmissible P h) (dU : Ω → ExtMetric U) (dV : Ω → ExtMetric V)
    (hU : IsDomainMetric D P h dU) (hV : IsDomainMetric D P (fun ω => confPush q φ (h ω)) dV) : ∀ᵐ ω ∂P, ∀ x y : U, dU ω (x, y) = dV ω (φ.pt x, φ.pt y) := by
  have hm := hh.1
  have hm' : Measurable fun ω => confPush q φ (h ω) := measurable_confPush q φ hm
  have hex : ∀ x : U, ∃ B B' : Opens E, (x : E) ∈ B ∧ B ≤ U ∧ B' ≤ V ∧ φ.toFun '' B = B' ∧
      ∀ᵐ ω ∂P, ∀ x y : U, (x : E) ∈ B → (y : E) ∈ B → intDist (dU ω) {z : U | (z : E) ∈ B} x y = intDist (dV ω) {z : V | (z : E) ∈ B'} (φ.pt x) (φ.pt y) := by
    intro x
    obtain ⟨W, hxW, hWU, hc⟩ := hh.2 x x.2
    obtain ⟨W', hxW', hWV', hc'⟩ := (hA φ P h hh).2 (φ.toFun x) (φ.mapsTo x.2)
    let O : Opens E := ⟨(U : Set E) ∩ φ.toFun ⁻¹' W', φ.smooth.continuousOn.isOpen_inter_preimage U.isOpen W'.isOpen⟩
    obtain ⟨B, B', hxB, hBO, hBU, hB'V, hφB, hrule⟩ := hL φ x x.2 (W ⊓ O) ⟨hxW, x.2, hxW'⟩
    have hBW : B ≤ W := hBO.trans inf_le_left
    have hBW' : B' ≤ W' := fun y hy => by
      change y ∈ (B' : Set E) at hy
      rw [← hφB] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      exact (hBO hz).2.2
    refine ⟨B, B', hxB, hBU, hB'V, hφB, ?_⟩
    have hcB := Coupled.mono hBW hWU hc
    obtain ⟨Ω₁, _, P₁, hP₁, π₁, g, hd₁, hg, he⟩ := Coupled.copy SB hm hm rfl hcB
    obtain ⟨Ω₂, _, P₂, hP₂, π₂, g', hd₂, hg', he'⟩ := Coupled.copy_ext SB hm' (Coupled.mono hBW' hWV' hc') hd₁.1
    have hd := hd₁.comp hd₂
    refine hd.2 _ ?_
    have hg₂ := ST.IsAdmissible.comp hd₂.1 hg
    have he₂ := hd₂.1.quasiMeasurePreserving.ae he
    have hm₂ : Measurable fun ω => h ((π₁ ∘ π₂) ω) := hm.comp hd.1.measurable
    filter_upwards [hU.local_eq B hBU P₂ (π₁ ∘ π₂) _ hd.1 hg₂ he₂, hV.local_eq B' hB'V P₂ (π₁ ∘ π₂) _ hd.1 hg' he',
      hrule P₂ (fun ω => h ((π₁ ∘ π₂) ω)) _ g' hm₂ hg₂ hg' he₂ he'] with ω h1 h2 h3 a b ha hb
    have hmem : ∀ z : U, (z : E) ∈ B → (φ.pt z : E) ∈ B' := fun z hz => by
      change _ ∈ (B' : Set E); rw [← hφB]; exact ⟨z, hz, rfl⟩
    rw [h1 a b ha hb, h2 _ _ (hmem a ha) (hmem b hb)]
    exact h3 a ha b hb
  choose B B' hxB hBU hB'V hφB hBe using hex
  obtain ⟨T, hT, hTU⟩ := isOpen_iUnion_countable (fun x : U => (B x : Set E)) fun x => (B x).isOpen
  have hTc := hT.to_subtype
  have hcov : ∀ x : U, ∃ i : T, (x : E) ∈ B i := fun x => by
    have h5 : (x : E) ∈ ⋃ x : U, (B x : Set E) := mem_iUnion.2 ⟨x, hxB x⟩
    rw [← hTU] at h5
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 h5
    exact ⟨⟨y, hy⟩, hxy⟩
  have hinv : ∀ (i : T) (w : V), (w : E) ∈ B' i → (φ.symm.pt w : E) ∈ B i := fun i w hw => by
    change _ ∈ (B' i : Set E) at hw
    rw [← hφB] at hw
    obtain ⟨z, hz, hzw⟩ := hw
    have : (φ.symm.pt w : E) = z := by
      change φ.invFun w = z
      rw [← hzw]; exact φ.left_inv z (hBU i hz)
    rw [this]; exact hz
  filter_upwards [hU.length, hU.curves, hV.length, hV.curves, ae_all_iff.2 fun i : T => hBe i] with ω h1 h2 h3 h4 h5 x y
  apply le_antisymm
  · have h6 := dist_le_of_cover (d := dV ω) (d' := dU ω) h3 (fun P a b hP _ hl => h4 P a b hP hl) (T := fun i : T => {z : V | (z : E) ∈ B' i})
      (fun i => (B' i).isOpen.preimage continuous_subtype_val) (fun w => ?_) (fun w => φ.symm.pt w) (fun i a ha b hb => ?_) (φ.pt x) (φ.pt y)
    · rwa [pt_symm_pt, pt_symm_pt] at h6
    · obtain ⟨i, hi⟩ := hcov (φ.symm.pt w)
      refine ⟨i, ?_⟩
      change (w : E) ∈ (B' i : Set E)
      rw [← hφB]
      exact ⟨_, hi, φ.right_inv w w.2⟩
    · have h7 := h5 i (φ.symm.pt a) (φ.symm.pt b) (hinv i a ha) (hinv i b hb)
      rw [pt_pt_symm, pt_pt_symm] at h7
      exact (le_intDist_self _ _ _ _).trans h7.le
  · exact dist_le_of_cover (d := dU ω) (d' := dV ω) h1 (fun P a b hP _ hl => h2 P a b hP hl) (T := fun i : T => {z : U | (z : E) ∈ B i})
      (fun i => (B i).isOpen.preimage continuous_subtype_val) hcov (fun z => φ.pt z)
      (fun i a ha b hb => (le_intDist_self _ _ _ _).trans (h5 i a b ha hb).ge) x y

omit SB in
/-- **Theorem 1.1 from its local form**, in every dimension and for every real number `q`: a rule `D` which is measurable, whose topology is finer than the Euclidean one, which is pathwise
local, and which satisfies the coordinate change on small charts, satisfies the whole assertion `CoordinateChange D q`. -/
theorem coordinateChange_of_local {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [IsLocallyFiniteMeasure (volume : Measure E)]
    (SB : ∀ U : Opens E, StandardBorelSpace 𝓓'(U, ℝ)) {D : 𝓓'((⊤ : Opens E), ℝ) → LSCMetric E} (hD : NiceRule D) {q : ℝ} (hA : TransportAdmissible E q) (hL : LocalRule D q) : CoordinateChange D q :=
  CoordinateChange.of_core (fun P _ h hh => exists_domainMetric_of_nice SB hD P h hh) (fun φ _ _ P _ h hh => hA φ P h hh)
    (fun φ _ _ P _ h hh dU dV hU hV => eq4_of_local SB hA hL φ P h hh dU dV hU hV)

end AllChargeCovariance.Plane
