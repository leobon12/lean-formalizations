import AllChargeCovariance.GluDef
import AllChargeCovariance.PlaneCoupling

/-!
# The reduction of (4) to the local hypothesis (every dimension)

`eq4_of_localBound`: `LocalBound D q admClass` and the admissibility of `h^φ` give (4) for all locally admissible fields, all open `U`, `V` and all versions of the two
domain metrics. The couplings are taken on product extensions (`Plane.Descends`), so that almost sure statements on arbitrary functions of `ω` come down.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set
open PositiveQMetric
open scoped Distributions ENNReal

namespace AllChargeCovariance.Glu

attribute [local instance] cylinder

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
variable {U V : Opens E}

omit [FiniteDimensional ℝ E] in
/-- A coupling on `W` is one on every smaller open set. -/
theorem Coupled.mono {W W' : Opens E} (h₁ : W' ≤ W) (h₂ : W ≤ U) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → 𝓓'(U, ℝ)} (hC : Plane.Coupled W P h) :
    Plane.Coupled W' P h := by
  obtain ⟨Ω', i, P', π, g, hπ, hg, he⟩ := hC
  exact ⟨Ω', i, P', π, g, hπ, hg, he.mono fun ω' e => by rw [← ST.restr_restr h₁ h₂, e, ST.restr_restr h₁ le_top]⟩

variable [IsLocallyFiniteMeasure (volume : Measure E)]
variable (SB : ∀ U : Opens E, StandardBorelSpace 𝓓'(U, ℝ))
include SB

/-- The bound on one chart, for the domain metrics. -/
theorem ae_chart {D : 𝓓'((⊤ : Opens E), ℝ) → LSCMetric E} {q : ℝ} (φ : ConformalDiffeo U V) {N B : Opens E} (hN : N ≤ U) (hB : B ≤ N) {c : ℝ}
    (hL : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (g g' : Ω → 𝓓'((⊤ : Opens E), ℝ)), IsAdmissible g P → IsAdmissible g' P →
      (∀ᵐ ω ∂P, restr (img φ N) (g' ω) = confPush q (res φ N hN) (restr N (g ω))) →
        ∀ᵐ ω ∂P, ∀ y ∈ B, ∀ z ∈ B, intDist (D (g' ω)).toExtMetric (img φ N) (φ.toFun y) (φ.toFun z) ≤ ENNReal.ofReal c * intDist (D (g ω)).toExtMetric B y z)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → 𝓓'(U, ℝ)} (hm : Measurable h) (hm' : Measurable fun ω => confPush q φ (h ω))
    (hC : Plane.Coupled N P h) (hC' : Plane.Coupled (img φ N) P fun ω => confPush q φ (h ω)) {dU : Ω → ExtMetric U} {dV : Ω → ExtMetric V}
    (hU : IsDomainMetric D P h dU) (hV : IsDomainMetric D P (fun ω => confPush q φ (h ω)) dV) :
    ∀ᵐ ω ∂P, ∀ y z : U, (y : E) ∈ B → (z : E) ∈ B → dV ω (φ.pt y, φ.pt z) ≤ ENNReal.ofReal c * intDist (dU ω) {w : U | (w : E) ∈ B} y z := by
  obtain ⟨Ω₁, _, P₁, hP₁, π₁, g, hd₁, hg, he⟩ := Plane.Coupled.copy SB hm hm rfl hC
  obtain ⟨Ω₂, _, P₂, hP₂, π₂, g', hd₂, hg', he'⟩ := Plane.Coupled.copy_ext SB hm' hC' hd₁.1
  have hd := hd₁.comp hd₂
  refine hd.2 _ ?_
  have hgc : IsAdmissible (fun ω => g (π₂ ω)) P₂ := ST.IsAdmissible.comp hd₂.1 hg
  have he₂ : ∀ᵐ ω ∂P₂, restr N (h (π₁ (π₂ ω))) = restr N (g (π₂ ω)) := hd₂.1.quasiMeasurePreserving.ae he
  have h1 := hL P₂ (fun ω => g (π₂ ω)) g' hgc hg' (by
    filter_upwards [he₂, he'] with ω e1 e2
    rw [← e2, restr_confPush q φ hN, e1])
  have h2 := hU.local_eq B (hB.trans hN) P₂ (π₁ ∘ π₂) (fun ω => g (π₂ ω)) hd.1 hgc (he₂.mono fun ω e => by
    rw [← ST.restr_restr hB le_top, ← e, ST.restr_restr hB hN]; rfl)
  have h3 := hV.local_eq (img φ N) (img_le φ N) P₂ (π₁ ∘ π₂) g' hd.1 hg' he'
  filter_upwards [h1, h2, h3] with ω e1 e2 e3 y z hy hz
  have h4 := e3 (φ.pt y) (φ.pt z) (mem_img φ hN (hB hy)) (mem_img φ hN (hB hz))
  refine (Plane.le_intDist_self _ {w : V | (w : E) ∈ img φ N} _ _).trans ?_
  change intDist (dV ((π₁ ∘ π₂) ω)) {w : V | (w : E) ∈ img φ N} (φ.pt y) (φ.pt z) ≤ _
  rw [h4]
  have h5 := e2 y z hy hz
  change _ ≤ _ * intDist (dU ((π₁ ∘ π₂) ω)) _ y z
  rw [h5]
  exact e1 y hy z hz

omit [IsLocallyFiniteMeasure (volume : Measure E)] SB in
theorem tri_mul {X : Type*} {F : X → X → ℝ≥0∞} (hF : Plane.Tri F) (c : ℝ≥0∞) : Plane.Tri fun x y => c * F x y := fun x y z => by
  rw [← mul_add]; exact mul_le_mul_right (hF x y z) c

/-- One half of (4), up to the factor `c`. -/
theorem ae_le_mul {D : 𝓓'((⊤ : Opens E), ℝ) → LSCMetric E} {q : ℝ} (HL : LocalBound D q admClass) (φ : ConformalDiffeo U V) {c : ℝ} (hc : 1 < c)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → 𝓓'(U, ℝ)} (hh : IsLocallyAdmissible P h)
    (hh' : IsLocallyAdmissible P fun ω => confPush q φ (h ω)) {dU : Ω → ExtMetric U} {dV : Ω → ExtMetric V}
    (hU : IsDomainMetric D P h dU) (hV : IsDomainMetric D P (fun ω => confPush q φ (h ω)) dV) :
    ∀ᵐ ω ∂P, ∀ x y : U, dV ω (φ.pt x, φ.pt y) ≤ ENNReal.ofReal c * dU ω (x, y) := by
  have := FiniteDimensional.proper ℝ E
  have hex : ∀ x : U, ∃ B : Opens E, (x : E) ∈ B ∧ ∀ᵐ ω ∂P, ∀ y z : U, (y : E) ∈ B → (z : E) ∈ B →
      dV ω (φ.pt y, φ.pt z) ≤ ENNReal.ofReal c * intDist (dU ω) {w : U | (w : E) ∈ B} y z := by
    intro x
    obtain ⟨W₁, hx₁, hW₁, hC₁⟩ := hh.2 x x.2
    obtain ⟨W₂, hx₂, hW₂, hC₂⟩ := hh'.2 (φ.toFun x) (φ.mapsTo x.2)
    let N : Opens E := W₁ ⊓ img φ.symm W₂
    have hN : N ≤ U := inf_le_left.trans hW₁
    have hxN : (x : E) ∈ N := ⟨hx₁, x.2, hx₂⟩
    have hN₂ : img φ N ≤ W₂ := fun y hy => by
      have h1 : φ.toFun (φ.invFun y) ∈ W₂ := hy.2.2.2
      rwa [φ.right_inv y hy.1] at h1
    obtain ⟨B, hxB, hBN, hL⟩ := HL (res φ N hN) x hxN c hc
    exact ⟨B, hxB, ae_chart SB φ hN hBN (fun P _ g g' hg hg' he => hL P g g' hg hg' he) hh.1 hh'.1 (Coupled.mono inf_le_left hW₁ hC₁) (Coupled.mono hN₂ hW₂ hC₂) hU hV⟩
  choose B hxB hB using hex
  obtain ⟨t, htc, ht⟩ := isOpen_iUnion_countable (fun x : U => (B x : Set E)) fun x => (B x).isOpen
  have := htc.to_subtype
  filter_upwards [ae_all_iff.2 fun x : t => hB x, hU.length, hU.curves] with ω h1 h2 h3 x y
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 (one_pos.trans hc)).ne'
  rw [← ENNReal.inv_mul_le_iff hc0 ENNReal.ofReal_ne_top, ← Plane.intDist_univ h2 x y]
  refine Plane.le_intDist_of_cover (S := univ) (T := fun x : t => {w : U | (w : E) ∈ B x}) (E := fun x y => (ENNReal.ofReal c)⁻¹ * dV ω (φ.pt x, φ.pt y))
    (fun γ a b hγ _ hl => h3 γ a b hγ hl) (fun x => (B x).isOpen.preimage continuous_subtype_val) (fun w _ => ?_)
    (tri_mul (F := fun x y => dV ω (φ.pt x, φ.pt y)) (fun x y z => (dV ω).triangle (φ.pt x) (φ.pt y) (φ.pt z)) _) (fun i y hy z hz => ?_) x y
  · have h4 : (w : E) ∈ ⋃ x ∈ t, (B x : Set E) := by rw [ht]; exact mem_iUnion.2 ⟨w, hxB w⟩
    obtain ⟨x, hx, hw⟩ := mem_iUnion₂.1 h4
    exact mem_iUnion.2 ⟨⟨x, hx⟩, hw⟩
  · rw [univ_inter, ENNReal.inv_mul_le_iff hc0 ENNReal.ofReal_ne_top]
    exact h1 i y z hy.2 hz.2

/-- One half of (4). -/
theorem ae_le {D : 𝓓'((⊤ : Opens E), ℝ) → LSCMetric E} {q : ℝ} (HL : LocalBound D q admClass) (φ : ConformalDiffeo U V)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → 𝓓'(U, ℝ)} (hh : IsLocallyAdmissible P h)
    (hh' : IsLocallyAdmissible P fun ω => confPush q φ (h ω)) {dU : Ω → ExtMetric U} {dV : Ω → ExtMetric V}
    (hU : IsDomainMetric D P h dU) (hV : IsDomainMetric D P (fun ω => confPush q φ (h ω)) dV) :
    ∀ᵐ ω ∂P, ∀ x y : U, dV ω (φ.pt x, φ.pt y) ≤ dU ω (x, y) := by
  have hn : ∀ n : ℕ, (1 : ℝ) < 1 + 1 / ((n : ℝ) + 1) := fun n => lt_add_of_pos_right 1 Nat.one_div_pos_of_nat
  filter_upwards [ae_all_iff.2 fun n : ℕ => ae_le_mul SB HL φ (hn n) hh hh' hU hV] with ω h1 x y
  by_cases ht : dU ω (x, y) = ∞
  · rw [ht]; exact le_top
  have h2 : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal (1 + 1 / ((n : ℝ) + 1)) * dU ω (x, y)) Filter.atTop (nhds (ENNReal.ofReal (1 + 0) * dU ω (x, y))) :=
    ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat)) (Or.inr ht)
  rw [add_zero, ENNReal.ofReal_one, one_mul] at h2
  exact ge_of_tendsto' h2 fun n => h1 n x y

/-- **(4) from the local hypothesis.** -/
theorem eq4_of_localBound [(volume : Measure E).IsAddHaarMeasure] {D : 𝓓'((⊤ : Opens E), ℝ) → LSCMetric E} {q : ℝ} (HL : LocalBound D q admClass)
    (φ : ConformalDiffeo U V) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → 𝓓'(U, ℝ)} (hh : IsLocallyAdmissible P h)
    (hh' : IsLocallyAdmissible P fun ω => confPush q φ (h ω)) {dU : Ω → ExtMetric U} {dV : Ω → ExtMetric V}
    (hU : IsDomainMetric D P h dU) (hV : IsDomainMetric D P (fun ω => confPush q φ (h ω)) dV) :
    ∀ᵐ ω ∂P, ∀ x y : U, dU ω (x, y) = dV ω (φ.pt x, φ.pt y) := by
  have e : (fun ω => confPush q φ.symm (confPush q φ (h ω))) = h := funext fun ω => ST.confPush_symm_confPush q φ (h ω)
  filter_upwards [ae_le SB HL φ hh hh' hU hV, ae_le SB HL φ.symm (h := fun ω => confPush q φ (h ω)) hh' (by rwa [e]) hV (by rwa [e])] with ω h1 h2 x y
  refine le_antisymm ?_ (h1 x y)
  have h3 := h2 (φ.pt x) (φ.pt y)
  have e1 : ∀ x : U, φ.symm.pt (φ.pt x) = x := fun x => Subtype.ext (φ.left_inv x x.2)
  rwa [e1, e1] at h3

end AllChargeCovariance.Glu
