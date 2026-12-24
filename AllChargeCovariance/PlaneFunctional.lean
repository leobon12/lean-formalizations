import AllChargeCovariance.PlaneCoupling

/-!
# One Borel functional for all couplings (every dimension)

`exists_functional_all`: if `h` on `U` can be coupled on `W`, and `C ⊆ W` is compact, there is one jointly Borel `M` such that for EVERY extension of the probability space and
every admissible `g` with `h|_W = g|_W` there, almost surely `M (h) (x, y) = D_g(x, y; C)` for all `x, y`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter
open PositiveQMetric LQGMetric.MetricGeometry
open scoped Distributions ENNReal Topology

namespace AllChargeCovariance.Plane

attribute [local instance] cylinder

/-- Transfer of an almost sure statement to the law, for a universally measurable set. -/
theorem ae_map_of_um {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → S} (hX : Measurable X) {p : S → Prop}
    (hp : LQGMetric.UMeasurableSet {s | p s}) (h : ∀ᵐ ω ∂P, p (X ω)) : ∀ᵐ s ∂(P.map X), p s := by
  obtain ⟨t, ht, hts⟩ := hp (P.map X) inferInstance
  have h1 : ∀ᵐ ω ∂P, X ω ∈ t := by
    filter_upwards [h, ae_of_ae_map hX.aemeasurable hts] with ω h2 h3
    exact (iff_of_eq h3).1 h2
  have h2 : ∀ᵐ s ∂(P.map X), s ∈ t := (ae_map_iff hX.aemeasurable ht).2 h1
  filter_upwards [h2, hts] with s h3 h4
  exact (iff_of_eq h4).2 h3

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [IsLocallyFiniteMeasure (volume : Measure E)]
variable (SB : ∀ U : Opens E, StandardBorelSpace 𝓓'(U, ℝ))
include SB

omit [IsLocallyFiniteMeasure (volume : Measure E)] in
/-- For almost every field the internal metric of a compact set has a jointly Borel version. -/
theorem exists_version_field {D : 𝓓'((⊤ : Opens E), ℝ) → LSCMetric E} (hD : NiceRule D) {C : Set E} (hC : IsCompact C) (lam : Measure 𝓓'((⊤ : Opens E), ℝ)) [IsFiniteMeasure lam] :
    ∃ N : 𝓓'((⊤ : Opens E), ℝ) → E × E → ℝ≥0∞, Measurable (fun q : 𝓓'((⊤ : Opens E), ℝ) × (E × E) => N q.1 q.2) ∧
      ∀ᵐ k ∂lam, ∀ p : E × E, N k p = intDist (D k).toExtMetric C p.1 p.2 := by
  have := FiniteDimensional.proper ℝ E
  have hsT := SB ⊤
  refine exists_version (Y := id) (Eventually.of_forall fun k => lsc_intDist (D k) hC) fun O hO => ?_
  exact exists_borel_of_um (P := lam) measurable_id (f := fun k => ⨅ p ∈ O, intDist (D k).toExtMetric C p.1 p.2) fun a => by
    simpa only [iInf_lt_iff, exists_prop] using umeasurable_intDist hD.meas hC hO a

theorem exists_functional_all {D : 𝓓'((⊤ : Opens E), ℝ) → LSCMetric E} (hD : NiceRule D) {U W : Opens E} {C : Set E} (hC : IsCompact C) (hCW : C ⊆ (W : Set E))
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → 𝓓'(U, ℝ)} (hm : Measurable h) (hc : Coupled W P h) :
    ∃ M : 𝓓'(U, ℝ) → E × E → ℝ≥0∞, Measurable (fun q : 𝓓'(U, ℝ) × (E × E) => M q.1 q.2) ∧
      ∀ (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') (π : Ω' → Ω) (g : Ω' → 𝓓'((⊤ : Opens E), ℝ)), MeasurePreserving π P' P → IsAdmissible g P' →
        (∀ᵐ ω' ∂P', restr W (h (π ω')) = restr W (g ω')) → ∀ᵐ ω' ∂P', ∀ p : E × E, M (h (π ω')) p = intDist (D (g ω')).toExtMetric C p.1 p.2 := by
  have hsT := SB ⊤
  have hsU := SB U
  obtain ⟨Ω₁, _, P₁, hP₁, π₁, g₁, hd₁, hg₁, he₁⟩ := Coupled.copy SB hm hm rfl hc
  have hm₁ : Measurable fun ω => h (π₁ ω) := hm.comp hd₁.1.measurable
  obtain ⟨M, hM, hMe⟩ := exists_functional SB hD hC hCW hm₁ hg₁ he₁
  refine ⟨M, hM, fun Ω' _ P' π g hπ hg he => ?_⟩
  have hP' := isProb_of_mp hπ
  have hl : P₁.map (fun ω => h (π₁ ω)) = P.map h := by
    rw [← hd₁.1.map_eq, Measure.map_map hm hd₁.1.measurable]; rfl
  obtain ⟨Ω₂, _, P₂, hP₂, π₂, g₂, hd₂, hg₂, he₂, hlaw⟩ := exists_coupling_copy SB hm₁ hm hl hπ hg he
  have hgm : Measurable g := hg.1
  have hgm₂ : Measurable g₂ := hg₂.1
  have hmπ : Measurable fun ω' => h (π ω') := hm.comp hπ.measurable
  have hm₂ : Measurable fun ω => h (π₁ (π₂ ω)) := hm₁.comp hd₂.1.measurable
  obtain ⟨N, hN, hNe⟩ := exists_version_field SB hD hC (P'.map g)
  have hlg : P₂.map g₂ = P'.map g := by
    have h1 := congrArg (Measure.map Prod.snd) hlaw
    rwa [Measure.map_map measurable_snd (hm₂.prodMk hgm₂), Measure.map_map measurable_snd (hmπ.prodMk hgm)] at h1
  have e1 : ∀ᵐ ω ∂P₂, ∀ p, M (h (π₁ (π₂ ω))) p = N (g₂ ω) p := by
    have h3 : ∀ᵐ ω ∂P₂, ∀ p : E × E, N (g₂ ω) p = intDist (D (g₂ ω)).toExtMetric C p.1 p.2 := by
      rw [← hlg] at hNe
      exact ae_of_ae_map hgm₂.aemeasurable hNe
    filter_upwards [h3, hd₂.1.quasiMeasurePreserving.ae hMe, hD.loc' P₂ (fun ω => g₁ (π₂ ω)) g₂ (ST.IsAdmissible.comp hd₂.1 hg₁) hg₂ W (by
      filter_upwards [hd₂.1.quasiMeasurePreserving.ae he₁, he₂] with ω h4 h5
      rw [← h4, h5])] with ω h4 h5 h6 p
    rw [h4 p, h5 p, h6 C hCW]
  have hU : LQGMetric.UMeasurableSet {b : 𝓓'(U, ℝ) × 𝓓'((⊤ : Opens E), ℝ) | ∀ p, M b.1 p = N b.2 p} :=
    LQGMetric.UMeasurableSet.setOf_forall (S := {b : (𝓓'(U, ℝ) × 𝓓'((⊤ : Opens E), ℝ)) × (E × E) | M b.1.1 b.2 = N b.1.2 b.2})
      (measurableSet_eq_fun (hM.comp (by fun_prop : Measurable fun b : (𝓓'(U, ℝ) × 𝓓'((⊤ : Opens E), ℝ)) × (E × E) => (b.1.1, b.2)))
        (hN.comp (by fun_prop : Measurable fun b : (𝓓'(U, ℝ) × 𝓓'((⊤ : Opens E), ℝ)) × (E × E) => (b.1.2, b.2))))
  have e2 := ae_map_of_um (hm₂.prodMk hgm₂) hU e1
  rw [hlaw] at e2
  filter_upwards [ae_of_ae_map (hmπ.prodMk hgm).aemeasurable e2, ae_of_ae_map hgm.aemeasurable hNe] with ω h4 h5 p
  exact (h4 p).trans (h5 p)

end AllChargeCovariance.Plane
