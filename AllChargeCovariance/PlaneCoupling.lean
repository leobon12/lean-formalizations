import AllChargeCovariance.PlaneCopy
import AllChargeCovariance.PlaneVersion
import AllChargeCovariance.StatementCheckInternal
import SupercriticalConformalCovariance.Transport.FactorCriterion

/-!
# Couplings of a field with admissible fields (every dimension)

`E` is `ℝ^d` or `ℂ`. The definitions are those of the statement (`IsAdmissible`, `restr`, `cylinder`).

* `NiceRule D`: the three properties of a whole-space assignment `g ↦ D_g` which are used for domain metrics: joint measurability; `D_g`-convergence implies
  Euclidean convergence; pathwise locality. No charge, no Weyl law, no scaling, no finiteness.
* `Coupled W P h`: on some extension of the probability space `h|_W = g|_W` with `g` admissible.
* `Coupled.copy`: then there is such an extension over any space on which the field has the same law, which moreover reflects almost sure statements (`Descends`).
* `exists_functional`: for compact `C ⊆ W` the internal metric `D_g(·,·;C)` is a jointly Borel function of `h` and the two points.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter
open PositiveQMetric LQGMetric.MetricGeometry
open scoped Distributions ENNReal Topology

namespace AllChargeCovariance.Plane

attribute [local instance] cylinder

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [IsLocallyFiniteMeasure (volume : Measure E)]

/-- What is used of the whole-space metric. -/
structure NiceRule (D : 𝓓'((⊤ : Opens E), ℝ) → LSCMetric E) : Prop where
  meas : Measurable fun q : 𝓓'((⊤ : Opens E), ℝ) × (E × E) => D q.1 q.2
  cont : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (g : Ω → 𝓓'((⊤ : Opens E), ℝ)), IsAdmissible g P →
    ∀ᵐ ω ∂P, Continuous (D (g ω)).toExtMetric.val
  loc : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (g₁ g₂ : Ω → 𝓓'((⊤ : Opens E), ℝ)), IsAdmissible g₁ P → IsAdmissible g₂ P →
    ∀ W : Opens E, (∀ᵐ ω ∂P, restr W (g₁ ω) = restr W (g₂ ω)) → ∀ᵐ ω ∂P, (D (g₁ ω)).toExtMetric.internal W = (D (g₂ ω)).toExtMetric.internal W

/-- Locality, for all subsets of `W` at once. -/
theorem NiceRule.loc' {D : 𝓓'((⊤ : Opens E), ℝ) → LSCMetric E} (hD : NiceRule D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (g₁ g₂ : Ω → 𝓓'((⊤ : Opens E), ℝ)) (h₁ : IsAdmissible g₁ P) (h₂ : IsAdmissible g₂ P) (W : Opens E) (h : ∀ᵐ ω ∂P, restr W (g₁ ω) = restr W (g₂ ω)) :
    ∀ᵐ ω ∂P, ∀ S ⊆ (W : Set E), ∀ x y, intDist (D (g₁ ω)).toExtMetric S x y = intDist (D (g₂ ω)).toExtMetric S x y := by
  filter_upwards [hD.loc P g₁ g₂ h₁ h₂ W h] with ω hω S hS x y
  exact intDist_congr_subset hS (fun x hx z hz => congrFun hω (⟨x, hx⟩, ⟨z, hz⟩)) x y

/-- The distribution of a continuous function depends measurably on the function. -/
theorem measurable_ofFun : Measurable fun f : C(E, ℝ) => (Distribution.ofFun ⊤ f volume ⊤ : 𝓓'((⊤ : Opens E), ℝ)) := by
  have := FiniteDimensional.proper ℝ E
  have hl : ∀ u : C(E, ℝ), LocallyIntegrableOn u ((⊤ : Opens E) : Set E) volume := fun u => u.continuous.locallyIntegrable.locallyIntegrableOn _
  refine ST.measurable_cylinder_iff.2 fun ψ => ?_
  have h1 : Measurable (Function.uncurry fun (f : C(E, ℝ)) (x : E) => ψ x * f x) := by
    have h2 : Measurable (Function.uncurry fun (x : E) (f : C(E, ℝ)) => f x) :=
      measurable_uncurry_of_continuous_of_measurable (fun f => f.continuous) fun x => ContinuousMap.measurable_eval x
    exact (ψ.continuous.measurable.comp measurable_snd).mul (h2.comp measurable_swap)
  have h3 : Measurable fun f : C(E, ℝ) => ∫ x, ψ x * f x := (h1.stronglyMeasurable.integral_prod_right (ν := (volume : Measure E))).measurable
  have h4 : (fun f : C(E, ℝ) => Distribution.ofFun ⊤ f volume ⊤ ψ) = fun f : C(E, ℝ) => ∫ x, ψ x * f x := funext fun f => Distribution.ofFun_apply (hl f)
  exact h4 ▸ h3

theorem isWholeSpaceField_of_comp {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} {π : Ω' → Ω} (hπ : MeasurePreserving π P' P)
    {g : Ω → 𝓓'((⊤ : Opens E), ℝ)} (hm : Measurable g) (hg : IsWholeSpaceField (fun ω' => g (π ω')) P') : IsWholeSpaceField g P where
  measurable := hm
  gaussian := by
    have hm' : ∀ ψ : 𝓓((⊤ : Opens E), ℝ), Measurable fun ω => g ω ψ := ST.measurable_cylinder_iff.1 hm
    have hY : ∀ I : Finset {ψ : 𝓓((⊤ : Opens E), ℝ) // ∫ z, ψ z = 0}, Measurable fun ω => I.restrict fun ψ : {ψ : 𝓓((⊤ : Opens E), ℝ) // ∫ z, ψ z = 0} => g ω ψ.1 :=
      fun I => measurable_pi_iff.2 fun i => hm' _
    refine ⟨fun I => ⟨(hY I).aemeasurable, ?_⟩⟩
    have h := (hg.gaussian.hasGaussianLaw I).isGaussian_map
    rw [← hπ.map_eq, Measure.map_map (hY I) hπ.measurable]
    exact h
  centered ψ := by
    have hm' : Measurable fun ω => g ω ψ.1 := ST.measurable_cylinder_iff.1 hm ψ.1
    rw [← hπ.map_eq, integral_map hπ.measurable.aemeasurable hm'.aestronglyMeasurable]
    exact hg.centered ψ
  covariance_eq ψ χ := by
    have hm' : ∀ ψ : 𝓓((⊤ : Opens E), ℝ), Measurable fun ω => g ω ψ := ST.measurable_cylinder_iff.1 hm
    rw [← hg.covariance_eq ψ χ, ← hπ.map_eq, covariance_map (hm' _).aestronglyMeasurable (hm' _).aestronglyMeasurable hπ.measurable.aemeasurable]
    rfl

/-- Admissibility only depends on the joint law of the field and its continuous part. -/
theorem isAdmissible_of_law {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} [IsFiniteMeasure P'] {g : Ω' → 𝓓'((⊤ : Opens E), ℝ)}
    {f : Ω' → C(E, ℝ)} (hg : Measurable g) (hf : Measurable f) (H : IsWholeSpaceField (fun ω => g ω - Distribution.ofFun ⊤ (f ω) volume ⊤) P')
    {Z : Ω → 𝓓'((⊤ : Opens E), ℝ) × C(E, ℝ)} (hZ : Measurable Z) (hl : P.map Z = P'.map fun ω => (g ω, f ω)) : IsAdmissible (fun ω => (Z ω).1) P := by
  have hk : Measurable fun b : 𝓓'((⊤ : Opens E), ℝ) × C(E, ℝ) => b.1 - Distribution.ofFun ⊤ b.2 volume ⊤ := by
    refine ST.measurable_cylinder_iff.2 fun ψ => ?_
    exact ((ST.measurable_cylinder_iff.1 measurable_id ψ).comp measurable_fst).sub ((ST.measurable_cylinder_iff.1 measurable_ofFun ψ).comp measurable_snd)
  have h1 : IsWholeSpaceField (fun b : 𝓓'((⊤ : Opens E), ℝ) × C(E, ℝ) => b.1 - Distribution.ofFun ⊤ b.2 volume ⊤) (P'.map fun ω => (g ω, f ω)) :=
    isWholeSpaceField_of_comp (P' := P') (π := fun ω => (g ω, f ω)) ⟨hg.prodMk hf, rfl⟩ hk H
  exact ⟨measurable_fst.comp hZ, fun ω => (Z ω).2, measurable_snd.comp hZ, ST.IsWholeSpaceField.comp (π := Z) ⟨hZ, hl⟩ h1⟩

/-- On some extension of the probability space, `h|_W = g|_W` for an admissible `g`. -/
def Coupled {U : Opens E} (W : Opens E) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → 𝓓'(U, ℝ)) : Prop :=
  ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (g : Ω' → 𝓓'((⊤ : Opens E), ℝ)),
    MeasurePreserving π P' P ∧ IsAdmissible g P' ∧ ∀ᵐ ω' ∂P', restr W (h (π ω')) = restr W (g ω')

theorem isProb_of_mp {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} {π : Ω' → Ω}
    (hπ : MeasurePreserving π P' P) : IsProbabilityMeasure P' :=
  ⟨by rw [← hπ.measure_preimage MeasurableSet.univ.nullMeasurableSet |>.trans measure_univ, preimage_univ]⟩

variable (SB : ∀ U : Opens E, StandardBorelSpace 𝓓'(U, ℝ))
include SB

theorem standardBorel_pair : StandardBorelSpace (𝓓'((⊤ : Opens E), ℝ) × C(E, ℝ)) := by
  have := FiniteDimensional.proper ℝ E
  have := SB ⊤
  infer_instance

/-- **Couplings can be copied** to an extension which reflects almost sure statements, over any space on which the field has the same law. -/
theorem exists_coupling_copy {U W : Opens E} {Ω Ω₁ : Type} [MeasurableSpace Ω] [MeasurableSpace Ω₁] {P : Measure Ω} [IsProbabilityMeasure P] {P₁ : Measure Ω₁}
    [IsProbabilityMeasure P₁] {h : Ω → 𝓓'(U, ℝ)} {h₁ : Ω₁ → 𝓓'(U, ℝ)} (hm : Measurable h) (hm₁ : Measurable h₁) (hlaw : P.map h = P₁.map h₁)
    {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} {π : Ω' → Ω₁} {g : Ω' → 𝓓'((⊤ : Opens E), ℝ)}
    (hπ : MeasurePreserving π P' P₁) (hga : IsAdmissible g P') (he : ∀ᵐ ω' ∂P', restr W (h₁ (π ω')) = restr W (g ω')) :
    ∃ (Ω'' : Type) (_ : MeasurableSpace Ω'') (P'' : Measure Ω'') (_ : IsProbabilityMeasure P'') (π' : Ω'' → Ω) (g' : Ω'' → 𝓓'((⊤ : Opens E), ℝ)),
      Descends P P'' π' ∧ IsAdmissible g' P'' ∧ (∀ᵐ ω' ∂P'', restr W (h (π' ω')) = restr W (g' ω')) ∧
        P''.map (fun ω' => (h (π' ω'), g' ω')) = P'.map (fun ω' => (h₁ (π ω'), g ω')) := by
  obtain ⟨hg, f, hf, H⟩ := hga
  have hP' := isProb_of_mp hπ
  have hsb := standardBorel_pair SB
  have hsW := SB W
  have hYm : Measurable fun ω' => (g ω', f ω') := hg.prodMk hf
  have hl : P.map h = P'.map (fun ω' => h₁ (π ω')) := by
    rw [hlaw, ← hπ.map_eq, Measure.map_map hm₁ hπ.measurable]
    rfl
  have hm₂ : Measurable fun ω' => h₁ (π ω') := hm₁.comp hπ.measurable
  have hmf : Measurable fun q : Ω × (𝓓'((⊤ : Opens E), ℝ) × C(E, ℝ)) => (h q.1, q.2) := (hm.comp measurable_fst).prodMk measurable_snd
  have hmg : Measurable fun ω' => (h₁ (π ω'), (g ω', f ω')) := hm₂.prodMk hYm
  obtain ⟨R, hRp, hd, hRl⟩ := exists_copy P P' hm hm₂ hYm hl
  refine ⟨Ω × (𝓓'((⊤ : Opens E), ℝ) × C(E, ℝ)), inferInstance, R, hRp, Prod.fst, fun q => q.2.1, hd, ?_, ?_, ?_⟩
  · refine isAdmissible_of_law hg hf H measurable_snd ?_
    have h1 := congrArg (Measure.map Prod.snd) hRl
    rwa [Measure.map_map measurable_snd hmf, Measure.map_map measurable_snd hmg] at h1
  · have hS : MeasurableSet {b : 𝓓'(U, ℝ) × (𝓓'((⊤ : Opens E), ℝ) × C(E, ℝ)) | restr W b.1 = restr W b.2.1} :=
      measurableSet_eq_fun (ST.measurable_restr W measurable_fst) (ST.measurable_restr W (measurable_fst.comp measurable_snd))
    have h1 : ∀ᵐ b ∂(P'.map fun ω' => (h₁ (π ω'), (g ω', f ω'))), restr W b.1 = restr W b.2.1 :=
      (ae_map_iff hmg.aemeasurable hS).2 he
    rw [← hRl] at h1
    exact ae_of_ae_map hmf.aemeasurable h1
  · have hq : Measurable fun b : 𝓓'(U, ℝ) × (𝓓'((⊤ : Opens E), ℝ) × C(E, ℝ)) => (b.1, b.2.1) := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    have h1 := congrArg (Measure.map fun b : 𝓓'(U, ℝ) × (𝓓'((⊤ : Opens E), ℝ) × C(E, ℝ)) => (b.1, b.2.1)) hRl
    rwa [Measure.map_map hq hmf, Measure.map_map hq hmg] at h1

theorem Coupled.copy {U W : Opens E} {Ω Ω₁ : Type} [MeasurableSpace Ω] [MeasurableSpace Ω₁] {P : Measure Ω} [IsProbabilityMeasure P] {P₁ : Measure Ω₁}
    [IsProbabilityMeasure P₁] {h : Ω → 𝓓'(U, ℝ)} {h₁ : Ω₁ → 𝓓'(U, ℝ)} (hm : Measurable h) (hm₁ : Measurable h₁) (hlaw : P.map h = P₁.map h₁)
    (hC : Coupled W P₁ h₁) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P') (π : Ω' → Ω) (g : Ω' → 𝓓'((⊤ : Opens E), ℝ)),
      Descends P P' π ∧ IsAdmissible g P' ∧ ∀ᵐ ω' ∂P', restr W (h (π ω')) = restr W (g ω') := by
  obtain ⟨Ω', _, P', π, g, hπ, hg, he⟩ := hC
  obtain ⟨Ω'', i, P'', hP, π', g', h1, h2, h3, -⟩ := exists_coupling_copy SB hm hm₁ hlaw hπ hg he
  exact ⟨Ω'', i, P'', hP, π', g', h1, h2, h3⟩

/-- The coupling can be made over any extension of the probability space. -/
theorem Coupled.copy_ext {U W : Opens E} {Ω Ω₁ : Type} [MeasurableSpace Ω] [MeasurableSpace Ω₁] {P : Measure Ω} [IsProbabilityMeasure P] {P₁ : Measure Ω₁}
    [IsProbabilityMeasure P₁] {h : Ω → 𝓓'(U, ℝ)} (hm : Measurable h) (hC : Coupled W P h) {π₁ : Ω₁ → Ω} (hπ₁ : MeasurePreserving π₁ P₁ P) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P') (π : Ω' → Ω₁) (g : Ω' → 𝓓'((⊤ : Opens E), ℝ)),
      Descends P₁ P' π ∧ IsAdmissible g P' ∧ ∀ᵐ ω' ∂P', restr W (h (π₁ (π ω'))) = restr W (g ω') :=
  Coupled.copy SB (h := fun ω => h (π₁ ω)) (hm.comp hπ₁.measurable) hm (by rw [← hπ₁.map_eq, Measure.map_map hm hπ₁.measurable]; rfl) hC

/-- **The internal metric of a compact subset of `W` is a Borel function of the field**, almost surely at all pairs of points. -/
theorem exists_functional {D : 𝓓'((⊤ : Opens E), ℝ) → LSCMetric E} (hD : NiceRule D) {U W : Opens E} {C : Set E} (hC : IsCompact C) (hCW : C ⊆ (W : Set E))
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → 𝓓'(U, ℝ)} (hm : Measurable h) {g : Ω → 𝓓'((⊤ : Opens E), ℝ)} (hg : IsAdmissible g P)
    (he : ∀ᵐ ω ∂P, restr W (h ω) = restr W (g ω)) :
    ∃ M : 𝓓'(U, ℝ) → E × E → ℝ≥0∞, Measurable (fun q : 𝓓'(U, ℝ) × (E × E) => M q.1 q.2) ∧
      ∀ᵐ ω ∂P, ∀ p : E × E, M (h ω) p = intDist (D (g ω)).toExtMetric C p.1 p.2 := by
  have := FiniteDimensional.proper ℝ E
  have hsT := SB ⊤
  have hsW := SB W
  have hsb := standardBorel_pair SB
  obtain ⟨hgm, f, hf, H⟩ := id hg
  refine exists_version (Eventually.of_forall fun ω => lsc_intDist (D (g ω)) hC) fun O hO => ?_
  let Z0 : 𝓓'((⊤ : Opens E), ℝ) → ℝ≥0∞ := fun k => ⨅ p ∈ O, intDist (D k).toExtMetric C p.1 p.2
  obtain ⟨G0, hG0, hG0m⟩ := exists_borel_of_um' P g (f := Z0) fun a => by
    simpa only [Z0, iInf_lt_iff, exists_prop] using umeasurable_intDist hD.meas hC hO a
  have hG0e : ∀ᵐ ω ∂P, Z0 (g ω) = G0 (g ω) := ae_of_ae_map hgm.aemeasurable hG0m
  have hYm : Measurable fun ω => (g ω, f ω) := hgm.prodMk hf
  have hmf : Measurable fun q : Ω × (𝓓'((⊤ : Opens E), ℝ) × C(E, ℝ)) => (h q.1, q.2) := (hm.comp measurable_fst).prodMk measurable_snd
  let ν := LQGMetric.condCopyMeasure (fun ω => (g ω, f ω)) h P hm
  have hsnd := LQGMetric.condCopyMeasure_map_snd (μ := P) (X := h) (Y := fun ω => (g ω, f ω)) hm hYm
  have hfst := LQGMetric.condCopyMeasure_fst (Y := fun ω => (g ω, f ω)) (μ := P) hm
  have hπ : MeasurePreserving (Prod.fst : Ω × (𝓓'((⊤ : Opens E), ℝ) × C(E, ℝ)) → Ω) ν P := ⟨measurable_fst, hfst⟩
  have hlaw2 : ν.map Prod.snd = P.map fun ω => (g ω, f ω) := by
    have h1 := congrArg (Measure.map Prod.snd) hsnd
    rwa [Measure.map_map measurable_snd hmf, Measure.map_map measurable_snd (hm.prodMk hYm)] at h1
  have ha1 : IsAdmissible (fun q : Ω × (𝓓'((⊤ : Opens E), ℝ) × C(E, ℝ)) => g q.1) ν := ST.IsAdmissible.comp hπ hg
  have ha2 : IsAdmissible (fun q : Ω × (𝓓'((⊤ : Opens E), ℝ) × C(E, ℝ)) => q.2.1) ν := isAdmissible_of_law hgm hf H measurable_snd hlaw2
  have he1 : ∀ᵐ q ∂ν, restr W (h q.1) = restr W (g q.1) := hπ.quasiMeasurePreserving.ae he
  have he2 : ∀ᵐ q ∂ν, restr W (h q.1) = restr W q.2.1 := by
    have hS : MeasurableSet {b : 𝓓'(U, ℝ) × (𝓓'((⊤ : Opens E), ℝ) × C(E, ℝ)) | restr W b.1 = restr W b.2.1} :=
      measurableSet_eq_fun (ST.measurable_restr W measurable_fst) (ST.measurable_restr W (measurable_fst.comp measurable_snd))
    have h1 : ∀ᵐ b ∂(P.map fun ω => (h ω, (g ω, f ω))), restr W b.1 = restr W b.2.1 := (ae_map_iff (hm.prodMk hYm).aemeasurable hS).2 he
    rw [← hsnd] at h1
    exact ae_of_ae_map hmf.aemeasurable h1
  have hz1 : ∀ᵐ q ∂ν, Z0 (g q.1) = G0 (g q.1) := hπ.quasiMeasurePreserving.ae hG0e
  have hz2 : ∀ᵐ q ∂ν, Z0 q.2.1 = G0 q.2.1 := by
    have h1 := hG0m
    have h2 : (ν.map fun q => q.2.1) = P.map g := by
      have h3 := congrArg (Measure.map Prod.fst) hlaw2
      rwa [Measure.map_map measurable_fst measurable_snd, Measure.map_map measurable_fst hYm] at h3
    rw [← h2] at h1
    exact ae_of_ae_map (measurable_fst.comp measurable_snd).aemeasurable h1
  have hdet := SupercriticalConformalCovariance.Transport.ae_determined_of_data_copy_eq P h (fun ω => (g ω, f ω)) (fun b => G0 b.1) hm hYm (hG0.comp measurable_fst) (by
    filter_upwards [hz1, hz2, hD.loc' ν _ _ ha1 ha2 W (by filter_upwards [he1, he2] with q e1 e2; rw [← e1, e2])] with q e1 e2 e3
    rw [← e1, ← e2]
    simp only [Z0, e3 C hCW])
  obtain ⟨G, hG, hGe⟩ := hdet
  refine ⟨G, hG, ?_⟩
  filter_upwards [hG0e, hGe] with ω e1 e2
  exact e1.trans e2

end AllChargeCovariance.Plane
