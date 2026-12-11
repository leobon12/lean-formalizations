import GMCTilings.Prototype.Statement
import GMCTilings.Prototype.Bridges
import GMCTilings.Cone.Discharged
import GMCTilings.Cone.Measurable
import GMCTilings.Cone.RadialDist
import GMCTilings.Cone.Spherical
import GMCTilings.Field.ConeInput
import GMCTilings.Poisson.Exists
import GMCTilings.Poisson.Kernel
import GMCTilings.Voronoi.WalkExists
import GMCTilings.Voronoi.Retained
import GMCTilings.Limit.WalkLaw
import GMCTilings.Limit.Bridge5

/-!
# Specification anchors proved from committed modules (worker GST-SPEC)

For each specification anchor of `planning/ARCHITECTURE.md` §3.3 whose proof is available in committed modules, a theorem
`<anchor>_proof` with the anchor's exact statement (binders copied from `Prototype/Statement.lean` and `Prototype/Bridges.lean`; the
types are compared with the anchors by `rfl` in the scratch check of `planning/reports/GST-SPEC.md`). The provider of each is named in
its docstring and in `planning/drafts/SPEC-MAP.md`.

Anchors here: items 2, 4, 5, 6, 7, 8, 9, 14, 17, 18 and G1, G2, G3, F′, E1, E3. E3 (`IsCoxGiven.map_eq`) is proved here, by the
π-system of rectangles, after GST-W7's disintegration `IsCoxGiven.lintegral_eq` (`Limit/Cox.lean`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric

variable {d : ℕ}

/-! ### Block C (GST-W2): the cone, items 2, 4–7, and G1–G3, F′ -/

/-- Item 2 (`coneRadialLaw_isProbability`). Provider: `Cone.coneRadialLaw_isProbability_final` (`Cone/Discharged.lean`, GST-W2). -/
theorem coneRadialLaw_isProbability_proof (hd : 3 ≤ d) {κ : ℝ} (hκ : 0 < κ) :
    IsProbabilityMeasure (coneRadialLaw d κ) :=
  Cone.coneRadialLaw_isProbability_final hd hκ

/-- G1 (`aemeasurable_radialPath_normLGFLaw`). Provider: `Cone.aemeasurable_radialPath` (`Cone/Spherical.lean`, GST-W2), with `2 ≤ d`. -/
theorem aemeasurable_radialPath_normLGFLaw_proof (hd : 3 ≤ d) : AEMeasurable (radialPath (d := d)) (normLGFLaw d) :=
  Cone.aemeasurable_radialPath (by omega)

/-- G2 (`aemeasurable_sphericalPart`). Provider: `Cone.measurable_sphericalPart` (`Cone/RadialDist.lean`, GST-W2), which is stronger:
`sphericalPart` is Borel on all of `DistRd d`. -/
theorem aemeasurable_sphericalPart_proof (_hd : 3 ≤ d) : AEMeasurable (sphericalPart (d := d)) (normLGFLaw d) :=
  Cone.measurable_sphericalPart.aemeasurable

/-- G3 (`aemeasurable_coneKernel`). Provider: `Cone.aemeasurable_recKernel` (`Cone/Measurable.lean`, GST-W2), with the a.s.
sublinearity of the LGF radial process, `(radialInput_lgfRadialLaw hd).sublinear` (`Field/ConeInput.lean`, GST-W1). The function is
`Cone.recKernel κ` by definition. -/
theorem aemeasurable_coneKernel_proof (hd : 3 ≤ d) {κ : ℝ} (hκ : 0 < κ) :
    AEMeasurable (fun S : C(ℝ, ℝ) => ((recordMeasure κ S).restrict (Set.Ioc 0 1)).map fun t => pathShift t S)
      (lgfRadialLaw d) :=
  Cone.aemeasurable_recKernel hκ (radialInput_lgfRadialLaw hd).sublinear

/-- Item 4 (`exists_isAlphaQuantumCone`). Provider: `Cone.exists_isAlphaQuantumCone_final` (`Cone/Discharged.lean`, GST-W2). -/
theorem exists_isAlphaQuantumCone_proof (hd : 3 ≤ d) {α κ : ℝ} (hκ : 0 < κ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (h : Ω → DistRd d),
      IsAlphaQuantumCone d α κ h P :=
  Cone.exists_isAlphaQuantumCone_final hd hκ

/-- Item 5 (`IsAlphaQuantumCone.map_eq`). Provider: `Cone.IsAlphaQuantumCone_map_eq_final` (`Cone/Discharged.lean`, GST-W2). -/
theorem IsAlphaQuantumCone.map_eq_proof (hd : 3 ≤ d) {α κ : ℝ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {h : Ω → DistRd d} {h' : Ω' → DistRd d} (H : IsAlphaQuantumCone d α κ h P) (H' : IsAlphaQuantumCone d α κ h' P') :
    P.map h = P'.map h' :=
  Cone.IsAlphaQuantumCone_map_eq_final hd H H'

/-- Item 6 (`tendsto_levelAverage`). Provider: `Cone.tendsto_levelAverage_final` (`Cone/Discharged.lean`, GST-W2). -/
theorem tendsto_levelAverage_proof (hd : 3 ≤ d) {κ : ℝ} (hκ : 0 < κ) (T : ℝ) :
    Tendsto (fun b : ℝ => tvOn T
      ((ENNReal.ofReal b)⁻¹ • (volume.restrict (Set.Ioc 0 b)).bind (firstPassageLaw d κ)) (coneRadialLaw d κ))
      atTop (𝓝 0) :=
  Cone.tendsto_levelAverage_final hd hκ T

/-- Item 7 (`eq_coneRadialLaw_of_isFirstPassageLimit`, the faithfulness lemma of ruling G10). Provider:
`Cone.eq_coneRadialLaw_of_isFirstPassageLimit_final` (`Cone/Discharged.lean`, GST-W2). -/
theorem eq_coneRadialLaw_of_isFirstPassageLimit_proof (hd : 3 ≤ d) {κ : ℝ} (hκ : 0 < κ) {Q : Measure C(ℝ, ℝ)}
    [IsProbabilityMeasure Q] (hQ : IsFirstPassageLimit d κ Q) : Q = coneRadialLaw d κ :=
  Cone.eq_coneRadialLaw_of_isFirstPassageLimit_final hd hκ hQ

/-- F′ (`aemeasurable_firstPassageShift`). Provider: GST-W2's Borel recentring `Cone.recenterM` (`Cone/Measurable.lean`), which agrees
with `S ↦ θ_{σ_b} S` on sublinear paths (`Cone.recenterM_of_sublinear`), with the a.s. sublinearity of `lgfRadialLaw d` (GST-W1). -/
theorem aemeasurable_firstPassageShift_proof (hd : 3 ≤ d) {κ : ℝ} (hκ : 0 < κ) (b : ℝ) :
    AEMeasurable (fun S : C(ℝ, ℝ) => pathShift (firstPassage κ S b) S) (lgfRadialLaw d) := by
  refine ⟨fun S => Cone.recenterM κ (b, S), (Cone.measurable_recenterM hκ).comp measurable_prodMk_left, ?_⟩
  filter_upwards [(radialInput_lgfRadialLaw hd).sublinear] with S hS
  exact (Cone.recenterM_of_sublinear hS).symm

/-! ### Block G (GST-W5): Poisson processes, items 8, 9, and E3 -/

/-- Item 8 (`pppLaw_spec`). Provider: `Poisson.pppLaw_spec` (`Poisson/Exists.lean`, GST-W5), which needs only `[SigmaFinite M]`. -/
theorem pppLaw_spec_proof {X : Type*} [MeasurableSpace X] (M : Measure X) [SFinite M] [SigmaFinite M] :
    IsPoissonLaw M (pppLaw M) ∧ ∀ L, IsPoissonLaw M L → L = pppLaw M :=
  Poisson.pppLaw_spec M

/-- Item 9 (`measurable_pppLaw_apply`). Provider: `Poisson.measurable_pppLaw_apply` (`Poisson/Kernel.lean`, GST-W5), with exactly the
anchor's hypotheses. -/
theorem measurable_pppLaw_apply_proof {X : Type*} [MeasurableSpace X] {B : Set (Config X)} (hB : MeasurableSet B)
    {F : Type*} [MeasurableSpace F] {I : F → Measure X} (hI : Measurable I) (hσ : ∀ f, SigmaFinite (I f)) :
    Measurable fun f => pppLaw (I f) B :=
  Poisson.measurable_pppLaw_apply hB hI hσ

/-- `M ↦ pppLaw M` is a measurable map into measures, on a measurable family of σ-finite intensities. -/
theorem Spec.measurable_pppLaw_comp {X : Type*} [MeasurableSpace X] {F : Type*} [MeasurableSpace F] {I : F → Measure X}
    (hI : Measurable I) (hσ : ∀ f, SigmaFinite (I f)) : Measurable fun f => pppLaw (I f) :=
  Measure.measurable_of_measurable_coe _ fun _ hB => Poisson.measurable_pppLaw_apply hB hI hσ

/-- The joint law of a Cox pair is `law(h) ⊗ pppLaw ∘ I` (GST-W7's step `hJ` in `IsCoxGiven.lintegral_eq`, `Limit/Cox.lean`). -/
theorem Spec.IsCoxGiven.map_pair_eq {Ω F X : Type*} [MeasurableSpace Ω] [MeasurableSpace F] [MeasurableSpace X]
    {h : Ω → F} {N : Ω → Config X} {I : F → Measure X} {P : Measure Ω} [IsProbabilityMeasure P] (hc : IsCoxGiven h N I P)
    (hh : Measurable h) (κ : Kernel F (Config X)) [IsMarkovKernel κ] (hκ : ∀ f, κ f = pppLaw (I f)) :
    P.map (fun ω => (h ω, N ω)) = (P.map h) ⊗ₘ κ := by
  have hpair : Measurable fun ω => (h ω, N ω) := hh.prodMk hc.measurable
  have : IsProbabilityMeasure (P.map h) := (Measure.isProbabilityMeasure_map_iff hh.aemeasurable).2 inferInstance
  refine MeasureTheory.ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
  · rintro _ ⟨A, hA, B, hB, rfl⟩
    have hA' : MeasurableSet A := hA
    have hB' : MeasurableSet B := hB
    have hset : (fun ω => (h ω, N ω)) ⁻¹' (A ×ˢ B) = h ⁻¹' A ∩ N ⁻¹' B := rfl
    rw [Measure.map_apply hpair (hA'.prod hB'), Measure.compProd_apply_prod hA' hB',
      setLIntegral_map hA' (κ.measurable_coe hB') hh, hset, hc.joint A B hA' hB']
    simp only [hκ]
  · rw [Measure.map_apply hpair MeasurableSet.univ, Set.preimage_univ, measure_univ, measure_univ]

/-- E3 (`IsCoxGiven.map_eq`): `IsCoxGiven` pins down the joint law of `(h, N)` for a measurable σ-finite intensity kernel. Proved
here: both joint laws are `law(h) ⊗ pppLaw ∘ I` (`Spec.IsCoxGiven.map_pair_eq`), with GST-W5's `Poisson.measurable_pppLaw_apply` for
the kernel. -/
theorem IsCoxGiven.map_eq_proof {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {h : Ω → DistRd d} {h' : Ω' → DistRd d}
    {N : Ω → Config (Euc d)} {N' : Ω' → Config (Euc d)} {I : DistRd d → Measure (Euc d)}
    (hIm : Measurable I) (hIσ : ∀ f, SigmaFinite (I f)) (hh : Measurable h) (hh' : Measurable h')
    (hlaw : P.map h = P'.map h') (hN : IsCoxGiven h N I P) (hN' : IsCoxGiven h' N' I P') :
    P.map (fun ω => (h ω, N ω)) = P'.map (fun ω => (h' ω, N' ω)) := by
  let κ : Kernel (DistRd d) (Config (Euc d)) := ⟨fun f => pppLaw (I f), Spec.measurable_pppLaw_comp hIm hIσ⟩
  have : IsMarkovKernel κ := ⟨fun f => (Poisson.isPoissonLaw_pppLaw (I f)).prob⟩
  rw [Spec.IsCoxGiven.map_pair_eq hN hh κ fun _ => rfl, Spec.IsCoxGiven.map_pair_eq hN' hh' κ fun _ => rfl, hlaw]

/-! ### Walks (GST-W5, GST-W7): items 14 and E1 -/

/-- Item 14 (`exists_isWalkLaw`). Provider: `Voronoi.exists_isWalkLaw'` (`Voronoi/WalkExists.lean`, GST-W5). -/
theorem exists_isWalkLaw_proof {S : Set (Euc d)} (hS : S.Countable) {o : Euc d} (ho : o ∈ S)
    (hπ : ∀ v ∈ S, voronoiPi S v ≠ 0 ∧ voronoiPi S v ≠ ⊤) : ∃ L, IsWalkLaw S o L :=
  Voronoi.exists_isWalkLaw' hS ho hπ

/-- E1 (`IsWalkLaw.unique_of_countable`). Provider: `IsWalkLaw.unique` (`Limit/WalkLaw.lean`, GST-W7), arguments reordered. -/
theorem IsWalkLaw.unique_of_countable_proof {S : Set (Euc d)} (hS : S.Countable) {o : Euc d} (ho : o ∈ S)
    (hπ : ∀ v ∈ S, voronoiPi S v ≠ 0 ∧ voronoiPi S v ≠ ⊤) {L L' : Measure (ℕ → Euc d)}
    (hL : IsWalkLaw S o L) (hL' : IsWalkLaw S o L') : L = L' :=
  IsWalkLaw.unique hL hL' hS ho hπ

/-! ### Bridges of ruling G9: items 17, 18 -/

/-- Item 17 (`exists_retainedTilings`, as corrected by GST-SA SA#10). Provider: `Voronoi.exists_retainedTilings'`
(`Voronoi/Retained.lean`, GST-W5); the types are identical. -/
theorem exists_retainedTilings_proof {D : Set (Euc d)} (hD : Bornology.IsBounded D) {S : ℕ → Set (Euc d)}
    (hS : HasLocalGeometry S) (hfin : ∀ n R, (S n ∩ Metric.ball 0 R).Finite) (hne : ∀ᶠ n in atTop, (S n).Nonempty) :
    ∃ (n₀ : ℕ) (G : ℕ → OrthogonalTiling d), IsTilingSequenceFor G D ∧ (∀ n, Finite (G n).V) ∧ ShapeCondition G ∧
      ∀ n, IsVoronoiPatch (S (n₀ + n)) (G n) :=
  Voronoi.exists_retainedTilings' hD hS hfin hne

/-- Item 18 (`tendsto_prokhorovDist_of_stopped`, bridge 5). Provider: `Limit.tendsto_prokhorovDist_of_stopped`
(`Limit/Bridge5.lean`, GST-W7), which does not need the compact-containment hypothesis `hcons` (GST-W7 F2). -/
theorem tendsto_prokhorovDist_of_stopped_proof {L : ℕ → Measure (PathSpace d)} {X : Measure (PathSpace d)}
    [∀ n, IsProbabilityMeasure (L n)] [IsProbabilityMeasure X]
    (hstop : ∀ R : ℝ, 0 < R → Tendsto (fun n => PathSpace.prokhorovDist
      ((L n).map fun f => stoppedPath (Metric.ball 0 R) f.path) (X.map fun f => stoppedPath (Metric.ball 0 R) f.path)) atTop (𝓝 0))
    (_hcons : ∀ (T : ℝ≥0) (η : ℝ), 0 < η → ∃ R : ℝ, 0 < R ∧
      X {f | ∃ t ≤ T, f.path t ∉ Metric.ball (0 : Euc d) R} ≤ ENNReal.ofReal η) :
    Tendsto (fun n => PathSpace.prokhorovDist (L n) X) atTop (𝓝 0) :=
  Limit.tendsto_prokhorovDist_of_stopped hstop

end GMCTilings
