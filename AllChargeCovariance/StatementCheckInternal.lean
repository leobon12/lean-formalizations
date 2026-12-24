import AllChargeCovariance.StatementCheckMetric
import SupercriticalConformalCovariance.Domain.Locality
import SupercriticalConformalCovariance.Domain.Sample
import HigherDimLQGMetric.Modulus.Tilt

/-!
# The internal metric of the whole-space metric is a domain metric

`isDomainMetric_internal` (`d ≥ 3`) and `isDomainMetric_internal_plane`: for an admissible field `g` on the whole space and any open `U`, the internal metric `D_g(·,·;U)` satisfies all clauses of
`IsDomainMetric` for `g|_U`. So the definition is not void, and it gives the usual object where the usual object is defined.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set
open PositiveQMetric LQGMetric.MetricGeometry
open scoped Distributions ENNReal

namespace AllChargeCovariance.ST

section Generic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- A whole-space field stays one on an extension of the probability space. -/
theorem IsWholeSpaceField.comp {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} {π : Ω' → Ω} (hπ : MeasurePreserving π P' P)
    {g : Ω → 𝓓'((⊤ : Opens E), ℝ)} (hg : IsWholeSpaceField g P) : IsWholeSpaceField (fun ω' => g (π ω')) P' where
  measurable := hg.measurable.comp hπ.measurable
  gaussian := by
    have hm : ∀ ψ : 𝓓((⊤ : Opens E), ℝ), Measurable fun ω => g ω ψ := measurable_cylinder_iff.1 hg.measurable
    refine ⟨fun I => ⟨(measurable_pi_iff.2 fun i => (hm _).comp hπ.measurable).aemeasurable, ?_⟩⟩
    have h := (hg.gaussian.hasGaussianLaw I).isGaussian_map
    have hY : Measurable fun ω => I.restrict fun ψ : {ψ : 𝓓((⊤ : Opens E), ℝ) // ∫ z, ψ z = 0} => g ω ψ.1 := measurable_pi_iff.2 fun i => hm _
    rw [← hπ.map_eq, Measure.map_map hY hπ.measurable] at h
    exact h
  centered ψ := by
    have hm : Measurable fun ω => g ω ψ.1 := measurable_cylinder_iff.1 hg.measurable ψ.1
    have h : ∫ ω, g ω ψ.1 ∂(P'.map π) = ∫ ω', g (π ω') ψ.1 ∂P' := integral_map hπ.measurable.aemeasurable hm.aestronglyMeasurable
    rw [← h, hπ.map_eq]
    exact hg.centered ψ
  covariance_eq ψ χ := by
    have hm : ∀ ψ : 𝓓((⊤ : Opens E), ℝ), Measurable fun ω => g ω ψ := measurable_cylinder_iff.1 hg.measurable
    rw [← hg.covariance_eq ψ χ, ← hπ.map_eq, covariance_map (hm _).aestronglyMeasurable (hm _).aestronglyMeasurable hπ.measurable.aemeasurable]
    rfl

omit [FiniteDimensional ℝ E] in
theorem IsAdmissible.comp {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} {π : Ω' → Ω} (hπ : MeasurePreserving π P' P)
    {g : Ω → 𝓓'((⊤ : Opens E), ℝ)} (hg : IsAdmissible g P) : IsAdmissible (fun ω' => g (π ω')) P' := by
  obtain ⟨hm, f, hf, H⟩ := hg
  exact ⟨hm.comp hπ.measurable, fun ω' => f (π ω'), hf.comp hπ.measurable, IsWholeSpaceField.comp hπ H⟩

omit [FiniteDimensional ℝ E] in
/-- The internal metric is a domain metric, from two properties of `D`: `D`-convergence implies Euclidean convergence, and pathwise locality. -/
theorem isDomainMetric_internal_of (D : 𝓓'((⊤ : Opens E), ℝ) → LSCMetric E)
    (hcont : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (g : Ω → 𝓓'((⊤ : Opens E), ℝ)), IsAdmissible g P →
      ∀ᵐ ω ∂P, Continuous (D (g ω)).toExtMetric.val)
    (hloc : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (g₁ g₂ : Ω → 𝓓'((⊤ : Opens E), ℝ)), IsAdmissible g₁ P → IsAdmissible g₂ P →
      ∀ W : Opens E, (∀ᵐ ω ∂P, restr W (g₁ ω) = restr W (g₂ ω)) → ∀ᵐ ω ∂P, (D (g₁ ω)).toExtMetric.internal W = (D (g₂ ω)).toExtMetric.internal W)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {g : Ω → 𝓓'((⊤ : Opens E), ℝ)} (hg : IsAdmissible g P) (U : Opens E) :
    IsDomainMetric D P (fun ω => restr U (g ω)) fun ω => (D (g ω)).toExtMetric.internalMetric U where
  length := Filter.Eventually.of_forall fun ω => (D (g ω)).toExtMetric.internalMetric_isLength U
  curves := by
    filter_upwards [hcont P g hg] with ω h γ a b hγ _
    have h1 : ContinuousOn (fun t => (D (g ω)).toExtMetric.pt (γ t : E)) (Icc a b) := by
      have h2 : Continuous fun z : ((D (g ω)).toExtMetric.internalMetric U).Space => (D (g ω)).toExtMetric.pt (((D (g ω)).toExtMetric.internalMetric U).val z : E) := by
        refine EMetric.continuous_iff.2 fun x ε hε => ⟨ε, hε, fun y hy => lt_of_le_of_lt ?_ hy⟩
        exact (D (g ω)).toExtMetric.le_internal U (_, _)
      exact h2.comp_continuousOn hγ.2
    exact Topology.IsInducing.subtypeVal.continuousOn_iff.2 (h.comp_continuousOn h1)
  local_eq W hWU Ω' _ P' π g' hπ hg' he := by
    have hP' : IsProbabilityMeasure P' := ⟨by rw [← hπ.measure_preimage MeasurableSet.univ.nullMeasurableSet |>.trans measure_univ, preimage_univ]⟩
    have h1 : ∀ᵐ ω' ∂P', restr W (g (π ω')) = restr W (g' ω') := he.mono fun ω' h => by rw [← h, restr_restr hWU le_top]
    filter_upwards [hloc P' _ g' (IsAdmissible.comp hπ hg) hg' W h1] with ω' h x y hx hy
    exact ((D (g (π ω'))).toExtMetric.internalMetric_internal hWU (⟨x, hx⟩, ⟨y, hy⟩)).trans (congrFun h (⟨x, hx⟩, ⟨y, hy⟩))

end Generic

/-! ## `d ≥ 3` -/

variable {d : ℕ}

open HigherDimLQGMetric in
/-- **Pathwise locality**: if two admissible fields on one space agree on `W`, their internal metrics on `W` agree. (The functional of the axiom (A2) may depend on the law; it is applied to a
fair mixture of the two laws.) -/
theorem ae_internal_eq {ψ q : ℝ} {D : PositiveQMetric.Distribution d → LSCMetric (Space d)} (hD : NonposCharge.IsStrongExpMetric ψ q D) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (g₁ g₂ : Ω → PositiveQMetric.Distribution d) (h₁ : IsLGFPlusCont g₁ P) (h₂ : IsLGFPlusCont g₂ P) (W : Opens (Space d))
    (h : ∀ᵐ ω ∂P, restrictTo W (g₁ ω) = restrictTo W (g₂ ω)) : ∀ᵐ ω ∂P, (D (g₁ ω)).toExtMetric.internal W = (D (g₂ ω)).toExtMetric.internal W := by
  let g : Bool → Ω → PositiveQMetric.Distribution d := fun b => cond b g₁ g₂
  have hg : ∀ b, IsLGFPlusCont (g b) P := fun b => by cases b <;> assumption
  choose f hfm hfg using fun b => (hg b).2
  obtain ⟨w, hw0, hw1⟩ := SmallGammaGeodesics.CC.exists_pos_weights Bool
  let M := SmallGammaGeodesics.CC.mixMeasure w fun _ : Bool => P
  have hM : IsProbabilityMeasure M := SmallGammaGeodesics.CC.isProbabilityMeasure_mixMeasure hw1
  let Y : (Σ _ : Bool, Ω) → PositiveQMetric.Distribution d := fun p => g p.1 p.2
  let F : (Σ _ : Bool, Ω) → C(Space d, ℝ) := fun p => f p.1 p.2
  have hX : Measurable fun p => Y p - ofCont (F p) := SmallGammaGeodesics.CC.measurable_of_sigma fun b => (hfg b).measurable
  have hY : IsLGFPlusCont Y M := by
    refine ⟨SmallGammaGeodesics.CC.measurable_of_sigma fun b => (hg b).1, F, SmallGammaGeodesics.CC.measurable_of_sigma fun b => hfm b, ?_⟩
    refine w3b_isWholeSpaceLGF_of_map_pairProc_eq (hfg true) hX ?_
    rw [SmallGammaGeodesics.CC.map_mixMeasure (measurable_pairProc hX)]
    have e : ∀ b, P.map (fun ω => pairProc (fun p => Y p - ofCont (F p)) ⟨b, ω⟩) = P.map (pairProc fun ω => g true ω - ofCont (f true ω)) :=
      fun b => (hfg b).map_pairProc_eq (hfg true)
    simp only [e]
    exact SmallGammaGeodesics.CC.sum_smul_eq_of_tsum_eq_one hw1 _
  obtain ⟨G, -, hG⟩ := hD.locality M Y hY W
  have h3 := SmallGammaGeodesics.CC.ae_of_ae_mixMeasure hw0 hG
  filter_upwards [h3 true, h3 false, h] with ω e1 e2 e3
  funext p
  exact (e1 p).trans ((congrArg (fun k => G k p) e3).trans (e2 p).symm)

/-- **The internal metric is a domain metric**, `d ≥ 3`, every sign of the charge. -/
theorem isDomainMetric_internal (hd : 3 ≤ d) {ψ q : ℝ} (hψ : 0 < ψ) {D : Distribution d → LSCMetric (Space d)} (hD : IsStrongMetric ψ q D) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {g : Ω → Distribution d} (hg : HigherDimLQGMetric.IsLGFPlusCont g P) (U : Opens (Space d)) :
    IsDomainMetric (E := Space d) D P (fun ω => restr U (g ω)) fun ω => (D (g ω)).toExtMetric.internalMetric U :=
  isDomainMetric_internal_of (E := Space d) D
    (fun P _ g hg => (NonposCharge.Proofs.axioms_locallyRegular hd hψ hD.strong P g ((isAdmissible_iff_LGF g P).1 hg)).mono fun _ h => h.continuous_val)
    (fun P _ g₁ g₂ h₁ h₂ W h => ae_internal_eq hD.strong P g₁ g₂ ((isAdmissible_iff_LGF g₁ P).1 h₁) ((isAdmissible_iff_LGF g₂ P).1 h₂) W h)
    ((isAdmissible_iff_LGF g P).2 hg) U

/-! ## The plane -/

theorem isDomainMetric_internal_plane {ψ : Set.Ioi (0 : ℝ)} {Q : ℝ} {D : LQGMetric.DistC → SupercriticalLQGUniqueness.LSCMetric}
    (hD : SupercriticalLQGUniqueness.IsStrongLQGMetric ψ Q D) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {g : Ω → LQGMetric.DistC}
    (hg : LQGMetric.IsGFFPlusCont g P) (U : Opens ℂ) :
    IsDomainMetric (E := ℂ) (fun k => LSCMetric.ofPlanar (D k)) P (fun ω => restr U (g ω)) fun ω => (LSCMetric.ofPlanar (D (g ω))).toExtMetric.internalMetric U :=
  isDomainMetric_internal_of (E := ℂ) (fun k => LSCMetric.ofPlanar (D k))
    (fun P _ g hg => (SupercriticalConformalCovariance.Domain.ae_sample_of_isGFFPlusCont hD P g ((isAdmissible_iff_GFF g P).1 hg)).mono fun _ h => h.1)
    (fun _ _ g₁ g₂ h₁ h₂ W h => (SupercriticalConformalCovariance.Domain.ae_internal_eq_of_ae_restrictTo_eq_lsc hD ((isAdmissible_iff_GFF g₁ _).1 h₁)
      ((isAdmissible_iff_GFF g₂ _).1 h₂) W h).mono fun _ e => funext fun p => by
        rw [ExtMetric.internal_eq_iInf_len, ExtMetric.internal_eq_iInf_len]; exact congrFun e p)
    ((isAdmissible_iff_GFF g P).2 hg) U

end AllChargeCovariance.ST
