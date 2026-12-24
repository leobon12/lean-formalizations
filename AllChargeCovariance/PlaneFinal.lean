import AllChargeCovariance.PlaneFieldMap
import PositiveQMetric.Metric.PlanarBridge
import SupercriticalLQGUniqueness.B2.LscTop.Compact

/-!
# Theorem 1.1 in dimension 2

`coordinate_change_plane_proved` is Theorem 1.1 in dimension 2 (`Proofs.coordinate_change_plane` in `ProofFinal.lean`). It uses the finished theorem
`SupercriticalConformalCovariance.Root.conformal_covariance_all_xi` on small discs only.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Function
open PositiveQMetric LQGMetric.MetricGeometry
open scoped Topology ComplexConjugate Distributions ENNReal
open LQGMetric SupercriticalConformalCovariance
open SupercriticalLQGUniqueness (IsLFPPExponent IsStrongLQGMetric)

namespace AllChargeCovariance.Plane

attribute [local instance] cylinder

theorem standardBorel_plane (U : Opens ℂ) : StandardBorelSpace 𝓓'(U, ℝ) := LQGMetric.standardBorelSpace_distOn (U := U)

/-- The distance `D(x, y)` is jointly lower semicontinuous in the metric and the two points. -/
theorem lsc_eval_plane : LowerSemicontinuous fun p : SupercriticalLQGUniqueness.LSCMetric × (ℂ × ℂ) => p.1 p.2 := by
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun c => IsSeqClosed.isClosed fun s a hs ha => ?_
  change a.1 a.2 ≤ c
  have h1 : Tendsto (fun n => (s n).1) atTop (𝓝 a.1) := (continuous_fst.tendsto a).comp ha
  have h2 : Tendsto (fun n => (s n).1.toLSCFun) atTop (𝓝 a.1.toLSCFun) := (continuous_induced_dom.tendsto a.1).comp h1
  have h3 := (SupercriticalLQGUniqueness.LSCFun.lscTendsto_of_tendsto h2).1 (fun n => (s n).2) a.2 ((continuous_snd.tendsto a).comp ha)
  have h4 : (((a.1 a.2 : ℝ≥0∞)) : EReal) ≤ (c : EReal) := by
    refine h3.trans (liminf_le_of_frequently_le' (Eventually.of_forall fun n => ?_).frequently)
    exact EReal.coe_ennreal_le_coe_ennreal_iff.2 (hs n)
  exact EReal.coe_ennreal_le_coe_ennreal_iff.1 h4

variable {ξ : Set.Ioi (0 : ℝ)} {Q : ℝ} {D : DistC → SupercriticalLQGUniqueness.LSCMetric}

/-- A strong planar metric has the three properties used for gluing. -/
theorem niceRule_plane (hD : IsStrongLQGMetric ξ Q D) : NiceRule (E := ℂ) fun g => LSCMetric.ofPlanar (D g) where
  meas := lsc_eval_plane.measurable.comp ((hD.1.comp measurable_fst).prodMk measurable_snd)
  cont P _ g hg := (SupercriticalConformalCovariance.Domain.ae_sample_of_isGFFPlusCont hD P g ((ST.isAdmissible_iff_GFF g P).1 hg)).mono fun _ h => h.1
  loc P _ g₁ g₂ h₁ h₂ W h := (SupercriticalConformalCovariance.Domain.ae_internal_eq_of_ae_restrictTo_eq_lsc hD ((ST.isAdmissible_iff_GFF g₁ _).1 h₁)
      ((ST.isAdmissible_iff_GFF g₂ _).1 h₂) W h).mono fun _ e => funext fun p => by
        rw [LSCMetric.ofPlanar_internal, LSCMetric.ofPlanar_internal]; exact congrFun e p

/-- The finished theorem on a good disc: existence of a realization of `h^φ` on `B'`, and the equality of the distances for every such realization. -/
theorem plane_core (hQ : IsLFPPExponent ξ Q) (hD : IsStrongLQGMetric ξ Q D) {U V : Opens ℂ} (φ : ConformalDiffeo U V) {B B' : Opens ℂ} (hBU : B ≤ U) (hB'V : B' ≤ V)
    (hB : IsConnected (B : Set ℂ)) (hB' : IsConnected (B' : Set ℂ)) (hbB : Bornology.IsBounded (B : Set ℂ)) (hbB' : Bornology.IsBounded (B' : Set ℂ))
    (hΨ : IsConformalBijection φ.symm.toFun B' B ∨ IsConformalBijection (fun z => cj (φ.symm.toFun z)) B' (conjOpen B))
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → 𝓓'(U, ℝ)) (g : Ω → DistC) (hm : Measurable h) (hg : IsGFFPlusCont g P)
    (he : ∀ᵐ ω ∂P, restr B (h ω) = restr B (g ω)) :
    (∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (g₀ : Ω' → DistC) (k : Ω' → C(B', ℝ)), MeasurePreserving π P' P ∧
      IsDomainRealization B' P' (fun ω' => restr B' (confPush Q φ (h (π ω')))) g₀ k) ∧
    ∀ (g₀ : Ω → DistC) (k : Ω → C(B', ℝ)), IsDomainRealization B' P (fun ω => restr B' (confPush Q φ (h ω))) g₀ k →
      ∀ᵐ ω ∂P, ∀ (u v : B') (hu : φ.symm.toFun u ∈ B) (hv : φ.symm.toFun v ∈ B),
        domainMetric (ξ : ℝ) D B (g ω) 0 (⟨φ.symm.toFun u, hu⟩, ⟨φ.symm.toFun v, hv⟩) = domainMetric (ξ : ℝ) D B' (g₀ ω) (k ω) (u, v) := by
  have hR : IsDomainRealization B P (fun ω => restr B (h ω)) g (fun _ => 0) :=
    SupercriticalConformalCovariance.Root.isDomainRealization_congr (SupercriticalConformalCovariance.Domain.isDomainRealization_restrictTo B hg) (ST.measurable_restr B hm) he
  rcases hΨ with hΨ | hΨ
  · have hT := SupercriticalConformalCovariance.Root.conformal_covariance_all_xi ξ Q hQ D hD B' B hB' hB (isGreenian_of_isBounded hbB') (isGreenian_of_isBounded hbB) φ.symm.toFun hΨ P
      _ g _ hR
    have hf : ∀ k : 𝓓'(U, ℝ), confPullbackField Q hΨ (restr B k) = restr B' (confPush Q φ k) := fun k => (confPull_eq_holo Q φ.symm hB'V hBU hΨ k).symm
    simp only [hf] at hT
    refine ⟨hT.1, fun g₀ k hk => ?_⟩
    filter_upwards [hT.2 Ω P id (MeasurePreserving.id P) g₀ k hk] with ω h1 u v hu hv using h1 u v
  · have hcB : IsConnected (conjOpen B : Set ℂ) := isConnected_conjOpen hB
    have hbc : Bornology.IsBounded (conjOpen B : Set ℂ) := by
      obtain ⟨R, hR⟩ := hbB.exists_norm_le
      exact isBounded_iff_forall_norm_le.2 ⟨R, fun z hz => by rw [← Complex.norm_conj z]; exact hR _ hz⟩
    have hT := SupercriticalConformalCovariance.Root.conformal_covariance_all_xi ξ Q hQ D hD B' (conjOpen B) hB' hcB (isGreenian_of_isBounded hbB') (isGreenian_of_isBounded hbc) _ hΨ P
      _ _ _ (isDomainRealization_conj hR)
    have hf : ∀ k : 𝓓'(U, ℝ), confPullbackField Q hΨ (conjDistOn B (restr B k)) = restr B' (confPush Q φ k) := fun k => (confPull_eq_antiholo Q φ.symm hB'V hBU hΨ k).symm
    simp only [hf] at hT
    refine ⟨hT.1, fun g₀ k hk => ?_⟩
    filter_upwards [hT.2 Ω P id (MeasurePreserving.id P) g₀ k hk, ae_domainMetric_conj ξ Q hQ D hD B P g hg] with ω h1 h2 u v hu hv
    refine Eq.trans ?_ (h1 u v)
    refine Eq.trans ?_ (h2 0 _ _).symm
    congr 1
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;> exact (cj_cj _).symm

/-- `h^φ` is locally admissible, `d = 2`. -/
theorem transportAdmissible_plane (hQ : IsLFPPExponent ξ Q) (hD : IsStrongLQGMetric ξ Q D) : TransportAdmissible ℂ Q := by
  intro U V φ Ω _ P _ h hh
  refine ST.isLocallyAdmissible_of_local (measurable_confPush Q φ hh.1) fun y hy => ?_
  obtain ⟨W, hxW, hWU, Ω₁, _, P₁, π₁, g, hπ₁, hg, he⟩ := hh.2 _ (φ.mapsTo_inv hy)
  have hP₁ := isProb_of_mp hπ₁
  obtain ⟨B, B', hxB, hBW, hBU, hB'V, himg, hcB, hcB', hbB, hbB', hΨ⟩ := exists_good φ (φ.mapsTo_inv hy) W hxW
  have heB : ∀ᵐ ω ∂P₁, restr B (h (π₁ ω)) = restr B (g ω) := he.mono fun ω h1 => by rw [← ST.restr_restr hBW hWU, h1, ST.restr_restr hBW le_top]
  obtain ⟨⟨Ω₂, _, P₂, π₂, g₀, k, hπ₂, hR⟩, -⟩ := plane_core hQ hD φ hBU hB'V hcB hcB' hbB hbB' hΨ P₁ (fun ω => h (π₁ ω)) g (hh.1.comp hπ₁.measurable)
    ((ST.isAdmissible_iff_GFF g P₁).1 hg) heB
  refine ⟨B', ?_, hB'V, Ω₂, inferInstance, P₂, π₁ ∘ π₂, g₀, k, hπ₁.comp hπ₂, (ST.isAdmissible_iff_GFF g₀ P₂).2 hR.2.1, hR.2.2.1, hR.2.2.2⟩
  change y ∈ (B' : Set ℂ)
  rw [← himg]
  exact ⟨_, hxB, φ.right_inv y hy⟩

/-- The distances correspond on small discs, `d = 2`. -/
theorem localRule_plane (hQ : IsLFPPExponent ξ Q) (hD : IsStrongLQGMetric ξ Q D) : LocalRule (E := ℂ) (fun g => LSCMetric.ofPlanar (D g)) Q := by
  intro U V φ x hx O hxO
  obtain ⟨B, B', hxB, hBO, hBU, hB'V, himg, hcB, hcB', hbB, hbB', hΨ⟩ := exists_good φ hx O hxO
  refine ⟨B, B', hxB, hBO, hBU, hB'V, himg, fun {Ω} _ P _ h g g' hm hg hg' he he' => ?_⟩
  have hg1 := (ST.isAdmissible_iff_GFF g P).1 hg
  have hg2 := (ST.isAdmissible_iff_GFF g' P).1 hg'
  have hR' : IsDomainRealization B' P (fun ω => restr B' (confPush Q φ (h ω))) g' (fun _ => 0) :=
    SupercriticalConformalCovariance.Root.isDomainRealization_congr (SupercriticalConformalCovariance.Domain.isDomainRealization_restrictTo B' hg2)
      (ST.measurable_restr B' (measurable_confPush Q φ hm)) he'
  filter_upwards [(plane_core hQ hD φ hBU hB'V hcB hcB' hbB hbB' hΨ P h g hm hg1 he).2 g' _ hR',
    SupercriticalConformalCovariance.Domain.ae_domainMetric_zero_eq_internal hD B P hg1,
    SupercriticalConformalCovariance.Domain.ae_domainMetric_zero_eq_internal hD B' P hg2] with ω h1 h2 h3 a ha b hb
  have hmem : ∀ z ∈ B, φ.toFun z ∈ B' := fun z hz => by
    change _ ∈ (B' : Set ℂ); rw [← himg]; exact ⟨z, hz, rfl⟩
  have hinv : ∀ z ∈ B, φ.symm.toFun (φ.toFun z) = z := fun z hz => φ.left_inv z (hBU hz)
  have h4 := h1 ⟨_, hmem a ha⟩ ⟨_, hmem b hb⟩ (by rw [hinv a ha]; exact ha) (by rw [hinv b hb]; exact hb)
  simp only [hinv a ha, hinv b hb] at h4
  rw [h2, h3] at h4
  exact (LSCMetric.ofPlanar_internal (D (g ω)) B (⟨a, ha⟩, ⟨b, hb⟩)).trans (h4.trans (LSCMetric.ofPlanar_internal (D (g' ω)) B' (⟨_, hmem a ha⟩, ⟨_, hmem b hb⟩)).symm)

/-- **Theorem 1.1 for `d = 2`**: `ℝ² = ℂ`, every `ψ > 0`, every open set, every conformal diffeomorphism (orientation-reversing maps included), every locally admissible field. -/
theorem coordinate_change_plane_proved (ψ : Set.Ioi (0 : ℝ)) {Q : ℝ} (hQ : SupercriticalLQGUniqueness.IsLFPPExponent ψ Q)
    {D : LQGMetric.DistC → SupercriticalLQGUniqueness.LSCMetric} (hD : SupercriticalLQGUniqueness.IsStrongLQGMetric ψ Q D) :
    CoordinateChange (E := ℂ) (fun g => LSCMetric.ofPlanar (D g)) Q :=
  coordinateChange_of_local standardBorel_plane (niceRule_plane hD) (transportAdmissible_plane hQ hD) (localRule_plane hQ hD)

end AllChargeCovariance.Plane
