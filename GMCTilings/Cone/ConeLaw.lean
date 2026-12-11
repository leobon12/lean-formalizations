import GMCTilings.Cone.Spherical
import GMCTilings.Cone.LevelAverage
import GMCTilings.Cone.Faithful

/-!
# The cone: existence, the pinned law, and Proposition 2.3

From `RadialInput (lgfRadialLaw d)`, block A's named input:
* `exists_isAlphaQuantumCone'`: `IsAlphaQuantumCone` is satisfiable: the radial part has law `P^rec`, and the spherical part is independent (T1 Def 1.E, T2C.1);
* `IsAlphaQuantumCone.map_eq_image`: the predicate pins down the law of `h`, the image of `P^rec ⊗ sphericalLaw` under `(S, g) ↦ R[S] + g`;
* `scaling_cone`: Proposition 2.3, (2.6), with `r_a` a Borel function of the field.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace GMCTilings
namespace Cone

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- `(S, g) ↦ R[S] + g`. -/
noncomputable def coneMap (α : ℝ) (p : C(ℝ, ℝ) × DistRd d) : DistRd d := radialDist α p.1 + p.2

theorem measurable_coneMap (α : ℝ) : Measurable (coneMap (d := d) α) := by
  refine measurable_distOn_iff.2 fun φ => ?_
  exact ((measurable_distOn_apply φ).comp ((measurable_radialDist α).comp measurable_fst)).add
    ((measurable_distOn_apply φ).comp measurable_snd)

namespace RadialInput

variable (hA : RadialInput (lgfRadialLaw d)) {κ : ℝ} (hκ : 0 < κ)
include hA hκ

theorem isProbabilityMeasure_coneRadialLaw : IsProbabilityMeasure (coneRadialLaw d κ) :=
  (hA.recordLaw hκ).isProbabilityMeasure_palmLaw

theorem ae_sublinear_coneRadialLaw : ∀ᵐ S ∂coneRadialLaw d κ, IsSublinear S :=
  (hA.recordLaw hκ).ae_sublinear_palmLaw

theorem ae_pos_coneRadialLaw : ∀ᵐ S ∂coneRadialLaw d κ, ∀ u : ℝ, u < 0 → 0 < S u - κ * u :=
  (hA.recordLaw hκ).ae_pos_palmLaw

/-- (2.3). -/
theorem map_recenter_coneRadialLaw (a : ℝ) : (coneRadialLaw d κ).map (recenter κ a) = coneRadialLaw d κ := by
  obtain ⟨cS, -, hc⟩ := hA.integral_abs_le
  refine (hA.recordLaw hκ).map_recenter_palmLaw (cS := cS) (fun T hT => ?_) a
  simpa [abs_of_nonneg hT] using hc T

end RadialInput

/-- **Existence of the cone.** -/
theorem exists_isAlphaQuantumCone' (hd : 3 ≤ d) (hA : RadialInput (lgfRadialLaw d)) (α : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (h : Ω → DistRd d),
      IsAlphaQuantumCone d α κ h P := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hprob1 := hA.isProbabilityMeasure_coneRadialLaw hκ
  have hprob2 := isProbabilityMeasure_normLGFLaw hd2
  set P : Measure (C(ℝ, ℝ) × DistRd d) := (coneRadialLaw d κ).prod (normLGFLaw d) with hPdef
  let h : C(ℝ, ℝ) × DistRd d → DistRd d := fun ω => coneMap α (ω.1, sphericalPart ω.2)
  have hgood : ∀ᵐ ω ∂P, IsSublinear ω.1 ∧ IsRegularField ω.2 ∧ IsSublinear (radialPath ω.2) := by
    have h1 : ∀ᵐ ω ∂P, IsSublinear ω.1 :=
      Measure.quasiMeasurePreserving_fst.ae (hA.ae_sublinear_coneRadialLaw hκ)
    have h2 : ∀ᵐ ω ∂P, IsRegularField ω.2 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_isRegularField_normLGFLaw hd2)
    have h3 : ∀ᵐ ω ∂P, IsSublinear (radialPath ω.2) :=
      Measure.quasiMeasurePreserving_snd.ae (ae_sublinear_radialPath hd2 hA.sublinear)
    filter_upwards [h1, h2, h3] with ω h1 h2 h3 using ⟨h1, h2, h3⟩
  have hnull : ∀ ω : C(ℝ, ℝ) × DistRd d, IsRegularField ω.2 → IsSublinear (radialPath ω.2) →
      ∀ r : ℝ, 0 < r → Tendsto (sphereAvgSeq (sphericalPart ω.2) r 0) atTop (𝓝 0) := fun ω h2 h3 r hr =>
    tendsto_sphereAvgSeq_sphericalPart hd1 h2 h3 hr
  have hmS : Measurable fun ω : C(ℝ, ℝ) × DistRd d => sphericalPart ω.2 := measurable_sphericalPart.comp measurable_snd
  have hcone : (fun ω => conePath α (h ω)) =ᵐ[P] Prod.fst := by
    filter_upwards [hgood] with ω ⟨h1, h2, h3⟩
    exact conePath_radialDist_add hd1 h1 (hnull ω h2 h3)
  have hsph : (fun ω => sphericalPart (h ω)) =ᵐ[P] fun ω => sphericalPart ω.2 := by
    filter_upwards [hgood] with ω ⟨h1, h2, h3⟩
    exact sphericalPart_radialDist_add hd1 h1 (hnull ω h2 h3)
  refine ⟨_, inferInstance, P, inferInstance, h, ?_⟩
  refine ⟨(measurable_coneMap α).comp (measurable_fst.prodMk hmS), ?_, ?_, ?_, ?_⟩
  · filter_upwards [hgood] with ω ⟨h1, h2, h3⟩
    exact continuous_radialProfile_radialDist_add hd1 h1 (hnull ω h2 h3)
  · rw [Measure.map_congr hcone, Measure.map_fst_prod, measure_univ, one_smul]
  · have hcomp : (fun ω : C(ℝ, ℝ) × DistRd d => sphericalPart ω.2) = sphericalPart ∘ Prod.snd := rfl
    rw [Measure.map_congr hsph, hcomp, sphericalLaw, ← Measure.map_map measurable_sphericalPart measurable_snd,
      Measure.map_snd_prod, measure_univ, one_smul]
  · exact (indepFun_prod measurable_id measurable_sphericalPart).congr hcone.symm hsph.symm

namespace IsAlphaQuantumCone

variable {α κ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d}

theorem aemeasurable_conePath (H : IsAlphaQuantumCone d α κ h P) : AEMeasurable (fun ω => conePath α (h ω)) P := by
  obtain ⟨T, hT, hTe⟩ := exists_measurable_conePath (d := d) α
  refine ⟨fun ω => T (h ω), hT.comp H.measurable, ?_⟩
  filter_upwards [H.continuous_radial] with ω hω
  exact (hTe _ hω).symm

theorem map_pair (H : IsAlphaQuantumCone d α κ h P) [IsFiniteMeasure P] :
    P.map (fun ω => (conePath α (h ω), sphericalPart (h ω))) = (coneRadialLaw d κ).prod (sphericalLaw d) := by
  have hm2 : Measurable fun ω => sphericalPart (h ω) := measurable_sphericalPart.comp H.measurable
  rw [(indepFun_iff_map_prod_eq_prod_map_map (IsAlphaQuantumCone.aemeasurable_conePath H) hm2.aemeasurable).1 H.indep, H.radial_law,
    H.spherical_law]

/-- A.e. reconstruction: `h = R[S] + g`, with `S = conePath α h`, `g = sphericalPart h`. -/
theorem ae_eq_coneMap (hd : 1 ≤ d) (H : IsAlphaQuantumCone d α κ h P) :
    h =ᵐ[P] coneMap α ∘ fun ω => (conePath α (h ω), sphericalPart (h ω)) := by
  filter_upwards [H.continuous_radial] with ω hω
  exact eq_radialDist_add_sphericalPart hd hω

/-- **The predicate pins down the law**: the image of `P^rec ⊗ sphericalLaw` under `(S, g) ↦ R[S] + g`. -/
theorem map_eq_image (hd : 1 ≤ d) (H : IsAlphaQuantumCone d α κ h P) [IsFiniteMeasure P] :
    P.map h = ((coneRadialLaw d κ).prod (sphericalLaw d)).map (coneMap α) := by
  have hm2 : Measurable fun ω => sphericalPart (h ω) := measurable_sphericalPart.comp H.measurable
  have hpair : AEMeasurable (fun ω => (conePath α (h ω), sphericalPart (h ω))) P :=
    (IsAlphaQuantumCone.aemeasurable_conePath H).prodMk hm2.aemeasurable
  rw [Measure.map_congr (IsAlphaQuantumCone.ae_eq_coneMap hd H), ← (IsAlphaQuantumCone.map_pair H),
    AEMeasurable.map_map_of_aemeasurable (measurable_coneMap α).aemeasurable hpair]

end IsAlphaQuantumCone

/-- The law pinned down: any two cones have the same law. -/
theorem map_eq_of_isAlphaQuantumCone (hd : 1 ≤ d) {α κ : ℝ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsFiniteMeasure P] [IsFiniteMeasure P'] {h : Ω → DistRd d} {h' : Ω' → DistRd d}
    (H : IsAlphaQuantumCone d α κ h P) (H' : IsAlphaQuantumCone d α κ h' P') : P.map h = P'.map h' := by
  rw [IsAlphaQuantumCone.map_eq_image hd H, IsAlphaQuantumCone.map_eq_image hd H']

/-! ### Proposition 2.3 -/

section Scaling

variable {κ : ℝ}

/-- `r_a` as a function of the path, with values in `(0, ∞)`. -/
noncomputable def radiusOf (κ a : ℝ) (S : C(ℝ, ℝ)) : Ioi (0 : ℝ) :=
  ⟨Real.exp (-fpM κ (a, S)), Real.exp_pos _⟩

theorem measurable_radiusOf (hκ : 0 < κ) (a : ℝ) : Measurable (radiusOf κ a) :=
  ((Real.measurable_exp.comp ((measurable_fpM hκ).comp measurable_prodMk_left).neg)).subtype_mk

/-- The map of the pair (path, spherical part) under the move of Prop 2.3: `(S, g) ↦ (R_a S, g(r_a(S) ·))`. -/
noncomputable def moveMap (κ a : ℝ) (p : C(ℝ, ℝ) × DistRd d) : C(ℝ, ℝ) × DistRd d :=
  (recenterM κ (a, p.1), affineComp (radiusOf κ a p.1 : ℝ) 0 p.2)

theorem measurable_moveMap (hκ : 0 < κ) (a : ℝ) : Measurable (moveMap (d := d) κ a) := by
  refine (((measurable_recenterM hκ).comp measurable_prodMk_left).comp measurable_fst).prodMk ?_
  exact measurable_affineComp_uncurry.comp (((measurable_radiusOf hκ a).comp measurable_fst).prodMk measurable_snd)

/-- The heart of Prop 2.3: `P^rec ⊗ sphericalLaw` is invariant under the move: Fubini over `S`, the dilation invariance of the spherical law at the fixed `r_a(S)`,
and (2.3). -/
theorem map_moveMap (hd : 2 ≤ d) (hA : RadialInput (lgfRadialLaw d)) (hκ : 0 < κ) (a : ℝ) :
    ((coneRadialLaw d κ).prod (sphericalLaw d)).map (moveMap κ a) = (coneRadialLaw d κ).prod (sphericalLaw d) := by
  have hprob := hA.isProbabilityMeasure_coneRadialLaw hκ
  have hprobS := isProbabilityMeasure_sphericalLaw (d := d) hd
  have hmΨ := measurable_moveMap (d := d) hκ a
  have hmR : Measurable fun S : C(ℝ, ℝ) => recenterM κ (a, S) := (measurable_recenterM hκ).comp measurable_prodMk_left
  symm
  refine Measure.prod_eq fun A B hA' hB => ?_
  have hE := hmΨ (hA'.prod hB)
  rw [Measure.map_apply hmΨ (hA'.prod hB), Measure.prod_apply hE]
  have hsec : ∀ S : C(ℝ, ℝ), sphericalLaw d (Prod.mk S ⁻¹' (moveMap κ a ⁻¹' A ×ˢ B)) =
      ((fun S => recenterM κ (a, S)) ⁻¹' A).indicator (fun _ => sphericalLaw d B) S := by
    intro S
    by_cases hS : recenterM κ (a, S) ∈ A
    · have hset : Prod.mk S ⁻¹' (moveMap κ a ⁻¹' A ×ˢ B) = affineComp (radiusOf κ a S : ℝ) 0 ⁻¹' B := by
        ext g
        simp [moveMap, hS]
      rw [hset, indicator_of_mem (show S ∈ (fun S => recenterM κ (a, S)) ⁻¹' A from hS)]
      rw [← Measure.map_apply (measurable_affineComp _ 0) hB,
        map_affineComp_sphericalLaw hd hA.sublinear (radiusOf κ a S).2]
    · have hset : Prod.mk S ⁻¹' (moveMap κ a ⁻¹' A ×ˢ B) = ∅ := by
        ext g
        simp [moveMap, hS]
      rw [hset, measure_empty, indicator_of_notMem (show S ∉ (fun S => recenterM κ (a, S)) ⁻¹' A from hS)]
  simp_rw [hsec]
  rw [lintegral_indicator_const (hmR hA')]
  have hmap : (coneRadialLaw d κ).map (fun S => recenterM κ (a, S)) = coneRadialLaw d κ := by
    have hcongr : (fun S => recenterM κ (a, S)) =ᵐ[coneRadialLaw d κ] recenter κ a := by
      filter_upwards [hA.ae_sublinear_coneRadialLaw hκ] with S hS
      exact recenterM_of_sublinear hS
    rw [Measure.map_congr hcongr, hA.map_recenter_coneRadialLaw hκ a]
  have hAeq : coneRadialLaw d κ ((fun S => recenterM κ (a, S)) ⁻¹' A) = coneRadialLaw d κ A := by
    rw [← Measure.map_apply hmR hA', hmap]
  rw [hAeq, mul_comm]

/-- **Proposition 2.3**: `h(r_a ·) + Q log r_a + a` has the law of `h`, with `r_a = e^{-τ_a}` a Borel function of the field (a.s.). -/
theorem scaling_cone (hd : 3 ≤ d) (hA : RadialInput (lgfRadialLaw d)) {α Q : ℝ} (hκ : 0 < κ) (hQ : Q = κ + α)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (H : IsAlphaQuantumCone d α κ h P) (a : ℝ) :
    ∃ r : DistRd d → ℝ, Measurable r ∧ (∀ f, 0 < r f) ∧
      (∀ᵐ ω ∂P, r (h ω) = Real.exp (-firstPassage κ (conePath α (h ω)) a)) ∧
      AEMeasurable (fun ω => coneMove Q 0 (r (h ω)) a (h ω)) P ∧
      P.map (fun ω => coneMove Q 0 (r (h ω)) a (h ω)) = P.map h := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  obtain ⟨T, hT, hTe⟩ := exists_measurable_conePath (d := d) α
  have hsub : ∀ᵐ ω ∂P, IsSublinear (conePath α (h ω)) := by
    have h0 := hA.ae_sublinear_coneRadialLaw hκ
    rw [← H.radial_law] at h0
    exact ae_of_ae_map (IsAlphaQuantumCone.aemeasurable_conePath H) h0
  have hm2 : Measurable fun ω => sphericalPart (h ω) := measurable_sphericalPart.comp H.measurable
  have hpair : AEMeasurable (fun ω => (conePath α (h ω), sphericalPart (h ω))) P :=
    (IsAlphaQuantumCone.aemeasurable_conePath H).prodMk hm2.aemeasurable
  have hmove := measurable_moveMap (d := d) hκ a
  have hae : (fun ω => coneMove Q 0 (radiusOf κ a (T (h ω)) : ℝ) a (h ω)) =ᵐ[P]
      (coneMap α ∘ moveMap κ a) ∘ fun ω => (conePath α (h ω), sphericalPart (h ω)) := by
    filter_upwards [H.continuous_radial, hsub] with ω hω hs
    have hrec := eq_radialDist_add_sphericalPart (α := α) hd1 hω
    have hTω := hTe _ hω
    have key := coneMove_radialDist_add hd1 hκ hs a hQ (sphericalPart (h ω))
    rw [← hrec] at key
    simp only [Function.comp_apply, moveMap, coneMap, radiusOf, hTω, fpM_of_sublinear hs, recenterM_of_sublinear hs]
    exact key
  refine ⟨fun f => (radiusOf κ a (T f) : ℝ), measurable_subtype_coe.comp ((measurable_radiusOf hκ a).comp hT),
    fun f => (radiusOf κ a (T f)).2, ?_, ?_, ?_⟩
  · filter_upwards [H.continuous_radial, hsub] with ω hω hs
    show Real.exp (-fpM κ (a, T (h ω))) = _
    rw [hTe _ hω, fpM_of_sublinear hs]
  · exact (((measurable_coneMap α).comp hmove).comp_aemeasurable hpair).congr hae.symm
  · rw [Measure.map_congr hae, IsAlphaQuantumCone.map_eq_image hd1 H, ← map_moveMap hd2 hA hκ a,
      Measure.map_map (measurable_coneMap α) hmove, ← (IsAlphaQuantumCone.map_pair H),
      AEMeasurable.map_map_of_aemeasurable ((measurable_coneMap α).comp hmove).aemeasurable hpair]

end Scaling

end Cone
end GMCTilings
