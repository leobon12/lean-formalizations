import GMCTilings.Rerooting.Flow

/-!
# The height of the cone along the dilation flow (block F)

`Tm₀(f) = -σ_0(conePath f)`, the (negative) first passage of the path of the field to level `0`. For the cone, for each fixed `τ`, almost surely `Tm₀(a_τ f) = τ`: the cone sits at height `0`. By Fubini, the same
holds for almost every `(f, τ)`. This is `hC` of `map_secHat_eq`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace GMCTilings
namespace Rerooting

open Cone HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ} {α κ Q : ℝ}

/-- The dilation on fields. -/
noncomputable def flowF (Q τ : ℝ) (f : DistRd d) : DistRd d := coneMove Q 0 (Real.exp (-τ)) 0 f

theorem measurable_flowF_uncurry (Q : ℝ) : Measurable fun p : ℝ × DistRd d => flowF Q p.1 p.2 := by
  have hr : Measurable fun p : ℝ × DistRd d => (⟨Real.exp (-p.1), Real.exp_pos _⟩ : Ioi (0 : ℝ)) :=
    (Real.measurable_exp.comp measurable_fst.neg).subtype_mk
  have h1 : Measurable fun p : ℝ × DistRd d => affineComp (Real.exp (-p.1)) 0 p.2 :=
    measurable_affineComp_uncurry.comp (hr.prodMk measurable_snd)
  exact Measurable.addConst h1 (((measurable_subtype_coe.comp hr).log.const_mul Q).add measurable_const)

theorem measurable_flowF (Q τ : ℝ) : Measurable (flowF (d := d) Q τ) :=
  Measurable.addConst (measurable_affineComp _ 0) measurable_const

/-- The path `θ_τ S + X_τ`, up to `S`: the conePath of the moved field. -/
noncomputable def movedPath (κ τ : ℝ) (S : C(ℝ, ℝ)) : C(ℝ, ℝ) :=
  pathShift τ S + ContinuousMap.const ℝ (S τ - κ * τ)

theorem isSublinear_add_const {S : C(ℝ, ℝ)} (hS : IsSublinear S) (c : ℝ) : IsSublinear (S + ContinuousMap.const ℝ c) := by
  intro ε hε
  obtain ⟨C, hC⟩ := hS ε hε
  refine ⟨C + |c|, fun t => ?_⟩
  have h1 : |S t + c| ≤ |S t| + |c| := abs_add_le _ _
  have h2 := hC t
  simp only [ContinuousMap.add_apply, ContinuousMap.const_apply]
  linarith

/-- For `S` with the record property at `0`, the first passage of `θ_τ S + X_τ` to level `0` is `-τ`. -/
theorem firstPassage_movedPath {S : C(ℝ, ℝ)} (h0 : S 0 = 0) (hpos : ∀ u : ℝ, u < 0 → 0 < S u - κ * u) (τ : ℝ) :
    firstPassage κ (movedPath κ τ S) 0 = -τ := by
  have hset : {t : ℝ | movedPath κ τ S t - κ * t = -0} = {t : ℝ | S (τ + t) - κ * (τ + t) = 0} := by
    ext t
    simp only [mem_ofPred_eq, movedPath, ContinuousMap.add_apply, ContinuousMap.const_apply, pathShift_apply, neg_zero]
    constructor <;> intro h <;> linarith
  rw [firstPassage, hset]
  refine IsLeast.csInf_eq ⟨?_, fun t ht => ?_⟩
  · simp [h0]
  · by_contra hlt
    rw [not_le] at hlt
    have hneg : τ + t < 0 := by linarith
    have h1 := hpos _ hneg
    have h2 : S (τ + t) - κ * (τ + t) = 0 := ht
    linarith

/-- The moved field at fixed `τ`: its conePath is `movedPath`, provided the dilated spherical part has vanishing averages. -/
theorem conePath_flowF (hd : 1 ≤ d) (hQ : Q = κ + α) {S : C(ℝ, ℝ)} (hS : IsSublinear S) (τ : ℝ) {g : DistRd d}
    (hnull : ∀ r : ℝ, 0 < r → Tendsto (sphereAvgSeq (affineComp (Real.exp (-τ)) 0 g) r 0) atTop (𝓝 0)) :
    Continuous (radialProfile (flowF Q τ (radialDist α S + g))) ∧
      conePath α (flowF Q τ (radialDist α S + g)) = movedPath κ τ S := by
  have hSτ := hS.pathShift τ
  set g' := affineComp (Real.exp (-τ)) 0 g with hg'
  have hmove : flowF Q τ (radialDist α S + g) = addConst (radialDist α (pathShift τ S) + g') (S τ - κ * τ) :=
    coneMove_flow hd hS τ hQ g
  have hprof : ∀ t, radialProfile (flowF Q τ (radialDist α S + g)) t = pathShift τ S t + α * t + (S τ - κ * τ) := by
    intro t
    rw [hmove, radialProfile, sphereAvg_addConst_of_tendsto hd (tendsto_sphereAvgSeq_radialDist_add hd hSτ hnull (Real.exp_pos _)),
      sphereAvg_radialDist_add hd hSτ hnull (Real.exp_pos _), radialValue_exp]
  have hc : Continuous (radialProfile (flowF Q τ (radialDist α S + g))) := by
    have : radialProfile (flowF Q τ (radialDist α S + g)) = fun t => pathShift τ S t + α * t + (S τ - κ * τ) := funext hprof
    rw [this]
    fun_prop
  refine ⟨hc, ?_⟩
  ext t
  rw [conePath_apply hc, hprof]
  simp only [movedPath, ContinuousMap.add_apply, ContinuousMap.const_apply]
  ring

/-- The base height: minus the first passage to level `0` of a Borel version `T` of `conePath`. -/
noncomputable def heightOf (κ : ℝ) (T : DistRd d → C(ℝ, ℝ)) (f : DistRd d) : ℝ := -fpM κ (0, T f)

theorem measurable_heightOf (hκ : 0 < κ) {T : DistRd d → C(ℝ, ℝ)} (hT : Measurable T) : Measurable (heightOf κ T) :=
  ((measurable_fpM hκ).comp (measurable_const.prodMk hT)).neg

/-- The height at a fixed `τ`, for fixed data. -/
theorem heightOf_flowF (hd : 1 ≤ d) (hQ : Q = κ + α) {T : DistRd d → C(ℝ, ℝ)}
    (hTe : ∀ f, Continuous (radialProfile f) → T f = conePath α f) {S : C(ℝ, ℝ)} (hS : IsSublinear S) (h0 : S 0 = 0)
    (hpos : ∀ u : ℝ, u < 0 → 0 < S u - κ * u) (τ : ℝ) {g : DistRd d}
    (hnull : ∀ r : ℝ, 0 < r → Tendsto (sphereAvgSeq (affineComp (Real.exp (-τ)) 0 g) r 0) atTop (𝓝 0)) :
    heightOf κ T (flowF Q τ (radialDist α S + g)) = τ := by
  obtain ⟨hc, hp⟩ := conePath_flowF (κ := κ) hd hQ hS τ hnull
  have hsub : IsSublinear (movedPath κ τ S) := isSublinear_add_const (hS.pathShift τ) _
  rw [heightOf, hTe _ hc, hp, fpM_of_sublinear hsub, firstPassage_movedPath h0 hpos τ, neg_neg]

/-- **The cone sits at height `0`.** For `coneFieldLaw`-a.e. `f`, for a.e. `τ`, `Tm₀(a_τ f) = τ`. -/
theorem ae_ae_heightOf_flowF (hd : 3 ≤ d) (hκ : 0 < κ) (hQ : Q = κ + α) {T : DistRd d → C(ℝ, ℝ)} (hT : Measurable T)
    (hTe : ∀ f, Continuous (radialProfile f) → T f = conePath α f) :
    ∀ᵐ f ∂coneFieldLaw d α κ, ∀ᵐ τ : ℝ, heightOf κ T (flowF Q τ f) = τ := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hA := radialInput_lgfRadialLaw (d := d) hd
  have hP := hA.recordLaw hκ
  have := hP.isProbabilityMeasure_palmLaw
  have := isProbabilityMeasure_normLGFLaw (d := d) hd2
  have := isProbabilityMeasure_sphericalLaw (d := d) hd2
  have : IsProbabilityMeasure (coneFieldLaw d α κ) := by
    have := hA.isProbabilityMeasure_coneRadialLaw hκ
    unfold coneFieldLaw
    infer_instance
  have hset : MeasurableSet {p : ℝ × DistRd d | heightOf κ T (flowF Q p.1 p.2) = p.1} :=
    measurableSet_eq_fun ((measurable_heightOf hκ hT).comp (measurable_flowF_uncurry Q)) measurable_fst
  -- Fubini: it suffices to fix `τ`
  have hfix : ∀ τ : ℝ, ∀ᵐ f ∂coneFieldLaw d α κ, heightOf κ T (flowF Q τ f) = τ := by
    intro τ
    set G : C(ℝ, ℝ) × DistRd d → DistRd d := fun p => coneMap α (p.1, sphericalPart p.2) with hG
    have hGm : Measurable G := (measurable_coneMap α).comp (measurable_fst.prodMk (measurable_sphericalPart.comp measurable_snd))
    have hlaw : coneFieldLaw d α κ = ((palmLaw (lgfRadialLaw d) κ).prod (normLGFLaw d)).map G := by
      have hmm : Measurable (Prod.map (id : C(ℝ, ℝ) → C(ℝ, ℝ)) (sphericalPart (d := d))) := measurable_id.prodMap measurable_sphericalPart
      have h2 := Measure.map_prod_map (palmLaw (lgfRadialLaw d) κ) (normLGFLaw d) measurable_id (measurable_sphericalPart (d := d))
      rw [Measure.map_id] at h2
      have h3 : (palmLaw (lgfRadialLaw d) κ).prod (sphericalLaw d) = ((palmLaw (lgfRadialLaw d) κ).prod (normLGFLaw d)).map (Prod.map id sphericalPart) := h2
      unfold coneFieldLaw
      rw [coneRadialLaw_eq_palmLaw, h3, Measure.map_map (measurable_coneMap α) hmm]
      rfl
    have hmset : MeasurableSet {f : DistRd d | heightOf κ T (flowF Q τ f) = τ} :=
      measurableSet_eq_fun ((measurable_heightOf hκ hT).comp (measurable_flowF Q τ)) measurable_const
    rw [hlaw, ae_map_iff hGm.aemeasurable hmset]
    have h1 : ∀ᵐ p ∂((palmLaw (lgfRadialLaw d) κ).prod (normLGFLaw d)),
        IsSublinear p.1 ∧ p.1 0 = 0 ∧ ∀ u : ℝ, u < 0 → 0 < p.1 u - κ * u :=
      Measure.quasiMeasurePreserving_fst.ae (hP.ae_sublinear_palmLaw.and (hP.ae_zero_palmLaw.and hP.ae_pos_palmLaw))
    have hr : 0 < Real.exp (-τ) := Real.exp_pos _
    have h2 : ∀ᵐ p ∂((palmLaw (lgfRadialLaw d) κ).prod (normLGFLaw d)),
        ∀ r : ℝ, 0 < r → Tendsto (sphereAvgSeq (affineComp (Real.exp (-τ)) 0 (sphericalPart p.2)) r 0) atTop (𝓝 0) := by
      have hgood : ∀ᵐ f ∂normLGFLaw d, IsGoodLGF (pureDil (Real.exp (-τ)) f) := by
        have := ae_isGoodLGF (d := d) hd
        rw [← map_pureDil hd2 hr] at this
        exact ae_of_ae_map (isWholeSpaceLGF_pureDil hd2 hr).measurable.aemeasurable this
      have h20 : ∀ᵐ f ∂normLGFLaw d, ∀ r : ℝ, 0 < r → Tendsto (sphereAvgSeq (affineComp (Real.exp (-τ)) 0 (sphericalPart f)) r 0) atTop (𝓝 0) := by
        filter_upwards [hgood, ae_sphericalPart_pureDil hd2 hA.sublinear hr] with f hf hsph r hr'
        rw [← hsph]
        exact tendsto_sphereAvgSeq_sphericalPart hd1 hf.regular hf.sublinear hr'
      exact Measure.quasiMeasurePreserving_snd.ae h20
    filter_upwards [h1, h2] with p hp hnull
    exact heightOf_flowF hd1 hQ hTe hp.1 hp.2.1 hp.2.2 τ hnull
  have := Measure.ae_ae_comm (μ := (volume : Measure ℝ)) (ν := coneFieldLaw d α κ) (p := fun τ f => heightOf κ T (flowF Q τ f) = τ) hset
  exact this.1 (Eventually.of_forall hfix)

end Rerooting
end GMCTilings
