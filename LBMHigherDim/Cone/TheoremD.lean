import LBMHigherDim.Cone.TheoremC
import LBMHigherDim.Cone.Split
import LBMHigherDim.Cone.Zoom
import Mathlib

/-!
# Theorem D (blueprint L5, Theorem D, normalized at `z`, ruling L13)

* `zoomField_zoomPassage_eq`: for the field `f` (with `f^z = normAt z f` regular and sublinear radial path), at the first passage
  `σ_b`, `h^{σ_b,b} = R^β[R_b S] + h_sph(e^{−σ_b} ·) = coneMap β (moveMap κ b (S, h_sph))`, `S` the radial path of `f^z`.
* `map_moveMap_prod`: `(P₀ ⊗ Sph_d) ∘ moveMap⁻¹ = (R_b)_# P₀ ⊗ Sph_d` (Lemma L5.15(b): Fubini and the dilation invariance of the
  spherical law).
* `tvDist_map_prod_le` (Lemma L5.2(a),(d)): images of `μ ⊗ λ`, `ν ⊗ λ` under a map that sees the first factor only through
  `σ(ω(t) : t ≥ T)` are within `tv_T(μ, ν)`.
* `theoremD'`: the prototype `theoremD`, proved, through `tendsto_tvDist_zoom` (every `d ≥ 2`, every `β < Q`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open GMCTilings GMCTilings.Cone HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- **The zoomed field at the first passage.** -/
theorem zoomField_zoomPassage_eq (hd : 1 ≤ d) {Q β : ℝ} (hκ : 0 < Q - β) (z : Rd d) (f : DistRd d)
    (hlim : ∀ r : ℝ, 0 < r → ∃ a, Tendsto (sphereAvgSeq f r z) atTop (𝓝 a)) (hreg : IsRegularField (normAt z f))
    (hsub : IsSublinear (radialPath (normAt z f))) (b : ℝ) :
    zoomPassage Q β z b f = firstPassage (Q - β) (radialPath (normAt z f)) b ∧
      zoomField Q β z (zoomPassage Q β z b f) b f =
        coneMap β (moveMap (Q - β) b (radialPath (normAt z f), sphericalPart (normAt z f))) := by
  set S := radialPath (normAt z f) with hSdef
  have hS : ∀ t, S t = sphereAvg f (Real.exp (-t)) z - sphereAvg f 1 z := fun t => by
    rw [hSdef, radialPath_apply hreg.continuous, GMCTilings.radialProfile, sphereAvg_normAt_zero hd (hlim _ (Real.exp_pos _))]
  have hpass : zoomPassage Q β z b f = firstPassage (Q - β) S b := by
    rw [zoomPassage, ← sInf_drift_le_eq_firstPassage hκ hsub b]
    congr 1
    ext t
    simp only [mem_ofPred_eq, hS]
  refine ⟨hpass, ?_⟩
  have hsplit : normAt z f = radialDist 0 S + sphericalPart (normAt z f) := by
    have := eq_radialDist_add_sphericalPart (α := 0) hd hreg.continuous
    have hc0 : conePath 0 (normAt z f) = S := by ext t; simp [conePath, hSdef]
    rwa [hc0] at this
  have hz : zoomField Q β z (firstPassage (Q - β) S b) b f =
      radialDist β (recenter (Q - β) b S) +
        affineComp (Real.exp (-firstPassage (Q - β) S b)) 0 (sphericalPart (normAt z f)) := by
    rw [zoomField]
    conv_lhs => rw [hsplit]
    exact zoom_eq_radialDist_add hd hκ (by ring) hsub b _
  rw [hpass, hz]
  simp only [moveMap, coneMap, radiusOf, fpM_of_sublinear hsub, recenterM_of_sublinear hsub]

/-- **The law of the move** (Lemma L5.15(b) with `Θ = R_a S`, `τ = σ_a(S)`; GMCTilings `map_moveMap` before its step (2.3)). -/
theorem map_moveMap_prod (hd : 2 ≤ d) (P₀ : Measure C(ℝ, ℝ)) [IsProbabilityMeasure P₀] {κ : ℝ} (hκ : 0 < κ) (a : ℝ) :
    (P₀.prod (sphericalLaw d)).map (moveMap κ a) =
      (P₀.map fun S => recenterM κ (a, S)).prod (sphericalLaw d) := by
  have hprobS := isProbabilityMeasure_sphericalLaw (d := d) hd
  have hsub := (radialInput_lgfRadialLaw' hd).sublinear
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
      rw [← Measure.map_apply (measurable_affineComp _ 0) hB, map_affineComp_sphericalLaw hd hsub (radiusOf κ a S).2]
    · have hset : Prod.mk S ⁻¹' (moveMap κ a ⁻¹' A ×ˢ B) = ∅ := by
        ext g
        simp [moveMap, hS]
      rw [hset, measure_empty, indicator_of_notMem (show S ∉ (fun S => recenterM κ (a, S)) ⁻¹' A from hS)]
  simp_rw [hsec]
  rw [lintegral_indicator_const (hmR hA'), Measure.map_apply hmR hA', mul_comm]

/-- **Lemma L5.2(a),(d)** for `tv_T`: if `Φ(·, x)` is `σ(ω(t) : t ≥ T)`-measurable for every `x`, then
`d_TV((μ ⊗ λ)∘Φ⁻¹, (ν ⊗ λ)∘Φ⁻¹) ≤ tv_T(μ, ν)`. -/
theorem tvDist_map_prod_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {T : ℝ} {Φ : C(ℝ, ℝ) × X → Y}
    (hΦ : Measurable Φ) (hΦT : ∀ x, Measurable[tailSigma T] fun ω => Φ (ω, x)) (μ ν : Measure C(ℝ, ℝ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (lam : Measure X) [IsProbabilityMeasure lam] :
    tvDist ((μ.prod lam).map Φ) ((ν.prod lam).map Φ) ≤ tvOn T μ ν := by
  have htv0 : 0 ≤ tvOn T μ ν := Real.iSup_nonneg fun A => Real.iSup_nonneg fun _ => norm_nonneg _
  refine Real.iSup_le (fun A => Real.iSup_le (fun hA => ?_) htv0) htv0
  have hE := hΦ hA
  have key : ∀ ρ : Measure C(ℝ, ℝ), [IsProbabilityMeasure ρ] →
      (ρ.prod lam).map Φ A = ∫⁻ x, ρ {ω | Φ (ω, x) ∈ A} ∂lam := by
    intro ρ _
    rw [Measure.map_apply hΦ hA, Measure.prod_apply_symm hE]
    rfl
  have hpt : ∀ (ρ ρ' : Measure C(ℝ, ℝ)) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ'],
      (∀ x, |ρ.real {ω | Φ (ω, x) ∈ A} - ρ'.real {ω | Φ (ω, x) ∈ A}| ≤ tvOn T μ ν) →
      (ρ.prod lam).map Φ A ≤ (ρ'.prod lam).map Φ A + ENNReal.ofReal (tvOn T μ ν) := by
    intro ρ ρ' _ _ hb
    rw [key ρ, key ρ']
    calc ∫⁻ x, ρ {ω | Φ (ω, x) ∈ A} ∂lam ≤ ∫⁻ x, (ρ' {ω | Φ (ω, x) ∈ A} + ENNReal.ofReal (tvOn T μ ν)) ∂lam :=
          lintegral_mono fun x => le_add_ofReal_of_abs_toReal_sub_le (measure_ne_top _ _) (measure_ne_top _ _) (hb x)
      _ = _ := by rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  have h1 := hpt μ ν fun x => abs_real_sub_le_tvOn (hΦT x hA)
  have h2 := hpt ν μ fun x => by rw [abs_sub_comm]; exact abs_real_sub_le_tvOn (hΦT x hA)
  exact toReal_abs_sub_le htv0 (measure_ne_top _ _) (measure_ne_top _ _) h1 h2

/-- `freezeAt T` is measurable for `σ(ω(t) : t ≥ T)`. -/
lemma measurable_freezeAt_tailSigma (T : ℝ) : Measurable[tailSigma T] (freezeAt T) := by
  refine measurable_continuousMap_of_eval fun t => ?_
  have hm : max t T ∈ Ici T := le_max_right t T
  have h1 : Measurable fun f : Ici T → ℝ => f ⟨max t T, hm⟩ := measurable_pi_apply (⟨max t T, hm⟩ : Ici T)
  have h2 : Measurable[tailSigma T] fun (S : C(ℝ, ℝ)) (s : Ici T) => S s := Measurable.of_comap_le le_rfl
  exact h1.comp h2

lemma measurable_freezeAt_borel (T : ℝ) : Measurable (freezeAt T) :=
  (measurable_freezeAt_tailSigma T).mono (tailSigma_le_borel T) le_rfl

/-- **Theorem D** (every `d ≥ 2`, every `β < Q`, every centre `z`, every radius `R`; the field normalized at `z`):
`d_TV(Law(h^{σ_b,b}|_{B(0,R)}), Law(h⋆|_{B(0,R)})) → 0` as `b → ∞`. -/
theorem tendsto_tvDist_zoom (hd2 : 2 ≤ d) {Q β : ℝ} (hκ : 0 < Q - β) (z : Rd d) (R : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (hh : IsNormalizedLGF h P) {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {hs : Ω' → DistRd d} (hcone : IsAlphaQuantumCone d β (Q - β) hs P') :
    Tendsto (fun b : ℝ => tvDist
      (P.map fun ω => restrictTo (ballOpens d R) (zoomField Q β z (zoomPassage Q β z b (h ω)) b (h ω)))
      (P'.map fun ω => restrictTo (ballOpens d R) (hs ω))) atTop (𝓝 0) := by
  have hd1 : 1 ≤ d := by omega
  set κ := Q - β with hκdef
  have hA := radialInput_lgfRadialLaw' hd2
  have hR' := hA.recordLaw hκ
  have hprobL : IsProbabilityMeasure (lgfRadialLaw d) := hA.prob
  have hprobS := isProbabilityMeasure_sphericalLaw (d := d) hd2
  have hprobC : IsProbabilityMeasure (coneRadialLaw d κ) := hR'.isProbabilityMeasure_palmLaw
  have hW : IsWholeSpaceLGF h P := hh.1
  have hn := hW.isNormalizedLGF_normAt hd2 z
  have hglaw : P.map (fun ω => normAt z (h ω)) = normLGFLaw d := hn.map_eq_normLGFLaw hd2
  have hgm : Measurable fun ω => normAt z (h ω) := hn.1.measurable
  have hgood : ∀ᵐ ω ∂P, IsRegularField (normAt z (h ω)) ∧ sphereAvg (normAt z (h ω)) 1 0 = 0 ∧
      IsSublinear (radialPath (normAt z (h ω))) := by
    have := ae_good_two_le (d := d) hd2
    rw [← hglaw] at this
    exact ae_of_ae_map hgm.aemeasurable this
  have hconv := hW.ae_continuousOn_sphereAvg hd2
  -- the maps
  set T := -Real.log R with hT
  let Φ : C(ℝ, ℝ) × DistRd d → DistOn (ballOpens d R) := fun p => restrictTo (ballOpens d R) (coneMap β p)
  let Φ' : C(ℝ, ℝ) × DistRd d → DistOn (ballOpens d R) := fun p => Φ (freezeAt T p.1, p.2)
  have hΦm : Measurable Φ := (measurable_restrictTo _).comp (measurable_coneMap β)
  have hΦ'm : Measurable Φ' :=
    hΦm.comp (((measurable_freezeAt_borel T).comp measurable_fst).prodMk measurable_snd)
  have hΦ'T : ∀ G : DistRd d, Measurable[tailSigma T] fun ω => Φ' (ω, G) := fun G =>
    (hΦm.comp (measurable_id.prodMk measurable_const)).comp (measurable_freezeAt_tailSigma T)
  have hΦΦ' : ∀ μ : Measure C(ℝ, ℝ), (∀ᵐ S ∂μ, IsSublinear S) →
      (μ.prod (sphericalLaw d)).map Φ = (μ.prod (sphericalLaw d)).map Φ' := by
    intro μ hμ
    refine Measure.map_congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hμ] with p hp
    have e := restrictTo_radialDist_freezeAt (d := d) hd1 hp β R
    ext φ
    have e2 : (radialDist β p.1 : DistRd d) (TestFunction.monoCLM ℝ φ) =
        (radialDist β (freezeAt T p.1) : DistRd d) (TestFunction.monoCLM ℝ φ) :=
      congrArg (fun F : DistOn (ballOpens d R) => F φ) e
    show (radialDist β p.1 : DistRd d) (TestFunction.monoCLM ℝ φ) + p.2 (TestFunction.monoCLM ℝ φ) =
      (radialDist β (freezeAt T p.1) : DistRd d) (TestFunction.monoCLM ℝ φ) + p.2 (TestFunction.monoCLM ℝ φ)
    rw [e2]
  -- the pair (radial path, spherical part) of `h^z`
  have hpm : AEMeasurable (fun f : DistRd d => (radialPath f, sphericalPart f)) (P.map fun ω => normAt z (h ω)) := by
    rw [hglaw]; exact (aemeasurable_radialPath hd2).prodMk measurable_sphericalPart.aemeasurable
  have hpairm : AEMeasurable (fun ω => (radialPath (normAt z (h ω)), sphericalPart (normAt z (h ω)))) P :=
    hpm.comp_aemeasurable hgm.aemeasurable
  have hpairlaw : P.map (fun ω => (radialPath (normAt z (h ω)), sphericalPart (normAt z (h ω)))) =
      (lgfRadialLaw d).prod (sphericalLaw d) := by
    rw [← map_radialPath_sphericalPart_eq_prod_two_le hd2, ← hglaw,
      AEMeasurable.map_map_of_aemeasurable hpm hgm.aemeasurable]
    rfl
  -- the law of the zoomed field
  have hzoom : ∀ b : ℝ,
      (P.map fun ω => restrictTo (ballOpens d R) (zoomField Q β z (zoomPassage Q β z b (h ω)) b (h ω))) =
        ((firstPassageLaw d κ b).prod (sphericalLaw d)).map Φ := by
    intro b
    have hmove := measurable_moveMap (d := d) hκ b
    have hae : (fun ω => restrictTo (ballOpens d R) (zoomField Q β z (zoomPassage Q β z b (h ω)) b (h ω))) =ᵐ[P]
        (Φ ∘ moveMap κ b) ∘ fun ω => (radialPath (normAt z (h ω)), sphericalPart (normAt z (h ω))) := by
      filter_upwards [hgood, hconv] with ω hg hc
      have := (zoomField_zoomPassage_eq hd1 hκ z (h ω) (fun r hr => ⟨_, hc.1 r hr z⟩) hg.1 hg.2.2 b).2
      simp only [Function.comp_apply, Φ]
      rw [this]
    rw [Measure.map_congr hae, ← AEMeasurable.map_map_of_aemeasurable (hΦm.comp hmove).aemeasurable hpairm,
      hpairlaw, ← Measure.map_map hΦm hmove, map_moveMap_prod hd2 _ hκ b, firstPassageLaw_eq,
      levelLaw_eq_map hA.sublinear]
  -- the law of the cone
  have hcl : (P'.map fun ω => restrictTo (ballOpens d R) (hs ω)) = ((coneRadialLaw d κ).prod (sphericalLaw d)).map Φ := by
    have e : (fun ω => restrictTo (ballOpens d R) (hs ω)) = restrictTo (ballOpens d R) ∘ hs := rfl
    rw [e, ← Measure.map_map (measurable_restrictTo _) hcone.measurable, IsAlphaQuantumCone.map_eq_image hd1 hcone,
      Measure.map_map (measurable_restrictTo _) (measurable_coneMap β)]
    rfl
  -- the bound by `tv_T`
  have hbound : ∀ b : ℝ, tvDist
      (P.map fun ω => restrictTo (ballOpens d R) (zoomField Q β z (zoomPassage Q β z b (h ω)) b (h ω)))
      (P'.map fun ω => restrictTo (ballOpens d R) (hs ω)) ≤ tvOn T (firstPassageLaw d κ b) (coneRadialLaw d κ) := by
    intro b
    have hprobF : IsProbabilityMeasure (firstPassageLaw d κ b) := hR'.isProbabilityMeasure_levelLaw b
    have hmR : Measurable fun S : C(ℝ, ℝ) => recenterM κ (b, S) := (measurable_recenterM hκ).comp measurable_prodMk_left
    have hsubF : ∀ᵐ S ∂(firstPassageLaw d κ b), IsSublinear S := by
      rw [firstPassageLaw_eq, levelLaw_eq_map hA.sublinear, ae_map_iff hmR.aemeasurable measurableSet_isSublinear]
      filter_upwards [hA.sublinear] with S hS
      rw [recenterM_of_sublinear hS]
      exact IsSublinear.recenter (κ := κ) hS b
    rw [hzoom b, hcl, hΦΦ' _ hsubF, hΦΦ' _ (hA.ae_sublinear_coneRadialLaw hκ)]
    exact tvDist_map_prod_le hΦ'm hΦ'T _ _ _
  have h0 : ∀ b : ℝ, 0 ≤ tvDist
      (P.map fun ω => restrictTo (ballOpens d R) (zoomField Q β z (zoomPassage Q β z b (h ω)) b (h ω)))
      (P'.map fun ω => restrictTo (ballOpens d R) (hs ω)) := fun b =>
    Real.iSup_nonneg fun A => Real.iSup_nonneg fun _ => abs_nonneg _
  exact squeeze_zero h0 hbound (isFirstPassageLimit_coneRadialLaw hd2 hκ T)

/-- **Theorem D** (prototype `theoremD`; LBM-D, normalized at `z`, ruling L13). -/
theorem theoremD' (hd : Even d) (hd2 : 2 ≤ d) {γ : ℝ} (hγ : Subcritical d γ) {β : ℝ} (hβ : β < GMCTilings.coupling d γ)
    (z : Rd d) {R : ℝ} (hR : 0 < R) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → DistRd d} (hh : IsNormalizedLGF h P) {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {hs : Ω' → DistRd d}
    (hcone : GMCTilings.IsAlphaQuantumCone d β (GMCTilings.coupling d γ - β) hs P') :
    Tendsto (fun b : ℝ => tvDist
      (P.map fun ω => restrictTo (ballOpens d R) (zoomField (GMCTilings.coupling d γ) β z
        (zoomPassage (GMCTilings.coupling d γ) β z b (h ω)) b (h ω)))
      (P'.map fun ω => restrictTo (ballOpens d R) (hs ω))) atTop (𝓝 0) :=
  tendsto_tvDist_zoom hd2 (sub_pos.2 hβ) z R hh hcone

end LBMHigherDim
