import GMCTilings.Rerooting.LevelAverage
import GMCTilings.Rerooting.Offset
import GMCTilings.GMC.Insert
import GMCTilings.Field.Split
import GMCTilings.Field.ConeInput
import HigherDimLQGMetric.Sphere.Scaling

/-!
# Lemma 5.3 for the fields, and Corollary 5.7(d) = Input 4.H (block F)

* `levelField Q z y G = G(z + e^{-σ_y} ·) - Q σ_y + y` with `σ_y` the global first passage of `s ↦ G_{e^{-s}}(z) - Qs` to `-y`: T3's `𝔊_y`.
* `ae_levelField_eq`: for `G = H - α log|· - z|`, almost surely for all `y` simultaneously, `𝔊_y` is the `(y + H_1(z))`-zoom of `H' - α log|·|`, where `H' = H(z + ·) - H_1(z)` has the law of `H`.
* `exists_abs_levelField_sub_le`: **Input 4.H**, for every `z`, on the whole space of fields, jointly with any scaling factor.

The route differs from T4's proof of Cor 5.7(d): no germ triviality (Lemma 5.4), no Lemma 5.5, no Lemma 5.6. After the translation, the level offset `N = H_1(z)` is removed pathwise (`Offset.lean`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace GMCTilings
namespace Rerooting

open Cone HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- `H' = H(z + ·) - H_1(z)`. -/
noncomputable def transl (z : Rd d) (H : DistRd d) : DistRd d := addConst (affineComp 1 z H) (-sphereAvg H 1 z)

theorem measurable_transl (z : Rd d) : Measurable (transl z) :=
  Measurable.addConst (measurable_affineComp 1 z) (measurable_sphereAvg_left 1 z).neg

/-- The translation invariance of the normalized LGF. -/
theorem map_transl (hd : 2 ≤ d) (z : Rd d) : (normLGFLaw d).map (transl z) = normLGFLaw d := by
  have hn : IsNormalizedLGF id (normLGFLaw d) := (normLGFLaw_spec d hd).2.1
  have := hn.map_affineComp_sub_sphereAvg hd one_pos z
  rw [Measure.map_id] at this
  exact this

/-- `σ_y(G, z)`: the global first passage of `s ↦ G_{e^{-s}}(z) - Qs` to `-y` (T3, Input 4.H; T4, Cor 5.7(a)). -/
noncomputable def passage (Q : ℝ) (z : Rd d) (G : DistRd d) (y : ℝ) : ℝ := sInf {s : ℝ | sphereAvg G (Real.exp (-s)) z - Q * s = -y}

/-- `𝔊_y = G(z + e^{-σ_y} ·) - Q σ_y + y`. -/
noncomputable def levelField (Q : ℝ) (z : Rd d) (y : ℝ) (G : DistRd d) : DistRd d :=
  coneMove Q z (Real.exp (-passage Q z G y)) y G

/-- `G_z = H - α log|· - z|`. -/
noncomputable def insField (α : ℝ) (z : Rd d) (H : DistRd d) : DistRd d := H + distOfFun (logIns α z)

theorem radialDist_eq_add_logIns (hd : 1 ≤ d) (α : ℝ) {S : C(ℝ, ℝ)} (hS : IsSublinear S) :
    (radialDist α S : DistRd d) = radialDist 0 S + distOfFun (logIns α 0) := by
  ext φ
  have h0 := locallyIntegrable_radialFun (d := d) hd 0 hS
  have hα := locallyIntegrable_radialFun (d := d) hd α hS
  have hl := locallyIntegrable_logIns (d := d) hd α 0
  have e : ∀ (β : ℝ) (hβ : LocallyIntegrable (fun x : Rd d => radialValue β S ‖x‖)), (radialDist β S : DistRd d) φ = ∫ x, φ x * radialValue β S ‖x‖ := by
    intro β hβ
    have := distOfFun_apply hβ φ
    exact this
  have hadd : (radialDist 0 S + distOfFun (logIns α 0) : DistRd d) φ = (radialDist 0 S : DistRd d) φ + distOfFun (logIns α 0) φ := rfl
  rw [hadd, e α hα, e 0 h0, distOfFun_apply hl, ← integral_add]
  · refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [radialValue, logIns, sub_zero]
    ring
  · exact h0.integrable_smul_left_of_hasCompactSupport φ.continuous φ.hasCompactSupport
  · exact hl.integrable_smul_left_of_hasCompactSupport φ.continuous φ.hasCompactSupport

/-- The conditions on `H'` used below; they hold a.s. for the normalized LGF. -/
structure IsGoodLGF (f : DistRd d) : Prop where
  regular : IsRegularField f
  sublinear : IsSublinear (radialPath f)

variable {α κ Q : ℝ}

/-- `H' - α log|·| = R[S'] + g'`, for `S' = radialPath H'`, `g' = sphericalPart H'`. -/
theorem add_logIns_eq_coneMap (hd : 1 ≤ d) {f : DistRd d} (hf : IsGoodLGF f) :
    f + distOfFun (logIns α 0) = coneMap α (radialPath f, sphericalPart f) := by
  have h0 := eq_radialDist_add_sphericalPart (α := 0) hd hf.regular.continuous
  have hc0 : conePath 0 f = radialPath f := by
    ext t
    simp [conePath]
  rw [hc0] at h0
  simp only [coneMap]
  rw [radialDist_eq_add_logIns hd α hf.sublinear]
  conv_lhs => rw [h0]
  abel

/-- The spherical dilation as an action of `(0, ∞)`. -/
noncomputable def sphDil (r : Ioi (0 : ℝ)) (g : DistRd d) : DistRd d := affineComp (r : ℝ) 0 g

/-- The dilation action on the spherical part and a further scaling factor. -/
noncomputable def jointDil {W : Type*} (Dw : Ioi (0 : ℝ) → W → W) (r : Ioi (0 : ℝ)) (y : DistRd d × W) : DistRd d × W :=
  (sphDil r y.1, Dw r y.2)

/-- `(y, g, w) ↦ (S, g, w) ↦ coneMap`: the field and the path of a pair `(S, (g, w))`. -/
noncomputable def fieldOf {W : Type*} (α : ℝ) (p : C(ℝ, ℝ) × (DistRd d × W)) : DistRd d × W :=
  (coneMap α (p.1, p.2.1), p.2.2)

/-- **The identity of the level field and the zoom.** With `H' = transl z H` and `N = H_1(z)`, for every `y`, `𝔊_y` for `G_z` is the `(y + N)`-zoom. -/
theorem levelField_insField_eq (hd : 1 ≤ d) (hκ : 0 < κ) (hQ : Q = κ + α) (z : Rd d) {H : DistRd d}
    (hf : IsGoodLGF (transl z H)) (y : ℝ) :
    passage Q z (insField α z H) y = firstPassage κ (radialPath (transl z H)) (y + sphereAvg H 1 z) ∧
    levelField Q z y (insField α z H) =
      coneMap α (recenterM κ (y + sphereAvg H 1 z, radialPath (transl z H)),
        sphDil (radiusOf κ (y + sphereAvg H 1 z) (radialPath (transl z H))) (sphericalPart (transl z H))) := by
  set f := transl z H with hfdef
  set N := sphereAvg H 1 z with hN
  set S := radialPath f with hS
  set g := sphericalPart f with hg
  have hnull : ∀ r : ℝ, 0 < r → Tendsto (sphereAvgSeq g r 0) atTop (𝓝 0) := fun r hr =>
    tendsto_sphereAvgSeq_sphericalPart hd hf.regular hf.sublinear hr
  -- the field in the frame of `z`
  have hrec : affineComp 1 z H = addConst f N := by
    rw [hfdef, transl, addConst_addConst, neg_add_cancel]
    exact (addConst_zero _).symm
  have hlog : affineComp 1 z (distOfFun (logIns α z) : DistRd d) = distOfFun (logIns α 0) := by
    ext φ
    have hl := locallyIntegrable_logIns (d := d) hd α z
    have hl0 := locallyIntegrable_logIns (d := d) hd α 0
    rw [affineComp_one_apply, distOfFun_apply hl, distOfFun_apply hl0]
    have hpull : ∀ x : Rd d, testAffinePull 1 z φ x = φ (x - z) := fun x => by
      rw [testAffinePull_apply one_ne_zero]
      simp
    have e : ∀ x : Rd d, testAffinePull 1 z φ x * logIns α z x = (fun v => φ v * logIns α 0 v) (x - z) := fun x => by
      simp [hpull, logIns]
    simp_rw [e]
    exact integral_sub_right_eq_self (fun v => φ v * logIns α 0 v) z
  have hframe : affineComp 1 z (insField α z H) = addConst (coneMap α (S, g)) N := by
    rw [insField, affineComp_add, hrec, hlog, ← add_logIns_eq_coneMap hd hf]
    ext φ
    simp [addConst_apply, add_apply]
    ring
  have hG' : coneMap α (S, g) = radialDist α S + g := rfl
  -- the sphere averages
  have havg : ∀ s : ℝ, sphereAvg (insField α z H) (Real.exp (-s)) z = S s + α * s + N := by
    intro s
    have h1 := sphereAvg_affineComp_one z (insField α z H) (Real.exp (-s)) 0
    rw [zero_add, hframe] at h1
    rw [← h1, hG', sphereAvg_addConst_of_tendsto hd (tendsto_sphereAvgSeq_radialDist_add hd hf.sublinear hnull (Real.exp_pos _)),
      sphereAvg_radialDist_add hd hf.sublinear hnull (Real.exp_pos _), radialValue_exp]
  have hpass : passage Q z (insField α z H) y = firstPassage κ S (y + N) := by
    unfold passage firstPassage
    congr 1
    ext s
    simp only [mem_ofPred_eq, havg, hQ]
    constructor <;> intro h <;> linarith
  refine ⟨hpass, ?_⟩
  -- the move
  have hrpos : 0 < Real.exp (-firstPassage κ S (y + N)) := Real.exp_pos _
  have hmove : levelField Q z y (insField α z H) =
      coneMove Q 0 (Real.exp (-firstPassage κ S (y + N))) (y + N) (radialDist α S + g) := by
    rw [levelField, hpass]
    simp only [coneMove]
    have hcomp : affineComp (Real.exp (-firstPassage κ S (y + N))) z (insField α z H) =
        affineComp (Real.exp (-firstPassage κ S (y + N))) 0 (affineComp 1 z (insField α z H)) := by
      rw [affineComp_affineComp]
      simp
    rw [hcomp, hframe, hG', affineComp_addConst hrpos, addConst_addConst]
    congr 1
    ring
  rw [hmove, coneMove_radialDist_add hd hκ hf.sublinear (y + N) hQ g]
  simp only [coneMap, sphDil, radiusOf]
  rw [recenterM_of_sublinear hf.sublinear, fpM_of_sublinear hf.sublinear]

theorem ae_isGoodLGF (hd : 3 ≤ d) : ∀ᵐ f ∂normLGFLaw d, IsGoodLGF f := by
  have hd2 : 2 ≤ d := by omega
  filter_upwards [ae_isRegularField_normLGFLaw hd2,
    ae_sublinear_radialPath hd2 (radialInput_lgfRadialLaw hd).sublinear] with f h1 h2
  exact ⟨h1, h2⟩

theorem ae_isGoodLGF_transl (hd : 3 ≤ d) (z : Rd d) : ∀ᵐ H ∂normLGFLaw d, IsGoodLGF (transl z H) := by
  have h := ae_isGoodLGF hd
  rw [← map_transl (by omega) z] at h
  exact ae_of_ae_map (measurable_transl z).aemeasurable h

section Joint

variable {W : Type*} [MeasurableSpace W] {Λ : Measure W} {Dw : Ioi (0 : ℝ) → W → W}

/-- The spherical law, with any further scaling factor, is a dilation law. -/
theorem dilationLaw_jointDil (hd : 3 ≤ d) (hΛ : DilationLaw Λ Dw) : DilationLaw ((sphericalLaw d).prod Λ) (jointDil (d := d) Dw) := by
  have hd2 : 2 ≤ d := by omega
  have := hΛ.prob
  have := isProbabilityMeasure_sphericalLaw (d := d) hd2
  refine ⟨inferInstance, ?_, fun r => ?_⟩
  · refine Measurable.prodMk ?_ ?_
    · exact measurable_affineComp_uncurry.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    · exact hΛ.measurable.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  · have h1 : (sphericalLaw d).map (sphDil (d := d) r) = sphericalLaw d :=
      map_affineComp_sphericalLaw hd2 (radialInput_lgfRadialLaw hd).sublinear r.2
    have hm1 : Measurable (sphDil (d := d) r) := measurable_affineComp _ _
    have := Measure.map_prod_map (sphericalLaw d) Λ hm1 (hΛ.measurable_apply r)
    rw [h1, hΛ.invariant] at this
    exact this.symm

theorem measurable_fieldOf (α : ℝ) : Measurable (fieldOf (d := d) (W := W) α) :=
  ((measurable_coneMap α).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
    (measurable_snd.comp measurable_snd)

/-- The law of the cone field, as the image of `P^rec ⊗ sphericalLaw`. -/
noncomputable def coneFieldLaw (d : ℕ) (α κ : ℝ) : Measure (DistRd d) :=
  ((coneRadialLaw d κ).prod (sphericalLaw d)).map (coneMap α)

/-- The cone side of (5.r). -/
theorem map_fieldOf_prod (hd : 3 ≤ d) (hκ : 0 < κ) (hΛ : DilationLaw Λ Dw) :
    ((coneRadialLaw d κ).prod ((sphericalLaw d).prod Λ)).map (fieldOf α) = (coneFieldLaw d α κ).prod Λ := by
  have hd2 : 2 ≤ d := by omega
  have := hΛ.prob
  have := isProbabilityMeasure_sphericalLaw (d := d) hd2
  have := (radialInput_lgfRadialLaw hd).isProbabilityMeasure_coneRadialLaw hκ
  have hm := measurable_coneMap (d := d) α
  have : IsProbabilityMeasure (coneFieldLaw d α κ) := by
    unfold coneFieldLaw
    infer_instance
  symm
  refine Measure.prod_eq fun A B hA hB => ?_
  have hfm := measurable_fieldOf (d := d) (W := W) α
  rw [Measure.map_apply hfm (hA.prod hB), Measure.prod_apply (hfm (hA.prod hB)), coneFieldLaw, Measure.map_apply hm hA,
    Measure.prod_apply (hm hA), ← lintegral_mul_const _ (measurable_measure_prodMk_left (hm hA))]
  refine lintegral_congr fun S => ?_
  have hset : Prod.mk S ⁻¹' (fieldOf α ⁻¹' A ×ˢ B) = (Prod.mk S ⁻¹' (coneMap α ⁻¹' A)) ×ˢ B := by
    ext ⟨g, w⟩
    simp [fieldOf]
  rw [hset, Measure.prod_prod]

/-- The law of the pair (path, (spherical part, factor)) of `H' = transl z H`, with `T` a Borel version of `radialPath`. -/
theorem map_pair_transl (hd : 3 ≤ d) (hΛ : DilationLaw Λ Dw) (z : Rd d) {T : DistRd d → C(ℝ, ℝ)} (hT : Measurable T)
    (hTe : ∀ f, Continuous (radialProfile f) → T f = radialPath f) :
    ((normLGFLaw d).prod Λ).map (fun x => (T (transl z x.1), (sphericalPart (transl z x.1), x.2))) =
      (lgfRadialLaw d).prod ((sphericalLaw d).prod Λ) := by
  have hd2 : 2 ≤ d := by omega
  have := hΛ.prob
  have := isProbabilityMeasure_normLGFLaw (d := d) hd2
  have := isProbabilityMeasure_sphericalLaw (d := d) hd2
  have := isProbabilityMeasure_lgfRadialLaw (d := d) hd2
  have hmf : Measurable fun H : DistRd d => (T H, sphericalPart H) := hT.prodMk measurable_sphericalPart
  have hpair : (normLGFLaw d).map (fun H : DistRd d => (T H, sphericalPart H)) = (lgfRadialLaw d).prod (sphericalLaw d) := by
    rw [← map_radialPath_sphericalPart_eq_prod hd]
    refine Measure.map_congr ?_
    filter_upwards [ae_isRegularField_normLGFLaw hd2] with f hf
    rw [hTe f hf.continuous]
  have hmf' : Measurable fun H : DistRd d => (T (transl z H), sphericalPart (transl z H)) :=
    hmf.comp (measurable_transl z)
  have hpair' : (normLGFLaw d).map (fun H : DistRd d => (T (transl z H), sphericalPart (transl z H))) =
      (lgfRadialLaw d).prod (sphericalLaw d) := by
    rw [← hpair]
    conv_rhs => rw [← map_transl hd2 z]
    rw [Measure.map_map hmf (measurable_transl z)]
    rfl
  have hmx : Measurable fun x : DistRd d × W => (T (transl z x.1), (sphericalPart (transl z x.1), x.2)) :=
    (hT.comp ((measurable_transl z).comp measurable_fst)).prodMk
      ((measurable_sphericalPart.comp ((measurable_transl z).comp measurable_fst)).prodMk measurable_snd)
  symm
  refine Measure.ext fun E hE => ?_
  rw [Measure.map_apply hmx hE, Measure.prod_apply (hmx hE), Measure.prod_apply hE]
  -- integrate out `w` first
  have hE' : MeasurableSet {q : (C(ℝ, ℝ) × DistRd d) × W | (q.1.1, (q.1.2, q.2)) ∈ E} :=
    (measurable_fst.comp measurable_fst |>.prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd)) hE
  have e1 : ∀ S : C(ℝ, ℝ), ((sphericalLaw d).prod Λ) (Prod.mk S ⁻¹' E) =
      ∫⁻ g, Λ (Prod.mk (S, g) ⁻¹' {q : (C(ℝ, ℝ) × DistRd d) × W | (q.1.1, (q.1.2, q.2)) ∈ E}) ∂(sphericalLaw d) := fun S => by
    rw [Measure.prod_apply (measurable_prodMk_left hE)]
    rfl
  simp_rw [e1]
  have hF : Measurable fun p : C(ℝ, ℝ) × DistRd d => Λ (Prod.mk p ⁻¹' {q : (C(ℝ, ℝ) × DistRd d) × W | (q.1.1, (q.1.2, q.2)) ∈ E}) :=
    measurable_measure_prodMk_left hE'
  have e2 := lintegral_prod (μ := lgfRadialLaw d) (ν := sphericalLaw d) _ hF.aemeasurable
  rw [← e2, ← hpair', lintegral_map hF hmf']
  refine lintegral_congr fun H => ?_
  exact (rfl)

/-- **Corollary 5.7(d) = Input 4.H**: along averages of the level, `𝔊_y` for `G_z = H - α log|· - z|`, with the factor `w` zoomed at the same scale, tends to the cone field with `w`,
in total variation on the whole space, uniformly over all measurable sets. For every `z`, including `|z| = 1`. -/
theorem exists_abs_levelField_sub_le (hd : 3 ≤ d) (hκ : 0 < κ) (hQ : Q = κ + α) (hΛ : DilationLaw Λ Dw) (z : Rd d) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L, L₀ ≤ L → ∀ E : Set (DistRd d × W), MeasurableSet E →
      |((ENNReal.ofReal L)⁻¹ * ∫⁻ y in Ioc a (a + L), ((normLGFLaw d).prod Λ)
          {x | (levelField Q z y (insField α z x.1), Dw ⟨Real.exp (-passage Q z (insField α z x.1) y), Real.exp_pos _⟩ x.2) ∈ E}).toReal -
        ((coneFieldLaw d α κ).prod Λ).real E| ≤ ε := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have := hΛ.prob
  have := isProbabilityMeasure_normLGFLaw (d := d) hd2
  have hA := radialInput_lgfRadialLaw (d := d) hd
  have hP := hA.recordLaw hκ
  have := hP.prob
  have hL := dilationLaw_jointDil hd hΛ
  have := hL.prob
  obtain ⟨T, hT, hTe⟩ := exists_measurable_radialPath (d := d)
  set μ := (normLGFLaw d).prod Λ with hμ
  set Ψ : DistRd d × W → C(ℝ, ℝ) × (DistRd d × W) := fun x => (T (transl z x.1), (sphericalPart (transl z x.1), x.2)) with hΨ
  have hΨm : Measurable Ψ := (hT.comp ((measurable_transl z).comp measurable_fst)).prodMk
      ((measurable_sphericalPart.comp ((measurable_transl z).comp measurable_fst)).prodMk measurable_snd)
  have hΨlaw : μ.map Ψ = (lgfRadialLaw d).prod ((sphericalLaw d).prod Λ) := map_pair_transl hd hΛ z hT hTe
  set Z : ℝ → DistRd d × W → DistRd d × W := fun y x => fieldOf α (zoom κ y (jointDil Dw) (Ψ x)) with hZ
  have hZm : Measurable (Function.uncurry Z) :=
    (measurable_fieldOf α).comp ((measurable_zoom_uncurry hL hκ).comp (measurable_fst.prodMk (hΨm.comp measurable_snd)))
  set N : DistRd d × W → ℝ := fun x => sphereAvg x.1 1 z with hN
  have hNm : Measurable N := (measurable_sphereAvg_left 1 z).comp measurable_fst
  obtain ⟨cS, hcS0, hcS⟩ := hA.integral_abs_le
  have hc : ∀ T : ℝ, 0 ≤ T → ∫ S, |S T| ∂(lgfRadialLaw d) ≤ √T + cS := fun T hT => by simpa [abs_of_nonneg hT] using hcS T
  -- the eventual bounds
  have h1 : ∀ᶠ L : ℝ in atTop, (ENNReal.ofReal L)⁻¹ * ∫⁻ x, ENNReal.ofReal (min L |N x|) ∂μ < ENNReal.ofReal (ε / 2) :=
    (tendsto_lintegral_min_div hNm).eventually_lt_const (ENNReal.ofReal_pos.2 (by positivity))
  have h2 : ∀ᶠ L : ℝ in atTop, (|a| + (2 * ∫ S, drawdown κ S 0 ∂(lgfRadialLaw d) + cS) + √(L / κ)) / L < ε / 2 :=
    (tendsto_levelBound (|a| + (2 * ∫ S, drawdown κ S 0 ∂(lgfRadialLaw d) + cS)) hκ).eventually_lt_const (by positivity)
  obtain ⟨L₀, hL₀⟩ := (h1.and (h2.and (eventually_gt_atTop 0))).exists_forall_of_atTop
  refine ⟨max L₀ 1, by positivity, fun L hLL E hE => ?_⟩
  obtain ⟨he, hb, hLpos⟩ := hL₀ L ((le_max_left _ _).trans hLL)
  -- the level field is the zoom, for all levels on one a.s. event
  have hgood : ∀ᵐ x ∂μ, IsGoodLGF (transl z x.1) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_isGoodLGF_transl hd z)
  have hevent : ∀ y, μ {x | (levelField Q z y (insField α z x.1), Dw ⟨Real.exp (-passage Q z (insField α z x.1) y), Real.exp_pos _⟩ x.2) ∈ E} =
      μ {x | Z (y + N x) x ∈ E} := by
    intro y
    refine measure_congr ?_
    filter_upwards [hgood] with x hx
    have hid := levelField_insField_eq (α := α) hd1 hκ hQ z hx y
    have hTx : T (transl z x.1) = radialPath (transl z x.1) := hTe _ hx.regular.continuous
    have hr : (⟨Real.exp (-passage Q z (insField α z x.1) y), Real.exp_pos _⟩ : Ioi (0 : ℝ)) =
        radiusOf κ (y + N x) (radialPath (transl z x.1)) := by
      apply Subtype.ext
      simp only [radiusOf, hid.1, fpM_of_sublinear hx.sublinear, hN]
    have heq : Z (y + N x) x = (levelField Q z y (insField α z x.1), Dw ⟨Real.exp (-passage Q z (insField α z x.1) y), Real.exp_pos _⟩ x.2) := by
      simp only [hZ, hΨ, fieldOf, zoom, jointDil, hTx, hr, hid.2, hN]
    apply propext
    show _ ∈ E ↔ _ ∈ E
    rw [heq]
  simp_rw [hevent]
  -- the two steps
  set A := (ENNReal.ofReal L)⁻¹ * offsetMass μ Z N E a L with hAdef
  set B := (ENNReal.ofReal L)⁻¹ * offsetMass μ Z (fun _ => 0) E a L with hBdef
  set e := (ENNReal.ofReal L)⁻¹ * ∫⁻ x, ENNReal.ofReal (min L |N x|) ∂μ with hedef
  set E' := fieldOf (d := d) (W := W) α ⁻¹' E with hE'
  have hE'm : MeasurableSet E' := measurable_fieldOf α hE
  have hBmix : B = levelMix (lgfRadialLaw d) ((sphericalLaw d).prod Λ) κ (jointDil Dw) a L E' := by
    rw [levelMix_apply hL hκ a L hE'm, hBdef]
    congr 1
    unfold offsetMass
    refine lintegral_congr fun y => ?_
    rw [← hΨlaw, Measure.map_apply hΨm (measurable_zoom hL hκ y hE'm)]
    simp only [add_zero]
    rfl
  have hprob := isProbabilityMeasure_levelAvg hP a hLpos
  have hBfin : B ≠ ⊤ := by
    rw [hBmix, levelMix_eq_prod hP hL]
    exact measure_ne_top _ _
  have heneTop : e ≠ ⊤ := (he.trans ENNReal.ofReal_lt_top).ne
  have hAB : A ≤ B + e := by
    rw [hAdef, hBdef, hedef, ← mul_add]
    exact mul_le_mul' le_rfl (offsetMass_le hZm hNm hE a L)
  have hBA : B ≤ A + e := by
    rw [hAdef, hBdef, hedef, ← mul_add]
    exact mul_le_mul' le_rfl (offsetMass_zero_le hZm hNm hE a L)
  have hAfin : A ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hBfin, heneTop⟩) hAB
  have herr : e.toReal ≤ ε / 2 := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top he.le
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hABr : |A.toReal - B.toReal| ≤ e.toReal := by
    rw [abs_le]
    have h3 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hBfin, heneTop⟩) hAB
    have h4 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hAfin, heneTop⟩) hBA
    rw [ENNReal.toReal_add hBfin heneTop] at h3
    rw [ENNReal.toReal_add hAfin heneTop] at h4
    constructor <;> linarith
  have hmixr := abs_levelMix_sub_le hP hL hc a hLpos hE'm
  have hBr : B.toReal = (levelMix (lgfRadialLaw d) ((sphericalLaw d).prod Λ) κ (jointDil Dw) a L).real E' := by
    rw [hBmix]
    rfl
  have hcone : ((palmLaw (lgfRadialLaw d) κ).prod ((sphericalLaw d).prod Λ)).real E' = ((coneFieldLaw d α κ).prod Λ).real E := by
    rw [← coneRadialLaw_eq_palmLaw, ← map_fieldOf_prod hd hκ hΛ, measureReal_def, measureReal_def, Measure.map_apply (measurable_fieldOf α) hE]
  rw [hcone, ← hBr] at hmixr
  have htri : |A.toReal - ((coneFieldLaw d α κ).prod Λ).real E| ≤ |A.toReal - B.toReal| + |B.toReal - ((coneFieldLaw d α κ).prod Λ).real E| :=
    abs_sub_le _ _ _
  show |A.toReal - ((coneFieldLaw d α κ).prod Λ).real E| ≤ ε
  linarith

end Joint

/-- **Input 4.H**, field only (T3, Input 4.H; T4 Cor 5.7(d)). -/
theorem input4H (hd : 3 ≤ d) (hκ : 0 < κ) (hQ : Q = κ + α) (z : Rd d) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L, L₀ ≤ L → ∀ E : Set (DistRd d), MeasurableSet E →
      |((ENNReal.ofReal L)⁻¹ * ∫⁻ y in Ioc a (a + L), (normLGFLaw d) {H | levelField Q z y (insField α z H) ∈ E}).toReal -
        (coneFieldLaw d α κ).real E| ≤ ε := by
  have hd2 : 2 ≤ d := by omega
  have := isProbabilityMeasure_normLGFLaw (d := d) hd2
  have hΛ : DilationLaw (Measure.dirac ()) (fun (_ : Ioi (0 : ℝ)) (u : Unit) => u) :=
    ⟨inferInstance, measurable_snd, fun _ => Measure.map_id⟩
  obtain ⟨L₀, h0, h⟩ := exists_abs_levelField_sub_le (α := α) hd hκ hQ hΛ z a hε
  refine ⟨L₀, h0, fun L hL E hE => ?_⟩
  have h1 := h L hL (E ×ˢ univ) (hE.prod MeasurableSet.univ)
  have e1 : ∀ y, ((normLGFLaw d).prod (Measure.dirac ())) {x : DistRd d × Unit | (levelField Q z y (insField α z x.1), x.2) ∈ E ×ˢ univ} =
      normLGFLaw d {H | levelField Q z y (insField α z H) ∈ E} := by
    intro y
    have hset : {x : DistRd d × Unit | (levelField Q z y (insField α z x.1), x.2) ∈ E ×ˢ univ} =
        {H | levelField Q z y (insField α z H) ∈ E} ×ˢ univ := by
      ext ⟨H, u⟩
      simp
    rw [hset, Measure.prod_prod]
    simp
  have e2 : ((coneFieldLaw d α κ).prod (Measure.dirac ())).real (E ×ˢ univ) = (coneFieldLaw d α κ).real E := by
    rw [measureReal_def, Measure.prod_prod, measureReal_def]
    simp
  rw [e2] at h1
  simpa only [e1] using h1

/-- The cone law is `coneFieldLaw`, by the pinned law. -/
theorem map_eq_coneFieldLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {h : Ω → DistRd d} (hd : 1 ≤ d)
    (H : IsAlphaQuantumCone d α κ h P) : P.map h = coneFieldLaw d α κ :=
  IsAlphaQuantumCone.map_eq_image hd H

end Rerooting
end GMCTilings
