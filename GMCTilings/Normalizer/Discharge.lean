import GMCTilings.Normalizer.Main
import GMCTilings.Rerooting.Input4H
import GMCTilings.GMC.Insertion
import GMCTilings.GMC.ConeInputs
import GMCTilings.ConeMass.Discharge

/-!
# Clause (a) of Theorem 1.1, with no hypotheses

`input4H`: block F's `Rerooting.input4H` is `Input4H`. `zoomField` is W10's `levelField` at `insField`, by definition. The radial process is `S' - κ s + H_1(z)` with `S' = radialPath H'` and `H' = H(z + ·) - H_1(z)`,
so it is regular for the good fields of block F. W10's identity of the passage with `firstPassage` gives the jointly measurable version of the zoom.

`normalizerInput : NormalizerInput` is `0 < Z < ∞`, from block D's `gmcInput`, `massBoundsInput`, `insertionInput` and GST-CONEMASS's `coneMassInput_of_gmcInput`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace GMCTilings.Normalizer

open HigherDimLQGMetric Cone Rerooting
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- `zoomField` is W10's `levelField`. -/
theorem zoomField_eq_levelField (γ : ℝ) (z : Rd d) (y : ℝ) (g : DistRd d) :
    zoomField d γ z y g = levelField (coupling d γ) z y (insField (alpha d γ) z g) := rfl

/-- The sphere averages of `G_z` at `z`, for the good fields of block F. -/
theorem sphereAvg_insField (hd : 1 ≤ d) (α : ℝ) (z : Rd d) {H : DistRd d} (hf : IsGoodLGF (transl z H)) (s : ℝ) :
    sphereAvg (insField α z H) (Real.exp (-s)) z = radialPath (transl z H) s + α * s + sphereAvg H 1 z := by
  set f := transl z H with hfdef
  set N := sphereAvg H 1 z with hN
  set S := radialPath f with hS
  set g := sphericalPart f with hg
  have hnull : ∀ r : ℝ, 0 < r → Tendsto (sphereAvgSeq g r 0) atTop (𝓝 0) := fun r hr =>
    tendsto_sphereAvgSeq_sphericalPart hd hf.regular hf.sublinear hr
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
  have h1 := sphereAvg_affineComp_one z (insField α z H) (Real.exp (-s)) 0
  rw [zero_add, hframe] at h1
  rw [← h1, hG', sphereAvg_addConst_of_tendsto hd (tendsto_sphereAvgSeq_radialDist_add hd hf.sublinear hnull (Real.exp_pos _)),
    sphereAvg_radialDist_add hd hf.sublinear hnull (Real.exp_pos _), radialValue_exp]

/-- The radial process of `G_z` is regular, for the good fields of block F. -/
theorem isRegularAt_of_isGoodLGF (hd : 1 ≤ d) {Q α κ : ℝ} (hκ : 0 < κ) (hQ : Q = κ + α) (z : Rd d) {H : DistRd d} (hf : IsGoodLGF (transl z H)) :
    IsRegularAt Q z (gZ α z H) := by
  have e : sigPath Q z (gZ α z H) = fun s => drift κ (radialPath (transl z H)) s + sphereAvg H 1 z := by
    funext s
    show sphereAvg (insField α z H) (Real.exp (-s)) z - Q * s = _
    rw [sphereAvg_insField hd α z hf s, hQ]
    simp only [drift]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [e]
    simp only [drift]
    fun_prop
  · rw [e]
    exact tendsto_atTop_add_const_right _ _ (tendsto_drift_atBot hκ hf.sublinear)
  · rw [e]
    exact tendsto_atBot_add_const_right _ _ (tendsto_drift_atTop hκ hf.sublinear)

/-- A jointly measurable version of the zoom. -/
theorem exists_measurable_zoom (hd : 3 ≤ d) {γ : ℝ} (hγ : InRange d γ) (z : Rd d) :
    ∃ Z : ℝ × DistRd d → DistRd d, Measurable Z ∧ ∀ᵐ g ∂normLGFLaw d, ∀ y, zoomField d γ z y g = Z (y, g) := by
  have hd1 : 1 ≤ d := by omega
  have hκ := hγ.kappa_pos
  obtain ⟨T, hT, hTe⟩ := exists_measurable_radialPath (d := d)
  set κ := kappa d γ with hκdef
  set α := alpha d γ with hαdef
  set Q := coupling d γ with hQdef
  have hQ : Q = κ + α := by
    rw [hκdef, kappa]
    ring
  -- the radius
  let r : ℝ × DistRd d → Ioi (0 : ℝ) := fun p => radiusOf κ (p.1 + sphereAvg p.2 1 z) (T (transl z p.2))
  have hr : Measurable r := by
    have h1 : Measurable fun p : ℝ × DistRd d => (p.1 + sphereAvg p.2 1 z, T (transl z p.2)) :=
      (measurable_fst.add ((measurable_sphereAvg_left 1 z).comp measurable_snd)).prodMk (hT.comp ((measurable_transl z).comp measurable_snd))
    exact (measurable_radiusOf_uncurry hκ).comp h1
  have hrr : Measurable fun p : ℝ × DistRd d => (r p : ℝ) := measurable_subtype_coe.comp hr
  let Z : ℝ × DistRd d → DistRd d := fun p =>
    addConst (affineComp (r p : ℝ) 0 (affineComp 1 z (gZ α z p.2))) (Q * Real.log (r p) + p.1)
  have hZ : Measurable Z := by
    have h1 : Measurable fun p : ℝ × DistRd d => affineComp 1 z (gZ α z p.2) :=
      (measurable_affineComp 1 z).comp ((measurable_gZ α z).comp measurable_snd)
    have h2 : Measurable fun p : ℝ × DistRd d => affineComp (r p : ℝ) 0 (affineComp 1 z (gZ α z p.2)) :=
      measurable_affineComp_uncurry.comp (hr.prodMk h1)
    exact Measurable.addConst h2 ((hrr.log.const_mul Q).add measurable_fst)
  refine ⟨Z, hZ, ?_⟩
  filter_upwards [ae_isGoodLGF_transl hd z] with g hg y
  have hid := levelField_insField_eq (α := α) hd1 hκ hQ z hg y
  have hTg : T (transl z g) = radialPath (transl z g) := hTe _ hg.regular.continuous
  have hrv : (r (y, g) : ℝ) = Real.exp (-Rerooting.passage Q z (insField α z g) y) := by
    show Real.exp (-fpM κ (y + sphereAvg g 1 z, T (transl z g))) = _
    rw [hTg, fpM_of_sublinear hg.sublinear, hid.1]
  have hZeq : zoomField d γ z y g = coneMove Q z (Real.exp (-Rerooting.passage Q z (insField α z g) y)) y (insField α z g) := rfl
  have hcomp : affineComp (Real.exp (-Rerooting.passage Q z (insField α z g) y)) z (insField α z g) =
      affineComp (Real.exp (-Rerooting.passage Q z (insField α z g) y)) 0 (affineComp 1 z (insField α z g)) := by
    rw [affineComp_affineComp]
    simp
  rw [hZeq]
  simp only [Z, coneMove]
  rw [hrv, hcomp]
  rfl

/-- The local limit of Input 4.H, from block F. -/
theorem input4H_limit {γ : ℝ} (hγ : InRange d γ) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (H : IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P) (z : Rd d) (a : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ N₀ : ℝ, 0 < N₀ ∧ ∀ N, N₀ ≤ N → ∀ E : Set (DistRd d), MeasurableSet E →
      |((ENNReal.ofReal N)⁻¹ * ∫⁻ y in Ioc a (a + N), normLGFLaw d {g | zoomField d γ z y g ∈ E}).toReal - (P.map h).real E| ≤ η := by
  have hd3 := hγ.three_le
  have hd1 : 1 ≤ d := by omega
  have hκ := hγ.kappa_pos
  have hQ : coupling d γ = kappa d γ + alpha d γ := by
    rw [kappa]
    ring
  obtain ⟨L₀, hL₀, hL⟩ := Rerooting.input4H (α := alpha d γ) hd3 hκ hQ z a hη
  refine ⟨L₀, hL₀, fun N hN E hE => ?_⟩
  rw [map_eq_coneFieldLaw hd1 H]
  simp_rw [zoomField_eq_levelField]
  exact hL N hN E hE

/-- **Input 4.H**, from block F. -/
theorem input4H {γ : ℝ} (hγ : InRange d γ) : Input4H d γ where
  regular := fun z _ => by
    have hd3 := hγ.three_le
    have hd1 : 1 ≤ d := by omega
    have hQ : coupling d γ = kappa d γ + alpha d γ := by
      rw [kappa]
      ring
    filter_upwards [ae_isGoodLGF_transl hd3 z] with g hg
    exact isRegularAt_of_isGoodLGF hd1 hγ.kappa_pos hQ z hg
  joint := fun z _ => exists_measurable_zoom hγ.three_le hγ z
  local_limit := fun _ _ _ _ _ H z _ a _ hη => input4H_limit hγ H z a hη

/-- **Clause (a) of Theorem 1.1: `0 < Z < ∞`**, with no hypotheses. -/
theorem normalizerInput : NormalizerInput := by
  refine normalizerInput_of massBoundsInput (ConeMass.coneMassInput_of_gmcInput gmcInput massBoundsInput) (fun d γ hγ => ?_) (fun d γ hγ => input4H hγ)
  have hd3 := hγ.three_le
  have hdR := hγ.three_le_real
  have hg := hγ.gamma_sq_lt_sixteenth
  have hα0 := hγ.alpha_pos
  have hαγ := hγ.alpha_lt_gamma
  have hγ0 := hγ.pos
  refine ⟨insertionInput hd3 (by linarith), insertionInput hd3 ?_⟩
  nlinarith

/-- The form of `Theorem11Statement`'s clause (a): `normalizer d γ (P.map h)` for a cone field `h`. -/
theorem normalizer_pos_finite' {γ : ℝ} (hγ : InRange d γ) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (H : IsAlphaQuantumCone d (alpha d γ) (kappa d γ) h P) : 0 < normalizer d γ (P.map h) ∧ normalizer d γ (P.map h) < ⊤ :=
  normalizerInput d γ hγ Ω _ P inferInstance h H

end GMCTilings.Normalizer
