import NonposCharge.Defs.S14
import NonposCharge.Proofs.S14StrMet
import NonposCharge.Proofs.S14StrNoise

/-!
# Lemma 14.2 (`lem:axstructure`), part (c)

Let `η = H_{0,∞} - H_j`. On `Ω × Ω` let `η'` be this field for the noise which is `W(ω)` on `N` and `W(ω')` off `N`. Then `η = η'` on `U`, so by (A2)
`Z_η(·,·;U) = Z_{η'}(·,·;U)` and `Z_η(·,·;F) = Z_{η'}(·,·;F)` almost surely. For fixed `ω'` the right side is a function of `W|_N`. (A2) is applied to one input which is
`η` or `η'` with probability `1/2` each, since `F_U` in (A2) depends on the input.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal Pointwise

namespace NonposCharge.Proofs

variable {d : ℕ} [NeZero d]

section Inputs

variable {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `H_{0,∞} = h - G` is an admissible input. -/
theorem isLGFPlusCont_Hfine (hd : 3 ≤ d) (S : Setup K P) : IsLGFPlusCont S.Hfine P := by
  have := S.isProbabilityMeasure
  have hc : Measurable S.sphereConst := (measurable_sphereAvg_left 1 0).comp (S.fine.measurable.add (Measurable.ofCont S.measurable_g))
  have hG : Measurable S.G := ContinuousMap.measurable_iff_eval.2 fun x =>
    ((ContinuousMap.measurable_iff_eval.1 S.measurable_g) x).sub hc
  refine ⟨S.fine.measurable, fun ω => -S.G ω, ContinuousMap.measurable_iff_eval.2 fun x =>
    ((ContinuousMap.measurable_iff_eval.1 hG) x).neg, ?_⟩
  have h := (S.isNormalizedLGF_h hd).1
  have he : (fun ω => S.Hfine ω - ofCont (-S.G ω)) = S.h := funext fun ω => by
    have h1 : ofCont (S.G ω) + ofCont (-S.G ω) = 0 := by rw [← ofCont_add, add_neg_cancel, ofCont_zero]
    change _ = S.Hfine ω + ofCont (S.G ω)
    rw [eq_neg_of_add_eq_zero_left h1, sub_eq_add_neg]
  rw [he]; exact h

omit [NeZero d] in
/-- `H_{0,∞} - H_s` is `H_{0,∞} + (-H_s)`. -/
theorem fineBelow_eq_addFun (F : Distribution d) (f : C(Space d, ℝ)) : fineBelow F f = addFun F (-f) := by
  have h1 : ofCont f + ofCont (-f) = 0 := by rw [← ofCont_add, add_neg_cancel, ofCont_zero]
  rw [fineBelow, addFun, eq_neg_of_add_eq_zero_left h1, sub_neg_eq_add]

theorem isLGFPlusCont_fineBelow (hd : 3 ≤ d) (S : Setup K P) (s : ℝ≥0) :
    IsLGFPlusCont (fun ω => fineBelow (S.Hfine ω) (S.sharp s ω)) P := by
  simp only [fineBelow_eq_addFun]
  exact (isLGFPlusCont_Hfine hd S).addFun (g := fun ω => -S.sharp s ω) (ContinuousMap.measurable_iff_eval.2 fun x =>
    ((ContinuousMap.measurable_iff_eval.1 (S.measurable_sharp s)) x).neg)

/-- An admissible input for the law of `T`, evaluated at `T`, is an admissible input. -/
theorem isLGFPlusCont_comp (hd : 3 ≤ d) (S : Setup K P) {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {Q : Measure Ω₁}
    [IsProbabilityMeasure Q] {T : Ω₁ → Ω₂} (hT : Measurable T) {η : Ω₂ → Distribution d} (hη : IsLGFPlusCont η (Q.map T)) :
    IsLGFPlusCont (fun x => η (T x)) Q := by
  have : IsProbabilityMeasure (Q.map T) := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance
  obtain ⟨h', f, hh, hlaw, hf, he⟩ := (isLGFPlusCont_iff hd S η).1 hη
  refine (isLGFPlusCont_iff hd S _).2 ⟨fun x => h' (T x), fun x => f (T x), hh.comp hT, ?_, hf.comp hT, fun x => he (T x)⟩
  rw [← hlaw, Measure.map_map hh hT]; rfl

/-- The fair mixture of two inputs. -/
theorem isLGFPlusCont_mix (hd : 3 ≤ d) (S : Setup K P) {Ω₁ : Type*} [MeasurableSpace Ω₁] {Q : Measure Ω₁}
    [IsProbabilityMeasure Q] {η₁ η₂ : Ω₁ → Distribution d} (h₁ : IsLGFPlusCont η₁ Q) (h₂ : IsLGFPlusCont η₂ Q) :
    IsProbabilityMeasure ((2⁻¹ : ℝ≥0∞) • (Q.map (fun x => (x, true)) + Q.map fun x => (x, false))) ∧
    IsLGFPlusCont (fun p : Ω₁ × Bool => cond p.2 (η₁ p.1) (η₂ p.1))
      ((2⁻¹ : ℝ≥0∞) • (Q.map (fun x => (x, true)) + Q.map fun x => (x, false))) := by
  have m1 : Measurable fun x : Ω₁ => (x, true) := by fun_prop
  have m2 : Measurable fun x : Ω₁ => (x, false) := by fun_prop
  have hP : IsProbabilityMeasure ((2⁻¹ : ℝ≥0∞) • (Q.map (fun x => (x, true)) + Q.map fun x => (x, false))) := ⟨by
    rw [Measure.smul_apply, Measure.add_apply, Measure.map_apply m1 .univ, Measure.map_apply m2 .univ]
    simp only [preimage_univ, measure_univ, smul_eq_mul, one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top⟩
  refine ⟨hP, ?_⟩
  obtain ⟨g₁, f₁, hg₁, hl₁, hf₁, he₁⟩ := (isLGFPlusCont_iff hd S η₁).1 h₁
  obtain ⟨g₂, f₂, hg₂, hl₂, hf₂, he₂⟩ := (isLGFPlusCont_iff hd S η₂).1 h₂
  have mc : ∀ {E : Type _} [MeasurableSpace E] {a b : Ω₁ → E}, Measurable a → Measurable b →
      Measurable fun p : Ω₁ × Bool => cond p.2 (a p.1) (b p.1) := fun {E _ a b} ha hb =>
    measurable_from_prod_countable_left fun i => by cases i; exacts [hb, ha]
  refine (isLGFPlusCont_iff hd S _).2 ⟨fun p => cond p.2 (g₁ p.1) (g₂ p.1), fun p => cond p.2 (f₁ p.1) (f₂ p.1), mc hg₁ hg₂, ?_,
    mc hf₁ hf₂, ?_⟩
  · rw [Measure.map_smul (hf := (mc hg₁ hg₂).aemeasurable), Measure.map_add _ _ (mc hg₁ hg₂), Measure.map_map (mc hg₁ hg₂) m1, Measure.map_map (mc hg₁ hg₂) m2]
    change (2⁻¹ : ℝ≥0∞) • (Q.map g₁ + Q.map g₂) = _
    rw [hl₁, hl₂, ← two_smul ℝ≥0∞, smul_smul, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_smul]
  · rintro ⟨x, i⟩
    cases i
    exacts [he₂ x, he₁ x]

end Inputs

/-- (A2) for two inputs which agree on `U`: the internal metrics on `U` agree. -/
theorem internal_eq_of_restrict_eq (hd : 3 ≤ d) (K : NoiseKernel d) {ξ q : ℝ} {Z : Distribution d → LSCMetric (Space d)}
    (hZ : IsStrongExpMetric ξ q Z) {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q] {η₁ η₂ : Ω → Distribution d}
    (h₁ : IsLGFPlusCont η₁ Q) (h₂ : IsLGFPlusCont η₂ Q) (U : Opens (Space d))
    (h : ∀ᵐ x ∂Q, restrictTo U (η₁ x) = restrictTo U (η₂ x)) :
    ∀ᵐ x ∂Q, ∀ p : U × U, (Z (η₁ x)).toExtMetric.internal U p = (Z (η₂ x)).toExtMetric.internal U p := by
  obtain ⟨Ω₀, _, P₀, ⟨S⟩⟩ := Setup.exists_probabilitySpace (d := d) (by omega) K
  obtain ⟨hP, hm⟩ := isLGFPlusCont_mix hd S h₁ h₂
  obtain ⟨F, -, hF⟩ := hZ.locality _ _ hm U
  have m1 : Measurable fun x : Ω => (x, true) := by fun_prop
  have m2 : Measurable fun x : Ω => (x, false) := by fun_prop
  rw [ae_iff, Measure.smul_apply, smul_eq_mul, mul_eq_zero] at hF
  have hF := ae_add_measure_iff.1 (ae_iff.2 (hF.resolve_left (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top)))
  filter_upwards [ae_of_ae_map m1.aemeasurable hF.1, ae_of_ae_map m2.aemeasurable hF.2, h] with x e1 e2 e3 p
  have e1 := e1 p
  have e2 := e2 p
  simp only [Bool.cond_true, Bool.cond_false] at e1 e2
  rw [e1, e2, e3]

variable {K : NoiseKernel d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- Part (c) for the metric `Z_η`, `η = H_{0,∞} - H_s`: `Z_η(·,·;F)` is a.s. equal to a function of the noise in `N`. -/
theorem exists_local_fam (hd : 3 ≤ d) {ξ q : ℝ} {Z : Distribution d → LSCMetric (Space d)} (hZ : IsStrongExpMetric ξ q Z)
    (S : Setup K P) {R : ℝ} (hR : IsKernelRadius K R) {U : Set (Space d)} (hU : IsOpen U) (s : ℝ≥0) (F : Polycube d)
    (hF : (F : Set (Space d)) ⊆ U) : ∃ G : Ω → LSCOn F.1,
      Measurable[noiseBlockSigma P S.W (noiseBox U (R * (2 : ℝ) ^ (-(s : ℝ))) 0 ((2 : ℝ) ^ (-(s : ℝ))))] G ∧
        ∀ᵐ ω ∂P, (Z (fineBelow (S.Hfine ω) (S.sharp s ω))).toExtMetric.fam F = G ω := by
  have := S.isProbabilityMeasure
  set A : Set (ℝ × Space d) := noiseBox U (R * (2 : ℝ) ^ (-(s : ℝ))) 0 ((2 : ℝ) ^ (-(s : ℝ))) with hAdef
  have hA : MeasurableSet A := measurableSet_Ioc.prod hU.add_right.measurableSet
  let Uo : Opens (Space d) := ⟨U, hU⟩
  -- the first coordinate `ω'` gives the noise off `A`, the second coordinate `ω` the noise in `A`
  let α : Ω → Noise d := fun ω f => S.W (cutN hA f) ω
  let β : Ω → Noise d := fun ω f => S.W (cutN hA.compl f) ω
  have hα : Measurable α := measurable_pi_iff.2 fun f => S.whiteNoise.measurable _
  have hβ : Measurable β := measurable_pi_iff.2 fun f => S.whiteNoise.measurable _
  let T : Ω × Ω → Noise d × Noise d := fun p => (β p.1, α p.2)
  have hT : Measurable T := (hβ.comp measurable_fst).prodMk (hα.comp measurable_snd)
  let W' : WhiteNoiseIndex d → Noise d × Noise d → ℝ := fun f p => p.1 f + p.2 f
  have hW'm : ∀ f, Measurable (W' f) := fun f =>
    ((measurable_pi_apply f).comp measurable_fst).add ((measurable_pi_apply f).comp measurable_snd)
  have hW' : IsWhiteNoise ((P.prod P).map T) W' := by
    refine isWhiteNoise_map hW'm hT ?_
    have h := isWhiteNoise_glue S.whiteNoise S.whiteNoise hA.compl
    simpa only [compl_compl] using h
  obtain ⟨S', hS'⟩ := Setup.exists_setup hW' K
  let η' : Noise d × Noise d → Distribution d := fun p => fineBelow (S'.Hfine p) (S'.sharp s p)
  have hη'm : Measurable η' := measurable_fineBelow S' s
  have h2 : IsLGFPlusCont (fun p => η' (T p)) (P.prod P) := isLGFPlusCont_comp hd S hT (isLGFPlusCont_fineBelow hd S' s)
  have hsnd : (P.prod P).map Prod.snd = P := Measure.map_snd_prod.trans (by simp)
  have h1 : IsLGFPlusCont (fun p : Ω × Ω => fineBelow (S.Hfine p.2) (S.sharp s p.2)) (P.prod P) :=
    isLGFPlusCont_comp hd S measurable_snd (η := fun ω => fineBelow (S.Hfine ω) (S.sharp s ω))
      (by rw [hsnd]; exact isLGFPlusCont_fineBelow hd S s)
  -- the two fields agree on `U`
  have hres : ∀ᵐ p ∂(P.prod P), restrictTo Uo (fineBelow (S.Hfine p.2) (S.sharp s p.2)) = restrictTo Uo (η' (T p)) := by
    have hj : ∀ᵐ p ∂(P.prod P), ∀ j : ℕ × ℕ, restrictTo Uo (fineBelow (S.Hfine p.2) (S.sharp s p.2)) (distGen Uo j) =
        restrictTo Uo (η' (T p)) (distGen Uo j) := by
      refine ae_all_iff.2 fun j => ?_
      set φ : Test d := testIncl Uo (distGen Uo j) with hφ
      set f := fineVector K (scaleOf s) φ with hf
      have hsupp : ∀ᵐ p ∂(volume : Measure (ℝ × Space d)), p ∉ A → f p = 0 :=
        fineVector_supported hR (scaleOf s) φ fun x hx => by
          rw [hφ, testIncl_apply]
          exact image_eq_zero_of_notMem_tsupport fun h => hx ((distGen Uo j).tsupport_subset h)
      have q1 : ∀ᵐ p ∂(P.prod P), fineBelow (S.Hfine p.2) (S.sharp s p.2) φ = S.W f p.2 :=
        ae_of_ae_map measurable_snd.aemeasurable (by rw [hsnd]; exact fineBelow_ae_eq S s φ)
      have q2 : ∀ᵐ p ∂(P.prod P), η' (T p) φ = W' f (T p) :=
        ae_of_ae_map hT.aemeasurable (by have h := fineBelow_ae_eq S' s φ; rw [hS'] at h; exact h)
      have q3 : ∀ᵐ p ∂(P.prod P), S.W 0 p.1 = 0 :=
        ae_of_ae_map measurable_fst.aemeasurable (by
          rw [show (P.prod P).map Prod.fst = P from Measure.map_fst_prod.trans (by simp)]
          exact whiteNoise_zero S.whiteNoise)
      filter_upwards [q1, q2, q3] with p e1 e2 e3
      change fineBelow (S.Hfine p.2) (S.sharp s p.2) φ = η' (T p) φ
      rw [e1, e2]
      change _ = S.W (cutN hA.compl f) p.1 + S.W (cutN hA f) p.2
      rw [cutN_compl_eq_zero hA hsupp, cutN_eq_self hA hsupp, e3, zero_add]
    filter_upwards [hj] with p hp
    exact injective_distOn_pairings Uo (funext hp)
  have hfam : ∀ᵐ p ∂(P.prod P), (Z (fineBelow (S.Hfine p.2) (S.sharp s p.2))).toExtMetric.fam F =
      (Z (η' (T p))).toExtMetric.fam F := by
    filter_upwards [internal_eq_of_restrict_eq hd K hZ h1 h2 Uo hres] with p hp
    exact fam_congr F hF hp
  obtain ⟨ω', hω'⟩ := (Measure.ae_ae_of_ae_prod hfam).exists
  have hg : Measurable fun p : Noise d × Noise d => (Z (η' p)).toExtMetric.fam F :=
    (measurable_fam_lsc F).comp (hZ.measurable.comp hη'm)
  refine ⟨fun ω => (Z (η' (β ω', α ω))).toExtMetric.fam F, ?_, hω'⟩
  have hαN : Measurable[noiseBlockSigma P S.W A] α := (@measurable_pi_iff Ω _ _ (noiseBlockSigma P S.W A) _ α).2 fun f =>
    measurable_noiseBlockSigma (S.whiteNoise.measurable _) (cutN_supported hA f) (ae_eq_refl _)
  exact (hg.comp measurable_prodMk_left).comp hαN

end NonposCharge.Proofs
