import NonposCharge.Proofs.S10NorB
import NonposCharge.Proofs.S09Sta

/-!
# Lemma 10.8 (`lem:normalize`), third part: the normalized data are a scale family
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Nor

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {O : Type*} {A : ScaleData d O} {O' : Set O} {h : MapsTo A.shift O' O'}

/-- The versions under the new law, as versions under the old law. -/
def pullV {ω : O'} (V : (A.normalize O' h).Field K ω) : A.Field K (ω : O) :=
  ⟨pull (scE d (cst A ω)⁻¹) V.1, by
    funext v p
    show V.1.W v (scE d (cst A ω)⁻¹ p) = _
    rw [V.2]; rfl⟩

omit [NeZero d] in
theorem map_equiv_map {Ω Ω' β : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace β] {μ : Measure Ω} (e : Ω ≃ᵐ Ω')
    {f : Ω' → β} (hf : AEMeasurable (f ∘ e) μ) : (μ.map e).map f = μ.map (f ∘ e) :=
  AEMeasurable.map_map_of_aemeasurable (e.measurableEmbedding.aemeasurable_map_iff.2 hf) e.measurable.aemeasurable

/-! ### (S2) -/

theorem cameronMartin_normalize (hA : IsScaleFamily K ξ A) (ω : O') (v : TestNoise d) :
    ((A.normalize O' h).law ω).map (fun p => (shiftNoise v.toL2 p.1, weylMet p.2.1 fun x => Real.exp (ξ * v.T K x),
      weylMet p.2.2 fun x => Real.exp (ξ * v.T K x))) = ((A.normalize O' h).law ω).withDensity fun p => cmDensity v.toL2 p.1 := by
  set c := (cst A ω)⁻¹ with hc
  let X : Triple d → Triple d := fun p => (shiftNoise v.toL2 p.1, weylMet p.2.1 fun x => Real.exp (ξ * v.T K x),
      weylMet p.2.2 fun x => Real.exp (ξ * v.T K x))
  have hρ : Measurable fun p : Triple d => cmDensity v.toL2 p.1 := ENNReal.measurable_ofReal.comp
    (Real.measurable_exp.comp (((measurable_pi_apply v.toL2).comp measurable_fst).sub_const _))
  have h1 : (A.law ω).map X = (A.law ω).withDensity fun p => cmDensity v.toL2 p.1 := hA.cameronMartin ω v
  have := hA.isProbabilityMeasure (ω : O)
  have hX : AEMeasurable X (A.law ω) := by
    obtain ⟨u, -, hu0⟩ := exists_low_ne_zero d
    have hm : Measurable fun q : Triple d => q.1 u := (measurable_pi_apply _).comp measurable_fst
    refine aemeasurable_of_map (IsProbabilityMeasure.ne_zero _) fun b => ⟨_, hm (measurableSet_singleton (b.1 u)), rfl, ?_⟩
    rw [h1]
    exact withDensity_absolutelyContinuous _ _ (noAtom (hA.noise (ω : O)) hu0 _)
  have h2 : X ∘ scE d c = scE d c ∘ X := funext fun p => by
    simp only [X, Function.comp_apply, scE_apply, weylMet_smulMet]
  rw [normalize_law, ← hc]
  change ((A.law ω).map (scE d c)).map X = _
  rw [map_equiv_map _ (h2 ▸ (scE d c).measurable.comp_aemeasurable hX), h2,
    ← AEMeasurable.map_map_of_aemeasurable (scE d c).measurable.aemeasurable hX, h1]
  refine Measure.ext fun s hs => ?_
  rw [(scE d c).map_apply, withDensity_apply _ ((scE d c).measurable hs), withDensity_apply _ hs,
    setLIntegral_map hs hρ (scE d c).measurable]
  rfl

/-! ### (S3) -/

theorem scaling_normalize (hA : IsScaleFamily K ξ A) {C₁ : ℝ} (hC₁ : 0 < C₁)
    (hO : ∀ ω ∈ O', A.Cstar ω ∈ Icc (ENNReal.ofReal C₁⁻¹) (ENNReal.ofReal C₁)) (ω : O') (V : (A.normalize O' h).Field K ω) (j : ℕ)
    (z : Space d) (hz : IsDyadic z) :
    let X : Triple d → LowNoise d × ExtMetric (Space d) × ExtMetric (Space d) := fun p =>
      (zoomNoise z j p.1, zoomMet ξ ((A.normalize O' h).kD j ω) (fun x => V.1.H 0 j x p) z j p.2.1,
        zoomMet ξ ((A.normalize O' h).kE j ω) (fun x => V.1.H 0 j x p) z j p.2.2)
    IndepFun X (fullNoiseRestriction V.1.W (Ioi ((2 : ℝ) ^ (-(j : ℝ))) ×ˢ univ)) ((A.normalize O' h).law ω) ∧
      ((A.normalize O' h).law ω).map X = ((A.normalize O' h).law ((A.normalize O' h).shift^[j] ω)).map fun p => (lowNoise p.1, p.2) := by
  intro X
  set c := (cst A ω)⁻¹ with hc
  set c' := (cst A (A.shift^[j] ω))⁻¹ with hc'
  have hkey : c * (A.kD j ω)⁻¹ = c' * (A.kE j ω)⁻¹ := cst_shift hA hC₁ (hO _ ω.2) (hO _ (h.iterate j ω.2))
  let Y := zoomX ξ (A.kD j ω) (A.kE j ω) ((pullV V).1.H 0 j) z j
  have hY : AEMeasurable Y (A.law ω) := aemeasurable_zoomX hA ω (pullV V) j hz
  have hXY : X ∘ scE d c = scT c' ∘ Y := funext fun p => by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    show zoomMet ξ (A.kD j ω) _ z j (smulMet c p.2.2) = smulMet c' (zoomMet ξ (A.kE j ω) _ z j p.2.2)
    rw [zoomMet_smulMet, zoomMet_eq, zoomMet_eq ξ (A.kE j ω), smulMet_smulMet, smulMet_smulMet, hkey]; rfl
  obtain ⟨h1, h2⟩ := hA.scaling ω (pullV V) j z hz
  have hl : (A.normalize O' h).law ((A.normalize O' h).shift^[j] ω) = (A.law (A.shift^[j] ω)).map (scE d c') := by
    rw [normalize_law, coe_iterate]
  constructor
  · refine indepFun_map (μ := A.law ω) (scE d c) ?_
    rw [hXY]
    have h4 : IndepFun Y (fullNoiseRestriction (pullV V).1.W (Ioi ((2 : ℝ) ^ (-(j : ℝ))) ×ˢ univ)) (A.law ω) := h1
    have h5 := h4.comp (φ := scT c') (ψ := id) (measurable_scT c') measurable_id
    exact h5
  · have h3 : (fun p : Triple d => (lowNoise p.1, p.2)) ∘ scE d c' = scT c' ∘ fun p : Triple d => (lowNoise p.1, p.2) := rfl
    refine Eq.trans ?_ (congrArg (Measure.map _) hl.symm)
    change ((A.law ω).map (scE d c)).map X = _
    rw [map_equiv_map _ (hXY ▸ (measurable_scT c').comp_aemeasurable hY), hXY,
      ← AEMeasurable.map_map_of_aemeasurable (measurable_scT c').aemeasurable hY, Measure.map_map measurable_low (scE d c').measurable, h3,
      ← Measure.map_map (measurable_scT c') measurable_low]
    exact congrArg (Measure.map (scT c')) h2

/-! ### (S4) -/

theorem local_indep_normalize (hA : IsScaleFamily K ξ A) (ω : O') (V : (A.normalize O' h).Field K ω) (R : ℝ) (hR : IsKernelRadius K R)
    (m : ℕ) (U : Fin m → Set (Space d)) (j : Fin m → ℕ) (hU : ∀ i, IsOpen (U i) ∧ Bornology.IsBounded (U i))
    (hdis : Pairwise (fun i i' => Disjoint (noiseBox (U i) (R * (2 : ℝ) ^ (-(j i : ℝ))) 0 ((2 : ℝ) ^ (-(j i : ℝ))))
      (noiseBox (U i') (R * (2 : ℝ) ^ (-(j i' : ℝ))) 0 ((2 : ℝ) ^ (-(j i' : ℝ)))))) :
    iIndep (fun o : Option (Fin m) => o.elim
      (noiseBlockSigma ((A.normalize O' h).law ω) V.1.W ((Ioi (0 : ℝ) ×ˢ univ) \
        ⋃ i, noiseBox (U i) (R * (2 : ℝ) ^ (-(j i : ℝ))) 0 ((2 : ℝ) ^ (-(j i : ℝ)))))
      fun i => noiseBlockSigma ((A.normalize O' h).law ω) V.1.W (noiseBox (U i) (R * (2 : ℝ) ^ (-(j i : ℝ))) 0 ((2 : ℝ) ^ (-(j i : ℝ)))) ⊔
        ⨆ (F : Polycube d) (_ : (F : Set (Space d)) ⊆ U i),
          MeasurableSpace.comap (fun p => (weylMet p.2.1 fun x => Real.exp (-ξ * V.1.H 0 (j i) x p)).fam F) inferInstance ⊔
          MeasurableSpace.comap (fun p => (weylMet p.2.2 fun x => Real.exp (-ξ * V.1.H 0 (j i) x p)).fam F) inferInstance)
      ((A.normalize O' h).law ω) := by
  refine iIndep_map (scE d (cst A ω)⁻¹) (fun o => ?_) (hA.local_indep ω (pullV V) R hR m U j hU hdis)
  cases o with
  | none => exact noiseBlockSigma_comap _ V.1.W _
  | some i =>
    simp only [Option.elim, MeasurableSpace.comap_sup, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    refine sup_le_sup (noiseBlockSigma_comap _ V.1.W _) (iSup₂_mono fun F _ => sup_le_sup le_rfl ?_)
    have h1 : ((fun p : Triple d => (weylMet p.2.2 fun x => Real.exp (-ξ * V.1.H 0 (j i) x p)).fam F) ∘ scE d (cst A ω)⁻¹) =
        smulLSC (cst A ω)⁻¹ ∘ fun p : Triple d => (weylMet p.2.2 fun x => Real.exp (-ξ * (pullV V).1.H 0 (j i) x p)).fam F :=
      funext fun p => by
        simp only [Function.comp_apply, scE_apply, weylMet_smulMet, fam_smulMet]; rfl
    rw [h1, ← MeasurableSpace.comap_comp]
    have h2 : Measurable (smulLSC (cst A ω)⁻¹ : LSCOn F.1 → LSCOn F.1) :=
      ((continuous_smulLSC F.1).comp (continuous_const.prodMk continuous_id)).measurable
    exact MeasurableSpace.comap_mono h2.comap_le

/-! ### (S5) and (S6) -/

omit [NeZero d] in
/-- The metric `Ê` of the new data. -/
theorem labelMet_smulMet {κ κ' : ℕ → PosReal} {j : ℕ} {c c' : PosReal} (hk : c * (κ j)⁻¹ = c' * (κ' j)⁻¹)
    (f : ℕ → Space d → ℝ) (E : ExtMetric (Space d)) (z : Space d) :
    labelMet ξ κ f (smulMet c E) z j = smulMet c' (labelMet ξ κ' f E z j) := by
  rw [labelMet, labelMet, affMet_smulMet, smulMet_affMet]
  congr 1
  calc (unitAt ξ κ f z j)⁻¹ * c = (twoPow (-(j : ℝ)))⁻¹ * (expPos (ξ * f j z))⁻¹ * (c * (κ j)⁻¹) := by
        rw [unitAt, mul_inv, mul_inv]; ac_rfl
    _ = _ := by rw [hk, unitAt, mul_inv, mul_inv]; ac_rfl

omit [NeZero d] in
theorem inv_cst_mem {ω : O} {C₁ : ℝ} (hC₁ : 0 < C₁) (hω : A.Cstar ω ∈ Icc (ENNReal.ofReal C₁⁻¹) (ENNReal.ofReal C₁)) :
    (((cst A ω)⁻¹ : PosReal) : ℝ) ∈ Icc (max C₁ 1)⁻¹ (max C₁ 1) := by
  have h1 := cst_mem hC₁ hω
  have h2 : (((cst A ω)⁻¹ : PosReal) : ℝ) = (cst A ω : ℝ)⁻¹ := rfl
  rw [h2]
  constructor
  · exact inv_anti₀ (cst A ω).2 (h1.2.trans (le_max_left _ _))
  · exact (inv_le_of_inv_le₀ hC₁ h1.1).trans (le_max_left _ _)

omit [NeZero d] in
theorem certified_smul (hd : 3 ≤ d) (hξ : 0 < ξ) (q : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) (a : ℝ), 1 ≤ a → ∀ L' : ℕ,
    C * a ^ 2 * Real.exp (2 * ξ * 0) * (L + 0 + 1) ≤ L' → ∀ (η : ℕ → Space d → ℝ) (D E : ExtMetric (Space d)), (∀ l, Continuous (η l)) →
      IsLocallyRegular D → IsLocallyRegular E → ∀ c : PosReal, (c : ℝ) ∈ Icc a⁻¹ a →
        Certified ξ q L ⊤ η D E → Certified ξ q L' ⊤ η D (smulMet c E) := by
  obtain ⟨C, hC, h⟩ := certificate_stable (d := d) hd hξ q
  refine ⟨C, hC, fun L a ha L' hL' η D E hη hD hE c hc hcert => ?_⟩
  have h1 := (h L a 0 ha le_rfl L' hL' ⊤ η D E hη hD hE (fun _ => 0) continuous_const 1
    ⟨inv_le_one_of_one_le₀ ha, ha⟩ c hc).1 (fun x _ => by simp) hcert
  simp only [mul_zero, Real.exp_zero, mul_one, add_zero] at h1
  have h2 := weylMet_const hD 1
  rw [smulMet_one] at h2
  rw [weylMet_const hE c, show (fun _ : Space d => (1 : ℝ)) = fun _ => ((1 : PosReal) : ℝ) from rfl, h2] at h1
  exact h1

theorem certified_normalize (hd : 3 ≤ d) (hξ : 0 < ξ) (hA : IsScaleFamily K ξ A) {C₁ : ℝ} (hC₁ : 0 < C₁)
    (hO : ∀ ω ∈ O', A.Cstar ω ∈ Icc (ENNReal.ofReal C₁⁻¹) (ENNReal.ofReal C₁)) (p₀ : ℝ) (hp₀ : 0 < p₀) :
    ∃ L : ℕ, ∀ (ω : O') (V : (A.normalize O' h).Field K ω) (b : ℕ), (A.normalize O' h).law ω
      {p | ¬ LabelCertified ξ (charge K ξ) ((A.normalize O' h).kD · ω) ((A.normalize O' h).kE · ω) (V.1.levels p) p.2.1 p.2.2 L ⊤ 0 b} ≤
        ENNReal.ofReal p₀ := by
  obtain ⟨C, hC, hst⟩ := certified_smul (d := d) hd hξ (charge K ξ)
  obtain ⟨L, hL⟩ := hA.certified p₀ hp₀
  refine ⟨⌈C * (max C₁ 1) ^ 2 * Real.exp (2 * ξ * 0) * (L + 0 + 1)⌉₊, fun ω V b => ?_⟩
  refine ((scE d (cst A ω)⁻¹).map_apply (μ := A.law ω) _).trans_le ?_
  refine (measure_mono_ae ?_).trans (hL ω (pullV V) b)
  filter_upwards [hA.regular ω] with p hp hnot hcert
  refine hnot ?_
  show Certified _ _ _ _ _ _ (labelMet ξ (A.kD · ω) (V.1.levels (scE d (cst A ω)⁻¹ p)) (smulMet (cst A ω)⁻¹ p.2.2) 0 b)
  rw [labelMet_smulMet (κ' := (A.kE · ω)) (c' := (cst A (A.shift^[b] ω))⁻¹)
    (cst_shift hA hC₁ (hO _ ω.2) (hO _ (h.iterate b ω.2)))]
  have hlev : ∀ l, Continuous (labelEta ((pullV V).1.levels p) 0 b l) := fun l =>
    (((pullV V).1.continuous_H (Nat.cast_nonneg (b + l)) p).comp (continuous_const.add (continuous_const_smul _))).sub continuous_const
  exact hst L _ (le_max_right _ _) _ (Nat.le_ceil _) _ _ _ hlev (affMet_isLocallyRegular hp.1 _ _ _) (affMet_isLocallyRegular hp.2 _ _ _)
    _ (inv_cst_mem hC₁ (hO _ (h.iterate b ω.2))) hcert

theorem bounds_normalize (hA : IsScaleFamily K ξ A) {C₁ : ℝ} (hC₁ : 0 < C₁)
    (hO : ∀ ω ∈ O', A.Cstar ω ∈ Icc (ENNReal.ofReal C₁⁻¹) (ENNReal.ofReal C₁)) :
    ∃ Cs : ℝ, 0 < Cs ∧ ∀ K' : ℝ, 1 ≤ K' → ∃ C : ℝ, 0 < C ∧ ∀ (ω : O') (V : (A.normalize O' h).Field K ω) (b J : ℕ), 1 ≤ J →
    (A.normalize O' h).law ω {p | ¬ ∀ l : ℕ, J ≤ l → FieldReg ξ (Cs * √K') (labelEta (V.1.levels p) 0 b) l ∧
      ∀ x ∈ cbox (0 : Space d) 16, ∀ y, y ∉ obox x ((2 : ℝ) ^ (2 - (l : ℝ))) →
        ENNReal.ofReal (C⁻¹ * uFun ξ (charge K ξ) (labelEta (V.1.levels p) 0 b) l x) ≤
            labelMet ξ ((A.normalize O' h).kD · ω) (V.1.levels p) p.2.1 0 b (x, y) ∧
          ENNReal.ofReal (C⁻¹ * uFun ξ (charge K ξ) (labelEta (V.1.levels p) 0 b) l x) ≤
            labelMet ξ ((A.normalize O' h).kE · ω) (V.1.levels p) p.2.2 0 b (x, y)} ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-(K' * J))) := by
  obtain ⟨Cs, hCs, hb⟩ := hA.bounds
  refine ⟨Cs, hCs, fun K' hK' => ?_⟩
  obtain ⟨C, hC, hb⟩ := hb K' hK'
  have ha : 1 ≤ max C₁ 1 := le_max_right _ _
  have ha0 : 0 < max C₁ 1 := one_pos.trans_le ha
  refine ⟨C * max C₁ 1, mul_pos hC ha0, fun ω V b J hJ => ?_⟩
  refine ((scE d (cst A ω)⁻¹).map_apply (μ := A.law ω) _).trans_le ?_
  refine (le_trans (measure_mono ?_) (hb ω (pullV V) b J hJ)).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC.le ha) (Real.rpow_nonneg (by norm_num) _)))
  intro p hnot hall
  refine hnot fun l hl => ?_
  obtain ⟨h1, h2⟩ := hall l hl
  refine ⟨h1, fun x hx y hy => ?_⟩
  obtain ⟨h3, h4⟩ := h2 x hx y hy
  have hu : 0 ≤ C⁻¹ * uFun ξ (charge K ξ) (labelEta ((pullV V).1.levels p) 0 b) l x :=
    mul_nonneg (inv_nonneg.2 hC.le) (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.exp_pos _).le)
  have he : (C * max C₁ 1)⁻¹ * uFun ξ (charge K ξ) (labelEta ((pullV V).1.levels p) 0 b) l x =
      (max C₁ 1)⁻¹ * (C⁻¹ * uFun ξ (charge K ξ) (labelEta ((pullV V).1.levels p) 0 b) l x) := by rw [mul_inv]; ring
  constructor
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_) h3
    refine he.le.trans (mul_le_of_le_one_left hu (inv_le_one_of_one_le₀ ha))
  · show _ ≤ labelMet ξ (A.kD · ω) (V.1.levels (scE d (cst A ω)⁻¹ p)) (smulMet (cst A ω)⁻¹ p.2.2) 0 b (x, y)
    rw [labelMet_smulMet (κ' := (A.kE · ω)) (c' := (cst A (A.shift^[b] ω))⁻¹)
      (cst_shift hA hC₁ (hO _ ω.2) (hO _ (h.iterate b ω.2))), smulMet_apply]
    refine (ENNReal.ofReal_le_ofReal he.le).trans ?_
    rw [ENNReal.ofReal_mul (inv_nonneg.2 ha0.le)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (inv_cst_mem hC₁ (hO _ (h.iterate b ω.2))).1) h4

/-- The normalized data are a scale family. -/
theorem isScaleFamily_normalize (hd : 3 ≤ d) (hξ : 0 < ξ) (hA : IsScaleFamily K ξ A) {C₁ : ℝ} (hC₁ : 0 < C₁)
    (hO : ∀ ω ∈ O', A.Cstar ω ∈ Icc (ENNReal.ofReal C₁⁻¹) (ENNReal.ofReal C₁)) : IsScaleFamily K ξ (A.normalize O' h) where
  noise ω := by
    refine isWhiteNoise_comp (hA.noise ω) (φ := (scE d (cst A ω)⁻¹).symm) ⟨MeasurableEquiv.measurable _, ?_⟩
    rw [normalize_law, MeasurableEquiv.map_symm_map]
  regular ω := by
    rw [normalize_law, (scE d (cst A ω)⁻¹).measurableEmbedding.ae_map_iff]
    exact (hA.regular ω).mono fun p hp => ⟨hp.1, isLocallyRegular_smulMet hp.2 _⟩
  cocycle k hk := by
    obtain ⟨h0, h1, h2⟩ := hA.cocycle A.kD (Or.inl rfl)
    have hk' : k = fun (j : ℕ) (ω : O') => A.kD j (ω : O) := by rcases hk with rfl | rfl <;> rfl
    subst hk'
    refine ⟨fun ω => h0 ω, fun i j ω => ?_, fun δ hδ => ?_⟩
    · show _ = A.kD i ω * A.kD j (((A.normalize O' h).shift^[i] ω : O') : O)
      rw [coe_iterate]; exact h1 i j ω
    · obtain ⟨C, hC, hb⟩ := h2 δ hδ
      exact ⟨C, hC, fun j ω => hb j ω⟩
  cameronMartin := cameronMartin_normalize hA
  scaling := scaling_normalize hA hC₁ hO
  local_indep := local_indep_normalize hA
  certified := certified_normalize hd hξ hA hC₁ hO
  bounds := bounds_normalize hA hC₁ hO

end NonposCharge.Proofs.Nor
