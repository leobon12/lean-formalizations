import NonposCharge.Proofs.S14SysB

/-!
# (S1)-(S4) for the strong metric, without a sign condition
The proofs are those of `NonposCharge` (`S14Str`, `S14SysB`), which do not use the sign of the charge.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric PositiveQMetric.S01 HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLQGMetric.DGZ
open HigherDimLFPP.Perc
open NonposCharge
open NonposCharge.Proofs
open scoped NNReal ENNReal RealInnerProductSpace

namespace AllChargeCovariance.Cer

section
variable {d : ℕ} [NeZero d]

/-- **Lemma 14.2** (`lem:axstructure`). -/
theorem axioms_structure (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ)
    {Z : Distribution d → LSCMetric (Space d)} (hZ : IsStrongExpMetric ξ (charge K ξ) Z)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) :
    (∀ (v : TestNoise d) (F : Ω → Distribution d),
      IsFineVersion P (fun u ω => shiftNoise v.toL2 (fun u' => S.W u' ω) u) K ⟨1, zero_lt_one⟩ F →
        ∀ᵐ ω ∂P, (Z (F ω)).toExtMetric = weylMet (S.barMet Z ω) fun x => Real.exp (ξ * v.T K x)) ∧
    (∀ (z : Space d) (j : ℕ) (F : Ω → Distribution d),
      IsFineVersion P (fun v ω => S.W (noiseSim (j : ℝ) z (LinearIsometryEquiv.refl ℝ (Space d)) v) ω) K ⟨1, zero_lt_one⟩ F →
        ∀ᵐ ω ∂P, zoomMet ξ (twoPow (chi K ξ * j)) (fun x => S.H 0 j x ω) z j (S.barMet Z ω) = (Z (F ω)).toExtMetric) ∧
    ∀ R : ℝ, IsKernelRadius K R → ∀ U : Set (Space d), IsOpen U → Bornology.IsBounded U → ∀ (j : ℕ) (F : Polycube d),
      (F : Set (Space d)) ⊆ U → ∃ G : Ω → LSCOn F.1,
        Measurable[noiseBlockSigma P S.W (noiseBox U (R * (2 : ℝ) ^ (-(j : ℝ))) 0 ((2 : ℝ) ^ (-(j : ℝ))))] G ∧
          ∀ᵐ ω ∂P, (weylMet (S.barMet Z ω) fun x => Real.exp (-ξ * S.H 0 j x ω)).fam F = G ω := by
  have := S.isProbabilityMeasure
  refine ⟨fun v F hF => ?_, fun z j F hF => ?_, fun R hR U hU _ j F hFU => ?_⟩
  · filter_upwards [fine_shift_ae_eq S v hF, ae_weylMet hd hξ hZ S] with ω h1 h2
    rw [h1, h2]; rfl
  · have hj : ((j : ℝ).toNNReal : ℝ) = j := Real.coe_toNNReal _ (Nat.cast_nonneg j)
    have hr : (0 : ℝ) < (2 : ℝ) ^ (-(j : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    have hη := isLGFPlusCont_fineBelow hd S (j : ℝ).toNNReal
    have h0 : ∀ g : Distribution d, addConst g 0 = g := fun g => by
      have : ContinuousMap.const (Space d) (0 : ℝ) = 0 := rfl
      rw [addConst, addFun, this, ofCont_zero, add_zero]
    have hη' := hη.affine hr z 0
    simp only [h0] at hη'
    have hW := ae_weylMet_sharp hd hξ hZ S (j : ℝ).toNNReal
    rw [hj] at hW
    filter_upwards [hW, (noise_scaling hd S j z (LinearIsometryEquiv.refl ℝ (Space d))).2.2.2 (Nat.cast_nonneg j) F hF,
      hZ.covariance P _ hη _ hr z, hZ.addConst P _ hη'] with ω h1 h2 h3 h4
    have hFω : F ω = affineComp ((2 : ℝ) ^ (-(j : ℝ))) z (fineBelow (S.Hfine ω) (S.sharp (j : ℝ).toNNReal ω)) := by
      ext φ
      rw [h2 φ]; rfl
    refine ExtMetric.ext fun ⟨x, y⟩ => ?_
    rw [zoomMet, h1, affMet_apply]
    change ENNReal.ofReal _ * Z _ (z + (2 : ℝ) ^ (-(j : ℝ)) • x, z + (2 : ℝ) ^ (-(j : ℝ)) • y) = Z (F ω) (x, y)
    rw [add_comm z, add_comm z, h3, h4, hFω, ← mul_assoc, ← ENNReal.ofReal_mul
      (le_of_lt (Subtype.prop (twoPow (j : ℝ) * (twoPow (chi K ξ * j))⁻¹ : PosReal)))]
    have hc : ((twoPow (j : ℝ) * (twoPow (chi K ξ * j))⁻¹ : PosReal) : ℝ) *
        Real.exp (ξ * (charge K ξ * Real.log ((2 : ℝ) ^ (-(j : ℝ))))) = 1 := by
      change (2 : ℝ) ^ (j : ℝ) * ((2 : ℝ) ^ (chi K ξ * j))⁻¹ * _ = 1
      rw [Real.log_rpow (by norm_num), ← Real.rpow_neg (by norm_num), Real.rpow_def_of_pos (by norm_num),
        Real.rpow_def_of_pos (by norm_num), ← Real.exp_add, ← Real.exp_add, Real.exp_eq_one_iff, chi]
      ring
    rw [hc, ENNReal.ofReal_one, one_mul]
  · obtain ⟨G, hG, hGe⟩ := exists_local_fam hd hZ S hR hU (j : ℝ≥0) F hFU
    have hW := ae_weylMet_sharp hd hξ hZ S (j : ℝ≥0)
    rw [NNReal.coe_natCast] at hG hW
    refine ⟨G, hG, ?_⟩
    filter_upwards [hW, hGe] with ω h1 h2
    rw [h1, h2]

end

section
open NonposCharge.Proofs.Sys14 S10Loc S10Lim S10Can S10Scl S10Lcl

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {X D : Distribution d → LSCMetric (Space d)}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {S : Setup K P} {B B' : Noise d → ExtMetric (Space d)}

/-- `B(w + v) = e^{ξTv} · B(w)`. -/
theorem bar_shift (hd : 3 ≤ d) (hξ : 0 < ξ) (hX : IsStrongExpMetric ξ (charge K ξ) X) (hB : IsBar S X B) (v : TestNoise d) :
    ∀ᵐ w ∂noiseLaw S, B (shiftNoise v.toL2 w) = weylMet (B w) fun x => Real.exp (ξ * v.T K x) := by
  have hac : (noiseLaw S).map (shiftNoise v.toL2) ≪ noiseLaw S := by
    rw [noiseLaw_shift]; exact withDensity_absolutelyContinuous _ _
  have hm := (Sys14.measurable_shiftNoise (d := d) v.toL2).aemeasurable (μ := noiseLaw S)
  have hF : IsFineVersion (noiseLaw S) (fun u w => shiftNoise v.toL2 (fun u' => (setup₀ S).W u' w) u) K ⟨1, zero_lt_one⟩
      fun w => (setup₀ S).Hfine (shiftNoise v.toL2 w) := by
    refine ⟨(setup₀ S).fine.measurable.comp (Sys14.measurable_shiftNoise _), fun φ => ?_⟩
    have h := (setup₀ S).fine.ae_pairing φ
    rw [setup₀_W] at h ⊢
    exact ae_of_ae_map hm (hac.ae_le h)
  filter_upwards [(axioms_structure hd K hξ hX (setup₀ S)).1 v _ hF, hB.ae_eq, ae_of_ae_map hm (hac.ae_le hB.ae_eq)] with w h1 h2 h3
  rw [h3, h2, ← h1]; rfl

theorem ax_cameronMartin (hd : 3 ≤ d) (hξ : 0 < ξ) (hX : IsStrongExpMetric ξ (charge K ξ) X) (hD : IsStrongExpMetric ξ (charge K ξ) D)
    (hB : IsBar S X B) (hB' : IsBar S D B') (v : TestNoise d) :
    ((noiseLaw S).map (trp B B')).map (fun p => (shiftNoise v.toL2 p.1, weylMet p.2.1 fun x => Real.exp (ξ * v.T K x),
      weylMet p.2.2 fun x => Real.exp (ξ * v.T K x))) = ((noiseLaw S).map (trp B B')).withDensity fun p => cmDensity v.toL2 p.1 := by
  have hT := measurable_trp hB hB'
  have hreg := ax_regular hB hB'
  have hM : AEMeasurable (fun p : Triple d => ((shiftNoise v.toL2 p.1, weylMet p.2.1 fun x => Real.exp (ξ * v.T K x),
      weylMet p.2.2 fun x => Real.exp (ξ * v.T K x)) : Triple d)) ((noiseLaw S).map (trp B B')) :=
    ((Sys14.measurable_shiftNoise _).comp measurable_fst).aemeasurable.prodMk
      ((Win.aemeasurable_tilt hξ.le (g := fun _ => shiftC v K) aemeasurable_const (measurable_fst.comp measurable_snd).aemeasurable (hreg.mono fun p hp => hp.1)).prodMk
        (Win.aemeasurable_tilt hξ.le (g := fun _ => shiftC v K) aemeasurable_const (measurable_snd.comp measurable_snd).aemeasurable (hreg.mono fun p hp => hp.2)))
  rw [AEMeasurable.map_map_of_aemeasurable hM hT.aemeasurable]
  have h1 : (fun p : Triple d => ((shiftNoise v.toL2 p.1, weylMet p.2.1 fun x => Real.exp (ξ * v.T K x),
      weylMet p.2.2 fun x => Real.exp (ξ * v.T K x)) : Triple d)) ∘ trp B B' =ᵐ[noiseLaw S] trp B B' ∘ shiftNoise v.toL2 := by
    filter_upwards [bar_shift hd hξ hX hB v, bar_shift hd hξ hD hB' v] with w h1 h2
    exact Prod.ext rfl (Prod.ext h1.symm h2.symm)
  rw [Measure.map_congr h1, ← Measure.map_map hT (Sys14.measurable_shiftNoise _), noiseLaw_shift]
  have hc : Measurable fun p : Triple d => cmDensity v.toL2 p.1 := (Sys14.measurable_cmDensity _).comp measurable_fst
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hT hs, withDensity_apply _ (hT hs), withDensity_apply _ hs, setLIntegral_map hs hc hT]
  rfl

/-- `B(W^{z,j}) = B^{z,j}`. -/
theorem bar_zoom (hd : 3 ≤ d) (hξ : 0 < ξ) (hX : IsStrongExpMetric ξ (charge K ξ) X) (hB : IsBar S X B) (z : Space d) (j : ℕ) :
    ∀ᵐ w ∂noiseLaw S, zoomMet ξ (twoPow (chi K ξ * j)) (lev S w j) z j (B w) = B (noiseR (simN z j) w) := by
  have hm := (measurable_noiseR (d := d) (simN z j)).aemeasurable (μ := noiseLaw S)
  have hF : IsFineVersion (noiseLaw S) (fun v w => (setup₀ S).W (noiseSim (j : ℝ) z (LinearIsometryEquiv.refl ℝ (Space d)) v) w) K ⟨1, zero_lt_one⟩
      fun w => (setup₀ S).Hfine (noiseR (simN z j) w) := by
    refine ⟨(setup₀ S).fine.measurable.comp (measurable_noiseR _), fun φ => ?_⟩
    have h := (setup₀ S).fine.ae_pairing φ
    rw [setup₀_W] at h ⊢
    exact ae_of_ae_map hm (by rw [noiseLaw_sim]; exact h)
  filter_upwards [(axioms_structure hd K hξ hX (setup₀ S)).2.1 z j _ hF, hB.ae_eq, ae_of_ae_map hm (by rw [noiseLaw_sim]; exact hB.ae_eq)] with w h1 h2 h3
  rw [h3, h2]; exact h1

/-- The scaled triple has the law of the triple. -/
theorem ax_zoom (hd : 3 ≤ d) (hξ : 0 < ξ) (hX : IsStrongExpMetric ξ (charge K ξ) X) (hD : IsStrongExpMetric ξ (charge K ξ) D)
    (hB : IsBar S X B) (hB' : IsBar S D B') {z : Space d} (hz : IsDyadic z) (j : ℕ) :
    AEMeasurable (zoomT S ξ (twoPow (chi K ξ * j)) (twoPow (chi K ξ * j)) z j) ((noiseLaw S).map (trp B B')) ∧
    ((noiseLaw S).map (trp B B')).map (zoomT S ξ (twoPow (chi K ξ * j)) (twoPow (chi K ξ * j)) z j) = (noiseLaw S).map (trp B B') := by
  have hT := measurable_trp hB hB'
  have hr := ax_regular hB hB'
  have hM : AEMeasurable (zoomT S ξ (twoPow (chi K ξ * j)) (twoPow (chi K ξ * j)) z j) ((noiseLaw S).map (trp B B')) :=
    ((measurable_noiseR _).comp measurable_fst).aemeasurable.prodMk
      ((aemeasurable_zoom S hξ _ hz j (measurable_fst.comp measurable_snd).aemeasurable (hr.mono fun p hp => hp.1)).prodMk
        (aemeasurable_zoom S hξ _ hz j (measurable_snd.comp measurable_snd).aemeasurable (hr.mono fun p hp => hp.2)))
  refine ⟨hM, ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable hM hT.aemeasurable]
  have h1 : zoomT S ξ (twoPow (chi K ξ * j)) (twoPow (chi K ξ * j)) z j ∘ trp B B' =ᵐ[noiseLaw S] trp B B' ∘ noiseR (simN z j) := by
    filter_upwards [bar_zoom hd hξ hX hB z j, bar_zoom hd hξ hD hB' z j] with w h1 h2
    exact Prod.ext rfl (Prod.ext h1 h2)
  rw [Measure.map_congr h1, ← Measure.map_map hT (measurable_noiseR _), noiseLaw_sim]

theorem ax_scaling (hd : 3 ≤ d) (hξ : 0 < ξ) (hX : IsStrongExpMetric ξ (charge K ξ) X) (hD : IsStrongExpMetric ξ (charge K ξ) D)
    (hB : IsBar S X B) (hB' : IsBar S D B') (V : Setup K ((noiseLaw S).map (trp B B'))) (hV : V.W = fun v p => p.1 v) (j : ℕ) (z : Space d) (hz : IsDyadic z) :
    let Y : Triple d → LowNoise d × ExtMetric (Space d) × ExtMetric (Space d) := fun p =>
      (zoomNoise z j p.1, zoomMet ξ (twoPow (chi K ξ * j)) (fun x => V.H 0 j x p) z j p.2.1, zoomMet ξ (twoPow (chi K ξ * j)) (fun x => V.H 0 j x p) z j p.2.2)
    IndepFun Y (fullNoiseRestriction V.W (Ioi ((2 : ℝ) ^ (-(j : ℝ))) ×ˢ univ)) ((noiseLaw S).map (trp B B')) ∧
      ((noiseLaw S).map (trp B B')).map Y = ((noiseLaw S).map (trp B B')).map fun p => (lowNoise p.1, p.2) := by
  intro Y
  obtain ⟨hT, hTe⟩ := ax_zoom hd hξ hX hD hB hB' hz j
  have hlow : Measurable fun p : Triple d => (lowNoise p.1, p.2) := Nor.measurable_low
  have hhigh : Measurable fun (p : Triple d) (v : supportedNoiseVectors (highS d)) => p.1 v :=
    measurable_pi_iff.2 fun v => (measurable_pi_apply (v : WhiteNoiseIndex d)).comp measurable_fst
  have hXT : (fun p : Triple d => (lowNoise p.1, p.2)) ∘ zoomT S ξ (twoPow (chi K ξ * j)) (twoPow (chi K ξ * j)) z j =ᵐ[(noiseLaw S).map (trp B B')] Y := by
    filter_upwards [ax_lev hB hB' V hV] with p hp
    have h1 : (fun x => V.H 0 j x p) = (lev S p.1 j : Space d → ℝ) := congrFun hp j
    simp only [Y, h1]
    rfl
  constructor
  · have h1 := ax_indep hB hB'
    rw [indepFun_iff_measure_inter_preimage_eq_mul] at h1
    have h2 : IndepFun ((fun p : Triple d => (lowNoise p.1, p.2)) ∘ zoomT S ξ (twoPow (chi K ξ * j)) (twoPow (chi K ξ * j)) z j)
        ((fun (p : Triple d) (v : supportedNoiseVectors (highS d)) => p.1 v) ∘ zoomT S ξ (twoPow (chi K ξ * j)) (twoPow (chi K ξ * j)) z j) ((noiseLaw S).map (trp B B')) := by
      rw [indepFun_iff_measure_inter_preimage_eq_mul]
      intro s t hs ht
      have h3 := h1 s t hs ht
      rwa [← hTe, Measure.map_apply_of_aemeasurable hT ((hlow hs).inter (hhigh ht)), Measure.map_apply_of_aemeasurable hT (hlow hs),
        Measure.map_apply_of_aemeasurable hT (hhigh ht)] at h3
    have h3 := h2.comp (φ := id) (ψ := fun (w : supportedNoiseVectors (highS d) → ℝ) (v : supportedNoiseVectors (d := d) (Ioi ((2 : ℝ) ^ (-(j : ℝ))) ×ˢ univ)) =>
      w ⟨_, symm_mem_high z j v.2⟩) measurable_id (measurable_pi_iff.2 fun v => measurable_pi_apply _)
    refine h3.congr hXT (Eventually.of_forall fun p => funext fun v => ?_)
    change p.1 (noiseSim (j : ℝ) z (LinearIsometryEquiv.refl ℝ (Space d)) ((noiseSim (j : ℝ) z (LinearIsometryEquiv.refl ℝ (Space d))).symm v)) = V.W v p
    rw [LinearIsometryEquiv.apply_symm_apply, hV]
  · rw [← Measure.map_congr hXT]
    conv_rhs => rw [← hTe]
    rw [AEMeasurable.map_map_of_aemeasurable hlow.aemeasurable hT]

theorem ax_local (hd : 3 ≤ d) (hξ : 0 < ξ) (hX : IsStrongExpMetric ξ (charge K ξ) X) (hD : IsStrongExpMetric ξ (charge K ξ) D)
    (hB : IsBar S X B) (hB' : IsBar S D B') (V : Setup K ((noiseLaw S).map (trp B B'))) (hV : V.W = fun v p => p.1 v)
    (R : ℝ) (hR : IsKernelRadius K R) (m : ℕ) (U : Fin m → Set (Space d)) (j : Fin m → ℕ) (hU : ∀ i, IsOpen (U i) ∧ Bornology.IsBounded (U i))
    (hdis : Pairwise (fun i i' => Disjoint (noiseBox (U i) (R * (2 : ℝ) ^ (-(j i : ℝ))) 0 ((2 : ℝ) ^ (-(j i : ℝ))))
      (noiseBox (U i') (R * (2 : ℝ) ^ (-(j i' : ℝ))) 0 ((2 : ℝ) ^ (-(j i' : ℝ)))))) :
    iIndep (fun o : Option (Fin m) => o.elim
      (noiseBlockSigma ((noiseLaw S).map (trp B B')) V.W ((Ioi (0 : ℝ) ×ˢ univ) \
        ⋃ i, noiseBox (U i) (R * (2 : ℝ) ^ (-(j i : ℝ))) 0 ((2 : ℝ) ^ (-(j i : ℝ)))))
      fun i => noiseBlockSigma ((noiseLaw S).map (trp B B')) V.W (noiseBox (U i) (R * (2 : ℝ) ^ (-(j i : ℝ))) 0 ((2 : ℝ) ^ (-(j i : ℝ)))) ⊔
        ⨆ (F : Polycube d) (_ : (F : Set (Space d)) ⊆ U i),
          MeasurableSpace.comap (fun p => (weylMet p.2.1 fun x => Real.exp (-ξ * V.H 0 (j i) x p)).fam F) inferInstance ⊔
          MeasurableSpace.comap (fun p => (weylMet p.2.2 fun x => Real.exp (-ξ * V.H 0 (j i) x p)).fam F) inferInstance)
      ((noiseLaw S).map (trp B B')) := by
  set S₀ := setup₀ S with hS₀
  have hW : S₀.W = fun v w => w v := setup₀_W S
  set E₀ : Set (ℝ × Space d) := (Ioi (0 : ℝ) ×ˢ univ) \ ⋃ i, noiseBox (U i) (R * (2 : ℝ) ^ (-(j i : ℝ))) 0 ((2 : ℝ) ^ (-(j i : ℝ))) with hE₀
  let E : Option (Fin m) → Set (ℝ × Space d) := fun o => o.elim E₀ fun i => noiseBox (U i) (R * (2 : ℝ) ^ (-(j i : ℝ))) 0 ((2 : ℝ) ^ (-(j i : ℝ)))
  have hE : Pairwise fun o o' => Disjoint (E o) (E o') := by
    have h1 : ∀ i, Disjoint E₀ (E (some i)) := fun i => disjoint_left.2 fun x hx hx' => hx.2 (mem_iUnion.2 ⟨i, hx'⟩)
    rintro (_ | i) (_ | i') h
    · exact absurd rfl h
    · exact h1 i'
    · exact (h1 i).symm
    · exact hdis fun h' => h (congrArg some h')
  have hT := measurable_trp hB hB'
  have hreg := ax_regular hB hB'
  have hsh : ∀ i, Measurable fun p => -V.sharp (j i : ℝ≥0) p := fun i => ContinuousMap.measurable_iff_eval.2 fun x =>
    ((ContinuousMap.measurable_iff_eval.1 (V.measurable_sharp _)) x).neg
  have hnoise : ∀ o, noiseBlockSigma ((noiseLaw S).map (trp B B')) V.W (E o) ≤ pushSigma (noiseBlockSigma (noiseLaw S) S₀.W (E o)) (noiseLaw S) (trp B B') := fun o =>
    noise_le_pushSigma _ hT.aemeasurable fun v => by
      have h1 : (fun w => V.W v (trp B B' w)) = fun w => fullNoiseRestriction S₀.W (E o) w v := by rw [hV, hW]; rfl
      rw [h1]
      exact ((measurable_pi_apply v).comp (comap_measurable (fullNoiseRestriction S₀.W (E o)))).mono
        (HigherDimLQGMetric.le_wnsComplete (Measurable.comap_le (measurable_pi_iff.2 fun v => S₀.whiteNoise.measurable _))) le_rfl
  have hmet : ∀ (Z : Distribution d → LSCMetric (Space d)) (_ : IsStrongExpMetric ξ (charge K ξ) Z) (C : Noise d → ExtMetric (Space d)) (_ : IsBar S Z C)
      (π : Triple d → ExtMetric (Space d)) (_ : Measurable π) (_ : ∀ w, π (trp B B' w) = C w) (_ : ∀ᵐ p ∂(noiseLaw S).map (trp B B'), IsLocallyRegular (π p))
      (i : Fin m) (F : Polycube d) (_ : (F : Set (Space d)) ⊆ U i),
      MeasurableSpace.comap (fun p => (weylMet (π p) fun x => Real.exp (-ξ * V.H 0 (j i) x p)).fam F) inferInstance ≤
        pushSigma (noiseBlockSigma (noiseLaw S) S₀.W (E (some i))) (noiseLaw S) (trp B B') := by
    intro Z hZ C hC π hπ hπC hπr i F hF
    obtain ⟨G, hG, hGe⟩ := (axioms_structure hd K hξ hZ S₀).2.2 R hR (U i) (hU i).1 (hU i).2 (j i) F hF
    have hexp : ∀ p, (fun x => Real.exp (ξ * (-V.sharp (j i : ℝ≥0) p) x)) = fun x => Real.exp (-ξ * V.H 0 (j i) x p) := fun p =>
      funext fun x => congrArg Real.exp (by change ξ * -V.H 0 (j i) x p = _; ring)
    have h := (measurable_pi_apply F).comp_aemeasurable (measurable_fam.comp_aemeasurable
      (Win.aemeasurable_tilt hξ.le (hsh i).aemeasurable hπ.aemeasurable hπr))
    refine comap_le_pushSigma _ (h.congr (Eventually.of_forall fun p => congrArg (fun w => (weylMet (π p) w).fam F) (hexp p))) hG ?_
    filter_upwards [hGe, hC.ae_eq, ae_of_ae_map hT.aemeasurable (ax_lev hB hB' V hV)] with w h1 h2 h3
    have h4 : (fun x => Real.exp (-ξ * V.H 0 (j i) x (trp B B' w))) = fun x => Real.exp (-ξ * S₀.H 0 (j i) x w) :=
      funext fun x => congrArg (fun a => Real.exp (-ξ * a)) (congrFun (congrFun h3 (j i)) x)
    rw [← h1, hπC, h2, h4]
  refine iIndep_transfer hT.aemeasurable (iIndep_noiseBlockSigma S₀.whiteNoise E hE) fun o => ?_
  rcases o with _ | i
  · exact hnoise none
  · refine sup_le (hnoise (some i)) (iSup₂_le fun F hF => sup_le ?_ ?_)
    · exact hmet X hX B hB _ (measurable_fst.comp measurable_snd) (fun _ => rfl) (hreg.mono fun p hp => hp.1) i F hF
    · exact hmet D hD B' hB' _ (measurable_snd.comp measurable_snd) (fun _ => rfl) (hreg.mono fun p hp => hp.2) i F hF

end

end AllChargeCovariance.Cer
