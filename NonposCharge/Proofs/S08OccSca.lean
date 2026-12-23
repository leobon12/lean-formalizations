import NonposCharge.Proofs.S08OccCut
import NonposCharge.Proofs.S11FinC
import NonposCharge.Proofs.S02IndScale
import NonposCharge.Proofs.S04EdgSim

/-!
# Proposition 8.2 (`prop:occupation`), part 7: change of scale

`annGood_scale`: a good annulus in unit scale gives a good annulus of size `r W` at `z`. `exists_scaled`: a setup for the scaled noise. `noise_sim_le`: the scaled noise in `E` is noise in the
scaled set.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP (IsPcwC1Path)
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal Pointwise

namespace NonposCharge.Proofs.Occ

variable {d : ℕ}

/-- `v ↦ z + r v` -/
def aff (z : Space d) (r : ℝ) (v : Space d) : Space d := z + r • v

theorem continuous_aff (z : Space d) (r : ℝ) : Continuous (aff z r) := by unfold aff; fun_prop

theorem aff_inj (z : Space d) {r : ℝ} (hr : 0 < r) : Function.Injective (aff z r) := fun _ _ h =>
  smul_right_injective _ hr.ne' (add_left_cancel h)

theorem aff_surj (z : Space d) {r : ℝ} (hr : 0 < r) (x : Space d) : aff z r (r⁻¹ • (x - z)) = x := by
  rw [aff, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]

theorem measurableEmbedding_aff (z : Space d) {r : ℝ} (hr : 0 < r) : MeasurableEmbedding (aff z r) :=
  (continuous_aff z r).measurableEmbedding (aff_inj z hr)

theorem supD_aff (z : Space d) {r : ℝ} (hr : 0 < r) (v : Space d) : supD z (aff z r v) = r * supD 0 v := by
  have : supD z (aff z r v) = supD 0 (r • v) := by simp [supD, aff]
  rw [this, supD_smul, abs_of_pos hr]

theorem hausdorff_aff (z : Space d) {r : ℝ} (hr : 0 < r) (s : Set (Space d)) :
    (Measure.hausdorffMeasure 1 : Measure (Space d)) (aff z r '' s) = ENNReal.ofReal r * (Measure.hausdorffMeasure 1 : Measure (Space d)) s := by
  have h1 : aff z r '' s = z +ᵥ r • s := by
    ext x; simp [aff, mem_vadd_set, mem_smul_set]
  rw [h1, show z +ᵥ r • s = (z +ᵥ ·) '' (r • s) from rfl, (isometry_vadd (Space d) z).hausdorffMeasure_image (Or.inl zero_le_one), Measure.hausdorffMeasure_smul₀ zero_le_one hr.ne', NNReal.rpow_one, ENNReal.smul_def, smul_eq_mul]
  congr 1
  rw [ENNReal.ofReal]
  congr 1
  ext
  rw [coe_nnnorm, Real.norm_of_nonneg hr.le, Real.coe_toNNReal _ hr.le]

theorem eLen_aff {ξ : ℝ} (hξ : 0 < ξ) {f F : Space d → ℝ} (z : Space d) {r M : ℝ} (hr : 0 < r) {A : Set (Space d)} (hA : MeasurableSet A)
    (h : ∀ v ∈ A, F (aff z r v) ≤ f v + M) : eLen ξ F (aff z r '' A) ≤ ENNReal.ofReal (r * Real.exp (ξ * M)) * eLen ξ f A := by
  have he := measurableEmbedding_aff z hr
  set μ : Measure (Space d) := Measure.hausdorffMeasure 1 with hμ
  have h1 : μ = ENNReal.ofReal r • μ.map (aff z r) := by
    ext s hs
    rw [Measure.smul_apply, he.map_apply, smul_eq_mul, ← hausdorff_aff z hr, image_preimage_eq _ fun x => ⟨_, aff_surj z hr x⟩]
  rw [eLen, eLen, graphLen, graphLen, ← hμ]
  conv_lhs => rw [h1]
  rw [Measure.restrict_smul, lintegral_smul_measure, he.restrict_map, he.lintegral_map, preimage_image_eq _ (aff_inj z hr), smul_eq_mul, ENNReal.ofReal_mul hr.le, mul_assoc,
    ← lintegral_const_mul' (ENNReal.ofReal (Real.exp (ξ * M))) _ ENNReal.ofReal_ne_top]
  refine mul_le_mul_right (setLIntegral_mono' hA fun v hv => ?_) _
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, dens_zero, dens_zero, ← Real.exp_add]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith [h v hv]))

theorem segU_aff (z : Space d) (r : ℝ) {A : Set (Space d)} (hA : SegU A) : SegU (aff z r '' A) := by
  classical
  obtain ⟨F, rfl⟩ := hA
  rw [image_iUnion₂]
  refine SegU.biUnion F fun e _ => ?_
  have h2 : aff z r '' segment ℝ e.1 e.2 = segment ℝ (aff z r e.1) (aff z r e.2) := by
    have h3 : aff z r = ⇑((r • (LinearMap.id : Space d →ₗ[ℝ] Space d)).toAffineMap + AffineMap.const ℝ (Space d) z) := by
      funext v; simp [aff, add_comm]
    rw [h3]
    exact image_segment ℝ _ _ _
  rw [h2]
  exact segU_segment _ _

/-- The length of a rescaled path. -/
theorem wl_resc_le {ξ : ℝ} (hξ : 0 < ξ) {f F : Space d → ℝ} (z : Space d) {r M : ℝ} (hr : 0 < r) {Q : ℝ → Space d}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, f (r⁻¹ • (Q s - z)) ≤ F (Q s) + M) :
    weightedLength ξ f (fun s => r⁻¹ • (Q s - z)) ≤ ENNReal.ofReal (r⁻¹ * Real.exp (ξ * M)) * weightedLength ξ F Q := by
  rw [weightedLength_eq_lenDensity, weightedLength_eq_lenDensity, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Icc fun s hs => ?_
  have hder : deriv (fun s => r⁻¹ • (Q s - z)) s = r⁻¹ • deriv Q s := by
    have h1 : (fun s => r⁻¹ • (Q s - z)) = r⁻¹ • fun s => Q s - z := rfl
    rw [h1, deriv_const_smul_field, deriv_sub_const]
  rw [lenDensity, lenDensity, hder, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : Real.exp (ξ * f (r⁻¹ • (Q s - z))) ≤ Real.exp (ξ * M) * Real.exp (ξ * F (Q s)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith [h s hs])
  calc _ ≤ (Real.exp (ξ * M) * Real.exp (ξ * F (Q s))) * (r⁻¹ * ‖deriv Q s‖) := by gcongr
    _ = _ := by ring

/-- **Good annuli in unit scale and in small scale.** -/
theorem annGood_scale {ξ : ℝ} (hξ : 0 < ξ) {f F : Space d → ℝ} (z : Space d) {r W ρ Λ c : ℝ} (hr : 0 < r) (hW : 0 < W) (h : AnnGood ξ f 0 W ρ)
    (hF : ∀ v, W < supD 0 v → supD 0 v < 4 * W → |F (aff z r v) - f v - c| ≤ Λ) : AnnGood ξ F z (r * W) (Real.exp (2 * ξ * Λ) * ρ) := by
  obtain ⟨G₀, hc, hs, hsub, hG⟩ := h
  have hann : ∀ A ⊆ ann 0 W, aff z r '' A ⊆ ann z (r * W) := by
    rintro A hA _ ⟨v, hv, rfl⟩
    have := hA hv
    rw [ann, mem_ofPred_eq, supD_aff z hr]
    exact ⟨mul_lt_mul_of_pos_left this.1 hr, by nlinarith [this.2]⟩
  have hup : ∀ A ⊆ ann (0 : Space d) W, SegU A → ∀ (Q : ℝ → Space d) (ℓ : ℝ≥0∞),
      eLen ξ f A ≤ ENNReal.ofReal ρ * weightedLength ξ f (fun s => r⁻¹ • (Q s - z)) →
      weightedLength ξ f (fun s => r⁻¹ • (Q s - z)) ≤ ENNReal.ofReal (r⁻¹ * Real.exp (ξ * (Λ - c))) * ℓ →
      eLen ξ F (aff z r '' A) ≤ ENNReal.ofReal (Real.exp (2 * ξ * Λ) * ρ) * ℓ := by
    intro A hA hAs Q ℓ h1 h2
    refine (eLen_aff hξ (f := f) (M := c + Λ) z hr hAs.measurableSet fun v hv => ?_).trans ?_
    · have := (abs_le.1 (hF v (hA hv).1 (hA hv).2)).2; linarith
    calc _ ≤ ENNReal.ofReal (r * Real.exp (ξ * (c + Λ))) * (ENNReal.ofReal ρ * (ENNReal.ofReal (r⁻¹ * Real.exp (ξ * (Λ - c))) * ℓ)) := by gcongr; exact h1.trans (by gcongr)
      _ = ENNReal.ofReal (r * Real.exp (ξ * (c + Λ)) * (r⁻¹ * Real.exp (ξ * (Λ - c)))) * ENNReal.ofReal ρ * ℓ := by
        rw [ENNReal.ofReal_mul (p := r * Real.exp (ξ * (c + Λ))) (by positivity)]; ring
      _ = _ := by
        rw [show r * Real.exp (ξ * (c + Λ)) * (r⁻¹ * Real.exp (ξ * (Λ - c))) = Real.exp (2 * ξ * Λ) by
          rw [show 2 * ξ * Λ = ξ * (c + Λ) + ξ * (Λ - c) by ring, Real.exp_add]; field_simp, ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ⟨aff z r '' G₀, hc.image _ (continuous_aff z r).continuousOn, segU_aff z r hs, hann _ hsub, fun Q q q' hQ hQm hq hq' => ?_⟩
  have hsup : ∀ x, supD z x = r * supD 0 (r⁻¹ • (x - z)) := fun x => by rw [← supD_aff z hr, aff_surj z hr]
  have hsup' : ∀ x t, supD z x = t * (r * W) → supD 0 (r⁻¹ • (x - z)) = t * W := fun x t h => by
    rw [hsup] at h
    exact mul_left_cancel₀ hr.ne' (by rw [h]; ring)
  have hQ' : IsPcwC1Path (fun s => r⁻¹ • (Q s - z)) (r⁻¹ • (q - z)) (r⁻¹ • (q' - z)) := by
    obtain ⟨k, t, h1, h2, h3, h4⟩ := hQ.piecewise_contDiff
    exact ⟨by rw [hQ.source], by rw [hQ.target], (hQ.continuousOn.sub continuousOn_const).const_smul r⁻¹, k, t, h1, h2, h3, fun i =>
      ((h4 i).sub contDiffOn_const).const_smul r⁻¹⟩
  have hQm' : MapsTo (fun s => r⁻¹ • (Q s - z)) (Icc 0 1) (shl 0 (2 * W) (3 * W)) := fun s hs => by
    have := hQm hs
    rw [shl, mem_ofPred_eq, hsup] at this
    exact ⟨le_of_mul_le_mul_left (by linarith [this.1]) hr, le_of_mul_le_mul_left (by linarith [this.2]) hr⟩
  have hl : weightedLength ξ f (fun s => r⁻¹ • (Q s - z)) ≤ ENNReal.ofReal (r⁻¹ * Real.exp (ξ * (Λ - c))) * weightedLength ξ F Q :=
    wl_resc_le hξ z hr fun s hs => by
      have h1 := hQm' hs
      have h2 := (abs_le.1 (hF _ (by linarith [h1.1]) (by linarith [h1.2] : supD 0 (r⁻¹ • (Q s - z)) < 4 * W))).1
      rw [aff_surj z hr] at h2
      linarith
  obtain ⟨h1, A, hA, hAs, hAa, hAG, ⟨t, ht, htA⟩, h2⟩ := hG _ _ _ hQ' hQm' (hsup' q 2 hq) (hsup' q' 3 hq')
  refine ⟨hup _ hsub hs Q _ h1 hl, aff z r '' A, hA.image _ (continuous_aff z r).continuousOn, segU_aff z r hAs, hann _ hAa, ?_, ⟨t, ht, _, htA, aff_surj z hr _⟩,
    hup _ hAa hAs Q _ h2 hl⟩
  obtain ⟨x, hx, hx'⟩ := hAG
  exact ⟨aff z r x, ⟨x, hx, rfl⟩, x, hx', rfl⟩

variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The setup of the scaled noise, on the same probability space. -/
theorem exists_scaled (S : Setup K P) (c : ℕ) (z : Space d) :
    ∃ S' : Setup K P, S'.W = (fun v => S.W (noiseSim c z (LinearIsometryEquiv.refl ℝ (Space d)) v)) ∧
      ∀ s t : ℝ, s ≤ t → ∀ᵐ ω ∂P, ∀ y, S.H (c + s) (c + t) (aff z ((2 : ℝ) ^ (-(c : ℝ))) y) ω = S'.H s t y ω := by
  obtain ⟨S', hS'⟩ := Setup.exists_setup (S.whiteNoise.comp_linearIsometryEquiv (noiseSim c z (LinearIsometryEquiv.refl ℝ (Space d)))) K
  refine ⟨S', hS', fun s t hst => ?_⟩
  rcases hst.eq_or_lt with rfl | hst
  · exact Eventually.of_forall fun ω y => by rw [S.band_self, S'.band_self]
  have h1 := isBandVersion_sim S c z (LinearIsometryEquiv.refl ℝ (Space d)) (show (c : ℝ) + s < c + t by linarith)
  have h2 := S'.band s t hst
  rw [show ((c : ℝ) + t) - c = t by ring, show ((c : ℝ) + s) - c = s by ring] at h1
  rw [hS'] at h2
  filter_upwards [h1.ae_eq_forall h2] with ω h y
  exact h y

omit [NeZero d] in
/-- The scaled noise in `E` is noise in `E'`. -/
theorem noise_sim_le (W : WhiteNoiseIndex d → Ω → ℝ) (c : ℝ) (z : Space d) {E E' : Set (ℝ × Space d)}
    (h : ∀ p : ℝ × Space d, ((2 : ℝ) ^ c * p.1, (2 : ℝ) ^ c • (p.2 - z)) ∈ E → p ∈ E') :
    noiseBlockSigma P (fun v => W (noiseSim c z (LinearIsometryEquiv.refl ℝ (Space d)) v)) E ≤ noiseBlockSigma P W E' := by
  refine S04Edg.wnsComplete_mono (Measurable.comap_le ?_)
  refine @Measurable.of_eval _ _ _ (MeasurableSpace.comap _ _) _ _ fun v => ?_
  have hv : noiseSim c z (LinearIsometryEquiv.refl ℝ (Space d)) v.1 ∈ supportedNoiseVectors E' := by
    have h2 : (0 : ℝ) < 2 := two_pos
    have h1 := (HigherDimLFPP.qmp_simST (LinearIsometryEquiv.refl ℝ (Space d)) z (Real.rpow_pos_of_pos h2 (-c))).ae v.2
    filter_upwards [coeFn_noiseSim c z (LinearIsometryEquiv.refl ℝ (Space d)) v.1, h1] with p hp hp1 hpE
    have hinv : ((2 : ℝ) ^ (-c))⁻¹ = (2 : ℝ) ^ c := by rw [Real.rpow_neg h2.le, inv_inv]
    have e : HigherDimLFPP.simST (LinearIsometryEquiv.refl ℝ (Space d)) z ((2 : ℝ) ^ (-c)) p = ((2 : ℝ) ^ c * p.1, (2 : ℝ) ^ c • (p.2 - z)) := by
      rw [HigherDimLFPP.simST, hinv]; rfl
    rw [e] at hp1
    rw [hp]
    have h3 := hp1 fun hE => hpE (h p hE)
    exact (congrArg _ h3).trans (mul_zero _)
  exact (measurable_pi_apply (⟨_, hv⟩ : supportedNoiseVectors E')).comp (comap_measurable (fullNoiseRestriction W E'))

end NonposCharge.Proofs.Occ
