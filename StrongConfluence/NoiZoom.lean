import StrongConfluence.NoiPair

/-!
# The noise set-up: the coordinates `z + r·`

`zoom S z hr` is the setup, on the same probability space, whose noise is `W^{z,r}(v) = W(v^{z,r})`, `v^{z,r}(t,y) = r^{-(d+1)/2} v(t/r, (y-z)/r)` (an isometry of `L²`).

* `field_zoom`: `h^{z,r} = h(z+r·) - H_r(z)`, for every `ω`
* `H_zoom`: `H_s^{z,r} = H_{rs}(z+r·) - H_r(z)`; `X_zoom`: `X_s^{z,r} = X_{rs}(z+r·)`, almost surely, for every `s > 0`
* `noiseBlockSigma_zoom`: the noise `W^{z,r}` in `region c F s` is the noise `W` in `region c (z+rF) (rs)`
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric NonposCharge NonposCharge.Proofs HigherDimLQGMetric
open HigherDimLFPP (scaleKernel bandVec bandKernel simL2 simFun simST)
open scoped NNReal ENNReal RealInnerProductSpace

namespace StrongConfluence.Noi

variable {d : ℕ}

/-- the isometry `v ↦ v^{z,r}` -/
def simV (z : Space d) {r : ℝ} (hr : 0 < r) : WhiteNoiseIndex d ≃ₗᵢ[ℝ] WhiteNoiseIndex d := simL2 (LinearIsometryEquiv.refl ℝ (Space d)) z hr

variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem simV_fineVector (K : NoiseKernel d) (z : Space d) {r : ℝ} (hr : 0 < r) (φ : Test d) :
    simV z hr (fineVector K ⟨1, zero_lt_one⟩ φ) = (r ^ d)⁻¹ • fineVector K ⟨r, hr⟩ (testAffinePull r z φ) := by
  have h := simL2_fineVector K (LinearIsometryEquiv.refl ℝ (Space d)) z hr (b := ⟨1, zero_lt_one⟩) (b' := ⟨r, hr⟩) (mul_one r).symm φ
  exact h

omit [NeZero d] in
theorem simV_coarseVector (K : NoiseKernel d) (z : Space d) {r : ℝ} (hr : 0 < r) (x : Space d) :
    simV z hr (coarseVector K ⟨1, zero_lt_one⟩ x) = hvec K r (z + r • x) - hvec K r z := by
  apply Lp.ext
  filter_upwards [HigherDimLFPP.coeFn_simL2 (LinearIsometryEquiv.refl ℝ (Space d)) z hr (coarseVector K ⟨1, zero_lt_one⟩ x),
    HigherDimLFPP.simFun_congr (LinearIsometryEquiv.refl ℝ (Space d)) z hr (coeFn_coarseVector K ⟨1, zero_lt_one⟩ x),
    Lp.coeFn_sub (hvec K r (z + r • x)) (hvec K r z), coeFn_hvec K hr (z + r • x), coeFn_hvec K hr z] with p h1 h2 h3 h4 h5
  rw [simV, h1, h2, h3, Pi.sub_apply, h4, h5, sub_sub_sub_cancel_right]
  simp only [simFun, simST, coarseRepresentative]
  have hmem : r⁻¹ * p.1 ∈ Ici (1 : ℝ) ↔ p.1 ∈ Ici r := by rw [mem_Ici, mem_Ici, le_inv_mul_iff₀ hr, mul_one]
  by_cases h : p.1 ∈ Ici r
  · have h0 : 0 < p.1 := hr.trans_le h
    rw [indicator_of_mem (hmem.2 h), indicator_of_mem h, indicator_of_mem h, mul_sub, scaleKernel_sim K _ z x p.2 hr h0]
    have := scaleKernel_sim K (LinearIsometryEquiv.refl ℝ (Space d)) z 0 p.2 hr h0
    rw [zero_sub, map_zero, smul_zero, add_zero] at this
    rw [this]; rfl
  · rw [indicator_of_notMem fun h' => h (hmem.1 h'), indicator_of_notMem h, indicator_of_notMem h, mul_zero, sub_zero]

/-- **The setup in the coordinates `z + r·`.** -/
def zoom (S : Setup K P) (z : Space d) {r : ℝ} (hr : 0 < r) : Setup K P where
  W v := S.W (simV z hr v)
  H s t x := S.H (s + lev r) (t + lev r) (z + r • x)
  Hfine ω := affineComp r z (X S r ω)
  g ω := (H S r ω).comp (affinePt r z) - ContinuousMap.const _ (H S r ω z)
  whiteNoise := S.whiteNoise.comp_linearIsometryEquiv _
  band s t hst := by
    have h := (S.band (s + lev r) (t + lev r) (by linarith)).comp_sim K.2 (LinearIsometryEquiv.refl ℝ (Space d)) z hr (Real.rpow_pos_of_pos two_pos _)
    have e : ∀ q : ℝ, (2 : ℝ) ^ (-(q + lev r)) / r = (2 : ℝ) ^ (-q) := fun q => by
      rw [neg_add, Real.rpow_add two_pos, two_rpow_lev hr, mul_div_cancel_right₀ _ hr.ne']
    rw [e, e] at h
    exact h
  band_self s x ω := S.band_self _ _ ω
  fine := by
    refine ⟨(measurable_X S r).affineComp r z, fun φ => ?_⟩
    rw [simV_fineVector]
    filter_upwards [X_ae S ⟨r, hr⟩ (testAffinePull r z φ), S.whiteNoise.smul_ae (r ^ d)⁻¹ (fineVector K ⟨r, hr⟩ (testAffinePull r z φ))] with ω h1 h2
    rw [h2, ← h1, affineComp_apply]
  coarse := by
    refine ⟨fun ω => ((H S r ω).comp (affinePt r z) - ContinuousMap.const _ (H S r ω z)).continuous, fun x => ?_, fun x => ?_⟩
    · have h := ContinuousMap.measurable_iff_eval.1 (measurable_H S r)
      exact (h (r • x + z)).sub (h z)
    · rw [coarseIntegral, simV_coarseVector]
      filter_upwards [H_ae S hr (z + r • x), H_ae S hr z, S.whiteNoise.sub_ae (hvec K r (z + r • x)) (hvec K r z)] with ω h1 h2 h3
      rw [h3, ← h1, ← h2]
      change H S r ω (r • x + z) - H S r ω z = _
      rw [add_comm]

theorem zoom_W (S : Setup K P) (z : Space d) {r : ℝ} (hr : 0 < r) (v : WhiteNoiseIndex d) : (zoom S z hr).W v = S.W (simV z hr v) := rfl

/-- `h^{z,r} = h(z+r·) - H_r(z)`, for every `ω` -/
theorem field_zoom (S : Setup K P) (z : Space d) {r : ℝ} (hr : 0 < r) (ω : Ω) : field (zoom S z hr) ω = addF (affineComp r z (field S ω)) fun _ => -(H S r ω z) := by
  change affineComp r z (X S r ω) + ofCont ((H S r ω).comp (affinePt r z) - ContinuousMap.const _ (H S r ω z)) = affineComp r z (field S ω) + ofCont (ContinuousMap.const _ (-(H S r ω z)))
  rw [field_eq S r ω, affineComp_add, affineComp_ofCont hr, ofCont_sub, show ContinuousMap.const (Space d) (-(H S r ω z)) = -ContinuousMap.const (Space d) (H S r ω z) from rfl, ofCont_neg]
  abel

theorem bandC_zoom (S : Setup K P) (z : Space d) {r : ℝ} (hr : 0 < r) (s t : ℝ) (ω : Ω) (x : Space d) :
    (zoom S z hr).bandC s t ω x = S.bandC (s + lev r) (t + lev r) ω (z + r • x) := by
  rcases le_or_gt s t with h | h
  · rw [Setup.bandC_apply _ h, Setup.bandC_apply _ (by linarith)]; rfl
  · rw [bandC_of_lt _ h, bandC_of_lt _ (by linarith)]; rfl

/-- `H_s^{z,r} = H_{rs}(z+r·) - H_r(z)` -/
theorem H_zoom (S : Setup K P) (z : Space d) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) : ∀ᵐ ω ∂P, ∀ x, H (zoom S z hr) s ω x = H S (r * s) ω (z + r • x) - H S r ω z := by
  have hg : ∀ ω x, (zoom S z hr).g ω x = H S r ω (z + r • x) - H S r ω z := fun ω x => by
    change H S r ω (r • x + z) - H S r ω z = _
    rw [add_comm]
  rcases le_total s 1 with h | h
  · filter_upwards [ae_H_eq_add S (mul_pos hr hs) (mul_le_of_le_one_right hr.le h)] with ω hω x
    rw [H_of_le_one _ hs h, hω, ContinuousMap.add_apply, ContinuousMap.add_apply, hg, bandC_zoom, zero_add, lev_mul hr hs, add_comm (lev s)]; ring
  · filter_upwards [ae_H_eq_add S hr (le_mul_of_one_le_right hr.le h)] with ω hω x
    rw [H_of_one_le _ h, ContinuousMap.sub_apply, hg, bandC_zoom, zero_add, hω, ContinuousMap.add_apply, lev_mul hr hs, add_comm (lev s)]
    have : H S r ω z = H S (r * s) ω z + S.bandC (lev r + lev s) (lev r) ω z := by rw [hω, lev_mul hr hs]; rfl
    linarith

/-- `X_s^{z,r} = X_{rs}(z+r·)` -/
theorem X_zoom (S : Setup K P) (z : Space d) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) : ∀ᵐ ω ∂P, X (zoom S z hr) s ω = affineComp r z (X S (r * s) ω) := by
  filter_upwards [H_zoom S z hr hs] with ω hω
  have h1 : H (zoom S z hr) s ω = (H S (r * s) ω).comp (affinePt r z) + ContinuousMap.const _ (-(H S r ω z)) := ContinuousMap.ext fun x => by
    rw [hω, add_comm z, sub_eq_add_neg]; rfl
  rw [X, X, h1, field_zoom, affineComp_sub, affineComp_ofCont hr, ofCont_add]
  change _ + ofCont (ContinuousMap.const _ (-(H S r ω z))) - _ = _
  abel

/-! ### The regions of the noise -/

omit [NeZero d] in
theorem simV_supported (z : Space d) {r : ℝ} (hr : 0 < r) {E : Set (ℝ × Space d)} {v : WhiteNoiseIndex d}
    (hv : v ∈ supportedNoiseVectors ((fun p : ℝ × Space d => (r * p.1, z + r • p.2)) ⁻¹' E)) : simV z hr v ∈ supportedNoiseVectors E := by
  have h1 := (HigherDimLFPP.qmp_simST (LinearIsometryEquiv.refl ℝ (Space d)) z hr).ae hv
  filter_upwards [h1, HigherDimLFPP.coeFn_simL2 (LinearIsometryEquiv.refl ℝ (Space d)) z hr v] with p h2 h3 hp
  rw [simV, h3, simFun, h2 fun h4 => hp ?_, mul_zero]
  have e : (fun p : ℝ × Space d => (r * p.1, z + r • p.2)) (simST (LinearIsometryEquiv.refl ℝ (Space d)) z r p) = p := by
    refine Prod.ext (mul_inv_cancel_left₀ hr.ne' _) ?_
    change z + r • r⁻¹ • (p.2 - z) = p.2
    rw [smul_inv_smul₀ hr.ne', add_sub_cancel]
  exact e ▸ h4

omit [NeZero d] in
theorem simV_symm_supported (z : Space d) {r : ℝ} (hr : 0 < r) {E : Set (ℝ × Space d)} {v : WhiteNoiseIndex d}
    (hv : v ∈ supportedNoiseVectors E) : (simV z hr).symm v ∈ supportedNoiseVectors ((fun p : ℝ × Space d => (r * p.1, z + r • p.2)) ⁻¹' E) := by
  have h1 := (HigherDimLFPP.qmp_simST (LinearIsometryEquiv.refl ℝ (Space d)) (-(r⁻¹ • z)) (inv_pos.2 hr)).ae hv
  have h2 := HigherDimLFPP.coeFn_simL2ᵢ (LinearIsometryEquiv.refl ℝ (Space d)) (-(r⁻¹ • z)) (inv_pos.2 hr) v
  have h3 : (simV z hr).symm v = HigherDimLFPP.simL2ᵢ (LinearIsometryEquiv.refl ℝ (Space d)) (-(r⁻¹ • z)) (inv_pos.2 hr) v := HigherDimLFPP.simL2_symm_apply _ z hr v
  rw [h3]
  filter_upwards [h1, h2] with p h4 h5 hp
  rw [h5, simFun, h4 fun h6 => hp ?_, mul_zero]
  have e : simST (LinearIsometryEquiv.refl ℝ (Space d)) (-(r⁻¹ • z)) r⁻¹ p = (r * p.1, z + r • p.2) := by
    refine Prod.ext (by change r⁻¹⁻¹ * _ = _; rw [inv_inv]) ?_
    change r⁻¹⁻¹ • (p.2 - -(r⁻¹ • z)) = z + r • p.2
    rw [inv_inv, sub_neg_eq_add, smul_add, smul_inv_smul₀ hr.ne', add_comm]
  rwa [e] at h6

/-- The noise `W^{z,r}` in the preimage of `E` under `(t,y) ↦ (rt, z+ry)` is the noise `W` in `E`. -/
theorem noiseBlockSigma_zoom_preimage (S : Setup K P) (z : Space d) {r : ℝ} (hr : 0 < r) (E : Set (ℝ × Space d)) :
    noiseBlockSigma P (zoom S z hr).W ((fun p : ℝ × Space d => (r * p.1, z + r • p.2)) ⁻¹' E) = noiseBlockSigma P S.W E := by
  unfold noiseBlockSigma
  congr 1
  apply le_antisymm
  · have h : Measurable[MeasurableSpace.comap (fullNoiseRestriction S.W E) MeasurableSpace.pi] (fullNoiseRestriction (zoom S z hr).W ((fun p : ℝ × Space d => (r * p.1, z + r • p.2)) ⁻¹' E)) := by
      refine (@measurable_pi_iff Ω _ (fun _ => ℝ) (_) (fun _ => inferInstance) _).2 fun v => ?_
      exact (measurable_pi_apply (X := fun _ : supportedNoiseVectors E => ℝ) (⟨simV z hr v, simV_supported z hr v.2⟩ : supportedNoiseVectors E)).comp (comap_measurable _)
    exact h.comap_le
  · have h : Measurable[MeasurableSpace.comap (fullNoiseRestriction (zoom S z hr).W ((fun p : ℝ × Space d => (r * p.1, z + r • p.2)) ⁻¹' E)) MeasurableSpace.pi] (fullNoiseRestriction S.W E) := by
      refine (@measurable_pi_iff Ω _ (fun _ => ℝ) (_) (fun _ => inferInstance) _).2 fun v => ?_
      have h := (measurable_pi_apply (X := fun _ : supportedNoiseVectors ((fun p : ℝ × Space d => (r * p.1, z + r • p.2)) ⁻¹' E) => ℝ) (⟨(simV z hr).symm v, simV_symm_supported z hr v.2⟩ : supportedNoiseVectors ((fun p : ℝ × Space d => (r * p.1, z + r • p.2)) ⁻¹' E))).comp
        (comap_measurable (fullNoiseRestriction (zoom S z hr).W ((fun p : ℝ × Space d => (r * p.1, z + r • p.2)) ⁻¹' E)))
      convert h using 1
      funext ω
      change S.W v ω = S.W (simV z hr ((simV z hr).symm v)) ω
      rw [LinearIsometryEquiv.apply_symm_apply]
    exact h.comap_le

theorem noiseBlockSigma_zoom (S : Setup K P) (z : Space d) {r : ℝ} (hr : 0 < r) (c : ℝ) (F : Set (Space d)) (s : ℝ) :
    noiseBlockSigma P (zoom S z hr).W (region c F s) = noiseBlockSigma P S.W (region c ((fun x => z + r • x) '' F) (r * s)) := by
  rw [← noiseBlockSigma_zoom_preimage S z hr]
  congr 1
  ext p
  exact (mem_region_sim hr z F p.1 p.2).symm

end StrongConfluence.Noi
