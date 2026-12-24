import ChargeContinuity.A2Defs

/-!
# `StA2`, parts (a), (b) and the second half of (e): the fields

* (a) `exists_noise`, `isSpherePinnedField_h`, `h_eq`
* (b) `Hfine_eq`, `isAdmissible_Xk`, `exists_zoom`, `map_Hfine_eq`, `map_similarO_Xk`, `measurable_restr_Xk`, `iIndep_region`
* (e) `isPinnedField_pinO`: the field pinned at `(z,r)`, in every frame, has the law `Nrm.law φ`
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric AllChargeCovariance StrongConfluence
open NonposCharge (Setup IsKernelRadius testOrth)
open HigherDimLQGMetric (affineComp ofCont affinePt testAffinePull)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.A2

variable {d : ℕ}

theorem half_pow (k : ℕ) : (2 : ℝ)⁻¹ ^ k = (2 : ℝ) ^ (-(k : ℝ)) := by rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, inv_pow]

theorem lev_half_pow (k : ℕ) : Noi.lev ((2 : ℝ)⁻¹ ^ k) = k := by rw [half_pow, Noi.lev_two_rpow]

/-! ### Frames -/

theorem similarO_rot (hd : 0 < d) {r : ℝ} (hr : 0 < r) (O : Space d ≃ₗᵢ[ℝ] Space d) (z : Space d) (g : Distr d) :
    similarO hr O z g = Plane.rot O (affineComp r z g) := by
  rw [similarO, Can.similar_eq hd]
  ext ψ
  change (affineComp r z g) ((ST.isoDiffeo O).pushTest ψ) = (affineComp r z g) (Plane.push O ψ)
  congr 1; ext y
  exact Rot.push_iso O ψ y

theorem similarO_refl {r : ℝ} (hr : 0 < r) (z : Space d) (g : Distr d) : similarO hr (LinearIsometryEquiv.refl ℝ _) z g = similar hr z g := by
  ext ψ
  change (similar hr z g) ((ST.isoDiffeo _).pushTest ψ) = _
  congr 1; ext y
  exact Rot.push_iso _ ψ y

/-- **(e), second half.** The field pinned at `(z,r)`, in the frame `O`, is the field pinned by `φ`; so its law does not depend on `z, r, O` (nor on the constant in `h`). -/
theorem isPinnedField_pinO (hd : 1 ≤ d) (φ : PinDensity (Space d)) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → Distr d} (hh : IsWholeSpaceField h P) {r : ℝ} (hr : 0 < r)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (z : Space d) :
    IsPinnedField φ (fun ω => pinO φ hr O z (h ω)) P ∧ P.map (fun ω => pinO φ hr O z (h ω)) = Nrm.law φ := by
  have h1 : IsWholeSpaceField (fun ω => affineComp r z (h ω)) P := Pin.field_iff.2 ((Pin.field_iff.1 hh).affineComp hr z)
  have h2 := Pin.isPinnedField_repin φ (Plane.isWholeSpaceField_rot O.measurePreserving h1)
  have e : (fun ω => pinO φ hr O z (h ω)) = fun ω => addF (Plane.rot O (affineComp r z (h ω))) fun _ => -(Plane.rot O (affineComp r z (h ω)) φ.toFun) := by
    funext ω; rw [pinO, similarO_rot hd]
  rw [e]
  exact ⟨h2, Nrm.map_eq_law hd h2⟩

variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ### (a) -/

theorem isSpherePinnedField_h (hd : 2 ≤ d) (S : Setup K P) : IsSpherePinnedField S.h P := by
  have hs := S.isPrePinned.isWholeSpaceLGF S.whiteNoise
  rw [ST.isSpherePinnedField_iff, S.h_eq_spherePinnedField]
  exact hs.isNormalizedLGF_normalize (by omega) (hs.ae_exists_tendsto_sphereAvgSeq hd zero_lt_one 0)

theorem h_eq (S : Setup K P) (ω : Ω) : S.h ω = addF (S.Hfine ω) (S.G ω) := rfl

theorem measurable_sphereConst (S : Setup K P) : Measurable S.sphereConst := (HigherDimLQGMetric.measurable_sphereAvg_left 1 0).comp (Noi.measurable_field S)

theorem measurable_G (S : Setup K P) : Measurable S.G :=
  ContinuousMap.measurable_iff_eval.2 fun x => ((ContinuousMap.measurable_iff_eval.1 S.measurable_g) x).sub (measurable_sphereConst S)

/-- **(a)**: one standard Borel probability space with the noise, `X`, all `H_k` and the field `h = X + G` pinned on the unit sphere; every shift of the noise is a map of this space. -/
theorem exists_noise (hd : 2 ≤ d) (K : NoiseKernel d) : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (S : Setup K P),
    IsSpherePinnedField S.h P ∧ (∀ ω, S.h ω = addF (S.Hfine ω) (S.G ω)) ∧ Measurable S.G ∧ ∀ u : WhiteNoiseIndex d, ∃ θ : Ω → Ω, Noi.IsShift S u θ :=
  ⟨Noi.Ω₀, inferInstance, inferInstance, Noi.P₀ d, inferInstance, Noi.canon K, isSpherePinnedField_h hd _, h_eq _, measurable_G _, fun u => ⟨_, Noi.canon_shift K u⟩⟩

/-! ### (b) -/

theorem Hfine_eq (S : Setup K P) (k : ℕ) (ω : Ω) : S.Hfine ω = addF (Xk S k ω) (S.sharp k ω) := (sub_add_cancel (S.Hfine ω) (ofCont (S.sharp k ω))).symm

/-- `X_k` is the field `X_r`, `r = 2^{-k}`, of the noise library, for every `ω`. -/
theorem Xk_eq (S : Setup K P) (k : ℕ) (ω : Ω) : Xk S k ω = Noi.X S (2⁻¹ ^ k) ω := by
  have h : Noi.H S (2⁻¹ ^ k) ω = S.g ω + S.sharp k ω := ContinuousMap.ext fun x => Noi.H_dyadic S k ω x
  rw [Noi.X, h, HigherDimLQGMetric.ofCont_add, Xk]
  change _ = S.Hfine ω + ofCont (S.g ω) - _
  abel

theorem Xk_zero (S : Setup K P) (ω : Ω) : Xk S 0 ω = S.Hfine ω := by rw [Xk_eq, pow_zero, Noi.X_one]

theorem measurable_Xk (S : Setup K P) (k : ℕ) : Measurable (Xk S k) := by
  have : Xk S k = Noi.X S (2⁻¹ ^ k) := funext (Xk_eq S k)
  rw [this]; exact Noi.measurable_X S _

theorem isAdmissible_Xk (S : Setup K P) (k : ℕ) : IsAdmissible (E := Space d) (Xk S k) P := by
  refine ⟨measurable_Xk S k, fun ω => -Noi.H S (2⁻¹ ^ k) ω, (Noi.measurable_H S _).neg, ?_⟩
  have h : (fun ω => Xk S k ω - Distribution.ofFun ⊤ (⇑(-Noi.H S (2⁻¹ ^ k) ω)) volume ⊤) = Noi.field S := funext fun ω => by
    rw [Noi.field_eq S (2⁻¹ ^ k) ω, Xk_eq]
    change _ - ofCont (-Noi.H S (2⁻¹ ^ k) ω) = _
    rw [HigherDimLQGMetric.ofCont_neg, sub_neg_eq_add]
  rw [h]; exact Noi.isWholeSpaceField S

/-- **(b), scaling.** In the coordinates `z + 2^{-k}·` the noise below scale `2^{-k}` is again a set-up `S'` on the same probability space: its `X` is `X_k`, its bands are the bands of `S` with levels shifted by `k`, and its noise near `F` below scale `s` is the
noise of `S` near `z + 2^{-k}F` below scale `2^{-k}s`. So every statement about `X, H_n` for all set-ups holds for `X_k, H_{k,k+n}` with the same constants. -/
theorem exists_zoom (S : Setup K P) (k : ℕ) (z : Space d) : ∃ S' : Setup K P,
    (∀ ω, S'.Hfine ω = similar (r := (2 : ℝ)⁻¹ ^ k) (by positivity) z (Xk S k ω)) ∧
    (∀ ω (s t : ℝ) (x : Space d), S'.H s t x ω = S.H (k + s) (k + t) (z + (2 : ℝ)⁻¹ ^ k • x) ω) ∧
    (∀ᵐ ω ∂P, ∀ n : ℕ, Xk S' n ω = similar (r := (2 : ℝ)⁻¹ ^ k) (by positivity) z (Xk S (k + n) ω)) ∧
    ∀ (c : ℝ) (F : Set (Space d)) (s : ℝ), noiseBlockSigma P S'.W (Noi.region c F s) = noiseBlockSigma P S.W (Noi.region c ((fun x => z + (2 : ℝ)⁻¹ ^ k • x) '' F) (2⁻¹ ^ k * s)) := by
  have hd : 0 < d := NeZero.pos d
  have hr : (0 : ℝ) < 2⁻¹ ^ k := by positivity
  refine ⟨Noi.zoom S z hr, fun ω => ?_, fun ω s t x => ?_, ae_all_iff.2 fun n => ?_, fun c F s => Noi.noiseBlockSigma_zoom S z hr c F s⟩
  · rw [Can.similar_eq hd, Xk_eq]; rfl
  · change S.H (s + Noi.lev (2⁻¹ ^ k)) (t + Noi.lev (2⁻¹ ^ k)) (z + (2 : ℝ)⁻¹ ^ k • x) ω = _
    rw [lev_half_pow, add_comm s, add_comm t]
  · filter_upwards [Noi.X_zoom S z hr (s := 2⁻¹ ^ n) (by positivity)] with ω hω
    rw [Can.similar_eq hd, Xk_eq, Xk_eq, hω, pow_add]

/-- The law of `X` is the same for all set-ups (with the kernel `K`). -/
theorem map_Hfine_eq {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} (S : Setup K P) (S' : Setup K P') : P.map S.Hfine = P'.map S'.Hfine := by
  let f : Noi.All d → Distribution d := fun p => p.2.2.2 ⟨1, one_pos⟩
  have hf : Measurable f := (measurable_pi_apply (⟨1, one_pos⟩ : Scale)).comp measurable_snd.snd.snd
  have e : ∀ {Ω : Type _} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), P.map S.Hfine = (P.map (Noi.all S)).map f := fun S => by
    rw [Measure.map_map hf (Noi.measurable_all S)]
    congr 1; funext ω; exact (Noi.X_one S ω).symm
  have e' : P'.map S'.Hfine = (P'.map (Noi.all S')).map f := by
    rw [Measure.map_map hf (Noi.measurable_all S')]
    congr 1; funext ω; exact (Noi.X_one S' ω).symm
  rw [e S, e', Noi.map_all_eq S S']

/-- **(b), scaling, in law**: `X_k(z + 2^{-k}O·)` has the law of `X`, for every `z` and every frame `O`. -/
theorem map_similarO_Xk (S : Setup K P) (k : ℕ) (O : Space d ≃ₗᵢ[ℝ] Space d) (z : Space d) :
    P.map (fun ω => similarO (r := (2 : ℝ)⁻¹ ^ k) (by positivity) O z (Xk S k ω)) = P.map S.Hfine := by
  have hd : 0 < d := NeZero.pos d
  have hr : (0 : ℝ) < 2⁻¹ ^ k := by positivity
  set S' := Noi.zoom S z hr
  set F : Ω → Distr d := fun ω => similarO hr O z (Xk S k ω)
  have hF : ∀ ω, F ω = Plane.rot O (S'.Hfine ω) := fun ω => by
    change similarO hr O z (Xk S k ω) = _
    rw [similarO_rot hd, Xk_eq]; rfl
  have hW : HigherDimLFPP.IsWhiteNoise P fun v => S'.W (HigherDimLFPP.simL2 O 0 one_pos v) := S'.whiteNoise.comp_simL2 O 0 one_pos
  have hfine : IsFineVersion P (fun v => S'.W (HigherDimLFPP.simL2 O 0 one_pos v)) K ⟨1, zero_lt_one⟩ F := by
    refine ⟨?_, fun φ => ?_⟩
    · have : F = fun ω => Plane.rot O (S'.Hfine ω) := funext hF
      rw [this]
      exact ST.measurable_cylinder_iff.2 fun ψ => ST.measurable_cylinder_iff.1 S'.fine.measurable (Plane.push O ψ)
    · have h1 := NonposCharge.Proofs.simL2_fineVector K O 0 one_pos (b := ⟨1, zero_lt_one⟩) (b' := ⟨1, zero_lt_one⟩) (one_mul (1 : ℝ)).symm φ
      have h2 : testAffinePull 1 0 (testOrth O φ) = Plane.push O φ := by
        ext y; rw [HigherDimLQGMetric.testAffinePull_apply one_ne_zero, inv_one, one_smul, sub_zero]; rfl
      rw [one_pow, inv_one, one_smul, h2] at h1
      rw [h1]
      filter_upwards [S'.fine.ae_pairing (Plane.push O φ)] with ω hω
      rw [← hω, hF]; rfl
  obtain ⟨T, hT⟩ := Setup.exists_setup hW K
  have h3 : ∀ᵐ ω ∂P, F ω = T.Hfine ω := PositiveQMetric.S01.fineVersion_ae_eq hfine (hT ▸ T.fine)
  rw [Measure.map_congr h3]
  exact map_Hfine_eq T S

/-- **(b), locality**: `X_k` restricted to `U` is a function of the noise with scales `t < 2^{-k}` within `ct` of `U` (completed `σ`-algebra). -/
theorem measurable_restr_Xk (S : Setup K P) {c : ℝ} (hc : IsKernelRadius K c) (U : Opens (Space d)) (k : ℕ) :
    Measurable[noiseBlockSigma P S.W (Noi.region c U (2⁻¹ ^ k)), cylinder U] fun ω => restr U (Xk S k ω) := by
  have h := Noi.measurable_X_restrict S hc U ⟨2⁻¹ ^ k, by positivity⟩
  have e : (fun ω => restr U (Xk S k ω)) = fun ω => HigherDimLQGMetric.restrictTo U (Noi.X S (2⁻¹ ^ k) ω) := funext fun ω => by rw [Xk_eq]; rfl
  rw [e]; exact h

/-- **(b), finite range**: sets at mutual distance `≥ 2c2^{-k}` see independent parts of the noise below scale `2^{-k}`. -/
theorem iIndep_region (S : Setup K P) {c : ℝ} (hc : 0 < c) (k : ℕ) {ι : Type*} (F : ι → Set (Space d)) (hF : ∀ i j, i ≠ j → ∀ x ∈ F i, ∀ y ∈ F j, 2 * c * 2⁻¹ ^ k ≤ ‖x - y‖) :
    iIndep (fun i => noiseBlockSigma P S.W (Noi.region c (F i) (2⁻¹ ^ k))) P :=
  Noi.iIndep_noise S _ fun i j hij => Noi.disjoint_region hc (hF i j hij)

end ChargeContinuity.A2
