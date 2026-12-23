import NonposCharge.Proofs.S11CntS
import NonposCharge.Proofs.S11CntK
import NonposCharge.Proofs.S10NorC
import NonposCharge.Proofs.S10LocH

/-!
# Proposition 11.17 (`prop:count`), Step 4: the shift of the noise

`exists_shift`: the test function `-∑_{z ∈ W} v_z` and its field. `shift_window`: the Cameron-Martin bound for windows.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal RealInnerProductSpace

namespace NonposCharge.Proofs.Cnt
open NonposCharge.Proofs.Sys NonposCharge.Proofs.Con NonposCharge.Proofs.Win NonposCharge.Proofs.S10Loc NonposCharge.Proofs.Nor

variable {d : ℕ}

/-- `Tv` as an inner product with a band vector which reaches above the scale `1`. -/
theorem T_inner (v : TestNoise d) (K : NoiseKernel d) {s t : ℝ} (hs : s ≤ 0) (h : ∀ p : ℝ × Space d, p.1 ≤ (2 : ℝ) ^ (-t) → v.toFun p = 0)
    (h1 : ∀ p : ℝ × Space d, 1 ≤ p.1 → v.toFun p = 0) (x : Space d) : v.T K x = ⟪v.toL2, bandKer K s t x⟫ := by
  have h0 : (0 : ℝ) < (2 : ℝ) ^ (-t) := Real.rpow_pos_of_pos (by norm_num) _
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (-s) := Real.one_le_rpow (by norm_num) (by linarith)
  rw [TestNoise.T, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [HigherDimLFPP.coeFn_bandVec K.2 h0 ((2 : ℝ) ^ (-s)) x, (v.smooth.continuous.memLp_of_hasCompactSupport v.compact (p := 2)).coeFn_toLp] with p e1 e2
  rw [bandKer, e1, TestNoise.toL2, e2]
  simp only [HigherDimLFPP.bandKernel, RCLike.inner_apply, conj_trivial]
  by_cases hp : p.1 ≤ (2 : ℝ) ^ (-t)
  · rw [h p hp, mul_zero, mul_zero]
  · by_cases hp1 : p.1 < 1
    · rw [indicator_of_mem (show p.1 ∈ Ioo (0 : ℝ) 1 from ⟨h0.trans (not_le.1 hp), hp1⟩), indicator_of_mem (show p.1 ∈ Ioo ((2 : ℝ) ^ (-t)) ((2 : ℝ) ^ (-s)) from ⟨not_le.1 hp, hp1.trans_le h2⟩)]
    · rw [h1 p (not_lt.1 hp1), mul_zero, mul_zero]

theorem bandKer_vz (K : NoiseKernel d) (z x : Space d) (j : ℕ) (s t : ℝ) :
    bandKer K s t (affE (twoPow (-(j : ℝ))) z x) = noiseSim (j : ℝ) z (LinearIsometryEquiv.refl ℝ (Space d)) (bandKer K (s - j) (t - j) x) := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (-(j : ℝ)) := Real.rpow_pos_of_pos two_pos _
  have h := HigherDimLFPP.bandVec_sim K.2 (LinearIsometryEquiv.refl ℝ (Space d)) z h2 (Real.rpow_pos_of_pos two_pos (-t)) ((2 : ℝ) ^ (-s)) x
  rw [← Real.rpow_sub two_pos, ← Real.rpow_sub two_pos] at h
  have e1 : -t - -(j : ℝ) = -(t - j) := by ring
  have e2 : -s - -(j : ℝ) = -(s - j) := by ring
  rw [e1, e2] at h
  rw [bandKer, bandKer, noiseSim, ← h]
  rfl

/-- The field of `v_z`. -/
theorem vz_inner (v : TestNoise d) (K : NoiseKernel d) (z x : Space d) (j : ℕ) {t : ℝ} (h : ∀ p : ℝ × Space d, p.1 ≤ (2 : ℝ) ^ (-(t - j)) → v.toFun p = 0)
    (h1 : ∀ p : ℝ × Space d, 1 ≤ p.1 → v.toFun p = 0) : ⟪vz v z j, bandKer K 0 t x⟫ = v.T K ((affE (twoPow (-(j : ℝ))) z).symm x) := by
  obtain ⟨y, hy⟩ : ∃ y, y = (affE (twoPow (-(j : ℝ))) z).symm x := ⟨_, rfl⟩
  have e : x = affE (twoPow (-(j : ℝ))) z y := by rw [hy, Equiv.apply_symm_apply]
  rw [← hy, e, bandKer_vz, vz, LinearIsometryEquiv.inner_map_map, T_inner v K (s := 0 - (j : ℝ)) (by have := Nat.cast_nonneg (α := ℝ) j; linarith) h h1]

/-- The rescaled test function. -/
theorem exists_scN (v : TestNoise d) (z : Space d) (j : ℕ) : ∃ w : TestNoise d, w.toL2 = vz v z j := by
  have hc : (2 : ℝ) ^ (j : ℝ) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  let h : ℝ × Space d ≃ₜ ℝ × Space d := (Homeomorph.mulLeft₀ _ hc).prodCongr ((Homeomorph.subRight z).trans (Homeomorph.smulOfNeZero _ hc))
  have hh : ∀ p, h p = ((2 : ℝ) ^ (j : ℝ) * p.1, (2 : ℝ) ^ (j : ℝ) • (p.2 - z)) := fun p => rfl
  have hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h := by
    change ContDiff ℝ _ fun p : ℝ × Space d => ((2 : ℝ) ^ (j : ℝ) * p.1, (2 : ℝ) ^ (j : ℝ) • (p.2 - z))
    fun_prop
  have h1 : tsupport (fun p => (2 : ℝ) ^ ((j : ℝ) * ((d : ℝ) + 1) / 2) * v.toFun (h p)) ⊆ h ⁻¹' tsupport v.toFun := by
    refine closure_minimal (fun p hp => subset_tsupport _ ?_) ((isClosed_tsupport _).preimage h.continuous)
    exact right_ne_zero_of_mul hp
  let w : TestNoise d := ⟨fun p => (2 : ℝ) ^ ((j : ℝ) * ((d : ℝ) + 1) / 2) * v.toFun (h p), contDiff_const.mul (v.smooth.comp hs),
    (h.isCompact_preimage.2 v.compact.isCompact).of_isClosed_subset (isClosed_tsupport _) h1, fun p hp => by
      have h3 := (v.support (h1 hp)).1
      exact ⟨pos_of_mul_pos_right (a := (2 : ℝ) ^ (j : ℝ)) h3 (Real.rpow_nonneg two_pos.le _), mem_univ _⟩⟩
  refine ⟨w, Lp.ext ?_⟩
  have q := h.isOpenEmbedding
  have e3 : ∀ᵐ p : ℝ × Space d, v.toL2 ((2 : ℝ) ^ (j : ℝ) * p.1, (2 : ℝ) ^ (j : ℝ) • ((LinearIsometryEquiv.refl ℝ (Space d)).symm (p.2 - z))) = v.toFun (h p) := by
    have := (HigherDimLFPP.qmp_simST (LinearIsometryEquiv.refl ℝ (Space d)) z (Real.rpow_pos_of_pos two_pos (-(j : ℝ)))).ae (v.smooth.continuous.memLp_of_hasCompactSupport v.compact (p := 2)).coeFn_toLp
    filter_upwards [this] with p hp
    have e : HigherDimLFPP.simST (LinearIsometryEquiv.refl ℝ (Space d)) z ((2 : ℝ) ^ (-(j : ℝ))) p = h p := by
      simp only [HigherDimLFPP.simST, hh, Real.rpow_neg two_pos.le, inv_inv]; rfl
    rw [e] at hp
    exact hp
  filter_upwards [(w.smooth.continuous.memLp_of_hasCompactSupport w.compact (p := 2)).coeFn_toLp, coeFn_noiseSim (j : ℝ) z (LinearIsometryEquiv.refl ℝ (Space d)) v.toL2, e3] with p e1 e2 e4
  rw [vz, e2, e4, TestNoise.toL2, e1]

/-- `-∑_{z ∈ W} v_z`. -/
theorem exists_shift (K : NoiseKernel d) {v : TestNoise d} (hv : ∀ p : ℝ × Space d, 1 ≤ p.1 → v.toFun p = 0) (j : ℕ) (W : Finset (Space d)) :
    ∃ w : TestNoise d, w.toL2 = -∑ z ∈ W, vz v z j ∧ ∀ x, w.T K x = -fS (v.T K) (twoPow (-(j : ℝ))) W x := by
  classical
  have h : ∀ W : Finset (Space d), ∃ w : TestNoise d, w.toL2 = -∑ z ∈ W, vz v z j := fun W => by
    induction W using Finset.induction_on with
    | empty =>
      refine ⟨⟨0, contDiff_const, HasCompactSupport.zero, by simp⟩, ?_⟩
      rw [Finset.sum_empty, neg_zero]
      exact MemLp.toLp_zero _
    | insert z W hz ih =>
      obtain ⟨w, hw⟩ := ih
      obtain ⟨u, hu⟩ := exists_scN v z j
      have hsub : tsupport (w.toFun - u.toFun) ⊆ tsupport w.toFun ∪ tsupport u.toFun :=
        closure_minimal ((Function.support_sub _ _).trans (union_subset_union (subset_tsupport _) (subset_tsupport _))) ((isClosed_tsupport _).union (isClosed_tsupport _))
      refine ⟨⟨w.toFun - u.toFun, w.smooth.sub u.smooth, (w.compact.isCompact.union u.compact.isCompact).of_isClosed_subset (isClosed_tsupport _) hsub, hsub.trans (union_subset w.support u.support)⟩, ?_⟩
      rw [Finset.sum_insert hz, neg_add, ← hw, ← hu, neg_add_eq_sub]
      exact MemLp.toLp_sub _ _
  obtain ⟨w, hw⟩ := h W
  refine ⟨w, hw, fun x => ?_⟩
  obtain ⟨t₁, h1⟩ := w.exists_scale
  obtain ⟨t₂, h2⟩ := v.exists_scale
  obtain ⟨t, ht⟩ : ∃ t, t = max t₁ (t₂ + j) := ⟨_, rfl⟩
  have m : ∀ a b : ℝ, a ≤ b → (2 : ℝ) ^ (-b) ≤ 2 ^ (-a) := fun a b hab => Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  rw [w.T_eq_inner K (t := t) (fun p hp => h1 p (hp.trans (m _ _ (ht ▸ le_max_left _ _)))), hw, inner_neg_left, sum_inner, fS]
  congr 1
  refine Finset.sum_congr rfl fun z _ => vz_inner v K z x j (fun p hp => h2 p (hp.trans (m _ _ ?_))) hv
  have := le_max_right t₁ (t₂ + j)
  linarith

theorem norm_shift_le {v : TestNoise d} {j : ℕ} {W : Finset (Space d)} : ‖(-∑ z ∈ W, vz v z j : WhiteNoiseIndex d)‖ ≤ W.card * ‖v.toL2‖ := by
  rw [norm_neg]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_congr rfl fun z _ => norm_vz v z j, Finset.sum_const, nsmul_eq_mul]

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {O : Type*} {A : ScaleData d O} {ω : O}

/-- The shifted triple. -/
def shT (ξ : ℝ) (K : NoiseKernel d) (w : TestNoise d) (p : Triple d) : Triple d :=
  (shiftNoise w.toL2 p.1, weylMet p.2.1 fun x => Real.exp (ξ * w.T K x), weylMet p.2.2 fun x => Real.exp (ξ * w.T K x))

theorem aemeasurable_shT (hA : IsScaleFamily K ξ A) (w : TestNoise d) : AEMeasurable (shT ξ K w) (A.law ω) := by
  have := hA.isProbabilityMeasure ω
  obtain ⟨u, -, hu0⟩ := exists_low_ne_zero d
  have hm : Measurable fun q : Triple d => q.1 u := (measurable_pi_apply _).comp measurable_fst
  refine aemeasurable_of_map (IsProbabilityMeasure.ne_zero _) fun b => ⟨_, hm (measurableSet_singleton (b.1 u)), rfl, ?_⟩
  have h := hA.cameronMartin ω w
  change (A.law ω).map (shT ξ K w) = _ at h
  rw [h]
  exact withDensity_absolutelyContinuous _ _ (noAtom (hA.noise ω) hu0 _)

theorem map_prod₀ {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] {c : Measure X} {μ : Measure Y} [SFinite c] [SFinite μ] {g : Y → Z} (hg : AEMeasurable g μ) :
    AEMeasurable (Prod.map (id : X → X) g) (c.prod μ) ∧ (c.prod μ).map (Prod.map id g) = c.prod (μ.map g) := by
  have h1 : Prod.map (id : X → X) g =ᵐ[c.prod μ] Prod.map id (hg.mk g) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hg.ae_eq_mk] with p hp
    exact Prod.ext rfl hp
  refine ⟨⟨_, measurable_id.prodMap hg.measurable_mk, h1⟩, ?_⟩
  rw [Measure.map_congr h1, Measure.map_congr hg.ae_eq_mk, ← Measure.map_prod_map _ _ measurable_id hg.measurable_mk, Measure.map_id]

/-- The Cameron-Martin formula for windows. -/
theorem map_window (hA : IsScaleFamily K ξ A) (V : A.Field K ω) (b : ℕ) (w : TestNoise d) :
    AEMeasurable (Prod.map id (shT ξ K w)) (V.windowLaw b) ∧ (V.windowLaw b).map (Prod.map id (shT ξ K w)) = (V.windowLaw b).withDensity fun p => cmDensity w.toL2 p.2.1 := by
  have := hA.isProbabilityMeasure ω
  have hs := aemeasurable_shT (ω := ω) hA w
  have hm : Measurable fun p : Triple d => cmDensity w.toL2 p.1 := (measurable_cmDensity w.toL2).comp measurable_fst
  have h := hA.cameronMartin ω w
  change (A.law ω).map (shT ξ K w) = _ at h
  have : SFinite ((A.law ω).map (shT ξ K w)) := inferInstance
  have : SFinite ((A.law ω).withDensity fun p => cmDensity w.toL2 p.1) := h ▸ this
  obtain ⟨c, hc⟩ : ∃ c, c = (A.law ω).map (V.coarseC b) := ⟨_, rfl⟩
  have : IsFiniteMeasure c := hc ▸ inferInstance
  have e : V.windowLaw b = c.prod (A.law ω) := by rw [ScaleData.Field.windowLaw, hc]
  rw [e]
  refine ⟨(map_prod₀ hs).1, ?_⟩
  rw [(map_prod₀ hs).2, h, prod_withDensity_right₀ hm.aemeasurable]

/-- **Step 4.** The shift by `-∑ v_z` costs a constant factor. -/
theorem shift_window (hA : IsScaleFamily K ξ A) (V : A.Field K ω) (b : ℕ) {v : TestNoise d} (hv : ∀ p : ℝ × Space d, 1 ≤ p.1 → v.toFun p = 0) (hb : NonposCharge.IsBump (v.T K)) (j : ℕ)
    (W : Finset (Space d)) {K₁ : ℝ} {R : ExtMetric (Space d) → ExtMetric (Space d) → Prop} (hR : NullMeasurableSet {p | R (V.winD ξ p) (V.winE ξ p)} (V.windowLaw b)) :
    V.windowLaw b {p | R (discMet ξ (fS (v.T K) (twoPow (-(j : ℝ))) W) (V.winD ξ p)) (discMet ξ (fS (v.T K) (twoPow (-(j : ℝ))) W) (V.winE ξ p)) ∧ ∀ z ∈ W, |p.2.1 (vz v z j)| ≤ K₁} ≤
      ENNReal.ofReal (Real.exp (W.card * K₁ + (W.card * ‖v.toL2‖) ^ 2)) * V.windowLaw b {p | R (V.winD ξ p) (V.winE ξ p)} := by
  obtain ⟨w, hw, hT⟩ := exists_shift K hv j W
  obtain ⟨hm, hmap⟩ := map_window hA V b w
  have := isProbabilityMeasure_window hA V b
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = V.windowLaw b := ⟨_, rfl⟩
  rw [← hμ] at hR hm hmap this ⊢
  have hn : ‖w.toL2‖ ^ 2 ≤ (W.card * ‖v.toL2‖) ^ 2 := by
    rw [hw]; exact pow_le_pow_left₀ (norm_nonneg _) norm_shift_le 2
  let N : Set (C(Space d, ℝ) × Triple d) := {p | cmDensity w.toL2 p.2.1 ≤ ENNReal.ofReal (Real.exp (W.card * K₁ + (W.card * ‖v.toL2‖) ^ 2))}
  have hρ : Measurable fun p : C(Space d, ℝ) × Triple d => cmDensity w.toL2 p.2.1 := (measurable_cmDensity w.toL2).comp (measurable_fst.comp measurable_snd)
  have hN : MeasurableSet N := measurableSet_le hρ measurable_const
  obtain ⟨S, hS⟩ : ∃ S, S = {p | R (V.winD ξ p) (V.winE ξ p)} ∩ N := ⟨_, rfl⟩
  have hSm : NullMeasurableSet S μ := hS ▸ hR.inter hN.nullMeasurableSet
  have hSm' : NullMeasurableSet S (μ.map (Prod.map id (shT ξ K w))) := hmap ▸ hSm.mono_ac (withDensity_absolutelyContinuous _ _)
  have hlin : ∀ᵐ p ∂μ, p.2.1 w.toL2 = -∑ z ∈ W, p.2.1 (vz v z j) := by
    rw [hμ]
    refine ae_window hA V b (Q := fun p => p.1 w.toL2 = -∑ z ∈ W, p.1 (vz v z j)) ?_
    have h1 : ∀ W' : Finset (Space d), ∀ᵐ p ∂A.law ω, p.1 (∑ z ∈ W', vz v z j) = ∑ z ∈ W', p.1 (vz v z j) := fun W' => by
      classical
      induction W' using Finset.induction_on with
      | empty =>
        filter_upwards [(hA.noise ω).sub_ae 0 0] with p hp
        rw [sub_zero, sub_self] at hp
        simpa using hp
      | insert z W' hz ih =>
        filter_upwards [ih, (hA.noise ω).add_ae (vz v z j) (∑ z ∈ W', vz v z j)] with p h1 h2
        rw [Finset.sum_insert hz, Finset.sum_insert hz, h2, h1]
    filter_upwards [h1 W, (hA.noise ω).sub_ae 0 0, (hA.noise ω).sub_ae 0 (∑ z ∈ W, vz v z j)] with p h1 h2 h3
    rw [sub_zero, sub_self] at h2
    rw [zero_sub, h2, zero_sub] at h3
    rw [hw, h3, h1]
  calc _ ≤ μ (Prod.map id (shT ξ K w) ⁻¹' S) := by
        refine measure_mono_ae ?_
        filter_upwards [hlin, hμ ▸ ae_window hA V b (hA.regular ω)] with p h1 h2 h3
        have hf : Continuous (fS (v.T K) (twoPow (-(j : ℝ))) W) := (isWt_fS hb W).cont
        have ew : ∀ X : ExtMetric (Space d), IsLocallyRegular X → tiltMet ξ p.1 (weylMet X fun x => Real.exp (ξ * w.T K x)) = discMet ξ (fS (v.T K) (twoPow (-(j : ℝ))) W) (tiltMet ξ p.1 X) := fun X hX => by
          rw [disc_tilt hf p.1.continuous hX, discMet]
          congr 2; funext x; rw [hT x]; congr 1; ring
        rw [hS]
        refine ⟨?_, ?_⟩
        · change R (tiltMet ξ p.1 (weylMet p.2.2.1 fun x => Real.exp (ξ * w.T K x))) (tiltMet ξ p.1 (weylMet p.2.2.2 fun x => Real.exp (ξ * w.T K x)))
          rw [ew _ h2.1, ew _ h2.2]
          exact h3.1
        · change ENNReal.ofReal (Real.exp (p.2.1 w.toL2 + ⟪w.toL2, w.toL2⟫ - ‖w.toL2‖ ^ 2 / 2)) ≤ _
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
          have h4 : -∑ z ∈ W, p.2.1 (vz v z j) ≤ W.card * K₁ := by
            rw [← Finset.sum_neg_distrib]
            refine (Finset.sum_le_sum fun z hz => (neg_le_abs _).trans (h3.2 z hz)).trans ?_
            rw [Finset.sum_const, nsmul_eq_mul]
          rw [h1, real_inner_self_eq_norm_sq]
          have := sq_nonneg ‖w.toL2‖
          linarith
    _ = μ.withDensity (fun p => cmDensity w.toL2 p.2.1) S := by rw [← hmap, Measure.map_apply₀ hm hSm']
    _ = ∫⁻ p in S, cmDensity w.toL2 p.2.1 ∂μ := withDensity_apply₀ _ hSm
    _ ≤ ∫⁻ _ in S, ENNReal.ofReal (Real.exp (W.card * K₁ + (W.card * ‖v.toL2‖) ^ 2)) ∂μ := by
        refine lintegral_mono_ae ((ae_restrict_iff'₀ hSm).2 (Eventually.of_forall fun p hp => ?_))
        rw [hS] at hp
        exact hp.2
    _ = ENNReal.ofReal (Real.exp (W.card * K₁ + (W.card * ‖v.toL2‖) ^ 2)) * μ S := setLIntegral_const _ _
    _ ≤ _ := mul_le_mul' le_rfl (measure_mono (hS ▸ inter_subset_left))

end NonposCharge.Proofs.Cnt
