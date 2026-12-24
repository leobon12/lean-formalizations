import ChargeContinuity.A2Main
import ChargeContinuity.CanHiChaosPos
import NonposCharge.Proofs.S16TilBase

/-!
# `StC10`, the change of measure for two points at finite depth

* `lintegral_tilt_Hfine`: Cameron–Martin for the distribution `X = S.Hfine`: the density `exp(W(v) - ‖v‖²/2)` shifts `X` by the continuous function `∫ K_t(x-y) v`.
* `lintegral_two_dens`: two densities of the chaos, at the points `z`, `z'`, with starting depths `k`, `k'` and `m`, `n` further levels, are the shift of `X` by `shf` and a factor `exp(β² Cov)`.
* `inner_le`: the covariance is `≤ log(2R) + |log δ|` for `|z - z'| ≥ δ`.
* `shf_eq`: away from `z` and `z'` the shift is `-β(C_{X_k}(x,z) + C_{X_{k'}}(x,z'))`, the function in the weight `W_β`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup IsKernelRadius bandKer)
open NonposCharge.Proofs
open HigherDimLQGMetric (ofCont)
open HigherDimLFPP (bandVec)
open scoped Distributions ENNReal NNReal RealInnerProductSpace

namespace ChargeContinuity.C10

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- the change of `X` as a continuous function -/
def bmp (K : NoiseKernel d) {v : WhiteNoiseIndex d} {a b R : ℝ} (hv : Noi.IsBoxed v a b R) : C(Space d, ℝ) := ⟨Noi.bump K (Ioo 0 1) v, (Noi.contDiff_bump_below K hv 1).continuous⟩

/-- **Cameron–Martin for `X`.** -/
theorem lintegral_tilt_Hfine (S : Setup K P) {v : WhiteNoiseIndex d} {a b R : ℝ} (hv : Noi.IsBoxed v a b R) {G : Distr d → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (S.W v ω - ‖v‖ ^ 2 / 2)) * G (S.Hfine ω) ∂P = ∫⁻ ω, G (addF (S.Hfine ω) (bmp K hv)) ∂P := by
  set ρ : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (S.W v ω - ‖v‖ ^ 2 / 2)) with hρ
  have hρm : Measurable ρ := (((S.whiteNoise.measurable v).sub_const _).exp).ennreal_ofReal
  have hQ : HigherDimLFPP.IsWhiteNoise (P.withDensity ρ) fun u ω => S.W u ω + ⟪-v, u⟫ := by
    have h := NonposCharge.isWhiteNoise_shift S.whiteNoise (-v)
    have e : (fun ω => NonposCharge.cmDensity (- -v) fun u => S.W u ω) = ρ := by
      funext ω; simp only [neg_neg, hρ]; rfl
    rwa [e] at h
  obtain ⟨S', hS'⟩ := Setup.exists_setup hQ K
  have hac : P.withDensity ρ ≪ P := withDensity_absolutelyContinuous _ _
  have hae : S.Hfine =ᵐ[P.withDensity ρ] fun ω => S'.Hfine ω + ofCont (bmp K hv) := by
    refine ae_eq_distribution fun φ => ?_
    filter_upwards [hac.ae_eq (S.fine.ae_pairing φ), S'.fine.ae_pairing φ] with ω h1 h2
    change _ = S'.Hfine ω φ + ofCont (bmp K hv) φ
    rw [h1, h2, hS', HigherDimLQGMetric.ofCont_apply]
    have h3 := Noi.inner_fineVector K hv ⟨1, zero_lt_one⟩ φ
    have h4 : ∫ x, φ x * bmp K hv x = ⟪PositiveQMetric.fineVector K ⟨1, zero_lt_one⟩ φ, v⟫ := h3.symm
    rw [h4, real_inner_comm]
    change _ = S.W _ ω + ⟪-v, _⟫ + _
    rw [inner_neg_left]; ring
  have hadd : Measurable fun g : Distr d => g + ofCont (bmp K hv) := measurable_id.add_const _
  calc _ = ∫⁻ ω, G (S.Hfine ω) ∂(P.withDensity ρ) := (lintegral_withDensity_eq_lintegral_mul P hρm (hG.comp S.fine.measurable)).symm
    _ = ∫⁻ ω, G (S'.Hfine ω + ofCont (bmp K hv)) ∂(P.withDensity ρ) := lintegral_congr_ae (hae.mono fun ω h => congrArg G h)
    _ = ∫⁻ g, G (g + ofCont (bmp K hv)) ∂((P.withDensity ρ).map S'.Hfine) := (lintegral_map (hG.comp hadd) S'.fine.measurable).symm
    _ = ∫⁻ g, G (g + ofCont (bmp K hv)) ∂(P.map S.Hfine) := by rw [A2.map_Hfine_eq S' S]
    _ = _ := lintegral_map (hG.comp hadd) S.fine.measurable

/-! ### Two bands -/

omit [NeZero d] in
/-- a band kernel has bounded support -/
theorem exists_boxed_bandVec (K : NoiseKernel d) {a b : ℝ} (ha : 0 < a) (z : Space d) : ∃ R, Noi.IsBoxed (bandVec K.1 a b z) a b R := by
  obtain ⟨c, hc⟩ := exists_isKernelRadius K
  refine ⟨‖z‖ + c * b, ha, ?_⟩
  filter_upwards [HigherDimLFPP.coeFn_bandVec K.2 ha b z] with p h1 h2
  rw [h1, HigherDimLFPP.bandKernel]
  by_cases h3 : p.1 ∈ Ioo a b
  · rw [indicator_of_mem h3]
    refine Noi.scaleKernel_eq_zero hc (ha.trans h3.1) (lt_of_not_ge fun h4 => h2 ⟨Ioo_subset_Icc_self h3, ?_⟩)
    have h5 := norm_sub_norm_le p.2 z
    rw [norm_sub_rev] at h5
    have h6 := mul_le_mul_of_nonneg_left h3.2.le (one_pos.trans_le hc.1).le
    linarith
  · rw [indicator_of_notMem h3]

omit [NeZero d] in
theorem boxed_comb {u v : WhiteNoiseIndex d} {a b R a' b' R' : ℝ} (hu : Noi.IsBoxed u a b R) (hv : Noi.IsBoxed v a' b' R') (c : ℝ) :
    Noi.IsBoxed (c • (u + v)) (min a a') (max b b') (max R R') := by
  have h1 := hu.mono (lt_min hu.pos hv.pos) (min_le_left _ _) (le_max_left b b') (le_max_left R R')
  have h2 := hv.mono (lt_min hu.pos hv.pos) (min_le_right _ _) (le_max_right b b') (le_max_right R R')
  refine ⟨h1.pos, ?_⟩
  filter_upwards [h1.supp, h2.supp, Lp.coeFn_smul c (u + v), Lp.coeFn_add u v] with p a1 a2 a3 a4 h
  rw [a3, Pi.smul_apply, a4, Pi.add_apply, a1 h, a2 h, add_zero, smul_zero]

/-- the shift of the noise -/
def vv (K : NoiseKernel d) (β : ℝ) (k k' m n : ℕ) (z z' : Space d) : WhiteNoiseIndex d := (-β) • (bandKer K k (k + m) z + bandKer K k' (k' + n) z')

omit [NeZero d] in
theorem exists_boxed_vv (K : NoiseKernel d) (β : ℝ) (k k' m n : ℕ) (z z' : Space d) : ∃ a b R, Noi.IsBoxed (vv K β k k' m n z z') a b R := by
  obtain ⟨R, h⟩ := exists_boxed_bandVec K (b := (2 : ℝ) ^ (-(k : ℝ))) (scale_pos (-(k + m : ℝ))) z
  obtain ⟨R', h'⟩ := exists_boxed_bandVec K (b := (2 : ℝ) ^ (-(k' : ℝ))) (scale_pos (-(k' + n : ℝ))) z'
  exact ⟨_, _, _, boxed_comb h h' (-β)⟩

/-- **the shift of `X`** -/
def shf (K : NoiseKernel d) (β : ℝ) (k k' m n : ℕ) (z z' : Space d) : C(Space d, ℝ) := bmp K (exists_boxed_vv K β k k' m n z z').choose_spec.choose_spec.choose_spec

/-- the covariance of the two bands -/
def cv (K : NoiseKernel d) (k k' m n : ℕ) (z z' : Space d) : ℝ := ⟪bandKer K k (k + m) z, bandKer K k' (k' + n) z'⟫

/-- **Two densities at finite depth.** -/
theorem lintegral_two_dens (S : Setup K P) (β : ℝ) (k k' m n : ℕ) (z z' : Space d) {G : Distr d → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, ENNReal.ofReal (CanHi.densR S β k m z ω) * ENNReal.ofReal (CanHi.densR S β k' n z' ω) * G (S.Hfine ω) ∂P =
      ENNReal.ofReal (Real.exp (β ^ 2 * cv K k k' m n z z')) * ∫⁻ ω, G (addF (S.Hfine ω) (shf K β k k' m n z z')) ∂P := by
  have hb := (exists_boxed_vv K β k k' m n z z').choose_spec.choose_spec.choose_spec
  rw [shf, ← lintegral_tilt_Hfine S hb hG, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hW := S.whiteNoise
  refine lintegral_congr_ae ?_
  filter_upwards [(S.band_le (CanHi.le_add_nat (k : ℝ) m)).ae_eq z, (S.band_le (CanHi.le_add_nat (k' : ℝ) n)).ae_eq z', hW.add_ae (bandKer K k (k + m) z) (bandKer K k' (k' + n) z'),
    hW.smul_ae (-β) (bandKer K k (k + m) z + bandKer K k' (k' + n) z')] with ω h1 h2 h3 h4
  rw [← mul_assoc, CanHi.densR, CanHi.densR, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add]
  congr 3
  have n1 : ‖bandKer K k (k + m) z‖ ^ 2 = m * Real.log 2 := by
    rw [norm_bandKer K (CanHi.le_add_nat (k : ℝ) m), Real.sq_sqrt (mul_nonneg (by simp) (Real.log_nonneg one_le_two))]; ring
  have n2 : ‖bandKer K k' (k' + n) z'‖ ^ 2 = n * Real.log 2 := by
    rw [norm_bandKer K (CanHi.le_add_nat (k' : ℝ) n), Real.sq_sqrt (mul_nonneg (by simp) (Real.log_nonneg one_le_two))]; ring
  rw [vv, h4, h3, h1, h2, norm_smul, mul_pow, norm_add_sq_real, n1, n2, Real.norm_eq_abs, sq_abs, cv]
  ring

/-! ### The covariance and the shift -/

/-- **The covariance of the two bands is bounded, uniformly in the depths.** -/
theorem cv_le (S : Setup K P) {R : ℝ} (hR : IsKernelRadius K R) {δ : ℝ} (hδ : 0 < δ) (k k' m n : ℕ) {z z' : Space d} (h : δ ≤ ‖z - z'‖) :
    cv K k k' m n z z' ≤ Real.log (2 * R) + |Real.log δ| := by
  have e1 : max ((2 : ℝ) ^ (-(k + m : ℝ))) ((2 : ℝ) ^ (-(k' + n : ℝ))) = (2 : ℝ) ^ (-(min (k + m : ℝ) (k' + n))) := by
    rcases le_total (k + m : ℝ) (k' + n) with h1 | h1
    · rw [min_eq_left h1, max_eq_left (scale_le h1)]
    · rw [min_eq_right h1, max_eq_right (scale_le h1)]
  have e2 : min ((2 : ℝ) ^ (-(k : ℝ))) ((2 : ℝ) ^ (-(k' : ℝ))) = (2 : ℝ) ^ (-(max (k : ℝ) k')) := by
    rcases le_total (k : ℝ) k' with h1 | h1
    · rw [max_eq_right h1, min_eq_right (scale_le h1)]
    · rw [max_eq_left h1, min_eq_left (scale_le h1)]
  rw [cv, HigherDimLFPP.inner_bandVec K.2 (scale_pos _) (scale_pos _), e1, e2]
  rcases le_total (max (k : ℝ) k') (min (k + m : ℝ) (k' + n)) with h1 | h1
  · have h2 := bandCov_le_of_dist hR S hδ (le_max_of_le_left k.cast_nonneg) h1 h
    rwa [S.bandCov_eq_inner h1, HigherDimLFPP.inner_bandVec K.2 (scale_pos _) (scale_pos _), max_self, min_self] at h2
  · rw [Ioo_eq_empty (not_lt.2 (scale_le h1)), setIntegral_empty]
    exact add_nonneg (Real.log_nonneg (by linarith [hR.1])) (abs_nonneg _)

omit [NeZero d] in
/-- the scales below `|v|/(2R)` do not act -/
theorem covInt_zero_eq {R : ℝ} (hR : IsKernelRadius K R) {v : Space d} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hv : 2 * R * a ≤ ‖v‖) : covInt K v 0 b = covInt K v a b := by
  have h0 : ∀ u ∈ uIcc (0 : ℝ) a, kernelCovariance K (u⁻¹ • v) / u = 0 := fun u hu => by
    rw [uIcc_of_le ha.le] at hu
    rcases hu.1.eq_or_lt with rfl | hu0
    · rw [div_zero]
    rw [kernelCovariance_eq_zero hR, zero_div]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hu0.le), inv_mul_eq_div, le_div_iff₀ hu0]
    exact (mul_le_mul_of_nonneg_left hu.2 (by linarith [hR.1])).trans hv
  have hi : IntervalIntegrable (fun u => kernelCovariance K (u⁻¹ • v) / u) volume 0 a :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr fun u hu => (h0 u (uIoc_subset_uIcc hu)).symm
  rw [covInt, ← intervalIntegral.integral_add_adjacent_intervals hi (covInt_integrable K v ha hab), intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) h0,
    intervalIntegral.integral_zero, zero_add]; rfl

omit [NeZero d] in
/-- one band: the shift of `X` by the band kernel at `z` -/
theorem inner_band_one (K : NoiseKernel d) {a : ℝ} (ha : 0 < a) (k m : ℕ) (hk : a ≤ (2 : ℝ) ^ (-(k + m : ℝ))) (x z : Space d) :
    ⟪bandVec K.1 a 1 x, bandKer K k (k + m) z⟫ = covInt K (x - z) ((2 : ℝ) ^ (-(k + m : ℝ))) ((2 : ℝ) ^ (-(k : ℝ))) := by
  have h1 : (2 : ℝ) ^ (-(k : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by simp)
  rw [covInt_eq_inner K x z (scale_pos _) (scale_le (CanHi.le_add_nat (k : ℝ) m)), HigherDimLFPP.inner_bandVec K.2 ha (scale_pos _), HigherDimLFPP.inner_bandVec K.2 (scale_pos _) (scale_pos _),
    max_eq_right hk, min_eq_right h1, max_self, min_self]

omit [NeZero d] in
/-- **The shift away from the two points.** -/
theorem shf_eq {R : ℝ} (hR : IsKernelRadius K R) (β : ℝ) (k k' m n : ℕ) {x z z' : Space d} (h : 2 * R * (2 : ℝ) ^ (-(k + m : ℝ)) ≤ ‖x - z‖) (h' : 2 * R * (2 : ℝ) ^ (-(k' + n : ℝ)) ≤ ‖x - z'‖) :
    shf K β k k' m n z z' x = -β * (covInt K (x - z) 0 ((2 : ℝ) ^ (-(k : ℝ))) + covInt K (x - z') 0 ((2 : ℝ) ^ (-(k' : ℝ)))) := by
  have hb := (exists_boxed_vv K β k k' m n z z').choose_spec.choose_spec.choose_spec
  set a := min (exists_boxed_vv K β k k' m n z z').choose (min ((2 : ℝ) ^ (-(k + m : ℝ))) ((2 : ℝ) ^ (-(k' + n : ℝ))))
  have ha : 0 < a := lt_min hb.pos (lt_min (scale_pos _) (scale_pos _))
  have hb' := hb.mono ha (min_le_left _ _) le_rfl le_rfl
  change Noi.bump K (Ioo 0 1) (vv K β k k' m n z z') x = _
  rw [Noi.bump_below_eq K hb' 1 x, vv, inner_smul_right, inner_add_right, inner_band_one K ha k m ((min_le_right _ _).trans (min_le_left _ _)),
    inner_band_one K ha k' n ((min_le_right _ _).trans (min_le_right _ _)), covInt_zero_eq hR (scale_pos _) (scale_le (CanHi.le_add_nat (k : ℝ) m)) h,
    covInt_zero_eq hR (scale_pos _) (scale_le (CanHi.le_add_nat (k' : ℝ) n)) h']

end ChargeContinuity.C10
