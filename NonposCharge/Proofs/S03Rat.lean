import NonposCharge.Proofs.S02IndLocal
import NonposCharge.Proofs.S02BandNoise
import NonposCharge.Proofs.S02Ind
import NonposCharge.Proofs.S02Lip
import HigherDimLFPP.Lower.Lemma53WN

/-!
# Lemma 3.1 (`lem:upratio`): the upper ratio of the crossing normalizer

`H_{s+u} = H_s + H_{s,s+u}` with independent summands. For a fixed function `f` the mean of `D_{f + H_{s,s+u}}(A,B)` is at most `2^{ξ²u/2} D_f(A,B)`:
this holds for the length of every fixed path (Tonelli), hence for the infimum. So no measurable choice of a path is needed. Then Jensen's inequality for
`x ↦ x⁻¹` for fixed `H_s = f`, and integration over `f`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

/-- Jensen's inequality for `x ↦ x⁻¹` on `(0,∞)`. -/
theorem inv_lintegral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ≥0∞}
    (hX : Measurable X) (h0 : ∀ ω, X ω ≠ 0) (h1 : ∀ ω, X ω ≠ ∞) : (∫⁻ ω, X ω ∂P)⁻¹ ≤ ∫⁻ ω, (X ω)⁻¹ ∂P := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two
    (hX.pow_const (1 / 2 : ℝ)).aemeasurable (hX.inv.pow_const (1 / 2 : ℝ)).aemeasurable
  have e1 : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = x := fun x => by
    rw [← ENNReal.rpow_mul]; norm_num
  have e2 : ∀ ω, X ω ^ (1 / 2 : ℝ) * (X ω)⁻¹ ^ (1 / 2 : ℝ) = 1 := fun ω => by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_inv_cancel (h0 ω) (h1 ω), ENNReal.one_rpow]
  simp only [Pi.mul_apply, Pi.inv_apply, e1, e2, lintegral_const, measure_univ, mul_one] at h
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)] at h
  have h2 := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 2)
  rw [ENNReal.one_rpow, e1] at h2
  rwa [ENNReal.inv_le_iff_le_mul (fun hb ha => by simp [hb, ha] at h2) (fun ha hb => by simp [hb, ha] at h2)]

section
variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `E e^{ξ H_{s,t}(x)} = 2^{ξ²(t-s)/2}`. -/
theorem lintegral_exp_band (S : Setup K P) (ξ : ℝ) {s t : ℝ} (hst : s ≤ t) (x : Space d) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (ξ * S.H s t x ω)) ∂P = ENNReal.ofReal ((2 : ℝ) ^ (ξ ^ 2 * (t - s) / 2)) := by
  have hc : (fun ω => ENNReal.ofReal (Real.exp (ξ * S.H s t x ω))) =ᵐ[P]
      fun ω => ENNReal.ofReal (Real.exp (ξ * S.W (bandKer K s t x) ω)) := by
    filter_upwards [(S.band_le hst).ae_eq x] with ω h
    rw [h]
  rw [lintegral_congr_ae hc, ← ofReal_integral_eq_lintegral_ofReal (HigherDimLFPP.Lower.integrable_exp_W S.whiteNoise _ ξ)
    (ae_of_all _ fun _ => (Real.exp_pos _).le), HigherDimLFPP.Lower.integral_exp_W S.whiteNoise, norm_bandKer K hst,
    Real.sq_sqrt (mul_nonneg (sub_nonneg.2 hst) (Real.log_nonneg one_le_two)), Real.rpow_def_of_pos two_pos]
  congr 2; ring

/-- The mean length of a fixed path in the field `f + H_{s,t}`. -/
theorem lintegral_weightedLength_add (S : Setup K P) (ξ : ℝ) {s t : ℝ} (hst : s ≤ t) {f : Space d → ℝ} (hf : Continuous f)
    {Q : ℝ → Space d} (hQ : ContinuousOn Q (Icc 0 1)) :
    ∫⁻ ω, weightedLength ξ (fun x => f x + S.H s t x ω) Q ∂P =
      ENNReal.ofReal ((2 : ℝ) ^ (ξ ^ 2 * (t - s) / 2)) * weightedLength ξ f Q := by
  have := S.isProbabilityMeasure
  set c : ℝ → ℝ := fun t => projIcc (0 : ℝ) 1 zero_le_one t with hcdef
  have hcc : Continuous c := continuous_subtype_val.comp continuous_projIcc
  have hQc : Continuous fun t => Q (c t) := hQ.comp_continuous hcc fun t => (projIcc _ _ _ t).2
  have hH : Measurable (Function.uncurry fun (r : ℝ) (ω : Ω) => S.H s t (Q (c r)) ω) :=
    measurable_uncurry_of_continuous_of_measurable (fun ω => (S.continuous_H hst ω).comp hQc) fun r => S.measurable_H hst _
  have heq : ∀ ω, weightedLength ξ (fun x => f x + S.H s t x ω) Q = ∫⁻ r in Icc (0 : ℝ) 1,
      ENNReal.ofReal (Real.exp (ξ * f (Q (c r))) * ‖deriv Q r‖) * ENNReal.ofReal (Real.exp (ξ * S.H s t (Q (c r)) ω)) :=
    fun ω => setLIntegral_congr_fun measurableSet_Icc fun r hr => by
      simp only [hcdef, projIcc_of_mem zero_le_one hr]
      rw [← ENNReal.ofReal_mul (by positivity), mul_add, Real.exp_add]
      congr 1; ring
  have hg : Measurable fun r => ENNReal.ofReal (Real.exp (ξ * f (Q (c r))) * ‖deriv Q r‖) :=
    ((((hf.comp hQc).measurable.const_mul ξ).exp).mul (measurable_deriv Q).norm).ennreal_ofReal
  have hF : Measurable fun p : Ω × ℝ => ENNReal.ofReal (Real.exp (ξ * f (Q (c p.2))) * ‖deriv Q p.2‖) *
      ENNReal.ofReal (Real.exp (ξ * S.H s t (Q (c p.2)) p.1)) :=
    (hg.comp measurable_snd).mul (((hH.comp measurable_swap).const_mul ξ).exp).ennreal_ofReal
  simp only [heq]
  rw [lintegral_lintegral_swap hF.aemeasurable]
  have hin : ∀ r, ∫⁻ ω, ENNReal.ofReal (Real.exp (ξ * f (Q (c r))) * ‖deriv Q r‖) *
      ENNReal.ofReal (Real.exp (ξ * S.H s t (Q (c r)) ω)) ∂P =
      ENNReal.ofReal ((2 : ℝ) ^ (ξ ^ 2 * (t - s) / 2)) * ENNReal.ofReal (Real.exp (ξ * f (Q (c r))) * ‖deriv Q r‖) := fun r => by
    rw [lintegral_const_mul _ (((S.measurable_H hst _).const_mul ξ).exp).ennreal_ofReal, lintegral_exp_band S ξ hst, mul_comm]
  simp only [hin]
  rw [lintegral_const_mul _ hg]
  congr 1
  exact setLIntegral_congr_fun measurableSet_Icc fun r hr => by simp only [hcdef, projIcc_of_mem zero_le_one hr]

/-- `E D_{f + H_{s,t}}(A,B;U) ≤ 2^{ξ²(t-s)/2} D_f(A,B;U)` for a deterministic continuous `f`. -/
theorem lintegral_setDistance_add_le (S : Setup K P) (ξ : ℝ) {s t : ℝ} (hst : s ≤ t) {f : Space d → ℝ} (hf : Continuous f)
    (U A B : Set (Space d)) :
    ∫⁻ ω, weightedSetDistanceIn ξ (fun x => f x + S.H s t x ω) U A B ∂P ≤
      ENNReal.ofReal ((2 : ℝ) ^ (ξ ^ 2 * (t - s) / 2)) * weightedSetDistanceIn ξ f U A B := by
  have h0 : ENNReal.ofReal ((2 : ℝ) ^ (ξ ^ 2 * (t - s) / 2)) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos two_pos _)).ne'
  have hr : weightedSetDistanceIn ξ f U A B = ⨅ p : A × B, ⨅ γ : {γ : ℝ → Space d // HigherDimLFPP.IsPcwC1Path γ p.1 p.2 ∧ MapsTo γ (Icc 0 1) U},
      weightedLength ξ f γ.1 := rfl
  simp only [hr, ENNReal.mul_iInf_of_ne h0 ENNReal.ofReal_ne_top]
  refine le_iInf fun p => le_iInf fun γ => ?_
  rw [← lintegral_weightedLength_add S ξ hst hf γ.2.1.continuousOn]
  refine lintegral_mono fun ω => (weightedSetDistanceIn_le ξ _ p.1.2 p.2.2).trans ?_
  exact iInf_le (fun γ : {γ : ℝ → Space d // HigherDimLFPP.IsPcwC1Path γ p.1 p.2 ∧ MapsTo γ (Icc 0 1) U} =>
    weightedLength ξ (fun x => f x + S.H s t x ω) γ.1) γ

/-- `H_{r,t} = H_{r,s} + H_{s,t}` almost surely, at all points; `r ≤ s ≤ t`. -/
theorem ae_band_add (S : Setup K P) {r s t : ℝ} (hrs : r ≤ s) (hst : s ≤ t) :
    ∀ᵐ ω ∂P, ∀ x, S.H r t x ω = S.H r s x ω + S.H s t x ω := by
  have h2 : ∀ q : ℝ, (0 : ℝ) < (2 : ℝ) ^ q := fun q => Real.rpow_pos_of_pos two_pos _
  have hle : ∀ {p q : ℝ}, p ≤ q → (2 : ℝ) ^ (-q) ≤ (2 : ℝ) ^ (-p) := fun h =>
    Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg h)
  refine ae_forall_eq_of_continuous (S.continuous_H (hrs.trans hst)) (fun ω => (S.continuous_H hrs ω).add (S.continuous_H hst ω)) fun x => ?_
  filter_upwards [(S.band_le (hrs.trans hst)).ae_eq x, (S.band_le hrs).ae_eq x, (S.band_le hst).ae_eq x,
    S.whiteNoise.bandVec_add_ae K.2 (h2 (-t)) (hle hst) (hle hrs) x] with ω h3 h4 h5 h6
  rw [h3, h4, h5, h6, add_comm]

/-- `H_{r,s}` and `H_{s,t}` are independent as random continuous functions; `r ≤ s ≤ t`. -/
theorem indepFun_bandC (S : Setup K P) {r s t : ℝ} (hrs : r ≤ s) (hst : s ≤ t) :
    IndepFun (S.bandC r s) (S.bandC s t) P := by
  obtain ⟨R, hR⟩ : ∃ R, IsKernelRadius K R := by
    obtain ⟨ρ, -, hρ⟩ := K.2.exists_radius
    exact ⟨max ρ 1, le_max_right _ _, fun v hv => hρ v ((le_max_left _ _).trans hv.le)⟩
  let E : Bool → Set (ℝ × Space d) := fun b => cond b
    (noiseBox univ (R * (2 : ℝ) ^ (-r)) ((2 : ℝ) ^ (-s)) ((2 : ℝ) ^ (-r)))
    (noiseBox univ (R * (2 : ℝ) ^ (-s)) ((2 : ℝ) ^ (-t)) ((2 : ℝ) ^ (-s)))
  have hdis : Disjoint (E true) (E false) :=
    disjoint_left.2 fun p h1 h2 => (h1.1.1.trans_le h2.1.2).false
  have hE : Pairwise fun i j => Disjoint (E i) (E j) := by
    rintro (_ | _) (_ | _) h
    · exact absurd rfl h
    · exact hdis.symm
    · exact hdis
    · exact absurd rfl h
  have hind := (iIndep_noiseBlockSigma S.whiteNoise E hE).indep (show true ≠ false by decide)
  have hm : ∀ {p q : ℝ}, p ≤ q → Measurable[noiseBlockSigma P S.W (noiseBox univ (R * (2 : ℝ) ^ (-p)) ((2 : ℝ) ^ (-q)) ((2 : ℝ) ^ (-p)))]
      (S.bandC p q) := fun {p q} hpq => by
    refine (@ContinuousMap.measurable_iff_eval (Space d) ℝ _ _ _ _ _ _ _ _ Ω (noiseBlockSigma P S.W _) _).2 fun x => ?_
    rw [show (fun ω => S.bandC p q ω x) = S.H p q x from funext fun ω => S.bandC_apply hpq ω x]
    exact measurable_noiseBlockSigma (S.measurable_H hpq x) (bandKer_supported hR (mem_univ x) p q) ((S.band_le hpq).ae_eq x)
  rw [IndepFun_iff_Indep]
  exact indep_of_indep_of_le_left (indep_of_indep_of_le_right hind (hm hst).comap_le) (hm hrs).comap_le

/-- `E[T_s⁻¹] ≤ 2^{ξ²u/2} E[T_{s+u}⁻¹]`. -/
theorem lintegral_inv_T_le (S : Setup K P) (ξ : ℝ) (s u : ℝ≥0) :
    ∫⁻ ω, (S.T ξ s ω)⁻¹ ∂P ≤ ENNReal.ofReal ((2 : ℝ) ^ (ξ ^ 2 * u / 2)) * ∫⁻ ω, (S.T ξ (s + u) ω)⁻¹ ∂P := by
  have := S.isProbabilityMeasure
  have hd0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hs : (0 : ℝ) ≤ s := s.2
  have hsu : (s : ℝ) ≤ (s : ℝ) + u := le_add_of_nonneg_right u.2
  set c := ENNReal.ofReal ((2 : ℝ) ^ (ξ ^ 2 * u / 2)) with hc
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos two_pos _)).ne'
  have hcT : c ≠ ∞ := ENNReal.ofReal_ne_top
  let F : C(Space d, ℝ) × C(Space d, ℝ) → ℝ≥0∞ := fun p => (crossing ξ (p.1 + p.2 : C(Space d, ℝ)))⁻¹
  have hF : Measurable F := ((measurable_crossing hd0 ξ).comp (continuous_fst.add continuous_snd).measurable).inv
  have hX := S.measurable_bandC 0 s
  have hY := S.measurable_bandC s (s + u)
  have h1 : ∫⁻ ω, (S.T ξ (s + u) ω)⁻¹ ∂P = ∫⁻ ω, F (S.bandC 0 s ω, S.bandC s (s + u) ω) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_band_add S hs hsu] with ω h
    have e : S.sharp (s + u) ω = S.bandC 0 s ω + S.bandC s (s + u) ω := ContinuousMap.ext fun x => by
      rw [ContinuousMap.add_apply, S.bandC_apply hs, S.bandC_apply hsu, ← h x, Setup.sharp_apply, NNReal.coe_add]
    simp only [F, Setup.T, e]
  have h2 : ∫⁻ ω, F (S.bandC 0 s ω, S.bandC s (s + u) ω) ∂P =
      ∫⁻ ω, ∫⁻ ω', F (S.bandC 0 s ω, S.bandC s (s + u) ω') ∂P ∂P := by
    have hp := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).1 (indepFun_bandC S hs hsu)
    rw [← lintegral_map (f := F) hF (hX.prodMk hY), hp, lintegral_prod _ hF.aemeasurable, lintegral_map hF.lintegral_prod_right' hX]
    exact lintegral_congr fun ω => lintegral_map (hF.comp measurable_prodMk_left) hY
  rw [h1, h2, ← lintegral_const_mul' _ _ hcT]
  refine lintegral_mono fun ω => ?_
  let X : Ω → ℝ≥0∞ := fun ω' => crossing ξ (S.bandC 0 s ω + S.bandC s (s + u) ω' : C(Space d, ℝ))
  have hXm : Measurable X := (measurable_crossing hd0 ξ).comp ((continuous_const.add continuous_id).measurable.comp hY)
  have hmean : ∫⁻ ω', X ω' ∂P ≤ c * S.T ξ s ω := by
    have h := lintegral_setDistance_add_le S ξ hsu (S.sharp s ω).continuous univ (lsph 0 1) (lsph 0 2)
    rw [add_sub_cancel_left] at h
    refine le_trans (le_of_eq (lintegral_congr fun ω' => ?_)) h
    have e : ((S.bandC 0 s ω + S.bandC s (s + u) ω' : C(Space d, ℝ)) : Space d → ℝ) =
        fun x => S.sharp s ω x + S.H s (s + u) x ω' := funext fun x => by
      rw [ContinuousMap.add_apply, S.bandC_apply hs, S.bandC_apply hsu, Setup.sharp_apply]
    simp only [X, crossing, e]
  have hJ := inv_lintegral_le (P := P) hXm (fun ω' => (crossing_pos hd0 ξ (ContinuousMap.continuous _)).ne')
    fun ω' => (crossing_lt_top hd0 ξ (ContinuousMap.continuous _)).ne
  calc (S.T ξ s ω)⁻¹ = c * (c * S.T ξ s ω)⁻¹ := by
        rw [ENNReal.mul_inv (Or.inl hc0) (Or.inl hcT), ← mul_assoc, ENNReal.mul_inv_cancel hc0 hcT, one_mul]
    _ ≤ c * ∫⁻ ω', (X ω')⁻¹ ∂P := by gcongr; exact (ENNReal.inv_le_inv.2 hmean).trans hJ

end

/-- **Lemma 3.1** (`lem:upratio`). -/
theorem normalizer_upper_ratio [NeZero d] (hd : 3 ≤ d) {K : NoiseKernel d} {ξ : ℝ} (hξ : 0 < ξ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) :
    (∀ t : ℝ≥0, 0 < (∫⁻ ω, (S.T ξ t ω)⁻¹ ∂P)⁻¹ ∧ (∫⁻ ω, (S.T ξ t ω)⁻¹ ∂P)⁻¹ < ∞ ∧ 0 < S.a ξ t) ∧
    ∀ s u : ℝ≥0, S.a ξ (s + u) ≤ (2 : ℝ) ^ (ξ ^ 2 * u / 2) * S.a ξ s := by
  refine ⟨fun t => ⟨ENNReal.inv_pos.2 (S.lintegral_inv_T_ne_top hξ t), ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 (S.lintegral_inv_T_ne_zero ξ t)),
    S.a_pos hξ t⟩, fun s u => ?_⟩
  have hc : (0 : ℝ) < (2 : ℝ) ^ (ξ ^ 2 * u / 2) := Real.rpow_pos_of_pos two_pos _
  have h := lintegral_inv_T_le S ξ s u
  rw [← S.ofReal_inv_a hξ, ← S.ofReal_inv_a hξ, ← ENNReal.ofReal_mul hc.le,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc.le (inv_nonneg.2 (S.a_pos hξ _).le))] at h
  have h1 := S.a_pos hξ s
  have h2 := S.a_pos hξ (s + u)
  rw [← div_eq_mul_inv, le_div_iff₀ h2, inv_mul_eq_div, div_le_iff₀ h1] at h
  exact h

end NonposCharge.Proofs
