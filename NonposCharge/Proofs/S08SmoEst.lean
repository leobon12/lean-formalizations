import NonposCharge.Proofs.S13ResEnv

/-!
# The `L²` estimate for Lemma 13.5 (`lem:smoothing`)

`‖tfun K φ‖² ≤ C (N² (1 + log (1/δ)) + A² δ)` if `|φ| ≤ A w` and `∫ |φ(z)| (1+|z|)^{1/4} dz ≤ N`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP (scaleKernel)
open scoped ENNReal

namespace NonposCharge.Proofs.S08Smo

open S13Res

variable {d : ℕ} [NeZero d] (K : NoiseKernel d)

omit [NeZero d] in
/-- The kernel at a point, scales in `(δ,1)`. -/
theorem lintegral_kap_mid {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) (z : Space d) :
    ∫⁻ p in {p : ℝ × Space d | δ < p.1 ∧ p.1 < 1}, ‖kap K z p‖ₑ ^ 2 = ENNReal.ofReal (Real.log (1 / δ)) := by
  have hB : MeasurableSet {p : ℝ × Space d | δ < p.1 ∧ p.1 < 1} :=
    (measurableSet_lt measurable_const measurable_fst).inter (measurableSet_lt measurable_fst measurable_const)
  have h2 : ENNReal.ofReal (‖HigherDimLFPP.bandVec K.1 δ 1 z‖ ^ 2) = ‖HigherDimLFPP.bandVec K.1 δ 1 z‖ₑ ^ 2 := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [← HigherDimLFPP.norm_bandVec_sq K.2 h0 h1 z, h2, Lp.enorm_def,
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num
  rw [← lintegral_indicator hB]
  refine lintegral_congr_ae ?_
  filter_upwards [HigherDimLFPP.coeFn_bandVec K.2 h0 1 z] with p hp
  rw [hp, HigherDimLFPP.bandKernel]
  by_cases h : p.1 ∈ Ioo δ 1
  · have h3 : p.1 ∈ Ioi (0 : ℝ) := h0.trans h.1
    have h4 : p.1 ∉ Ici (1 : ℝ) := fun h' => absurd (mem_Ici.1 h') (not_le.2 h.2)
    rw [indicator_of_mem (show p ∈ {p : ℝ × Space d | δ < p.1 ∧ p.1 < 1} from h), indicator_of_mem h, kap, indicator_of_mem h3,
      indicator_of_notMem h4, sub_zero]
  · rw [indicator_of_notMem (show p ∉ {p : ℝ × Space d | δ < p.1 ∧ p.1 < 1} from h), indicator_of_notMem h]
    simp

omit [NeZero d] in
theorem exists_kap_late : ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z : Space d,
    ∫⁻ p in {p : ℝ × Space d | δ < p.1}, ‖kap K z p‖ₑ ^ 2 ≤ ENNReal.ofReal ((C + Real.log (1 / δ)) * (1 + ‖z‖) ^ (1 / 4 : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := lintegral_kap_coarse_le K
  refine ⟨C, hC0, fun δ h0 h1 z => ?_⟩
  have hB : MeasurableSet {p : ℝ × Space d | 1 ≤ p.1} := measurableSet_le measurable_const measurable_fst
  have hl : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ h0]; linarith)
  have hw : 1 ≤ (1 + ‖z‖) ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith [norm_nonneg z]) (by norm_num)
  have hs : {p : ℝ × Space d | δ < p.1} ⊆ {p : ℝ × Space d | δ < p.1 ∧ p.1 < 1} ∪ {p : ℝ × Space d | 1 ≤ p.1} := by
    intro p hp
    rcases lt_or_ge p.1 1 with h | h
    · exact Or.inl ⟨hp, h⟩
    · exact Or.inr h
  refine (lintegral_mono_set hs).trans ((lintegral_union_le _ _ _).trans ?_)
  have h2 : ∫⁻ p in {p : ℝ × Space d | 1 ≤ p.1}, ‖kap K z p‖ₑ ^ 2 ≤ ENNReal.ofReal (C * (1 + ‖z‖) ^ (1 / 4 : ℝ)) := by
    refine le_trans (le_of_eq ?_) (hC z)
    rw [← lintegral_indicator hB]
    exact lintegral_congr fun p => rfl
  rw [lintegral_kap_mid K h0 h1]
  refine (add_le_add le_rfl h2).trans ?_
  rw [← ENNReal.ofReal_add hl (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith)

omit [NeZero d] in
theorem lintegral_tfun_late {C δ : ℝ} (hC0 : 0 ≤ C) (h1 : δ ≤ 1) (h0 : 0 < δ)
    (hC : ∀ z : Space d, ∫⁻ p in {p : ℝ × Space d | δ < p.1}, ‖kap K z p‖ₑ ^ 2 ≤ ENNReal.ofReal ((C + Real.log (1 / δ)) * (1 + ‖z‖) ^ (1 / 4 : ℝ)))
    {φ : Space d → ℝ} (hφ : Continuous φ) (hi : Integrable fun z => |φ z| * (1 + ‖z‖) ^ (1 / 4 : ℝ)) {N : ℝ}
    (hN : ∫ z, |φ z| * (1 + ‖z‖) ^ (1 / 4 : ℝ) ≤ N) :
    ∫⁻ p in {p : ℝ × Space d | δ < p.1}, ‖tfun K φ p‖ₑ ^ 2 ≤ ENNReal.ofReal (N ^ 2 * (C + Real.log (1 / δ))) := by
  have hl : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ h0]; linarith)
  have hN0 : 0 ≤ N := (integral_nonneg fun z => by positivity).trans hN
  have hw : Measurable fun z : Space d => ‖φ z‖ₑ := hφ.measurable.enorm
  have hk : Measurable fun q : (ℝ × Space d) × Space d => ‖kap K q.2 q.1‖ₑ :=
    ((measurable_kap K).comp (measurable_snd.prodMk measurable_fst)).enorm
  have hI : ∫⁻ z, ENNReal.ofReal (|φ z| * (1 + ‖z‖) ^ (1 / 4 : ℝ)) ≤ ENNReal.ofReal N := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun z => by positivity)]
    exact ENNReal.ofReal_le_ofReal hN
  have hW : ∫⁻ z, ‖φ z‖ₑ ≤ ENNReal.ofReal N := by
    refine (lintegral_mono fun z => ?_).trans hI
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_rpow (by linarith [norm_nonneg z]) (by norm_num)))
  have hWt : ∫⁻ z, ‖φ z‖ₑ ≠ ⊤ := (hW.trans_lt ENNReal.ofReal_lt_top).ne
  have h2 : ∀ p : ℝ × Space d, ‖tfun K φ p‖ₑ ^ 2 ≤ (∫⁻ z, ‖φ z‖ₑ) * ∫⁻ z, ‖φ z‖ₑ * ‖kap K z p‖ₑ ^ 2 := fun p => by
    refine (pow_le_pow_left' ((enorm_integral_le_lintegral_enorm _).trans (le_of_eq (lintegral_congr fun z => ?_))) 2).trans
      (lintegral_mul_sq_le hw (measurable_kap_left K p).enorm)
    rw [enorm_mul]
  refine (lintegral_mono fun p => h2 p).trans ?_
  rw [lintegral_const_mul' _ _ hWt, lintegral_lintegral_swap (((hw.comp measurable_snd).mul (hk.pow_const 2)).aemeasurable)]
  have h3 : ∀ z : Space d, ∫⁻ p in {p : ℝ × Space d | δ < p.1}, ‖φ z‖ₑ * ‖kap K z p‖ₑ ^ 2 ≤
      ENNReal.ofReal (C + Real.log (1 / δ)) * ENNReal.ofReal (|φ z| * (1 + ‖z‖) ^ (1 / 4 : ℝ)) := by
    intro z
    rw [lintegral_const_mul' _ _ enorm_ne_top, Real.enorm_eq_ofReal_abs]
    refine (mul_le_mul' le_rfl (hC z)).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  refine (mul_le_mul' hW ((lintegral_mono h3).trans (le_of_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)))).trans ?_
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl hI)).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hN0]
  congr 1; ring

omit [NeZero d] in
theorem tfun_early_le {C δ : ℝ} (hC : ∀ p : ℝ × Space d, p.1 < 1 → env K p ≤ (Ioo (0 : ℝ) 1).indicator (fun _ => C * wt p.2) p.1) (h1 : δ < 1)
    {φ : Space d → ℝ} {A : ℝ} (hA0 : 0 ≤ A) (hA : Adm φ A) (p : ℝ × Space d) (hp1 : p.1 ≤ δ) :
    ‖tfun K φ p‖ₑ ^ 2 ≤ (Ioc (0 : ℝ) δ).indicator (fun _ => ENNReal.ofReal (A ^ 2)) p.1 * ENNReal.ofReal ((C * wt p.2) ^ 2) := by
  have h3 := hC p (hp1.trans_lt h1)
  have h4 := (abs_tfun_le K hA p).trans (mul_le_mul_of_nonneg_left h3 hA0)
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
  by_cases h : 0 < p.1
  · rw [indicator_of_mem (show p.1 ∈ Ioo (0 : ℝ) 1 from ⟨h, hp1.trans_lt h1⟩)] at h4
    rw [indicator_of_mem (show p.1 ∈ Ioc (0 : ℝ) δ from ⟨h, hp1⟩), ← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) h4 2)
  · rw [indicator_of_notMem fun h' => h h'.1, mul_zero] at h4
    rw [le_antisymm h4 (abs_nonneg _)]; simp

omit [NeZero d] in
theorem lintegral_early (δ : ℝ) (B : ℝ≥0∞) {g : Space d → ℝ} (hg : Continuous g) :
    ∫⁻ p : ℝ × Space d, (Ioc (0 : ℝ) δ).indicator (fun _ => B) p.1 * ENNReal.ofReal (g p.2) =
      B * ENNReal.ofReal δ * ∫⁻ y, ENNReal.ofReal (g y) := by
  rw [Measure.volume_eq_prod, lintegral_prod_mul (f := (Ioc (0 : ℝ) δ).indicator fun _ => B)
    (g := fun y : Space d => ENNReal.ofReal (g y)) (measurable_const.indicator measurableSet_Ioc).aemeasurable
    hg.measurable.ennreal_ofReal.aemeasurable, lintegral_indicator measurableSet_Ioc, setLIntegral_const, Real.volume_Ioc, sub_zero]

theorem exists_tfun_early : ∃ C : ℝ, 0 ≤ C ∧ ∀ (δ : ℝ), 0 < δ → δ < 1 → ∀ (φ : Space d → ℝ) (A : ℝ), 0 ≤ A → Adm φ A →
    ∫⁻ p in {p : ℝ × Space d | δ < p.1}ᶜ, ‖tfun K φ p‖ₑ ^ 2 ≤ ENNReal.ofReal (C * (A ^ 2 * δ)) := by
  obtain ⟨C, hC⟩ := exists_env_fine_le K
  have hc : Continuous fun y : Space d => (C * wt y) ^ 2 := (continuous_const.mul continuous_wt).pow 2
  have hsq : Integrable fun y : Space d => (C * wt y) ^ 2 := by
    refine (integrable_wt.const_mul (C ^ 2)).mono' hc.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
    exact mul_le_mul_of_nonneg_left (by nlinarith [wt_pos y, wt_le_one y]) (sq_nonneg _)
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = ∫ y : Space d, (C * wt y) ^ 2 := ⟨_, rfl⟩
  have hI0 : 0 ≤ I := hI ▸ integral_nonneg fun y => sq_nonneg _
  have hI2 : ∫⁻ y : Space d, ENNReal.ofReal ((C * wt y) ^ 2) = ENNReal.ofReal I := by
    rw [hI, ofReal_integral_eq_lintegral_ofReal hsq (Eventually.of_forall fun y => sq_nonneg _)]
  refine ⟨I, hI0, fun δ h0 h1 φ A hA0 hA => ?_⟩
  have hB : MeasurableSet {p : ℝ × Space d | δ < p.1} := measurableSet_lt measurable_const measurable_fst
  refine (setLIntegral_mono' hB.compl fun p hp => tfun_early_le K hC h1 hA0 hA p (not_lt.1 hp)).trans
    ((setLIntegral_le_lintegral _ _).trans ?_)
  rw [lintegral_early δ _ hc, hI2, ← ENNReal.ofReal_mul (sq_nonneg A), ← ENNReal.ofReal_mul (by positivity), mul_comm]

/-- **The `L²` estimate.** -/
theorem exists_norm_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (δ : ℝ), 0 < δ → δ < 1 → ∀ (φ : Space d → ℝ) (A N : ℝ), 0 ≤ A → Adm φ A →
    Integrable (fun z => |φ z| * (1 + ‖z‖) ^ (1 / 4 : ℝ)) → ∫ z, |φ z| * (1 + ‖z‖) ^ (1 / 4 : ℝ) ≤ N →
    ∀ v : WhiteNoiseIndex d, (v : ℝ × Space d → ℝ) =ᵐ[volume] tfun K φ →
      ‖v‖ ^ 2 ≤ C * (N ^ 2 * (1 + Real.log (1 / δ)) + A ^ 2 * δ) := by
  obtain ⟨C, hC0, hC⟩ := exists_kap_late K
  obtain ⟨D, hD0, hD⟩ := exists_tfun_early K
  refine ⟨max 1 C + D, by positivity, fun δ h0 h1 φ A N hA0 hA hi hN v hv => ?_⟩
  have hl : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ h0]; linarith)
  have hB : MeasurableSet {p : ℝ × Space d | δ < p.1} := measurableSet_lt measurable_const measurable_fst
  have h2 : ENNReal.ofReal (‖v‖ ^ 2) = ∫⁻ p, ‖tfun K φ p‖ₑ ^ 2 := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, Lp.enorm_def,
      eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
    exact lintegral_congr_ae (hv.mono fun p hp => by simp only [hp])
  have h3 : ENNReal.ofReal (‖v‖ ^ 2) ≤ ENNReal.ofReal (N ^ 2 * (C + Real.log (1 / δ)) + D * (A ^ 2 * δ)) := by
    rw [h2, ← lintegral_add_compl _ hB, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add (lintegral_tfun_late K hC0 h1.le h0 (hC δ h0 h1.le) hA.cont hi hN) (hD δ h0 h1 φ A hA0 hA)
  refine ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3).trans ?_
  have h4 : C + Real.log (1 / δ) ≤ max 1 C * (1 + Real.log (1 / δ)) := by
    nlinarith [le_max_left 1 C, le_max_right 1 C]
  have h5 : 0 ≤ N ^ 2 * (1 + Real.log (1 / δ)) := by positivity
  have h6 : 0 ≤ A ^ 2 * δ := by positivity
  have h7 := mul_le_mul_of_nonneg_left h4 (sq_nonneg N)
  have h8 : 0 ≤ max 1 C := by positivity
  nlinarith [mul_nonneg hD0 h5, mul_nonneg h8 h6]

end NonposCharge.Proofs.S08Smo
