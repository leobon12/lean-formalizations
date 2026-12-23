import NonposCharge.Proofs.S12CnfA
import NonposCharge.Proofs.S09Apx
import NonposCharge.Proofs.S09Sta
import NonposCharge.Proofs.S09CorBnd
import NonposCharge.Proofs.S09CorEvt
import NonposCharge.Proofs.S16RooFld
import NonposCharge.Defs.S12b

/-!
# Lemma 12.8 (`lem:confine`), second part: certificates for `d̃_t` (Step 2)

`cert_prob`: for large `i` and `t ≥ i` the triple `((H_ℓ + G)_ℓ, d̃_t, d̃_t)` is `⌈i^{1/10}⌉`-certified up to level `⌊t⌋`, except with probability `C i^{-2}`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Cnf12

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ}

/-- `Λ_i = ⌈i^{1/10}⌉` -/
def lam (i : ℕ) : ℕ := ⌈(i : ℝ) ^ (1 / 10 : ℝ)⌉₊

section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `(H_ℓ + G)_ℓ` -/
def lev (S : Setup K P) (ω : Ω) (l : ℕ) (x : Space d) : ℝ := S.levels ω l x + S.G ω x

theorem continuous_levels (S : Setup K P) (ω : Ω) (l : ℕ) : Continuous (S.levels ω l) := S.continuous_H l.cast_nonneg ω

theorem continuous_lev (S : Setup K P) (ω : Ω) (l : ℕ) : Continuous (lev S ω l) := (continuous_levels S ω l).add (S.G ω).continuous

theorem dTilde_isLocallyRegular (S : Setup K P) (ξ : ℝ) (t : ℝ≥0) (ω : Ω) : IsLocallyRegular (S.dTilde ξ t ω) :=
  Nor.isLocallyRegular_smulMet (pathMet_isLocallyRegular ξ _) _

theorem dTilde_eq_weylMet (S : Setup K P) (ξ : ℝ) (t : ℝ≥0) (ω : Ω) :
    S.dTilde ξ t ω = weylMet (S.dMet ξ t ω) fun x => 1 * Real.exp (ξ * S.G ω x) := by
  simp only [one_mul]
  rw [Setup.dTilde, Setup.dMet, Nor.weylMet_smulMet, ← pathMet_add]
  rfl

/-- The label `(0,0)`. -/
theorem label_zero (S : Setup K P) (ξ : ℝ) (t : ℝ≥0) (ω : Ω) : labelEta (S.levels ω) 0 0 = S.levels ω ∧
    labelMet ξ (S.kap ξ t) (S.levels ω) (S.dMet ξ t ω) 0 0 = S.dMet ξ t ω := by
  have h1 : ∀ x : Space d, (0 : Space d) + (2 : ℝ) ^ (-((0 : ℕ) : ℝ)) • x = x := fun x => by simp
  have h0 : ∀ z, S.H 0 ((0 : ℕ) : ℝ) z ω = 0 := fun z => by rw [Nat.cast_zero, S.band_self]
  refine ⟨?_, ?_⟩
  · funext l x
    simp only [labelEta, h1, Setup.levels, h0, zero_add, sub_zero]
  · rw [Cor.labelMet_dMet S ξ 0 0 t ω (S.sharp t ω) fun x => by rw [h1, h0, add_zero], Nat.cast_zero, tsub_zero, Setup.dMet]

end

/-- The numbers of Step 2. -/
theorem numbers (C₁ C₂ δ : ℝ) (hC₁ : 0 < C₁) (hδ : 0 ≤ δ) : ∀ᶠ i : ℕ in atTop,
    C₂ * (i : ℝ) ^ (1 / 40 : ℝ) ≤ i ∧ (∀ Λ : ℝ, Λ ≤ C₂ * (i : ℝ) ^ (1 / 40 : ℝ) →
      C₁ * (1 : ℝ) ^ 2 * (i : ℝ) ^ (1 / 40 : ℝ) * (Λ + δ * Real.log i + 1) ≤ lam i) := by
  have h1 : Tendsto (fun i : ℕ => (i : ℝ) ^ (39 / 40 : ℝ)) atTop atTop := (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun i : ℕ => (i : ℝ) ^ (1 / 40 : ℝ)) atTop atTop := (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h1.eventually_ge_atTop C₂, h2.eventually_ge_atTop (max 1 (C₁ * (C₂ + 40 * δ + 1))), eventually_ge_atTop 1] with i h3 h4 h5
  have hi : (0 : ℝ) < i := by exact_mod_cast h5
  set x := (i : ℝ) ^ (1 / 40 : ℝ) with hx
  have hx1 : 1 ≤ x := (le_max_left _ _).trans h4
  have hx2 : C₁ * (C₂ + 40 * δ + 1) ≤ x := (le_max_right _ _).trans h4
  constructor
  · calc C₂ * x ≤ (i : ℝ) ^ (39 / 40 : ℝ) * x := mul_le_mul_of_nonneg_right h3 (by linarith)
      _ = i := by rw [hx, ← Real.rpow_add hi]; norm_num
  · intro Λ hΛ
    have hlog : Real.log i ≤ 40 * x := by
      have := Real.log_le_rpow_div hi.le (show (0 : ℝ) < 1 / 40 by norm_num)
      rw [← hx] at this; linarith
    have h6 : (i : ℝ) ^ (1 / 10 : ℝ) = x ^ 4 := by
      rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hi.le]; norm_num
    have h7 : Λ + δ * Real.log i + 1 ≤ (C₂ + 40 * δ + 1) * x := by nlinarith [mul_le_mul_of_nonneg_left hlog hδ]
    refine le_trans ?_ (Nat.le_ceil _)
    rw [h6]
    calc C₁ * (1 : ℝ) ^ 2 * x * (Λ + δ * Real.log i + 1) ≤ C₁ * (1 : ℝ) ^ 2 * x * ((C₂ + 40 * δ + 1) * x) := by gcongr
      _ = C₁ * (C₂ + 40 * δ + 1) * x ^ 2 := by ring
      _ ≤ x * x ^ 2 := by gcongr
      _ ≤ x ^ 4 := by nlinarith [pow_pos (show (0 : ℝ) < x by linarith) 3]

theorem cert_prob (hd : 3 ≤ d) (K : NoiseKernel d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ i : ℕ in atTop,
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (t : ℝ≥0), (i : ℝ≥0) ≤ t →
      P {ω | ¬ Certified ξ (charge K ξ) (lam i) (⌊t⌋₊ : ℕ∞) (lev S ω) (S.dTilde ξ t ω) (S.dTilde ξ t ω)} ≤ ENNReal.ofReal (C * ((i : ℝ) ^ 2)⁻¹) := by
  obtain ⟨⟨Λ, hΛ, hcert⟩, -⟩ := certificate_approximations.{0, 0} hd K hξ hq
  obtain ⟨C₂, hC₂⟩ := hΛ (1 / 80) (by norm_num)
  obtain ⟨C₁, hC₁, hstab⟩ := certificate_stable hd hξ (charge K ξ)
  obtain ⟨C₃, hC₃, hG⟩ := S16Roo.exists_G_moment hd K (Cor.isCompact_annA (d := d)) (show 0 ≤ 160 * ξ by positivity)
  refine ⟨1 + C₃, by positivity, ?_⟩
  filter_upwards [numbers C₁ C₂ (1 / (80 * ξ)) hC₁ (by positivity), eventually_ge_atTop 2] with i hnum hi
  obtain ⟨hi1, hi2⟩ := hnum
  intro Ω _ P S t hit
  have hi0 : (2 : ℝ) ≤ i := by exact_mod_cast hi
  have hipos : (0 : ℝ) < i := by linarith
  have hlog : 0 ≤ Real.log i := Real.log_nonneg (by linarith)
  set p : ℝ := ((i : ℝ) ^ 2)⁻¹ with hp
  have hp1 : p ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, inv_lt_one_of_one_lt₀ (by nlinarith)⟩
  have hpe : p ^ (-(1 / 80 : ℝ)) = (i : ℝ) ^ (1 / 40 : ℝ) := by
    rw [hp, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv, ← Real.rpow_natCast, ← Real.rpow_mul hipos.le]
    norm_num
  have hΛi : (Λ p : ℝ) ≤ C₂ * (i : ℝ) ^ (1 / 40 : ℝ) := by rw [← hpe]; exact hC₂ p hp1
  obtain ⟨N, hN, hNG, hNm⟩ := hG S
  set M : ℝ := 1 / (80 * ξ) * Real.log i with hM
  have hM0 : 0 ≤ M := by positivity
  have hexp : Real.exp (2 * ξ * M) = (i : ℝ) ^ (1 / 40 : ℝ) := by
    rw [Real.rpow_def_of_pos hipos, hM]; congr 1; field_simp; ring
  have h1 := hcert p hp1 S 0 0 t (by
    rw [zero_add]
    refine le_trans ?_ hit
    exact_mod_cast hΛi.trans hi1)
  have h2 : P {ω | M < N ω} ≤ ENNReal.ofReal (C₃ * p) := by
    have h3 := mul_meas_ge_le_lintegral ((hN.const_mul (160 * ξ)).exp.ennreal_ofReal) (μ := P) (ENNReal.ofReal (Real.exp (160 * ξ * M)))
    have h4 : Real.exp (160 * ξ * M) = (i : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hipos, hM]; congr 1; field_simp; ring
    rw [h4] at h3
    have h5 : P {ω | M < N ω} ≤ P {ω | ENNReal.ofReal ((i : ℝ) ^ 2) ≤ ENNReal.ofReal (Real.exp (160 * ξ * N ω))} :=
      measure_mono fun ω (hω : M < N ω) => by
        change ENNReal.ofReal ((i : ℝ) ^ 2) ≤ _
        rw [← h4]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by gcongr))
    refine h5.trans ?_
    rw [mul_comm C₃, hp, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity)]
    rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 (by positivity)).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact h3.trans hNm
  calc _ ≤ P ({ω | ¬ LabelCertifiedM ξ (charge K ξ) (S.kap ξ t) (S.kap ξ t) (S.levels ω) (S.dMet ξ t ω) (S.dMet ξ t ω) (Λ p)
          ((⌊t⌋₊ - 0 : ℕ) : ℕ∞) 0 0} ∪ {ω | M < N ω}) := by
        refine measure_mono_ae ?_
        filter_upwards [hNG] with ω hω hbad
        by_contra hcon
        obtain ⟨hc1, hc2⟩ := not_or.1 hcon
        have hc1 := not_not.1 hc1
        have hc2 : N ω ≤ M := not_lt.1 hc2
        have hc3 := CertifiedM.certified hc1
        obtain ⟨e1, e2⟩ := label_zero S ξ t ω
        rw [e1, e2, Nat.sub_zero] at hc3
        refine hbad ?_
        have hr := Apx.dMet_isLocallyRegular S ξ t ω
        have h6 := (hstab (Λ p) 1 M le_rfl hM0 (lam i) (by rw [hexp]; exact hi2 _ hΛi) _ _ _ _ (continuous_levels S ω) hr hr
          (S.G ω) (S.G ω).continuous 1 (by simp) 1 (by simp)).1 (fun x hx => (hω x hx).trans hc2) hc3
        rw [← dTilde_eq_weylMet] at h6
        exact h6
    _ ≤ ENNReal.ofReal p + ENNReal.ofReal (C₃ * p) := (measure_union_le _ _).trans (add_le_add h1 h2)
    _ = _ := by rw [← ENNReal.ofReal_add hp1.1.le (mul_pos hC₃ hp1.1).le, add_mul, one_mul]

end NonposCharge.Proofs.Cnf12
