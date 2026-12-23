import NonposCharge.Proofs.S02BandCov
import NonposCharge.Proofs.S02Lip

/-!
# Lemma 7.5 (`lem:marklip`), part 1: the energy bound for sections of the window

`lintegral_sup_inner_le` is the abstract maximal inequality: a finite family of curves `κ i` in a Hilbert space whose Gram kernel has a logarithmic
singularity satisfies `∫_I max_i |⟨v, κ i τ⟩| dτ ≤ C |I| ‖v‖`. `abs_inner_windowKer_le` is the bound of the Gram kernel for
`k_{0,m+l,x} - k_{0,m,z}`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal RealInnerProductSpace

namespace NonposCharge.Proofs

section Abstract

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A measurable choice of the index (and the sign) with the largest `|⟨v, κ i τ⟩|`. -/
theorem exists_selection {ι : Type*} (v : H) (κ : ι → ℝ → H) (hκ : ∀ i, StronglyMeasurable (κ i)) {J : Finset ι} (hJ : J.Nonempty) :
    ∃ u : ℝ → H, StronglyMeasurable u ∧ (∀ t, ∃ i ∈ J, u t = κ i t ∨ u t = -κ i t) ∧
      ∀ t, ∀ i ∈ J, |⟪v, κ i t⟫| ≤ ⟪v, u t⟫ := by
  classical
  have hin : ∀ {f : ℝ → H}, StronglyMeasurable f → Measurable fun t => ⟪v, f t⟫ := fun {f} hf =>
    ((innerSL ℝ v).continuous.comp_stronglyMeasurable hf).measurable
  have h1 : ∀ i, ∃ u : ℝ → H, StronglyMeasurable u ∧ (∀ t, u t = κ i t ∨ u t = -κ i t) ∧ ∀ t, |⟪v, κ i t⟫| ≤ ⟪v, u t⟫ := by
    intro i
    refine ⟨fun t => if 0 ≤ ⟪v, κ i t⟫ then κ i t else -κ i t,
      StronglyMeasurable.ite (measurableSet_le measurable_const (hin (hκ i))) (hκ i) (hκ i).neg, fun t => ?_, fun t => ?_⟩
    · dsimp only; split_ifs <;> simp
    · dsimp only; split_ifs with h
      · rw [abs_of_nonneg h]
      · rw [inner_neg_right, abs_of_neg (not_le.1 h)]
  induction hJ using Finset.Nonempty.cons_induction with
  | singleton i =>
    obtain ⟨u, hu, h2, h3⟩ := h1 i
    exact ⟨u, hu, fun t => ⟨i, Finset.mem_singleton_self i, h2 t⟩, fun t j hj => by rw [Finset.mem_singleton.1 hj]; exact h3 t⟩
  | cons i J hi hJ ih =>
    obtain ⟨u, hu, h2, h3⟩ := h1 i
    obtain ⟨w, hw, h4, h5⟩ := ih
    refine ⟨fun t => if ⟪v, u t⟫ ≤ ⟪v, w t⟫ then w t else u t,
      StronglyMeasurable.ite (measurableSet_le (hin hu) (hin hw)) hw hu, fun t => ?_, fun t j hj => ?_⟩
    · dsimp only; split_ifs
      · obtain ⟨j, hj, h⟩ := h4 t
        exact ⟨j, Finset.mem_cons_of_mem hj, h⟩
      · exact ⟨i, Finset.mem_cons_self i J, h2 t⟩
    · dsimp only
      rcases Finset.mem_cons.1 hj with rfl | hj
      · split_ifs with h
        · exact (h3 t).trans h
        · exact h3 t
      · split_ifs with h
        · exact h5 t j hj
        · exact (h5 t j hj).trans (not_le.1 h).le

theorem mul_log_div_le {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) : a * Real.log r - a * Real.log a ≤ r := by
  rcases ha.eq_or_lt with rfl | ha
  · simpa using hr.le
  · rw [← mul_sub, ← Real.log_div hr.ne' ha.ne']
    have := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hr ha)) ha.le
    rw [mul_sub, mul_div_cancel₀ _ ha.ne'] at this
    linarith

theorem integrableOn_log_abs_sub (lo hi s : ℝ) : IntegrableOn (fun t => Real.log |s - t|) (Icc lo hi) := by
  rcases le_total lo hi with h | h
  · rw [integrableOn_Icc_iff_integrableOn_Ioc, ← intervalIntegrable_iff_integrableOn_Ioc_of_le h]
    simp only [Real.log_abs]
    have := (intervalIntegral.intervalIntegrable_log' (a := s - lo) (b := s - hi)).comp_sub_left s
    simpa using this
  · have h1 : Icc lo hi ⊆ {hi} := fun x hx => le_antisymm hx.2 (h.trans hx.1)
    have h2 : volume (Icc lo hi) = 0 := measure_mono_null h1 (by simp)
    rw [IntegrableOn, Measure.restrict_eq_zero.2 h2]
    exact integrable_zero_measure

/-- `∫_I log(r/|s-t|) dt ≤ 5|I|` for `s ∈ I`, `r = 2|I|`. -/
theorem integral_log_div_le {lo hi s : ℝ} (h : lo < hi) (hs : s ∈ Icc lo hi) :
    ∫ t in Icc lo hi, (Real.log (2 * (hi - lo)) - Real.log |s - t|) ≤ 5 * (hi - lo) := by
  have hr : 0 < 2 * (hi - lo) := by linarith
  rw [integral_sub (integrable_const _) (integrableOn_log_abs_sub lo hi s), setIntegral_const, smul_eq_mul, measureReal_def,
    Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h.le]
  simp only [Real.log_abs]
  rw [intervalIntegral.integral_comp_sub_left (fun x => Real.log x) s, integral_log]
  have h1 := mul_log_div_le (sub_nonneg.2 hs.1) hr
  have h2 := mul_log_div_le (sub_nonneg.2 hs.2) hr
  have h3 : Real.log (s - hi) = Real.log (hi - s) := by rw [← Real.log_neg_eq_log, neg_sub]
  rw [h3]
  nlinarith

/-- The maximal inequality. -/
theorem lintegral_sup_inner_le [CompleteSpace H] {ι : Type*} (v : H) (κ : ι → ℝ → H) (hκ : ∀ i, StronglyMeasurable (κ i)) (J : Finset ι) {lo hi B C : ℝ}
    (h : lo < hi) (hC : 0 ≤ C) (hB : ∀ i ∈ J, ∀ t, ‖κ i t‖ ≤ B)
    (hG : ∀ i ∈ J, ∀ j ∈ J, ∀ s ∈ Icc lo hi, ∀ t ∈ Icc lo hi, s ≠ t →
      |⟪κ i s, κ j t⟫| ≤ C + (Real.log (2 * (hi - lo)) - Real.log |s - t|)) :
    ∫⁻ t in Icc lo hi, (J.sup fun i => ENNReal.ofReal |⟪v, κ i t⟫|) ≤ ENNReal.ofReal ((C + 5) * (hi - lo) * ‖v‖) := by
  rcases J.eq_empty_or_nonempty with rfl | hJ
  · simp
  obtain ⟨u, hu, hsel, hmax⟩ := exists_selection v κ hκ hJ
  have hd : 0 < hi - lo := sub_pos.2 h
  have huB : ∀ t, ‖u t‖ ≤ B := fun t => by
    obtain ⟨i, hi, h | h⟩ := hsel t
    · rw [h]; exact hB i hi t
    · rw [h, norm_neg]; exact hB i hi t
  have huI : IntegrableOn u (Icc lo hi) :=
    Measure.integrableOn_of_bounded (by simp) hu.aestronglyMeasurable (Eventually.of_forall huB)
  set U : H := ∫ t in Icc lo hi, u t with hU
  have hinner : ∀ s ∈ Icc lo hi, ⟪U, u s⟫ ≤ (C + 5) * (hi - lo) := by
    intro s hs
    have hint : IntegrableOn (fun t => C + (Real.log (2 * (hi - lo)) - Real.log |s - t|)) (Icc lo hi) :=
      (integrable_const _).add ((integrable_const _).sub (integrableOn_log_abs_sub lo hi s))
    rw [real_inner_comm, hU, ← integral_inner huI]
    calc _ ≤ ∫ t in Icc lo hi, (C + (Real.log (2 * (hi - lo)) - Real.log |s - t|)) := by
          refine integral_mono_ae (huI.const_inner (𝕜 := ℝ) (u s)) hint ?_
          have hne : ∀ᵐ t ∂(volume.restrict (Icc lo hi)), t ≠ s := ae_restrict_of_ae (by simp [ae_iff])
          filter_upwards [hne, ae_restrict_mem measurableSet_Icc] with t ht1 ht2
          obtain ⟨i, hi, h1⟩ := hsel s
          obtain ⟨j, hj, h2⟩ := hsel t
          refine le_trans ?_ (hG i hi j hj s hs t ht2 ht1.symm)
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;>
            (try simp only [inner_neg_left, inner_neg_right, neg_neg]) <;> first | exact le_abs_self _ | exact neg_le_abs _
      _ ≤ (C + 5) * (hi - lo) := by
          have hint' : IntegrableOn (fun t => Real.log (2 * (hi - lo)) - Real.log |s - t|) (Icc lo hi) :=
            (integrable_const _).sub (integrableOn_log_abs_sub lo hi s)
          rw [integral_add (integrable_const _) hint', setIntegral_const,
            smul_eq_mul, measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal hd.le]
          linarith [integral_log_div_le h hs]
  have hUU : ‖U‖ ^ 2 ≤ (C + 5) * (hi - lo) * (hi - lo) := by
    rw [← real_inner_self_eq_norm_sq]
    nth_rw 2 [hU]
    rw [← integral_inner huI]
    refine (setIntegral_mono_on (huI.const_inner (𝕜 := ℝ) U) (integrable_const _) measurableSet_Icc hinner).trans ?_
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal hd.le, mul_comm]
  have hUn : ‖U‖ ≤ (C + 5) * (hi - lo) := by
    refine abs_le_of_sq_le_sq' (hUU.trans ?_) (by positivity) |>.2
    have : 0 ≤ (C + 5) * (hi - lo) * (hi - lo) := by positivity
    nlinarith
  have hnn : ∀ t, 0 ≤ ⟪v, u t⟫ := fun t => by
    obtain ⟨i, hi⟩ := hJ
    exact (abs_nonneg _).trans (hmax t i hi)
  calc _ ≤ ∫⁻ t in Icc lo hi, ENNReal.ofReal ⟪v, u t⟫ :=
        lintegral_mono fun t => Finset.sup_le fun i hi => ENNReal.ofReal_le_ofReal (hmax t i hi)
    _ = ENNReal.ofReal (∫ t in Icc lo hi, ⟪v, u t⟫) :=
        (ofReal_integral_eq_lintegral_ofReal (huI.const_inner (𝕜 := ℝ) v) (Eventually.of_forall hnn)).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_inner huI, mul_comm]
        exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hUn (norm_nonneg _))

end Abstract

variable {d : ℕ}

theorem inner_bandKer_eq (K : NoiseKernel d) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x y : Space d) :
    ⟪bandKer K 0 s x, bandKer K 0 t y⟫ = covInt K (x - y) (max ((2 : ℝ) ^ (-s)) ((2 : ℝ) ^ (-t))) 1 := by
  have h1 : max ((2 : ℝ) ^ (-s)) ((2 : ℝ) ^ (-t)) ≤ 1 :=
    max_le (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)) (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith))
  rw [bandKer, bandKer, HigherDimLFPP.inner_bandVec K.2 (scale_pos _) (scale_pos _), min_self, covInt, intervalIntegral.integral_of_le h1,
    integral_Ioc_eq_integral_Ioo, neg_zero, Real.rpow_zero]

/-- `∫_a^r Γ(v/u) du/u ≤ log(2R) + log⁺(r/|v|)`. -/
theorem covInt_le_log {K : NoiseKernel d} {R : ℝ} (hR : IsKernelRadius K R) {v : Space d} (hv : v ≠ 0) {a r : ℝ} (ha : 0 < a) (har : a ≤ r) :
    covInt K v a r ≤ Real.log (2 * R) + max 0 (Real.log (r / ‖v‖)) := by
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hlog : 0 ≤ Real.log (2 * R) := Real.log_nonneg (by linarith [hR.1])
  rcases le_total a ‖v‖ with h | h
  · have h1 := covInt_below_le hR ha h
    rcases le_total r ‖v‖ with h2 | h2
    · have := covInt_add K v ha har h2
      have := covInt_nonneg K v (ha.trans_le har) h2
      linarith [le_max_left 0 (Real.log (r / ‖v‖))]
    · have := covInt_add K v ha h h2
      have := covInt_le K v hv0 h2
      linarith [le_max_right 0 (Real.log (r / ‖v‖))]
  · refine (covInt_le K v ha har).trans ?_
    have : Real.log (r / a) ≤ Real.log (r / ‖v‖) :=
      Real.log_le_log (div_pos (ha.trans_le har) ha) (div_le_div_of_nonneg_left (ha.trans_le har).le hv0 h)
    linarith [le_max_right 0 (Real.log (r / ‖v‖))]

/-- `k_{0,m+l,x} - k_{0,m,z}` -/
def windowKer (K : NoiseKernel d) (m : ℕ) (z : Space d) (l : ℕ) (x : Space d) : WhiteNoiseIndex d :=
  bandKer K 0 ((m + l : ℕ) : ℝ) x - bandKer K 0 (m : ℝ) z

/-- The Gram kernel of `k_{0,m+l,x} - k_{0,m,z}` for `x` in the window of radius `ρ 2^{-m}`. -/
theorem abs_inner_windowKer_le (K : NoiseKernel d) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m l l' : ℕ) (z x y : Space d), ‖x - z‖ ≤ ρ * (2 : ℝ) ^ (-(m : ℝ)) → ‖y - z‖ ≤ ρ * (2 : ℝ) ^ (-(m : ℝ)) → x ≠ y →
      |⟪windowKer K m z l x, windowKer K m z l' y⟫| ≤ C + max 0 (Real.log ((2 : ℝ) ^ (-(m : ℝ)) / ‖x - y‖)) := by
  obtain ⟨L, hL0, hL'⟩ := kernelCovariance_quadraticBound K
  have hL : ∀ v, 1 - kernelCovariance K v ≤ L * ‖v‖ ^ 2 := fun v => (hL' v).2
  obtain ⟨R, hR⟩ := exists_isKernelRadius K
  have hlogR : 0 ≤ Real.log (2 * R) := Real.log_nonneg (by linarith [hR.1])
  refine ⟨2 * (L * ρ ^ 2) + Real.log (2 * R), by positivity, fun m l l' z x y hx hy hxy => ?_⟩
  set r : ℝ := (2 : ℝ) ^ (-(m : ℝ)) with hr
  have hr0 : 0 < r := scale_pos _
  have hr1 : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by simp)
  have hle : ∀ k : ℕ, (2 : ℝ) ^ (-((m + k : ℕ) : ℝ)) ≤ r := fun k => scale_le (by push_cast; linarith [k.cast_nonneg (α := ℝ)])
  have hlow : ∀ (a b : Space d) (c : ℝ), 0 ≤ c → ‖a - b‖ ≤ c * r → Real.log (1 / r) - covInt K (a - b) r 1 ≤ L * c ^ 2 / 2 := by
    intro a b c hc hab
    refine (log_sub_covInt_le K hL0 hL a b hr0 hr1).trans ?_
    have h1 : ‖a - b‖ ^ 2 ≤ (c * r) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hab 2
    refine div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity)).2 ?_) two_pos.le
    calc L * ‖a - b‖ ^ 2 ≤ L * (c * r) ^ 2 := mul_le_mul_of_nonneg_left h1 hL0
      _ = _ := by ring
  set A := max ((2 : ℝ) ^ (-((m + l : ℕ) : ℝ))) ((2 : ℝ) ^ (-((m + l' : ℕ) : ℝ))) with hA
  have hA0 : 0 < A := lt_max_of_lt_left (scale_pos _)
  have hAr : A ≤ r := max_le (hle l) (hle l')
  have hexp : ⟪windowKer K m z l x, windowKer K m z l' y⟫ =
      covInt K (x - y) A 1 - covInt K (x - z) r 1 - covInt K (z - y) r 1 + covInt K (z - z) r 1 := by
    rw [windowKer, windowKer, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_bandKer_eq K (Nat.cast_nonneg _) (Nat.cast_nonneg _), inner_bandKer_eq K (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      inner_bandKer_eq K (Nat.cast_nonneg _) (Nat.cast_nonneg _), inner_bandKer_eq K (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      max_self, max_eq_right (hle l), max_eq_left (hle l')]
    ring
  have hxy' : ‖x - y‖ ≤ (2 * ρ) * r := by
    calc ‖x - y‖ = ‖(x - z) - (y - z)‖ := by congr 1; abel
      _ ≤ _ := (norm_sub_le _ _).trans (by linarith)
  have e1 := hlow x z ρ hρ hx
  have e2 := hlow z y ρ hρ (by rwa [norm_sub_rev])
  have e3 := hlow x y (2 * ρ) (by positivity) hxy'
  have e4 := hlow z z 0 le_rfl (by simp)
  have f1 := covInt_le K (x - z) hr0 hr1
  have f2 := covInt_le K (z - y) hr0 hr1
  have f3 := covInt_le K (x - y) hr0 hr1
  have f4 := covInt_le K (z - z) hr0 hr1
  have g1 := covInt_add K (x - y) hA0 hAr hr1
  have g2 := covInt_nonneg K (x - y) hA0 hAr
  have g3 := covInt_le_log hR (sub_ne_zero.2 hxy) hA0 hAr
  have g4 := le_max_left 0 (Real.log (r / ‖x - y‖))
  have g5 : 0 ≤ L * ρ ^ 2 := by positivity
  rw [hexp, abs_le]
  constructor <;> nlinarith

theorem continuous_windowKer (K : NoiseKernel d) (m : ℕ) (z : Space d) (l : ℕ) : Continuous (windowKer K m z l) :=
  (HigherDimLFPP.Upper.continuous_bandVec K.2 (scale_pos _) _).sub continuous_const

theorem norm_windowKer_le (K : NoiseKernel d) (m : ℕ) (z : Space d) (l : ℕ) (x : Space d) :
    ‖windowKer K m z l x‖ ≤ 2 * Real.sqrt (((m + l : ℕ) : ℝ) * Real.log 2) := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_bandKer K (Nat.cast_nonneg _), norm_bandKer K (Nat.cast_nonneg _), sub_zero, sub_zero, two_mul]
  have : Real.sqrt ((m : ℝ) * Real.log 2) ≤ Real.sqrt (((m + l : ℕ) : ℝ) * Real.log 2) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by push_cast; linarith [l.cast_nonneg (α := ℝ)]) (Real.log_nonneg one_le_two))
  linarith

end NonposCharge.Proofs
