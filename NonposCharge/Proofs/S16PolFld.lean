import NonposCharge.Defs.S05
import NonposCharge.Defs.S16
import NonposCharge.Proofs.S02PinCoarse
import NonposCharge.Proofs.S02BandCov
import NonposCharge.Proofs.S16PolExp

/-!
# Lemma 16.12 (`lem:polarfield`): the coarse field near a point

With `x_u = z + 2^{-m}u`, `Z = H_m(z)` and `λ(u) = Cov(H_m(x_u), Z)/Var Z ∈ [0,1]`, put `Φ(H_m) = sup_{|u|_∞ ≤ 3} |H_m(x_u) - λ(u) Z|`. Since `Γ ≥ 0`, `λ ≥ 0` for all `m ≥ 1`; so the
condition `m log 2 ≥ C_*` is not used.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox)
open scoped ENNReal NNReal RealInnerProductSpace

namespace NonposCharge.Proofs

variable {d : ℕ}

/-- The cube `C_3` is compact. -/
instance compactSpace_cube3 : CompactSpace (cbox (0 : Space d) 3) := isCompact_iff_compactSpace.1 (isCompact_cbox _ _)

/-- `u ↦ z + r u` on the cube `C_3`. -/
def polX (r : ℝ) (z : Space d) : C(cbox (0 : Space d) 3, Space d) := ⟨fun u => z + r • (u : Space d), by fun_prop⟩

/-- `f ↦ (u ↦ f(z + r u) - l(u) f(z))` on the cube `C_3`. -/
def polT (r : ℝ) (z : Space d) (l : C(cbox (0 : Space d) 3, ℝ)) (f : C(Space d, ℝ)) : C(cbox (0 : Space d) 3, ℝ) :=
  f.comp (polX r z) - f z • l

theorem polT_apply (r : ℝ) (z : Space d) (l : C(cbox (0 : Space d) 3, ℝ)) (f : C(Space d, ℝ)) (u : cbox (0 : Space d) 3) :
    polT r z l f u = f (z + r • (u : Space d)) - f z * l u := rfl

theorem continuous_polT (r : ℝ) (z : Space d) (l : C(cbox (0 : Space d) 3, ℝ)) : Continuous (polT r z l) := by
  have h : Continuous fun f : C(Space d, ℝ) => f z • l := by fun_prop
  exact (ContinuousMap.continuous_precomp (polX r z)).sub h

theorem measurable_norm_polT (r : ℝ) (z : Space d) (l : C(cbox (0 : Space d) 3, ℝ)) : Measurable fun f => ‖polT r z l f‖ :=
  (continuous_polT r z l).norm.measurable

/-- `e^{p(a+b)} ≤ e^{2pa} + e^{2pb}`. -/
theorem exp_add_le (p a b : ℝ) : Real.exp (p * (a + b)) ≤ Real.exp (2 * p * a) + Real.exp (2 * p * b) := by
  have h1 : Real.exp (p * (a + b)) = Real.exp (p * a) * Real.exp (p * b) := by rw [← Real.exp_add]; ring_nf
  have h2 : ∀ x, Real.exp (2 * p * x) = Real.exp (p * x) ^ 2 := fun x => by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [h1, h2, h2]
  nlinarith [sq_nonneg (Real.exp (p * a) - Real.exp (p * b)), sq_nonneg (Real.exp (p * a)), sq_nonneg (Real.exp (p * b))]

theorem lintegral_exp_add_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {A B : Ω → ℝ} (hA : Measurable A) (p : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (p * (A ω + B ω))) ∂P ≤
      ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * p * A ω)) ∂P + ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * p * B ω)) ∂P := by
  rw [← lintegral_add_left (by fun_prop)]
  refine lintegral_mono fun ω => ?_
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal (exp_add_le _ _ _)

section Setup

variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `λ(u) = Cov(H_m(z + 2^{-m}u), H_m(z)) / Var H_m(z)`. -/
def polL (S : Setup K P) (m : ℕ) (z : Space d) : C(cbox (0 : Space d) 3, ℝ) :=
  ⟨fun u => S.bandCov 0 m (z + (2 : ℝ) ^ (-(m : ℝ)) • (u : Space d)) z / (m * Real.log 2),
    ((S.continuous_bandCov_left (Nat.cast_nonneg m) z).comp (by fun_prop)).div_const _⟩

/-- `Φ` of Lemma 16.12. -/
def polPhi (S : Setup K P) (m : ℕ) (z : Space d) (f : C(Space d, ℝ)) : ℝ := ‖polT ((2 : ℝ) ^ (-(m : ℝ))) z (polL S m z) f‖

/-- `Φ(H_m)` is independent of `H_m(z)`. -/
theorem polPhi_indep (S : Setup K P) {m : ℕ} (hm : 1 ≤ m) (z : Space d) :
    IndepFun (fun ω => polPhi S m z (S.sharp m ω)) (S.H 0 m z) P := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have ht : (0 : ℝ) < m * Real.log 2 := mul_pos (by exact_mod_cast hm) (Real.log_pos one_lt_two)
  let x : cbox (0 : Space d) 3 → Space d := fun u => z + (2 : ℝ) ^ (-(m : ℝ)) • (u : Space d)
  have h := S.whiteNoise.indepFun_of_ae_eq (fun u => bandKer K 0 m (x u) - polL S m z u • bandKer K 0 m z)
    (fun _ : Unit => bandKer K 0 m z)
    (fun u _ => by
      rw [inner_sub_left, inner_smul_left, ← S.bandCov_eq_inner hm0, ← S.bandCov_eq_inner hm0, bandCov_self S hm0, sub_zero]
      change _ - S.bandCov 0 m (x u) z / (m * Real.log 2) * _ = 0
      rw [div_mul_cancel₀ _ ht.ne', sub_self])
    (X := fun u ω => polT ((2 : ℝ) ^ (-(m : ℝ))) z (polL S m z) (S.sharp m ω) u) (Y := fun _ => S.H 0 m z)
    (fun u => by
      filter_upwards [(S.band_le hm0).ae_eq (x u), (S.band_le hm0).ae_eq z,
        S.whiteNoise.sub_ae (bandKer K 0 m (x u)) (polL S m z u • bandKer K 0 m z), S.whiteNoise.smul_ae (polL S m z u) (bandKer K 0 m z)]
        with ω h1 h2 h3 h4
      rw [h3, h4, polT_apply]
      change S.H 0 m (x u) ω - S.H 0 m z ω * _ = _
      rw [h1, h2, mul_comm])
    (fun _ => (S.band_le hm0).ae_eq z)
  have hT : Measurable[MeasurableSpace.comap (fun ω u => polT ((2 : ℝ) ^ (-(m : ℝ))) z (polL S m z) (S.sharp m ω) u) MeasurableSpace.pi]
      fun ω => polT ((2 : ℝ) ^ (-(m : ℝ))) z (polL S m z) (S.sharp m ω) := by
    let _ : MeasurableSpace Ω := MeasurableSpace.comap (fun ω u => polT ((2 : ℝ) ^ (-(m : ℝ))) z (polL S m z) (S.sharp m ω) u) MeasurableSpace.pi
    exact ContinuousMap.measurable_iff_eval.2 fun u => (measurable_pi_apply u).comp (comap_measurable _)
  have h1 : IndepFun (fun ω => polT ((2 : ℝ) ^ (-(m : ℝ))) z (polL S m z) (S.sharp m ω)) (fun ω (_ : Unit) => S.H 0 m z ω) P :=
    indep_of_indep_of_le_left h hT.comap_le
  exact h1.comp (φ := fun g => ‖g‖) (ψ := fun g : Unit → ℝ => g ()) continuous_norm.measurable
    (measurable_pi_apply ())

/-- `0 ≤ λ ≤ 1` and `(1 - λ) m log 2 ≤ L ‖u‖²/2`. -/
theorem polL_mem (S : Setup K P) {L : ℝ} (hL0 : 0 ≤ L) (hL : ∀ w, 1 - kernelCovariance K w ≤ L * ‖w‖ ^ 2) {m : ℕ} (hm : 1 ≤ m)
    (z : Space d) (u : cbox (0 : Space d) 3) :
    0 ≤ polL S m z u ∧ polL S m z u ≤ 1 ∧ 1 - polL S m z u ≤ L * (√d * 3) ^ 2 / 2 / (m * Real.log 2) := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have ht : (0 : ℝ) < m * Real.log 2 := mul_pos (by exact_mod_cast hm) (Real.log_pos one_lt_two)
  set s : ℝ := (2 : ℝ) ^ (-(m : ℝ)) with hs
  have hs0 : 0 < s := scale_pos _
  have h1 : (2 : ℝ) ^ (-(0 : ℝ)) = 1 := by norm_num
  have hs1 : s ≤ (2 : ℝ) ^ (-(0 : ℝ)) := scale_le hm0
  have hlog : Real.log ((2 : ℝ) ^ (-(0 : ℝ)) / s) = m * Real.log 2 := by rw [hs, log_scale_div, sub_zero]
  have hcov : S.bandCov 0 m (z + s • (u : Space d)) z = covInt K (z + s • (u : Space d) - z) s ((2 : ℝ) ^ (-(0 : ℝ))) :=
    bandCov_eq_covInt S hm0 _ _
  have hl : polL S m z u = S.bandCov 0 m (z + s • (u : Space d)) z / (m * Real.log 2) := rfl
  rw [hl, hcov]
  refine ⟨div_nonneg (covInt_nonneg K _ hs0 hs1) ht.le, ?_, ?_⟩
  · rw [div_le_one ht, ← hlog]; exact covInt_le K _ hs0 hs1
  · have h2 := log_sub_covInt_le K hL0 hL (z + s • (u : Space d)) z hs0 hs1
    rw [hlog] at h2
    rw [one_sub_div ht.ne']
    refine div_le_div_of_nonneg_right (h2.trans ?_) ht.le
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs0.le, mul_pow, mul_div_assoc, mul_div_cancel_left₀ _ (by positivity)]
    have := norm_le_of_mem_cbox (by norm_num) u.2
    gcongr

end Setup

/-- **Lemma 16.12** (`lem:polarfield`). -/
theorem coarse_field_lower [NeZero d] (hd : 3 ≤ d) (K : NoiseKernel d) :
    ∃ Cs : ℝ, 0 < Cs ∧ ∀ p : ℝ, 0 < p → ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (z : Space d) (m : ℕ), 1 ≤ m →
      ∃ Φ : C(Space d, ℝ) → ℝ, Measurable Φ ∧ (∀ f, 0 ≤ Φ f) ∧ IndepFun (fun ω => Φ (S.sharp m ω)) (S.H 0 m z) P ∧
        ∫⁻ ω, ENNReal.ofReal (Real.exp (p * Φ (S.sharp m ω))) ∂P ≤ ENNReal.ofReal C ∧
        (Cs ≤ m * Real.log 2 → ∀ᵐ ω ∂P, ∀ u ∈ cbox (0 : Space d) 3,
          min (S.H 0 m z ω) 0 - Φ (S.sharp m ω) ≤ S.H 0 m (z + (2 : ℝ) ^ (-(m : ℝ)) • u) ω) := by
  obtain ⟨L, hL0, hL⟩ := (band_covariance.{0} hd K).1.2.2.1
  obtain ⟨c, C, hc, hC, htail⟩ := coarse_field_at_label hd K
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set a : ℝ := L * (√d * 3) ^ 2 / 2 + 1 with ha
  have ha0 : 0 < a := by positivity
  refine ⟨1, one_pos, fun p hp => ?_⟩
  obtain ⟨C₁, hC₁, h₁⟩ := exists_exp_moment_sq hc hC (q := 2 * p) (by positivity)
  obtain ⟨C₂, hC₂, h₂⟩ := exists_exp_moment_sq (c := Real.log 2 / (2 * a ^ 2)) (by positivity) two_pos (q := 2 * p) (by positivity)
  refine ⟨C₁ + C₂, by positivity, fun {Ω} _ {P} S z m hm => ?_⟩
  have := S.isProbabilityMeasure
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set t : ℝ := m * Real.log 2 with htd
  have ht : 0 < t := by positivity
  set s : ℝ := (2 : ℝ) ^ (-(m : ℝ)) with hs
  have hl := polL_mem S hL0.le hL hm z
  have hmeas : Measurable fun ω => polPhi S m z (S.sharp m ω) := (measurable_norm_polT _ _ _).comp (S.measurable_sharp m)
  refine ⟨polPhi S m z, measurable_norm_polT _ _ _, fun f => norm_nonneg _, polPhi_indep S hm z, ?_, fun _ => ae_of_all _ fun ω u hu => ?_⟩
  · set A : Ω → ℝ := fun ω => ‖polT s z 1 (S.sharp m ω)‖ with hA
    set B : Ω → ℝ := fun ω => a / t * |S.H 0 m z ω| with hB
    have hAm : Measurable A := (measurable_norm_polT _ _ _).comp (S.measurable_sharp m)
    have hBm : Measurable B := (continuous_abs.measurable.comp (S.measurable_H hm0 z)).const_mul _
    have hle : ∀ ω, polPhi S m z (S.sharp m ω) ≤ A ω + B ω := fun ω => by
      refine (ContinuousMap.norm_le _ (by positivity)).2 fun u => ?_
      have h1 := (polT s z 1 (S.sharp m ω)).norm_coe_le_norm u
      rw [polT_apply, ContinuousMap.one_apply, mul_one] at h1
      rw [polT_apply]
      obtain ⟨-, h2, h3⟩ := hl u
      have h4 : 1 - polL S m z u ≤ a / t := h3.trans (div_le_div_of_nonneg_right (by rw [ha]; linarith) ht.le)
      calc ‖S.sharp m ω (z + s • (u : Space d)) - S.sharp m ω z * polL S m z u‖
          = ‖(S.sharp m ω (z + s • (u : Space d)) - S.sharp m ω z) + (1 - polL S m z u) * S.sharp m ω z‖ := by congr 1; ring
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add h1 ?_)
      rw [norm_mul, Real.norm_of_nonneg (sub_nonneg.2 h2), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right h4 (abs_nonneg _)
    refine (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hle ω) hp.le))).trans ?_
    refine (lintegral_exp_add_le hAm p).trans ?_
    rw [ENNReal.ofReal_add hC₁.le hC₂.le]
    refine add_le_add (h₁ hAm fun v hv => ?_) (h₂ hBm fun v hv => ?_)
    · refine (measure_mono fun ω hω h => ?_).trans (((htail S).1 z m).2 v hv)
      refine not_le.2 hω ((ContinuousMap.norm_le _ hv).2 fun u => ?_)
      rw [polT_apply, ContinuousMap.one_apply, mul_one, Real.norm_eq_abs]
      exact (h u (mem_cbox_zero.2 fun i => (mem_cbox_zero.1 u.2 i).trans (by norm_num))).1
    · have h3 : ‖bandKer K 0 m z‖ ≤ √t := by
        rw [Real.le_sqrt (norm_nonneg _) ht.le, ← real_inner_self_eq_norm_sq, ← S.bandCov_eq_inner hm0, bandCov_self S hm0, sub_zero]
      have h4 := noise_tail S.whiteNoise (Real.sqrt_pos.2 ht) h3 (t := v * t / a) (by positivity)
      refine le_trans (measure_mono_ae ?_) (h4.trans (ENNReal.ofReal_le_ofReal ?_))
      · filter_upwards [(S.band_le hm0).ae_eq z] with ω h5 (h6 : v < a / t * |S.H 0 m z ω|)
        rw [h5] at h6
        rw [div_lt_iff₀ ha0]
        rw [div_mul_eq_mul_div, lt_div_iff₀ ht] at h6
        linarith
      · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two
        rw [Real.sq_sqrt ht.le, show -(v * t / a) ^ 2 / (2 * t) = -(v ^ 2 / (2 * a ^ 2) * t) by field_simp,
          show -(Real.log 2 / (2 * a ^ 2)) * v ^ 2 = -(v ^ 2 / (2 * a ^ 2) * Real.log 2) by ring, neg_le_neg_iff]
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hl2.le hm1) (by positivity)
  · obtain ⟨h1, h2, -⟩ := hl ⟨u, hu⟩
    have h3 := (polT s z (polL S m z) (S.sharp m ω)).norm_coe_le_norm ⟨u, hu⟩
    rw [polT_apply, Real.norm_eq_abs] at h3
    have h4 := (abs_le.1 h3).1
    change -polPhi S m z (S.sharp m ω) ≤ S.H 0 m (z + s • u) ω - S.H 0 m z ω * polL S m z ⟨u, hu⟩ at h4
    have h5 : min (S.H 0 m z ω) 0 ≤ S.H 0 m z ω * polL S m z ⟨u, hu⟩ := by
      rcases le_total (S.H 0 m z ω) 0 with h | h
      · rw [min_eq_left h]; nlinarith
      · rw [min_eq_right h]; positivity
    linarith

end NonposCharge.Proofs
