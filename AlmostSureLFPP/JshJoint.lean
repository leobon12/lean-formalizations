import AlmostSureLFPP.StatementCutoffs
import HigherDimLFPP.Field.Version
import HigherDimLFPP.Field.BandFacts

/-!
# Jointly continuous versions of the sharp cutoff fields

`exists_hasJointSharpField`: every white noise `W` has a `Setup` whose sharp fields `H_t(x)` are continuous in `(t, x)` jointly (here even for every `ω`).

Proof. `H_t(x) = W(v_{t,x})`, `v_{t,x} = bandVec K 2^{-t} 1 x`. For `t ≤ s`, `‖v_{s,x} - v_{t,x}‖² = (s - t) log 2` (`norm_sharpVec_sub_time`), and `‖v_{t,x} - v_{t,y}‖² ≤ L 4^t |x - y|²`. So on the box of size `R` in `ℝ^{d+1}` the variance of an increment is at most `C_R |q - q'|`, the moment of order
`2(d+2)` is at most `C |q - q'|^{d+2}`, and Kolmogorov-Chentsov gives a continuous version `Y` (`exists_joint_version`). `Y_t - Y_0` is continuous, vanishes at `t = 0`, and is a version of `H_t` since `v_{0,x} = 0`. It replaces the fields `H 0 t` of a setup of `Setup.exists_setup`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric NonposCharge AllChargeCovariance
open HigherDimLFPP (bandVec IsLFPPKernel)
open scoped NNReal

namespace AlmostSureLFPP.Jsh

variable {d : ℕ}

/-- `v_{t,x}`, the vector of `H_t(x)`. -/
def sharpVec (κ : Space d → ℝ) (t : ℝ) (x : Space d) : WhiteNoiseIndex d := bandVec κ ((2 : ℝ) ^ (-t)) 1 x

theorem two_rpow_pos (t : ℝ) : (0 : ℝ) < 2 ^ t := Real.rpow_pos_of_pos two_pos t

theorem norm_sharpVec_sub_time_le {κ : Space d → ℝ} (hκ : IsLFPPKernel κ) {t s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) (x : Space d) :
    ‖sharpVec κ s x - sharpVec κ t x‖ ^ 2 ≤ s - t := by
  have h1 : (2 : ℝ) ^ (-s) ≤ 2 ^ (-t) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have h2 : (2 : ℝ) ^ (-t) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
  have h := HigherDimLFPP.bandVec_add hκ (two_rpow_pos (-s)) h1 h2 x
  have e : sharpVec κ s x - sharpVec κ t x = bandVec κ ((2 : ℝ) ^ (-s)) (2 ^ (-t)) x := by
    simp only [sharpVec]; rw [← h]; abel
  rw [e, HigherDimLFPP.norm_bandVec_sq hκ (two_rpow_pos (-s)) h1, ← Real.rpow_sub two_pos, Real.log_rpow two_pos]
  have := Real.log_two_lt_d9
  nlinarith

theorem norm_sharpVec_sub_time_le' {κ : Space d → ℝ} (hκ : IsLFPPKernel κ) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (x : Space d) :
    ‖sharpVec κ s x - sharpVec κ t x‖ ^ 2 ≤ |s - t| := by
  rcases le_total t s with h | h
  · exact (norm_sharpVec_sub_time_le hκ ht h x).trans (le_abs_self _)
  · rw [norm_sub_rev, abs_sub_comm]
    exact (norm_sharpVec_sub_time_le hκ hs h x).trans (le_abs_self _)

/-- `v_{0,x} = 0`. -/
theorem sharpVec_zero {κ : Space d → ℝ} (hκ : IsLFPPKernel κ) (x : Space d) : sharpVec κ 0 x = 0 := by
  have h := HigherDimLFPP.norm_bandVec_sq hκ one_pos le_rfl x
  rw [div_one, Real.log_one] at h
  have h0 : ‖bandVec κ 1 1 x‖ = 0 := by simpa using h
  simpa only [sharpVec, neg_zero, Real.rpow_zero] using norm_eq_zero.1 h0

/-- The depth of a point of `ℝ^{d+1}`. -/
def depth (q : Fin (d + 1) → ℝ) : ℝ := max (q 0) 0

/-- The position of a point of `ℝ^{d+1}`. -/
def pos (q : Fin (d + 1) → ℝ) : Space d := WithLp.toLp 2 fun i => q i.succ

theorem abs_depth_sub_le (q q' : Fin (d + 1) → ℝ) : |depth q - depth q'| ≤ ‖q - q'‖ := by
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (q - q') 0

theorem norm_pos_sub_sq_le (q q' : Fin (d + 1) → ℝ) : ‖pos q - pos q'‖ ^ 2 ≤ d * ‖q - q'‖ ^ 2 := by
  have h := HigherDimLFPP.norm_toLp_sq_le_dim_mul (fun i : Fin d => (q - q') i.succ)
  have h1 : ‖fun i : Fin d => (q - q') i.succ‖ ≤ ‖q - q'‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => norm_le_pi_norm (q - q') i.succ
  calc ‖pos q - pos q'‖ ^ 2 ≤ d * ‖fun i : Fin d => (q - q') i.succ‖ ^ 2 := h
    _ ≤ d * ‖q - q'‖ ^ 2 := by gcongr

/-- The variance of the increments on a box: `E|H_t(x) - H_s(y)|² ≤ C |(t,x) - (s,y)|`. -/
theorem exists_norm_sharpVec_sub_le {κ : Space d → ℝ} (hκ : IsLFPPKernel κ) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q q' : Fin (d + 1) → ℝ, ‖q‖ ≤ R → ‖q'‖ ≤ R →
      ‖sharpVec κ (depth q) (pos q) - sharpVec κ (depth q') (pos q')‖ ^ 2 ≤ C * ‖q - q'‖ := by
  obtain ⟨L, hL0, hL⟩ := HigherDimLFPP.exists_norm_bandVec_sub_sq_le hκ
  set a : ℝ := 2 ^ (-|R|) with ha
  have ha0 : 0 < a := two_rpow_pos _
  refine ⟨2 * (1 + L * (d * (2 * |R|)) / a ^ 2), by positivity, fun q q' hq hq' => ?_⟩
  set A := sharpVec κ (depth q) (pos q)
  set B := sharpVec κ (depth q') (pos q)
  set D := sharpVec κ (depth q') (pos q')
  have h1 : ‖A - B‖ ^ 2 ≤ ‖q - q'‖ := (norm_sharpVec_sub_time_le' hκ (le_max_right _ _) (le_max_right _ _) _).trans (abs_depth_sub_le q q')
  have hdep : depth q' ≤ |R| := max_le ((le_abs_self _).trans ((norm_le_pi_norm q' 0).trans (hq'.trans (le_abs_self R)))) (abs_nonneg R)
  have haa : a ≤ 2 ^ (-depth q') := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have hqq : ‖q - q'‖ ≤ 2 * |R| := (norm_sub_le _ _).trans (by have := le_abs_self R; linarith)
  have h2 : ‖B - D‖ ^ 2 ≤ L * (d * (2 * |R|)) / a ^ 2 * ‖q - q'‖ :=
    calc ‖B - D‖ ^ 2 ≤ L * ‖pos q - pos q'‖ ^ 2 / (2 ^ (-depth q')) ^ 2 := hL _ (two_rpow_pos _) 1 _ _
      _ ≤ L * (d * (2 * |R| * ‖q - q'‖)) / a ^ 2 := by
          have h3 : ‖pos q - pos q'‖ ^ 2 ≤ d * (2 * |R| * ‖q - q'‖) := (norm_pos_sub_sq_le q q').trans (by rw [sq]; gcongr)
          gcongr
      _ = _ := by ring
  have h4 : ‖A - D‖ ≤ ‖A - B‖ + ‖B - D‖ := norm_sub_le_norm_sub_add_norm_sub A B D
  have h5 : ‖A - D‖ ^ 2 ≤ (‖A - B‖ + ‖B - D‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h4 2
  nlinarith [sq_nonneg (‖A - B‖ - ‖B - D‖)]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}

/-- **Kolmogorov-Chentsov for the sharp fields**: `W(v_{t,x})` has a version which is continuous in `(t, x)`. -/
theorem exists_joint_version {κ : Space d → ℝ} (hκ : IsLFPPKernel κ) (hW : IsWhiteNoise P W) :
    ∃ Y : (Fin (d + 1) → ℝ) → Ω → ℝ, (∀ ω, Continuous fun q => Y q ω) ∧ (∀ q, Measurable (Y q)) ∧
      ∀ q, Y q =ᵐ[P] W (sharpVec κ (depth q) (pos q)) := by
  set M : ℝ := QuantumZipper.gaussianAbsMoment (2 * (d + 2)) with hM
  have hM0 : 0 ≤ M := QuantumZipper.gaussianAbsMoment_nonneg _
  refine LQGMetric.WhiteNoise.exists_meas_continuous_modification_N (P := P) (Z := fun q => W (sharpVec κ (depth q) (pos q)))
    (fun q => hW.measurable _) (p := 2 * (d + 2)) (by omega) (a := ((d + 2 : ℕ) : ℝ)) (by push_cast; linarith) fun R => ?_
  obtain ⟨C, hC0, hC⟩ := exists_norm_sharpVec_sub_le hκ (R : ℝ)
  refine ⟨C ^ (d + 2) * M, by positivity, fun q hq q' hq' => ?_⟩
  have hn : ∀ p ∈ QuantumZipper.KolmD.boxD (d := d + 1) R, ‖p‖ ≤ (R : ℝ) := fun p hp =>
    (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg R)).2 fun i => hp i
  have hv := hC q q' (hn q hq) (hn q' hq')
  have hlaw := hW.hasLaw_sub (sharpVec κ (depth q) (pos q)) (sharpVec κ (depth q') (pos q'))
  have hE := QuantumZipper.KolmG.lintegral_pow_two_mul_of_map_eq (P := P) ((hW.measurable _).sub (hW.measurable _)) (d + 2) hlaw.map_eq
  simp only [Pi.sub_apply] at hE
  rw [hE, Real.coe_toNNReal _ (sq_nonneg _), Real.rpow_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ ≤ (C * ‖q - q'‖) ^ (d + 2) * M := by gcongr
    _ = C ^ (d + 2) * M * ‖q - q'‖ ^ (d + 2) := by ring

/-- The point `(t, x)` of `ℝ^{d+1}`. -/
def pt (t : ℝ) (x : Space d) : Fin (d + 1) → ℝ := Fin.cons t fun i => x i

theorem depth_pt {t : ℝ} (ht : 0 ≤ t) (x : Space d) : depth (pt t x) = t := max_eq_left ht

theorem pos_pt (t : ℝ) (x : Space d) : pos (pt t x) = x := rfl

theorem continuous_pt : Continuous fun p : ℝ × Space d => pt p.1 p.2 := by
  refine continuous_pi fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · exact continuous_fst
  · exact (PiLp.continuous_apply 2 _ j).comp continuous_snd

/-- **Every white noise has jointly continuous sharp cutoff fields**, `AlmostSureLFPP.exists_hasJointSharpField`. -/
theorem exists_hasJointSharpField [NeZero d] (K : NoiseKernel d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) : ∃ S : Setup K P, S.W = W ∧ HasJointSharpField S := by
  classical
  obtain ⟨S, rfl⟩ := Setup.exists_setup hW K
  obtain ⟨Y, hYc, hYm, hY⟩ := exists_joint_version K.2 hW
  set J : ℝ → Space d → Ω → ℝ := fun t x ω => Y (pt t x) ω - Y (pt 0 x) ω with hJ
  have hJc : ∀ ω, Continuous fun p : ℝ × Space d => J p.1 p.2 ω := fun ω =>
    ((hYc ω).comp continuous_pt).sub ((hYc ω).comp (continuous_pt.comp (continuous_const.prodMk continuous_snd)))
  have hJ0 : ∀ x ω, J 0 x ω = 0 := fun x ω => sub_self _
  have hW0 : S.W 0 =ᵐ[P] 0 := by
    filter_upwards [hW.smul_ae 0 0] with ω h
    simpa only [zero_smul, zero_mul, Pi.zero_apply] using h
  have hJb : ∀ t : ℝ, 0 < t → HigherDimLFPP.IsBandVersion P S.W K.1 ((2 : ℝ) ^ (-t)) ((2 : ℝ) ^ (-(0 : ℝ))) (J t) := fun t ht =>
    { continuous := fun ω => (hJc ω).comp (continuous_const.prodMk continuous_id)
      measurable := fun x => (hYm _).sub (hYm _)
      ae_eq := fun x => by
        have h1 := hY (pt t x)
        have h2 := hY (pt 0 x)
        rw [depth_pt ht.le, pos_pt] at h1
        rw [depth_pt le_rfl, pos_pt, sharpVec_zero K.2] at h2
        filter_upwards [h1, h2, hW0] with ω e1 e2 e3
        simp only [hJ, e1, e2, e3, Pi.zero_apply, sub_zero, sharpVec, neg_zero, Real.rpow_zero] }
  refine ⟨{ W := S.W
            H := fun s t => if s = 0 then J t else S.H s t
            Hfine := S.Hfine
            g := S.g
            whiteNoise := S.whiteNoise
            band := fun s t hst => ?_
            band_self := fun s x ω => ?_
            fine := S.fine
            coarse := S.coarse }, rfl, Eventually.of_forall fun ω => ?_⟩
  · by_cases hs : s = 0
    · subst hs; simpa only [ite_true] using hJb t hst
    · simpa only [ite_eq_right hs] using S.band s t hst
  · by_cases hs : s = 0
    · subst hs; simpa only [ite_true] using hJ0 x ω
    · simpa only [ite_eq_right hs] using S.band_self s x ω
  · have h : Continuous fun p : ℝ≥0 × Space d => J p.1 p.2 ω := (hJc ω).comp ((NNReal.continuous_coe.comp continuous_fst).prodMk continuous_snd)
    simpa only [Setup.sharp_apply, ite_true] using h

end AlmostSureLFPP.Jsh
