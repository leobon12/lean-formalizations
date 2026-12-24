import ThickPoints.OgOrder
import ThickPoints.LbMain
import ThickPoints.LeMain
import AlmostSureLFPP.Proofs
import ConformalDimension.Field.Kernel

/-!
# L8c for a smooth kernel

`K₀ = κ₀` is smooth and vanishes outside the unit ball, so it is a `NoiseKernel` and an `IsBandKernel`. The path weight of the paper is `e^{-ξH}`, the one of the libraries `e^{ξH}`: they are applied to the noise `-W`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric NonposCharge
open scoped NNReal ENNReal

namespace ThickPoints.Og

variable {d : ℕ}

/-- A smooth kernel which vanishes outside the unit ball is a band kernel, (2.1) with `ν = 1`. -/
theorem isBandKernel_of_smooth {K : Space d → ℝ} (hK : HigherDimLFPP.IsLFPPKernel K) (h1 : ∀ x, 1 < ‖x‖ → K x = 0) : IsBandKernel K where
  measurable := hK.contDiff.continuous.measurable
  radial := hK.radial
  nonneg := hK.nonneg
  support := h1
  norm_sq := hK.integral_sq
  modulus := by
    obtain ⟨L, hL0, hL⟩ := HigherDimLFPP.exists_one_sub_autoCorr_le hK
    refine ⟨1, 2 * max 1 L, one_pos, le_rfl, fun z => ?_⟩
    have h2 := HigherDimLFPP.one_sub_autoCorr_eq hK z
    have h3 := HigherDimLFPP.autoCorr_nonneg hK z
    have h4 : ∫ x, (K (x + z) - K x) ^ 2 = 2 * (1 - HigherDimLFPP.autoCorr K z) := by rw [h2]; ring
    have h5 : 1 - HigherDimLFPP.autoCorr K z ≤ max 1 L * min 1 (‖z‖ ^ 2) := by
      rcases min_choice 1 (‖z‖ ^ 2) with h | h <;> rw [h]
      · linarith [le_max_left 1 L]
      · exact (hL z).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
    rw [h4, mul_one, Real.rpow_two]
    linarith

variable (d) in
/-- The smooth kernel `κ₀` of the libraries. -/
def smoothKernel : NoiseKernel d := ⟨HigherDimLQGMetric.kappa0 d, ConformalDimension.Field.isLFPPKernel_kappa0⟩

theorem isBandKernel_smoothKernel : IsBandKernel (smoothKernel d).1 := isBandKernel_of_smooth (smoothKernel d).2 fun _ h => ConformalDimension.Field.kappa0_eq_zero h.le

section Noise
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}

/-- `-W` is a white noise. -/
theorem isWhiteNoise_neg (hW : IsWhiteNoise P W) : IsWhiteNoise P fun f ω => -W f ω where
  measurable f := (hW.measurable f).neg
  hasLaw f c := by
    have h := hW.hasLaw f fun i => -c i
    simpa only [neg_mul, mul_neg, neg_smul, Finset.sum_neg_distrib, norm_neg] using h

/-- The bands of `-W` in a `Setup` are `-H`. -/
theorem ae_eq_neg [NeZero d] {K : NoiseKernel d} (hK : IsBandKernel K.1) {H : ℕ → Space d → Ω → ℝ} (hW : IsWhiteNoise P W) (hH : IsBandSequence P W K.1 H) (S : Setup K P) (hS : S.W = fun f ω => -W f ω) :
    ∀ᵐ ω ∂P, ∀ (n : ℕ) (z : Space d), S.H 0 n z ω = -H n z ω := by
  refine ae_all_iff.2 fun n => ?_
  rcases n.eq_zero_or_pos with rfl | hn
  · have h0 : HigherDimLFPP.IsBandVersion P W K.1 ((2 : ℝ) ^ (-(((0 : ℕ) : ℝ)))) ((2 : ℝ) ^ (-(0 : ℝ))) fun _ _ => 0 := by
      refine ⟨fun _ => continuous_const, fun _ => measurable_const, fun z => ?_⟩
      have h1 : IsBand P W K.1 0 0 (H 0) := by simpa only [Nat.cast_zero] using hH 0
      exact (ST.isBand_self hW hK h1 z).symm.trans ((hH 0).ae_eq z)
    filter_upwards [HigherDimLFPP.IsBandVersion.ae_eq_forall (hH 0) h0] with ω hω z
    rw [hω z, neg_zero, Nat.cast_zero]
    exact S.band_self 0 z ω
  · have h1 : HigherDimLFPP.IsBandVersion P S.W K.1 ((2 : ℝ) ^ (-(n : ℝ))) ((2 : ℝ) ^ (-(0 : ℝ))) fun z ω => -H n z ω :=
      ⟨fun ω => ((hH n).continuous ω).neg, fun z => ((hH n).measurable z).neg, fun z => by
        rw [hS]; filter_upwards [(hH n).ae_eq z] with ω hω; rw [hω]⟩
    exact (S.band 0 n (Nat.cast_pos.2 hn)).ae_eq_forall h1

end Noise

/-- The covariance of the libraries is the one of the statements. -/
theorem setup_bandCov [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (n : ℕ) (z x : Space d) :
    S.bandCov 0 n z x = bandCov K.1 0 n z x := S.bandCov_eq_integral n.cast_nonneg z x

/-- **L8c for a smooth kernel in the unit ball**, `Q = charge K ξ` of any sign, all real `β` on one event. -/
theorem smooth_upper [NeZero d] (hd : 3 ≤ d) (K : NoiseKernel d) (hK : IsBandKernel K.1) {ξ : ℝ} (hξ : 0 < ξ) {U : Set (Space d)} (hU : IsOpen U) (hc : IsConnected U)
    {x y : Space d} (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y) :
    ∃ V ⊆ U, IsOpen V ∧ Bornology.IsBounded V ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WhiteNoiseIndex d → Ω → ℝ) (H : ℕ → Space d → Ω → ℝ), IsWhiteNoise P W → IsBandSequence P W K.1 H →
        ∀ᵐ ω ∂P, ∀ β : ℝ, RT6.AtMost (fun n => weightedDistanceIn ξ (fun z => -(H n z ω + β * pot K.1 n x y z)) V x y) (-1 - ξ * min (-charge K ξ) β) := by
  have key : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (H : ℕ → Space d → Ω → ℝ) (ω : Ω), (∀ (n : ℕ) (z : Space d), S.H 0 n z ω = -H n z ω) → ∀ β : ℝ, ∀ n : ℕ,
      ⇑(S.insertedB β (n : ℝ≥0) x y ω) = fun z => -(H n z ω + β * pot K.1 n x y z) := fun S H ω h β n => funext fun z => by
    change S.H 0 (((n : ℝ≥0) : ℝ)) z ω - β * S.bandCov 0 (((n : ℝ≥0) : ℝ)) z x - β * S.bandCov 0 (((n : ℝ≥0) : ℝ)) z y = _
    rw [NNReal.coe_natCast, h, setup_bandCov, setup_bandCov, pot]
    ring
  rcases lt_or_ge 0 (charge K ξ) with hq | hq
  · obtain ⟨V, hV, hVo, hVb, h⟩ := Le.main_L3 hd K hξ hq U hU hc x hx y hy hxy
    refine ⟨V, hV, hVo, hVb, fun P W H hW hH => ?_⟩
    obtain ⟨S, hS⟩ := Setup.exists_setup (isWhiteNoise_neg hW) K
    filter_upwards [h S, ae_eq_neg hK hW hH S hS] with ω h1 h2 β
    have h3 := h1 β
    simp only [key S H ω h2] at h3
    exact h3
  · obtain ⟨V, hV, hVo, hVb, -, -, -, h⟩ := Lb.inserted_atMost_open hd K hξ hq hU hc hx hy
    obtain ⟨M, hM⟩ := pot_le hK hxy
    refine ⟨V, hV, hVo, hVb, fun P W H hW hH => ?_⟩
    obtain ⟨S, hS⟩ := Setup.exists_setup (isWhiteNoise_neg hW) K
    filter_upwards [h S, ae_eq_neg hK hW hH S hS] with ω h1 h2
    refine atMost_all (f := fun n z => H n z ω) (g := fun n z => pot K.1 n x y z) hξ (fun n z => ⟨(pot_bounds hK n x y z).1, hM n z⟩) fun q hq' => ?_
    have h3 := h1 q hq'
    simp only [key S H ω h2] at h3
    rwa [show -1 - ξ * -charge K ξ = -1 + ξ * charge K ξ by ring]

end ThickPoints.Og
