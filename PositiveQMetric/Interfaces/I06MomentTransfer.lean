import PositiveQMetric.Assembly.Interfaces
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# I06: transferring point moments to the pinned field

SV-02.8–02.9 and SV-10.12. The stochastic section results remain separate
from this adapter: it uses an actual normalized LGF, a continuous comparison
field, a local field-error bound, and an explicit comparison of normalizers.
The Cauchy–Schwarz step is `i06_moment_transfer_exp_factor` below, proved from
Mathlib's `ENNReal.lintegral_mul_le_Lp_mul_Lq`. It has the same statement as
`PositiveQMetric.S14.moment_transfer_exp_factor` (`S14/FineMoments.lean`), which
is not yet committed and is still being edited by PR-SV-14; this module must
import only landed modules. Once S14 lands, the local copy may be replaced by it.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric.Interfaces

open Assembly

/-- Cauchy–Schwarz with an exponential factor: a pointwise bound
`Y ≤ exp(B) F` gives `E[Y^p] ≤ E[F^(2p)]^(1/2) E[exp(2pB)]^(1/2)`.
No independence of `F` and `B` is assumed. -/
theorem i06_moment_transfer_exp_factor {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (F Y : Ω → ℝ≥0∞) (B : Ω → ℝ) {p : ℝ} (hp : 0 ≤ p)
    (hF : AEMeasurable F μ) (hB : AEMeasurable B μ)
    (hdom : ∀ᵐ ω ∂μ, Y ω ≤ ENNReal.ofReal (Real.exp (B ω)) * F ω) :
    (∫⁻ ω, Y ω ^ p ∂μ) ≤
      (∫⁻ ω, F ω ^ (2 * p) ∂μ) ^ (1 / (2 : ℝ)) *
        (∫⁻ ω, ENNReal.ofReal (Real.exp ((2 * p) * B ω)) ∂μ) ^ (1 / (2 : ℝ)) := by
  have hpow : ∀ (b r : ℝ), 0 ≤ r → ENNReal.ofReal (Real.exp b) ^ r =
      ENNReal.ofReal (Real.exp (r * b)) := by
    intro b r hr
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos b).le hr, ← Real.exp_mul, mul_comm]
  have hFp : AEMeasurable (fun ω => F ω ^ p) μ := hF.pow_const p
  have hBp : AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (p * B ω))) μ :=
    (Real.measurable_exp.comp_aemeasurable (hB.const_mul p)).ennreal_ofReal
  calc
    _ ≤ ∫⁻ ω, F ω ^ p * ENNReal.ofReal (Real.exp (p * B ω)) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hdom] with ω hω
      calc Y ω ^ p ≤ (ENNReal.ofReal (Real.exp (B ω)) * F ω) ^ p :=
          ENNReal.rpow_le_rpow hω hp
        _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ hp, hpow _ _ hp, mul_comm]
    _ ≤ (∫⁻ ω, (F ω ^ p) ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) *
        (∫⁻ ω, ENNReal.ofReal (Real.exp (p * B ω)) ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) :=
      ENNReal.lintegral_mul_le_Lp_mul_Lq μ
        (Real.holderConjugate_iff.mpr (by norm_num)) hFp hBp
    _ = _ := by
      congr 2
      · congr 1
        funext ω
        rw [← ENNReal.rpow_mul, mul_comm p 2]
      · congr 1
        funext ω
        rw [hpow _ _ (by norm_num), ← mul_assoc]

/-- A one-sided comparison of positive normalizers gives exactly the
inverse-normalizer comparison needed for positive point moments. -/
theorem i06_inverse_normalizer_le {a b C : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hC : 0 ≤ C) (hba : b ≤ C * a) :
    (ENNReal.ofReal a)⁻¹ ≤ ENNReal.ofReal C * (ENNReal.ofReal b)⁻¹ := by
  rw [← ENNReal.ofReal_inv_of_pos ha, ← ENNReal.ofReal_inv_of_pos hb,
    ← ENNReal.ofReal_mul hC]
  apply ENNReal.ofReal_le_ofReal
  calc
    a⁻¹ = 1 / a := (one_div a).symm
    _ ≤ C / b := (div_le_div_iff₀ ha hb).mpr (by simpa only [one_mul] using hba)
    _ = C * b⁻¹ := div_eq_mul_inv C b

/-- The literal constrained path distances obey the local field comparison.
The joined-path premise retains the meaning of the real comparison distance. -/
theorem i06_normalized_lfpp_le_exp_mul {d : ℕ} (ξ : ℝ) (ρ : Mollifier d)
    (ε : Scale) (h : Distribution d) {ψ : Space d → ℝ} (hψ : Continuous ψ)
    {U : Set (Space d)} {x y : Space d} (hjoin : HigherDimLFPP.PcwJoined U x y)
    {a b C Z : ℝ} (ha : 0 < a) (hb : 0 < b) (hC : 0 < C)
    (hba : b ≤ C * a) (herror : ∀ z ∈ U, |mollify ρ ε h z - ψ z| ≤ Z) :
    (ENNReal.ofReal a)⁻¹ * lfppDistanceIn ξ ρ ε h U x y ≤
      ENNReal.ofReal (Real.exp (Real.log C + |ξ| * Z)) *
        ((ENNReal.ofReal b)⁻¹ * ENNReal.ofReal (HigherDimLFPP.lfppDistOn ξ ψ U x y)) := by
  have hd : lfppDistanceIn ξ ρ ε h U x y ≤ ENNReal.ofReal (Real.exp (|ξ| * Z)) *
      ENNReal.ofReal (HigherDimLFPP.lfppDistOn ξ ψ U x y) := by
    rw [lfppDistanceIn, weightedDistanceIn_eq_ofReal ξ (continuous_mollify ρ ε h) hjoin,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    exact ENNReal.ofReal_le_ofReal
      (HigherDimLFPP.lfppDistOn_le_exp_mul (continuous_mollify ρ ε h) hψ herror)
  have he : ENNReal.ofReal (Real.exp (Real.log C + |ξ| * Z)) =
      ENNReal.ofReal C * ENNReal.ofReal (Real.exp (|ξ| * Z)) := by
    rw [Real.exp_add, Real.exp_log hC, ENNReal.ofReal_mul hC.le]
  calc
    _ ≤ ((ENNReal.ofReal C * (ENNReal.ofReal b)⁻¹) *
        (ENNReal.ofReal (Real.exp (|ξ| * Z)) *
          ENNReal.ofReal (HigherDimLFPP.lfppDistOn ξ ψ U x y))) :=
      mul_le_mul' (i06_inverse_normalizer_le ha hb hC.le hba) hd
    _ = _ := by rw [he]; ac_rfl

/-- A local smooth-field correction transfers a `2q` source moment to a
`q` pinned moment, without independence. Both moment premises are explicit
integral bounds, rather than new section-input predicates. -/
theorem i06_pinned_point_moment_transfer (p : Parameters)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Distribution p.d) (hh : HigherDimLQGMetric.IsNormalizedLGF h P)
    (ε : Scale) (U : TopologicalSpace.Opens (Space p.d)) (x y : Space p.d)
    (hjoin : HigherDimLFPP.PcwJoined U x y)
    (X : Space p.d → Ω → ℝ) (hXc : ∀ ω, Continuous fun z => X z ω)
    (hXm : ∀ z, Measurable (X z)) (Z : Ω → ℝ) (hZm : Measurable Z)
    {b C q : ℝ} (ha : 0 < a p ε) (hb : 0 < b) (hC : 0 < C) (hq : 0 ≤ q)
    (hba : b ≤ C * a p ε)
    (herror : ∀ᵐ ω ∂P, ∀ z ∈ U, |mollify p.ρ ε (h ω) z - X z ω| ≤ Z ω)
    (M H : ℝ≥0∞)
    (hsource : (∫⁻ ω, ((ENNReal.ofReal b)⁻¹ *
        ENNReal.ofReal (HigherDimLFPP.lfppDistOn p.ξ.1 (fun z => X z ω) U x y)) ^ (2 * q)
      ∂P) ≤ M)
    (hgauss : (∫⁻ ω, ENNReal.ofReal
        (Real.exp ((2 * q) * (Real.log C + |p.ξ.1| * Z ω))) ∂P) ≤ H) :
    (∫⁻ g, ((ENNReal.ofReal (a p ε))⁻¹ * lfppDistanceIn p.ξ.1 p.ρ ε g U x y) ^ q
      ∂HigherDimLQGMetric.normLGFLaw p.d) ≤
        M ^ (1 / (2 : ℝ)) * H ^ (1 / (2 : ℝ)) := by
  have hFm : Measurable fun ω => (ENNReal.ofReal b)⁻¹ *
      ENNReal.ofReal (HigherDimLFPP.lfppDistOn p.ξ.1 (fun z => X z ω) U x y) :=
    measurable_const.mul (HigherDimLFPP.measurable_lfppDistOn hXc hXm U.isOpen _ _ _).ennreal_ofReal
  have hBm : Measurable fun ω => Real.log C + |p.ξ.1| * Z ω :=
    measurable_const.add (measurable_const.mul hZm)
  have hdom : ∀ᵐ ω ∂P,
      (ENNReal.ofReal (a p ε))⁻¹ * lfppDistanceIn p.ξ.1 p.ρ ε (h ω) U x y ≤
        ENNReal.ofReal (Real.exp (Real.log C + |p.ξ.1| * Z ω)) *
          ((ENNReal.ofReal b)⁻¹ *
            ENNReal.ofReal (HigherDimLFPP.lfppDistOn p.ξ.1 (fun z => X z ω) U x y)) := by
    filter_upwards [herror] with ω hω
    exact i06_normalized_lfpp_le_exp_mul p.ξ.1 p.ρ ε (h ω) (hXc ω)
      hjoin ha hb hC hba hω
  have hlaw : P.map h = HigherDimLQGMetric.normLGFLaw p.d :=
    wholeSpaceLaw_bridge ⟨p.d, p.dimension⟩ P hh
  have hgm : Measurable fun g : Distribution p.d =>
      ((ENNReal.ofReal (a p ε))⁻¹ * lfppDistanceIn p.ξ.1 p.ρ ε g U x y) ^ q :=
    (measurable_const.mul (measurable_lfppDistanceIn _ _ _ U.isOpen x y)).pow_const q
  rw [← hlaw, lintegral_map hgm hh.1.measurable]
  exact (i06_moment_transfer_exp_factor P _ _ _ hq hFm.aemeasurable hBm.aemeasurable hdom).trans
    (mul_le_mul' (ENNReal.rpow_le_rpow hsource (by norm_num))
      (ENNReal.rpow_le_rpow hgauss (by norm_num)))

end PositiveQMetric.Interfaces
