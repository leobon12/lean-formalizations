import PositiveQMetric.S12.BoundaryMomentNumerics
import PositiveQMetric.S12.LimitMoments
import PositiveQMetric.S12.IntrinsicCompact
import GaussianLQG.Probability.Gaussian
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Gaussian and point-moment factors in boundary-link estimates

SV-12.6, equation (12.8), paper p. 47, text lines 2480–2494.
The coarse increment may depend on the normalized point coordinate: the
proof uses Cauchy–Schwarz, with its exact variance coefficient. No limiting
metric covariance law is used.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace PositiveQMetric

/-- The Gaussian exponential integral in extended nonnegative reals,
including a degenerate Gaussian increment. -/
theorem lintegral_gaussian_exponential_rpow {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {Δ : Ω → ℝ} {V : ℝ≥0}
    (hΔ : HasLaw Δ (gaussianReal 0 V) μ) (ξ : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (ξ * Δ ω)) ^ p ∂μ) =
      ENNReal.ofReal (Real.exp ((V : ℝ) * (p * ξ) ^ 2 / 2)) := by
  have he (ω : Ω) : ENNReal.ofReal (Real.exp (ξ * Δ ω)) ^ p =
      ENNReal.ofReal (Real.exp ((p * ξ) * Δ ω)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hp, ← Real.exp_mul]
    congr 2
    ring
  simp_rw [he]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (GaussianLQG.integrable_exp_mul_of_hasLaw_gaussianReal hΔ (p * ξ))
    (Eventually.of_forall fun ω => (Real.exp_pos _).le),
    GaussianLQG.integral_exp_mul_of_hasLaw_gaussianReal hΔ]

/-- Cauchy–Schwarz in the exact local unit. `a` is the raw relative
normalizer; `Z` is the normalized buffered point coordinate. They need not
be independent of the coarse Gaussian increment. -/
theorem lintegral_boundary_scale_product_rpow_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {Δ : Ω → ℝ} {V : ℝ≥0} (hΔ : HasLaw Δ (gaussianReal 0 V) μ)
    {Z : Ω → ℝ≥0∞} (hZ : AEMeasurable Z μ)
    (a : ℝ≥0∞) (ξ : ℝ) {p : ℝ} (hp : 0 < p)
    {B : ℝ≥0∞} (hpoint : (∫⁻ ω, Z ω ^ (2 * p) ∂μ) ≤ B) :
    (∫⁻ ω, (a * ENNReal.ofReal (Real.exp (ξ * Δ ω)) * Z ω) ^ p ∂μ) ≤
      a ^ p * ENNReal.ofReal (Real.exp (p ^ 2 * ξ ^ 2 * (V : ℝ))) * B ^ (1 / 2 : ℝ) := by
  let A : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (ξ * Δ ω))
  have hA : AEMeasurable A μ :=
    (hΔ.aemeasurable.const_mul ξ).exp.ennreal_ofReal
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq μ
    (show (2 : ℝ).HolderConjugate 2 by norm_num [Real.holderConjugate_iff])
    (hA.pow_const p) (hZ.pow_const p)
  have hAint : (∫⁻ ω, (A ω ^ p) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (Real.exp (p ^ 2 * ξ ^ 2 * (V : ℝ))) := by
    simp_rw [← ENNReal.rpow_mul]
    rw [lintegral_gaussian_exponential_rpow μ hΔ ξ (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by norm_num), ← Real.exp_mul]
    congr 2
    ring
  have hZint : (∫⁻ ω, (Z ω ^ p) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ≤ B ^ (1 / 2 : ℝ) := by
    simp_rw [← ENNReal.rpow_mul]
    apply ENNReal.rpow_le_rpow _ (by norm_num)
    simpa only [mul_comm p 2] using hpoint
  calc
    (∫⁻ ω, (a * A ω * Z ω) ^ p ∂μ) =
        a ^ p * ∫⁻ ω, A ω ^ p * Z ω ^ p ∂μ := by
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
      simpa only [mul_assoc, Pi.mul_apply] using
        lintegral_const_mul'' (a ^ p) ((hA.pow_const p).mul (hZ.pow_const p))
    _ ≤ a ^ p * ((∫⁻ ω, (A ω ^ p) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ ω, (Z ω ^ p) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)) := mul_le_mul' le_rfl hcs
    _ ≤ _ := by rw [hAint, ← mul_assoc]; exact mul_le_mul' le_rfl hZint

/-- The raw normalizer and Gaussian increment combine into exactly the
exponent in (12.8). In particular the Gaussian coefficient is `p² ξ²`. -/
theorem boundary_scale_decay_identity {A : ℝ} (hA : 0 ≤ A)
    (p ξ θ C j : ℝ) :
    (A * (2 : ℝ) ^ (-j * θ)) ^ p *
        Real.exp (p ^ 2 * ξ ^ 2 * (j * Real.log 2 + C)) =
      A ^ p * Real.exp (p ^ 2 * ξ ^ 2 * C) *
        (2 : ℝ) ^ (-(p * θ - p ^ 2 * ξ ^ 2) * j) := by
  rw [Real.mul_rpow hA (Real.rpow_nonneg (by norm_num) _),
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_mul]
  simp only [mul_assoc]
  rw [← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

/-- Uniform prelimit boundary-link estimate before path extraction/Fatou.
The ratio bound is precisely Theorem 11.1(1); the variance bound is (2.5).
The common outer unit is represented by the raw ratio `a`, with no assumed
covariance law for the limiting metric. -/
theorem lintegral_boundary_scale_decay_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {Δ : Ω → ℝ} {V : ℝ≥0} (hΔ : HasLaw Δ (gaussianReal 0 V) μ)
    {Z : Ω → ℝ≥0∞} (hZ : AEMeasurable Z μ)
    {a A ξ Q η C : ℝ} (_ha : 0 ≤ a) (hA : 0 < A)
    {p : ℝ} (hp : 0 < p) {B : ℝ≥0∞}
    (hpoint : (∫⁻ ω, Z ω ^ (2 * p) ∂μ) ≤ B)
    (j : ℕ) (hratio : a ≤ A * (2 : ℝ) ^ (-(j : ℝ) * (ξ * Q - η)))
    (hvar : (V : ℝ) ≤ (j : ℝ) * Real.log 2 + C) :
    (∫⁻ ω, (ENNReal.ofReal a * ENNReal.ofReal (Real.exp (ξ * Δ ω)) * Z ω) ^ p ∂μ) ≤
      (ENNReal.ofReal (A ^ p * Real.exp (p ^ 2 * ξ ^ 2 * C)) * B ^ (1 / 2 : ℝ)) *
        ENNReal.ofReal ((2 : ℝ) ^ (-(p * (ξ * Q - η) - p ^ 2 * ξ ^ 2) * (j : ℝ))) := by
  apply (lintegral_boundary_scale_product_rpow_le μ hΔ hZ (ENNReal.ofReal a) ξ hp hpoint).trans
  have hr : ENNReal.ofReal a ^ p ≤
      ENNReal.ofReal ((A * (2 : ℝ) ^ (-(j : ℝ) * (ξ * Q - η))) ^ p) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hratio) hp.le
  have hv : ENNReal.ofReal (Real.exp (p ^ 2 * ξ ^ 2 * (V : ℝ))) ≤
      ENNReal.ofReal (Real.exp (p ^ 2 * ξ ^ 2 * ((j : ℝ) * Real.log 2 + C))) := by
    apply ENNReal.ofReal_le_ofReal
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hvar (by positivity))
  apply (mul_le_mul' (mul_le_mul' hr hv) le_rfl).trans_eq
  rw [← ENNReal.ofReal_mul (by positivity), boundary_scale_decay_identity hA.le,
    ENNReal.ofReal_mul (by positivity)]
  ac_rfl

/-- Multiplying by the converging outer-unit factor preserves the intrinsic
lower limit. The convention includes infinite prelimit and limit distances. -/
theorem normalized_link_le_liminf {d : ℝ≥0∞} {dn un : ℕ → ℝ≥0∞}
    {u : ℝ≥0∞} (hd : d ≤ liminf dn atTop) (hu : Tendsto un atTop (𝓝 u)) :
    2 * d / u ≤ liminf (fun n => 2 * dn n / un n) atTop := by
  have hfactor : Tendsto (fun n => (2 : ℝ≥0∞) / un n) atTop (𝓝 (2 / u)) :=
    ENNReal.Tendsto.const_div hu (Or.inr (by norm_num))
  have hmul := ENNReal.le_liminf_mul (u := dn) (v := fun n => (2 : ℝ≥0∞) / un n)
    (f := atTop)
  rw [hfactor.liminf_eq] at hmul
  calc
    2 * d / u = d * (2 / u) := by simp only [div_eq_mul_inv]; ac_rfl
    _ ≤ liminf (dn * fun n => 2 / un n) atTop :=
      (mul_le_mul' hd (le_rfl : 2 / u ≤ 2 / u)).trans hmul
    _ = _ := by
      congr 1
      funext n
      simp only [Pi.mul_apply, div_eq_mul_inv]
      ac_rfl

/-- A smaller point-moment order has a common finite bound under the same
probability law. This avoids assuming that the point coordinate is bounded. -/
theorem lintegral_lower_rpow_le_one_add {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Z : Ω → ℝ≥0∞}
    (hZ : AEMeasurable Z μ) {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) :
    (∫⁻ ω, Z ω ^ p ∂μ) ≤ 1 + ∫⁻ ω, Z ω ^ q ∂μ := by
  calc
    (∫⁻ ω, Z ω ^ p ∂μ) ≤ ∫⁻ ω, 1 + Z ω ^ q ∂μ := by
      apply lintegral_mono
      intro ω
      by_cases h : Z ω ≤ 1
      · exact (ENNReal.rpow_le_one h hp).trans le_self_add
      · exact (ENNReal.rpow_le_rpow_of_exponent_le (le_of_not_ge h) hpq).trans le_add_self
    _ = _ := by rw [lintegral_add_right' _ (hZ.pow_const q)]; simp

/-- Fatou with a bound valid for all sufficiently fine cutoffs. Initial
coarse cutoffs have no role in the enhanced-limit moment estimate. -/
theorem lintegral_rpow_le_of_liminf_eventual_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {X : Ω → ℝ≥0∞} {Xn : ℕ → Ω → ℝ≥0∞}
    (hXn : ∀ n, AEMeasurable (Xn n) μ) {p : ℝ} (hp : 0 < p)
    (hlower : ∀ᵐ ω ∂μ, X ω ≤ liminf (fun n => Xn n ω) atTop)
    {C : ℝ≥0∞} (hbound : ∀ᶠ n in atTop, (∫⁻ ω, Xn n ω ^ p ∂μ) ≤ C) :
    (∫⁻ ω, X ω ^ p ∂μ) ≤ C := by
  calc
    (∫⁻ ω, X ω ^ p ∂μ) ≤ ∫⁻ ω, liminf (fun n => Xn n ω ^ p) atTop ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hlower] with ω hω
      rw [← rpow_liminf_nat _ hp]
      exact ENNReal.rpow_le_rpow hω hp.le
    _ ≤ liminf (fun n => ∫⁻ ω, Xn n ω ^ p ∂μ) atTop :=
      lintegral_liminf_le' fun n => (hXn n).pow_const p
    _ ≤ C := le_trans liminf_le_limsup (limsup_le_of_le (h := hbound))

/-- SV-12.6, (12.8), for actual intrinsic distances in the enlarged cone
buffers. All stochastic hypotheses are separately named facts from the
preceding sections; compact extraction and Fatou, rather than limit-metric
covariance, pass the estimate to the actual limiting metric.

`X` in the exact coordinate-change input is literally twice the prelimit
buffered intrinsic distance divided by the common outer prelimit unit.
`c` is the retained raw normalizer `r*a_(ε_n/r)/a_(ε_n)` and `Z` is the
normalized fixed-shape coordinate from that exact prelimit identity. -/
theorem boundary_link_moment {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Dn : ℕ → Ω → ExtMetric (Space d)) (D : Ω → ExtMetric (Space d))
    (V K O : ℕ → Set (Space d)) (y : ℕ → Space d)
    (hK : ∀ j, IsCompact (K j)) (hVK : ∀ j, V j ⊆ K j) (hKO : ∀ j, K j ⊆ O j)
    (hy : ∀ j, y j ∈ V j ∧ y (j + 1) ∈ V j)
    (hextract : ∀ᵐ ω ∂μ, CompactPathExtractionInput (fun n => Dn n ω) (D ω))
    (unitn : ℕ → Ω → ℝ≥0∞) (unit : Ω → ℝ≥0∞)
    (hun : ∀ n, AEMeasurable (unitn n) μ)
    (hunitconv : ∀ᵐ ω ∂μ, Tendsto (fun n => unitn n ω) atTop (𝓝 (unit ω)))
    (hcoord : ∀ j n, AEMeasurable
      (fun ω => (Dn n ω).internal (V j)
        (⟨y j, (hy j).1⟩, ⟨y (j + 1), (hy j).2⟩)) μ)
    (Z : ℕ → ℕ → Ω → ℝ≥0∞) (hZ : ∀ j n, AEMeasurable (Z j n) μ)
    (c : ℕ → ℝ → ℝ) (r ξ Q : ℝ) (hξ : 0 < ξ) (hQ : 0 < Q)
    (Δ : ℕ → ℕ → Ω → ℝ) (variance : ℕ → ℝ≥0) (Cgeom q B : ℝ)
    (hratio : RelativeNormalizerDecayInput c r ξ Q)
    (hGaussian : CoarseIncrementGaussianInput μ Δ variance Cgeom)
    (hpoint : BufferedPointMomentInput μ Z q B)
    (hscale : PrelimitScaleCoordinateInput μ
      (fun j n ω => (2 * (Dn n ω).internal (V j)
        (⟨y j, (hy j).1⟩, ⟨y (j + 1), (hy j).2⟩)) / unitn n ω)
      Z c r ξ Δ) :
    ∃ p β C : ℝ, 0 < p ∧ p ≤ 1 ∧ 0 < β ∧ 0 < C ∧ ∀ j : ℕ,
      (∫⁻ ω, ((2 * (D ω).internal (O j)
        (⟨y j, hKO j (hVK j (hy j).1)⟩,
         ⟨y (j + 1), hKO j (hVK j (hy j).2)⟩)) / unit ω) ^ p ∂μ) ≤
        ENNReal.ofReal (C * (2 : ℝ) ^ (-β * (j : ℝ))) := by
  obtain ⟨p, β, hp, hp1, hpq, _, hβ, _, hβpos⟩ :=
    exists_boundary_moment_exponents hξ hQ hpoint.1
  have hpq' : p ≤ q := by linarith
  obtain ⟨A, hA, hAratio⟩ := hratio (ξ * Q / 4) (by positivity)
  let B' : ℝ≥0∞ := 1 + ENNReal.ofReal B
  let C' : ℝ≥0∞ := ENNReal.ofReal (A ^ p * Real.exp (p ^ 2 * ξ ^ 2 * Cgeom)) *
    B' ^ (1 / 2 : ℝ)
  have hCfin : C' ≠ ∞ := by dsimp [C', B']; finiteness
  have hCpos : 0 < C' := by dsimp [C', B']; positivity
  refine ⟨p, β, C'.toReal, hp, hp1, hβpos, ENNReal.toReal_pos hCpos.ne' hCfin, ?_⟩
  intro j
  have hXn (n : ℕ) : AEMeasurable
      (fun ω => (2 * (Dn n ω).internal (V j)
        (⟨y j, (hy j).1⟩, ⟨y (j + 1), (hy j).2⟩)) / unitn n ω) μ :=
    ((hcoord j n).const_mul 2).div (hun n)
  have hlower : ∀ᵐ ω ∂μ, (2 * (D ω).internal (O j)
      (⟨y j, hKO j (hVK j (hy j).1)⟩,
       ⟨y (j + 1), hKO j (hVK j (hy j).2)⟩)) / unit ω ≤
      liminf (fun n => (2 * (Dn n ω).internal (V j)
        (⟨y j, (hy j).1⟩, ⟨y (j + 1), (hy j).2⟩)) / unitn n ω) atTop := by
    filter_upwards [hextract, hunitconv] with ω he hu
    exact normalized_link_le_liminf
      (intrinsic_le_liminf_of_compact_buffer (fun n => Dn n ω) (D ω) he
        (hK j) (hVK j) (hKO j) ⟨y j, (hy j).1⟩ ⟨y (j + 1), (hy j).2⟩) hu
  have hevent : ∀ᶠ n in atTop,
      (∫⁻ ω, ((2 * (Dn n ω).internal (V j)
        (⟨y j, (hy j).1⟩, ⟨y (j + 1), (hy j).2⟩)) / unitn n ω) ^ p ∂μ) ≤
        C' * ENNReal.ofReal ((2 : ℝ) ^ (-β * (j : ℝ))) := by
    filter_upwards [hAratio j] with n hn
    have hpoint' : (∫⁻ ω, Z j n ω ^ (2 * p) ∂μ) ≤ B' := by
      exact (lintegral_lower_rpow_le_one_add μ (hZ j n) (by positivity : 0 ≤ 2 * p)
        (by linarith : 2 * p ≤ 2 * q)).trans (add_le_add le_rfl (hpoint.2.2 j n))
    have hbound := lintegral_boundary_scale_decay_le μ (hGaussian.1 j n) (hZ j n)
      (div_nonneg hn.2.1.le hn.1.le) hA hp hpoint' j hn.2.2 (hGaussian.2 j)
    rw [← hβ] at hbound
    have heq := lintegral_congr_ae ((hscale j n).mono fun ω h => congrArg (fun z => z ^ p) h)
    exact heq.trans_le hbound
  have hresult := lintegral_rpow_le_of_liminf_eventual_bound μ hXn hp hlower hevent
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hCfin]
  exact hresult

end PositiveQMetric

#print axioms PositiveQMetric.lintegral_gaussian_exponential_rpow
#print axioms PositiveQMetric.lintegral_boundary_scale_product_rpow_le

#print axioms PositiveQMetric.lintegral_boundary_scale_decay_le

#print axioms PositiveQMetric.boundary_link_moment
