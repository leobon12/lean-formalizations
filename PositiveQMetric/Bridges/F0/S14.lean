import PositiveQMetric.S14.CoreInputs
import PositiveQMetric.Field.KernelSplit
import PositiveQMetric.Field.GaussianPairing
import PositiveQMetric.S13.FineScaling
import HigherDimLQGMetric.Sphere.Cov
import HigherDimLQGMetric.Sphere.Var
import HigherDimLQGMetric.Sphere.Mol
import HigherDimLQGMetric.Sphere.Proc
import HigherDimLQGMetric.Field.SphereAvgBasic
import HigherDimLQGMetric.LGF.BoxField

/-!
# F-0 export for §13.3 (PR-SV-14's named §2 input)

`S14.CoarseSphereAverageIncrementInput` (Lemma 2.1 / (2.3); SV-01.9, SV-02.3) for the actual
pre-pinned realization `H` of F-0 (pairings `W(testNoiseVector K (smoothPinnedTest φ))`,
`exists_smoothPinned_realization`) and every continuous version `G` of the coarse point field
`W(wnsPt K s ·)`: for `s ≤ r`, `G(z) − H_r(z)` is centred Gaussian with

`E[(G(z) − H_r(z))²] ≤ 4 (A + log(r/s))`,

`A` depending only on `d` and `K`. With `ψ = sphMol s z s` (the radius-`s` sphere mollified at
scale `s`, a nonnegative unit-mass test supported in `B(z, 2s)`), and the fine version
`F = H − G` below `s`, the exact identity `G(z) − H_r(z) = T₁ + T₂ + T₃ + T₄` holds with

* `T₁ = ∫ ψ(x)(G(z) − G(x))dx`: `E T₁² ≤ 4L` (Jensen, Tonelli, coarse increment bound);
* `T₂ = −F(ψ)`: `E T₂² = ‖fineVector K 1 (sphBump 0 0 1)‖²` exactly (S13 `fineVector_affine`);
* `T₃ = H(ψ) − H_s(z)`: `E T₃² ≤ C₃` (library `exists_integral_sq_sphIncProc_le`);
* `T₄ = H_s(z) − H_r(z)`: `Var T₄ ≤ log(r/s) + K₁` (library variance lemma).

Gaussianity: `G(z) − H_r(z) = −(H − G(z))_r(z)` and F-0 `gaussian_sphere_pairing`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace PositiveQMetric.Bridges

open HigherDimLQGMetric

section Helpers

variable {d : ℕ}

/-- `E[W(f)²] = ‖f‖²`. -/
theorem integral_sq_whiteNoise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (f : WhiteNoiseIndex d) :
    ∫ ω, W f ω ^ 2 ∂P = ‖f‖ ^ 2 := by
  rw [← hW.variance_eq f, variance_of_integral_eq_zero (hW.measurable f).aemeasurable
    (hW.integral_eq_zero f)]

/-- Jensen for a probability density: `(∫ψf)² ≤ ∫ψf²`. -/
theorem sq_integral_mul_le {ψ f : Space d → ℝ} (hψc : Continuous ψ) (hψs : HasCompactSupport ψ)
    (hψ0 : ∀ x, 0 ≤ ψ x) (hψ1 : ∫ x, ψ x = 1) (hf : Continuous f) :
    (∫ x, ψ x * f x) ^ 2 ≤ ∫ x, ψ x * f x ^ 2 := by
  set m := ∫ x, ψ x * f x
  have i0 : Integrable ψ := hψc.integrable_of_hasCompactSupport hψs
  have i1 : Integrable fun x => ψ x * f x :=
    (hψc.mul hf).integrable_of_hasCompactSupport hψs.mul_right
  have i2 : Integrable fun x => ψ x * f x ^ 2 :=
    (hψc.mul (hf.pow 2)).integrable_of_hasCompactSupport hψs.mul_right
  have hnn : 0 ≤ ∫ x, ψ x * (f x - m) ^ 2 :=
    integral_nonneg fun x => mul_nonneg (hψ0 x) (sq_nonneg _)
  have he : (fun x => ψ x * (f x - m) ^ 2) =
      fun x => (ψ x * f x ^ 2 - 2 * m * (ψ x * f x)) + m ^ 2 * ψ x := by
    funext x; ring
  have hsplit : (∫ x, ψ x * (f x - m) ^ 2) = (∫ x, ψ x * f x ^ 2) - 2 * m * m + m ^ 2 * 1 := by
    rw [he]
    have ha := integral_add (μ := volume) (f := fun x => ψ x * f x ^ 2 - 2 * m * (ψ x * f x))
      (g := fun x => m ^ 2 * ψ x) (i2.sub (i1.const_mul _)) (i0.const_mul _)
    have hb := integral_sub (μ := volume) (f := fun x => ψ x * f x ^ 2)
      (g := fun x => 2 * m * (ψ x * f x)) i2 (i1.const_mul _)
    rw [ha, hb, integral_const_mul, integral_const_mul, hψ1]
  rw [hsplit] at hnn
  nlinarith

/-- The mollified sphere vanishes outside `B(z, r + ε)`. -/
theorem sphMol_eq_zero_of_far {ε r : ℝ} (hε : 0 < ε) (hr : 0 ≤ r) (z y : Space d)
    (h : r + ε ≤ ‖y - z‖) : sphMol ε z r y = 0 := by
  rw [sphMol_apply hε.ne']
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_unitSphereProb_norm_le d] with u hu
  have hfar : 1 ≤ ‖ε⁻¹ • (y - (z + r • u))‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε), ← div_eq_inv_mul,
      le_div_iff₀ hε, one_mul]
    have h1 : ‖r • u‖ ≤ r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
      exact mul_le_of_le_one_right hr hu
    have h2 : ‖y - z‖ ≤ ‖y - (z + r • u)‖ + ‖r • u‖ := by
      calc ‖y - z‖ = ‖(y - (z + r • u)) + r • u‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    linarith
  have := theta_eq_zero (d := d) hfar
  simp only [Pi.zero_apply]
  rw [show bumpTest 0 0 (ε⁻¹ • (y - (z + r • u))) = theta d (ε⁻¹ • (y - (z + r • u))) from rfl,
    this, mul_zero]

end Helpers

section Gaussian

variable {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {W : WhiteNoiseIndex d → Ω → ℝ}

/-- `G(z) − H_r(z)` is centred Gaussian: it is `−(H − G(z))_r(z)`, the sphere average of a
Gaussian whole-space LGF (F-0 `gaussian_sphere_pairing`). -/
theorem gaussian_coarse_sub_sphereAvg (hd : 2 ≤ d) (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {H : Ω → Distribution d} (hHm : Measurable H)
    (hp : ∀ φ : Test d, (fun ω => H ω φ) =ᵐ[P] W (testNoiseVector K (smoothPinnedTest φ)))
    (s r : Scale) (z : Space d) {G : Space d → Ω → ℝ} (hGm : ∀ x, Measurable (G x))
    (hGW : ∀ x, G x =ᵐ[P] W (KernelBand.wnsPt K s.1 x)) :
    HasGaussianLaw (fun ω => G z ω - sphereAvg (H ω) r.1 z) P ∧
      ∫ ω, (G z ω - sphereAvg (H ω) r.1 z) ∂P = 0 := by
  have := hW.isProbabilityMeasure
  have hLGF := isWholeSpaceLGF_of_smoothPinned_realization hW K hHm hp
  let H'' : Ω → Distribution d := fun ω => addConst (H ω) (-G z ω)
  have hL'' : IsWholeSpaceLGF H'' P := hLGF.addConst (hGm z).neg
  let v : Test d → WhiteNoiseIndex d := fun φ =>
    testNoiseVector K (smoothPinnedTest φ) - (∫ x, φ x) • KernelBand.wnsPt K s.1 z
  have hpair : ∀ φ : Test d, (fun ω => H'' ω φ) =ᵐ[P] W (v φ) := by
    intro φ
    filter_upwards [hp φ, hGW z, hW.sub_ae (testNoiseVector K (smoothPinnedTest φ))
      ((∫ x, φ x) • KernelBand.wnsPt K s.1 z), hW.smul_ae (∫ x, φ x) (KernelBand.wnsPt K s.1 z)]
      with ω h1 h2 h3 h4
    simp only [H'', v, addConst_apply, h3, h4, h1, h2]
    ring
  have hG'' : IsGaussianProcess (fun (φ : Test d) ω => H'' ω φ) P :=
    (hW.isGaussianProcess_comp v).congr fun φ => (hpair φ).symm
  have h0'' : ∀ φ : Test d, ∫ ω, H'' ω φ ∂P = 0 := fun φ => by
    rw [integral_congr_ae (hpair φ), hW.integral_eq_zero]
  obtain ⟨hGauss, hmean, -⟩ := gaussian_sphere_pairing hd hL'' hG'' h0'' r z
  have he : (fun ω => -sphereAvg (H'' ω) r.1 z) =ᵐ[P]
      fun ω => G z ω - sphereAvg (H ω) r.1 z := by
    filter_upwards [hLGF.ae_exists_tendsto_sphereAvgSeq hd r.2 z] with ω ⟨a, ha⟩
    rw [sphereAvg_addConst_of_tendsto (by omega) ha]
    ring
  refine ⟨hGauss.fun_neg.congr he, ?_⟩
  rw [← integral_congr_ae he, integral_neg, hmean, neg_zero]

end Gaussian

section Moments

variable {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {W : WhiteNoiseIndex d → Ω → ℝ}

omit [NeZero d] in
/-- The own-scale mollified sphere is the exact rescaling of the unit one. -/
theorem sphMol_self_eq (s : Scale) (z : Space d) :
    sphMol s.1 z s.1 = (s.1 ^ d)⁻¹ • testAffinePull s.1 z (sphBump 0 0 1) := by
  rw [sphMol, div_self s.2.ne']

/-- **`T₂`**: the second moment of the fine pairing with the own-scale mollified sphere is
the fixed number `‖fineVector K 1 (sphBump 0 0 1)‖²`, for every cutoff and center. -/
theorem integral_sq_fine_sphMol (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {H : Ω → Distribution d}
    (hp : ∀ φ : Test d, (fun ω => H ω φ) =ᵐ[P] W (testNoiseVector K (smoothPinnedTest φ)))
    (s : Scale) (z : Space d) {G : Space d → Ω → ℝ} (hGc : ∀ ω, Continuous fun x => G x ω)
    (hGm : ∀ x, Measurable (G x)) (hGW : ∀ x, G x =ᵐ[P] W (KernelBand.wnsPt K s.1 x)) :
    ∫ ω, ((H ω - ofCont ⟨fun x => G x ω, hGc ω⟩) (sphMol s.1 z s.1)) ^ 2 ∂P =
      ‖fineVector K ⟨1, one_pos⟩ (sphBump 0 0 1)‖ ^ 2 := by
  set ψ' : Test d := testAffinePull s.1 z (sphBump 0 0 1)
  have hae := KernelBand.ae_fine_apply K hW hp s hGc hGm hGW ψ'
  have hcongr : (fun ω => ((H ω - ofCont ⟨fun x => G x ω, hGc ω⟩) (sphMol s.1 z s.1)) ^ 2)
      =ᵐ[P] fun ω => ((s.1 ^ d)⁻¹) ^ 2 * W (KernelBand.wnsFine K s.1 ψ') ω ^ 2 := by
    filter_upwards [hae] with ω hω
    rw [sphMol_self_eq, map_smul, smul_eq_mul, hω, mul_pow]
  have haff := S13.fineVector_affine K s ⟨1, one_pos⟩ z (sphBump 0 0 1)
  rw [show (⟨s.1 * 1, mul_pos s.2 one_pos⟩ : Scale) = s from Subtype.ext (mul_one _)] at haff
  rw [integral_congr_ae hcongr, integral_const_mul, integral_sq_whiteNoise hW,
    ← fineVector_eq_wnsFine, ← mul_pow,
    ← norm_smul_of_nonneg (inv_nonneg.mpr (pow_nonneg s.2.le d)), haff,
    LinearIsometryEquiv.norm_map]

/-- **`T₁`**: the averaged coarse oscillation over the own-scale mollified sphere. -/
theorem integral_sq_coarse_osc_le (hW : IsWhiteNoise P W) (K : NoiseKernel d) {L : ℝ}
    (hL0 : 0 ≤ L) (hL : ∀ b : Scale, ∀ x y : Space d,
      ‖coarseVector K b x - coarseVector K b y‖ ^ 2 ≤ L * ‖x - y‖ ^ 2 / b.1 ^ 2)
    (s : Scale) (z : Space d) {G : Space d → Ω → ℝ} (hGc : ∀ ω, Continuous fun x => G x ω)
    (hGm : ∀ x, Measurable (G x)) (hGW : ∀ x, G x =ᵐ[P] W (KernelBand.wnsPt K s.1 x)) :
    ∫ ω, (∫ x, sphMol s.1 z s.1 x * (G z ω - G x ω)) ^ 2 ∂P ≤ 4 * L := by
  have := hW.isProbabilityMeasure
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  set ψ : Test d := sphMol s.1 z s.1
  have hψc : Continuous ψ := ψ.continuous
  have hψs : HasCompactSupport ψ := ψ.hasCompactSupport
  have hψ0 : ∀ x, 0 ≤ ψ x := sphMol_nonneg s.2 z s.1
  have hψ1 : ∫ x, ψ x = 1 := integral_sphMol hd1 s.2 z s.1
  -- joint measurability
  have hGj : Measurable fun p : Space d × Ω => G p.1 p.2 :=
    measurable_uncurry_of_continuous_of_measurable hGc hGm
  have hFj : Measurable fun p : Ω × Space d => ψ p.2 * (G z p.1 - G p.2 p.1) ^ 2 :=
    (hψc.measurable.comp measurable_snd).mul
      ((((hGm z).comp measurable_fst).sub (hGj.comp measurable_swap)).pow_const 2)
  have hT1m : Measurable fun ω => ∫ x, ψ x * (G z ω - G x ω) := by
    have hj : Measurable fun p : Ω × Space d => ψ p.2 * (G z p.1 - G p.2 p.1) :=
      (hψc.measurable.comp measurable_snd).mul
        (((hGm z).comp measurable_fst).sub (hGj.comp measurable_swap))
    exact (hj.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  -- pointwise second moments
  have hm2 : ∀ x : Space d, ∫ ω, (G z ω - G x ω) ^ 2 ∂P =
      ‖coarseVector K s z - coarseVector K s x‖ ^ 2 := by
    intro x
    have hv : KernelBand.wnsPt K s.1 z - KernelBand.wnsPt K s.1 x =
        coarseVector K s z - coarseVector K s x := by
      rw [← KernelBand.wnsPt_sub_origin K s z, ← KernelBand.wnsPt_sub_origin K s x]
      abel
    have he : (fun ω => (G z ω - G x ω) ^ 2) =ᵐ[P]
        fun ω => W (coarseVector K s z - coarseVector K s x) ω ^ 2 := by
      filter_upwards [hGW z, hGW x, hW.sub_ae (KernelBand.wnsPt K s.1 z)
        (KernelBand.wnsPt K s.1 x)] with ω h1 h2 h3
      rw [← hv, h3, h1, h2]
    rw [integral_congr_ae he, integral_sq_whiteNoise hW]
  have hmb : ∀ x : Space d, ψ x ≠ 0 →
      ∫ ω, (G z ω - G x ω) ^ 2 ∂P ≤ 4 * L := by
    intro x hx
    have hfar : ‖x - z‖ < s.1 + s.1 := by
      by_contra hn
      exact hx (sphMol_eq_zero_of_far s.2 s.2.le z x (not_lt.mp hn))
    rw [hm2]
    refine (hL s z x).trans ?_
    have hzx : ‖z - x‖ ^ 2 ≤ (2 * s.1) ^ 2 := by
      rw [norm_sub_rev]
      exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
    have hs2 : 0 < s.1 ^ 2 := by have := s.2; positivity
    rw [div_le_iff₀ hs2]
    nlinarith
  -- the lintegral estimate
  have hint_x : ∀ ω, Integrable fun x => ψ x * (G z ω - G x ω) ^ 2 := fun ω =>
    (hψc.mul ((continuous_const.sub (hGc ω)).pow 2)).integrable_of_hasCompactSupport
      hψs.mul_right
  have hlin : ∫⁻ ω, ENNReal.ofReal (∫ x, ψ x * (G z ω - G x ω) ^ 2) ∂P ≤
      ENNReal.ofReal (4 * L) := by
    calc ∫⁻ ω, ENNReal.ofReal (∫ x, ψ x * (G z ω - G x ω) ^ 2) ∂P
        = ∫⁻ ω, (∫⁻ x, ENNReal.ofReal (ψ x * (G z ω - G x ω) ^ 2)) ∂P := by
          refine lintegral_congr fun ω => ?_
          exact ofReal_integral_eq_lintegral_ofReal (hint_x ω)
            (Eventually.of_forall fun x => mul_nonneg (hψ0 x) (sq_nonneg _))
      _ = ∫⁻ x, ∫⁻ ω, ENNReal.ofReal (ψ x * (G z ω - G x ω) ^ 2) ∂P := by
          exact lintegral_lintegral_swap (ENNReal.measurable_ofReal.comp hFj).aemeasurable
      _ = ∫⁻ x, ENNReal.ofReal (ψ x) * ∫⁻ ω, ENNReal.ofReal ((G z ω - G x ω) ^ 2) ∂P := by
          refine lintegral_congr fun x => ?_
          simp_rw [ENNReal.ofReal_mul (hψ0 x)]
          exact lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
            (((hGm z).sub (hGm x)).pow_const 2))
      _ ≤ ∫⁻ x, ENNReal.ofReal (ψ x) * ENNReal.ofReal (4 * L) := by
          refine lintegral_mono fun x => ?_
          by_cases hx : ψ x = 0
          · simp [hx]
          · gcongr
            have hmem : Integrable (fun ω => (G z ω - G x ω) ^ 2) P := by
              have hm : MemLp (fun ω => G z ω - G x ω) 2 P :=
                ((hW.memLp (KernelBand.wnsPt K s.1 z) 2 (by norm_num)).ae_eq (hGW z).symm).sub
                  ((hW.memLp (KernelBand.wnsPt K s.1 x) 2 (by norm_num)).ae_eq (hGW x).symm)
              exact hm.integrable_sq
            rw [← ofReal_integral_eq_lintegral_ofReal hmem
              (Eventually.of_forall fun ω => sq_nonneg _)]
            exact ENNReal.ofReal_le_ofReal (hmb x hx)
      _ = ENNReal.ofReal (4 * L) := by
          have hmul := lintegral_mul_const (μ := (volume : Measure (Space d)))
            (ENNReal.ofReal (4 * L)) (f := fun x => ENNReal.ofReal (ψ x))
            (ENNReal.measurable_ofReal.comp hψc.measurable)
          rw [hmul, ← ofReal_integral_eq_lintegral_ofReal
              (hψc.integrable_of_hasCompactSupport hψs) (Eventually.of_forall hψ0), hψ1,
            ENNReal.ofReal_one, one_mul]
  -- Jensen and conclusion
  have hJ : ∀ ω, (∫ x, ψ x * (G z ω - G x ω)) ^ 2 ≤ ∫ x, ψ x * (G z ω - G x ω) ^ 2 :=
    fun ω => sq_integral_mul_le hψc hψs hψ0 hψ1 (continuous_const.sub (hGc ω))
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => sq_nonneg _)
    (hT1m.pow_const 2).aestronglyMeasurable]
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  exact (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (hJ ω)).trans hlin

end Moments

section Main

variable {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {W : WhiteNoiseIndex d → Ω → ℝ}

theorem sq_sum4_le (a b c e : ℝ) : (a + b + c + e) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - e), sq_nonneg (b - c),
    sq_nonneg (b - e), sq_nonneg (c - e)]

/-- The uniform second-moment bound `E[(G(z) − H_r(z))²] ≤ 4(A + log(r/s))` for `s ≤ r`. -/
theorem exists_integral_sq_coarse_sub_sphereAvg_le (hd : 2 ≤ d) (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {H : Ω → Distribution d} (hHm : Measurable H)
    (hp : ∀ φ : Test d, (fun ω => H ω φ) =ᵐ[P] W (testNoiseVector K (smoothPinnedTest φ))) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (s r : Scale), s.1 ≤ r.1 → ∀ (z : Space d) (G : Space d → Ω → ℝ),
      (∀ ω, Continuous fun x => G x ω) → (∀ x, Measurable (G x)) →
      (∀ x, G x =ᵐ[P] W (KernelBand.wnsPt K s.1 x)) →
      ∫ ω, (G z ω - sphereAvg (H ω) r.1 z) ^ 2 ∂P ≤ 4 * (A + Real.log (r.1 / s.1)) := by
  have := hW.isProbabilityMeasure
  have hLGF := isWholeSpaceLGF_of_smoothPinned_realization hW K hHm hp
  obtain ⟨L, hL0, hL⟩ := exists_norm_coarseVector_sub_sq_le K
  obtain ⟨K₁, hK₁⟩ := exists_abs_variance_sphereAvg_sub_sub_log_le (d := d) hd 0
  obtain ⟨C₃, hC₃0, hC₃⟩ := exists_integral_sq_sphIncProc_le (d := d) hd
  set c₂ := ‖fineVector K ⟨1, one_pos⟩ (sphBump 0 0 1)‖ ^ 2
  refine ⟨4 * L + c₂ + C₃ + max K₁ 0, by positivity, fun s r hsr z G hGc hGm hGW => ?_⟩
  set ψ : Test d := sphMol s.1 z s.1
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hψ1 : ∫ x, ψ x = 1 := integral_sphMol hd1 s.2 z s.1
  let F : Ω → Distribution d := fun ω => H ω - ofCont ⟨fun x => G x ω, hGc ω⟩
  let T1 : Ω → ℝ := fun ω => ∫ x, ψ x * (G z ω - G x ω)
  let T2 : Ω → ℝ := fun ω => -(F ω ψ)
  let T3 : Ω → ℝ := fun ω => H ω ψ - sphereAvg (H ω) s.1 z
  let T4 : Ω → ℝ := fun ω => sphereAvg (H ω) s.1 z - sphereAvg (H ω) r.1 z
  -- the exact decomposition
  have hdec : ∀ ω, G z ω - sphereAvg (H ω) r.1 z = T1 ω + T2 ω + T3 ω + T4 ω := by
    intro ω
    have hFψ : F ω ψ = H ω ψ - ∫ x, ψ x * G x ω := by
      simp only [F, sub_apply, ofCont_apply, ContinuousMap.coe_mk]
    have hi1 : Integrable fun x => ψ x * G z ω :=
      (ψ.continuous.mul continuous_const).integrable_of_hasCompactSupport
        ψ.hasCompactSupport.mul_right
    have hi2 : Integrable fun x => ψ x * G x ω :=
      (ψ.continuous.mul (hGc ω)).integrable_of_hasCompactSupport ψ.hasCompactSupport.mul_right
    have hT1 : T1 ω = G z ω - ∫ x, ψ x * G x ω := by
      have he : (fun x => ψ x * (G z ω - G x ω)) = fun x => ψ x * G z ω - ψ x * G x ω := by
        funext x; ring
      simp only [T1]
      rw [he, integral_sub hi1 hi2, integral_mul_const, hψ1, one_mul]
    simp only [T2, T3, T4]
    rw [hT1, hFψ]
    ring
  -- second moments of the four terms
  have hT1b : ∫ ω, T1 ω ^ 2 ∂P ≤ 4 * L :=
    integral_sq_coarse_osc_le hW K hL0 hL s z hGc hGm hGW
  have hT2b : ∫ ω, T2 ω ^ 2 ∂P = c₂ := by
    simp only [T2, neg_sq]
    exact integral_sq_fine_sphMol hW K hp s z hGc hGm hGW
  let p : SphPt d := ⟨s.1, s.1, z, s.2.le, s.2⟩
  let q : SphPt d := ⟨0, s.1, z, le_rfl, s.2⟩
  obtain ⟨hG3, -, h3sq, h3le⟩ := hC₃ hLGF p q
  have hT3eq : sphIncProc H (.inl (p, q)) = T3 := by
    funext ω
    simp only [sphIncProc, p, q, T3, sphProc, if_neg s.2.ne', if_true, ψ]
  have hT3b : ∫ ω, T3 ω ^ 2 ∂P ≤ C₃ := by
    rw [← hT3eq, h3sq]
    refine h3le.trans (le_of_eq ?_)
    simp only [SphPt.dist, p, q, sub_self, norm_zero, abs_zero, zero_add, sub_zero,
      abs_of_pos s.2, min_self]
    field_simp [s.2.ne']
  obtain ⟨hG4, h40⟩ := hLGF.hasGaussianLaw_sphereAvg_sub hd s.2 r.2 z z
  have hT4b : ∫ ω, T4 ω ^ 2 ∂P ≤ Real.log (r.1 / s.1) + max K₁ 0 := by
    have hv := hK₁ hLGF s.2 hsr z z (by simp)
    rw [variance_of_integral_eq_zero hG4.aemeasurable h40] at hv
    have := (abs_le.mp hv).2
    change ∫ ω, T4 ω ^ 2 ∂P ≤ _
    linarith [le_max_left K₁ 0]
  -- square integrability
  have m2 : MemLp T2 2 P := by
    have hae := KernelBand.ae_fine_apply K hW hp s hGc hGm hGW ψ
    exact ((hW.memLp (KernelBand.wnsFine K s.1 ψ) 2 (by norm_num)).ae_eq hae.symm).neg
  have m3 : MemLp T3 2 P := by rw [← hT3eq]; exact hG3.memLp_two
  have m4 : MemLp T4 2 P := hG4.memLp_two
  obtain ⟨hXG, -⟩ := gaussian_coarse_sub_sphereAvg hd hW K hHm hp s r z hGm hGW
  have mX : MemLp (fun ω => G z ω - sphereAvg (H ω) r.1 z) 2 P := hXG.memLp_two
  have m1 : MemLp T1 2 P := by
    have he : T1 = fun ω => (G z ω - sphereAvg (H ω) r.1 z) - T2 ω - T3 ω - T4 ω := by
      funext ω; rw [hdec ω]; ring
    rw [he]
    exact ((mX.sub m2).sub m3).sub m4
  -- combine
  have hpt : ∀ ω, (G z ω - sphereAvg (H ω) r.1 z) ^ 2 ≤
      4 * (T1 ω ^ 2 + T2 ω ^ 2 + T3 ω ^ 2 + T4 ω ^ 2) := fun ω => by
    rw [hdec ω]; exact sq_sum4_le _ _ _ _
  have hint : Integrable (fun ω => 4 * (T1 ω ^ 2 + T2 ω ^ 2 + T3 ω ^ 2 + T4 ω ^ 2)) P :=
    (((m1.integrable_sq.add m2.integrable_sq).add m3.integrable_sq).add
      m4.integrable_sq).const_mul 4
  calc ∫ ω, (G z ω - sphereAvg (H ω) r.1 z) ^ 2 ∂P
      ≤ ∫ ω, 4 * (T1 ω ^ 2 + T2 ω ^ 2 + T3 ω ^ 2 + T4 ω ^ 2) ∂P :=
        integral_mono_of_nonneg (Eventually.of_forall fun ω => sq_nonneg _) hint
          (Eventually.of_forall hpt)
    _ = 4 * ((∫ ω, T1 ω ^ 2 ∂P) + (∫ ω, T2 ω ^ 2 ∂P) + (∫ ω, T3 ω ^ 2 ∂P) +
          ∫ ω, T4 ω ^ 2 ∂P) := by
        have ha := integral_add (μ := P) (f := fun ω => T1 ω ^ 2 + T2 ω ^ 2 + T3 ω ^ 2)
          (g := fun ω => T4 ω ^ 2) ((m1.integrable_sq.add m2.integrable_sq).add
            m3.integrable_sq) m4.integrable_sq
        have hb := integral_add (μ := P) (f := fun ω => T1 ω ^ 2 + T2 ω ^ 2)
          (g := fun ω => T3 ω ^ 2) (m1.integrable_sq.add m2.integrable_sq) m3.integrable_sq
        have hc := integral_add (μ := P) (f := fun ω => T1 ω ^ 2)
          (g := fun ω => T2 ω ^ 2) m1.integrable_sq m2.integrable_sq
        rw [integral_const_mul, ha, hb, hc]
    _ ≤ 4 * (4 * L + c₂ + C₃ + (Real.log (r.1 / s.1) + max K₁ 0)) := by
        rw [hT2b]; gcongr
    _ = 4 * (4 * L + c₂ + C₃ + max K₁ 0 + Real.log (r.1 / s.1)) := by ring

/-- **`CoarseSphereAverageIncrementInput` for the actual pre-pinned field** `H` of F-0
(the smooth-pinned white-noise realization), for every kernel. -/
theorem CoarseSphereAverageIncrementInput_holds (hd : 2 ≤ d) (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) {H : Ω → Distribution d} (hHm : Measurable H)
    (hp : ∀ φ : Test d, (fun ω => H ω φ) =ᵐ[P] W (testNoiseVector K (smoothPinnedTest φ))) :
    S14.CoarseSphereAverageIncrementInput P W K H := by
  have := hW.isProbabilityMeasure
  obtain ⟨A, hA, hbound⟩ := exists_integral_sq_coarse_sub_sphereAvg_le hd hW K hHm hp
  refine ⟨2 * max A 1, by positivity, fun s r hsr z G hGc hGm hGW u hu => ?_⟩
  obtain ⟨hXG, hX0⟩ := gaussian_coarse_sub_sphereAvg hd hW K hHm hp s r z hGm hGW
  set X : Ω → ℝ := fun ω => G z ω - sphereAvg (H ω) r.1 z
  have hX2 := hbound s r hsr z G hGc hGm hGW
  have hvar : Var[X; P] = ∫ ω, X ω ^ 2 ∂P := variance_of_integral_eq_zero hXG.aemeasurable hX0
  have hlaw : HasLaw X (gaussianReal 0 (Var[X; P]).toNNReal) P := by
    refine ⟨hXG.aemeasurable, ?_⟩
    rw [hXG.map_eq_gaussianReal]
    congr 1
  have hint : Integrable (fun ω => Real.exp (u * X ω)) P := by
    have hg : Integrable (fun x : ℝ => Real.exp (u * x)) (P.map X) := by
      rw [hlaw.map_eq]; exact integrable_exp_mul_gaussianReal u
    exact hg.comp_aemeasurable hXG.aemeasurable
  refine ⟨hint, ?_⟩
  have hmgf := mgf_gaussianReal hlaw u
  rw [mgf] at hmgf
  rw [hmgf]
  apply Real.exp_le_exp.mpr
  have hv0 : 0 ≤ Var[X; P] := variance_nonneg X P
  have hlog : 0 ≤ Real.log (r.1 / s.1) :=
    Real.log_nonneg ((one_le_div s.2).mpr hsr)
  rw [Real.coe_toNNReal _ hv0, hvar, zero_mul, zero_add]
  have hA1 : A ≤ max A 1 := le_max_left _ _
  have h1 : (1 : ℝ) ≤ max A 1 := le_max_right _ _
  have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
  nlinarith [mul_le_mul_of_nonneg_right hX2 hu2, mul_nonneg hlog (sub_nonneg.mpr h1),
    mul_nonneg hu2 (mul_nonneg hlog (sub_nonneg.mpr h1)),
    mul_nonneg hu2 (sub_nonneg.mpr hA1)]

end Main

end PositiveQMetric.Bridges
