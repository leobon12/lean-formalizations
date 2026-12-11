import PositiveQMetric.S14.BridgedSrcSingle
import PositiveQMetric.Bridges.F0.S14

/-!
# PR-SV-14 round 5: the coarse-sphere increment for the PINNED field, on the replica space

F-0's `Bridges.CoarseSphereAverageIncrementInput_holds` covers the pre-pinned realization `H`.
The source field is pinned: `srcField H = H − H_1(0)` (`S13.srcField`). Here:

* `coarseSphere_pinned`: Lemma 2.1 / (2.3) for `S13.srcField H`. With `X = G(z) − H_r(z)`
  (F-0: centred Gaussian, `E X² ≤ 4(A + log(r/s))`) and the pin `π = H_1(0)` (centred Gaussian,
  `gaussian_sphere_pairing`), the increment is `X + π` a.s., and
  `e^{u(X+π)} ≤ (e^{2uX} + e^{2uπ})/2` gives the bound with `C = 8 max(A,1) + 2 Var π + 1`.
* `coarseSphere_map_of_comp`: the input moves forward along a measurable map (the converse of
  round 3's `coarseSphere_comp_of_map`).
* `coarseSphere_congr_W`: the input only sees `W` up to a.e. equality.
* `src_hsph`: the input on the single-replica space `i09P1 C` of every source-model coupling,
  with the source kernel: model → image law of (noise, field) → `noiseLim_field_law` → replica.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PositiveQMetric.S14

open S11 Bridges Interfaces Assembly
open HigherDimLQGMetric

section Gauss

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Exponential moments of a centred Gaussian variable. -/
theorem gauss_centered_exp [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : HasGaussianLaw Y P)
    (h0 : ∫ ω, Y ω ∂P = 0) (t : ℝ) :
    Integrable (fun ω => Real.exp (t * Y ω)) P ∧
      ∫ ω, Real.exp (t * Y ω) ∂P = Real.exp (Var[Y; P] * t ^ 2 / 2) := by
  have hlaw : HasLaw Y (gaussianReal 0 (Var[Y; P]).toNNReal) P := by
    refine ⟨hY.aemeasurable, ?_⟩
    rw [hY.map_eq_gaussianReal, h0]
  have hint : Integrable (fun ω => Real.exp (t * Y ω)) P := by
    have hg : Integrable (fun x : ℝ => Real.exp (t * x)) (P.map Y) := by
      rw [hlaw.map_eq]; exact integrable_exp_mul_gaussianReal t
    exact hg.comp_aemeasurable hY.aemeasurable
  refine ⟨hint, ?_⟩
  have hmgf := mgf_gaussianReal hlaw t
  rw [mgf] at hmgf
  rw [hmgf, Real.coe_toNNReal _ (variance_nonneg Y P), zero_mul, zero_add]

/-- `e^{u(a+b)} ≤ (e^{2ua} + e^{2ub})/2`. -/
theorem exp_add_le_half (u a b : ℝ) :
    Real.exp (u * (a + b)) ≤ (Real.exp (2 * u * a) + Real.exp (2 * u * b)) / 2 := by
  have h1 : Real.exp (u * (a + b)) = Real.exp (u * a) * Real.exp (u * b) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp (2 * u * a) = Real.exp (u * a) ^ 2 := by
    rw [sq, ← Real.exp_add]; ring_nf
  have h3 : Real.exp (2 * u * b) = Real.exp (u * b) ^ 2 := by
    rw [sq, ← Real.exp_add]; ring_nf
  rw [h1, h2, h3]
  nlinarith [sq_nonneg (Real.exp (u * a) - Real.exp (u * b))]

end Gauss

section Pinned

variable {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {W : WhiteNoiseIndex d → Ω → ℝ}

/-- **Lemma 2.1 / (2.3) for the pinned field** `S13.srcField H = H − H_1(0)`, for the smooth
pinned realization `H` of any white noise (extends F-0's pre-pinned
`CoarseSphereAverageIncrementInput_holds`). -/
theorem coarseSphere_pinned (hd : 2 ≤ d) (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {H : Ω → Distribution d} (hHm : Measurable H)
    (hp : ∀ φ : Test d, (fun ω => H ω φ) =ᵐ[P] W (testNoiseVector K (smoothPinnedTest φ))) :
    CoarseSphereAverageIncrementInput P W K (S13.srcField H) := by
  have := hW.isProbabilityMeasure
  have hLGF := isWholeSpaceLGF_of_smoothPinned_realization hW K hHm hp
  have hGp : IsGaussianProcess (fun (φ : Test d) ω => H ω φ) P :=
    (hW.isGaussianProcess_comp fun φ => testNoiseVector K (smoothPinnedTest φ)).congr
      fun φ => (hp φ).symm
  have h0 : ∀ φ : Test d, ∫ ω, H ω φ ∂P = 0 := fun φ => by
    rw [integral_congr_ae (hp φ), hW.integral_eq_zero]
  obtain ⟨hpG, hp0, -⟩ := gaussian_sphere_pairing hd hLGF hGp h0 ⟨1, one_pos⟩ 0
  set pin : Ω → ℝ := fun ω => sphereAvg (H ω) 1 0 with hpin
  set Vp := Var[pin; P] with hVp
  have hVp0 : 0 ≤ Vp := variance_nonneg pin P
  obtain ⟨A, hA, hbound⟩ := exists_integral_sq_coarse_sub_sphereAvg_le hd hW K hHm hp
  refine ⟨8 * max A 1 + 2 * Vp + 1, by positivity,
    fun s r hsr z G hGc hGm hGW u hu => ?_⟩
  obtain ⟨hXG, hX0⟩ := gaussian_coarse_sub_sphereAvg hd hW K hHm hp s r z hGm hGW
  set X : Ω → ℝ := fun ω => G z ω - sphereAvg (H ω) r.1 z with hX
  have hX2 := hbound s r hsr z G hGc hGm hGW
  have hvarX : Var[X; P] = ∫ ω, X ω ^ 2 ∂P :=
    variance_of_integral_eq_zero hXG.aemeasurable hX0
  -- the pinned increment is `X + pin`
  have he : (fun ω => Real.exp (u * (G z ω - sphereAvg (S13.srcField H ω) r.1 z))) =ᵐ[P]
      fun ω => Real.exp (u * (X ω + pin ω)) := by
    filter_upwards [hLGF.ae_exists_tendsto_sphereAvgSeq hd r.2 z] with ω ⟨a, ha⟩
    have hs : sphereAvg (S13.srcField H ω) r.1 z = sphereAvg (H ω) r.1 z + -pin ω :=
      sphereAvg_addConst_of_tendsto (by omega) ha _
    rw [hs]
    congr 2
    simp only [hX]
    ring
  obtain ⟨hIX, hEX⟩ := gauss_centered_exp hXG hX0 (2 * u)
  obtain ⟨hIp, hEp⟩ := gauss_centered_exp hpG hp0 (2 * u)
  have hmeas : AEStronglyMeasurable (fun ω => Real.exp (u * (X ω + pin ω))) P :=
    (Real.measurable_exp.comp_aemeasurable
      ((hXG.aemeasurable.add hpG.aemeasurable).const_mul u)).aestronglyMeasurable
  have hdom : ∀ ω, ‖Real.exp (u * (X ω + pin ω))‖ ≤
      (Real.exp (2 * u * X ω) + Real.exp (2 * u * pin ω)) / 2 := fun ω => by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact exp_add_le_half u (X ω) (pin ω)
  have hIsum : Integrable (fun ω => (Real.exp (2 * u * X ω) + Real.exp (2 * u * pin ω)) / 2) P :=
    (hIX.add hIp).div_const 2
  have hI : Integrable (fun ω => Real.exp (u * (X ω + pin ω))) P :=
    Integrable.mono' hIsum hmeas (Eventually.of_forall hdom)
  refine ⟨hI.congr he.symm, ?_⟩
  rw [integral_congr_ae he]
  have hle : ∫ ω, Real.exp (u * (X ω + pin ω)) ∂P ≤
      ∫ ω, (Real.exp (2 * u * X ω) + Real.exp (2 * u * pin ω)) / 2 ∂P :=
    integral_mono hI hIsum fun ω => exp_add_le_half u (X ω) (pin ω)
  rw [integral_div, integral_add hIX hIp, hEX, hEp] at hle
  refine hle.trans ?_
  set L := Real.log (r.1 / s.1)
  have hL : 0 ≤ L := Real.log_nonneg ((one_le_div s.2).mpr hsr)
  set B := (8 * max A 1 + 2 * Vp + 1) * u ^ 2 * (1 + L)
  have hA1 : A ≤ max A 1 := le_max_left _ _
  have h1 : (1 : ℝ) ≤ max A 1 := le_max_right _ _
  have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
  have hVX : Var[X; P] ≤ 4 * (A + L) := hvarX ▸ hX2
  have hbX : Var[X; P] * (2 * u) ^ 2 / 2 ≤ B := by
    have : Var[X; P] * (2 * u) ^ 2 / 2 = 2 * u ^ 2 * Var[X; P] := by ring
    rw [this]
    have hq : 2 * u ^ 2 * Var[X; P] ≤ 2 * u ^ 2 * (4 * (A + L)) :=
      mul_le_mul_of_nonneg_left hVX (by positivity)
    refine hq.trans ?_
    simp only [B]
    nlinarith [mul_nonneg hu2 (mul_nonneg hL (sub_nonneg.mpr h1)),
      mul_nonneg hu2 (sub_nonneg.mpr hA1), mul_nonneg hu2 hVp0, mul_nonneg hu2 hL,
      mul_nonneg (mul_nonneg hu2 hVp0) hL]
  have hbp : Vp * (2 * u) ^ 2 / 2 ≤ B := by
    have : Vp * (2 * u) ^ 2 / 2 = 2 * u ^ 2 * Vp := by ring
    rw [this]
    simp only [B]
    nlinarith [mul_nonneg hu2 (mul_nonneg hL (sub_nonneg.mpr h1)),
      mul_nonneg hu2 (sub_nonneg.mpr hA1), mul_nonneg hu2 hVp0, mul_nonneg hu2 hL,
      mul_nonneg (mul_nonneg hu2 hVp0) hL, mul_nonneg hu2 hA]
  have e1 := Real.exp_le_exp.mpr hbX
  have e2 := Real.exp_le_exp.mpr hbp
  linarith

end Pinned

section Transfer

variable {d : ℕ} [NeZero d] {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω}

/-- The input only sees the white noise up to a.e. equality. -/
theorem coarseSphere_congr_W {W₁ W₂ : WhiteNoiseIndex d → Ω → ℝ}
    (hW : ∀ g, W₁ g =ᵐ[P] W₂ g) (K : NoiseKernel d) {H : Ω → Distribution d}
    (h : CoarseSphereAverageIncrementInput P W₁ K H) :
    CoarseSphereAverageIncrementInput P W₂ K H := by
  obtain ⟨C, hC, hb⟩ := h
  exact ⟨C, hC, fun s r hsr z G hGc hGm hGa u hu =>
    hb s r hsr z G hGc hGm (fun x => (hGa x).trans (hW _).symm) u hu⟩

/-- **Push-forward**: the input for composed objects gives the input on the image law. -/
theorem coarseSphere_map_of_comp {σ : Ω → Ω'} (hσ : Measurable σ)
    {W' : WhiteNoiseIndex d → Ω' → ℝ} (K : NoiseKernel d) {H' : Ω' → Distribution d}
    (hH' : Measurable H')
    (h : CoarseSphereAverageIncrementInput P (fun g ω => W' g (σ ω)) K (fun ω => H' (σ ω))) :
    CoarseSphereAverageIncrementInput (P.map σ) W' K H' := by
  obtain ⟨C, hC, hb⟩ := h
  refine ⟨C, hC, fun s r hsr z G hGc hGm hGa u hu => ?_⟩
  have hGa' : ∀ x, (fun ω => G x (σ ω)) =ᵐ[P] fun ω => W' (KernelBand.wnsPt K s.1 x) (σ ω) :=
    fun x => ae_of_ae_map hσ.aemeasurable (hGa x)
  obtain ⟨hI, hB⟩ := hb s r hsr z (fun x ω => G x (σ ω)) (fun ω => hGc (σ ω))
    (fun x => (hGm x).comp hσ) hGa' u hu
  have hf : Measurable fun y => Real.exp (u * (G z y - sphereAvg (H' y) r.1 z)) :=
    Real.measurable_exp.comp (measurable_const.mul
      ((hGm z).sub ((measurable_sphereAvg_left r.1 z).comp hH')))
  refine ⟨(integrable_map_measure hf.aestronglyMeasurable hσ.aemeasurable).mpr hI, ?_⟩
  rw [integral_map hσ.aemeasurable hf.aestronglyMeasurable]
  exact hB

end Transfer

section Coupling

variable {p : Parameters} {ε : ℕ → Scale} {I2 : S11Prop112 p ε} {I8 : S11Prop82 p ε}

/-- The model input: Lemma 2.1 for the source field, coordinate white noise of the noise. -/
theorem src_model_hsph (hd : 2 ≤ p.d) [NeZero p.d] :
    CoarseSphereAverageIncrementInput srcP (fun g ω => srcWc p.d g (fun n => srcNoise p.d n ω))
      (srcKernel p.d) (srcField p.d) :=
  coarseSphere_congr_W (fun g => (srcWc_ae p.d g).symm) _
    (coarseSphere_pinned hd (srcW_spec p.d) (srcKernel p.d) (srcH_measurable p.d)
      (srcH_pairing p.d))

/-- **hsph discharged**: the coarse-sphere increment (Lemma 2.1 / (2.3)) for the limiting field
on the single-replica space of every source-model coupling, with the source kernel. -/
theorem src_hsph [NeZero p.d] (C : SrcCoupling p ε I2 I8) :
    CoarseSphereAverageIncrementInput (i09P1 C) (srcW1 C) (srcKernel p.d) (i09h1 C) := by
  have hd : 2 ≤ p.d := s19_two_le_dim p
  let τ : SrcΩ → (ℕ → ℝ) × Distribution p.d := fun ω => ((fun n => srcNoise p.d n ω), srcField p.d ω)
  have hτ : Measurable τ := (measurable_srcNoiseVec p.d).prodMk (srcField_measurable p.d)
  have hmodel := coarseSphere_map_of_comp (P := srcP) hτ (W' := fun g y => srcWc p.d g y.1)
    (srcKernel p.d) (H' := fun y => y.2) measurable_snd (src_model_hsph hd)
  let ρ : (ℕ → ℝ) × S11NSpace p.d I8.Core (srcModel p ε).J → (ℕ → ℝ) × Distribution p.d :=
    fun ws => (ws.1, C.toPairing.base.hlim ws.2)
  have hρ : Measurable ρ := measurable_fst.prodMk (C.toPairing.base.measurable_hlim.comp measurable_snd)
  have hmap : (i09P1 C).map ρ = srcP.map τ := by
    unfold i09P1
    rw [Measure.map_map (f := fun s => (C.noiseLim s, s)) hρ (C.measurable_noiseLim.prodMk measurable_id)]
    exact C.noiseLim_field_law
  have hfst : (srcP.map τ).map Prod.fst = srcNoiseLaw p.d := by
    rw [Measure.map_map measurable_fst hτ]
    rfl
  have hWimg : IsWhiteNoise (srcP.map τ) (fun g y => srcWc p.d g y.1) :=
    isWhiteNoise_comp_of_map measurable_fst (by rw [hfst]; exact isWhiteNoise_srcWc p.d)
  have : IsProbabilityMeasure (i09P1 C) := by
    unfold i09P1
    exact ⟨by rw [Measure.map_apply (f := fun s => (C.noiseLim s, s))
      (C.measurable_noiseLim.prodMk measurable_id) MeasurableSet.univ,
      preimage_univ, measure_univ]⟩
  have := coarseSphere_comp_of_map (P := i09P1 C) hρ (by rw [hmap]; exact hWimg) (srcKernel p.d)
    (by rw [hmap]; exact hmodel)
  exact this

end Coupling

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.coarseSphere_pinned
#print axioms PositiveQMetric.S14.coarseSphere_map_of_comp
#print axioms PositiveQMetric.S14.src_hsph
