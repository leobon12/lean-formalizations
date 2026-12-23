import NonposCharge.Proofs.S02IndLocal
import NonposCharge.Proofs.S02IndOrth

/-!
# Lemma 2.18 (`lem:scaling`): scaling of the noise and of its fields
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP (scaleKernel simFun simST simL2)
open scoped NNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

/-- `r^{-(d+1)/2} K_{u/r}(x - T⁻¹y) = K_u(Tx - y)`, `T x = z + r O x`. -/
theorem scaleKernel_sim (K : NoiseKernel d) (O : Space d ≃ₗᵢ[ℝ] Space d) (z x y : Space d) {r u : ℝ} (hr : 0 < r)
    (hu : 0 < u) : r ^ (-((d : ℝ) + 1) / 2) * scaleKernel K.1 (r⁻¹ * u) (x - r⁻¹ • O.symm (y - z)) =
      scaleKernel K.1 u (z + r • O x - y) := by
  simp only [HigherDimLFPP.scaleKernel]
  rw [HigherDimLFPP.simST_arg O z x y hr.ne', K.2.comp_linearIsometryEquiv O.symm,
    Real.mul_rpow (inv_nonneg.2 hr.le) hu.le, ← mul_assoc, ← mul_assoc, HigherDimLFPP.sim_rpow_mul_inv_rpow hr, one_mul]

/-- The test function `ψ(y) = φ(O⁻¹((y - z)/r))`. -/
theorem pull_apply (O : Space d ≃ₗᵢ[ℝ] Space d) (z : Space d) {r : ℝ} (hr : 0 < r) (φ : Test d) (x : Space d) :
    testAffinePull r z (testOrth O φ) (z + r • O x) = φ x := by
  rw [add_comm, testAffinePull_apply_affinePt hr.ne', testOrth_apply, O.symm_apply_apply]

/-- `∫ G(z + r O x) dx = r^{-d} ∫ G`. -/
theorem integral_comp_sim (O : Space d ≃ₗᵢ[ℝ] Space d) (z : Space d) {r : ℝ} (hr : 0 < r) (G : Space d → ℝ) :
    ∫ x, G (z + r • O x) = (r ^ d)⁻¹ * ∫ x, G x := by
  rw [← integral_comp_affinePt G hr z,
    ← O.measurePreserving.integral_comp O.toHomeomorph.measurableEmbedding fun x => G (r • x + z)]
  simp only [add_comm]

/-- The representatives: `(k_φ)° = r^{-d} k_ψ`. -/
theorem simFun_wnsFn (K : NoiseKernel d) (O : Space d ≃ₗᵢ[ℝ] Space d) (z : Space d) {r b b' : ℝ} (hr : 0 < r)
    (hb : b' = r * b) (φ : Test d) (p : ℝ × Space d) :
    simFun O z r (KernelBand.wnsFn K (Ioo 0 b) (φ : Space d → ℝ)) p =
      (r ^ d)⁻¹ * KernelBand.wnsFn K (Ioo 0 b') (testAffinePull r z (testOrth O φ) : Space d → ℝ) p := by
  obtain ⟨u, y⟩ := p
  have hmem : r⁻¹ * u ∈ Ioo 0 b ↔ u ∈ Ioo 0 b' := by
    rw [mem_Ioo, mem_Ioo, hb, inv_mul_lt_iff₀ hr, mul_pos_iff_of_pos_left (inv_pos.2 hr)]
  simp only [HigherDimLFPP.simFun, HigherDimLFPP.simST, KernelBand.wnsFn]
  by_cases hu : u ∈ Ioo 0 b'
  · rw [indicator_of_mem (hmem.2 hu), indicator_of_mem hu, KernelBand.wnsConv, KernelBand.wnsConv,
      ← integral_comp_sim O z hr, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [pull_apply O z hr, ← mul_assoc, scaleKernel_sim K O z x y hr hu.1]
  · rw [indicator_of_notMem fun h => hu (hmem.1 h), indicator_of_notMem hu, mul_zero, mul_zero]

variable [NeZero d]

/-- `(k_φ)° = r^{-d} k_ψ` in `L²`: the vector of `⟨h(z + r O ·), φ⟩`, `h = H_{0,∞} - H_{b'}`. -/
theorem simL2_fineVector (K : NoiseKernel d) (O : Space d ≃ₗᵢ[ℝ] Space d) (z : Space d) {r : ℝ} (hr : 0 < r)
    {b b' : Scale} (hb : b'.1 = r * b.1) (φ : Test d) :
    simL2 O z hr (fineVector K b φ) = (r ^ d)⁻¹ • fineVector K b' (testAffinePull r z (testOrth O φ)) := by
  apply Lp.ext
  filter_upwards [HigherDimLFPP.coeFn_simL2 O z hr (fineVector K b φ),
    HigherDimLFPP.simFun_congr O z hr (coeFn_fineVector K b φ),
    Lp.coeFn_smul (r ^ d)⁻¹ (fineVector K b' (testAffinePull r z (testOrth O φ))),
    coeFn_fineVector K b' (testAffinePull r z (testOrth O φ))] with p h1 h2 h3 h4
  rw [h1, h2, h3, Pi.smul_apply, h4, smul_eq_mul, simFun_wnsFn K O z hr hb]

variable {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `(H_{0,∞} - H_s)(z + 2^{-c} O ·)` has the pairings `W'(fineVector 2^{-(s-c)} φ)`, for all real `c` and `s ≥ 0`. -/
theorem fineBelow_sim_ae_eq (S : Setup K P) (c : ℝ) (z : Space d) (O : Space d ≃ₗᵢ[ℝ] Space d) (s : ℝ≥0) (φ : Test d) :
    (fun ω => affineComp ((2 : ℝ) ^ (-c)) z (fineBelow (S.Hfine ω) (S.sharp s ω)) (testOrth O φ)) =ᵐ[P]
      S.W (noiseSim c z O (fineVector K (scaleOf (s - c)) φ)) := by
  have hb : (scaleOf s).1 = (2 : ℝ) ^ (-c) * (scaleOf (s - c)).1 := by
    simp only [scaleOf]
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  rw [noiseSim, simL2_fineVector K O z _ hb φ]
  filter_upwards [fineBelow_ae_eq S s (testAffinePull ((2 : ℝ) ^ (-c)) z (testOrth O φ)),
    S.whiteNoise.smul_ae ((((2 : ℝ) ^ (-c)) ^ d)⁻¹)
      (fineVector K (scaleOf s) (testAffinePull ((2 : ℝ) ^ (-c)) z (testOrth O φ)))] with ω h1 h2
  rw [h2, ← h1, affineComp_apply]

/-- (2) of Lemma 2.18. -/
theorem isBandVersion_sim (S : Setup K P) (c : ℝ) (z : Space d) (O : Space d ≃ₗᵢ[ℝ] Space d) {s t : ℝ} (hst : s < t) :
    HigherDimLFPP.IsBandVersion P (fun v => S.W (noiseSim c z O v)) K.1 ((2 : ℝ) ^ (-(t - c)))
      ((2 : ℝ) ^ (-(s - c))) (fun x => S.H s t (z + (2 : ℝ) ^ (-c) • O x)) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have e : ∀ q : ℝ, (2 : ℝ) ^ (-(q - c)) = (2 : ℝ) ^ (-q) / (2 : ℝ) ^ (-c) := fun q => by
    rw [← Real.rpow_sub h2]; congr 1; ring
  rw [e, e]
  exact (S.band s t hst).comp_sim K.2 O z (Real.rpow_pos_of_pos h2 (-c)) (Real.rpow_pos_of_pos h2 _)

/-- **Lemma 2.18** (`lem:scaling`). -/
theorem noise_scaling (hd : 3 ≤ d) (S : Setup K P) (c : ℝ) (z : Space d) (O : Space d ≃ₗᵢ[ℝ] Space d) :
    IsWhiteNoise P (fun v => S.W (noiseSim c z O v)) ∧
    (∀ {s t : ℝ}, s < t →
      HigherDimLFPP.IsBandVersion P (fun v => S.W (noiseSim c z O v)) K.1 ((2 : ℝ) ^ (-(t - c)))
        ((2 : ℝ) ^ (-(s - c))) (fun x => S.H s t (z + (2 : ℝ) ^ (-c) • O x))) ∧
    P.map (fun ω (p : {p : ℝ × ℝ // p.1 < p.2}) x => S.H p.1.1 p.1.2 (z + (2 : ℝ) ^ (-c) • O x) ω) =
      P.map (fun ω (p : {p : ℝ × ℝ // p.1 < p.2}) x => S.H (p.1.1 - c) (p.1.2 - c) x ω) ∧
    (0 ≤ c → ∀ F : Ω → Distribution d,
      IsFineVersion P (fun v => S.W (noiseSim c z O v)) K ⟨1, zero_lt_one⟩ F →
        ∀ᵐ ω ∂P, ∀ φ : Test d,
          F ω φ = affineComp ((2 : ℝ) ^ (-c)) z (fineBelow (S.Hfine ω) (S.sharp c.toNNReal ω)) (testOrth O φ)) := by
  have hW' : IsWhiteNoise P (fun v => S.W (noiseSim c z O v)) :=
    S.whiteNoise.comp_linearIsometryEquiv (noiseSim c z O)
  refine ⟨hW', fun hst => isBandVersion_sim S c z O hst, ?_, fun hc F hF => ?_⟩
  · have h := HigherDimLFPP.map_bandVersion_family_eq (J := {p : ℝ × ℝ // p.1 < p.2})
      (fun p => isBandVersion_sim S c z O p.2)
      (fun p => S.band (p.1.1 - c) (p.1.2 - c) (sub_lt_sub_right p.2 c)) hW' S.whiteNoise
    have hcur : Measurable fun (f : {p : ℝ × ℝ // p.1 < p.2} × Space d → ℝ) p x => f (p, x) :=
      measurable_pi_iff.2 fun p => measurable_pi_iff.2 fun x => measurable_pi_apply (p, x)
    have h' := congrArg (Measure.map fun (f : {p : ℝ × ℝ // p.1 < p.2} × Space d → ℝ) p x => f (p, x)) h
    rw [Measure.map_map hcur (measurable_pi_iff.2 fun p => S.measurable_H p.1.2.le _),
      Measure.map_map hcur (measurable_pi_iff.2 fun p => S.measurable_H (sub_lt_sub_right p.1.2 c).le _)] at h'
    exact h'
  · have h1 : scaleOf ((c.toNNReal : ℝ) - c) = ⟨1, zero_lt_one⟩ := Subtype.ext <| by
      simp only [scaleOf]; rw [Real.coe_toNNReal c hc, sub_self, neg_zero, Real.rpow_zero]
    have h := ae_eq_distribution (P := P) (F := F)
      (G := fun ω => distOrth O (affineComp ((2 : ℝ) ^ (-c)) z (fineBelow (S.Hfine ω) (S.sharp c.toNNReal ω))))
      fun φ => by
        have h2 := fineBelow_sim_ae_eq S c z O c.toNNReal φ
        rw [h1] at h2
        exact (hF.ae_pairing φ).trans h2.symm
    filter_upwards [h] with ω hω φ
    rw [hω, distOrth_apply]

end NonposCharge.Proofs
