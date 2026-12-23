import NonposCharge.Defs.S02
import PositiveQMetric.Field.FineLocal

/-!
# Lemma 2.20 (`lem:noiselocal`): locality of the fields in the noise

`fineBelow_ae_eq` identifies the pairings of `H_{0,∞} - H_s` with the white noise integrals of `fineVector K 2^{-s} φ`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP (bandVec bandKernel scaleKernel)
open scoped NNReal RealInnerProductSpace Pointwise

namespace NonposCharge.Proofs

variable {d : ℕ}

/-- `2^{-s} > 0` as a `Scale`. -/
def scaleOf (s : ℝ) : Scale := ⟨(2 : ℝ) ^ (-s), Real.rpow_pos_of_pos (by norm_num) _⟩

theorem scaleOf_le_one {s : ℝ} (hs : 0 ≤ s) : (scaleOf s).1 ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.2 hs)

/-- A random variable which is a.s. `W(f)`, `f = 0` off `E`, is a function of the noise in `E`. -/
theorem measurable_noiseBlockSigma {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    {E : Set (ℝ × Space d)} {X : Ω → ℝ} (hX : Measurable X) {f : WhiteNoiseIndex d}
    (hf : ∀ᵐ p ∂(volume : Measure (ℝ × Space d)), p ∉ E → f p = 0) (h : X =ᵐ[P] W f) :
    Measurable[noiseBlockSigma P W E] X := by
  refine measurable_wnsComplete_of_ae_eq hX ?_ h
  have h1 : Measurable[MeasurableSpace.comap (fullNoiseRestriction W E) MeasurableSpace.pi]
      (fullNoiseRestriction W E) := comap_measurable _
  exact (measurable_pi_apply (⟨f, hf⟩ : supportedNoiseVectors E)).comp h1

/-- `K_u(x - y) = 0` for `x ∈ U`, `0 < u ≤ b`, `y ∉ U + B(0, R b)`. -/
theorem scaleKernel_eq_zero_of_notMem {K : NoiseKernel d} {R : ℝ} (hR : IsKernelRadius K R) {U : Set (Space d)}
    {x y : Space d} (hx : x ∈ U) {u b : ℝ} (hu : 0 < u) (hub : u ≤ b) (hy : y ∉ U + Metric.closedBall 0 (R * b)) :
    scaleKernel K.1 u (x - y) = 0 := by
  have hfar : R * b < ‖x - y‖ := by
    by_contra h
    refine hy ⟨x, hx, y - x, ?_, add_sub_cancel x y⟩
    rw [mem_closedBall_zero_iff, norm_sub_rev]; exact not_lt.1 h
  have hR0 : 0 < R := one_pos.trans_le hR.1
  have : R < ‖u⁻¹ • (x - y)‖ := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hu.le, inv_mul_eq_div, lt_div_iff₀ hu]
    exact (mul_le_mul_of_nonneg_left hub hR0.le).trans_lt hfar
  rw [HigherDimLFPP.scaleKernel, hR.2 _ this, mul_zero]

/-- The support of `k_{s,t,x}`, `x ∈ U`. -/
theorem bandKer_supported {K : NoiseKernel d} {R : ℝ} (hR : IsKernelRadius K R) {U : Set (Space d)} {x : Space d}
    (hx : x ∈ U) (s t : ℝ) : ∀ᵐ p ∂(volume : Measure (ℝ × Space d)),
      p ∉ noiseBox U (R * (2 : ℝ) ^ (-s)) ((2 : ℝ) ^ (-t)) ((2 : ℝ) ^ (-s)) → bandKer K s t x p = 0 := by
  filter_upwards [HigherDimLFPP.coeFn_bandVec K.2 (scaleOf t).2 ((2 : ℝ) ^ (-s)) x] with p hp hpn
  refine hp.trans ?_
  rw [bandKernel]
  by_cases ht : p.1 ∈ Ioo ((2 : ℝ) ^ (-t)) ((2 : ℝ) ^ (-s))
  · refine (indicator_of_mem ht _).trans (scaleKernel_eq_zero_of_notMem hR hx ((scaleOf t).2.trans ht.1) ht.2.le fun hy => ?_)
    exact hpn ⟨⟨ht.1, ht.2.le⟩, hy⟩
  · exact indicator_of_notMem ht _

variable [NeZero d]

theorem coeFn_fineVector (K : NoiseKernel d) (b : Scale) (φ : Test d) :
    (fineVector K b φ : ℝ × Space d → ℝ) =ᵐ[volume] KernelBand.wnsFn K (Ioo 0 b.1) (φ : Space d → ℝ) :=
  (KernelBand.memLp_wnsFn_fine K b.2 φ).coeFn_toLp

/-- The support of the vector of `⟨H_{0,∞} - H_s, φ⟩`, `supp φ ⊆ U`. -/
theorem fineVector_supported {K : NoiseKernel d} {R : ℝ} (hR : IsKernelRadius K R) {U : Set (Space d)} (b : Scale)
    (φ : Test d) (hφ : ∀ x, x ∉ U → φ x = 0) : ∀ᵐ p ∂(volume : Measure (ℝ × Space d)),
      p ∉ noiseBox U (R * b.1) 0 b.1 → fineVector K b φ p = 0 := by
  filter_upwards [coeFn_fineVector K b φ] with p hp hpn
  rw [hp, KernelBand.wnsFn]
  by_cases ht : p.1 ∈ Ioo 0 b.1
  · rw [indicator_of_mem ht, KernelBand.wnsConv]
    refine integral_eq_zero_of_ae (ae_of_all _ fun z => ?_)
    change scaleKernel K.1 p.1 (z - p.2) * φ z = 0
    by_cases hz : z ∈ U
    · rw [scaleKernel_eq_zero_of_notMem hR hz ht.1 ht.2.le fun hy => hpn ⟨⟨ht.1, ht.2.le⟩, hy⟩, zero_mul]
    · rw [hφ z hz, mul_zero]
  · exact indicator_of_notMem ht _

/-- `∫ φ(x) k_{b,1,x} dx = fineVector 1 φ - fineVector b φ`. -/
theorem fineVector_sub_rep (K : NoiseKernel d) (b : Scale) (hb : b.1 ≤ 1) (φ : Test d) :
    ((fineVector K ⟨1, zero_lt_one⟩ φ - fineVector K b φ : WhiteNoiseIndex d) : ℝ × Space d → ℝ) =ᵐ[volume]
      fun p => ∫ x, φ x * bandKernel K.1 b.1 1 x p := by
  filter_upwards [Lp.coeFn_sub (fineVector K ⟨1, zero_lt_one⟩ φ) (fineVector K b φ), coeFn_fineVector K b φ,
    coeFn_fineVector K ⟨1, zero_lt_one⟩ φ, HigherDimLFPP.ae_fst_ne (d := d) b.1] with p h1 h2 h3 hne
  rw [h1, Pi.sub_apply, h2, h3]
  simp only [KernelBand.wnsFn, HigherDimLFPP.bandKernel, indicator_apply, mem_Ioo]
  by_cases h0 : 0 < p.1
  · rcases lt_or_gt_of_ne hne with h | h
    · simp [h0, h, h.trans_le hb, not_lt.2 h.le]
    · by_cases h4 : p.1 < 1
      · simp only [h0, h, h4, not_lt.2 h.le, and_true, and_false, ite_true, ite_false, sub_zero, KernelBand.wnsConv]
        exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
      · simp [h4, not_lt.2 h.le]
  · have : ¬ b.1 < p.1 := fun h => h0 (b.2.trans h)
    simp [h0, this]

variable {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `⟨H_{b,1}, φ⟩ = W(fineVector 1 φ - fineVector b φ)`. -/
theorem integral_band_ae_eq {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (b : Scale) (hb : b.1 ≤ 1)
    {H : Space d → Ω → ℝ} (hc : ∀ ω, Continuous fun x => H x ω) (hm : ∀ x, Measurable (H x))
    (he : ∀ x, H x =ᵐ[P] W (bandVec K.1 b.1 1 x)) (φ : Test d) :
    (fun ω => ∫ x, φ x * H x ω) =ᵐ[P] W (fineVector K ⟨1, zero_lt_one⟩ φ - fineVector K b φ) := by
  have hUm : Measurable fun q : Space d × (ℝ × Space d) => bandKernel K.1 b.1 1 q.1 q.2 := by
    simp only [HigherDimLFPP.bandKernel, indicator_apply, HigherDimLFPP.scaleKernel]
    apply Measurable.ite (measurableSet_Ioo.preimage measurable_snd.fst)
    · exact (measurable_snd.fst.pow_const _).mul (K.2.continuous.measurable.comp
        (measurable_snd.fst.inv.smul (measurable_fst.sub measurable_snd.snd)))
    · exact measurable_const
  have hv : ∀ R : ℝ, ∃ C : ℝ, ∀ u : Space d, ‖u‖ ≤ R → ‖bandVec K.1 b.1 1 u‖ ^ 2 ≤ C := fun R =>
    ⟨Real.log (1 / b.1), fun u _ => (HigherDimLFPP.norm_bandVec_sq K.2 b.2 hb u).le⟩
  exact wns_ae_integral_mul_eq hW hc hm he hv φ.continuous φ.hasCompactSupport
    (wns_integral_mul_inner hUm (fun u => HigherDimLFPP.coeFn_bandVec K.2 b.2 1 u) hv φ.continuous φ.hasCompactSupport
      (fineVector_sub_rep K b hb φ))

/-- `H_s`, `s ≥ 0`, including `s = 0`, is a version of the band `(2^{-s}, 1)`. -/
theorem sharp_ae_eq (S : Setup K P) (s : ℝ≥0) (x : Space d) :
    S.H 0 s x =ᵐ[P] S.W (bandVec K.1 (scaleOf s).1 1 x) := by
  have h := (S.band_le s.2).ae_eq x
  rwa [neg_zero, Real.rpow_zero] at h

/-- `⟨H_{0,∞} - H_s, φ⟩ = W(fineVector 2^{-s} φ)`. -/
theorem fineBelow_ae_eq (S : Setup K P) (s : ℝ≥0) (φ : Test d) :
    (fun ω => fineBelow (S.Hfine ω) (S.sharp s ω) φ) =ᵐ[P] S.W (fineVector K (scaleOf s) φ) := by
  have h1 := integral_band_ae_eq (K := K) S.whiteNoise (scaleOf s) (scaleOf_le_one s.2) (S.continuous_H s.2)
    (S.measurable_H s.2) (sharp_ae_eq S s) φ
  have h2 := S.whiteNoise.sub_ae (fineVector K ⟨1, zero_lt_one⟩ φ)
    (fineVector K ⟨1, zero_lt_one⟩ φ - fineVector K (scaleOf s) φ)
  rw [sub_sub_cancel] at h2
  filter_upwards [S.fine.ae_pairing φ, h1, h2] with ω h3 h4 h5
  rw [h5, ← h3, ← h4, fineBelow, sub_apply, ofCont_apply]
  rfl

theorem measurable_fineBelow (S : Setup K P) (s : ℝ≥0) : Measurable fun ω => fineBelow (S.Hfine ω) (S.sharp s ω) :=
  wns_measurable_sub_ofCont S.fine.measurable (S.continuous_H s.2) (S.measurable_H s.2)

/-- **Lemma 2.20** (`lem:noiselocal`). -/
theorem band_field_local (hd : 3 ≤ d) (S : Setup K P) {R : ℝ} (hR : IsKernelRadius K R) :
    (∀ (U : Set (Space d)), IsOpen U ∨ IsClosed U → ∀ {s t : ℝ}, s < t →
      Measurable[noiseBlockSigma P S.W (noiseBox U (R * (2 : ℝ) ^ (-s)) ((2 : ℝ) ^ (-t)) ((2 : ℝ) ^ (-s)))]
        fun ω => (S.bandC s t ω).restrict U) ∧
    ∀ (U : TopologicalSpace.Opens (Space d)) (s : ℝ≥0),
      Measurable[noiseBlockSigma P S.W (noiseBox U (R * (2 : ℝ) ^ (-(s : ℝ))) 0 ((2 : ℝ) ^ (-(s : ℝ))))]
        fun ω => restrictTo U (fineBelow (S.Hfine ω) (S.sharp s ω)) := by
  constructor
  · intro U hU s t hst
    have : LocallyCompactSpace U := hU.elim (fun h => h.locallyCompactSpace)
      fun h => h.isClosedEmbedding_subtypeVal.locallyCompactSpace
    refine (@ContinuousMap.measurable_iff_eval U ℝ _ _ _ _ _ _ _ _ Ω (noiseBlockSigma P S.W _) _).2 fun x => ?_
    have he : (fun ω => (S.bandC s t ω).restrict U x) = S.H s t x.1 := funext fun ω => S.bandC_apply hst.le ω x.1
    rw [he]
    exact measurable_noiseBlockSigma (S.measurable_H hst.le _) (bandKer_supported hR x.2 s t) ((S.band s t hst).ae_eq _)
  · intro U s
    refine (@measurable_distOn_iff d U Ω (noiseBlockSigma P S.W _) _).2 fun φ => ?_
    refine measurable_noiseBlockSigma ((measurable_distOn_apply (testIncl U φ)).comp (measurable_fineBelow S s))
      (fineVector_supported hR (scaleOf s) (testIncl U φ) fun x hx => ?_) (fineBelow_ae_eq S s (testIncl U φ))
    rw [testIncl_apply]
    exact image_eq_zero_of_notMem_tsupport fun h => hx (φ.tsupport_subset h)

end NonposCharge.Proofs
