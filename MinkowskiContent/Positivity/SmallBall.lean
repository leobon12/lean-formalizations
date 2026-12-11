import MinkowskiContent.Profile.Window

/-!
# Strict positivity (packet MA-7): small balls of the past profile (blueprint A §A13.8 (k))

* `isWhiteNoise_symmWN`: for a white noise `W` on `(Ω, P)`, `W''(f)(ω, ω') = (W f ω − W f ω')/√2` is a white noise on
  `(Ω × Ω, P ⊗ P)` (sums of independent centred Gaussians);
* **Claim 1** (`measure_norm_lt_pos`): every measurable `C(U)`-valued version `X` of a white-noise family `W(F z)` has
  `P(‖X‖ < ε) > 0` for every `ε > 0` (a ball `B(a, ε/2)` of positive mass exists by separability; for two independent
  copies `(X₁ − X₂)/√2` has the law of `X`, MC-5's `map_eq_of_ae_eq_pball`, and lies in `B(0, ε)` on `B(a, ε/2)²`);
* **the band tilt** (`lintegral_tilt_band`): for `0 ≤ t ≤ N`, the centred band `B⁰ = refPast t − refPast N` (scales
  `(e^t, e^N)`) tilted by `e^{λβ − λ²(N−t)/2}`, `β = c_{e^t}(0) − c_{e^N}(0)` its centre increment, has the law of
  `λ(m_N − m_t) + B⁰` (Cameron–Martin, as MC-5's `lintegral_tilt_refPair`; `Cov(B⁰(z), β) = m_N(z) − m_t(z)` through the
  similarity isometry of scale `e^t`);
* (13.8) (`measure_norm_past_lt_pos`): the past `g_* − g^{[t]}_* = γ(m_* − m_t) + refPast t` satisfies
  `P(‖g_* − g^{[t]}_*‖ < ε) > 0` for every `ε > 0` (band part by the tilt + Claim 1, remote part `γ(m_* − m_N) + refPast N`
  by Claim 1 for `N` large, independence).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal RealInnerProductSpace
open HigherDimLFPP (Rd WN IsWhiteNoise bandVec simL2)
open HigherDimLQGMetric (kappa0 wnsPt)

namespace MinkowskiContent.Positivity

open MinkowskiContent.Profile

variable {d : ℕ}

/-! ## The symmetrized white noise -/

section Symm

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- `W''(f)(ω, ω') = (W f ω − W f ω') / √2`. -/
def symmWN (W : WN d → Ω → ℝ) : WN d → Ω × Ω → ℝ := fun f q => (Real.sqrt 2)⁻¹ * (W f q.1 - W f q.2)

theorem isWhiteNoise_symmWN (hW : IsWhiteNoise P W) : IsWhiteNoise (P.prod P) (symmWN W) := by
  have := hW.isProbabilityMeasure
  refine ⟨fun f => ?_, fun {ι} _ f c => ?_⟩
  · exact measurable_const.mul (((hW.measurable f).comp measurable_fst).sub ((hW.measurable f).comp measurable_snd))
  set S : Ω → ℝ := fun ω => ∑ i, c i * W (f i) ω with hSdef
  set v : ℝ≥0 := (‖∑ i, c i • f i‖ ^ 2).toNNReal
  have hS : HasLaw S (gaussianReal 0 v) P := hW.hasLaw f c
  have hSm : Measurable S := Finset.measurable_sum _ fun i _ => measurable_const.mul (hW.measurable _)
  have e : (fun q : Ω × Ω => ∑ i, c i * symmWN W (f i) q) =
      (fun y => (Real.sqrt 2)⁻¹ * y) ∘ fun q : Ω × Ω => S q.1 + -S q.2 := by
    funext q
    simp only [symmWN, Function.comp, hSdef, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have h1 : HasLaw (fun q : Ω × Ω => S q.1) (gaussianReal 0 v) (P.prod P) := by
    refine ⟨(hSm.comp measurable_fst).aemeasurable, ?_⟩
    rw [show (fun q : Ω × Ω => S q.1) = S ∘ Prod.fst from rfl, ← Measure.map_map hSm measurable_fst,
      Measure.map_fst_prod, measure_univ, one_smul, hS.map_eq]
  have h2 : HasLaw (fun q : Ω × Ω => -S q.2) (gaussianReal 0 v) (P.prod P) := by
    refine ⟨(hSm.comp measurable_snd).neg.aemeasurable, ?_⟩
    rw [show (fun q : Ω × Ω => -S q.2) = (fun y => -y) ∘ S ∘ Prod.snd from rfl,
      ← Measure.map_map measurable_neg (hSm.comp measurable_snd), ← Measure.map_map hSm measurable_snd,
      Measure.map_snd_prod, measure_univ, one_smul, hS.map_eq, gaussianReal_map_neg, neg_zero]
  have hind : IndepFun (fun q : Ω × Ω => S q.1) (fun q => -S q.2) (P.prod P) :=
    indepFun_prod (μ := P) (ν := P) hSm hSm.neg
  have hsum := gaussianReal_add_gaussianReal_of_indepFun hind h1 h2
  have hsm : Measurable fun q : Ω × Ω => S q.1 + -S q.2 :=
    (hSm.comp measurable_fst).add (hSm.comp measurable_snd).neg
  have hcm : Measurable fun y : ℝ => (Real.sqrt 2)⁻¹ * y := measurable_id.const_mul _
  refine ⟨?_, ?_⟩
  · rw [e]; exact (hcm.comp hsm).aemeasurable
  rw [e, ← Measure.map_map (g := fun y : ℝ => (Real.sqrt 2)⁻¹ * y) (f := fun q : Ω × Ω => S q.1 + -S q.2) hcm hsm]
  have hsum' : (P.prod P).map (fun q : Ω × Ω => S q.1 + -S q.2) = gaussianReal (0 + 0) (v + v) := hsum
  rw [hsum', gaussianReal_map_const_mul, add_zero, mul_zero]
  congr 1
  ext
  simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_add, inv_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  ring

end Symm

/-! ## Claim 1: centred small balls -/

section SmallBall

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- **Claim 1**: a measurable `C(U)`-valued version of a white-noise family charges every ball around `0`. -/
theorem measure_norm_lt_pos (hW : IsWhiteNoise P W) {ρ : ℝ} (F : PBall d ρ → WN d) {X : Ω → C(PBall d ρ, ℝ)}
    (hX : Measurable X) (hXW : ∀ z, (fun ω => X ω z) =ᵐ[P] W (F z)) {ε : ℝ} (hε : 0 < ε) :
    0 < P {ω | ‖X ω‖ < ε} := by
  have := hW.isProbabilityMeasure
  -- a ball of positive mass
  set s : ℕ → C(PBall d ρ, ℝ) := TopologicalSpace.denseSeq _
  have hcov : ∀ f : C(PBall d ρ, ℝ), ∃ n, dist f (s n) < ε / 2 := fun f => by
    obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq (C(PBall d ρ, ℝ))).exists_dist_lt f (half_pos hε)
    exact ⟨n, hn⟩
  have hball : ∃ n, 0 < P (X ⁻¹' ball (s n) (ε / 2)) := by
    by_contra hno
    push Not at hno
    have h0 : P (⋃ n, X ⁻¹' ball (s n) (ε / 2)) = 0 := measure_iUnion_null fun n => le_antisymm (hno n) zero_le
    have hU : (⋃ n, X ⁻¹' ball (s n) (ε / 2)) = univ := by
      ext ω
      simp only [mem_iUnion, mem_preimage, mem_ball, mem_univ, iff_true]
      exact hcov (X ω)
    rw [hU, measure_univ] at h0
    exact one_ne_zero h0
  obtain ⟨n, hn⟩ := hball
  set A : Set Ω := X ⁻¹' ball (s n) (ε / 2)
  have hA : MeasurableSet A := hX measurableSet_ball
  -- the symmetrized copy
  set X₂ : Ω × Ω → C(PBall d ρ, ℝ) := fun q => (Real.sqrt 2)⁻¹ • (X q.1 - X q.2)
  have hX₂ : Measurable X₂ :=
    (continuous_const_smul _).measurable.comp ((hX.comp measurable_fst).sub (hX.comp measurable_snd))
  have hXW₂ : ∀ z, (fun q => X₂ q z) =ᵐ[P.prod P] symmWN W (F z) := by
    intro z
    have hfst : (fun q : Ω × Ω => X q.1 z) =ᵐ[P.prod P] fun q => W (F z) q.1 := by
      have := ae_eq_comp (μ := P.prod P) (f := Prod.fst) measurable_fst.aemeasurable
        (show (fun ω => X ω z) =ᵐ[(P.prod P).map Prod.fst] W (F z) by
          rw [Measure.map_fst_prod, measure_univ, one_smul]; exact hXW z)
      exact this
    have hsnd : (fun q : Ω × Ω => X q.2 z) =ᵐ[P.prod P] fun q => W (F z) q.2 := by
      have := ae_eq_comp (μ := P.prod P) (f := Prod.snd) measurable_snd.aemeasurable
        (show (fun ω => X ω z) =ᵐ[(P.prod P).map Prod.snd] W (F z) by
          rw [Measure.map_snd_prod, measure_univ, one_smul]; exact hXW z)
      exact this
    filter_upwards [hfst, hsnd] with q h1 h2
    simp only [X₂, symmWN, ContinuousMap.smul_apply, ContinuousMap.sub_apply, smul_eq_mul, h1, h2]
  have hlaw : P.map X = (P.prod P).map X₂ :=
    map_eq_of_ae_eq_pball hW (isWhiteNoise_symmWN hW) F hX hX₂ hXW hXW₂
  have hO : MeasurableSet {f : C(PBall d ρ, ℝ) | ‖f‖ < ε} :=
    (isOpen_lt continuous_norm continuous_const).measurableSet
  have hsub : A ×ˢ A ⊆ X₂ ⁻¹' {f | ‖f‖ < ε} := by
    rintro ⟨ω, ω'⟩ ⟨h1, h2⟩
    simp only [A, mem_preimage, mem_ball] at h1 h2
    simp only [mem_preimage, mem_ofPred_eq, X₂, norm_smul, norm_inv, Real.norm_eq_abs,
      abs_of_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2))]
    have h3 : ‖X ω - X ω'‖ < ε := by
      calc ‖X ω - X ω'‖ = dist (X ω) (X ω') := (dist_eq_norm _ _).symm
        _ ≤ dist (X ω) (s n) + dist (X ω') (s n) := dist_triangle_right _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add h1 h2
        _ = ε := add_halves ε
    have h4 : 1 ≤ Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
      exact Real.sqrt_le_sqrt (by norm_num)
    calc (Real.sqrt 2)⁻¹ * ‖X ω - X ω'‖ ≤ 1 * ‖X ω - X ω'‖ :=
          mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ h4) (norm_nonneg _)
      _ < ε := by rw [one_mul]; exact h3
  calc 0 < P A * P A := ENNReal.mul_pos hn.ne' hn.ne'
    _ = (P.prod P) (A ×ˢ A) := (Measure.prod_prod A A).symm
    _ ≤ (P.prod P) (X₂ ⁻¹' {f | ‖f‖ < ε}) := measure_mono hsub
    _ = P {ω | ‖X ω‖ < ε} := by
        rw [← Measure.map_apply hX₂ hO, ← hlaw, Measure.map_apply hX hO]
        rfl

end SmallBall

/-! ## The band tilt -/

/-- `⟪k_{e^t,e^N,0}, k_{e^t,e^N,0}⟫ = N − t`. -/
theorem inner_bandVec_none {t N : ℝ} (htN : t ≤ N) :
    ⟪bandVec (kappa0 d) (Real.exp t) (Real.exp N) 0, bandVec (kappa0 d) (Real.exp t) (Real.exp N) 0⟫ = N - t := by
  rw [real_inner_self_eq_norm_sq, HigherDimLFPP.norm_bandVec_sq ConformalDimension.Field.isLFPPKernel_kappa0
    (Real.exp_pos t) (Real.exp_le_exp.2 htN), ← Real.exp_sub, Real.log_exp]

/-- `⟪k_{e^t,e^N,z} − k_{e^t,e^N,0}, k_{e^t,e^N,0}⟫ = m_N(z) − m_t(z)` (`0 ≤ t ≤ N`). -/
theorem inner_bandVec_some {t N : ℝ} (ht : 0 ≤ t) (htN : t ≤ N) (z : Rd d) :
    ⟪bandVec (kappa0 d) (Real.exp t) (Real.exp N) z - bandVec (kappa0 d) (Real.exp t) (Real.exp N) 0,
      bandVec (kappa0 d) (Real.exp t) (Real.exp N) 0⟫ = meanT N z - meanT t z := by
  have hsim : ∀ y : Rd d, bandVec (kappa0 d) (Real.exp t) (Real.exp N) (Real.exp t • y) =
      simL2 (LinearIsometryEquiv.refl ℝ (Rd d)) 0 (Real.exp_pos t)
        (bandVec (kappa0 d) 1 (Real.exp (N - t)) y) := by
    intro y
    have h := HigherDimLFPP.bandVec_sim ConformalDimension.Field.isLFPPKernel_kappa0
      (LinearIsometryEquiv.refl ℝ (Rd d)) 0 (Real.exp_pos t) (Real.exp_pos t) (Real.exp N) y
    have e1 : Real.exp t / Real.exp t = 1 := div_self (Real.exp_pos _).ne'
    have e2 : Real.exp N / Real.exp t = Real.exp (N - t) := (Real.exp_sub N t).symm
    rw [e1, e2, zero_add] at h
    exact h
  have hz : bandVec (kappa0 d) (Real.exp t) (Real.exp N) z =
      simL2 (LinearIsometryEquiv.refl ℝ (Rd d)) 0 (Real.exp_pos t)
        (bandVec (kappa0 d) 1 (Real.exp (N - t)) (Real.exp (-t) • z)) := by
    rw [← hsim, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  have h0 : bandVec (kappa0 d) (Real.exp t) (Real.exp N) 0 =
      simL2 (LinearIsometryEquiv.refl ℝ (Rd d)) 0 (Real.exp_pos t)
        (bandVec (kappa0 d) 1 (Real.exp (N - t)) 0) := by
    rw [← hsim, smul_zero]
  rw [hz, h0, ← map_sub, LinearIsometryEquiv.inner_map_map, inner_refVec_some (sub_nonneg.2 htN),
    meanT_sub_meanT_eq ht htN, meanT, smul_smul, ← Real.exp_add]
  congr 2
  ring_nf

section Band

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- The band centre increment `β = c_{e^t}(0) − c_{e^N}(0)` (scales `(e^t, e^N)`). -/
def bandIncr (P : Measure Ω) (W : WN d → Ω → ℝ) (t N : ℝ) (ω : Ω) : ℝ :=
  MinkowskiContent.Field.coarsePt P W (Real.exp t) 0 ω - MinkowskiContent.Field.coarsePt P W (Real.exp N) 0 ω

/-- The centred band `B⁰ = refPast t − refPast N` (scales `(e^t, e^N)` on `U`). -/
def band0 (P : Measure Ω) (W : WN d → Ω → ℝ) (ρ t N : ℝ) (ω : Ω) : C(PBall d ρ, ℝ) :=
  refPast P W ρ t ω - refPast P W ρ N ω

/-- The band family indexed by `Option U`: `none ↦ β`, `some z ↦ B⁰(z)`. -/
def bandFam (P : Measure Ω) (W : WN d → Ω → ℝ) (ρ t N : ℝ) (i : Option (PBall d ρ)) (ω : Ω) : ℝ :=
  Option.elim i (bandIncr P W t N ω) fun z => band0 P W ρ t N ω z

/-- Its white-noise vectors. -/
def bandVecF (d : ℕ) (ρ t N : ℝ) (i : Option (PBall d ρ)) : WN d :=
  Option.elim i (bandVec (kappa0 d) (Real.exp t) (Real.exp N) 0) fun z =>
    bandVec (kappa0 d) (Real.exp t) (Real.exp N) (z : Rd d) - bandVec (kappa0 d) (Real.exp t) (Real.exp N) 0

theorem measurable_bandIncr (t N : ℝ) : Measurable (bandIncr P W t N) :=
  (MinkowskiContent.Field.measurable_coarsePt _ 0).sub (MinkowskiContent.Field.measurable_coarsePt _ 0)

theorem measurable_band0 (ρ t N : ℝ) : Measurable (band0 P W ρ t N) :=
  ContinuousMap.measurable_iff_eval.2 fun z =>
    ((ContinuousMap.measurable_eval z).comp (measurable_refPast ρ t)).sub
      ((ContinuousMap.measurable_eval z).comp (measurable_refPast ρ N))

theorem measurable_bandFam (ρ t N : ℝ) (i : Option (PBall d ρ)) : Measurable (bandFam P W ρ t N i) := by
  cases i with
  | none => exact measurable_bandIncr t N
  | some z => exact (ContinuousMap.measurable_eval z).comp (measurable_band0 ρ t N)

theorem band0_ae [NeZero d] (hW : IsWhiteNoise P W) (ρ : ℝ) {t N : ℝ} (htN : t ≤ N) (z : PBall d ρ) :
    (fun ω => band0 P W ρ t N ω z) =ᵐ[P] W (bandVec (kappa0 d) (Real.exp t) (Real.exp N) (z : Rd d) -
      bandVec (kappa0 d) (Real.exp t) (Real.exp N) 0) := by
  have hle := Real.exp_le_exp.2 htN
  filter_upwards [refCoarse_ae hW ρ (Real.exp_pos t) z, refCoarse_ae hW ρ (Real.exp_pos N) z,
    hW.sub_ae (wnsPt (Real.exp t) (z : Rd d) - wnsPt (Real.exp t) 0)
      (wnsPt (Real.exp N) (z : Rd d) - wnsPt (Real.exp N) 0)] with ω h1 h2 h3
  have e : wnsPt (Real.exp t) (z : Rd d) - wnsPt (Real.exp t) 0 - (wnsPt (Real.exp N) (z : Rd d) -
      wnsPt (Real.exp N) 0) = bandVec (kappa0 d) (Real.exp t) (Real.exp N) (z : Rd d) -
        bandVec (kappa0 d) (Real.exp t) (Real.exp N) 0 := by
    rw [← wnsPt_sub_wnsPt_eq (Real.exp_pos t) hle, ← wnsPt_sub_wnsPt_eq (Real.exp_pos t) hle]
    abel
  rw [← e, h3]
  simp only [band0, ContinuousMap.sub_apply]
  rw [show refPast P W ρ t ω z = refCoarse P W ρ (Real.exp t) ω z from rfl,
    show refPast P W ρ N ω z = refCoarse P W ρ (Real.exp N) ω z from rfl, h1, h2]

theorem bandIncr_ae [NeZero d] (hW : IsWhiteNoise P W) {t N : ℝ} (htN : t ≤ N) :
    bandIncr P W t N =ᵐ[P] W (bandVec (kappa0 d) (Real.exp t) (Real.exp N) 0) := by
  filter_upwards [MinkowskiContent.Field.coarsePt_ae hW (Real.exp_pos t) 0,
    MinkowskiContent.Field.coarsePt_ae hW (Real.exp_pos N) 0,
    hW.sub_ae (wnsPt (Real.exp t) 0) (wnsPt (Real.exp N) 0)] with ω h1 h2 h3
  rw [bandIncr, h1, h2, ← h3, wnsPt_sub_wnsPt_eq (Real.exp_pos t) (Real.exp_le_exp.2 htN)]

theorem bandFam_ae [NeZero d] (hW : IsWhiteNoise P W) (ρ : ℝ) {t N : ℝ} (htN : t ≤ N) (i : Option (PBall d ρ)) :
    bandFam P W ρ t N i =ᵐ[P] W (bandVecF d ρ t N i) := by
  cases i with
  | none => exact bandIncr_ae hW htN
  | some z => exact band0_ae hW ρ htN z

/-- **The band tilt** (Cameron–Martin on the band `(e^t, e^N)`, `0 ≤ t ≤ N`):
`E[Ψ(β, B⁰) e^{λβ − λ²(N−t)/2}] = E[Ψ(β + λ(N − t), λ(m_N − m_t) + B⁰)]`. -/
theorem lintegral_tilt_band [NeZero d] (hW : IsWhiteNoise P W) (ρ : ℝ) {t N : ℝ} (ht : 0 ≤ t) (htN : t ≤ N)
    (lam : ℝ) {Ψ : ℝ × C(PBall d ρ, ℝ) → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ ω, Ψ (bandIncr P W t N ω, band0 P W ρ t N ω) *
        ENNReal.ofReal (Real.exp (lam * bandIncr P W t N ω - lam ^ 2 * (N - t) / 2)) ∂P =
      ∫⁻ ω, Ψ (bandIncr P W t N ω + lam * (N - t),
        lam • (meanTC ρ N - meanTC ρ t) + band0 P W ρ t N ω) ∂P := by
  have hZae := bandFam_ae (P := P) hW ρ htN
  have hZ : IsGaussianProcess (bandFam P W ρ t N) P :=
    (hW.isGaussianProcess_comp (bandVecF d ρ t N)).congr fun i => (hZae i).symm
  have hZm := measurable_bandFam (P := P) (W := W) ρ t N
  have hZc : ∀ i, P[bandFam P W ρ t N i] = 0 := fun i => by
    rw [integral_congr_ae (hZae i), hW.integral_eq_zero]
  have hcov : ∀ i, cov[bandFam P W ρ t N i, bandFam P W ρ t N none; P] =
      ⟪bandVecF d ρ t N i, bandVecF d ρ t N none⟫ :=
    fun i => by rw [HigherDimLFPP.covariance_congr_ae (hZae i) (hZae none), hW.cov_eq]
  have e3 : cov[bandFam P W ρ t N none, bandFam P W ρ t N none; P] = N - t := by
    rw [hcov]
    exact inner_bandVec_none htN
  have hc : Continuous fun g : C(PBall d ρ, ℝ) => lam • (meanTC ρ N - meanTC ρ t) + g :=
    continuous_const.add continuous_id
  have hV' : Measurable fun ω => (bandIncr P W t N ω + lam * (N - t),
      lam • (meanTC ρ N - meanTC ρ t) + band0 P W ρ t N ω) :=
    ((measurable_bandIncr t N).add_const _).prodMk (hc.measurable.comp (measurable_band0 ρ t N))
  have hι : Measurable (Prod.map (id : ℝ → ℝ) fun f : C(PBall d ρ, ℝ) => (f : PBall d ρ → ℝ)) :=
    measurable_id.prodMap measurable_coe_continuousMap
  refine lintegral_mul_eq_of_indicator prod_measurableSpace_eq_comap
    ((measurable_bandIncr t N).prodMk (measurable_band0 ρ t N)) hV'
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((measurable_const.mul (measurable_bandIncr t N)).sub_const _))) (fun B hB => ?_) hΨ
  have hΦ : Measurable fun f : Option (PBall d ρ) → ℝ =>
      B.indicator (1 : ℝ × (PBall d ρ → ℝ) → ℝ≥0∞) (optProj f) :=
    (measurable_one.indicator hB).comp measurable_optProj
  have h := LBMHigherDim.lintegral_mul_wick_one hZ hZm hZc none lam hΦ
  have e2 : ∀ ω, optProj (fun k => bandFam P W ρ t N k ω + lam * cov[bandFam P W ρ t N k,
      bandFam P W ρ t N none; P]) = Prod.map (id : ℝ → ℝ) (fun f : C(PBall d ρ, ℝ) => (f : PBall d ρ → ℝ))
        (bandIncr P W t N ω + lam * (N - t), lam • (meanTC ρ N - meanTC ρ t) + band0 P W ρ t N ω) := by
    intro ω
    simp only [hcov]
    refine Prod.ext ?_ ?_
    · simp only [optProj, bandFam, bandVecF, Option.elim, Prod.map_fst, id]
      rw [inner_bandVec_none htN]
    · funext z
      simp only [optProj, bandFam, bandVecF, Option.elim, Prod.map_snd, ContinuousMap.add_apply,
        ContinuousMap.smul_apply, ContinuousMap.sub_apply, meanTC_apply, smul_eq_mul]
      rw [inner_bandVec_some ht htN]
      ring
  refine Eq.trans (lintegral_congr fun ω => ?_) (Eq.trans h ?_)
  · rw [e3]
    rfl
  · rw [← lintegral_indicator_one (hV' (hι hB))]
    refine lintegral_congr fun ω => ?_
    rw [e2 ω]
    rfl

/-! ## (13.8): small balls of the past -/

/-- **(13.8)**: the past profile `g_* − g^{[t]}_* = γ(m_* − m_t) + refPast t` charges every ball around `0`. -/
theorem measure_norm_past_lt_pos [NeZero d] (hW : IsWhiteNoise P W) (ρ γ : ℝ) {t : ℝ} (ht : 0 ≤ t) {ε : ℝ}
    (hε : 0 < ε) : 0 < P {ω | ‖gStar P W ρ γ ω - gWin P W ρ γ t ω‖ < ε} := by
  have := hW.isProbabilityMeasure
  -- the cut-off `N`
  have hlim : Tendsto (fun N : ℝ => |γ| * (kkC d * ρ ^ 2 * Real.exp (-2 * N) / 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℝ => Real.exp (-2 * N)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
    have := ((h1.const_mul (kkC d * ρ ^ 2)).div_const 2).const_mul |γ|
    simpa [mul_assoc] using this
  obtain ⟨N, hN⟩ := ((hlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 4))).and
    (eventually_ge_atTop t)).exists
  have htN : t ≤ N := hN.2
  have hN0 : 0 ≤ N := ht.trans htN
  set mN : C(PBall d ρ, ℝ) := γ • (meanStarC ρ - meanTC ρ N)
  set c : C(PBall d ρ, ℝ) := γ • (meanTC ρ N - meanTC ρ t)
  have hmN : ‖mN‖ < ε / 4 := by
    calc ‖mN‖ = |γ| * ‖meanStarC ρ - meanTC ρ N‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ |γ| * (kkC d * ρ ^ 2 * Real.exp (-2 * N) / 2) :=
          mul_le_mul_of_nonneg_left (norm_meanStarC_sub_meanTC_le hN0) (abs_nonneg γ)
      _ < ε / 4 := hN.1
  set band : Ω → C(PBall d ρ, ℝ) := fun ω => c + band0 P W ρ t N ω
  set remote : Ω → C(PBall d ρ, ℝ) := fun ω => mN + refPast P W ρ N ω
  have hsplit : ∀ ω, gStar P W ρ γ ω - gWin P W ρ γ t ω = band ω + remote ω := by
    intro ω
    rw [gStar_sub_gWin]
    simp only [band, remote, c, mN, band0, smul_sub]
    abel
  have hO : ∀ r : ℝ, MeasurableSet {f : C(PBall d ρ, ℝ) | ‖f‖ < r} := fun r =>
    (isOpen_lt continuous_norm continuous_const).measurableSet
  -- the band part, by the tilt and Claim 1
  have hband : 0 < P (band ⁻¹' {f | ‖f‖ < ε / 2}) := by
    set Ψ : ℝ × C(PBall d ρ, ℝ) → ℝ≥0∞ := fun q => {f : C(PBall d ρ, ℝ) | ‖f‖ < ε / 2}.indicator 1 q.2
    have hΨ : Measurable Ψ := (measurable_one.indicator (hO _)).comp measurable_snd
    have htilt := lintegral_tilt_band (P := P) hW ρ ht htN γ hΨ
    have hbm : Measurable band :=
      (continuous_const.add continuous_id : Continuous fun f : C(PBall d ρ, ℝ) => c + f).measurable.comp
        (measurable_band0 ρ t N)
    have hR : ∫⁻ ω, Ψ (bandIncr P W t N ω + γ * (N - t), γ • (meanTC ρ N - meanTC ρ t) + band0 P W ρ t N ω) ∂P =
        P (band ⁻¹' {f | ‖f‖ < ε / 2}) := by
      rw [← lintegral_indicator_one (hbm (hO _))]
      rfl
    rw [← hR, ← htilt]
    have hfm : Measurable fun ω => Ψ (bandIncr P W t N ω, band0 P W ρ t N ω) *
        ENNReal.ofReal (Real.exp (γ * bandIncr P W t N ω - γ ^ 2 * (N - t) / 2)) :=
      (hΨ.comp ((measurable_bandIncr t N).prodMk (measurable_band0 ρ t N))).mul
        (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          ((measurable_const.mul (measurable_bandIncr t N)).sub_const _)))
    rw [lintegral_pos_iff_support hfm]
    have hsupp : {ω | ‖band0 P W ρ t N ω‖ < ε / 2} ⊆ Function.support fun ω =>
        Ψ (bandIncr P W t N ω, band0 P W ρ t N ω) *
          ENNReal.ofReal (Real.exp (γ * bandIncr P W t N ω - γ ^ 2 * (N - t) / 2)) := by
      intro ω hω
      simp only [Function.mem_support, Ψ, ne_eq, mul_eq_zero, not_or]
      refine ⟨?_, ?_⟩
      · rw [indicator_of_mem (show band0 P W ρ t N ω ∈ {f : C(PBall d ρ, ℝ) | ‖f‖ < ε / 2} from hω)]
        exact one_ne_zero
      · exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
    refine lt_of_lt_of_le ?_ (measure_mono hsupp)
    exact measure_norm_lt_pos hW _ (measurable_band0 ρ t N) (fun z => band0_ae hW ρ htN z) (half_pos hε)
  -- the remote part, by Claim 1
  have hremote : 0 < P (remote ⁻¹' {f | ‖f‖ < ε / 2}) := by
    have h1 : 0 < P {ω | ‖refPast P W ρ N ω‖ < ε / 4} :=
      measure_norm_lt_pos hW _ (measurable_refPast ρ N) (fun z => refCoarse_ae hW ρ (Real.exp_pos N) z)
        (by positivity)
    refine lt_of_lt_of_le h1 (measure_mono fun ω hω => ?_)
    simp only [mem_preimage, mem_ofPred_eq, remote] at hω ⊢
    calc ‖mN + refPast P W ρ N ω‖ ≤ ‖mN‖ + ‖refPast P W ρ N ω‖ := norm_add_le _ _
      _ < ε / 4 + ε / 4 := add_lt_add hmN hω
      _ = ε / 2 := by ring
  -- independence
  have hind := indepFun_refPast_sub_refPast (P := P) hW ρ htN
  have hind' : IndepFun band remote P :=
    hind.comp (φ := fun f => c + f) (ψ := fun f => mN + f) (continuous_const.add continuous_id).measurable
      (continuous_const.add continuous_id).measurable
  have hmul := hind'.measure_inter_preimage_eq_mul _ _ (hO (ε / 2)) (hO (ε / 2))
  calc 0 < P (band ⁻¹' {f | ‖f‖ < ε / 2}) * P (remote ⁻¹' {f | ‖f‖ < ε / 2}) :=
        ENNReal.mul_pos hband.ne' hremote.ne'
    _ = P (band ⁻¹' {f | ‖f‖ < ε / 2} ∩ remote ⁻¹' {f | ‖f‖ < ε / 2}) := hmul.symm
    _ ≤ P {ω | ‖gStar P W ρ γ ω - gWin P W ρ γ t ω‖ < ε} := by
        refine measure_mono fun ω hω => ?_
        simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq] at hω ⊢
        rw [hsplit]
        calc ‖band ω + remote ω‖ ≤ ‖band ω‖ + ‖remote ω‖ := norm_add_le _ _
          _ < ε / 2 + ε / 2 := add_lt_add hω.1 hω.2
          _ = ε := add_halves ε

end Band

end MinkowskiContent.Positivity
