import AlmostSureLFPP.LwcNoise
import AlmostSureLFPP.LwcPair

/-!
# Step C5 (`Lwc`), part 4: the comparison field is the convolution plus an independent noise

`Cmp W' o' L ϱ`: in law and up to constants the cutoff `W'.cut o' 2^{-(v+L)}` is `h ∗ ϱ_{2^{-v}} + N(2^v ·)`, with ONE centred Gaussian field `N`, independent of `h`, with bounded variance and covariances which tend to `0` at infinity.
Both sides are Gaussian with the same variances of the increments (`Incr`), so the laws of the fields minus their values at `0` are equal.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set PositiveQMetric NonposCharge AlmostSureLFPP.Skel
open HigherDimLQGMetric (IsNormalizedLGF ofCont addFun)
open HigherDimLFPP.DGZ (cbox)

namespace AlmostSureLFPP.Lwc
variable {d : ℕ}

/-- the increments of `F` are centred Gaussian; the variance over `z` is `V z` -/
structure Incr {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (F : Ω → C(Space d, ℝ)) (V : Space d → ℝ) : Prop where
  measurable : Measurable F
  gaussian : IsGaussianProcess (fun x ω => F ω x - F ω 0) P
  centered : ∀ x, ∫ ω, (F ω x - F ω 0) ∂P = 0
  var : ∀ x y, ∫ ω, (F ω x - F ω y) ^ 2 ∂P = V (x - y)

section
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {F : Ω → C(Space d, ℝ)} {V : Space d → ℝ}

theorem Incr.pin (h : Incr P F V) : IsCGauss P fun ω => pin0 (F ω) := ⟨measurable_pin0.comp h.measurable, h.gaussian, h.centered⟩

theorem Incr.cov (h : Incr P F V) (x y : Space d) : ∫ ω, pin0 (F ω) x * pin0 (F ω) y ∂P = (V x + V y - V (x - y)) / 2 := by
  have hx := Spc.memLp_eval h.pin x
  have hy := Spc.memLp_eval h.pin y
  have h1 := h.var x 0
  have h2 := h.var y 0
  have h3 := h.var x y
  rw [sub_zero] at h1 h2
  have q1 : Integrable (fun ω => (F ω x - F ω 0) ^ 2) P := hx.integrable_sq
  have q2 : Integrable (fun ω => (F ω y - F ω 0) ^ 2) P := hy.integrable_sq
  have q3 : Integrable (fun ω => (F ω x - F ω 0) ^ 2 + (F ω y - F ω 0) ^ 2) P := q1.add q2
  have h4 : ∀ ω, (F ω x - F ω y) ^ 2 = (pin0 (F ω) x - pin0 (F ω) y) ^ 2 := fun ω => by simp
  have h5 : Integrable (fun ω => (F ω x - F ω y) ^ 2) P := by simp only [h4]; exact (hx.sub hy).integrable_sq
  rw [← h1, ← h2, ← h3, ← integral_add q1 q2, ← integral_sub q3 h5, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [pin0_apply]
  ring

theorem Incr.law {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {F' : Ω' → C(Space d, ℝ)} (h : Incr P F V) (h' : Incr P' F' V) :
    P.map (fun ω => pin0 (F ω)) = P'.map fun ω => pin0 (F' ω) :=
  Spc.law_unique h.pin h'.pin fun x y => by rw [h.cov, h'.cov]

/-- the sum of independent fields -/
theorem Incr.add {Ω₂ : Type} [MeasurableSpace Ω₂] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂] {F₂ : Ω₂ → C(Space d, ℝ)} {V₂ V' : Space d → ℝ} (h : Incr P F V) (h₂ : Incr P₂ F₂ V₂) (hV : ∀ z, V' z = V z + V₂ z) :
    Incr (P.prod P₂) (fun p => F p.1 + F₂ p.2) V' := by
  have m1 : Measurable fun p : Ω × Ω₂ => F p.1 := h.measurable.comp measurable_fst
  have m2 : Measurable fun p : Ω × Ω₂ => F₂ p.2 := h₂.measurable.comp measurable_snd
  have hmp1 : MeasurePreserving (Prod.fst : Ω × Ω₂ → Ω) (P.prod P₂) P := measurePreserving_fst
  have hmp2 : MeasurePreserving (Prod.snd : Ω × Ω₂ → Ω₂) (P.prod P₂) P₂ := measurePreserving_snd
  have i1 : ∀ x, MemLp (fun ω => F ω x - F ω 0) 2 P := fun x => Spc.memLp_eval h.pin x
  have i2 : ∀ x, MemLp (fun ω => F₂ ω x - F₂ ω 0) 2 P₂ := fun x => Spc.memLp_eval h₂.pin x
  have j1 : ∀ x, MemLp (fun p : Ω × Ω₂ => F p.1 x - F p.1 0) 2 (P.prod P₂) := fun x => (i1 x).comp_measurePreserving hmp1
  have j2 : ∀ x, MemLp (fun p : Ω × Ω₂ => F₂ p.2 x - F₂ p.2 0) 2 (P.prod P₂) := fun x => (i2 x).comp_measurePreserving hmp2
  have k1 : ∀ f : Ω → ℝ, AEStronglyMeasurable f P → ∫ p : Ω × Ω₂, f p.1 ∂(P.prod P₂) = ∫ ω, f ω ∂P := fun f hf => by
    conv_rhs => rw [← hmp1.map_eq]
    rw [integral_map measurable_fst.aemeasurable (by rw [hmp1.map_eq]; exact hf)]
  have k2 : ∀ f : Ω₂ → ℝ, AEStronglyMeasurable f P₂ → ∫ p : Ω × Ω₂, f p.2 ∂(P.prod P₂) = ∫ ω, f ω ∂P₂ := fun f hf => by
    conv_rhs => rw [← hmp2.map_eq]
    rw [integral_map measurable_snd.aemeasurable (by rw [hmp2.map_eq]; exact hf)]
  refine ⟨ContinuousMap.measurable_iff_eval.2 fun x => ((measurable_eval x).comp m1).add ((measurable_eval x).comp m2), ⟨fun I => ?_⟩, fun x => ?_, fun x y => ?_⟩
  · have mI1 : Measurable fun ω => I.restrict fun x => F ω x - F ω 0 := measurable_pi_iff.2 fun x => ((measurable_eval _).comp h.measurable).sub ((measurable_eval _).comp h.measurable)
    have mI2 : Measurable fun ω => I.restrict fun x => F₂ ω x - F₂ ω 0 := measurable_pi_iff.2 fun x => ((measurable_eval _).comp h₂.measurable).sub ((measurable_eval _).comp h₂.measurable)
    have g1 : HasGaussianLaw (fun p : Ω × Ω₂ => I.restrict fun x => F p.1 x - F p.1 0) (P.prod P₂) := ⟨(mI1.comp measurable_fst).aemeasurable, by
      have := (h.gaussian.hasGaussianLaw I).isGaussian_map
      rw [← hmp1.map_eq, Measure.map_map mI1 measurable_fst] at this
      exact this⟩
    have g2 : HasGaussianLaw (fun p : Ω × Ω₂ => I.restrict fun x => F₂ p.2 x - F₂ p.2 0) (P.prod P₂) := ⟨(mI2.comp measurable_snd).aemeasurable, by
      have := (h₂.gaussian.hasGaussianLaw I).isGaussian_map
      rw [← hmp2.map_eq, Measure.map_map mI2 measurable_snd] at this
      exact this⟩
    have hi : IndepFun (fun p : Ω × Ω₂ => I.restrict fun x => F p.1 x - F p.1 0) (fun p : Ω × Ω₂ => I.restrict fun x => F₂ p.2 x - F₂ p.2 0) (P.prod P₂) :=
      indepFun_prod (X := fun ω => I.restrict fun x => F ω x - F ω 0) (Y := fun ω => I.restrict fun x => F₂ ω x - F₂ ω 0) mI1 mI2
    refine (hi.hasGaussianLaw g1 g2).add.congr (ae_of_all _ fun p => funext fun x => ?_)
    simp only [Pi.add_apply, Finset.restrict_def, ContinuousMap.add_apply]; ring
  · have e : ∀ p : Ω × Ω₂, (F p.1 + F₂ p.2) x - (F p.1 + F₂ p.2) 0 = (F p.1 x - F p.1 0) + (F₂ p.2 x - F₂ p.2 0) := fun p => by simp only [ContinuousMap.add_apply]; ring
    simp only [e]
    rw [integral_add ((j1 x).integrable one_le_two) ((j2 x).integrable one_le_two), k1 (fun ω => F ω x - F ω 0) (i1 x).1, k2 (fun ω => F₂ ω x - F₂ ω 0) (i2 x).1, h.centered, h₂.centered, add_zero]
  · have i3 : MemLp (fun ω => F ω x - F ω y) 2 P := ((i1 x).sub (i1 y)).ae_eq (ae_of_all _ fun ω => by simp)
    have i4 : MemLp (fun ω => F₂ ω x - F₂ ω y) 2 P₂ := ((i2 x).sub (i2 y)).ae_eq (ae_of_all _ fun ω => by simp)
    have j3 : MemLp (fun p : Ω × Ω₂ => F p.1 x - F p.1 y) 2 (P.prod P₂) := i3.comp_measurePreserving hmp1
    have j4 : MemLp (fun p : Ω × Ω₂ => F₂ p.2 x - F₂ p.2 y) 2 (P.prod P₂) := i4.comp_measurePreserving hmp2
    have z : ∫ ω, (F ω x - F ω y) ∂P = 0 := by
      have := integral_sub ((i1 x).integrable one_le_two) ((i1 y).integrable one_le_two)
      rw [h.centered, h.centered, sub_zero] at this
      simpa using this
    have e : ∀ p : Ω × Ω₂, ((F p.1 + F₂ p.2) x - (F p.1 + F₂ p.2) y) ^ 2 = ((F p.1 x - F p.1 y) ^ 2 + (F₂ p.2 x - F₂ p.2 y) ^ 2) + 2 * ((F p.1 x - F p.1 y) * (F₂ p.2 x - F₂ p.2 y)) := fun p => by simp only [ContinuousMap.add_apply]; ring
    simp only [e]
    have q1 : Integrable (fun p : Ω × Ω₂ => (F p.1 x - F p.1 y) ^ 2) (P.prod P₂) := j3.integrable_sq
    have q2 : Integrable (fun p : Ω × Ω₂ => (F₂ p.2 x - F₂ p.2 y) ^ 2) (P.prod P₂) := j4.integrable_sq
    have q3 : Integrable (fun p : Ω × Ω₂ => (F p.1 x - F p.1 y) * (F₂ p.2 x - F₂ p.2 y)) (P.prod P₂) := j3.integrable_mul j4
    have q4 : Integrable (fun p : Ω × Ω₂ => (F p.1 x - F p.1 y) ^ 2 + (F₂ p.2 x - F₂ p.2 y) ^ 2) (P.prod P₂) := q1.add q2
    rw [integral_add q4 (q3.const_mul 2), integral_add q1 q2, integral_const_mul,
      integral_prod_mul (fun ω => F ω x - F ω y) (fun ω => F₂ ω x - F₂ ω y), z, zero_mul, mul_zero, add_zero, k1 (fun ω => (F ω x - F ω y) ^ 2) i3.integrable_sq.1, k2 (fun ω => (F₂ ω x - F₂ ω y) ^ 2) i4.integrable_sq.1, h.var, h₂.var, hV]

end

/-! ### The three fields -/

theorem incr_mollify {c : ℝ} (hc : ∀ φ : HigherDimLQGMetric.TestRd0 d, HigherDimLQGMetric.logCovRd φ.1 φ.1 = c * ∫ ζ : Space d, ‖ζ‖ ^ (-(d : ℝ)) * ‖FourierTransform.fourier (fun x : Space d => (φ.1 x : ℂ)) ζ‖ ^ 2)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Distribution d} (hh : IsNormalizedLGF h P) (ϱ : Mollifier d) {ε : Scale} {δ r : ℝ} (hδ : 0 < δ) (hε : ε.1 = δ * r) :
    Incr P (fun ω => mollifiedField ϱ ε (h ω)) fun z => incV (mY c ϱ r) (δ⁻¹ • z) := by
  have e : ∀ x ω, mollifiedField ϱ ε (h ω) x - mollifiedField ϱ ε (h ω) 0 = h ω (dif ϱ ε x 0).1 := fun x ω => (map_sub (h ω) _ _).symm
  refine ⟨(measurable_mollifiedField ϱ ε).comp hh.1.measurable, ?_, fun x => ?_, fun x y => var_mollify hc hh ϱ hδ hε x y⟩
  · exact (hh.1.gaussian.comp_right fun x => dif ϱ ε x 0).congr fun x => ae_of_all _ fun ω => (e x ω).symm
  · simp only [e]; exact hh.1.centered _

theorem incr_sharp [NeZero d] (hd : 1 ≤ d) {K : NoiseKernel d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (S : Setup K P) (hm : ∀ ε, Measurable (S.hcut .sphere ε)) {v : ℝ} (hv : 0 < v) {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) (hε : (2 : ℝ) ^ (-v) = δ * r) :
    Incr P (S.hcut .sphere ((2 : ℝ) ^ (-v))) fun z => incV (mZ K r) (δ⁻¹ • z) := by
  have e : ∀ x y, (fun ω => S.hcut .sphere ((2 : ℝ) ^ (-v)) ω x - S.hcut .sphere ((2 : ℝ) ^ (-v)) ω y) =ᵐ[P] S.W (Nea.idx K v x - Nea.idx K v y) := fun x y => by
    filter_upwards [Nea.fld_ae S hv.le x, Nea.fld_ae S hv.le y, S.whiteNoise.sub_ae (Nea.idx K v x) (Nea.idx K v y)] with ω h1 h2 h3
    rw [Nea.hcut_eq_fld S hv.le, Nea.hcut_eq_fld S hv.le, h1, h2, h3]
    simp
  refine ⟨hm _, (S.whiteNoise.isGaussianProcess_comp fun x => Nea.idx K v x - Nea.idx K v 0).congr fun x => (e x 0).symm, fun x => (integral_congr_ae (e x 0)).trans (S.whiteNoise.integral_eq_zero _), fun x y => ?_⟩
  rw [← var_idx hd K hv hδ hr hε x y]
  have h1 := S.whiteNoise.cov_eq (Nea.idx K v x - Nea.idx K v y) (Nea.idx K v x - Nea.idx K v y)
  rw [covariance_eq_sub (S.whiteNoise.memLp _ 2 ENNReal.ofNat_ne_top) (S.whiteNoise.memLp _ 2 ENNReal.ofNat_ne_top), S.whiteNoise.integral_eq_zero, zero_mul, sub_zero, real_inner_self_eq_norm_sq] at h1
  rw [← h1]
  refine integral_congr_ae ?_
  filter_upwards [e x y] with ω hω
  simp only [Pi.mul_apply, ← hω]; ring

theorem incr_noise {s : Space d → ℝ} (hs : IsSpec s) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → C(Space d, ℝ)} (hN : IsCGauss P N) (hS : HasSpec P N s) (t : ℝ) :
    Incr P (fun ω => dil t (N ω)) fun z => incV s (t • z) := by
  have hi : ∀ x, Integrable (fun ω => N ω x) P := fun x => (Spc.memLp_eval hN x).integrable one_le_two
  refine ⟨(measurable_dil t).comp hN.measurable, ?_, fun x => ?_, fun x y => ?_⟩
  · refine ⟨fun I => ?_⟩
    classical
    let J : Finset (Space d) := insert 0 (I.image fun x => t • x)
    have h0 : (0 : Space d) ∈ J := Finset.mem_insert_self _ _
    have hJ : ∀ x : I, t • (x : Space d) ∈ J := fun x => Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ x.2)
    let T : (J → ℝ) →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi fun x => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => ℝ) ⟨_, hJ x⟩ - ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => ℝ) ⟨0, h0⟩
    refine ((hN.gaussian.hasGaussianLaw J).map_fun T).congr (ae_of_all _ fun ω => funext fun x => ?_)
    simp [T]
  · simp only [dil_apply, smul_zero]
    rw [integral_sub (hi _) (hi _), hN.centered, hN.centered, sub_zero]
  · have hx := Spc.memLp_eval hN (t • x)
    have hy := Spc.memLp_eval hN (t • y)
    have e : ∀ ω, (dil t (N ω) x - dil t (N ω) y) ^ 2 = (N ω (t • x) * N ω (t • x) + N ω (t • y) * N ω (t • y)) - 2 * (N ω (t • x) * N ω (t • y)) := fun ω => by simp only [dil_apply]; ring
    simp only [e]
    have q1 : Integrable (fun ω => N ω (t • x) * N ω (t • x)) P := hx.integrable_mul hx
    have q2 : Integrable (fun ω => N ω (t • y) * N ω (t • y)) P := hy.integrable_mul hy
    have q3 : Integrable (fun ω => N ω (t • x) * N ω (t • y)) P := hx.integrable_mul hy
    have q4 : Integrable (fun ω => N ω (t • x) * N ω (t • x) + N ω (t • y) * N ω (t • y)) P := q1.add q2
    rw [integral_sub q4 (q3.const_mul 2), integral_add q1 q2, integral_const_mul, hS, hS, hS, sub_self, sub_self, ← smul_sub]
    have h1 := Spc.integrable hs
    have h2 := Spc.integrable_mul hs (f := fun ζ => Real.cos (2 * Real.pi * inner ℝ ζ (t • (x - y)))) (C := 1) (by fun_prop) fun ζ => Real.abs_cos_le_one _
    have h3 : cosT s 0 = ∫ ζ, s ζ := by simp [cosT]
    rw [h3, cosT, incV, ← two_mul, ← mul_sub, ← integral_sub h1 h2, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
    simp only [osc, real_inner_comm ζ]; ring

/-! ### The comparison -/

/-- **the comparison field is the convolution plus an independent micro-noise** -/
def Cmp [NeZero d] {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} (W' : World (d := d) P') (o' : Option (Mollifier d)) (L : ℝ) (ϱ : Mollifier d) (σ : ℝ) : Prop :=
  ∃ (Ω₂ : Type) (_ : MeasurableSpace Ω₂) (P₂ : Measure Ω₂) (_ : IsProbabilityMeasure P₂) (N : Ω₂ → C(Space d, ℝ)), Micro P₂ N σ ∧
    (∀ v : ℝ, 0 < v → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d), IsNormalizedLGF h P →
      P'.map (fun ω => pin0 (W'.cut o' (dep (v + L)) ω)) = (P.prod P₂).map fun p => pin0 (mollifiedField ϱ (dep v) (h p.1) + dil ((2 : ℝ) ^ v) (N p.2))) ∧
    (∀ ε, Measurable (W'.cut o' ε)) ∧
    ∀ (φ : Test d) (w : ℕ → ℝ), Tendsto w atTop atTop → TendstoInMeasure P' (fun n ω => ∫ x, φ x * W'.cut o' (dep (w n)) ω x) atTop fun ω => W'.h ω φ

theorem micro_of_spec {s : Space d → ℝ} (hs : IsSpec s) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → C(Space d, ℝ)} (hN : IsCGauss P N) (hS : HasSpec P N s) : Micro P N √(∫ ζ, s ζ) := by
  refine ⟨hN, fun x => ?_, fun γ hγ => ?_⟩
  · rw [Real.sq_sqrt (integral_nonneg hs.nonneg)]
    refine le_of_eq ?_
    have h := hS x x
    rw [sub_self] at h
    simp only [sq]; rw [h]; simp [cosT]
  · obtain ⟨A, hA, H⟩ := cov_small hs hγ
    refine ⟨A, hA, fun x y hxy => ?_⟩
    rw [hS]
    refine H _ ?_
    by_contra hle
    refine hxy fun i => ?_
    have h1 := (PiLp.norm_apply_le (y - x) i).trans ((norm_sub_rev y x).le.trans (not_lt.1 hle))
    rwa [Real.norm_eq_abs] at h1

end AlmostSureLFPP.Lwc
