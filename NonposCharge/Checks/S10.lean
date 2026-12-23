import NonposCharge.Defs.S12a
import NonposCharge.Checks.S09
import NonposCharge.Proofs.S09LocP
import NonposCharge.Proofs.S11FinA
import PositiveQMetric.S11.CubeCoordinates
import PositiveQMetric.Bridges.F0.Common

/-!
# Checks of the definitions for Section 10 and of the shared definitions of Section 12

Small proved statements which show that these notions are neither empty nor trivial, and that no default value enters the statements. Useful for proofs: `internal_smulMet`,
`measurable_dMet` (`d_t` is a random metric in the sense of Convention 9.4), `continuous_dMet_fam` (`f ↦ (c D_f(·,·;F))_F` is continuous), `TestNoise.T_eq_inner`, `famMet_fam` (`inf_F D(·,·;F) = D`),
`ScaleData.ae_le_Cstar`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal RealInnerProductSpace BoundedContinuousFunction

namespace NonposCharge

variable {d : ℕ}

/-! ### `d_t` is a random metric -/

/-- `(c D)(·,·;F) = c D(·,·;F)`. -/
theorem internal_smulMet (c : PosReal) (D : ExtMetric (Space d)) (F : Set (Space d)) (p : F × F) :
    (smulMet c D).internal F p = ENNReal.ofReal c * D.internal F p := by
  let e : D.Space ≃ (smulMet c D).Space := Equiv.refl (Space d)
  have h := internalEDist_image_of_edist_eq e (c := ENNReal.ofReal c) (ENNReal.ofReal_pos.2 c.2).ne' ENNReal.ofReal_ne_top
    (fun a b => smulMet_apply c D a b) (D.pt '' F) (D.pt p.1) (D.pt p.2)
  rw [← image_comp] at h
  exact h

theorem pathMet_add_const (ξ c : ℝ) (f : C(Space d, ℝ)) :
    pathMet ξ (f + ContinuousMap.const _ c) = smulMet (expPos (ξ * c)) (pathMet ξ f) := by
  refine ExtMetric.ext fun p => ?_
  obtain ⟨x, y⟩ := p
  rw [smulMet_apply, pathMet_apply, pathMet_apply]
  exact Bridges.weightedDistanceIn_add_const ξ f.continuous c univ x y

theorem internal_pathMet_mono {ξ : ℝ} (hξ : 0 ≤ ξ) {f g : C(Space d, ℝ)} {F : Set (Space d)} (h : ∀ x ∈ F, f x ≤ g x) (p : F × F) :
    (pathMet ξ f).internal F p ≤ (pathMet ξ g).internal F p := by
  obtain ⟨x, y⟩ := p
  rw [pathMet, pathMet, S11.contExtMetric_internal_eq, S11.contExtMetric_internal_eq,
    S04.fieldLfppMetric_internal_eq_euclidean_weightedDistOn, S04.fieldLfppMetric_internal_eq_euclidean_weightedDistOn,
    S04.euclidean_weightedDistOn, S04.euclidean_weightedDistOn]
  exact weylDistOn_mono_weight fun z hz => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (h z hz) hξ)

/-- If `f ≤ g + ε` on `F`, then `D_f(·,·;F) ≤ e^{ξε} D_g(·,·;F)`. -/
theorem internal_pathMet_le {ξ : ℝ} (hξ : 0 ≤ ξ) {f g : C(Space d, ℝ)} {F : Set (Space d)} {ε : ℝ} (h : ∀ x ∈ F, f x ≤ g x + ε)
    (p : F × F) : (pathMet ξ f).internal F p ≤ ENNReal.ofReal (Real.exp (ξ * ε)) * (pathMet ξ g).internal F p := by
  refine (internal_pathMet_mono hξ (g := g + ContinuousMap.const _ ε) h p).trans_eq ?_
  rw [pathMet_add_const, internal_smulMet]; rfl

private theorem le_of_exp_mul {ξ : ℝ} {a b : ℝ≥0∞} (h : ∀ ε : ℝ, 0 < ε → a ≤ ENNReal.ofReal (Real.exp (ξ * ε)) * b) : a ≤ b := by
  have h1 : Tendsto (fun ε : ℝ => ENNReal.ofReal (Real.exp (ξ * ε))) (𝓝[>] 0) (𝓝 1) := by
    have h2 : Continuous fun ε : ℝ => ENNReal.ofReal (Real.exp (ξ * ε)) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    have h3 := h2.tendsto 0
    simp only [mul_zero, Real.exp_zero, ENNReal.ofReal_one] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  have h4 := ENNReal.Tendsto.mul_const (b := b) h1 (Or.inl one_ne_zero)
  rw [one_mul] at h4
  exact ge_of_tendsto h4 (eventually_mem_nhdsWithin.mono fun ε hε => h ε hε)

theorem fam_smul_pathMet (c : PosReal) (ξ : ℝ) (f : C(Space d, ℝ)) (F : Polycube d) (p : F.1 × F.1) :
    (smulMet c (pathMet ξ f)).fam F p = ENNReal.ofReal c * (pathMet ξ f).internal F p := by
  rw [← internal_smulMet]
  refine epiOn_apply (lsc_internal_of_continuous ?_ F.isCompact) p
  have h := (ENNReal.continuous_const_mul (a := ENNReal.ofReal c) ENNReal.ofReal_ne_top).comp (continuous_pathMet ξ f)
  exact (funext fun p => (smulMet_apply c (pathMet ξ f) p.1 p.2).symm : _ = fun p : Space d × Space d => smulMet c (pathMet ξ f) p) ▸ h

/-- `f ↦ (c D_f(·,·;F))_F` is a continuous map from `C(ℝ^d)` to `∏_F LSC(F)`. -/
theorem continuous_dMet_fam (c : PosReal) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    Continuous fun f : C(Space d, ℝ) => (smulMet c (pathMet ξ f)).fam := by
  refine continuous_pi fun F => continuous_iff_seqContinuous.2 fun f f₀ hf => ?_
  have hev : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ (F : Set (Space d)), |f₀ x - f n x| < ε := fun ε hε =>
    Metric.tendstoUniformlyOn_iff.1 (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 hf F F.isCompact) ε hε
  have h1 : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ p : F.1 × F.1, (smulMet c (pathMet ξ f₀)).fam F p ≤
      ENNReal.ofReal (Real.exp (ξ * ε)) * (smulMet c (pathMet ξ (f n))).fam F p := fun ε hε => (hev ε hε).mono fun n hn p => by
    rw [fam_smul_pathMet, fam_smul_pathMet, mul_left_comm]
    exact mul_le_mul' le_rfl (internal_pathMet_le hξ (fun x hx => by linarith [(abs_lt.1 (hn x hx)).2]) p)
  have h2 : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ p : F.1 × F.1, (smulMet c (pathMet ξ (f n))).fam F p ≤
      ENNReal.ofReal (Real.exp (ξ * ε)) * (smulMet c (pathMet ξ f₀)).fam F p := fun ε hε => (hev ε hε).mono fun n hn p => by
    rw [fam_smul_pathMet, fam_smul_pathMet, mul_left_comm]
    exact mul_le_mul' le_rfl (internal_pathMet_le hξ (fun x hx => by linarith [(abs_lt.1 (hn x hx)).1]) p)
  have hinf : ∀ (p : ℕ → F.1 × F.1) (q : F.1 × F.1), Tendsto p atTop (𝓝 q) → (smulMet c (pathMet ξ f₀)).fam F q ≤
      liminf (fun n => (smulMet c (pathMet ξ (f n))).fam F (p n)) atTop := fun p q hp => by
    refine le_of_exp_mul (ξ := ξ) fun ε hε => ?_
    have h3 : (smulMet c (pathMet ξ f₀)).fam F q ≤ liminf (fun n => (smulMet c (pathMet ξ f₀)).fam F (p n)) atTop :=
      le_of_forall_lt_imp_le_of_dense fun a ha =>
        le_liminf_of_le (h := (hp.eventually (((smulMet c (pathMet ξ f₀)).fam F).2 q a ha)).mono fun n hn => hn.le)
    refine h3.trans ?_
    rw [← ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top]
    exact liminf_le_liminf ((h1 ε hε).mono fun n hn => hn (p n))
  refine (lscOn_tendsto_iff F.1 _ _).2 ⟨hinf, fun q => ⟨fun _ => q, tendsto_const_nhds, ?_⟩⟩
  refine tendsto_of_le_liminf_of_limsup_le (hinf _ q tendsto_const_nhds) (le_of_exp_mul (ξ := ξ) fun ε hε => ?_)
  exact limsup_le_of_le (h := (h2 ε hε).mono fun n hn => hn q)

section Setup

variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `d_t` is a measurable random metric (Convention 9.4). -/
theorem Setup.measurable_dMet (S : Setup K P) {ξ : ℝ} (hξ : 0 ≤ ξ) (t : ℝ≥0) : Measurable (S.dMet ξ t) :=
  measurable_extMetric_of_regular (fun _ => Proofs.affMet_isLocallyRegular (Proofs.pathMet_isLocallyRegular ξ _) _ 1 0)
    ((continuous_dMet_fam _ hξ).measurable.comp (S.measurable_sharp t))

/-- The laws of `(W, X)` in the statements are probability measures. -/
theorem Setup.isProbabilityMeasure_lawWith (S : Setup K P) {E : Type*} [MeasurableSpace E] {X : Ω → E} (hX : AEMeasurable X P) :
    IsProbabilityMeasure (S.lawWith X).toMeasure := by
  have := S.isProbabilityMeasure
  exact (Measure.isProbabilityMeasure_map_iff
    ((measurable_pi_iff.2 fun v => S.whiteNoise.measurable v).aemeasurable.prodMk hX)).2 inferInstance

omit [NeZero d] in
/-- Limits of laws are probability measures: no mass is lost, and the default value of `Measure.map` is not a limit. -/
theorem isProbabilityMeasure_of_tendsto {E : Type*} [TopologicalSpace E] [MeasurableSpace E] {μ : ℕ → NoiseLaw d E} {ν : NoiseLaw d E}
    (hμ : ∀ n, IsProbabilityMeasure (μ n).toMeasure) (h : Tendsto μ atTop (𝓝 ν)) : IsProbabilityMeasure ν.toMeasure := by
  have h1 := noiseLaw_tendsto_iff.1 h 0 Fin.elim0 (BoundedContinuousFunction.const _ 1)
  simp only [BoundedContinuousFunction.const_apply, integral_const, smul_eq_mul, mul_one] at h1
  have h2 : ∀ n, (μ n).toMeasure.real univ = 1 := fun n => by have := hμ n; exact probReal_univ
  simp only [h2] at h1
  have h3 : ν.toMeasure.real univ = 1 := (tendsto_nhds_unique h1 tendsto_const_nhds)
  exact ⟨by rw [measureReal_def] at h3; exact (ENNReal.toReal_eq_one_iff _).1 h3⟩

/-- Versions of the fields exist under every law of a scale family. -/
theorem IsScaleFamily.nonempty_field {O : Type*} {ξ : ℝ} {A : ScaleData d O} (hA : IsScaleFamily K ξ A) (ω : O) :
    Nonempty (A.Field K ω) := by
  obtain ⟨S, hS⟩ := Setup.exists_setup (hA.noise ω) K
  exact ⟨⟨S, hS⟩⟩

theorem IsScaleFamily.isProbabilityMeasure {O : Type*} {ξ : ℝ} {A : ScaleData d O} (hA : IsScaleFamily K ξ A) (ω : O) :
    IsProbabilityMeasure (A.law ω) := (hA.noise ω).isProbabilityMeasure

/-- The two components of `ω^{t,s}` are exchanged if `t` and `s` are. (This is the origin of `ω^{sw}`.) -/
theorem Setup.env_swap (S : Setup K P) (ξ : ℝ) (t s : ℝ≥0) :
    (S.env ξ s t).1 = (S.env ξ t s).2.1 ∧ (S.env ξ s t).2.1 = (S.env ξ t s).1 := ⟨rfl, rfl⟩

/-- `κ_0 = 1`. -/
theorem Setup.kap_zero (S : Setup K P) (ξ : ℝ) (t : ℝ≥0) : S.kap ξ t 0 = 1 := by
  rw [kap, Nat.cast_zero, tsub_zero, mul_inv_cancel]

end Setup

/-! ### Smooth shifts -/

/-- `0` is a test function; so is every smooth function with compact support in `{u > 0}`. -/
instance : Inhabited (TestNoise d) := ⟨⟨0, contDiff_const, HasCompactSupport.zero, by simp⟩⟩

/-- There are test functions different from `0`. -/
theorem exists_testNoise_ne_zero : ∃ v : TestNoise d, v.toFun (1, 0) = 1 := by
  let f : ContDiffBump ((1, 0) : ℝ × Space d) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  refine ⟨⟨f, f.contDiff, f.hasCompactSupport, ?_⟩, f.one_of_mem_closedBall (Metric.mem_closedBall_self f.rIn_pos.le)⟩
  rw [f.tsupport_eq]
  intro p hp
  have h1 : dist p.1 1 ≤ 1 / 2 := (le_max_left _ _).trans (Metric.mem_closedBall.1 hp)
  rw [Real.dist_eq] at h1
  exact ⟨by have := (abs_le.1 h1).1; show (0 : ℝ) < p.1; linarith, mem_univ _⟩

/-- `Tv(x) = ⟨v, k_{0,t,x}⟩` as soon as `v` vanishes on `{u < 2^{-t}}`: so `H_t` computed from `W + v` is `H_t + Tv`. -/
theorem TestNoise.T_eq_inner (v : TestNoise d) (K : NoiseKernel d) {t : ℝ}
    (h : ∀ p : ℝ × Space d, p.1 ≤ (2 : ℝ) ^ (-t) → v.toFun p = 0) (x : Space d) : v.T K x = ⟪v.toL2, bandKer K 0 t x⟫ := by
  have h0 : (0 : ℝ) < (2 : ℝ) ^ (-t) := Real.rpow_pos_of_pos (by norm_num) _
  rw [TestNoise.T, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [HigherDimLFPP.coeFn_bandVec K.2 h0 ((2 : ℝ) ^ (-(0 : ℝ))) x,
    (v.smooth.continuous.memLp_of_hasCompactSupport v.compact (p := 2)).coeFn_toLp] with p h1 h2
  rw [bandKer, h1, TestNoise.toL2, h2]
  simp only [HigherDimLFPP.bandKernel, neg_zero, Real.rpow_zero, RCLike.inner_apply, conj_trivial]
  by_cases hp : p.1 ≤ (2 : ℝ) ^ (-t)
  · rw [h p hp, mul_zero, mul_zero]
  · congr 1
    by_cases hp1 : p.1 < 1
    · rw [indicator_of_mem (show p.1 ∈ Ioo (0 : ℝ) 1 from ⟨h0.trans (not_le.1 hp), hp1⟩),
        indicator_of_mem (show p.1 ∈ Ioo ((2 : ℝ) ^ (-t)) 1 from ⟨not_le.1 hp, hp1⟩)]
    · rw [indicator_of_notMem (fun h' => hp1 h'.2), indicator_of_notMem (fun h' => hp1 h'.2)]

/-- Such a `t` exists for every test function. -/
theorem TestNoise.exists_scale (v : TestNoise d) : ∃ t : ℝ, ∀ p : ℝ × Space d, p.1 ≤ (2 : ℝ) ^ (-t) → v.toFun p = 0 := by
  have hc : IsCompact (Prod.fst '' tsupport v.toFun) := v.compact.isCompact.image continuous_fst
  obtain ⟨ε, hε, h⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Prod.fst '' tsupport v.toFun, ε < u := by
    rcases (Prod.fst '' tsupport v.toFun).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    · obtain ⟨u, hu, hmin⟩ := hc.exists_isLeast hne
      have hu0 : 0 < u := by obtain ⟨p, hp, rfl⟩ := hu; exact (v.support hp).1
      exact ⟨u / 2, by linarith, fun w hw => by linarith [hmin hw]⟩
  refine ⟨-Real.logb 2 ε, fun p hp => ?_⟩
  rw [neg_neg, Real.rpow_logb (by norm_num) (by norm_num) hε] at hp
  by_contra hne
  exact absurd (h p.1 ⟨p, subset_tsupport _ hne, rfl⟩) (not_lt.2 hp)

/-- `Tv` is continuous, so `e^{ξTv} · D` in (S2) and in Theorem 10.1(c) is the metric of Definition 1.6 for locally regular `D`. -/
theorem TestNoise.continuous_T (v : TestNoise d) (K : NoiseKernel d) : Continuous (v.T K) := by
  obtain ⟨t, ht⟩ := v.exists_scale
  have h : v.T K = fun x => ⟪v.toL2, bandKer K 0 t x⟫ := funext fun x => v.T_eq_inner K ht x
  rw [h]
  exact (innerSL ℝ v.toL2).continuous.comp
    (HigherDimLFPP.Upper.continuous_bandVec K.2 (Real.rpow_pos_of_pos (by norm_num) _) _)

/-! ### The optimal constant -/

theorem LeMul.mono {a b : ℝ} (h : a ≤ b) {p : Triple d} (hp : LeMul a p) : LeMul b p := fun x y =>
  (hp x y).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal h) le_rfl)

/-- If `0 < C_*(ω) < ∞`, then `E ≤ C_*(ω) D` almost surely. -/
theorem ScaleData.ae_le_Cstar {O : Type*} (A : ScaleData d O) (ω : O) (h0 : A.Cstar ω ≠ 0) (h1 : A.Cstar ω ≠ ∞) :
    ∀ᵐ p ∂A.law ω, LeMul (A.Cstar ω).toReal p := by
  have h2 : ∀ n : ℕ, ∃ c : ℚ, 0 < c ∧ (∀ᵐ p ∂A.law ω, LeMul c p) ∧ ENNReal.ofReal c < A.Cstar ω + ((n : ℝ≥0∞) + 1)⁻¹ := fun n => by
    have h3 : A.Cstar ω < A.Cstar ω + ((n : ℝ≥0∞) + 1)⁻¹ := ENNReal.lt_add_right h1 (ENNReal.inv_ne_zero.2 (by finiteness))
    conv_lhs at h3 => rw [Cstar]
    simp only [iInf_lt_iff] at h3
    obtain ⟨c, hc, hp, hlt⟩ := h3
    exact ⟨c, hc, hp, hlt⟩
  choose c hc hae hlt using h2
  filter_upwards [ae_all_iff.2 hae] with p hp x y
  rw [ENNReal.ofReal_toReal h1]
  have h4 : Tendsto (fun n : ℕ => A.Cstar ω + ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 (A.Cstar ω + 0)) := by
    refine tendsto_const_nhds.add ?_
    have h5 := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    refine h5.congr fun n => ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
  rw [add_zero] at h4
  have h6 := ENNReal.Tendsto.mul_const (b := p.2.1 (x, y)) h4 (Or.inl h0)
  exact ge_of_tendsto' h6 fun n => (hp n x y).trans (mul_le_mul' (hlt n).le le_rfl)

/-- If `c < C_*(ω)`, then `E ≤ c D` fails with positive probability. -/
theorem ScaleData.not_ae_of_lt_Cstar {O : Type*} (A : ScaleData d O) (ω : O) {c : ℝ} (h : ENNReal.ofReal c < A.Cstar ω) :
    ¬ ∀ᵐ p ∂A.law ω, LeMul c p := fun hc => by
  obtain ⟨r, hr0, hcr, hr⟩ := ENNReal.lt_iff_exists_rat_btwn.1 h
  have hr1 : (0 : ℝ) < r := by
    by_contra hn
    rw [Real.toNNReal_of_nonpos (not_lt.1 hn)] at hcr
    exact absurd hcr (by simp)
  have hle : c ≤ r := by
    by_contra hn
    exact absurd hcr (not_lt.2 (ENNReal.ofReal_le_ofReal (not_le.1 hn).le))
  refine absurd hr (not_lt.2 ?_)
  exact iInf_le_of_le r (iInf_le_of_le (by exact_mod_cast hr1) (iInf_le_of_le (hc.mono fun p hp => hp.mono hle) le_rfl))

/-! ### The infimum over polycubes, and `𝒦(D)` -/

theorem convex_cbox (z : Space d) (r : ℝ) : Convex ℝ (cbox z r) := by
  intro x hx y hy a b ha hb hab i
  have h1 := abs_le.1 (hx i); have h2 := abs_le.1 (hy i)
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  obtain rfl : b = 1 - a := by linarith
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

/-- The cube `C_{2^m}(0)` is a polycube. -/
def bigPoly (d m : ℕ) : Polycube d :=
  ⟨⟨cbox 0 ((2 : ℝ) ^ m), HigherDimLFPP.DGZ.isClosed_cbox _ _⟩,
    ⟨Finset.univ.image fun s : Fin d → Bool => (-(m : ℤ), fun i => if s i then 0 else -1), by
      ext x
      simp only [cubeUnion, Closeds.coe_mk, Finset.mem_image, Finset.mem_univ, true_and, iUnion_exists, iUnion_iUnion_eq',
        mem_iUnion, gridCube, mem_ofPred_eq, Int.cast_neg, Int.cast_natCast, neg_neg, Real.rpow_natCast]
      have h2 : (0 : ℝ) < 2 ^ m := by positivity
      have hx : x ∈ cbox (0 : Space d) ((2 : ℝ) ^ m) ↔ ∀ i, |x i| ≤ 2 ^ m := by simp [cbox]
      rw [hx]
      constructor
      · intro h
        refine ⟨fun i => decide (0 ≤ x i), fun i => ?_⟩
        have h1 := abs_le.1 (h i)
        by_cases h0 : 0 ≤ x i
        · simp only [h0, decide_true, ite_true, Int.cast_zero, mul_zero, zero_add, mul_one]; exact ⟨trivial, h1.2⟩
        · simp only [h0, decide_false, Bool.false_eq_true, ite_false, Int.cast_neg, Int.cast_one]
          constructor <;> linarith
      · rintro ⟨s, h⟩ i
        have h1 := h i
        cases hsi : s i <;> rw [hsi] at h1 <;> simp at h1 <;> exact abs_le.2 ⟨by linarith, by linarith⟩⟩, by
    refine ⟨⟨0, interior_maximal (HigherDimLFPP.DGZ.obox_subset_cbox _ _) (HigherDimLFPP.DGZ.isOpen_obox _ _) fun i => ?_⟩,
      (convex_cbox _ _).interior.isPreconnected⟩
    simp⟩

/-- For a locally regular metric `D = inf_F D(·,·;F)`. So `famMet` is not the default metric for such families, and the family determines `D`. -/
theorem famInf_fam {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) (p : Space d × Space d) : famInf D.fam p = D p := by
  obtain ⟨x, y⟩ := p
  apply le_antisymm
  · rw [← hD.isLength x y]
    refine le_iInf fun γ => ?_
    have hc : IsCompact (D.val '' range γ.1) := (isCompact_range γ.1.continuous).image hD.continuous_val
    obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall 0
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt R (one_lt_two (α := ℝ))
    have hsub : D.val '' range γ.1 ⊆ (bigPoly d m : Set (Space d)) := fun z hz i => by
      have h1 := PiLp.norm_apply_le (z - 0) i
      have h2 : ‖z - 0‖ ≤ R := by simpa using hR hz
      simpa only [Real.norm_eq_abs, PiLp.sub_apply] using h1.trans (h2.trans hm.le)
    have hx : x ∈ (bigPoly d m).1 := hsub ⟨_, ⟨0, rfl⟩, by simp⟩
    have hy : y ∈ (bigPoly d m).1 := hsub ⟨_, ⟨1, rfl⟩, by simp⟩
    refine (iInf_le_of_le (bigPoly d m) (iInf_le_of_le hx (iInf_le _ hy))).trans ?_
    rw [hD.fam_apply]
    exact internalEDist_le_pathLength γ.1 fun t => ⟨D.val (γ.1 t), hsub ⟨_, ⟨t, rfl⟩, rfl⟩, rfl⟩
  · refine le_iInf fun F => le_iInf fun h1 => le_iInf fun h2 => ?_
    rw [hD.fam_apply]
    exact le_intDist D F x y

theorem famMet_fam {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) : famMet D.fam = D := by
  have h : famInf D.fam = D.dist := funext fun p => famInf_fam hD p
  refine ExtMetric.ext fun p => ?_
  rw [famMet_apply (h ▸ D.isExtMetric), famInf_fam hD]

/-- `𝒦(D)` contains the family of the internal metrics of `D`, so it is not empty (remark after (12.6)). -/
theorem fam_mem_sandwichSet {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) : D.fam ∈ sandwichSet D :=
  ⟨fun F p => (hD.fam_apply F p).ge, fun F F₀ h p => by
    rw [hD.fam_apply]; exact intDist_anti D (h.trans interior_subset) _ _⟩

/-- (10.2) implies (12.6), as in the proof of Theorem 12.10. -/
theorem IsOuterLimit.mem_sandwichSet {D : ExtMetric (Space d)} {M : FamLSC d} (h : IsOuterLimit D M)
    (hM : ∀ (F F' : Polycube d) (hF : F.Inside F') (p : F.1 × F.1),
      M F' (⟨p.1, interior_subset (hF p.1.2)⟩, ⟨p.2, interior_subset (hF p.2.2)⟩) ≤ M F p) : M ∈ sandwichSet D :=
  ⟨fun F p => by rw [h F p]; exact iSup₂_le fun F' hF => hM F F' hF p, fun F F₀ hF p => by
    rw [h F₀ p]; exact le_iSup₂_of_le F hF le_rfl⟩

/-- The Euclidean metric has the contact property. -/
theorem hasContactProperty_euclid (ξ : ℝ) : HasContactProperty (pathMet (d := d) ξ 0) := by
  intro V _ ε hε A
  have hs : (0 : ℝ) < 2 * Real.sqrt d + 2 := by positivity
  refine ⟨ε / (2 * Real.sqrt d + 2), ⟨div_pos hε.1 hs, ?_⟩, ?_⟩
  · rw [div_lt_iff₀ hs]; nlinarith [hε.1, Real.sqrt_nonneg d]
  have hle : ε / (2 * Real.sqrt d + 2) ≤ ε := div_le_self hε.1.le (by linarith [Real.sqrt_nonneg d])
  rintro x _ P P' a b a' b' _ _ _ _ ⟨p, hp, hpx⟩ ⟨p', hp', hpx'⟩ _ _
  refine ⟨p, ⟨hp, cbox_mono x hle hpx⟩, p', ⟨hp', cbox_mono x hle hpx'⟩, ?_⟩
  rw [pathMet_zero]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : ‖p' - p‖ ≤ Real.sqrt d * (2 * (ε / (2 * Real.sqrt d + 2))) := by
    have h0 : 0 ≤ ε / (2 * Real.sqrt d + 2) := (div_pos hε.1 hs).le
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    refine (Finset.sum_le_card_nsmul _ _ ((2 * (ε / (2 * Real.sqrt d + 2))) ^ 2) fun i _ => ?_).trans_eq (by simp)
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    have h3 := abs_sub_le (p' i) (x i) (p i)
    rw [abs_sub_comm (x i) (p i)] at h3
    calc ‖(p' - p) i‖ = |p' i - p i| := rfl
      _ ≤ _ := by linarith [hpx i, hpx' i]
  refine h1.trans ?_
  rw [← mul_assoc, mul_div_assoc', div_le_iff₀ hs]
  nlinarith [hε.1, Real.sqrt_nonneg d]

end NonposCharge
