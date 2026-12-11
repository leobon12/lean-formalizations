import ConformalDimension.Field.Residual
import ConformalDimension.Radial.Cocycles

/-!
# The law `μ_G`, the pathwise environment, and translated noise (blueprint B §B4.3, ruling C11, blueprint C §C.1.2 B-i)

* `residualLaw d = μ_G`: the law of the residual `G` (computed on a fixed white noise; `map_residual`: it is the law
  of `residual P W` for **every** white noise), invariant under the dilations `g ↦ g(e^s ·)`
  (`isDilationInvariant_residualLaw`, Lemma B4.3(c); PB12's `Radial.IsDilationInvariant`).
* `envMap P W a : Ω × 𝕋 → envSpace d`, `(ω, ϑ) ↦ (B(ω) + a·, G(ω), ϑ)`: measurable, with law
  `P₀ = envLaw₀ d a μ_G` under `P ⊗ Haar` (`map_envMap`), taking values in `Ω_good` (`envMap_mem_goodSet`).
* `envField a ω = P(w − a·) + g` on the environment space (`P` evaluated on `Ω_good`, `0` elsewhere):
  `envField a (envMap P W a q) = h^{(3.1)}(q.1)` for **every** `q` (`envField_envMap`), and `envField a` is a whole-space
  LGF under `P₀` (`isWholeSpaceLGF_envField`, Lemma B4.3(e)).
* Translated noise `W^x(f) = W(f(·, · − x))` (`wnTranslate`) is a white noise (`isWhiteNoise_wnTranslate`), so
  `Env(W^x)` has law `P₀` and `envField a (Env(W^x)) = h^{(3.1)}(W^x)` (`map_envMap_wnTranslate`,
  `envField_envMap_wnTranslate`; blueprint C §C.7.3.2).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace
open HigherDimLFPP (Rd WN IsWhiteNoise)
open HigherDimLQGMetric (DistRd TestRd TestRd0 addConst)
open ConformalDimension.Radial (envSpace envLaw₀ circleLaw driftAdd goodSet distDilate wienerDriftLaw)

namespace ConformalDimension.Field

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-! ## Laws on `𝒟'(ℝ^d)` -/

/-- The evaluation map `g ↦ (φ ↦ ⟨g, φ⟩)`. -/
def distEval (g : DistRd d) : TestRd d → ℝ := fun φ => g φ

theorem measurable_distEval : Measurable (distEval (d := d)) :=
  measurable_pi_iff.2 fun φ => HigherDimLQGMetric.measurable_distOn_apply φ

/-- A measure on `𝒟'(ℝ^d)` is determined by the law of its evaluations (the σ-algebra is the cylinder one). -/
theorem ext_distRd {μ ν : Measure (DistRd d)} (h : μ.map distEval = ν.map distEval) : μ = ν := by
  ext S hS
  obtain ⟨T, hT, rfl⟩ := hS
  show μ (distEval ⁻¹' T) = ν (distEval ⁻¹' T)
  rw [← Measure.map_apply measurable_distEval hT, h, Measure.map_apply measurable_distEval hT]

/-- A fixed white noise on `(ℕ → ℝ, stdP)` (HigherDimLFPP's `exists_isWhiteNoise`). -/
def stdWN (d : ℕ) : WN d → (ℕ → ℝ) → ℝ := (HigherDimLFPP.exists_isWhiteNoise d).choose

theorem isWhiteNoise_stdWN : IsWhiteNoise LQGDimension.ExistAsm.stdP (stdWN d) :=
  (HigherDimLFPP.exists_isWhiteNoise d).choose_spec

/-- **`μ_G`, the law of the residual field** (blueprint B1.1, B4.3). -/
def residualLaw (d : ℕ) [NeZero d] : Measure (DistRd d) :=
  LQGDimension.ExistAsm.stdP.map (residual LQGDimension.ExistAsm.stdP (stdWN d))

/-- **The law of `G` does not depend on the white noise**: `P.map (residual P W) = μ_G`. -/
theorem map_residual [NeZero d] (hW : IsWhiteNoise P W) : P.map (residual P W) = residualLaw d := by
  refine ext_distRd ?_
  rw [residualLaw, Measure.map_map measurable_distEval (measurable_residual hW),
    Measure.map_map measurable_distEval (measurable_residual isWhiteNoise_stdWN)]
  exact hW.map_eq_of_ae_eq isWhiteNoise_stdWN (fun φ : TestRd d => resVec one_le_of_neZero φ)
    (X := fun φ ω => residual P W ω φ)
    (X' := fun φ ω => residual LQGDimension.ExistAsm.stdP (stdWN d) ω φ)
    (fun φ => HigherDimLQGMetric.measurable_distOn_iff.1 (measurable_residual hW) φ)
    (fun φ => HigherDimLQGMetric.measurable_distOn_iff.1 (measurable_residual isWhiteNoise_stdWN) φ)
    (residual_ae hW) (residual_ae isWhiteNoise_stdWN)

instance [NeZero d] : IsProbabilityMeasure (residualLaw d) := by
  have := (isWhiteNoise_stdWN (d := d)).isProbabilityMeasure
  exact (Measure.isProbabilityMeasure_map_iff (measurable_residual isWhiteNoise_stdWN).aemeasurable).2 inferInstance

/-- **Dilation invariance of `μ_G`** (Lemma B4.3(c)): `law(G(e^s ·)) = law(G)` for every `s`. -/
theorem isDilationInvariant_residualLaw [NeZero d] :
    Radial.IsDilationInvariant (residualLaw d) := by
  intro s
  have hW := isWhiteNoise_stdWN (d := d)
  have hd := one_le_of_neZero (d := d)
  have hG := measurable_residual hW
  set c : ℝ := Real.exp (-(d * s)) with hc
  have hc' : (Real.exp s ^ d)⁻¹ = c := by rw [hc, ← Real.exp_nat_mul, Real.exp_neg]
  set F : TestRd d → WN d := fun φ => c • resVec hd (dilTest s φ) with hF
  have hX : ∀ φ : TestRd d, (fun ω => distDilate s (residual LQGDimension.ExistAsm.stdP (stdWN d) ω) φ)
      =ᵐ[LQGDimension.ExistAsm.stdP] stdWN d (F φ) := fun φ => by
    filter_upwards [residual_ae hW (dilTest s φ), hW.smul_ae c (resVec hd (dilTest s φ))] with ω h1 h2
    show (Real.exp s ^ d)⁻¹ * residual LQGDimension.ExistAsm.stdP (stdWN d) ω (dilTest s φ) =
      stdWN d (c • resVec hd (dilTest s φ)) ω
    rw [h2, h1, hc']
  have hXm : ∀ φ : TestRd d,
      Measurable fun ω => distDilate s (residual LQGDimension.ExistAsm.stdP (stdWN d) ω) φ := fun φ =>
    (HigherDimLQGMetric.measurable_distOn_apply φ).comp ((Radial.measurable_distDilate s).comp hG)
  have hgram : ∀ φ ψ : TestRd d, ⟪F φ, F ψ⟫ = ⟪resVec hd φ, resVec hd ψ⟫ := fun φ ψ => by
    simp only [hF]
    rw [inner_smul_left, inner_smul_right, inner_resVec_dilTest hd, conj_trivial, hc, ← mul_assoc,
      ← mul_assoc, ← Real.exp_add, ← Real.exp_add,
      show -(↑d * s) + -(↑d * s) + 2 * ↑d * s = (0 : ℝ) by ring, Real.exp_zero, one_mul]
  refine ext_distRd ?_
  rw [residualLaw, Measure.map_map (Radial.measurable_distDilate s) hG,
    Measure.map_map measurable_distEval ((Radial.measurable_distDilate s).comp hG),
    Measure.map_map measurable_distEval hG]
  have h1 := hW.map_eq_of_ae_eq hW F
    (X := fun φ ω => distDilate s (residual LQGDimension.ExistAsm.stdP (stdWN d) ω) φ)
    (X' := fun φ ω => stdWN d (F φ) ω) hXm (fun φ => hW.measurable _) hX
    (fun φ => ae_of_all _ fun _ => rfl)
  have h2 := HigherDimLQGMetric.wnMap_eq_of_inner_eq hW hW F (fun φ => resVec hd φ) hgram
  have h3 := hW.map_eq_of_ae_eq hW (fun φ : TestRd d => resVec hd φ)
    (X := fun φ ω => stdWN d (resVec hd φ) ω)
    (X' := fun φ ω => residual LQGDimension.ExistAsm.stdP (stdWN d) ω φ) (fun φ => hW.measurable _)
    (fun φ => HigherDimLQGMetric.measurable_distOn_iff.1 hG φ) (fun φ => ae_of_all _ fun _ => rfl)
    (residual_ae hW)
  exact (h1.trans h2).trans h3

/-! ## Laws of LGFs under maps -/

theorem IsWholeSpaceLGF.of_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {f : α → β} (hf : Measurable f) {h : β → DistRd d} (hh : Measurable h)
    (H : HigherDimLQGMetric.IsWholeSpaceLGF (fun x => h (f x)) μ) :
    HigherDimLQGMetric.IsWholeSpaceLGF h (μ.map f) where
  measurable := hh
  gaussian := by
    refine ⟨fun I => ?_⟩
    have hX : Measurable fun k : β => I.restrict fun φ : TestRd0 d => h k φ.1 :=
      measurable_pi_iff.2 fun i => (HigherDimLQGMetric.measurable_distOn_apply _).comp hh
    refine ⟨hX.aemeasurable, ?_⟩
    rw [Measure.map_map hX hf]
    exact (H.gaussian.hasGaussianLaw I).isGaussian_map
  centered := fun φ => by
    have hX : Measurable fun k : β => h k φ.1 := (HigherDimLQGMetric.measurable_distOn_apply φ.1).comp hh
    rw [integral_map hf.aemeasurable hX.aestronglyMeasurable]
    exact H.centered φ
  covariance_eq := fun φ ψ => by
    have hX : Measurable fun k : β => h k φ.1 := (HigherDimLQGMetric.measurable_distOn_apply φ.1).comp hh
    have hY : Measurable fun k : β => h k ψ.1 := (HigherDimLQGMetric.measurable_distOn_apply ψ.1).comp hh
    rw [covariance_map hX.aestronglyMeasurable hY.aestronglyMeasurable hf.aemeasurable]
    exact H.covariance_eq φ ψ

theorem IsWholeSpaceLGF.comp_of_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {f : α → β} (hf : Measurable f) {h : β → DistRd d}
    (H : HigherDimLQGMetric.IsWholeSpaceLGF h (μ.map f)) :
    HigherDimLQGMetric.IsWholeSpaceLGF (fun x => h (f x)) μ where
  measurable := H.measurable.comp hf
  gaussian := by
    refine ⟨fun I => ?_⟩
    have hX : Measurable fun k : β => I.restrict fun φ : TestRd0 d => h k φ.1 :=
      measurable_pi_iff.2 fun i => (HigherDimLQGMetric.measurable_distOn_apply _).comp H.measurable
    refine ⟨(hX.comp hf).aemeasurable, ?_⟩
    have := (H.gaussian.hasGaussianLaw I).isGaussian_map
    rw [Measure.map_map hX hf] at this
    exact this
  centered := fun φ => by
    have hX : Measurable fun k : β => h k φ.1 :=
      (HigherDimLQGMetric.measurable_distOn_apply φ.1).comp H.measurable
    have := H.centered φ
    rwa [integral_map hf.aemeasurable hX.aestronglyMeasurable] at this
  covariance_eq := fun φ ψ => by
    have hX : Measurable fun k : β => h k φ.1 :=
      (HigherDimLQGMetric.measurable_distOn_apply φ.1).comp H.measurable
    have hY : Measurable fun k : β => h k ψ.1 :=
      (HigherDimLQGMetric.measurable_distOn_apply ψ.1).comp H.measurable
    have := H.covariance_eq φ ψ
    rwa [covariance_map hX.aestronglyMeasurable hY.aestronglyMeasurable hf.aemeasurable] at this

/-! ## The pathwise environment -/

/-- **The pathwise environment** (ruling C11): `Env(ω, ϑ) = (B(ω) + a·, G(ω), ϑ)`. -/
def envMap [NeZero d] (P : Measure Ω) (W : WN d → Ω → ℝ) (a : ℝ) (q : Ω × UnitAddCircle) :
    envSpace d :=
  (driftAdd a (radialBM P W q.1), residual P W q.1, q.2)

theorem measurable_envMap [NeZero d] (hW : IsWhiteNoise P W) (a : ℝ) : Measurable (envMap P W a) :=
  (((Radial.measurable_driftAdd a).comp (measurable_radialBM hW)).comp measurable_fst).prodMk
    (((measurable_residual hW).comp measurable_fst).prodMk measurable_snd)

/-- **`law(Env) = P₀`** with `μ_G = residualLaw d`: `(P ⊗ Haar).map Env = μ_W ⊗ μ_G ⊗ Haar`. -/
theorem map_envMap [NeZero d] (hW : IsWhiteNoise P W) (a : ℝ) :
    (P.prod circleLaw).map (envMap P W a) = envLaw₀ d a (residualLaw d) := by
  have := hW.isProbabilityMeasure
  set BA : Ω → C(ℝ, ℝ) := fun ω => driftAdd a (radialBM P W ω) with hBA
  have hBAm : Measurable BA := (Radial.measurable_driftAdd a).comp (measurable_radialBM hW)
  have hG := measurable_residual (d := d) hW
  have hind : IndepFun BA (residual P W) P :=
    (indepFun_radialBM_residual hW).comp (Radial.measurable_driftAdd a) measurable_id
  have hBAlaw : P.map BA = wienerDriftLaw a := by
    rw [wienerDriftLaw, ← map_radialBM hW,
      Measure.map_map (Radial.measurable_driftAdd a) (measurable_radialBM hW)]
    rfl
  have hpair : P.map (fun ω => (BA ω, residual P W ω)) = (wienerDriftLaw a).prod (residualLaw d) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hBAm.aemeasurable hG.aemeasurable).1 hind,
      map_residual hW, hBAlaw]
  have h2 : (P.prod circleLaw).map (Prod.map (fun ω => (BA ω, residual P W ω)) id) =
      (P.map (fun ω => (BA ω, residual P W ω))).prod circleLaw := by
    rw [← Measure.map_prod_map _ _ (hBAm.prodMk hG) measurable_id, Measure.map_id]
  have e : envMap P W a =
      MeasurableEquiv.prodAssoc ∘ Prod.map (fun ω => (BA ω, residual P W ω)) id := by
    funext q; rfl
  rw [e, ← Measure.map_map MeasurableEquiv.prodAssoc.measurable
    ((hBAm.prodMk hG).prodMap measurable_id), h2, hpair, Measure.prodAssoc_prod]
  rfl

/-- `Env` takes values in `Ω_good` (for every `(ω, ϑ)`). -/
theorem envMap_mem_goodSet [NeZero d] (P : Measure Ω) (W : WN d → Ω → ℝ) (a : ℝ) (q : Ω × UnitAddCircle) :
    envMap P W a q ∈ goodSet d a := by
  refine ⟨by simp [envMap, radialBM_zero], ?_⟩
  show GMCTilings.Cone.IsSublinear (driftAdd (-a) (driftAdd a (radialBM P W q.1)))
  rw [Radial.driftAdd_neg_driftAdd]
  exact (GMCTilings.Cone.isSublinear_iff_tendsto _).2
    (GMCTilings.Sublinear.tendsto_cocompact (radialBM_sublinear P W q.1))

/-- On `Ω_good`, `w − a·` has linear growth. -/
theorem linGrowth_of_mem_goodSet {a : ℝ} {ω : envSpace d} (hω : ω ∈ goodSet d a) :
    LinGrowth (driftAdd (-a) ω.1) := by
  obtain ⟨C, hC⟩ := hω.2 1 one_pos
  refine ⟨max C 1, fun t => ?_⟩
  have h := hC t
  have hC0 : 0 ≤ max C 1 := le_trans zero_le_one (le_max_right _ _)
  nlinarith [le_max_left C 1, le_max_right C 1, abs_nonneg t]

/-- On `Ω_good`, `w` itself has linear growth. -/
theorem linGrowth_fst_of_mem_goodSet {a : ℝ} {ω : envSpace d} (hω : ω ∈ goodSet d a) :
    LinGrowth ω.1 := by
  obtain ⟨A, hA0, hA⟩ := (linGrowth_of_mem_goodSet hω).exists_nonneg
  refine ⟨A + |a|, fun t => ?_⟩
  have h := hA t
  simp only [Radial.driftAdd_apply] at h
  have h2 : |ω.1 t| ≤ |ω.1 t + -a * t| + |a| * |t| := by
    calc |ω.1 t| = |(ω.1 t + -a * t) + a * t| := by ring_nf
      _ ≤ |ω.1 t + -a * t| + |a * t| := abs_add_le _ _
      _ = |ω.1 t + -a * t| + |a| * |t| := by rw [abs_mul]
  nlinarith [abs_nonneg a, abs_nonneg t, mul_nonneg (abs_nonneg a) (abs_nonneg t)]

theorem measurable_path_uncurry :
    Measurable fun p : envSpace d × ℝ => p.1.1 p.2 := by
  have h1 : ∀ t : ℝ, Measurable fun ω : envSpace d => ω.1 t := fun t =>
    (continuous_eval_const t).measurable.comp measurable_fst
  have h2 : ∀ ω : envSpace d, Continuous fun t : ℝ => ω.1 t := fun ω => ω.1.continuous
  have h3 : Measurable (Function.uncurry fun (t : ℝ) (ω : envSpace d) => ω.1 t) :=
    measurable_uncurry_of_continuous_of_measurable h2 h1
  have h := h3.comp (measurable_swap (α := envSpace d) (β := ℝ))
  have e : ((Function.uncurry fun (t : ℝ) (ω : envSpace d) => ω.1 t) ∘ Prod.swap) =
      fun p : envSpace d × ℝ => p.1.1 p.2 := by
    funext ⟨ω, t⟩
    rfl
  rwa [e] at h

/-- The radial part on the environment space: `P(w − a·)` on `Ω_good`, `0` elsewhere. -/
def envRadial (a : ℝ) (ω : envSpace d) : DistRd d :=
  (goodSet d a).indicator (fun ω => projPDist (driftAdd (-a) ω.1)) ω

/-- **The field `h = P(w − a·) + g`** on the environment space (Lemma B4.3(e)). -/
def envField (a : ℝ) (ω : envSpace d) : DistRd d := envRadial a ω + ω.2.1

theorem envRadial_apply [NeZero d] (a : ℝ) (ω : envSpace d) (φ : TestRd d) :
    envRadial a ω φ = (goodSet d a).indicator
      (fun ω => ∫ t, driftAdd (-a) ω.1 t * psiPhi φ t) ω := by
  by_cases hω : ω ∈ goodSet d a
  · rw [envRadial, indicator_of_mem hω, indicator_of_mem hω,
      projPDist_apply_eq_integral_psi one_le_of_neZero (linGrowth_of_mem_goodSet hω)
        (driftAdd (-a) ω.1).continuous.measurable]
  · rw [envRadial, indicator_of_notMem hω, indicator_of_notMem hω]; rfl

theorem measurable_envRadial [NeZero d] (a : ℝ) : Measurable (envRadial (d := d) a) := by
  refine HigherDimLQGMetric.measurable_distOn_iff.2 fun φ => ?_
  simp_rw [envRadial_apply]
  refine Measurable.indicator ?_ (Radial.measurableSet_goodSet a)
  have hj : Measurable fun p : envSpace d × ℝ => driftAdd (-a) p.1.1 p.2 * psiPhi φ p.2 := by
    simp only [Radial.driftAdd_apply]
    exact (measurable_path_uncurry.add (measurable_const.mul measurable_snd)).mul
      ((continuous_psiPhi φ).measurable.comp measurable_snd)
  exact hj.stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_envField [NeZero d] (a : ℝ) : Measurable (envField (d := d) a) := by
  refine HigherDimLQGMetric.measurable_distOn_iff.2 fun φ => ?_
  have h1 := HigherDimLQGMetric.measurable_distOn_iff.1 (measurable_envRadial (d := d) a) φ
  have h2 : Measurable fun ω : envSpace d => ω.2.1 φ :=
    (HigherDimLQGMetric.measurable_distOn_apply φ).comp (measurable_fst.comp measurable_snd)
  exact h1.add h2

/-- **`h(Env(ω, ϑ)) = h^{(3.1)}(ω)`** for every `(ω, ϑ)`. -/
theorem envField_envMap [NeZero d] (P : Measure Ω) (W : WN d → Ω → ℝ) (a : ℝ) (q : Ω × UnitAddCircle) :
    envField a (envMap P W a q) = field31 P W q.1 := by
  rw [envField, envRadial, indicator_of_mem (envMap_mem_goodSet P W a q), field31_eq]
  show projPDist (driftAdd (-a) (driftAdd a (radialBM P W q.1))) + residual P W q.1 = _
  rw [Radial.driftAdd_neg_driftAdd]
  rfl

/-- **Lemma B4.3(e)**: `h = P(w − a·) + g` is a whole-space LGF under `P₀ = envLaw₀ d a μ_G`. -/
theorem isWholeSpaceLGF_envField [NeZero d] (a : ℝ) :
    HigherDimLQGMetric.IsWholeSpaceLGF (envField (d := d) a) (envLaw₀ d a (residualLaw d)) := by
  have hW := isWhiteNoise_stdWN (d := d)
  have := hW.isProbabilityMeasure
  rw [← map_envMap hW a]
  refine IsWholeSpaceLGF.of_comp (measurable_envMap hW a) (measurable_envField a) ?_
  simp_rw [envField_envMap]
  have hfst : (LQGDimension.ExistAsm.stdP.prod circleLaw).map Prod.fst = LQGDimension.ExistAsm.stdP := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have h : HigherDimLQGMetric.IsWholeSpaceLGF (field31 LQGDimension.ExistAsm.stdP (stdWN d))
      ((LQGDimension.ExistAsm.stdP.prod circleLaw).map Prod.fst) := by
    rw [hfst]; exact isWholeSpaceLGF_field31 hW
  exact IsWholeSpaceLGF.comp_of_map measurable_fst h

/-! ## Translated noise -/

theorem measurePreserving_shift (x : Rd d) :
    MeasurePreserving (fun p : ℝ × Rd d => p + (0, -x)) volume volume :=
  measurePreserving_add_right ((volume : Measure ℝ).prod (volume : Measure (Rd d))) (0, -x)

/-- The translation `f ↦ f(·, · − x)` of `L²(ℝ × ℝ^d)` (a linear isometry). -/
def wnShift (x : Rd d) : WN d →ₗᵢ[ℝ] WN d :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun p : ℝ × Rd d => p + (0, -x)) (measurePreserving_shift x)

theorem coeFn_wnShift (x : Rd d) (f : WN d) :
    (wnShift x f : ℝ × Rd d → ℝ) =ᵐ[volume] fun p => (f : ℝ × Rd d → ℝ) (p.1, p.2 - x) := by
  filter_upwards [Lp.coeFn_compMeasurePreserving f (measurePreserving_shift x)] with p hp
  rw [show (wnShift x f : ℝ × Rd d → ℝ) p = _ from hp, Function.comp_apply]
  congr 1
  ext <;> simp [sub_eq_add_neg]

/-- **The translated noise** `W^x(f) = W(f(·, · − x))`. -/
def wnTranslate (W : WN d → Ω → ℝ) (x : Rd d) : WN d → Ω → ℝ := fun f => W (wnShift x f)

/-- **`W^x` is a white noise.** -/
theorem isWhiteNoise_wnTranslate (hW : IsWhiteNoise P W) (x : Rd d) :
    IsWhiteNoise P (wnTranslate W x) where
  measurable f := hW.measurable _
  hasLaw f c := by
    have h := hW.hasLaw (fun i => wnShift x (f i)) c
    have e : ∑ i, c i • wnShift x (f i) = wnShift x (∑ i, c i • f i) := by
      simp only [map_sum, map_smul]
    rwa [e, LinearIsometry.norm_map] at h

/-- **Translation equivariance of the environment** (blueprint C §C.7.3.2): `Env(W^x)` has the law `P₀`. -/
theorem map_envMap_wnTranslate [NeZero d] (hW : IsWhiteNoise P W) (x : Rd d) (a : ℝ) :
    (P.prod circleLaw).map (envMap P (wnTranslate W x) a) = envLaw₀ d a (residualLaw d) :=
  map_envMap (isWhiteNoise_wnTranslate hW x) a

/-- `h(Env(W^x)) = h^{(3.1)}(W^x)`, for every `(ω, ϑ)`. -/
theorem envField_envMap_wnTranslate [NeZero d] (x : Rd d) (a : ℝ) (q : Ω × UnitAddCircle) :
    envField a (envMap P (wnTranslate W x) a q) = field31 P (wnTranslate W x) q.1 :=
  envField_envMap P (wnTranslate W x) a q

/-- `⟨h^{(3.1)}(W^x), φ⟩ = W^x(k^φ) = W(k^φ(·, · − x))` almost surely. -/
theorem field31_wnTranslate_ae [NeZero d] (hW : IsWhiteNoise P W) (x : Rd d) (φ : TestRd d) :
    (fun ω => field31 P (wnTranslate W x) ω φ) =ᵐ[P] W (wnShift x (kVec φ)) :=
  field31_ae (isWhiteNoise_wnTranslate hW x) φ

end ConformalDimension.Field
