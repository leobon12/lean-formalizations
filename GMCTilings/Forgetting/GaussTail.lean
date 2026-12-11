import GMCTilings.Forgetting.Tail
import LQGMetric.Field.CircleAvgIndep

/-!
# A zero-one law for decreasing Gaussian tails

`X : E → Ω → ℝ` is a centered Gaussian process, linear in the index. For subspaces `I n ⊆ E`, suppose that each `X ψ` has vanishing covariance with the unit
sphere of `span X(I n)` as `n → ∞`. Then the tail `⋂ σ(X φ : φ ∈ I n)` is trivial, inside `σ(X)`.

Proof: in `L²`, `X ψ = ξ + (X ψ - ξ)`, with `ξ` the projection on the closure of `X(I n)`, so `‖ξ‖₂` is small, and `X ψ - ξ` is independent of `σ(X φ : φ ∈ I n)`. So the
characteristic function of `X ψ` on a tail event `C` factors, for each `ψ`, and `C` is independent of `σ(X)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped ENNReal InnerProductSpace
open QuantumZipper.GermZeroOne (IsTrivialSigma)

namespace GMCTilings.Forgetting

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [AddCommGroup E] [Module ℝ E] {X : E → Ω → ℝ}

/-- The hypotheses on the process. -/
structure IsLinGauss (X : E → Ω → ℝ) (P : Measure Ω) : Prop where
  gaussian : IsGaussianProcess X P
  measurable : ∀ φ, Measurable (X φ)
  centered : ∀ φ, ∫ ω, X φ ω ∂P = 0
  add : ∀ φ ψ ω, X (φ + ψ) ω = X φ ω + X ψ ω
  smul : ∀ (c : ℝ) φ ω, X (c • φ) ω = c * X φ ω

omit [IsProbabilityMeasure P] in
lemma IsLinGauss.memLp [IsFiniteMeasure P] (hX : IsLinGauss X P) (φ : E) : MemLp (X φ) 2 P := (hX.gaussian.hasGaussianLaw_eval φ).memLp_two

/-- The process in `L²`. -/
noncomputable def toL2 (hX : IsLinGauss X P) : E →ₗ[ℝ] Lp ℝ 2 P where
  toFun φ := (hX.memLp φ).toLp (X φ)
  map_add' φ ψ := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (hX.memLp (φ + ψ)), Lp.coeFn_add ((hX.memLp φ).toLp (X φ)) ((hX.memLp ψ).toLp (X ψ)),
      MemLp.coeFn_toLp (hX.memLp φ), MemLp.coeFn_toLp (hX.memLp ψ)] with ω h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4, hX.add]
  map_smul' c φ := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (hX.memLp (c • φ)), Lp.coeFn_smul c ((hX.memLp φ).toLp (X φ)),
      MemLp.coeFn_toLp (hX.memLp φ)] with ω h1 h2 h3
    rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, hX.smul, smul_eq_mul]

lemma toL2_coe (hX : IsLinGauss X P) (φ : E) : toL2 hX φ =ᵐ[P] X φ := (hX.memLp φ).coeFn_toLp

omit [IsProbabilityMeasure P] in
lemma cov_congr {A A' B B' : Ω → ℝ} (h : A =ᵐ[P] A') (h' : B =ᵐ[P] B') : cov[A, B; P] = cov[A', B'; P] := by
  unfold covariance
  rw [integral_congr_ae h, integral_congr_ae h']
  refine integral_congr_ae ?_
  filter_upwards [h, h'] with ω h1 h2
  rw [h1, h2]

/-- For a centered first factor, the covariance is the inner product. -/
lemma cov_eq_inner (F G : Lp ℝ 2 P) (hF : ∫ ω, F ω ∂P = 0) : cov[F, G; P] = ⟪F, G⟫_ℝ := by
  rw [covariance_eq_sub (Lp.memLp F) (Lp.memLp G), hF, zero_mul, sub_zero, L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp [mul_comm]

lemma inner_toL2 (hX : IsLinGauss X P) (φ ψ : E) : ⟪toL2 hX φ, toL2 hX ψ⟫_ℝ = cov[X φ, X ψ; P] := by
  rw [← cov_congr (toL2_coe hX φ) (toL2_coe hX ψ)]
  refine (cov_eq_inner _ _ ?_).symm
  rw [integral_congr_ae (toL2_coe hX φ), hX.centered]

lemma norm_toL2 (hX : IsLinGauss X P) (φ : E) : ‖toL2 hX φ‖ = Real.sqrt Var[X φ; P] := by
  rw [← covariance_self (hX.gaussian.hasGaussianLaw_eval φ).aemeasurable, ← inner_toL2, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]

/-- The closure of `X(I)` in `L²`. -/
noncomputable def clK (hX : IsLinGauss X P) (I : Submodule ℝ E) : Submodule ℝ (Lp ℝ 2 P) := (I.map (toL2 hX)).topologicalClosure

/-- The hypothesis passes to the closure. -/
lemma abs_inner_le_of_mem_clK (hX : IsLinGauss X P) {I : Submodule ℝ E} {v : Lp ℝ 2 P} {ε : ℝ}
    (h : ∀ φ ∈ I, |⟪v, toL2 hX φ⟫_ℝ| ≤ ε * ‖toL2 hX φ‖) {u : Lp ℝ 2 P} (hu : u ∈ clK hX I) : |⟪v, u⟫_ℝ| ≤ ε * ‖u‖ := by
  have hcl : IsClosed {u : Lp ℝ 2 P | |⟪v, u⟫_ℝ| ≤ ε * ‖u‖} :=
    isClosed_le (continuous_abs.comp (continuous_const.inner continuous_id)) (continuous_const.mul continuous_norm)
  have hsub : ((I.map (toL2 hX) : Submodule ℝ (Lp ℝ 2 P)) : Set (Lp ℝ 2 P)) ⊆ {u : Lp ℝ 2 P | |⟪v, u⟫_ℝ| ≤ ε * ‖u‖} := by
    rintro _ ⟨φ, hφ, rfl⟩
    exact h φ hφ
  exact (hcl.closure_subset_iff.2 hsub) hu

/-- **The decomposition.** For `ψ`, there is a measurable `ξ`, small in `L¹`, such that `X ψ - ξ` is independent of `σ(X φ : φ ∈ I)`. -/
theorem exists_decomp (hX : IsLinGauss X P) (I : Submodule ℝ E) (ψ : E) {ε : ℝ}
    (h : ∀ φ ∈ I, |cov[X ψ, X φ; P]| ≤ ε * Real.sqrt Var[X φ; P]) :
    ∃ ξ : Ω → ℝ, Measurable ξ ∧ Integrable ξ P ∧ ∫ ω, |ξ ω| ∂P ≤ max ε 0 ∧
      IndepFun (fun ω (φ : I) => X φ ω) (fun ω (_ : Unit) => X ψ ω - ξ ω) P := by
  set K := clK hX I with hK
  set v := toL2 hX ψ with hv
  have : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  set w := K.starProjection v with hw
  have hwK : w ∈ K := Submodule.starProjection_apply_mem _ _
  have horth : v - w ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal v
  have hdec : ∀ φ ∈ I, |⟪v, toL2 hX φ⟫_ℝ| ≤ ε * ‖toL2 hX φ‖ := fun φ hφ => by
    rw [hv, inner_toL2, norm_toL2]
    exact h φ hφ
  have hnorm : ‖w‖ ≤ max ε 0 := by
    have h1 := abs_inner_le_of_mem_clK hX hdec hwK
    have h2 : ⟪v, w⟫_ℝ = ‖w‖ ^ 2 := by
      have := (Submodule.mem_orthogonal _ _).1 horth w hwK
      rw [inner_sub_right, sub_eq_zero, real_inner_self_eq_norm_sq] at this
      rw [real_inner_comm, this]
    rw [h2, abs_of_nonneg (sq_nonneg _), pow_two] at h1
    rcases (norm_nonneg w).eq_or_lt with h0 | h0
    · rw [← h0]; exact le_max_right _ _
    · exact (le_of_mul_le_mul_right h1 h0).trans (le_max_left _ _)
  have hξm : Measurable (w : Ω → ℝ) := (Lp.stronglyMeasurable w).measurable
  refine ⟨w, hξm, (Lp.memLp w).integrable one_le_two, ?_, ?_⟩
  · exact (QuantumZipper.GermZeroOne.integral_abs_le_norm_Lp_two w).trans hnorm
  -- the approximation of the projection
  have hcl : w ∈ closure ((I.map (toL2 hX) : Submodule ℝ (Lp ℝ 2 P)) : Set (Lp ℝ 2 P)) := hwK
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hcl
  choose φn hφn hφe using hu
  obtain ⟨ns, -, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have hsub : ∀ a b ω, X (a - b) ω = X a ω - X b ω := fun a b ω => by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ b, hX.add, hX.smul]
    ring
  have hae : ∀ᵐ ω ∂P, ∀ n, u n ω = X (φn n) ω := by
    rw [ae_all_iff]
    intro n
    have := toL2_coe hX (φn n)
    rw [hφe n] at this
    exact this
  let g : ℕ → I ⊕ Unit → E := fun k => Sum.elim (fun φ => φ.1) (fun _ => ψ - φn (ns k))
  let Y : I ⊕ Unit → Ω → ℝ := Sum.elim (fun φ ω => X φ.1 ω) (fun _ ω => X ψ ω - w ω)
  have hG : IsGaussianProcess Y P := by
    refine LQGMetric.CircleAvgIndep.isGaussianProcess_of_ae_tendsto (Yn := fun k t ω => X (g k t) ω)
      (fun k => hX.gaussian.comp_right (g k)) (fun k t => hX.centered _) ?_ ?_
    · rintro (φ | _)
      · exact hX.measurable _
      · exact (hX.measurable ψ).sub hξm
    · rintro (φ | _)
      · exact ae_of_all _ fun ω => tendsto_const_nhds
      · filter_upwards [hns, hae] with ω h1 h2
        show Tendsto (fun k => X (ψ - φn (ns k)) ω) atTop (𝓝 (X ψ ω - w ω))
        simp_rw [hsub, ← h2]
        exact tendsto_const_nhds.sub h1
  refine IsGaussianProcess.indepFun_of_covariance_eq_zero (X := fun (φ : I) ω => X φ.1 ω) (Y := fun (_ : Unit) ω => X ψ ω - w ω) hG
    (fun φ => (hX.measurable _).aemeasurable) (fun _ => ((hX.measurable ψ).sub hξm).aemeasurable) fun φ _ => ?_
  have hco : (v - w : Lp ℝ 2 P) =ᵐ[P] fun ω => X ψ ω - w ω := by
    filter_upwards [Lp.coeFn_sub v w, toL2_coe hX ψ] with ω h1 h2
    rw [h1, Pi.sub_apply, h2]
  rw [← cov_congr (toL2_coe hX φ.1) hco, cov_eq_inner _ _ (by rw [integral_congr_ae (toL2_coe hX φ.1), hX.centered])]
  rw [real_inner_comm]
  have hmem : toL2 hX φ.1 ∈ K := Submodule.le_topologicalClosure _ ⟨φ.1, φ.2, rfl⟩
  rw [real_inner_comm]
  exact (Submodule.mem_orthogonal _ _).1 horth _ hmem

lemma abs_cos_sub_cos_le (a b : ℝ) : |Real.cos a - Real.cos b| ≤ |a - b| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.cos) (f' := fun x => -Real.sin x) (s := univ) (C := 1)
    (fun x _ => (Real.hasDerivAt_cos x).hasDerivWithinAt) (fun x _ => by
      rw [norm_neg, Real.norm_eq_abs]; exact Real.abs_sin_le_one x) convex_univ (mem_univ b) (mem_univ a)
  simpa [Real.norm_eq_abs] using this

lemma abs_sin_sub_sin_le (a b : ℝ) : |Real.sin a - Real.sin b| ≤ |a - b| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.sin) (f' := Real.cos) (s := univ) (C := 1)
    (fun x _ => (Real.hasDerivAt_sin x).hasDerivWithinAt) (fun x _ => by
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one x) convex_univ (mem_univ b) (mem_univ a)
  simpa [Real.norm_eq_abs] using this

/-- `σ(X φ : φ ∈ I)`. -/
@[instance_reducible] def sigI (X : E → Ω → ℝ) (I : Submodule ℝ E) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω (φ : I) => X φ ω) MeasurableSpace.pi

/-- **The approximate factorization.** -/
theorem abs_setIntegral_sub_le (hX : IsLinGauss X P) (I : Submodule ℝ E) (ψ : E) {ε : ℝ}
    (h : ∀ φ ∈ I, |cov[X ψ, X φ; P]| ≤ ε * Real.sqrt Var[X φ; P]) {f : ℝ → ℝ} (hf : Continuous f) (hL : ∀ a b, |f a - f b| ≤ |a - b|)
    (hb : ∀ a, |f a| ≤ 1) {G : Set Ω} (hG : MeasurableSet[sigI X I] G) :
    |∫ ω in G, f (X ψ ω) ∂P - P.real G * ∫ ω, f (X ψ ω) ∂P| ≤ 2 * max ε 0 := by
  obtain ⟨ξ, hξm, hξi, hξb, hind⟩ := exists_decomp hX I ψ h
  obtain ⟨G', hG'm, rfl⟩ := hG
  set G := (fun ω (φ : I) => X φ ω) ⁻¹' G' with hGdef
  have hcoord : Measurable fun ω (φ : I) => X φ ω := measurable_pi_iff.2 fun φ => hX.measurable _
  have hGm : MeasurableSet G := hcoord hG'm
  set δ := max ε 0 with hδ
  let Z : Ω → ℝ := fun ω => X ψ ω - ξ ω
  have hZm : Measurable Z := (hX.measurable ψ).sub hξm
  have hfm := hf.measurable
  have hbdd : ∀ {A : Ω → ℝ}, Measurable A → Integrable (fun ω => f (A ω)) P := fun {A} hA =>
    Integrable.of_bound (hfm.comp hA).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]; exact hb _)
  -- the independence
  have hφ₁ : Measurable (G'.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hG'm
  have hφ₂ : Measurable fun g : Unit → ℝ => f (g ()) := hfm.comp (measurable_pi_apply _)
  have hindep := hind.comp hφ₁ hφ₂
  have hfac : ∫ ω in G, f (Z ω) ∂P = P.real G * ∫ ω, f (Z ω) ∂P := by
    have h1 : ∫ ω in G, f (Z ω) ∂P = ∫ ω, ((G'.indicator fun _ => (1 : ℝ)) ∘ fun ω (φ : I) => X φ ω) ω * ((fun g : Unit → ℝ => f (g ())) ∘ fun ω (_ : Unit) => Z ω) ω ∂P := by
      rw [← integral_indicator hGm]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      by_cases hω : ω ∈ G
      · have hω' : (fun (φ : I) => X φ ω) ∈ G' := hω
        simp [hω, hω']
      · have hω' : (fun (φ : I) => X φ ω) ∉ G' := hω
        simp [hω, hω']
    have h2 := hindep.integral_fun_mul_eq_mul_integral (hφ₁.comp hcoord).aestronglyMeasurable
      (hφ₂.comp (measurable_pi_iff.2 fun _ => hZm)).aestronglyMeasurable
    rw [h1, h2]
    congr 1
    rw [← integral_indicator_one hGm]
    rfl
  have hdiff : ∀ {S : Set Ω}, MeasurableSet S → |∫ ω in S, f (X ψ ω) ∂P - ∫ ω in S, f (Z ω) ∂P| ≤ δ := fun {S} hS => by
    rw [← integral_sub (hbdd (hX.measurable ψ)).integrableOn (hbdd hZm).integrableOn, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le hξi.abs.integrableOn (ae_of_all _ fun ω => ?_)).trans
      ((setIntegral_le_integral hξi.abs (ae_of_all _ fun ω => abs_nonneg _)).trans hξb)
    rw [Real.norm_eq_abs]
    have := hL (X ψ ω) (Z ω)
    simpa [Z] using this
  have h1 := hdiff hGm
  have h2 := hdiff (S := univ) MeasurableSet.univ
  rw [setIntegral_univ, setIntegral_univ] at h2
  have hP1 : P.real G ≤ 1 := measureReal_le_one
  have hP0 : 0 ≤ P.real G := measureReal_nonneg
  have e : ∫ ω in G, f (X ψ ω) ∂P - P.real G * ∫ ω, f (X ψ ω) ∂P =
      (∫ ω in G, f (X ψ ω) ∂P - ∫ ω in G, f (Z ω) ∂P) - P.real G * (∫ ω, f (X ψ ω) ∂P - ∫ ω, f (Z ω) ∂P) := by
    rw [hfac]; ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hP0]
  have h3 : P.real G * |∫ ω, f (X ψ ω) ∂P - ∫ ω, f (Z ω) ∂P| ≤ 1 * δ := mul_le_mul hP1 h2 (abs_nonneg _) zero_le_one
  linarith

omit [IsProbabilityMeasure P] in
lemma IsLinGauss.zero (hX : IsLinGauss X P) (ω : Ω) : X 0 ω = 0 := by
  have := hX.smul 0 0 ω
  simpa using this

omit [IsProbabilityMeasure P] in
lemma IsLinGauss.sum (hX : IsLinGauss X P) {ι : Type*} (J : Finset ι) (c : ι → ℝ) (ψ : ι → E) (ω : Ω) :
    X (∑ j ∈ J, c j • ψ j) ω = ∑ j ∈ J, c j * X (ψ j) ω := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa using hX.zero ω
  | insert j S hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, hX.add, hX.smul, ih]

/-- **The Gaussian zero-one law.** -/
theorem zero_one_gauss (hX : IsLinGauss X P) (I : ℕ → Submodule ℝ E)
    (hdec : ∀ ψ, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ n, ∀ φ ∈ I n, |cov[X ψ, X φ; P]| ≤ ε n * Real.sqrt Var[X φ; P])
    {C : Set Ω} (hC : ∀ n, MeasurableSet[sigI X (I n)] C) : P C = 0 ∨ P C = 1 := by
  classical
  have hCm : MeasurableSet C := by
    obtain ⟨G', hG'm, rfl⟩ := hC 0
    exact (measurable_pi_iff.2 fun φ => hX.measurable _) hG'm
  -- step A
  have hA : ∀ ψ {f : ℝ → ℝ}, Continuous f → (∀ a b, |f a - f b| ≤ |a - b|) → (∀ a, |f a| ≤ 1) →
      ∫ ω in C, f (X ψ ω) ∂P = P.real C * ∫ ω, f (X ψ ω) ∂P := fun ψ {f} hf hL hb => by
    obtain ⟨ε, hε, hdecψ⟩ := hdec ψ
    have hlim : Tendsto (fun n => 2 * max (ε n) 0) atTop (𝓝 (2 * max 0 0)) := (hε.max tendsto_const_nhds).const_mul 2
    simp only [max_self, mul_zero] at hlim
    have hle : ∀ n, |∫ ω in C, f (X ψ ω) ∂P - P.real C * ∫ ω, f (X ψ ω) ∂P| ≤ 2 * max (ε n) 0 := fun n =>
      abs_setIntegral_sub_le hX (I n) ψ (hdecψ n) hf hL hb (hC n)
    have h0 := ge_of_tendsto' hlim hle
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h0)
  have hcos := fun ψ => hA ψ Real.continuous_cos abs_cos_sub_cos_le Real.abs_cos_le_one
  have hsin := fun ψ => hA ψ Real.continuous_sin abs_sin_sub_sin_le Real.abs_sin_le_one
  -- step B
  have hcexp : ∀ (μ : Measure Ω) [IsFiniteMeasure μ] (A : Ω → ℝ), Measurable A →
      ∫ ω, Complex.exp ((A ω : ℂ) * Complex.I) ∂μ = ((∫ ω, Real.cos (A ω) ∂μ : ℝ) : ℂ) + ((∫ ω, Real.sin (A ω) ∂μ : ℝ) : ℂ) * Complex.I := by
    intro μ _ A hA
    have hc : Integrable (fun ω => Real.cos (A ω)) μ :=
      Integrable.of_bound (Real.continuous_cos.measurable.comp hA).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
    have hs : Integrable (fun ω => Real.sin (A ω)) μ :=
      Integrable.of_bound (Real.continuous_sin.measurable.comp hA).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
    have e : (fun ω => Complex.exp ((A ω : ℂ) * Complex.I)) =
        fun ω => ((Real.cos (A ω) : ℝ) : ℂ) + ((Real.sin (A ω) : ℝ) : ℂ) * Complex.I := by
      funext ω
      rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    rw [e, integral_add hc.ofReal (hs.ofReal.mul_const _), integral_mul_const, integral_complex_ofReal, integral_complex_ofReal]
  have hB : ∀ ψ, ∫ ω in C, Complex.exp ((X ψ ω : ℂ) * Complex.I) ∂P = (P.real C : ℂ) * ∫ ω, Complex.exp ((X ψ ω : ℂ) * Complex.I) ∂P := fun ψ => by
    rw [hcexp _ _ (hX.measurable ψ), hcexp _ _ (hX.measurable ψ), hcos, hsin]
    push_cast
    ring
  -- step C
  have hPCfin : IsFiniteMeasure (P C • P) := Measure.smul_finite P (measure_ne_top _ _)
  have hC2 : ∀ J : Finset E, (P.restrict C).map (fun ω => J.restrict fun ψ => X ψ ω) =
      (P C • P).map (fun ω => J.restrict fun ψ => X ψ ω) := fun J => by
    have hV : Measurable fun ω => J.restrict fun ψ => X ψ ω := measurable_pi_iff.2 fun ψ => hX.measurable _
    have : IsFiniteMeasure ((P.restrict C).map fun ω => J.restrict fun ψ => X ψ ω) := Measure.isFiniteMeasure_map _ _
    have : IsFiniteMeasure ((P C • P).map fun ω => J.restrict fun ψ => X ψ ω) := Measure.isFiniteMeasure_map _ _
    refine Measure.ext_of_charFunDual (funext fun L => ?_)
    set c : J → ℝ := fun j => L (fun k => if j = k then 1 else 0) with hc
    set ψL : E := ∑ j ∈ J.attach, c j • j.1 with hψL
    have hL : ∀ ω, L (J.restrict fun ψ => X ψ ω) = X ψL ω := fun ω => by
      rw [hψL, hX.sum, show L (J.restrict fun ψ => X ψ ω) = (L : (J → ℝ) →ₗ[ℝ] ℝ) (J.restrict fun ψ => X ψ ω) from rfl,
        LinearMap.pi_apply_eq_sum_univ, ← Finset.univ_eq_attach]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Finset.restrict, smul_eq_mul]
      rw [mul_comm]
      rfl
    rw [charFunDual_apply, charFunDual_apply, integral_map hV.aemeasurable (by fun_prop), integral_map hV.aemeasurable (by fun_prop),
      integral_smul_measure]
    simp_rw [hL]
    rw [hB ψL, measureReal_def]
    simp
  -- step D
  let Y : Ω → E → ℝ := fun ω ψ => X ψ ω
  have hY : Measurable Y := measurable_pi_iff.2 fun ψ => hX.measurable _
  have hfin1 : IsFiniteMeasure ((P.restrict C).map Y) := Measure.isFiniteMeasure_map _ _
  have hmeq : (P.restrict C).map Y = (P C • P).map Y := by
    refine ext_of_generate_finite (measurableCylinders fun _ : E => ℝ) generateFrom_measurableCylinders.symm
      isPiSystem_measurableCylinders (fun s hs => ?_) ?_
    · obtain ⟨J, S, hS, rfl⟩ := (mem_measurableCylinders _).1 hs
      have hV : Measurable fun ω => J.restrict fun ψ => X ψ ω := measurable_pi_iff.2 fun ψ => hX.measurable _
      have := congrArg (fun μ : Measure (J → ℝ) => μ S) (hC2 J)
      beta_reduce at this
      rw [Measure.map_apply hV hS, Measure.map_apply hV hS] at this
      rw [Measure.map_apply hY hS.cylinder, Measure.map_apply hY hS.cylinder]
      exact this
    · rw [Measure.map_apply hY MeasurableSet.univ, Measure.map_apply hY MeasurableSet.univ]
      simp
  obtain ⟨G', hG'm, hG'e⟩ := hC 0
  let res : (E → ℝ) → (I 0 → ℝ) := fun y φ => y φ.1
  have hres : Measurable res := measurable_pi_iff.2 fun φ => measurable_pi_apply _
  have hCY : C = Y ⁻¹' (res ⁻¹' G') := hG'e.symm
  have hfinal := congrArg (fun μ : Measure (E → ℝ) => μ (res ⁻¹' G')) hmeq
  beta_reduce at hfinal
  rw [Measure.map_apply hY (hres hG'm), Measure.map_apply hY (hres hG'm), ← hCY, Measure.restrict_apply hCm, inter_self,
    Measure.smul_apply, smul_eq_mul] at hfinal
  by_cases h0 : P C = 0
  · exact Or.inl h0
  · exact Or.inr ((ENNReal.mul_eq_left h0 (measure_ne_top _ _)).1 hfinal.symm)

end GMCTilings.Forgetting
