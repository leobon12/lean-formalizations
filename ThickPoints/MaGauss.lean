import Mathlib
import ThickPoints.HdMain
import LQGMetric.Field.KilledHeatLaw

/-!
# Step H7, part 1: general facts on Gaussian processes

* `pair_process`: combinations of two members of a Gaussian process form a Gaussian process;
* `lintegral_exp`: the exponential moment of a centered real Gaussian variable;
* `continuous_var`, `continuous_cov`: the variance of a centered Gaussian process with continuous paths is continuous;
* `map_eq_std`: a centered Gaussian vector with `Var⟨t,G⟩ = σ²|t|²` has the law of `σ N`;
* `map_eq_of_gaussian`: equal means and covariances give equal laws, any index set;
* `indep_paths`: independence of a process with values in functions passes to the values in `C(X, F)`;
* `lintegral_indep`: Fubini for independent variables.
-/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric
open scoped RealInnerProductSpace ENNReal NNReal

namespace ThickPoints.Ma

variable {Ω S T : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

theorem pair_process {X : T → Ω → ℝ} (hX : IsGaussianProcess X P) (a b : S → ℝ) (f h : S → T) :
    IsGaussianProcess (fun s ω => a s * X (f s) ω + b s * X (h s) ω) P := by
  classical
  refine hX.of_isGaussianProcess fun s => ⟨{f s, h s},
    { toFun := fun x => a s * x ⟨f s, by simp⟩ + b s * x ⟨h s, by simp⟩
      map_add' := fun x y => by simp; ring
      map_smul' := fun c x => by simp; ring
      cont := by fun_prop }, fun ω => rfl⟩

theorem lintegral_exp {X : Ω → ℝ} (hX : HasGaussianLaw X P) (h0 : ∫ ω, X ω ∂P = 0) (t : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (t * X ω)) ∂P = ENNReal.ofReal (Real.exp (t ^ 2 * Var[X; P] / 2)) := by
  have hl : HasLaw X (gaussianReal 0 Var[X; P].toNNReal) P := ⟨hX.aemeasurable, by rw [hX.map_eq_gaussianReal, h0]⟩
  have h1 := mgf_gaussianReal hl t
  have hi : Integrable (fun ω => Real.exp (t * X ω)) P := by
    have h2 := integrable_exp_mul_gaussianReal (μ := 0) (v := Var[X; P].toNNReal) t
    rw [← hl.map_eq] at h2
    exact h2.comp_aemeasurable hX.aemeasurable
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun ω => (Real.exp_pos _).le)]
  rw [mgf] at h1
  rw [h1, Real.coe_toNNReal _ (variance_nonneg _ _)]
  congr 2; ring

section Cont
variable {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] [IsProbabilityMeasure P]

/-- The variance of a centered Gaussian process with continuous paths is continuous: `e^{-Var/2} = E cos`. -/
theorem continuous_var {Y : X → Ω → ℝ} (hY : ∀ x, HasGaussianLaw (Y x) P) (h0 : ∀ x, ∫ ω, Y x ω ∂P = 0)
    (hc : ∀ ω, Continuous fun x => Y x ω) : Continuous fun x => Var[Y x; P] := by
  have h1 : ∀ x, ∫ ω, Complex.exp (Y x ω * Complex.I) ∂P = Complex.exp (-(Var[Y x; P] : ℂ) / 2) := fun x => by
    have h2 := (hY x).charFun_map_eq (1 : ℝ)
    rw [charFun_apply_real, integral_map (hY x).aemeasurable (by fun_prop)] at h2
    simpa [h0 x, neg_div] using h2
  have h2 : Continuous fun x => ∫ ω, Complex.exp (Y x ω * Complex.I) ∂P := by
    refine continuous_of_dominated (bound := fun _ => 1) (fun x => ?_) (fun x => ae_of_all _ fun ω => ?_)
      (integrable_const _) (ae_of_all _ fun ω => ?_)
    · exact ((by fun_prop : Continuous fun r : ℝ => Complex.exp (r * Complex.I)).measurable.comp_aemeasurable
        (hY x).aemeasurable).aestronglyMeasurable
    · rw [Complex.norm_exp_ofReal_mul_I]
    · have := hc ω; fun_prop
  simp_rw [h1] at h2
  have h3 : Continuous fun x => Real.log ‖Complex.exp (-(Var[Y x; P] : ℂ) / 2)‖ :=
    h2.norm.log fun x => by simp
  have h4 : (fun x => Var[Y x; P]) = fun x => -2 * Real.log ‖Complex.exp (-(Var[Y x; P] : ℂ) / 2)‖ := by
    funext x
    rw [Complex.norm_exp, Real.log_exp]
    have : (-(Var[Y x; P] : ℂ) / 2) = ((-Var[Y x; P] / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_re]; ring
  rw [h4]; exact continuous_const.mul h3

theorem continuous_cov {U : Ω → ℝ} {Y : X → Ω → ℝ} (hU : HasGaussianLaw U P) (hU0 : ∫ ω, U ω ∂P = 0)
    (hY : ∀ x, HasGaussianLaw (Y x) P) (hUY : ∀ x, HasGaussianLaw (fun ω => U ω + Y x ω) P)
    (h0 : ∀ x, ∫ ω, Y x ω ∂P = 0) (hc : ∀ ω, Continuous fun x => Y x ω) : Continuous fun x => cov[U, Y x; P] := by
  have h1 := continuous_var hY h0 hc
  have h2 := continuous_var hUY (fun x => by rw [integral_add hU.integrable (hY x).integrable, hU0, h0, add_zero])
    fun ω => continuous_const.add (hc ω)
  have h3 : (fun x => cov[U, Y x; P]) = fun x => (Var[fun ω => U ω + Y x ω; P] - Var[U; P] - Var[Y x; P]) / 2 := by
    funext x
    have := variance_add hU.memLp_two (hY x).memLp_two
    rw [show (fun ω => U ω + Y x ω) = U + Y x from rfl, this]; ring
  rw [h3]; fun_prop

end Cont

/-- A centered Gaussian vector with `Var⟨t,G⟩ = σ²|t|²` has the law of `σ N`, `N` standard normal. -/
theorem map_eq_std {m : ℕ} {G : Ω → Space m} {σ : ℝ} [IsProbabilityMeasure P] (hm : Measurable G)
    (hG : ∀ t, HasGaussianLaw (fun ω => ⟪t, G ω⟫) P) (h0 : ∀ t, ∫ ω, ⟪t, G ω⟫ ∂P = 0)
    (hv : ∀ t, Var[fun ω => ⟪t, G ω⟫; P] = σ ^ 2 * ‖t‖ ^ 2) :
    P.map G = (stdGaussian (Space m)).map (fun x => σ • x) := by
  have h1 : IsProbabilityMeasure (P.map G) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have h2 := (hG t).charFun_map_eq (1 : ℝ)
  rw [charFun_apply_real, integral_map (hG t).aemeasurable (by fun_prop)] at h2
  rw [charFun_map_smul, charFun_stdGaussian, charFun_apply, integral_map hm.aemeasurable (by fun_prop)]
  have h3 : ∀ ω, ⟪G ω, t⟫ = ⟪t, G ω⟫ := fun ω => real_inner_comm _ _
  simp only [h3]
  simp only [Complex.ofReal_one, one_mul, RCLike.inner_apply, conj_trivial, mul_one, h0, hv, Complex.ofReal_zero, zero_mul,
    zero_sub] at h2
  rw [h2, norm_smul, Real.norm_eq_abs, ← Complex.ofReal_pow, mul_pow, sq_abs]
  congr 1; ring

/-- Equal means and covariances give equal laws, for any index set. -/
theorem map_eq_of_gaussian {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} {X : T → Ω → ℝ} {Y : T → Ω' → ℝ}
    (hX : IsGaussianProcess X P) (hY : IsGaussianProcess Y P') (hXm : ∀ t, Measurable (X t)) (hYm : ∀ t, Measurable (Y t))
    (hm : ∀ t, P[X t] = P'[Y t]) (hc : ∀ s t, cov[X s, X t; P] = cov[Y s, Y t; P']) : P.map (fun ω t => X t ω) = P'.map (fun ω t => Y t ω) := by
  have := hX.isProbabilityMeasure
  have := hY.isProbabilityMeasure
  have h1 := isProjectiveLimit_map (P := P) (measurable_pi_iff.2 hXm).aemeasurable
  have h2 := isProjectiveLimit_map (P := P') (measurable_pi_iff.2 hYm).aemeasurable
  simp_rw [LQGMetric.KilledHeat.map_restrict_eq_of_gaussian hX hY hm hc] at h1
  have : ∀ I : Finset T, IsFiniteMeasure (P'.map (fun ω ↦ I.restrict (Y · ω))) := fun _ ↦ inferInstance
  exact h1.unique h2

section Paths
variable {X F A ι : Type*} [TopologicalSpace X] [SecondCountableTopology X] [LocallyCompactSpace X] [TopologicalSpace F]
  [SecondCountableTopology F] [RegularSpace F] [MeasurableSpace F] [BorelSpace F] [MeasurableSpace A]

/-- The `σ`-algebra generated by random continuous functions is generated by their values. -/
theorem comap_paths (Y : ι → Ω → C(X, F)) :
    (MeasurableSpace.pi : MeasurableSpace (ι → C(X, F))).comap (fun ω i => Y i ω) =
      (MeasurableSpace.pi : MeasurableSpace (ι × X → F)).comap (fun ω p => Y p.1 ω p.2) := by
  simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  rw [iSup_prod]
  refine iSup_congr fun i => ?_
  rw [show (ContinuousMap.measurableSpace : MeasurableSpace C(X, F)) = _ from Hd.borel_eq_comap]
  simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  rfl

theorem indep_paths {G : Ω → A} {Y : ι → Ω → C(X, F)} (h : IndepFun G (fun ω (p : ι × X) => Y p.1 ω p.2) P) :
    IndepFun G (fun ω i => Y i ω) P := by
  rw [IndepFun_iff_Indep] at h ⊢
  rwa [comap_paths]

end Paths

/-- Fubini for independent variables. -/
theorem lintegral_indep {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] [IsProbabilityMeasure P] {U : Ω → A} {V : Ω → B}
    (hU : Measurable U) (hV : Measurable V) (h : IndepFun U V P) {f : A × B → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f (U ω, V ω) ∂P = ∫⁻ ω, ∫⁻ ω', f (U ω, V ω') ∂P ∂P := by
  have : IsProbabilityMeasure (P.map V) := (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).2 inferInstance
  rw [← lintegral_map (μ := P) (f := f) hf (hU.prodMk hV),
    (indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hV.aemeasurable).1 h, lintegral_prod _ hf.aemeasurable,
    lintegral_map hf.lintegral_prod_right' hU]
  refine lintegral_congr fun ω => ?_
  exact lintegral_map (hf.comp measurable_prodMk_left) hV

/-- `e^{c|x|}` is integrable for a Gaussian measure. -/
theorem integrable_exp_norm {m : ℕ} (c : ℝ) : Integrable (fun x => Real.exp (c * ‖x‖)) (stdGaussian (Space m)) := by
  obtain ⟨C, hC, h⟩ := IsGaussian.exists_integrable_exp_sq (stdGaussian (Space m))
  refine (h.const_mul (Real.exp (c ^ 2 / (4 * C)))).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 : c ^ 2 / (4 * C) + C * ‖x‖ ^ 2 - c * ‖x‖ = (c - 2 * C * ‖x‖) ^ 2 / (4 * C) := by field_simp; ring
  have h2 : 0 ≤ (c - 2 * C * ‖x‖) ^ 2 / (4 * C) := by positivity
  linarith

end ThickPoints.Ma
