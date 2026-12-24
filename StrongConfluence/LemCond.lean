import QuantumZipper.Proofs.LQG.ZeroOneCM
import Mathlib.Probability.Moments.ComplexMGF

/-!
# A conditional zero-one law

`W` is a Gaussian family over a real inner product space `V` (`IsGauss P W`: linear up to null sets, `W v` centred with variance `‖v‖²`), for example white noise, or the closed span of a field in `L²`.
`V₀`, `V₁ ⊆ V` are orthogonal subspaces.

`exists_local_event`: let `B` be an event of `(W v)_{v ∈ V₂}` up to a null set, `V₂ ⊆ closure (V₀ + V₁)`. If for every `u ∈ V₁` there is a map `θ` of the probability space which has the
Cameron–Martin density of `u`, preserves `W v` for `v ∈ V₀` and preserves `B` (all almost surely), then `B` is almost surely equal to an event of `(W v)_{v ∈ V₀}`.

Proof, without freezing, Fubini or rational shifts: let `φ ≤ 1` be the density of the law of `(W v)_{v ∈ V₀}` under `P|_B`, `g = φ((W v)_{v ∈ V₀})`. The invariance says that `P|_B` and `g P` give the same integral to `exp(W v)`
for `v ∈ V₀ + V₁`, hence (continuity in `v`) for `v` in the closure. So they agree on the events of `(W v)_{v ∈ V₂}`, in particular on `B` and `Bᶜ`; so `g = 1_B` almost surely.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal RealInnerProductSpace

namespace StrongConfluence.Lem

variable {V Ω : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [mΩ : MeasurableSpace Ω] {P μ ν : Measure Ω} {W : V → Ω → ℝ}

/-- `W` is a centred Gaussian family with covariance the inner product of `V`, linear up to null sets. -/
structure IsGauss (P : Measure Ω) (W : V → Ω → ℝ) : Prop where
  measurable : ∀ v, Measurable (W v)
  law : ∀ v, P.map (W v) = gaussianReal 0 (‖v‖ ^ 2).toNNReal
  lin : ∀ (a b : ℝ) (v w : V), W (a • v + b • w) =ᵐ[P] fun ω => a * W v ω + b * W w ω

/-- the values of `W` on `S` -/
def rest (W : V → Ω → ℝ) (S : Set V) (ω : Ω) (v : S) : ℝ := W (v : V) ω

/-- the events of `(W v)_{v ∈ S}` -/
@[instance_reducible] def sig (W : V → Ω → ℝ) (S : Set V) : MeasurableSpace Ω := MeasurableSpace.comap (rest W S) MeasurableSpace.pi

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] mΩ in
theorem sig_mono {S T : Set V} (h : S ⊆ T) : sig W S ≤ sig W T := by
  rintro _ ⟨A, hA, rfl⟩
  exact ⟨(fun (x : T → ℝ) (v : S) => x ⟨(v : V), h v.2⟩) ⁻¹' A, (measurable_pi_iff.2 fun v => measurable_pi_apply _) hA, rfl⟩

namespace IsGauss
variable (hW : IsGauss P W)
include hW

theorem isProb : IsProbabilityMeasure P := by
  have h : IsProbabilityMeasure (P.map (W 0)) := by rw [hW.law]; infer_instance
  exact (Measure.isProbabilityMeasure_map_iff (hW.measurable 0).aemeasurable).1 h

theorem measurable_rest (S : Set V) : Measurable (rest W S) := measurable_pi_iff.2 fun v => hW.measurable v

theorem smul (a : ℝ) (v : V) : W (a • v) =ᵐ[P] fun ω => a * W v ω := by
  have h := hW.lin a 0 v 0
  simpa using h

theorem add (v w : V) : W (v + w) =ᵐ[P] fun ω => W v ω + W w ω := by
  have h := hW.lin 1 1 v w
  simpa using h

theorem sum {ι : Type*} (J : Finset ι) (c : ι → ℝ) (v : ι → V) : W (∑ j ∈ J, c j • v j) =ᵐ[P] fun ω => ∑ j ∈ J, c j * W (v j) ω := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    have h := hW.smul 0 0
    simpa using h
  | insert j J hj ih =>
    rw [Finset.sum_insert hj]
    filter_upwards [hW.add (c j • v j) (∑ j ∈ J, c j • v j), hW.smul (c j) (v j), ih] with ω h1 h2 h3
    rw [h1, h2, h3, Finset.sum_insert hj]

theorem integral_exp (v : V) : ∫ ω, Real.exp (W v ω) ∂P = Real.exp (‖v‖ ^ 2 / 2) := by
  have h := mgf_gaussianReal (X := W v) (p := P) (μ := 0) (v := (‖v‖ ^ 2).toNNReal) ⟨(hW.measurable v).aemeasurable, hW.law v⟩ 1
  simp only [mgf, one_mul, zero_add, one_pow, mul_one, Real.coe_toNNReal _ (sq_nonneg ‖v‖)] at h
  exact h

theorem integrable_exp (v : V) : Integrable (fun ω => Real.exp (W v ω)) P := by
  by_contra h
  have h1 := hW.integral_exp v
  rw [integral_undef h] at h1
  exact (Real.exp_pos _).ne h1

/-- `E (e^{W v} - e^{W w})² = e^{2‖v‖²} + e^{2‖w‖²} - 2 e^{‖v+w‖²/2}` -/
theorem integral_sq (v w : V) : Integrable (fun ω => (Real.exp (W v ω) - Real.exp (W w ω)) ^ 2) P ∧
    ∫ ω, (Real.exp (W v ω) - Real.exp (W w ω)) ^ 2 ∂P = Real.exp (‖(2 : ℝ) • v‖ ^ 2 / 2) + Real.exp (‖(2 : ℝ) • w‖ ^ 2 / 2) - 2 * Real.exp (‖v + w‖ ^ 2 / 2) := by
  have h : (fun ω => (Real.exp (W v ω) - Real.exp (W w ω)) ^ 2) =ᵐ[P] fun ω => Real.exp (W ((2 : ℝ) • v) ω) + Real.exp (W ((2 : ℝ) • w) ω) - 2 * Real.exp (W (v + w) ω) := by
    filter_upwards [hW.smul 2 v, hW.smul 2 w, hW.add v w] with ω h1 h2 h3
    rw [h1, h2, h3, two_mul, two_mul, Real.exp_add, Real.exp_add, Real.exp_add]; ring
  have i := ((hW.integrable_exp ((2 : ℝ) • v)).add (hW.integrable_exp ((2 : ℝ) • w))).sub ((hW.integrable_exp (v + w)).const_mul 2)
  refine ⟨i.congr h.symm, ?_⟩
  rw [integral_congr_ae h, integral_sub, integral_add, integral_const_mul, hW.integral_exp, hW.integral_exp, hW.integral_exp]
  · exact hW.integrable_exp _
  · exact hW.integrable_exp _
  · exact (hW.integrable_exp _).add (hW.integrable_exp _)
  · exact (hW.integrable_exp _).const_mul 2

/-- `v ↦ ∫ e^{W v} dμ` is continuous for `μ ≤ P`. -/
theorem continuous_integral_exp (hμ : μ ≤ P) : Continuous fun v => ∫ ω, Real.exp (W v ω) ∂μ := by
  have := hW.isProb
  refine continuous_iff_continuousAt.2 fun v => ?_
  let e : V → ℝ := fun w => Real.exp (‖(2 : ℝ) • w‖ ^ 2 / 2) + Real.exp (‖(2 : ℝ) • v‖ ^ 2 / 2) - 2 * Real.exp (‖w + v‖ ^ 2 / 2)
  have he : Tendsto (fun w => √(e w)) (𝓝 v) (𝓝 0) := by
    have hc : Continuous fun w => √(e w) := by fun_prop
    have h0 : √(e v) = 0 := by simp only [e, ← two_smul ℝ v]; rw [show ∀ x : ℝ, x + x - 2 * x = 0 from fun x => by ring, Real.sqrt_zero]
    have := hc.tendsto v
    rwa [h0] at this
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun w => ?_) he)
  have iw := hW.integrable_exp w
  have iv := hW.integrable_exp v
  rw [← integral_sub (iw.mono_measure hμ) (iv.mono_measure hμ)]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_measure hμ (ae_of_all _ fun _ => norm_nonneg _) (iw.sub iv).norm).trans ?_)
  obtain ⟨i2, h2⟩ := hW.integral_sq w v
  refine Real.le_sqrt_of_sq_le ?_
  have hL : MemLp (fun ω => ‖Real.exp (W w ω) - Real.exp (W v ω)‖) 2 P :=
    (memLp_two_iff_integrable_sq_norm (iw.sub iv).aestronglyMeasurable.norm).2 (by simpa using i2)
  have h3 := variance_nonneg (fun ω => ‖Real.exp (W w ω) - Real.exp (W v ω)‖) P
  rw [variance_eq_sub hL] at h3
  have h4 : P[(fun ω => ‖Real.exp (W w ω) - Real.exp (W v ω)‖) ^ 2] = e w := by
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun ω => ?_)) h2
    simp only [Pi.pow_apply, Real.norm_eq_abs, sq_abs]
  rw [h4] at h3
  exact sub_nonneg.1 h3

/-! ### The integrals of `e^{W v}` determine the law -/

/-- the law of one `W v` -/
theorem map_one (hμ : μ ≤ P) (hν : ν ≤ P) {U : Submodule ℝ V} (h : ∀ v ∈ U, ∫ ω, Real.exp (W v ω) ∂μ = ∫ ω, Real.exp (W v ω) ∂ν) {v : V} (hv : v ∈ U) :
    μ.map (W v) = ν.map (W v) := by
  have := hW.isProb
  have : IsFiniteMeasure μ := isFiniteMeasure_of_le P hμ
  have : IsFiniteMeasure ν := isFiniteMeasure_of_le P hν
  have key : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * W v ω)) P ∧ ∫ ω, Real.exp (t * W v ω) ∂μ = ∫ ω, Real.exp (t * W v ω) ∂ν := fun t => by
    have e : (fun ω => Real.exp (W (t • v) ω)) =ᵐ[P] fun ω => Real.exp (t * W v ω) := (hW.smul t v).fun_comp Real.exp
    refine ⟨(hW.integrable_exp _).congr e, ?_⟩
    rw [← integral_congr_ae ((Measure.absolutelyContinuous_of_le hμ).ae_eq e), ← integral_congr_ae ((Measure.absolutelyContinuous_of_le hν).ae_eq e)]
    exact h _ (U.smul_mem t hv)
  have hmgf : mgf (W v) μ = mgf (W v) ν := funext fun t => (key t).2
  have h0 : μ = 0 ↔ ν = 0 := by
    have h1 := (key 0).2
    simp only [zero_mul, Real.exp_zero, integral_const, smul_eq_mul, mul_one] at h1
    rw [← Measure.measure_univ_eq_zero, ← Measure.measure_univ_eq_zero, ← measureReal_eq_zero_iff, ← measureReal_eq_zero_iff, h1]
  have hint : integrableExpSet (W v) μ = Set.univ := eq_univ_of_forall fun t => (key t).1.mono_measure hμ
  have hc := eqOn_complexMGF_of_mgf' hmgf h0
  rw [hint, interior_univ] at hc
  exact Measure.ext_of_complexMGF_eq (hW.measurable v).aemeasurable (hW.measurable v).aemeasurable (funext fun z => hc (by simp))

open Classical in
/-- **The integrals of `e^{W v}`, `v ∈ U`, determine the law of `(W v)_{v ∈ U}`.** -/
theorem map_rest (hμ : μ ≤ P) (hν : ν ≤ P) {U : Submodule ℝ V} (h : ∀ v ∈ U, ∫ ω, Real.exp (W v ω) ∂μ = ∫ ω, Real.exp (W v ω) ∂ν) :
    μ.map (rest W U) = ν.map (rest W U) := by
  have := hW.isProb
  have : IsFiniteMeasure μ := isFiniteMeasure_of_le P hμ
  have : IsFiniteMeasure ν := isFiniteMeasure_of_le P hν
  have hp := hW.measurable_rest (U : Set V)
  have hfin : ∀ J : Finset U, μ.map (fun ω => J.restrict (rest W U ω)) = ν.map (fun ω => J.restrict (rest W U ω)) := fun J => by
    have hV : Measurable fun ω => J.restrict (rest W U ω) := measurable_pi_iff.2 fun j => hW.measurable _
    refine Measure.ext_of_charFunDual (funext fun L => ?_)
    let c : J → ℝ := fun j => L fun k => if j = k then 1 else 0
    let v : V := ∑ j : J, c j • ((j : U) : V)
    have hv : v ∈ U := Submodule.sum_mem _ fun j _ => U.smul_mem _ (j : U).2
    have h1 : ∀ᵐ ω ∂P, L (J.restrict (rest W U ω)) = W v ω := by
      filter_upwards [hW.sum Finset.univ c fun j : J => ((j : U) : V)] with ω hω
      rw [hω, show L (J.restrict (rest W U ω)) = (L : (J → ℝ) →ₗ[ℝ] ℝ) (J.restrict (rest W U ω)) from rfl, LinearMap.pi_apply_eq_sum_univ]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hcont : Continuous fun y : ℝ => Complex.exp (y * Complex.I) := by fun_prop
    have h2 : ∀ {κ : Measure Ω}, κ ≤ P → ∫ ω, Complex.exp (L (J.restrict (rest W U ω)) * Complex.I) ∂κ = ∫ y : ℝ, Complex.exp (y * Complex.I) ∂κ.map (W v) := fun {κ} hκ => by
      rw [integral_map (hW.measurable v).aemeasurable hcont.aestronglyMeasurable]
      refine integral_congr_ae ((Measure.absolutelyContinuous_of_le hκ).ae_le ?_)
      filter_upwards [h1] with ω hω
      rw [hω]
    rw [charFunDual_apply, charFunDual_apply, integral_map hV.aemeasurable (by fun_prop), integral_map hV.aemeasurable (by fun_prop), h2 hμ, h2 hν, hW.map_one hμ hν h hv]
  refine ext_of_generate_finite (measurableCylinders fun _ : U => ℝ) generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders (fun s hs => ?_) ?_
  · obtain ⟨J, S, hS, rfl⟩ := (mem_measurableCylinders _).1 hs
    rw [Measure.map_apply hp hS.cylinder, Measure.map_apply hp hS.cylinder]
    have h3 := congrArg (fun κ : Measure (J → ℝ) => κ S) (hfin J)
    have hV : Measurable fun ω => J.restrict (rest W U ω) := measurable_pi_iff.2 fun j => hW.measurable _
    beta_reduce at h3
    rwa [Measure.map_apply hV hS, Measure.map_apply hV hS] at h3
  · rw [Measure.map_apply hp .univ, Measure.map_apply hp .univ, preimage_univ]
    have h3 := h 0 U.zero_mem
    have e : (fun ω => Real.exp (W 0 ω)) =ᵐ[P] fun _ => 1 := by
      filter_upwards [hW.smul 0 0] with ω hω
      rw [zero_smul, zero_mul] at hω; rw [hω, Real.exp_zero]
    rw [integral_congr_ae ((Measure.absolutelyContinuous_of_le hμ).ae_eq e), integral_congr_ae ((Measure.absolutelyContinuous_of_le hν).ae_eq e)] at h3
    simp only [integral_const, smul_eq_mul, mul_one] at h3
    exact (measureReal_eq_measureReal_iff).1 h3

theorem eq_of_sig (hμ : μ ≤ P) (hν : ν ≤ P) {U : Submodule ℝ V} (h : ∀ v ∈ U, ∫ ω, Real.exp (W v ω) ∂μ = ∫ ω, Real.exp (W v ω) ∂ν) {B : Set Ω} (hB : MeasurableSet[sig W U] B) :
    μ B = ν B := by
  obtain ⟨A, hA, rfl⟩ := hB
  have h1 := congrArg (fun κ => κ A) (hW.map_rest hμ hν h)
  beta_reduce at h1
  rwa [Measure.map_apply (hW.measurable_rest _) hA, Measure.map_apply (hW.measurable_rest _) hA] at h1

end IsGauss

/-- `θ` has the Cameron–Martin density of `u` and preserves `W v`, `v ∈ V₀`. -/
structure Moves (P : Measure Ω) (W : V → Ω → ℝ) (V₀ : Submodule ℝ V) (u : V) (θ : Ω → Ω) : Prop where
  measurable : Measurable θ
  law : P.map θ = P.withDensity fun ω => ENNReal.ofReal (Real.exp (W u ω - ‖u‖ ^ 2 / 2))
  fix : ∀ v ∈ V₀, ∀ᵐ ω ∂P, W v (θ ω) = W v ω

namespace IsGauss
variable (hW : IsGauss P W)
include hW

/-- For an event `B` which `θ` preserves: `∫_B e^{W(v+u)} = e^{‖u‖²/2} ∫_B e^{W v}`. -/
theorem integral_moves {V₀ : Submodule ℝ V} {u : V} {θ : Ω → Ω} (hθ : Moves P W V₀ u θ) {B : Set Ω} (hB : MeasurableSet B) (hinv : θ ⁻¹' B =ᵐ[P] B) {v : V} (hv : v ∈ V₀) :
    ∫ ω in B, Real.exp (W (v + u) ω) ∂P = Real.exp (‖u‖ ^ 2 / 2) * ∫ ω in B, Real.exp (W v ω) ∂P := by
  let f : Ω → ℝ := B.indicator fun ω => Real.exp (W v ω)
  have hf : Measurable f := (hW.measurable v).exp.indicator hB
  have h1 : ∫ ω, f (θ ω) ∂P = ∫ ω, f ω ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hθ.fix v hv, hinv.mem_iff] with ω h2 h3
    by_cases hω : ω ∈ B
    · simp only [f, indicator_of_mem hω, indicator_of_mem (show θ ω ∈ B from h3.2 hω), h2]
    · simp only [f, indicator_of_notMem hω, indicator_of_notMem (show θ ω ∉ B from fun h => hω (h3.1 h))]
  have h2 : ∫ ω, f (θ ω) ∂P = ∫ ω, Real.exp (W u ω - ‖u‖ ^ 2 / 2) * f ω ∂P := by
    rw [← integral_map hθ.measurable.aemeasurable hf.aestronglyMeasurable, hθ.law,
      integral_withDensity_eq_integral_toReal_smul (((hW.measurable u).sub_const _).exp.ennreal_ofReal) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (ae_of_all _ fun ω => by simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul])
  rw [← integral_indicator hB, ← integral_indicator hB, show ∫ ω, B.indicator (fun ω => Real.exp (W v ω)) ω ∂P = ∫ ω, f ω ∂P from rfl, ← h1, h2, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hW.add v u] with ω h3
  by_cases hω : ω ∈ B
  · simp only [f, indicator_of_mem hω]
    rw [h3, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  · simp only [f, indicator_of_notMem hω, mul_zero]

/-- **Conditional zero-one law.** An event of `(W v)_{v ∈ V₂}`, `V₂ ⊆ closure (V₀ + V₁)`, which is preserved by the shifts by all `u ∈ V₁` is an event of `(W v)_{v ∈ V₀}`, up to a null set. -/
theorem exists_local_event {V₀ V₁ : Submodule ℝ V} {V₂ : Set V} (hV₂ : V₂ ⊆ closure ((V₀ ⊔ V₁ : Submodule ℝ V) : Set V)) {B : Set Ω} (hB : MeasurableSet B)
    (hB₂ : ∃ B', MeasurableSet[sig W V₂] B' ∧ B =ᵐ[P] B') (hinv : ∀ u ∈ V₁, ∃ θ, Moves P W V₀ u θ ∧ θ ⁻¹' B =ᵐ[P] B) :
    ∃ B', MeasurableSet[sig W V₀] B' ∧ B =ᵐ[P] B' := by
  have := hW.isProb
  let π : Ω → V₀ → ℝ := rest W V₀
  have hπ : Measurable π := hW.measurable_rest _
  let κ : Measure (V₀ → ℝ) := (P.restrict B).map π
  have hκ : κ ≤ P.map π := Measure.map_mono Measure.restrict_le_self hπ
  let φ := κ.rnDeriv (P.map π)
  have hφ : Measurable φ := Measure.measurable_rnDeriv _ _
  have hφκ : (P.map π).withDensity φ = κ := Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le hκ)
  have hφ1 : ∀ᵐ x ∂P.map π, φ x ≤ 1 := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hφ fun s hs _ => ?_
    rw [← withDensity_apply _ hs, hφκ, setLIntegral_one]; exact hκ s
  have hg1 : ∀ᵐ ω ∂P, φ (π ω) ≤ 1 := ae_of_ae_map hπ.aemeasurable hφ1
  let ν : Measure Ω := P.withDensity fun ω => φ (π ω)
  have hν : ν ≤ P := by
    refine Measure.le_intro fun s hs _ => ?_
    rw [withDensity_apply _ hs, ← setLIntegral_one]
    exact lintegral_mono_ae (ae_restrict_of_ae hg1)
  have hμ : P.restrict B ≤ P := Measure.restrict_le_self
  have hνπ : ν.map π = κ := by
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply hπ hs, withDensity_apply _ (hπ hs), ← setLIntegral_map hs hφ hπ, ← withDensity_apply _ hs, hφκ]
  -- the two measures agree on `V₀`
  have h0 : ∀ v ∈ V₀, ∫ ω in B, Real.exp (W v ω) ∂P = ∫ ω, Real.exp (W v ω) ∂ν := fun v hv => by
    have hF : Measurable fun x : V₀ → ℝ => Real.exp (x ⟨v, hv⟩) := (measurable_pi_apply _).exp
    have e1 := integral_map (μ := P.restrict B) hπ.aemeasurable hF.aestronglyMeasurable
    have e2 := integral_map (μ := ν) hπ.aemeasurable hF.aestronglyMeasurable
    rw [hνπ] at e2
    exact e1.symm.trans e2
  -- the density does not see `u`
  have hdens : ∀ u ∈ V₁, (P.withDensity fun ω => ENNReal.ofReal (Real.exp (W u ω - ‖u‖ ^ 2 / 2))).map π = P.map π := fun u hu => by
    obtain ⟨θ, hθ, -⟩ := hinv u hu
    rw [← hθ.law, Measure.map_map hπ hθ.measurable]
    refine ext_of_generate_finite (measurableCylinders fun _ : V₀ => ℝ) generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders (fun s hs => ?_) ?_
    · obtain ⟨J, S, hS, rfl⟩ := (mem_measurableCylinders _).1 hs
      rw [Measure.map_apply (hπ.comp hθ.measurable) hS.cylinder, Measure.map_apply hπ hS.cylinder]
      refine measure_congr ?_
      have h1 : ∀ᵐ ω ∂P, ∀ v ∈ J, W v (θ ω) = W v ω := (ae_ball_iff J.countable_toSet).2 fun v _ => hθ.fix v v.2
      refine eventuallyEqSet_iff.2 (h1.mono fun ω hω => ?_)
      have h2 : J.restrict (π (θ ω)) = J.restrict (π ω) := funext fun v => hω v v.2
      simp only [mem_preimage, mem_cylinder, Function.comp_apply, h2]
    · rw [Measure.map_apply (hπ.comp hθ.measurable) .univ, Measure.map_apply hπ .univ, preimage_univ, preimage_univ]
  have h1 : ∀ v ∈ V₀, ∀ u ∈ V₁, ∫ ω, Real.exp (W (v + u) ω) ∂ν = Real.exp (‖u‖ ^ 2 / 2) * ∫ ω, Real.exp (W v ω) ∂ν := fun v hv u hu => by
    have hF : Measurable fun x : V₀ → ℝ => (φ x).toReal * Real.exp (x ⟨v, hv⟩) := hφ.ennreal_toReal.mul (measurable_pi_apply _).exp
    have hm : ∀ f : Ω → ℝ, ∫ ω, f ω ∂ν = ∫ ω, (φ (π ω)).toReal * f ω ∂P := fun f => by
      exact integral_withDensity_eq_integral_toReal_smul (f := fun ω => φ (π ω)) (hφ.comp hπ) (hg1.mono fun _ h => h.trans_lt ENNReal.one_lt_top) f
    have e1 := integral_map (μ := P) hπ.aemeasurable hF.aestronglyMeasurable
    have e2 := integral_map (μ := P.withDensity fun ω => ENNReal.ofReal (Real.exp (W u ω - ‖u‖ ^ 2 / 2))) hπ.aemeasurable hF.aestronglyMeasurable
    rw [hdens u hu, e1, integral_withDensity_eq_integral_toReal_smul (((hW.measurable u).sub_const _).exp.ennreal_ofReal) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at e2
    rw [hm, hm, show ∫ ω, (φ (π ω)).toReal * Real.exp (W v ω) ∂P = _ from e2, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hW.add v u] with ω h3
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, h3, Real.exp_add, Real.exp_sub]
    change _ = Real.exp (‖u‖ ^ 2 / 2) * (Real.exp (W u ω) / Real.exp (‖u‖ ^ 2 / 2) * ((φ (π ω)).toReal * Real.exp (W v ω)))
    field_simp
  -- so on the closure of `V₀ + V₁`
  let U : Submodule ℝ V := (V₀ ⊔ V₁).topologicalClosure
  have h2 : ∀ v ∈ U, ∫ ω in B, Real.exp (W v ω) ∂P = ∫ ω, Real.exp (W v ω) ∂ν := by
    have hcl : IsClosed {v | ∫ ω in B, Real.exp (W v ω) ∂P = ∫ ω, Real.exp (W v ω) ∂ν} := isClosed_eq (hW.continuous_integral_exp hμ) (hW.continuous_integral_exp hν)
    refine fun v hv => closure_minimal (fun x hx => ?_) hcl hv
    obtain ⟨v, hv, u, hu, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨θ, hθ, hB'⟩ := hinv u hu
    change _ = _
    rw [h1 v hv u hu, ← h0 v hv, hW.integral_moves hθ hB hB' hv]
  obtain ⟨B', hB', hBB'⟩ := hB₂
  have hB'U : MeasurableSet[sig W U] B' := sig_mono hV₂ _ hB'
  have hB'm : MeasurableSet B' := by
    obtain ⟨A, hA, rfl⟩ := hB'; exact hW.measurable_rest _ hA
  have e1 := hW.eq_of_sig hμ hν h2 hB'U
  have e2 := hW.eq_of_sig hμ hν h2 hB'U.compl
  rw [Measure.restrict_apply hB'm, measure_congr (hBB'.symm.inter EventuallyEq.rfl), inter_self, withDensity_apply _ hB'm] at e1
  rw [Measure.restrict_apply hB'm.compl, measure_congr (hBB'.symm.compl.inter EventuallyEq.rfl), compl_inter_self, measure_empty, withDensity_apply _ hB'm.compl] at e2
  have hgm : Measurable fun ω => φ (π ω) := hφ.comp hπ
  have h3 : ∀ᵐ ω ∂P, ω ∈ B'ᶜ → φ (π ω) = 0 := (ae_restrict_iff' hB'm.compl).1 ((lintegral_eq_zero_iff hgm).1 e2.symm)
  have h4 : ∀ᵐ ω ∂P, ω ∈ B' → φ (π ω) = 1 := by
    refine (ae_restrict_iff' hB'm).1 ?_
    refine ae_eq_of_ae_le_of_lintegral_le (ae_restrict_of_ae hg1) ?_ aemeasurable_const ?_
    · rw [← e1]; exact measure_ne_top _ _
    · rw [← e1, setLIntegral_one, measure_congr hBB']
  refine ⟨π ⁻¹' (φ ⁻¹' {1}), ⟨_, hφ (measurableSet_singleton 1), rfl⟩, hBB'.trans (eventuallyEqSet_iff.2 ?_)⟩
  filter_upwards [h3, h4] with ω h5 h6
  refine ⟨h6, fun h7 => ?_⟩
  by_contra h8
  have h9 := h5 h8
  rw [show φ (π ω) = 1 from h7] at h9
  exact one_ne_zero h9

end IsGauss

end StrongConfluence.Lem
