import NonposCharge.Proofs.S13ResTail
import HigherDimLFPP.Field.FiniteRange
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.Process.Basic

/-!
# A zero-one law for Gaussian families with decaying correlations (for Lemma 13.1(c))
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open scoped RealInnerProductSpace NNReal

namespace NonposCharge.Proofs.S13Res

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}

theorem norm_exp_sub_le (a b : ℝ) : ‖Complex.exp (a * Complex.I) - Complex.exp (b * Complex.I)‖ ≤ |a - b| := by
  have h1 : Complex.exp (a * Complex.I) - Complex.exp (b * Complex.I) = Complex.exp (b * Complex.I) * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem integral_abs_le (hW : IsWhiteNoise P W) (v : WhiteNoiseIndex d) : ∫ ω, |W v ω| ∂P ≤ ‖v‖ := by
  have := hW.isProbabilityMeasure
  have h2 : MemLp (W v) 2 P := hW.memLp v 2 (by norm_num)
  have h := sq_integral_mul_le h2.abs (memLp_const (μ := P) (p := 2) (1 : ℝ))
  have h3 : ∫ ω, W v ω ^ 2 ∂P = ‖v‖ ^ 2 := by
    rw [← hW.variance_eq v, variance_of_integral_eq_zero (hW.measurable v).aemeasurable (hW.integral_eq_zero v)]
  simp only [mul_one, one_pow, integral_const, probReal_univ, smul_eq_mul, Pi.abs_apply, sq_abs] at h
  rw [h3] at h
  exact abs_le_of_sq_le_sq' h (norm_nonneg v) |>.2

/-- If `g` is independent of `W (w - p_m)` and `p_m → 0`, then `g` is uncorrelated with `exp(i W w)`. -/
theorem integral_exp_mul (hW : IsWhiteNoise P W) (w : WhiteNoiseIndex d) {q : ℕ → WhiteNoiseIndex d} (hq : Tendsto q atTop (𝓝 0)) {X : Ω → ℝ} (hX : Measurable X)
    (hi : ∀ m, IndepFun (W (w - q m)) X P) :
    ∫ ω, Complex.exp (W w ω * Complex.I) * Complex.exp (X ω * Complex.I) ∂P =
      (∫ ω, Complex.exp (W w ω * Complex.I) ∂P) * ∫ ω, Complex.exp (X ω * Complex.I) ∂P := by
  have := hW.isProbabilityMeasure
  have hm : ∀ {Z : Ω → ℝ}, Measurable Z → Measurable fun ω => Complex.exp (Z ω * Complex.I) := fun hZ =>
    Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp hZ).mul_const _)
  have hib : ∀ {Z : Ω → ℝ}, Measurable Z → Integrable (fun ω => Complex.exp (Z ω * Complex.I)) P := fun hZ =>
    Integrable.of_bound (hm hZ).aestronglyMeasurable 1 (Eventually.of_forall fun ω => by rw [Complex.norm_exp_ofReal_mul_I])
  have hib2 : ∀ {Z : Ω → ℝ}, Measurable Z → Integrable (fun ω => Complex.exp (Z ω * Complex.I) * Complex.exp (X ω * Complex.I)) P := fun hZ =>
    Integrable.of_bound ((hm hZ).mul (hm hX)).aestronglyMeasurable 1 (Eventually.of_forall fun ω => by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, one_mul])
  have hWm := hW.measurable
  have hae : ∀ m, ∀ᵐ ω ∂P, W w ω - W (w - q m) ω = W (q m) ω := fun m => by
    filter_upwards [hW.sub_ae w (q m)] with ω h; rw [h]; ring
  have hWi : ∀ v, Integrable (fun ω => |W v ω|) P := fun v => ((hW.memLp v 1 (by norm_num)).integrable le_rfl).abs
  have e1 : ∀ m, ‖(∫ ω, Complex.exp (W w ω * Complex.I) ∂P) - ∫ ω, Complex.exp (W (w - q m) ω * Complex.I) ∂P‖ ≤ ‖q m‖ := fun m => by
    rw [← integral_sub (hib (hWm _)) (hib (hWm _))]
    refine (norm_integral_le_of_norm_le (hWi (q m)) ?_).trans (integral_abs_le hW (q m))
    filter_upwards [hae m] with ω h
    rw [← h]; exact norm_exp_sub_le _ _
  have e2 : ∀ m, ‖(∫ ω, Complex.exp (W w ω * Complex.I) * Complex.exp (X ω * Complex.I) ∂P) -
      ∫ ω, Complex.exp (W (w - q m) ω * Complex.I) * Complex.exp (X ω * Complex.I) ∂P‖ ≤ ‖q m‖ := fun m => by
    rw [← integral_sub (hib2 (hWm _)) (hib2 (hWm _))]
    refine (norm_integral_le_of_norm_le (hWi (q m)) ?_).trans (integral_abs_le hW (q m))
    filter_upwards [hae m] with ω h
    rw [← h, ← sub_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; exact norm_exp_sub_le _ _
  have hq0 : Tendsto (fun m => ‖q m‖) atTop (𝓝 0) := by simpa using hq.norm
  have t1 := tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun m => norm_nonneg _) (fun m => (norm_sub_rev _ _).le.trans (e1 m)) hq0)
  have t2 := tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun m => norm_nonneg _) (fun m => (norm_sub_rev _ _).le.trans (e2 m)) hq0)
  have e3 : ∀ m, ∫ ω, Complex.exp (W (w - q m) ω * Complex.I) * Complex.exp (X ω * Complex.I) ∂P =
      (∫ ω, Complex.exp (W (w - q m) ω * Complex.I) ∂P) * ∫ ω, Complex.exp (X ω * Complex.I) ∂P := fun m =>
    (hi m).integral_fun_comp_mul_comp (f := fun a : ℝ => Complex.exp (a * Complex.I)) (g := fun a : ℝ => Complex.exp (a * Complex.I)) (hWm _).aemeasurable hX.aemeasurable
      (by fun_prop) (by fun_prop)
  simp only [e3] at t2
  exact tendsto_nhds_unique t2 (t1.mul_const _)

/-- The zero-one law. -/
theorem zero_one (hW : IsWhiteNoise P W) {T : Type*} {e : ℕ → T → WhiteNoiseIndex d} {η : ℕ → T → Ω → ℝ} (hη : ∀ n x, Measurable (η n x))
    (hηe : ∀ n x, η n x =ᵐ[P] W (e n x))
    (hdel : ∀ n x, ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ᶠ m in atTop, ∀ v ∈ Submodule.span ℝ (range fun p : {k // m ≤ k} × T => e p.1.1 p.2), |⟪e n x, v⟫| ≤ δ m * ‖v‖)
    {A : Set Ω} (hA : ∀ m, MeasurableSet[MeasurableSpace.comap (fun ω (p : {k // m ≤ k} × T) => η p.1.1 p.2 ω) MeasurableSpace.pi] A) : P A = 0 ∨ P A = 1 := by
  classical
  have := hW.isProbabilityMeasure
  have hmA : MeasurableSet A := by
    have : Measurable fun ω (p : {k // 0 ≤ k} × T) => η p.1.1 p.2 ω := measurable_pi_iff.2 fun p => hη _ _
    exact this.comap_le _ (hA 0)
  let V : ℕ → Submodule ℝ (WhiteNoiseIndex d) := fun m => (Submodule.span ℝ (range fun p : {k // m ≤ k} × T => e p.1.1 p.2)).topologicalClosure
  have hc : ∀ m, CompleteSpace (V m) := fun m => (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let q : ℕ → WhiteNoiseIndex d →L[ℝ] WhiteNoiseIndex d := fun m => (V m).starProjection
  have hq : ∀ n x, Tendsto (fun m => q m (e n x)) atTop (𝓝 0) := by
    intro n x
    obtain ⟨δ, hδ, h⟩ := hdel n x
    refine squeeze_zero_norm' (a := fun m => |δ m|) ?_ (by simpa using hδ.abs)
    filter_upwards [h] with m hm
    have h1 : ∀ v ∈ V m, |⟪e n x, v⟫| ≤ δ m * ‖v‖ := by
      have hcl : IsClosed {v : WhiteNoiseIndex d | |⟪e n x, v⟫| ≤ δ m * ‖v‖} := isClosed_le (by fun_prop) (by fun_prop)
      exact fun v hv => closure_minimal hm hcl hv
    have h2 := h1 _ ((V m).starProjection_apply_mem (e n x))
    have h3 : ⟪e n x, (V m).starProjection (e n x)⟫ = ‖(V m).starProjection (e n x)‖ ^ 2 := by
      have h4 := (V m).starProjection_inner_eq_zero (e n x) _ ((V m).starProjection_apply_mem (e n x))
      rw [inner_sub_left, sub_eq_zero] at h4
      rw [h4, real_inner_self_eq_norm_sq]
    rw [h3, abs_of_nonneg (by positivity), sq] at h2
    rcases (norm_nonneg ((V m).starProjection (e n x))).eq_or_lt with h5 | h5
    · change ‖(V m).starProjection (e n x)‖ ≤ _
      rw [← h5]; exact abs_nonneg _
    · exact (le_of_mul_le_mul_right h2 h5).trans (le_abs_self _)
  let X : Ω → ℝ := A.indicator 1
  have hX : Measurable X := measurable_one.indicator hmA
  have hind : ∀ (c : ℝ) (w : WhiteNoiseIndex d) (m : ℕ), IndepFun (W (w - q m w)) (fun ω => c * X ω) P := by
    intro c w m
    have h1 := hW.indepFun_of_ae_eq (fun _ : Unit => w - q m w) (fun p : {k // m ≤ k} × T => e p.1.1 p.2)
      (fun _ p => (V m).starProjection_inner_eq_zero w _ (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨p, rfl⟩)))
      (X := fun _ => W (w - q m w)) (Y := fun p => η p.1.1 p.2) (fun _ => ae_eq_refl _) (fun p => hηe _ _)
    obtain ⟨B, hB, hBA⟩ := hA m
    have h2 := h1.comp (φ := fun a : Unit → ℝ => a ()) (ψ := fun a : {k // m ≤ k} × T → ℝ => c * B.indicator 1 a) (measurable_pi_apply (X := fun _ : Unit => ℝ) ()) ((measurable_one.indicator hB).const_mul c)
    have h3 : (fun ω => c * X ω) = (fun a => c * B.indicator (1 : ({k // m ≤ k} × T → ℝ) → ℝ) a) ∘ fun ω (p : {k // m ≤ k} × T) => η p.1.1 p.2 ω := by
      funext ω
      simp only [X, Function.comp_apply, ← hBA]; rfl
    rw [h3]; exact h2
  have hfin : IndepFun (fun ω (i : ℕ × T) => η i.1 i.2 ω) X P := by
    refine IndepFun.process_indepFun (fun i => hη _ _) hX fun I => ?_
    have hVm : Measurable fun ω (i : I) => η i.1.1 i.1.2 ω := measurable_pi_iff.2 fun i => hη _ _
    refine (indepFun_iff_charFunDual_prod hVm.aemeasurable hX.aemeasurable).2 fun L => ?_
    let c : I → ℝ := fun i => L (fun j => if i = j then 1 else 0, 0)
    let w : WhiteNoiseIndex d := ∑ i, c i • e i.1.1 i.1.2
    have hw : ∀ᵐ ω ∂P, L (fun i : I => η i.1.1 i.1.2 ω, 0) = W w ω := by
      filter_upwards [hW.sum_smul_ae (fun i : I => e i.1.1 i.1.2) c, ae_all_iff.2 fun i : I => hηe i.1.1 i.1.2] with ω h1 h2
      have h3 := LinearMap.pi_apply_eq_sum_univ ((L.comp (.inl ℝ (I → ℝ) ℝ)).toLinearMap) (fun i : I => η i.1.1 i.1.2 ω)
      refine Eq.trans h3 (Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h1.symm)
      rw [h2 i, smul_eq_mul, mul_comm]; rfl
    have hL2 : ∀ y : ℝ, L ((0 : I → ℝ), y) = L (0, 1) * y := fun y => by
      have : ((0 : I → ℝ), y) = y • ((0 : I → ℝ), (1 : ℝ)) := by simp
      rw [this, map_smul, smul_eq_mul, mul_comm]
    have hL : ∀ (a : I → ℝ) (y : ℝ), L (a, y) = L (a, 0) + L (0, 1) * y := fun a y => by
      rw [← hL2, ← map_add]; simp
    have hqw : Tendsto (fun m => q m w) atTop (𝓝 0) := by
      have h1 : ∀ m, q m w = ∑ i, c i • q m (e i.1.1 i.1.2) := fun m => by simp only [w, map_sum, map_smul]
      simp only [h1]
      have h2 : Tendsto (fun m => ∑ i, c i • q m (e i.1.1 i.1.2)) atTop (𝓝 (∑ i : I, c i • (0 : WhiteNoiseIndex d))) :=
        tendsto_finsetSum _ fun i _ => (hq _ _).const_smul _
      simpa using h2
    have key := integral_exp_mul hW w hqw (hX.const_mul (L (0, 1))) (hind _ w)
    have hLm : ∀ (L' : StrongDual ℝ ((I → ℝ) × ℝ)), AEStronglyMeasurable (fun v => Complex.exp (L' v * Complex.I)) (P.map fun ω => ((fun i : I => η i.1.1 i.1.2 ω), X ω)) :=
      fun L' => (by fun_prop : Continuous fun v => Complex.exp (L' v * Complex.I)).aestronglyMeasurable
    rw [charFunDual_apply, charFunDual_apply, charFunDual_apply, integral_map (hVm.prodMk hX).aemeasurable (hLm L),
      integral_map hVm.aemeasurable (by fun_prop), integral_map hX.aemeasurable (by fun_prop)]
    refine Eq.trans (integral_congr_ae ?_) (key.trans (congrArg₂ _ (integral_congr_ae ?_) (integral_congr_ae ?_)))
    · filter_upwards [hw] with ω h
      rw [hL, h, ← Complex.exp_add]; congr 1; push_cast; ring
    · filter_upwards [hw] with ω h
      rw [← h]; rfl
    · refine Eventually.of_forall fun ω => ?_
      beta_reduce
      rw [← hL2]; rfl
  obtain ⟨B, hB, hBA⟩ := hA 0
  have hB' : MeasurableSet ((fun (a : ℕ × T → ℝ) (p : {k // 0 ≤ k} × T) => a (p.1.1, p.2)) ⁻¹' B) :=
    (measurable_pi_iff.2 fun p => measurable_pi_apply _ : Measurable fun (a : ℕ × T → ℝ) (p : {k // 0 ≤ k} × T) => a (p.1.1, p.2)) hB
  have h1 := hfin.measure_inter_preimage_eq_mul _ _ hB' (measurableSet_singleton (1 : ℝ))
  have h2 : X ⁻¹' {1} = A := by
    ext ω; by_cases h : ω ∈ A <;> simp [X, h]
  rw [h2, ← preimage_comp] at h1
  have h3 : ((fun (a : ℕ × T → ℝ) (p : {k // 0 ≤ k} × T) => a (p.1.1, p.2)) ∘ fun ω (i : ℕ × T) => η i.1 i.2 ω) ⁻¹' B = A := hBA
  rw [h3] at h1
  exact measure_eq_zero_or_one_of_indepSet_self ((indepSet_iff_measure_inter_eq_mul hmA hmA P).2 h1)

end NonposCharge.Proofs.S13Res
