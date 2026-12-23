import NonposCharge.Proofs.S10LocG
import NonposCharge.Proofs.S10LimC
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Theorem 10.1 (`thm:local`), ninth part: tools for the passage to the limit in (c)

`aemeasurable_of_graph`: a function `g` is almost everywhere measurable if `ψ(y) = g(x)` for almost every `(x,y)` and a measurable `ψ`. `tendsto_map`, `limit_unique`: images and uniqueness of limits of laws.
`tendsto_weighted`: convergence of `E[Φ e^{W(v)-c}]`, if all laws have the same noise marginal.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open scoped NNReal ENNReal BoundedContinuousFunction ProbabilityTheory

namespace NonposCharge.Proofs.S10Loc
open S10Lim (co measurable_co ext_of_co lawSet)

theorem aemeasurable_of_graph {A B G : Type*} [MeasurableSpace A] [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B] [MeasurableSpace G]
    [StandardBorelSpace G] {μ : Measure (A × B)} [IsFiniteMeasure μ] {ψ : B → G} (hψ : Measurable ψ) {g : A → G} (h : ∀ᵐ p ∂μ, ψ p.2 = g p.1) :
    AEMeasurable g (μ.map Prod.fst) := by
  have h1 : ∀ᵐ p ∂(μ.fst ⊗ₘ μ.condKernel), ψ p.2 = g p.1 := by rw [μ.disintegrate μ.condKernel]; exact h
  have h2 := Measure.ae_ae_of_ae_compProd h1
  have he := measurableEmbedding_embeddingReal G
  refine he.aemeasurable_comp_iff.1 ⟨fun a => ∫ b, embeddingReal G (ψ b) ∂μ.condKernel a, ?_, ?_⟩
  · have h3 : StronglyMeasurable fun p : A × B => embeddingReal G (ψ p.2) := (he.measurable.comp (hψ.comp measurable_snd)).stronglyMeasurable
    exact h3.integral_kernel_prod_right'.measurable
  · filter_upwards [h2] with a ha
    have h4 := integral_congr_ae (μ := μ.condKernel a) (f := fun b => embeddingReal G (ψ b)) (g := fun _ => embeddingReal G (g a))
      (ha.mono fun b hb => congrArg (embeddingReal G) hb)
    rw [h4, integral_const, probReal_univ, one_smul]
    rfl

variable {d : ℕ}

theorem aemeasurable_of_fam {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {F : Y → ExtMetric (Space d)} (h : AEMeasurable (fun y => (F y).fam) μ)
    (hr : ∀ᵐ y ∂μ, IsLocallyRegular (F y)) : AEMeasurable F μ := by
  classical
  obtain ⟨B, hB, hBm, hB0⟩ := exists_measurable_superset_of_null (ae_iff.1 (h.ae_eq_mk.and hr))
  refine ⟨fun y => if y ∈ B then pathMet 1 0 else F y, measurable_extMetric_of_regular (fun y => ?_) ?_, ?_⟩
  · by_cases hy : y ∈ B
    · rw [ite_eq_left hy]; exact pathMet_isLocallyRegular 1 0
    · rw [ite_eq_right hy]; exact (not_not.1 fun h' => hy (hB h')).2
  · have h1 : (fun y => (if y ∈ B then pathMet 1 0 else F y).fam) = fun y => if y ∈ B then (pathMet 1 0).fam else h.mk _ y := by
      funext y
      by_cases hy : y ∈ B
      · rw [ite_eq_left hy, ite_eq_left hy]
      · rw [ite_eq_right hy, ite_eq_right hy]; exact (not_not.1 fun h' => hy (hB h')).1
    rw [h1]
    exact Measurable.ite hBm measurable_const h.measurable_mk
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hB0] with y hy
    rw [ite_eq_right hy]

/-- Images of laws under continuous maps of the second component. -/
theorem tendsto_map {E E' : Type*} [TopologicalSpace E] [MeasurableSpace E] [TopologicalSpace E'] [MeasurableSpace E'] [OpensMeasurableSpace E']
    {μ : ℕ → NoiseLaw d E} {ν : NoiseLaw d E} (h : Tendsto μ atTop (𝓝 ν)) {g : E → E'} (hg : Continuous g) (hgm : Measurable g) :
    Tendsto (fun n => (⟨(μ n).toMeasure.map (Prod.map id g)⟩ : NoiseLaw d E')) atTop (𝓝 ⟨ν.toMeasure.map (Prod.map id g)⟩) := by
  refine noiseLaw_tendsto_iff.2 fun m v Φ => ?_
  have hG : Measurable (Prod.map id g : Noise d × E → Noise d × E') := measurable_id.prodMap hgm
  have hΦ : Measurable fun p : Noise d × E' => Φ (fun i => p.1 (v i), p.2) := Φ.continuous.measurable.comp (measurable_co v)
  have h1 := noiseLaw_tendsto_iff.1 h m v (Φ.compContinuous ⟨Prod.map id g, continuous_id.prodMap hg⟩)
  have e : ∀ ρ : Measure (Noise d × E), ∫ p, Φ (fun i => p.1 (v i), p.2) ∂ρ.map (Prod.map id g) =
      ∫ p, Φ.compContinuous ⟨Prod.map id g, continuous_id.prodMap hg⟩ (fun i => p.1 (v i), p.2) ∂ρ := fun ρ =>
    integral_map hG.aemeasurable hΦ.aestronglyMeasurable
  simp only [e]
  exact h1

section Compact

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [BorelSpace X]

theorem ext_of_integrals {μ ν : Measure (Noise d × X)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (m : ℕ) (v : Fin m → WhiteNoiseIndex d) (Φ : (Fin m → ℝ) × X →ᵇ ℝ), ∫ p, Φ (co v p) ∂μ = ∫ p, Φ (co v p) ∂ν) : μ = ν := by
  have := S10Lim.secondCountable_of_compact X
  refine ext_of_co fun m v => ext_of_forall_integral_eq_of_IsFiniteMeasure fun Φ => ?_
  rw [integral_map (measurable_co v).aemeasurable Φ.continuous.aestronglyMeasurable,
    integral_map (measurable_co v).aemeasurable Φ.continuous.aestronglyMeasurable]
  exact h m v Φ

theorem limit_unique {μ : ℕ → NoiseLaw d X} {ν ν' : NoiseLaw d X} [IsFiniteMeasure ν.toMeasure] [IsFiniteMeasure ν'.toMeasure]
    (h : Tendsto μ atTop (𝓝 ν)) (h' : Tendsto μ atTop (𝓝 ν')) : ν.toMeasure = ν'.toMeasure :=
  ext_of_integrals fun m v Φ => tendsto_nhds_unique (noiseLaw_tendsto_iff.1 h m v Φ) (noiseLaw_tendsto_iff.1 h' m v Φ)

/-- The error of the truncation of the density. -/
theorem truncate_le {γ : Measure (Noise d)} {ρ : NoiseLaw d X} (hρ : ρ ∈ lawSet γ X) {D : Noise d → ℝ} (hD : Measurable D)
    (hint : Integrable D γ) (h0 : ∀ w, 0 ≤ D w) (R : ℕ) {m : ℕ} (u : Fin m → WhiteNoiseIndex d) (Φ : (Fin m → ℝ) × X →ᵇ ℝ) :
    |∫ p, Φ (co u p) * D p.1 ∂ρ.toMeasure - ∫ p, Φ (co u p) * min (D p.1) R ∂ρ.toMeasure| ≤ ‖Φ‖ * ∫ w, (D w - min (D w) R) ∂γ := by
  have := S10Lim.secondCountable_of_compact X
  have hΦ : Measurable fun p : Noise d × X => Φ (co u p) := Φ.continuous.measurable.comp (measurable_co u)
  have hmarg : ρ.toMeasure.map Prod.fst = γ := hρ
  have hm : Measurable fun w => min (D w) R := hD.min measurable_const
  have hint' : Integrable (fun w => min (D w) R) γ := hint.mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun w => by rw [Real.norm_eq_abs, abs_of_nonneg (le_min (h0 w) (Nat.cast_nonneg R))]; exact min_le_left _ _)
  have lift : ∀ {f : Noise d → ℝ}, Measurable f → Integrable f γ → Integrable (fun p : Noise d × X => f p.1) ρ.toMeasure := fun {f} hf hi => by
    rw [← hmarg] at hi
    exact hi.comp_measurable measurable_fst
  have hbd : ∀ {f : Noise d → ℝ}, Measurable f → Integrable f γ → Integrable (fun p : Noise d × X => Φ (co u p) * f p.1) ρ.toMeasure := fun {f} hf hi =>
    (lift hf hi).bdd_mul hΦ.aestronglyMeasurable (c := ‖Φ‖) (Eventually.of_forall fun p => Φ.norm_coe_le_norm _)
  rw [← integral_sub (hbd hD hint) (hbd hm hint'), ← Real.norm_eq_abs]
  have hi := (lift (hD.sub hm) (hint.sub hint')).const_mul ‖Φ‖
  have h1 : ∫ w, (D w - min (D w) R) ∂γ = ∫ p, (D p.1 - min (D p.1) R) ∂ρ.toMeasure := by
    rw [← hmarg]; exact integral_map measurable_fst.aemeasurable (hD.sub hm).aestronglyMeasurable
  rw [h1, ← integral_const_mul]
  refine norm_integral_le_of_norm_le hi (Eventually.of_forall fun p => ?_)
  have h2 : 0 ≤ D p.1 - min (D p.1) R := sub_nonneg.2 (min_le_left _ _)
  rw [← mul_sub, norm_mul, Real.norm_of_nonneg h2]
  exact mul_le_mul_of_nonneg_right (Φ.norm_coe_le_norm _) h2

theorem truncate_tendsto {γ : Measure (Noise d)} {D : Noise d → ℝ} (hD : Measurable D) (hint : Integrable D γ) (h0 : ∀ w, 0 ≤ D w) :
    Tendsto (fun R : ℕ => ∫ w, (D w - min (D w) R) ∂γ) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (μ := γ) (F := fun (R : ℕ) w => D w - min (D w) R) (f := fun _ => 0) D
    (fun R => (hD.sub (hD.min measurable_const)).aestronglyMeasurable) hint (fun R => Eventually.of_forall fun w => by
      rw [Real.norm_of_nonneg (sub_nonneg.2 (min_le_left _ _))]
      linarith [le_min (h0 w) (Nat.cast_nonneg R : (0 : ℝ) ≤ R)]) (Eventually.of_forall fun w => ?_)
  · simpa using h
  · obtain ⟨N, hN⟩ := exists_nat_ge (D w)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with R hR
    rw [min_eq_left (hN.trans (by exact_mod_cast hR)), sub_self]

/-- `E[Φ(W(u₁),…,W(u_m),X_n) e^{W(v)-c}]` converges. -/
theorem tendsto_weighted {γ : Measure (Noise d)} [IsProbabilityMeasure γ] {μ : ℕ → NoiseLaw d X} {ν : NoiseLaw d X} (hμ : ∀ n, μ n ∈ lawSet γ X)
    (h : Tendsto μ atTop (𝓝 ν)) (v : WhiteNoiseIndex d) (c : ℝ) (hint : Integrable (fun w : Noise d => Real.exp (w v - c)) γ) {m : ℕ}
    (u : Fin m → WhiteNoiseIndex d) (Φ : (Fin m → ℝ) × X →ᵇ ℝ) :
    Tendsto (fun n => ∫ p, Φ (co u p) * Real.exp (p.1 v - c) ∂(μ n).toMeasure) atTop (𝓝 (∫ p, Φ (co u p) * Real.exp (p.1 v - c) ∂ν.toMeasure)) := by
  have hν : ν ∈ lawSet γ X := S10Lim.mem_lawSet_of_tendsto hμ h
  have hv : Measurable fun w : Noise d => w v := measurable_pi_apply v
  have hD : Measurable fun w : Noise d => Real.exp (w v - c) := Real.measurable_exp.comp (hv.sub measurable_const)
  have h0 : ∀ w : Noise d, 0 ≤ Real.exp (w v - c) := fun w => (Real.exp_pos _).le
  have htr : ∀ R : ℕ, Tendsto (fun n => ∫ p, Φ (co u p) * min (Real.exp (p.1 v - c)) R ∂(μ n).toMeasure) atTop
      (𝓝 (∫ p, Φ (co u p) * min (Real.exp (p.1 v - c)) R ∂ν.toMeasure)) := fun R => by
    let Φ' : (Fin (m + 1) → ℝ) × X →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun q => Φ (fun i => q.1 i.succ, q.2) * min (Real.exp (q.1 0 - c)) R) (by fun_prop) (‖Φ‖ * R) fun q => by
        rw [norm_mul, Real.norm_of_nonneg (le_min (Real.exp_pos _).le (Nat.cast_nonneg R))]
        exact mul_le_mul (Φ.norm_coe_le_norm _) (min_le_right _ _) (le_min (Real.exp_pos _).le (Nat.cast_nonneg R)) (norm_nonneg _)
    exact noiseLaw_tendsto_iff.1 h (m + 1) (Fin.cons v u) Φ'
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  have h2 := (truncate_tendsto hD hint h0).const_mul ‖Φ‖
  rw [mul_zero] at h2
  obtain ⟨R, hR⟩ := (h2.eventually (gt_mem_nhds (by positivity : 0 < ε / 3))).exists
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (htr R) (ε / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h3 := abs_le.1 ((truncate_le (hμ n) hD hint h0 R u Φ).trans hR.le)
  have h4 := abs_le.1 ((truncate_le hν hD hint h0 R u Φ).trans hR.le)
  have h5 := hN n hn
  rw [Real.dist_eq] at h5 ⊢
  have h6 := abs_lt.1 h5
  exact abs_lt.2 ⟨by linarith [h3.1, h4.2, h6.1], by linarith [h3.2, h4.1, h6.2]⟩

end Compact

end NonposCharge.Proofs.S10Loc
