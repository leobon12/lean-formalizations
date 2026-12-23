import NonposCharge.Proofs.S10LocJ

/-!
# Theorem 12.4 (`thm:localconv`), first part: limits of laws tested with bounded functions of the noise

`X` is a compact metrizable space, `γ` the law of the noise (`IsCoded`).
* `exists_cylinder`: bounded measurable functions of the noise are close in `L¹(γ)` to bounded continuous functions of finitely many values.
* `tendsto_stable`: if the laws of `(W,X_n)` converge, then `E[A(W)Ψ(X_n)]` converges for all bounded measurable `A`.
* `tendsto_of_products`: laws of `(W,X,Y)` converge if the integrals of the products `A(W)Ψ₁(X)Ψ₂(Y)` converge.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal BoundedContinuousFunction

namespace NonposCharge.Proofs.Loc12
open S10Lim

variable {d : ℕ}

/-- The point with the first `m` coordinates of `y`, and `0` for the others. -/
def cut (m : ℕ) (y : Fin m → ℝ) : ℕ → ℝ := fun i => if h : i < m then y ⟨i, h⟩ else 0

theorem continuous_cut (m : ℕ) : Continuous (cut m) := continuous_pi fun i => by
  by_cases h : i < m
  · simpa only [cut, dite_eq_left h] using continuous_apply (⟨i, h⟩ : Fin m)
  · simpa only [cut, dite_eq_right h] using continuous_const

theorem tendsto_cut (y : ℕ → ℝ) : Tendsto (fun m => cut m fun i => y i) atTop (𝓝 y) := tendsto_pi_nhds.2 fun i =>
  tendsto_const_nhds.congr' ((eventually_gt_atTop i).mono fun m hm => by simp only [cut, dite_eq_left hm])

/-- A measurable function of the noise is a function of the coordinates. -/
theorem ae_recon_eq {γ : Measure (Noise d)} {u : ℕ → WhiteNoiseIndex d} {N : WhiteNoiseIndex d → ℕ → ℕ}
    (hc : IsCoded γ u N) {A : Noise d → ℝ} (hA : Measurable A) : ∀ᵐ w ∂γ, A (recon N (rest u w)) = A w := by
  have key : ∀ s : Set (Noise d), MeasurableSet s → ∀ᵐ w ∂γ, (recon N (rest u w) ∈ s ↔ w ∈ s) := by
    intro s hs
    rw [MeasurableSpace.pi_eq_generateFrom_projections] at hs
    induction s, hs using MeasurableSpace.generateFrom_induction with
    | hC t ht _ =>
      obtain ⟨v, B, -, rfl⟩ := ht
      filter_upwards [hc.ae_recon v] with w hw
      simp only [mem_preimage, Function.eval, hw]
    | empty => exact Eventually.of_forall fun w => Iff.rfl
    | compl t _ ih => exact ih.mono fun w hw => not_congr hw
    | iUnion f _ ih =>
      filter_upwards [ae_all_iff.2 ih] with w hw
      simp only [mem_iUnion, hw]
  have h1 : ∀ᵐ w ∂γ, ∀ q : ℚ, (A (recon N (rest u w)) < q ↔ A w < q) := ae_all_iff.2 fun q => key _ (hA measurableSet_Iio)
  filter_upwards [h1] with w hw
  refine le_antisymm (le_of_not_gt fun h => ?_) (le_of_not_gt fun h => ?_)
  · obtain ⟨q, h2, h3⟩ := exists_rat_btwn h
    exact absurd ((hw q).2 h2) (not_lt.2 h3.le)
  · obtain ⟨q, h2, h3⟩ := exists_rat_btwn h
    exact absurd ((hw q).1 h2) (not_lt.2 h3.le)

theorem exists_cylinder {γ : Measure (Noise d)} [IsProbabilityMeasure γ] {u : ℕ → WhiteNoiseIndex d} {N : WhiteNoiseIndex d → ℕ → ℕ}
    (hc : IsCoded γ u N) {A : Noise d → ℝ} (hA : Measurable A) {B : ℝ} (hB : ∀ w, |A w| ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (g : (Fin m → ℝ) →ᵇ ℝ), ∫ w, |A w - g fun i => w (u i)| ∂γ ≤ ε := by
  have hγ : IsProbabilityMeasure (γ.map (rest u)) := (Measure.isProbabilityMeasure_map_iff (measurable_rest u).aemeasurable).2 inferInstance
  have hA' : Measurable fun y => A (recon N y) := hA.comp (measurable_recon N)
  have hi : Integrable (fun y => A (recon N y)) (γ.map (rest u)) := Integrable.of_bound hA'.aestronglyMeasurable B
    (Eventually.of_forall fun y => hB _)
  obtain ⟨G, hG, -⟩ := hi.exists_boundedContinuous_integral_sub_le (half_pos hε)
  have hcm : ∀ m, Continuous fun y : ℕ → ℝ => cut m fun i => y i := fun m =>
    (continuous_cut m).comp (continuous_pi fun i => continuous_apply (i : ℕ))
  have h1 : Tendsto (fun m : ℕ => ∫ y, |G y - G (cut m fun i => y i)| ∂γ.map (rest u)) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := γ.map (rest u)) (F := fun (m : ℕ) y => |G y - G (cut m fun i => y i)|) (f := fun _ => 0)
      (fun _ => 2 * ‖G‖) (fun m => (G.continuous.sub (G.continuous.comp (hcm m))).abs.aestronglyMeasurable) (integrable_const _)
      (fun m => Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_abs, ← Real.norm_eq_abs, two_mul]
        exact (norm_sub_le _ _).trans (add_le_add (G.norm_coe_le_norm _) (G.norm_coe_le_norm _)))
      (Eventually.of_forall fun y => by
        have h2 := ((G.continuous.tendsto y).comp (tendsto_cut y)).const_sub (G y)
        rw [sub_self] at h2
        simpa using h2.abs)
    simpa using h
  obtain ⟨m, hm⟩ := (h1.eventually (gt_mem_nhds (half_pos hε))).exists
  let g : (Fin m → ℝ) →ᵇ ℝ := G.compContinuous ⟨cut m, continuous_cut m⟩
  refine ⟨m, g, ?_⟩
  have hgm : Measurable fun y : ℕ → ℝ => |A (recon N y) - G (cut m fun i => y i)| :=
    (hA'.sub (G.continuous.comp (hcm m)).measurable).abs
  have h3 : ∫ w, |A w - g fun i => w (u i)| ∂γ = ∫ y, |A (recon N y) - G (cut m fun i => y i)| ∂γ.map (rest u) := by
    rw [integral_map (measurable_rest u).aemeasurable hgm.aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [ae_recon_eq hc hA] with w hw
    rw [hw]; rfl
  have hi1 : Integrable (fun y => |A (recon N y) - G y|) (γ.map (rest u)) := (hi.sub (G.integrable _)).abs
  have hi2 : Integrable (fun y => |G y - G (cut m fun i => y i)|) (γ.map (rest u)) :=
    ((G.integrable _).sub ((G.compContinuous ⟨_, hcm m⟩).integrable _)).abs
  rw [h3]
  calc _ ≤ ∫ y, (|A (recon N y) - G y| + |G y - G (cut m fun i => y i)|) ∂γ.map (rest u) :=
        integral_mono_of_nonneg (Eventually.of_forall fun y => abs_nonneg _) (hi1.add hi2) (Eventually.of_forall fun y => abs_sub_le _ _ _)
    _ = _ := integral_add hi1 hi2
    _ ≤ ε / 2 + ε / 2 := add_le_add (by simpa only [Real.norm_eq_abs] using hG) hm.le
    _ = ε := add_halves ε

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [BorelSpace X]

theorem tendsto_stable {γ : Measure (Noise d)} [IsProbabilityMeasure γ] {u : ℕ → WhiteNoiseIndex d} {N : WhiteNoiseIndex d → ℕ → ℕ}
    (hc : IsCoded γ u N) {μ : ℕ → NoiseLaw d X} {ν : NoiseLaw d X} (hμ : ∀ n, μ n ∈ lawSet γ X) (h : Tendsto μ atTop (𝓝 ν))
    {A : Noise d → ℝ} (hA : Measurable A) {B : ℝ} (hB : ∀ w, |A w| ≤ B) (Ψ : X →ᵇ ℝ) :
    Tendsto (fun n => ∫ p, A p.1 * Ψ p.2 ∂(μ n).toMeasure) atTop (𝓝 (∫ p, A p.1 * Ψ p.2 ∂ν.toMeasure)) := by
  have := secondCountable_of_compact X
  have hν : ν ∈ lawSet γ X := mem_lawSet_of_tendsto hμ h
  have hAB : ∀ w, ‖A w‖ ≤ B := hB
  have key : ∀ (m : ℕ) (g : (Fin m → ℝ) →ᵇ ℝ), ∀ ρ ∈ lawSet γ X,
      |∫ p, A p.1 * Ψ p.2 ∂ρ.toMeasure - ∫ p, g (fun i => p.1 (u i)) * Ψ p.2 ∂ρ.toMeasure| ≤ ‖Ψ‖ * ∫ w, |A w - g fun i => w (u i)| ∂γ := by
    intro m g ρ hρ
    have := isProbabilityMeasure_of_mem hρ
    have hmarg : ρ.toMeasure.map Prod.fst = γ := hρ
    have hgm : Measurable fun w : Noise d => g fun i => w (u i) := g.continuous.measurable.comp (measurable_pi_iff.2 fun i => measurable_pi_apply (u i))
    have hΨ : Measurable fun p : Noise d × X => Ψ p.2 := Ψ.continuous.measurable.comp measurable_snd
    have hi1 : Integrable (fun p : Noise d × X => A p.1 * Ψ p.2) ρ.toMeasure :=
      Integrable.of_bound ((hA.comp measurable_fst).mul hΨ).aestronglyMeasurable (B * ‖Ψ‖) (Eventually.of_forall fun p => by
        rw [norm_mul]; exact mul_le_mul (hAB _) (Ψ.norm_coe_le_norm _) (norm_nonneg _) ((norm_nonneg _).trans (hAB p.1)))
    have hi2 : Integrable (fun p : Noise d × X => g (fun i => p.1 (u i)) * Ψ p.2) ρ.toMeasure :=
      Integrable.of_bound ((hgm.comp measurable_fst).mul hΨ).aestronglyMeasurable (‖g‖ * ‖Ψ‖) (Eventually.of_forall fun p => by
        rw [norm_mul]; exact mul_le_mul (g.norm_coe_le_norm _) (Ψ.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _))
    have hdm : Measurable fun w : Noise d => |A w - g fun i => w (u i)| := (hA.sub hgm).abs
    have hi3 : Integrable (fun p : Noise d × X => |A p.1 - g fun i => p.1 (u i)|) ρ.toMeasure :=
      Integrable.of_bound (hdm.comp measurable_fst).aestronglyMeasurable (B + ‖g‖) (Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_abs]; exact (norm_sub_le _ _).trans (add_le_add (hAB _) (g.norm_coe_le_norm _)))
    have h1 : ∫ w, |A w - g fun i => w (u i)| ∂γ = ∫ p, |A p.1 - g fun i => p.1 (u i)| ∂ρ.toMeasure := by
      rw [← hmarg]; exact integral_map measurable_fst.aemeasurable hdm.aestronglyMeasurable
    rw [← integral_sub hi1 hi2, h1, ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hi3.const_mul _) (Eventually.of_forall fun p => ?_)
    rw [← sub_mul, norm_mul, mul_comm, Real.norm_eq_abs (A p.1 - _)]
    exact mul_le_mul_of_nonneg_right (Ψ.norm_coe_le_norm _) (abs_nonneg _)
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨m, g, hg⟩ := exists_cylinder hc hA hB (by positivity : 0 < ε / (3 * (‖Ψ‖ + 1)))
  have hsm : ‖Ψ‖ * ∫ w, |A w - g fun i => w (u i)| ∂γ ≤ ε / 3 := by
    calc _ ≤ (‖Ψ‖ + 1) * (ε / (3 * (‖Ψ‖ + 1))) := mul_le_mul (by linarith) hg (integral_nonneg fun w => abs_nonneg _) (by positivity)
      _ = ε / 3 := by field_simp
  have hΦ := noiseLaw_tendsto_iff.1 h m (fun i => u i)
    (g.compContinuous ⟨Prod.fst, continuous_fst⟩ * Ψ.compContinuous ⟨Prod.snd, continuous_snd⟩)
  obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.1 hΦ (ε / 3) (by positivity)
  refine ⟨n₀, fun n hn => ?_⟩
  have h2 := abs_le.1 ((key m g _ (hμ n)).trans hsm)
  have h3 := abs_le.1 ((key m g _ hν).trans hsm)
  have h4 := hn₀ n hn
  rw [Real.dist_eq] at h4 ⊢
  have h5 := abs_lt.1 h4
  simp only [BoundedContinuousFunction.coe_mul, Pi.mul_apply, BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk] at h5
  exact abs_lt.2 ⟨by linarith [h2.1, h3.2, h5.1], by linarith [h2.2, h3.1, h5.2]⟩

theorem ext_of_products {μ ν : Measure (Noise d × X × X)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ A : Noise d → ℝ, Measurable A → (∃ B, ∀ w, |A w| ≤ B) → ∀ Ψ₁ Ψ₂ : X →ᵇ ℝ,
      ∫ p, A p.1 * (Ψ₁ p.2.1 * Ψ₂ p.2.2) ∂μ = ∫ p, A p.1 * (Ψ₁ p.2.1 * Ψ₂ p.2.2) ∂ν) : μ = ν := by
  have := secondCountable_of_compact X
  refine ext_of_co fun m v => ?_
  let e : (Fin 2 → X) ≃ᵐ X × X := MeasurableEquiv.finTwoArrow
  let F : Noise d × X × X → (Fin m → ℝ) × (Fin 2 → X) := fun p => (fun i => p.1 (v i), e.symm p.2)
  have hF : Measurable F := (measurable_pi_iff.2 fun i => (measurable_pi_apply (v i)).comp measurable_fst).prodMk (e.symm.measurable.comp measurable_snd)
  have hb : Measurable (Prod.map id e : (Fin m → ℝ) × (Fin 2 → X) → (Fin m → ℝ) × X × X) := measurable_id.prodMap e.measurable
  have hco : (co v : Noise d × X × X → _) = Prod.map id e ∘ F := funext fun p => Prod.ext rfl (e.apply_symm_apply p.2).symm
  rw [hco, ← Measure.map_map hb hF, ← Measure.map_map hb hF]
  congr 1
  refine Measure.ext_of_integral_prod_mul_prod_boundedContinuousFunction fun f g => ?_
  have hm : Measurable fun q : (Fin m → ℝ) × (Fin 2 → X) => (∏ i, f i (q.1 i)) * ∏ j, g j (q.2 j) :=
    (Finset.measurable_prod _ fun i _ => (f i).continuous.measurable.comp ((measurable_pi_apply i).comp measurable_fst)).mul
      (Finset.measurable_prod _ fun i _ => (g i).continuous.measurable.comp ((measurable_pi_apply i).comp measurable_snd))
  rw [integral_map hF.aemeasurable hm.aestronglyMeasurable, integral_map hF.aemeasurable hm.aestronglyMeasurable]
  have h1 := h (fun w => ∏ i, f i (w (v i))) (Finset.measurable_prod _ fun i _ => (f i).continuous.measurable.comp (measurable_pi_apply (v i)))
    ⟨∏ i, ‖f i‖, fun w => by
      rw [Finset.abs_prod]
      gcongr with i _
      exact (f i).norm_coe_le_norm _⟩ (g 0) (g 1)
  simp only [Fin.prod_univ_two]
  exact h1

theorem tendsto_of_products {γ : Measure (Noise d)} [IsProbabilityMeasure γ] {u : ℕ → WhiteNoiseIndex d} {N : WhiteNoiseIndex d → ℕ → ℕ}
    (hc : IsCoded γ u N) {μ : ℕ → NoiseLaw d (X × X)} {ν : NoiseLaw d (X × X)} (hμ : ∀ n, μ n ∈ lawSet γ (X × X)) (hν : ν ∈ lawSet γ (X × X))
    (h : ∀ A : Noise d → ℝ, Measurable A → (∃ B, ∀ w, |A w| ≤ B) → ∀ Ψ₁ Ψ₂ : X →ᵇ ℝ,
      Tendsto (fun n => ∫ p, A p.1 * (Ψ₁ p.2.1 * Ψ₂ p.2.2) ∂(μ n).toMeasure) atTop (𝓝 (∫ p, A p.1 * (Ψ₁ p.2.1 * Ψ₂ p.2.2) ∂ν.toMeasure))) :
    Tendsto μ atTop (𝓝 ν) := by
  have := secondCountable_of_compact X
  have := (lawSet_compact_metrizable (X := X × X) hc).1
  have := (lawSet_compact_metrizable (X := X × X) hc).2
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ρ, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq fun n => (⟨μ (ns n), hμ _⟩ : lawSet γ (X × X))
  have h1 : Tendsto (fun n => μ (ns (φ n))) atTop (𝓝 ρ.1) := (continuous_subtype_val.tendsto ρ).comp hlim
  have := isProbabilityMeasure_of_mem ρ.2
  have := isProbabilityMeasure_of_mem hν
  have e : ρ.1 = ν := NoiseLaw.ext (ext_of_products fun A hA hB Ψ₁ Ψ₂ => by
    obtain ⟨B, hB'⟩ := hB
    let Ψ : X × X →ᵇ ℝ := Ψ₁.compContinuous ⟨Prod.fst, continuous_fst⟩ * Ψ₂.compContinuous ⟨Prod.snd, continuous_snd⟩
    exact tendsto_nhds_unique (tendsto_stable hc (fun n => hμ _) h1 hA hB' Ψ) ((h A hA ⟨B, hB'⟩ Ψ₁ Ψ₂).comp (hns.comp hφ.tendsto_atTop)))
  exact ⟨φ, e ▸ h1⟩

end NonposCharge.Proofs.Loc12
