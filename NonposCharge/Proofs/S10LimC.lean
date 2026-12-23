import NonposCharge.Proofs.S10LimB
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Lemma 10.12, third part: the space of laws with a fixed noise marginal is compact and metrizable

`continuous_integral_of_approx`: for measures on `(ℕ → ℝ) × X` with a fixed first marginal, `m ↦ ∫ Φ(r(y),x) dm` is continuous for a function `r` which is only an almost sure limit of continuous functions:
the error of the approximation is bounded by an integral with respect to the marginal. So `dec` is continuous on the compact set `codeSet`, and it is a homeomorphism onto `lawSet γ X`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal BoundedContinuousFunction

namespace NonposCharge.Proofs.S10Lim

variable {d : ℕ} {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [BorelSpace X]

omit [MeasurableSpace X] [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [BorelSpace X] in
theorem continuous_norm_sub {A E : Type*} [TopologicalSpace A] [SeminormedAddCommGroup E] {G : A → E} (hG : Continuous G) :
    Continuous fun q : A × A => ‖G q.1 - G q.2‖ := ((hG.comp continuous_fst).sub (hG.comp continuous_snd)).norm

omit [MeasurableSpace X] [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [BorelSpace X] in
theorem tendsto_integral_norm_sub {E : Type*} [SeminormedAddCommGroup E] {γ' : Measure (ℕ → ℝ)} [IsProbabilityMeasure γ'] {n : ℕ}
    {r : (ℕ → ℝ) → Fin n → ℝ} (hr : Measurable r) {c : ℕ → (ℕ → ℝ) → Fin n → ℝ} (hc : ∀ k, Continuous (c k))
    (hrc : ∀ᵐ y ∂γ', Tendsto (fun k => c k y) atTop (𝓝 (r y))) {G : (Fin n → ℝ) → E} (hG : Continuous G) {B : ℝ} (hB : ∀ a, ‖G a‖ ≤ B) :
    (∀ k, Measurable fun y => ‖G (r y) - G (c k y)‖) ∧ (∀ k y, ‖(‖G (r y) - G (c k y)‖)‖ ≤ 2 * B) ∧
      Tendsto (fun k => ∫ y, ‖G (r y) - G (c k y)‖ ∂γ') atTop (𝓝 0) := by
  have hn := continuous_norm_sub hG
  have hgm : ∀ k, Measurable fun y => ‖G (r y) - G (c k y)‖ := fun k => hn.measurable.comp (hr.prodMk (hc k).measurable)
  have hgb : ∀ k y, ‖(‖G (r y) - G (c k y)‖)‖ ≤ 2 * B := fun k y => by
    rw [norm_norm]
    exact (norm_sub_le _ _).trans (by linarith [hB (r y), hB (c k y)])
  refine ⟨hgm, hgb, ?_⟩
  have h1 := tendsto_integral_of_dominated_convergence (μ := γ') (F := fun k y => ‖G (r y) - G (c k y)‖) (f := fun _ => (0 : ℝ))
    (fun _ => 2 * B) (fun k => (hgm k).aestronglyMeasurable) (integrable_const _) (fun k => ae_of_all _ (hgb k)) ?_
  · rwa [integral_zero] at h1
  filter_upwards [hrc] with y hy
  have h3 := (hn.tendsto (r y, r y)).comp ((tendsto_const_nhds (x := r y)).prodMk_nhds hy)
  rw [sub_self, norm_zero] at h3
  exact h3

omit [MeasurableSpace X] [MetrizableSpace X] [BorelSpace X] in
/-- The error of the approximation, uniformly in `x ∈ X`. -/
theorem exists_error {γ' : Measure (ℕ → ℝ)} [IsProbabilityMeasure γ'] {n : ℕ} {r : (ℕ → ℝ) → Fin n → ℝ} (hr : Measurable r)
    {c : ℕ → (ℕ → ℝ) → Fin n → ℝ} (hc : ∀ k, Continuous (c k)) (hrc : ∀ᵐ y ∂γ', Tendsto (fun k => c k y) atTop (𝓝 (r y)))
    (Φ : (Fin n → ℝ) × X →ᵇ ℝ) : ∃ g : ℕ → (ℕ → ℝ) → ℝ, (∀ k, Measurable (g k)) ∧ (∀ k y, ‖g k y‖ ≤ 2 * ‖Φ‖) ∧
      (∀ k y x, ‖Φ (r y, x) - Φ (c k y, x)‖ ≤ g k y) ∧ Tendsto (fun k => ∫ y, g k y ∂γ') atTop (𝓝 0) := by
  obtain ⟨F, hF⟩ : ∃ F : C(Fin n → ℝ, C(X, ℝ)), ∀ a x, F a x = Φ (a, x) := ⟨ContinuousMap.curry Φ.toContinuousMap, fun _ _ => rfl⟩
  have hFb : ∀ a, ‖F a‖ ≤ ‖Φ‖ := fun a => (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x => by
    rw [hF]; exact Φ.norm_coe_le_norm (a, x)
  obtain ⟨h1, h2, h3⟩ := tendsto_integral_norm_sub hr hc hrc F.continuous hFb
  refine ⟨_, h1, h2, fun k y x => ?_, h3⟩
  rw [← hF, ← hF]
  exact (F (r y) - F (c k y)).norm_coe_le_norm x

theorem continuous_integral_of_approx {γ' : Measure (ℕ → ℝ)} [IsProbabilityMeasure γ'] {S : Set (ProbabilityMeasure ((ℕ → ℝ) × X))}
    (hS : ∀ m ∈ S, (m : Measure ((ℕ → ℝ) × X)).map Prod.fst = γ') {n : ℕ} {r : (ℕ → ℝ) → Fin n → ℝ} (hr : Measurable r)
    {c : ℕ → (ℕ → ℝ) → Fin n → ℝ} (hc : ∀ k, Continuous (c k)) (hrc : ∀ᵐ y ∂γ', Tendsto (fun k => c k y) atTop (𝓝 (r y)))
    (Φ : (Fin n → ℝ) × X →ᵇ ℝ) : Continuous fun m : S => ∫ p, Φ (r p.1, p.2) ∂(m.1 : Measure ((ℕ → ℝ) × X)) := by
  have := secondCountable_of_compact X
  obtain ⟨g, hgm, hgb, hg, hlim⟩ := exists_error hr hc hrc Φ
  have hGc : ∀ k, Continuous fun m : S => ∫ p, Φ (c k p.1, p.2) ∂(m.1 : Measure ((ℕ → ℝ) × X)) := fun k =>
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction (Φ.compContinuous ⟨fun p : (ℕ → ℝ) × X => (c k p.1, p.2),
      ((hc k).comp continuous_fst).prodMk continuous_snd⟩)).comp continuous_subtype_val
  refine TendstoUniformly.continuous (p := atTop) (F := fun k (m : S) => ∫ p, Φ (c k p.1, p.2) ∂(m.1 : Measure ((ℕ → ℝ) × X))) ?_
    (Frequently.of_forall hGc)
  refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with k hk m
  refine lt_of_le_of_lt ?_ hk
  have hmr : Measurable fun p : (ℕ → ℝ) × X => (r p.1, p.2) := (hr.comp measurable_fst).prodMk measurable_snd
  have hmc : Measurable fun p : (ℕ → ℝ) × X => (c k p.1, p.2) := ((hc k).measurable.comp measurable_fst).prodMk measurable_snd
  have hi : ∀ q : (ℕ → ℝ) × X → (Fin n → ℝ) × X, Measurable q → Integrable (fun p => Φ (q p)) (m.1 : Measure ((ℕ → ℝ) × X)) := fun q hq =>
    Integrable.of_bound (Φ.continuous.measurable.comp hq).aestronglyMeasurable ‖Φ‖ (ae_of_all _ fun p => Φ.norm_coe_le_norm _)
  rw [Real.dist_eq, ← integral_sub (hi _ hmr) (hi _ hmc), ← Real.norm_eq_abs, ← hS m.1 m.2,
    integral_map measurable_fst.aemeasurable (hgm k).aestronglyMeasurable]
  refine norm_integral_le_of_norm_le (Integrable.of_bound ((hgm k).comp measurable_fst).aestronglyMeasurable (2 * ‖Φ‖)
    (ae_of_all _ fun p => hgb k p.1)) (ae_of_all _ fun p => hg k p.1 p.2)

variable {γ : Measure (Noise d)} {u : ℕ → WhiteNoiseIndex d} {N : WhiteNoiseIndex d → ℕ → ℕ}

/-- The map `dec` is continuous on `codeSet`. -/
theorem continuous_dec [IsProbabilityMeasure γ] (h : IsCoded γ u N) : Continuous fun m : codeSet γ u X => dec N m.1 := by
  have := secondCountable_of_compact X
  refine continuous_iInf_rng.2 fun m => continuous_iInf_rng.2 fun v => continuous_iInf_rng.2 fun Φ => continuous_induced_rng.2 ?_
  have h1 := continuous_integral_of_approx (S := codeSet γ u X) (fun _ hm => hm) (r := fun y i => recon N y (v i))
    (measurable_pi_iff.2 fun i => (measurable_pi_apply (v i)).comp (measurable_recon N)) (c := fun k y i => y (N (v i) k))
    (fun k => continuous_pi fun i => continuous_apply (N (v i) k))
    ((ae_all_iff.2 fun i => h.ae_tendsto (v i)).mono fun y hy => tendsto_pi_nhds.2 hy) Φ
  refine h1.congr fun m => ?_
  have hΦ : Measurable fun p : Noise d × X => Φ (co v p) := Φ.continuous.measurable.comp (measurable_co v)
  exact (integral_map (μ := (m.1 : Measure ((ℕ → ℝ) × X))) (φ := Prod.map (recon N) id) measurable_recon_id.aemeasurable
    hΦ.aestronglyMeasurable).symm

theorem t2Space_lawSet [IsProbabilityMeasure γ] : T2Space (lawSet γ X) := by
  have := secondCountable_of_compact X
  refine ⟨fun ν ν' hne => ?_⟩
  have := isProbabilityMeasure_of_mem ν.2
  have := isProbabilityMeasure_of_mem ν'.2
  have h1 : ∃ (m : ℕ) (v : Fin m → WhiteNoiseIndex d) (Φ : (Fin m → ℝ) × X →ᵇ ℝ),
      ∫ p, Φ (fun i => p.1 (v i), p.2) ∂ν.1.toMeasure ≠ ∫ p, Φ (fun i => p.1 (v i), p.2) ∂ν'.1.toMeasure := by
    by_contra! hcon
    refine hne (Subtype.ext (NoiseLaw.ext (ext_of_co fun m v => ext_of_forall_integral_eq_of_IsFiniteMeasure fun Φ => ?_)))
    rw [integral_map (measurable_co v).aemeasurable Φ.continuous.aestronglyMeasurable,
      integral_map (measurable_co v).aemeasurable Φ.continuous.aestronglyMeasurable]
    exact hcon m v Φ
  obtain ⟨m, v, Φ, hΦ⟩ := h1
  have hc : Continuous fun ν : NoiseLaw d X => ∫ p, Φ (fun i => p.1 (v i), p.2) ∂ν.toMeasure :=
    continuous_iff_continuousAt.2 fun ν => noiseLaw_tendsto_iff.1 tendsto_id m v Φ
  exact separated_by_continuous (hc.comp continuous_subtype_val) hΦ

/-- The laws of `(W,X)` with a fixed law of `W` form a compact metrizable space. -/
theorem lawSet_compact_metrizable [IsProbabilityMeasure γ] (h : IsCoded γ u N) : CompactSpace (lawSet γ X) ∧ MetrizableSpace (lawSet γ X) := by
  have := secondCountable_of_compact X
  have := t2Space_lawSet (γ := γ) (X := X)
  have : CompactSpace (codeSet γ u X) := isCompact_iff_compactSpace.1 isCompact_codeSet
  let e : codeSet γ u X ≃ lawSet γ X := BijOn.equiv (dec N) ⟨fun _ => dec_mem h, dec_injOn h, dec_surjOn h⟩
  have he : Continuous e := (continuous_dec h).subtype_mk _
  let e' := Continuous.homeoOfEquivCompactToT2 he
  exact ⟨e'.compactSpace, e'.symm.isEmbedding.metrizableSpace⟩

end NonposCharge.Proofs.S10Lim
