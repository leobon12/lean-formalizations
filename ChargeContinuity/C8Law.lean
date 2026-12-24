import ChargeContinuity.C8State

/-!
# `StC8`, part 6: the state with given coordinates, its law

`exists_version`: `(x,ω) ↦ state^⊥(ω) + Σ x_i e_i` is measurable, with the law of `StC1n` (iv). `mp_shift`: `((x,ω),v) ↦ (v, Y(x,ω)(· + v))` has the law `tru ⊗ law(state)`. `integral_split`: the passage from the coordinates to the noise.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set TopologicalSpace
open PositiveQMetric
open scoped NNReal ENNReal RealInnerProductSpace

namespace ChargeContinuity.C8
open Skel Skel.Sec3 NonposCharge NonposCharge.Proofs NonposCharge.Proofs.Mean

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

omit [NeZero d] in
/-- the shift of the state is measurable in both variables -/
theorem measurable_addSt (K : NoiseKernel d) {N : ℕ} (e : Fin N → WhiteNoiseIndex d) (L : ℕ) : Measurable fun p : GSpace N × St d => addSt K (Vb e p.1) L p.2 := by
  have hk : Measurable fun p : GSpace N × St d => kf K (Vb e p.1) := ((continuous_kf K).comp (Vb e).continuous).measurable.comp measurable_fst
  refine Measurable.prodMk ?_ (measurable_snd.snd.add hk)
  refine HigherDimLQGMetric.measurable_distOn_iff.2 fun φ => ?_
  exact ((HigherDimLQGMetric.measurable_distOn_apply φ).comp measurable_snd.fst).add ((HigherDimLQGMetric.measurable_ofCont_apply φ).comp ((measurable_pi_apply L).comp hk))

theorem isProb_stX (S : Setup K P) : IsProbabilityMeasure (P.map (stX S)) := by
  have := S.whiteNoise.isProbabilityMeasure
  exact ⟨by rw [Measure.map_apply (measurable_stX S) .univ, preimage_univ, measure_univ]⟩

theorem exists_version (hN : StC1n d) (S : Setup K P) {L N : ℕ} {e : Fin N → WhiteNoiseIndex d} (he : Orthonormal ℝ e) (heL : ∀ i, BandL L (e i)) :
    ∃ Y : GSpace N × Ω → St d, Measurable Y ∧ (∀ᵐ p ∂((stdGaussian (GSpace N)).prod P), addSt K (Vb e p.1) L (perpSt S e L p.2) = Y p) ∧
      ((stdGaussian (GSpace N)).prod P).map (fun p => (p.1, Y p)) = P.map fun ω => (xi S.W e ω, stX S ω) := by
  have := S.whiteNoise.isProbabilityMeasure
  have h := ((hN K S).2.2.2 L N e he heL).2
  have hY : Measurable fun p : GSpace N × Ω => addSt K (Vb e p.1) L (perpSt S e L p.2) :=
    (measurable_addSt K e L).comp (measurable_fst.prodMk (((hN K S).2.2.2 L N e he heL).1.comp measurable_snd))
  exact ⟨_, hY, ae_of_all _ fun _ => rfl, h⟩

theorem mp_shift {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {Y : X → St d} (hY : Measurable Y) {κ : Measure (St d)} [IsProbabilityMeasure κ] (hYκ : μ.map Y = κ)
    (hst : ∀ v : Space d, κ.map (shSt v) = κ) (m : ℕ) : MeasurePreserving (fun p : X × Space d => (p.2, shSt p.2 (Y p.1))) (μ.prod (tru d m)) ((tru d m).prod κ) := by
  have h1 : MeasurePreserving (fun p : Space d × X => (id p.1, shSt p.1 (Y p.2))) ((tru d m).prod μ) ((tru d m).prod κ) := by
    refine MeasurePreserving.skew_product (g := fun (v : Space d) (x : X) => shSt v (Y x)) (MeasurePreserving.id _) (measurable_shSt.comp (measurable_fst.prodMk (hY.comp measurable_snd))) (ae_of_all _ fun v => ?_)
    have hv : Measurable fun f : St d => shSt v f := measurable_shSt.comp (measurable_const.prodMk measurable_id)
    change μ.map ((fun f : St d => shSt v f) ∘ Y) = κ
    rw [← Measure.map_map hv hY, hYκ]; exact hst v
  exact h1.comp Measure.measurePreserving_swap

omit [NeZero d] in
/-- the passage from the coordinates to the noise -/
theorem integral_split [IsProbabilityMeasure P] {Ξ : Ω → St d} (hΞ : Measurable Ξ) {N : ℕ} {ξ : Ω → GSpace N} (hξ : Measurable ξ) {Y : GSpace N × Ω → St d} (hY : Measurable Y)
    (hlaw : ((stdGaussian (GSpace N)).prod P).map (fun p => (p.1, Y p)) = P.map fun ω => (ξ ω, Ξ ω)) {V : Type} [MeasurableSpace V] (τ : Measure V) [IsProbabilityMeasure τ]
    {H : V × St d → ℝ} (hH : Measurable H) {B : ℝ} (hB : ∀ z, |H z| ≤ B) {φ : GSpace N → ℝ} (hφ : Measurable φ) (hφ1 : ∀ x, φ x ∈ Icc (0 : ℝ) 1) :
    ∫ x, (∫ θ : Ω × V, H (θ.2, Y (x, θ.1)) ∂(P.prod τ)) * φ x ∂(stdGaussian (GSpace N)) = ∫ ω, (∫ v, H (v, Ξ ω) ∂τ) * φ (ξ ω) ∂P := by
  obtain ⟨g, hg⟩ : ∃ g : St d → ℝ, g = fun s => ∫ v, H (v, s) ∂τ := ⟨_, rfl⟩
  have hgm : Measurable g := by rw [hg]; exact (hH.stronglyMeasurable.integral_prod_left' (μ := τ)).measurable
  have hgB : ∀ s, |g s| ≤ B := fun s => by
    rw [hg, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (integrable_const B) (ae_of_all _ fun v => hB (v, s))).trans ?_
    simp
  have h1 : ∀ x, ∫ θ : Ω × V, H (θ.2, Y (x, θ.1)) ∂(P.prod τ) = ∫ ω, g (Y (x, ω)) ∂P := fun x => by
    have hm : Measurable fun θ : Ω × V => H (θ.2, Y (x, θ.1)) := hH.comp (measurable_snd.prodMk (hY.comp (measurable_const.prodMk measurable_fst)))
    rw [integral_prod _ (Integrable.of_bound hm.aestronglyMeasurable B (ae_of_all _ fun θ => hB _)), hg]
  simp only [h1]
  have hF : Measurable fun p : GSpace N × St d => g p.2 * φ p.1 := (hgm.comp measurable_snd).mul (hφ.comp measurable_fst)
  have hAm : Measurable fun p : GSpace N × Ω => (p.1, Y p) := measurable_fst.prodMk hY
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hgB (Ξ (nonempty_of_isProbabilityMeasure P).some))
  have h2 : Integrable (fun p : GSpace N × Ω => g (Y p) * φ p.1) ((stdGaussian (GSpace N)).prod P) := by
    refine Integrable.of_bound (hF.comp hAm).aestronglyMeasurable B (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ1 _).1]
    exact (mul_le_mul (hgB _) (hφ1 _).2 (hφ1 _).1 hB0).trans_eq (mul_one _)
  have h3 := integral_map (μ := (stdGaussian (GSpace N)).prod P) hAm.aemeasurable hF.aestronglyMeasurable
  rw [hlaw, integral_map (hξ.prodMk hΞ).aemeasurable hF.aestronglyMeasurable, integral_prod _ h2] at h3
  simp only [hg] at h3 ⊢
  rw [h3]
  exact integral_congr_ae (ae_of_all _ fun x => (integral_mul_const _ _).symm)

end ChargeContinuity.C8
