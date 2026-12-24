import AlmostSureLFPP.PdhProb
import AlmostSureLFPP.SkelD4
import SupercriticalLQGUniqueness.B2.Final.Assembly3
import SupercriticalLQGUniqueness.B2.PfeAxioms.LocalObservableFiniteLimit
import SupercriticalLQGUniqueness.Uniqueness.TwoScale.S36.HProjection

/-!
# D3 for the heat kernel, second file: the distance of two points in the whole plane

`base_plane`: `𝔞_ε^{-1} D^ε_h(0,1) → D_h(0,1)` in probability, for the planar normalizer, the planar limit metric `D` and the field normalized on the circle.
Input: the coupling of Section 5 of [DG20] (`exists_dg20CouplingData_coords_smallAnnuli`), in which the distances of rational points converge almost surely, for fields `hN n` with the right law. The lower bound comes from the lsc convergence on the original space; then `exists_seq_ae`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open SupercriticalLQGUniqueness SupercriticalLQGUniqueness.B2
open LQGMetric (DistC normGFFLaw)
open scoped ENNReal

namespace AlmostSureLFPP.Pdh

theorem tendsto_integral_bcf {E Ω : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (f : BoundedContinuousFunction E ℝ) {V : ℕ → Ω → E} {V₀ : Ω → E}
    (hV : ∀ n, Measurable (V n)) (hc : ∀ᵐ ω ∂P, Tendsto (fun n => V n ω) atTop (𝓝 (V₀ ω))) : Tendsto (fun n => ∫ ω, f (V n ω) ∂P) atTop (𝓝 (∫ ω, f (V₀ ω) ∂P)) :=
  tendsto_integral_of_dominated_convergence (fun _ => ‖f‖) (fun n => (f.continuous.measurable.comp (hV n)).aestronglyMeasurable) (integrable_const _) (fun _ => ae_of_all _ fun _ => f.norm_coe_le_norm _)
    (hc.mono fun _ hω => (f.continuous.tendsto _).comp hω)

/-- almost sure limits of sequences with the same laws have the same law -/
theorem law_eq_of_tendsto {E Ω Ω' : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [TopologicalSpace.MetrizableSpace E] [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {Y : ℕ → Ω → E} {Y₀ : Ω → E} {Z : ℕ → Ω' → E} {Z₀ : Ω' → E} (hY : ∀ n, Measurable (Y n)) (hY₀ : Measurable Y₀) (hZ : ∀ n, Measurable (Z n)) (hZ₀ : Measurable Z₀) (hl : ∀ n, P.map (Y n) = P'.map (Z n))
    (h : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 (Y₀ ω))) (h' : ∀ᵐ ω ∂P', Tendsto (fun n => Z n ω) atTop (𝓝 (Z₀ ω))) : P.map Y₀ = P'.map Z₀ := by
  let _ : MetricSpace E := TopologicalSpace.metrizableSpaceMetric E
  have : IsProbabilityMeasure (P.map Y₀) := ⟨by rw [Measure.map_apply hY₀ .univ]; exact measure_univ⟩
  have : IsProbabilityMeasure (P'.map Z₀) := ⟨by rw [Measure.map_apply hZ₀ .univ]; exact measure_univ⟩
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  rw [integral_map hY₀.aemeasurable f.continuous.measurable.aestronglyMeasurable, integral_map hZ₀.aemeasurable f.continuous.measurable.aestronglyMeasurable]
  refine tendsto_nhds_unique (tendsto_integral_bcf P f hY h) ((tendsto_integral_bcf P' f hZ h').congr fun n => ?_)
  rw [← integral_map (hZ n).aemeasurable f.continuous.measurable.aestronglyMeasurable, ← hl n, integral_map (hY n).aemeasurable f.continuous.measurable.aestronglyMeasurable]

theorem base_plane (ξ : Ioi (0 : ℝ)) (Q : ℝ) (hQ : IsLFPPExponent ξ Q) (m : Ioi (0 : ℝ) → Ioi (0 : ℝ)) (hm : ∀ ε, IsLFPPNormalizer ξ ε (m ε)) {D : DistC → LSCMetric} (hD : Measurable D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistC) (hh : IsNormalizedWholePlaneGFF h P) (X : Ioi (0 : ℝ) → Ω → C(ℂ, ℝ)) (hX : ∀ ε, IsHeatSmoothing P h ε (X ε))
    (hlim : LSCTendstoInProbability P (fun ε ω => rescaledLFPP (ξ : ℝ) (m ε) (X ε ω)) (fun ω => (D (h ω)).toLSCFun.1)) (ε : ℕ → Ioi (0 : ℝ)) (hε : Tendsto (fun n => (ε n : ℝ)) atTop (𝓝 0)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ ω ∂P, Tendsto (fun n => ENNReal.ofReal (m (ε (s n)) : ℝ)⁻¹ * lfppDistance (ξ : ℝ) (X (ε (s n)) ω) (0, 1)) atTop (𝓝 (D (h ω) (0, 1))) := by
  obtain ⟨s₀, hs₀, c, V, Ω', M', -, P', hP', h', hN', L, hB', -, -⟩ := Final.exists_dg20CouplingData_coords_smallAnnuli Final.dg20Interfaces_proved ξ Q hQ m hm ε hε
  obtain ⟨s₁, hs₁, H₀⟩ := hlim (fun n => ε (s₀ n)) (hε.comp hs₀.tendsto_atTop)
  have hB := hB'.comp hs₁
  let hN : ℕ → Ω' → DistC := fun n => hN' (s₁ n)
  let e : ℕ → Ioi (0 : ℝ) := fun n => ε (s₀ (s₁ n))
  let T : ℕ → DistC → LSCMetric := fun n g => PfeWeyl.normalizedLFPPMetric (ξ : ℝ) (m (e n)) (V (e n) g)
  have hT : ∀ n, Measurable (T n) := fun n => PfeAxioms.measurable_normalizedLFPPMetric_comp (ξ : ℝ) (m (e n)) fun z => (continuous_eval_const z).measurable.comp (hB.heat_measurable _)
  have hhm : Measurable h := hh.1.measurable
  have hlaw : P.map h = normGFFLaw := (PfeAxioms.normGFFLaw_eq_of_normalized P h hh).symm
  have hXV : ∀ᵐ ω ∂P, ∀ n, X (e n) ω = V (e n) (h ω) := by
    refine ae_all_iff.2 fun n => ?_
    have h1 : ∀ᵐ ω ∂P, ∀ z, V (e n) (h ω) z = LQGMetric.heatMollify (e n : ℝ) (h ω) z := ae_of_ae_map hhm.aemeasurable (hlaw ▸ hB.heat_ae (e n))
    filter_upwards [h1, DG20Pt.dg20_heat_smoothing_ae_heatMollify P h hh (e n) (X (e n)) (hX (e n))] with ω h2 h3
    exact ContinuousMap.ext fun z => (h3 z).trans (h2 z).symm
  have hconv : ∀ᵐ ω ∂P, Tendsto (fun n => T n (h ω)) atTop (𝓝 (D (h ω))) := by
    filter_upwards [H₀, hXV] with ω h1 h2
    rw [LSCMetric.isInducing_toLSCFun.tendsto_nhds_iff]
    refine LSCFun.tendsto_of_lscTendsto ?_
    convert h1 using 1
    funext n p
    change (PfeWeyl.normalizedLFPPMetric (ξ : ℝ) (m (e n)) (V (e n) (h ω))).toLSCFun.1 p = rescaledLFPP (ξ : ℝ) (m (e n)) (X (e n) ω) p
    rw [h2 n]
    exact PfeWeyl.normalizedLFPPMetric_toLSCFun (ξ : ℝ) (m (e n)) (V (e n) (h ω)) p
  have hl : ∀ n, P.map (fun ω => T n (h ω)) = P'.map fun ω => T n (hN n ω) := fun n => by
    have h1 := congrArg (Measure.map (T n)) (hlaw.trans (hB.field_law n).symm)
    rwa [Measure.map_map (hT n) hhm, Measure.map_map (hT n) (hB.field_measurable n)] at h1
  have hl₀ : P.map (fun ω => D (h ω)) = P'.map L :=
    law_eq_of_tendsto (fun n => (hT n).comp hhm) (hD.comp hhm) (fun n => (hT n).comp (hB.field_measurable n)) hB.limit_measurable hl hconv hB.metric_tendsto
  have hev : Measurable fun M : LSCMetric => M (0, 1) := Uniqueness.TwoScale.S36.measurable_metric_eval measurable_id measurable_const measurable_const
  have hval : ∀ n g, T n g (0, 1) = ENNReal.ofReal (m (e n) : ℝ)⁻¹ * lfppDistance (ξ : ℝ) (V (e n) g) (0, 1) := fun n g => PfeWeyl.normalizedLFPPMetric_apply _ _ _ _
  have hr0 : Iface.IsRationalPoint (0 : ℂ) := by unfold Iface.IsRationalPoint; exact ⟨0, 0, by apply Complex.ext <;> simp⟩
  have hr1 : Iface.IsRationalPoint (1 : ℂ) := by unfold Iface.IsRationalPoint; exact ⟨1, 0, by apply Complex.ext <;> simp⟩
  obtain ⟨s₂, hs₂, H⟩ := exists_seq_ae (P := P) (P' := P') (Y := fun n ω => T n (h ω) (0, 1)) (Y₀ := fun ω => D (h ω) (0, 1)) (Z := fun n ω => T n (hN n ω) (0, 1)) (Z₀ := fun ω => L ω (0, 1))
    (fun n => (hev.comp ((hT n).comp hhm)).aemeasurable) (hev.comp (hD.comp hhm)).aemeasurable (fun n => (hev.comp ((hT n).comp (hB.field_measurable n))).aemeasurable) (hev.comp hB.limit_measurable).aemeasurable
    (fun n => by
      have h1 := congrArg (Measure.map fun M : LSCMetric => M (0, 1)) (hl n)
      exact (Measure.map_map hev ((hT n).comp hhm)).symm.trans (h1.trans (Measure.map_map hev ((hT n).comp (hB.field_measurable n)))))
    (by
      have h1 := congrArg (Measure.map fun M : LSCMetric => M (0, 1)) hl₀
      exact (Measure.map_map hev (hD.comp hhm)).symm.trans (h1.trans (Measure.map_map hev hB.limit_measurable)))
    (by
      filter_upwards [H₀, hXV] with ω h1 h2
      have h3 := h1.1 (fun _ => (0, 1)) (0, 1) tendsto_const_nhds
      have h4 : ∀ n, rescaledLFPP (ξ : ℝ) (m (e n)) (X (e n) ω) (0, 1) = ((T n (h ω) (0, 1) : ℝ≥0∞) : EReal) := fun n => by rw [hval, h2 n]; rfl
      change _ ≤ liminf (fun n => rescaledLFPP (ξ : ℝ) (m (e n)) (X (e n) ω) (0, 1)) atTop at h3
      simp only [h4, ← PositiveQMetric.ennreal_liminf_coe] at h3
      exact EReal.coe_ennreal_le_coe_ennreal_iff.1 h3)
    (by
      filter_upwards [hB.rational_tendsto] with ω h1
      refine EReal.tendsto_coe_ennreal.1 ((h1 0 1 hr0 hr1).congr fun n => ?_)
      rw [hval]; rfl)
  refine ⟨fun n => s₀ (s₁ (s₂ n)), hs₀.comp (hs₁.comp hs₂), ?_⟩
  filter_upwards [H, hXV] with ω h1 h2
  refine h1.congr fun n => ?_
  rw [hval, ← h2]

end AlmostSureLFPP.Pdh
