import AlmostSureLFPP.LimNear
import PositiveQMetric.Appendix.A78

/-!
# Step C5 (`Lwc`), part 6: transfer of a graph limit to another probability space

On `Ω'`: `X'_n → W'` and `T'_n → F(W')`; on `Ω₁`: `X_n → W`; `(X_n, T_n)` and `(X'_n, T'_n)` have the same law, `W` and `W'` have the same law. Then `T_n → F(W)` in probability on `Ω₁`.
(Lusin: `F` is continuous on a compact set of large measure. No convergence in law is used.)
-/

set_option autoImplicit false
open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace AlmostSureLFPP.Lwc

section
variable {S T : Type*} [MetricSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S] [MetricSpace T] [PolishSpace T] [MeasurableSpace T] [BorelSpace T]
  {Ω₁ Ω' : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω'] {P₁ : Measure Ω₁} {P' : Measure Ω'} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P']

theorem graph_measure {F : S → T} (hF : Measurable F) {W : Ω₁ → S} {W' : Ω' → S} (hW : Measurable W) (hW' : Measurable W') (hlaw : P₁.map W = P'.map W')
    {X : ℕ → Ω₁ → S} {Y : ℕ → Ω₁ → T} {X' : ℕ → Ω' → S} {Y' : ℕ → Ω' → T} (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n)) (hX' : ∀ n, Measurable (X' n)) (hY' : ∀ n, Measurable (Y' n))
    (hl : ∀ n, P₁.map (fun ω => (X n ω, Y n ω)) = P'.map fun ω => (X' n ω, Y' n ω))
    (h1 : TendstoInMeasure P₁ X atTop W) (h2 : TendstoInMeasure P' X' atTop W') (h3 : TendstoInMeasure P' Y' atTop fun ω => F (W' ω)) :
    TendstoInMeasure P₁ Y atTop fun ω => F (W ω) := by
  rw [tendstoInMeasure_iff_dist] at h1 h2 h3 ⊢
  intro δ hδ
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have : IsProbabilityMeasure (P₁.map W) := (Measure.isProbabilityMeasure_map_iff hW.aemeasurable).2 inferInstance
  have he : 0 < ε / 6 := ENNReal.div_pos hε.ne' (by norm_num)
  obtain ⟨K, hK, hKμ, hFK⟩ := PositiveQMetric.Appendix.lemmaA7_lusin hF (P₁.map W) he
  -- uniform continuity on `K`
  obtain ⟨ρ, hρ, hu⟩ := Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous hFK) (δ / 4) (by positivity)
  let U : Set (S × T) := ⋃ w ∈ K, Metric.ball w (ρ / 2) ×ˢ {t | δ / 2 < dist t (F w)}
  have hU : MeasurableSet U := (isOpen_biUnion fun w _ => Metric.isOpen_ball.prod (isOpen_lt continuous_const (continuous_id.dist continuous_const))).measurableSet
  have a1 : P₁ {ω | W ω ∉ K} < ε / 6 := by rwa [Measure.map_apply hW hK.measurableSet.compl] at hKμ
  have a2 : P' {ω | W' ω ∉ K} < ε / 6 := by rw [hlaw, Measure.map_apply hW' hK.measurableSet.compl] at hKμ; exact hKμ
  filter_upwards [(h1 (ρ / 2) (by positivity)).eventually (gt_mem_nhds he), (h2 (ρ / 2) (by positivity)).eventually (gt_mem_nhds he), (h3 (δ / 4) (by positivity)).eventually (gt_mem_nhds he)] with n b1 b2 b3
  have c1 : {ω | δ ≤ dist (Y n ω) (F (W ω))} ⊆ {ω | W ω ∉ K} ∪ {ω | ρ / 2 ≤ dist (X n ω) (W ω)} ∪ (fun ω => (X n ω, Y n ω)) ⁻¹' U := fun ω hω => by
    by_cases g1 : W ω ∈ K
    · by_cases g2 : ρ / 2 ≤ dist (X n ω) (W ω)
      · exact .inl (.inr g2)
      · exact .inr (mem_iUnion₂.2 ⟨W ω, g1, not_le.1 g2, (half_lt_self hδ).trans_le hω⟩)
    · exact .inl (.inl g1)
  have c2 : (fun ω => (X' n ω, Y' n ω)) ⁻¹' U ⊆ {ω | W' ω ∉ K} ∪ {ω | ρ / 2 ≤ dist (X' n ω) (W' ω)} ∪ {ω | δ / 4 ≤ dist (Y' n ω) (F (W' ω))} := fun ω hω => by
    obtain ⟨w, hw, hx, ht⟩ := mem_iUnion₂.1 hω
    by_contra hno
    simp only [mem_union, mem_ofPred_eq, not_or, not_not, not_le] at hno
    obtain ⟨⟨g1, g2⟩, g3⟩ := hno
    have hx' : dist (X' n ω) w < ρ / 2 := hx
    have ht' : δ / 2 < dist (Y' n ω) (F w) := ht
    have g4 := hu (W' ω) g1 w hw ((dist_triangle_left _ _ (X' n ω)).trans_lt (by linarith))
    linarith [dist_triangle (Y' n ω) (F (W' ω)) (F w)]
  have c3 : P₁ ((fun ω => (X n ω, Y n ω)) ⁻¹' U) = P' ((fun ω => (X' n ω, Y' n ω)) ⁻¹' U) := by
    rw [← Measure.map_apply ((hX n).prodMk (hY n)) hU, hl n, Measure.map_apply ((hX' n).prodMk (hY' n)) hU]
  calc P₁ {ω | δ ≤ dist (Y n ω) (F (W ω))} ≤ P₁ {ω | W ω ∉ K} + P₁ {ω | ρ / 2 ≤ dist (X n ω) (W ω)} + P₁ ((fun ω => (X n ω, Y n ω)) ⁻¹' U) :=
        (measure_mono c1).trans ((measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _))
    _ ≤ P₁ {ω | W ω ∉ K} + P₁ {ω | ρ / 2 ≤ dist (X n ω) (W ω)} + (P' {ω | W' ω ∉ K} + P' {ω | ρ / 2 ≤ dist (X' n ω) (W' ω)} + P' {ω | δ / 4 ≤ dist (Y' n ω) (F (W' ω))}) := by
        rw [c3]
        exact add_le_add_right ((measure_mono c2).trans ((measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _))) _
    _ ≤ ε / 6 + ε / 6 + (ε / 6 + ε / 6 + ε / 6) := by gcongr
    _ ≤ ε / 6 + ε / 6 + (ε / 6 + ε / 6 + ε / 6) + ε / 6 := le_self_add
    _ = 6 * (ε / 6) := by ring
    _ = ε := ENNReal.mul_div_cancel (by norm_num) (by norm_num)

end

/-- the same with topological data and almost sure convergence -/
theorem graph_ae {S T : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S] [TopologicalSpace T] [PolishSpace T] [MeasurableSpace T] [BorelSpace T]
    {Ω₁ Ω' : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω'] {P₁ : Measure Ω₁} {P' : Measure Ω'} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P']
    {F : S → T} (hF : Measurable F) {W : Ω₁ → S} {W' : Ω' → S} (hW : Measurable W) (hW' : Measurable W') (hlaw : P₁.map W = P'.map W')
    {X : ℕ → Ω₁ → S} {Y : ℕ → Ω₁ → T} {X' : ℕ → Ω' → S} {Y' : ℕ → Ω' → T} (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n)) (hX' : ∀ n, Measurable (X' n)) (hY' : ∀ n, Measurable (Y' n))
    (hl : ∀ n, P₁.map (fun ω => (X n ω, Y n ω)) = P'.map fun ω => (X' n ω, Y' n ω))
    (h1 : ∀ᵐ ω ∂P₁, Tendsto (fun n => X n ω) atTop (𝓝 (W ω))) (h2 : ∀ᵐ ω ∂P', Tendsto (fun n => X' n ω) atTop (𝓝 (W' ω))) (h3 : ∀ᵐ ω ∂P', Tendsto (fun n => Y' n ω) atTop (𝓝 (F (W' ω)))) :
    ∃ t : ℕ → ℕ, StrictMono t ∧ ∀ᵐ ω ∂P₁, Tendsto (fun n => Y (t n) ω) atTop (𝓝 (F (W ω))) := by
  let _ := TopologicalSpace.metrizableSpaceMetric S
  let _ := TopologicalSpace.metrizableSpaceMetric T
  exact (graph_measure hF hW hW' hlaw hX hY hX' hY' hl (tendstoInMeasure_of_tendsto_ae (fun n => (hX n).aestronglyMeasurable) h1)
    (tendstoInMeasure_of_tendsto_ae (fun n => (hX' n).aestronglyMeasurable) h2) (tendstoInMeasure_of_tendsto_ae (fun n => (hY' n).aestronglyMeasurable) h3)).exists_seq_tendsto_ae

/-- countably many sequences which converge in probability converge almost surely along one subsequence -/
theorem exists_common {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → ℕ → Ω → ℝ} {W : ℕ → Ω → ℝ} (h : ∀ j, TendstoInMeasure P (X j) atTop (W j)) {u : ℕ → ℕ} (hu : Tendsto u atTop atTop) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ ω ∂P, ∀ j, Tendsto (fun n => X j (u (s n)) ω) atTop (𝓝 (W j ω)) := by
  obtain ⟨s, hs, H⟩ := Lim.exists_diag (P := P) (S := fun e n => {ω | (1 / ((e.unpair.2 : ℝ) + 1)) ≤ dist (X e.unpair.1 n ω) (W e.unpair.1 ω)})
    (fun e => tendstoInMeasure_iff_dist.1 (h e.unpair.1) _ (by positivity)) hu
  refine ⟨s, hs, H.mono fun ω hω j => Metric.tendsto_atTop'.2 fun ε hε => ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hω (Nat.pair j m))
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn.le
  simp only [Nat.unpair_pair, mem_ofPred_eq, not_le] at h1
  exact h1.trans hm

end AlmostSureLFPP.Lwc
