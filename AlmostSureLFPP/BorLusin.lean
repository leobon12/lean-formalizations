import AlmostSureLFPP.LimNear
import SupercriticalLQGUniqueness.B2.PfeLocal.L6Err
import SupercriticalLQGUniqueness.B2.PfeLocal.L5Main

/-!
# Step C11: Borel functions of a convergent sequence of fields with one law

* `sub_real`, `sub_comp`: `hN n → h'`, all with the law `μ`; for Borel `Φ` with values in a compact metrizable space `Φ(hN n) → Φ(h')` almost surely along a subsequence (Lusin).
* `transfer_back`: `X_n(hN n) → Ψ(h')` on the coupling gives `X_n → Ψ`, `μ`-almost surely along a subsequence.
* `det_of_copy`: a random element which agrees with its conditional copy is a Borel function of the field.
* `ae_pull`: an almost sure property on the coupling holds for some point over almost every field.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric
open SupercriticalLQGUniqueness SupercriticalLQGUniqueness.B2.PfeLocal
open scoped ENNReal

namespace AlmostSureLFPP.Bor

variable {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {μ : Measure DistC} [IsProbabilityMeasure μ] {hN : ℕ → Ω' → DistC} {h' : Ω' → DistC}

/-- the coupling: all fields have the law `μ` and `hN n → h'` -/
structure Coup (P' : Measure Ω') (μ : Measure DistC) (hN : ℕ → Ω' → DistC) (h' : Ω' → DistC) : Prop where
  mN : ∀ n, Measurable (hN n)
  m' : Measurable h'
  lN : ∀ n, P'.map (hN n) = μ
  l' : P'.map h' = μ
  conv : ∀ᵐ ω ∂P', Tendsto (fun n => hN n ω) atTop (𝓝 (h' ω))

omit [IsProbabilityMeasure P'] [IsProbabilityMeasure μ] in
theorem Coup.sub (h : Coup P' μ hN h') {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) : Coup P' μ (fun n => hN (s n)) h' :=
  ⟨fun _ => h.mN _, h.m', fun _ => h.lN _, h.l', h.conv.mono fun _ hω => hω.comp hs⟩

omit [IsProbabilityMeasure P'] [IsProbabilityMeasure μ] in
theorem Coup.pair (h : Coup P' μ hN h') : ∀ᵐ ω ∂P', Tendsto (fun n => pairJ ⊤ (hN n ω)) atTop (𝓝 (pairJ ⊤ (h' ω))) :=
  h.conv.mono fun ω hω => tendsto_pi_nhds.2 fun c => ((continuous_eval_const (comb ⊤ c)).tendsto (h' ω)).comp hω

theorem Coup.sub_real (h : Coup P' μ hN h') {f : ℕ → DistC → ℝ} (hf : ∀ k, Measurable (f k)) : ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ ω ∂P', ∀ k, Tendsto (fun n => f k (hN (s n) ω)) atTop (𝓝 (f k (h' ω))) := by
  obtain ⟨s, hs, H⟩ := Lim.exists_diag (P := P') (S := fun e n => {ω | 1 / ((e.unpair.2 : ℝ) + 1) ≤ |‖f e.unpair.1 (hN n ω) - f e.unpair.1 (h' ω)‖|})
    (fun e => l6_prob_comp h.m' h.l' h.mN h.lN h.pair (f e.unpair.1) (hf _) _ (by positivity)) tendsto_id
  refine ⟨s, hs, H.mono fun ω hω k => Metric.tendsto_atTop'.2 fun η hη => ?_⟩
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hη
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hω (Nat.pair k j))
  refine ⟨N, fun n hn => lt_of_lt_of_le ?_ hj.le⟩
  have h1 := hN n hn.le
  simp only [Nat.unpair_pair, id, mem_ofPred_eq, not_le, abs_norm] at h1
  rwa [Real.dist_eq, ← Real.norm_eq_abs]

variable {T : Type} [TopologicalSpace T] [CompactSpace T] [TopologicalSpace.MetrizableSpace T] [MeasurableSpace T] [BorelSpace T]

theorem Coup.sub_comp (h : Coup P' μ hN h') {Φ : DistC → T} (hΦ : Measurable Φ) : ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ ω ∂P', Tendsto (fun n => Φ (hN (s n) ω)) atTop (𝓝 (Φ (h' ω))) := by
  let _ : MetricSpace T := TopologicalSpace.metrizableSpaceMetric T
  rcases isEmpty_or_nonempty T with hT | hT
  · exact ⟨id, strictMono_id, Eventually.of_forall fun ω => (hT.false (Φ (h' ω))).elim⟩
  obtain ⟨s, hs, H⟩ := h.sub_real (f := fun k g => dist (TopologicalSpace.denseSeq T k) (Φ g)) fun k => (continuous_const.dist continuous_id).measurable.comp hΦ
  refine ⟨s, hs, H.mono fun ω hω => Metric.tendsto_atTop'.2 fun η hη => ?_⟩
  obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq T).exists_dist_lt (Φ (h' ω)) (by positivity : 0 < η / 2)
  rw [dist_comm] at hk
  obtain ⟨N, hN₀⟩ := eventually_atTop.1 ((hω k).eventually (gt_mem_nhds hk))
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN₀ n hn.le
  have h2 := dist_triangle_left (Φ (hN (s n) ω)) (Φ (h' ω)) (TopologicalSpace.denseSeq T k)
  linarith

/-- **back to one field** -/
theorem Coup.transfer_back (h : Coup P' μ hN h') {X : ℕ → DistC → T} (hX : ∀ n, Measurable (X n)) {Ψ : DistC → T} (hΨ : Measurable Ψ) (hc : ∀ᵐ ω ∂P', Tendsto (fun n => X n (hN n ω)) atTop (𝓝 (Ψ (h' ω)))) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ g ∂μ, Tendsto (fun n => X (s n) g) atTop (𝓝 (Ψ g)) := by
  let _ : MetricSpace T := TopologicalSpace.metrizableSpaceMetric T
  obtain ⟨s, hs, H⟩ := h.sub_comp hΨ
  have hd : ∀ n, Measurable fun g => dist (X (s n) g) (Ψ g) := fun n => (hX _).dist hΨ
  have h1 : ∀ᵐ ω ∂P', Tendsto (fun n => dist (X (s n) (hN (s n) ω)) (Ψ (hN (s n) ω))) atTop (𝓝 0) := by
    filter_upwards [hc, H] with ω h2 h3
    have := (h2.comp hs.tendsto_atTop).dist h3
    rwa [dist_self] at this
  have h2 := tendstoInMeasure_of_tendsto_ae (μ := P') (fun n => ((hd n).comp (h.mN (s n))).aestronglyMeasurable) h1
  have h3 : ∀ η : ℝ, 0 < η → Tendsto (fun n => μ {g | η ≤ dist (X (s n) g) (Ψ g)}) atTop (𝓝 0) := fun η hη => by
    refine (h2 (ENNReal.ofReal η) (ENNReal.ofReal_pos.2 hη)).congr fun n => ?_
    rw [← h.lN (s n), Measure.map_apply (h.mN _) (measurableSet_le measurable_const (hd n))]
    congr 1; ext ω
    change ENNReal.ofReal η ≤ edist (dist (X (s n) (hN (s n) ω)) (Ψ (hN (s n) ω))) 0 ↔ η ≤ dist (X (s n) (hN (s n) ω)) (Ψ (hN (s n) ω))
    rw [edist_dist, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
    exact ENNReal.ofReal_le_ofReal_iff dist_nonneg
  obtain ⟨t, ht, H'⟩ := Lim.exists_diag (P := μ) (S := fun e n => {g | 1 / ((e : ℝ) + 1) ≤ dist (X (s n) g) (Ψ g)}) (fun e => h3 _ (by positivity)) tendsto_id
  refine ⟨s ∘ t, hs.comp ht, H'.mono fun g hg => Metric.tendsto_atTop'.2 fun η hη => ?_⟩
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hη
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hg j)
  refine ⟨N, fun n hn => lt_of_lt_of_le ?_ hj.le⟩
  exact not_le.1 (hN n hn.le)

omit [IsProbabilityMeasure μ] [CompactSpace T] [TopologicalSpace.MetrizableSpace T] in
/-- **a function which agrees with its conditional copy is a function of the field** -/
theorem det_of_copy [StandardBorelSpace Ω'] [Nonempty Ω'] [Nonempty T] [PolishSpace T] {h : Ω' → DistC} (hh : Measurable h) {F : Ω' → T} (hF : Measurable F) (hcopy : ∀ᵐ p ∂(l4Copy P' h hh), F p.1 = F p.2) :
    ∃ Φ : DistC → T, Measurable Φ ∧ ∀ᵐ ω ∂P', F ω = Φ (h ω) := by
  have hci : CondIndepEv (MeasurableSpace.comap (fun p : Ω' × Ω' => h p.1) inferInstance) (MeasurableSpace.comap (fun p : Ω' × Ω' => F p.1) inferInstance) (MeasurableSpace.comap (fun p : Ω' × Ω' => F p.2) inferInstance) (l4Copy P' h hh) := by
    have := LQGMetric.condIndepEv_condCopy_fst (Y := id) (X := h) (μ := P') hh
    refine this.mono ?_ ?_
    · rw [show (fun p : Ω' × Ω' => F p.1) = F ∘ Prod.fst from rfl, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hF.comap_le
    · rw [show (fun p : Ω' × Ω' => F p.2) = F ∘ Prod.snd from rfl, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hF.comap_le
  obtain ⟨Φ, hΦ, hΦe⟩ := LQGMetric.aeDeterminedBy_of_condIndepEv_of_ae_eq (hh.comp measurable_fst) (hF.comp measurable_fst) hci hcopy
  refine ⟨Φ, hΦ, ?_⟩
  have hAm : MeasurableSet {ω | F ω = Φ (h ω)} := measurableSet_eq_fun hF (hΦ.comp hh)
  have h1 : ∀ᵐ ω ∂((l4Copy P' h hh).map Prod.fst), ω ∈ {ω | F ω = Φ (h ω)} := (ae_map_iff (p := fun ω => ω ∈ {ω | F ω = Φ (h ω)}) measurable_fst.aemeasurable hAm).2 hΦe
  rw [l4Copy_fst P' h hh] at h1
  exact h1

/-- **an almost sure property holds for some point over almost every field** -/
theorem ae_pull [StandardBorelSpace Ω'] [Nonempty Ω'] {h : Ω' → DistC} (hh : Measurable h) {q : Ω' → Prop} (hq : ∀ᵐ ω ∂P', q ω) : ∀ᵐ g ∂P'.map h, ∃ ω, h ω = g ∧ q ω :=
  (l5_kernel_ae P' hh (G := {ω | q ω}) hq).mono fun _ hg => hg.exists

end AlmostSureLFPP.Bor
