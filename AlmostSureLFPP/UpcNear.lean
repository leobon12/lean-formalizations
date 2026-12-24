import AlmostSureLFPP.UpcDet
import AlmostSureLFPP.UpcScale

/-!
# C4: closeness to `KUp` for a fixed realization of the comparison family

`near_fix`: with `Lim` for `φ_n` the pairs `(e^{ψg_i}·D, path metric of φ'_n + V(r_n·) + g_i)` are close to `KUp d C`, `C = 2Be^{ψ²σ²/2}`, with probability `→ 1` for the noise, if the metric of `φ'_n` is at most `B` times the one of `φ_n`. From `star` and the compactness of the complement of a neighbourhood; no measurability is used.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open AlmostSureLFPP.Skel AlmostSureLFPP.Lcz
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Upc
variable {d : ℕ}

/-- the lsc functions with `E > t` on a compact set are open -/
theorem isOpen_gt_on {K : Set (Space d × Space d)} (hK : IsCompact K) (t : ℝ≥0∞) : IsOpen {E : LSC d | ∀ z ∈ K, t < E z} := by
  have : TopologicalSpace.MetrizableSpace (LSC d) := (Appendix.epigraph_topology (Space d × Space d)).2.1
  rw [← isClosed_compl_iff]
  refine IsSeqClosed.isClosed fun E E₀ hE hlim => ?_
  have h1 : ∀ n, ∃ z ∈ K, E n z ≤ t := fun n => by
    by_contra hno
    refine hE n fun z hz => ?_
    by_contra h
    exact hno ⟨z, hz, not_lt.1 h⟩
  choose z hz hzt using h1
  obtain ⟨z₀, hz₀, s, hs, hs'⟩ := hK.tendsto_subseq hz
  intro hall
  have h2 := ((lsc_tendsto_iff _ _).1 (hlim.comp hs.tendsto_atTop)).1 _ z₀ hs'
  exact (hall z₀ hz₀).not_ge (h2.trans (liminf_le_of_frequently_le' (Frequently.of_forall fun n => hzt (s n))))

theorem isCompact_boxes (z : Space d × Space d) (ρ : ℝ) : IsCompact (cbox z.1 ρ ×ˢ cbox z.2 ρ) := (HigherDimLFPP.Osc.isCompact_box _ _).prod (HigherDimLFPP.Osc.isCompact_box _ _)

/-- an lsc function which is `> t` at `z` is `> t` on small cubes -/
theorem exists_box (E : LSC d) {z : Space d × Space d} {t : ℝ≥0∞} (h : t < E z) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ p ∈ cbox z.1 ρ ×ˢ cbox z.2 ρ, t < E p := by
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff_ball.1 (E.2 z t h)
  obtain ⟨ρ₁, h2, h3⟩ := exists_cbox_sub_ball z.1 hε
  obtain ⟨ρ₂, h4, h5⟩ := exists_cbox_sub_ball z.2 hε
  refine ⟨min ρ₁ ρ₂, lt_min h2 h4, fun p hp => h1 p ?_⟩
  rw [← ball_prod_same]
  exact ⟨h3 (cle (min_le_left _ _) hp.1), h5 (cle (min_le_right _ _) hp.2)⟩

theorem near_fix (hd : 2 ≤ d) {ψ : ℝ} {f : ℕ → C(Space d, ℝ)} {D : LSCMetric (Space d)} {φ : ℕ → C(Space d, ℝ)} (h : Lim ψ 1 f D φ) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {V : Ω → C(Space d, ℝ)} {σ : ℝ} (hV : Micro P V σ)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) (g : ℕ → C(Space d, ℝ)) {A : ℕ → LSC d} (hA : ∀ i p, A i p = W ψ D.toExtMetric (g i) p) {B : ℝ} (hB : 0 < B) {φ' : ℕ → C(Space d, ℝ)}
    (hφ : ∀ᶠ n in atTop, ∀ (X : C(Space d, ℝ)) p, pathMet ψ (φ' n + X) p ≤ ENNReal.ofReal B * pathMet ψ (φ n + X) p) :
    Nr P (KUp d (B * (2 * Real.exp (ψ ^ 2 * σ ^ 2 / 2)))) fun n ω i => (A i, pLSC ψ (φ' n + dil (r n) (V ω) + g i)) := by
  have : CompactSpace (LSC d) := (Appendix.epigraph_topology (Space d × Space d)).1
  have : TopologicalSpace.MetrizableSpace (LSC d) := (Appendix.epigraph_topology (Space d × Space d)).2.1
  set c₀ : ℝ := 2 * Real.exp (ψ ^ 2 * σ ^ 2 / 2) with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  intro U hU hKU
  -- the neighbourhoods
  have key : ∀ p ∈ Uᶜ, ∃ N ∈ 𝓝 p, Tendsto (fun n => P {ω | (fun i => (A i, pLSC ψ (φ' n + dil (r n) (V ω) + g i))) ∈ N}) atTop (𝓝 0) := by
    intro p hp
    by_cases hpA : (fun i => (p i).1) = A
    · have h1 : p ∉ KUp d (B * c₀) := fun h' => hp (hKU h')
      simp only [KUp, mem_ofPred_eq, not_forall, not_le] at h1
      obtain ⟨i, z, hz⟩ := h1
      obtain ⟨t, ht1, ht2⟩ := exists_between hz
      obtain ⟨ρ, hρ, hρt⟩ := exists_box (p i).2 ht2
      refine ⟨{q | ∀ y ∈ cbox z.1 ρ ×ˢ cbox z.2 ρ, t < (q i).2 y}, ((isOpen_gt_on (isCompact_boxes z ρ) t).preimage (continuous_snd.comp (continuous_apply i))).mem_nhds hρt, ?_⟩
      have hBc : 0 < ENNReal.ofReal (B * c₀) := ENNReal.ofReal_pos.2 (by positivity)
      have hc : W ψ D.toExtMetric (g i) (z.1, z.2) < t / ENNReal.ofReal (B * c₀) := by
        rw [ENNReal.lt_div_iff_mul_lt (.inl hBc.ne') (.inl ENNReal.ofReal_ne_top), mul_comm, ← hA, ← congrFun hpA i]
        exact ht1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (star hd h hV hr (g i) hc hρ) (Eventually.of_forall fun _ => zero_le) ?_
      filter_upwards [hφ] with n hn
      refine measure_mono fun ω hω hex => ?_
      obtain ⟨x', hx', y', hy', h2⟩ := hex
      refine (hω (x', y') ⟨hx', hy'⟩).not_ge ?_
      have h3 := hn (dil (r n) (V ω) + g i) (x', y')
      rw [← add_assoc, ← add_assoc] at h3
      refine h3.trans ((mul_le_mul' le_rfl h2.le).trans ?_)
      rw [← mul_assoc, ← ENNReal.ofReal_mul hB.le, ENNReal.mul_div_cancel hBc.ne' ENNReal.ofReal_ne_top]
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hpA
      refine ⟨{q | (q i).1 ≠ A i}, (isOpen_ne.preimage (continuous_fst.comp (continuous_apply i))).mem_nhds hi, ?_⟩
      have : ∀ n, {ω | (fun i => (A i, pLSC ψ (φ' n + dil (r n) (V ω) + g i))) ∈ {q : ℕ → LSC d × LSC d | (q i).1 ≠ A i}} = ∅ := fun n => by
        ext ω; simp
      simp only [this, measure_empty]
      exact tendsto_const_nhds
  choose! N hN hN0 using key
  obtain ⟨t, ht, hcov⟩ := hU.isClosed_compl.isCompact.elim_nhds_subcover N hN
  have h1 : Tendsto (fun n => ∑ p ∈ t, P {ω | (fun i => (A i, pLSC ψ (φ' n + dil (r n) (V ω) + g i))) ∈ N p}) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum t fun p hp => hN0 p (ht p hp)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le) fun n => ?_
  refine le_trans (measure_mono fun ω hω => ?_) (measure_biUnion_finset_le t _)
  obtain ⟨p, hp, h2⟩ := mem_iUnion₂.1 (hcov hω)
  exact mem_iUnion₂.2 ⟨p, hp, h2⟩

end AlmostSureLFPP.Upc
