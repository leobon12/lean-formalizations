import AlmostSureLFPP.UpcBase
import AlmostSureLFPP.UpcPair

/-!
# Closeness to a closed set, and the scaling `L ↦ e^t L` of lsc functions

`Nr P K x`: the random elements `x_n` of a compact space are close to `K` with probability `→ 1`. `nr_image`: this survives a continuous map which depends on real parameters which converge in probability. `scl t` is the scaling.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge
open AlmostSureLFPP.Skel
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Upc

/-- `x_n` is close to `K` with probability `→ 1` -/
def Nr {X Ω : Type} [TopologicalSpace X] [MeasurableSpace Ω] (P : Measure Ω) (K : Set X) (x : ℕ → Ω → X) : Prop := ∀ U : Set X, IsOpen U → K ⊆ U → Tendsto (fun n => P {ω | x n ω ∉ U}) atTop (𝓝 0)

theorem Nr.congr {X Ω : Type} [TopologicalSpace X] [MeasurableSpace Ω] {P : Measure Ω} {K : Set X} {x x' : ℕ → Ω → X} (h : Nr P K x) (he : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, x n ω = x' n ω) : Nr P K x' := fun U hU hK =>
  (h U hU hK).congr' (he.mono fun n hn => measure_congr (hn.mono fun ω hω => by
    simp only [eq_iff_iff]
    change (x n ω ∉ U) ↔ (x' n ω ∉ U)
    rw [hω]))

theorem nr_image {X Y Ω : Type} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {K : Set X} (hK : IsClosed K) {K' : Set Y} {Φ : (ℝ × ℝ) × X → Y} (hΦ : Continuous Φ)
    (h : ∀ t, ∀ x ∈ K, Φ ((t, t), x) ∈ K') {x : ℕ → Ω → X} (hx : Nr P K x) {c : Ω → ℝ} (hc : Measurable c) {c' : ℕ → Ω → ℝ} (hcc : TendstoInMeasure P c' atTop c) : Nr P K' fun n ω => Φ ((c ω, c' n ω), x n ω) := by
  intro U hU hKU
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  have hη3 : 0 < η / 3 := ENNReal.div_pos hη.ne' (by norm_num)
  -- the parameters are bounded
  obtain ⟨R, hR⟩ : ∃ R : ℕ, P {ω | (R : ℝ) < |c ω|} ≤ η / 3 := by
    have h1 : Antitone fun R : ℕ => {ω | (R : ℝ) < |c ω|} := fun R R' hR ω hω => lt_of_le_of_lt (by exact_mod_cast hR) (show (R' : ℝ) < _ from hω)
    have h2 := tendsto_measure_iInter_atTop (μ := P) (fun R : ℕ => (measurableSet_lt (measurable_const (a := (R : ℝ))) hc.abs).nullMeasurableSet) h1 ⟨0, measure_ne_top _ _⟩
    have h3 : ⋂ R : ℕ, {ω | (R : ℝ) < |c ω|} = ∅ := by
      ext ω
      simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_lt]
      exact exists_nat_ge _
    rw [h3, measure_empty] at h2
    exact ((ENNReal.tendsto_nhds_zero.1 h2) _ hη3).exists
  -- the tube
  let D : Set (ℝ × ℝ) := (fun t => (t, t)) '' Icc (-(R : ℝ)) R
  have hD : IsCompact D := isCompact_Icc.image (by fun_prop)
  obtain ⟨u, v, hu, hv, hDu, hKv, huv⟩ := generalized_tube_lemma hD hK.isCompact (hU.preimage hΦ) (by
    rintro ⟨_, y⟩ ⟨⟨t, -, rfl⟩, hy⟩
    exact hKU (h t y hy))
  obtain ⟨δ, hδ, hδu⟩ := hD.exists_thickening_subset_open hu hDu
  have h1 := (ENNReal.tendsto_nhds_zero.1 (hx v hv hKv)) _ hη3
  have h2 := (ENNReal.tendsto_nhds_zero.1 (tendstoInMeasure_iff_norm.1 hcc δ hδ)) _ hη3
  filter_upwards [h1, h2] with n h1 h2
  calc P {ω | Φ ((c ω, c' n ω), x n ω) ∉ U} ≤ P ({ω | (R : ℝ) < |c ω|} ∪ {ω | δ ≤ ‖c' n ω - c ω‖} ∪ {ω | x n ω ∉ v}) := measure_mono fun ω hω => by
        by_contra hno
        simp only [mem_union, mem_ofPred_eq, not_or, not_lt, not_le, not_not] at hno
        obtain ⟨⟨a1, a2⟩, a3⟩ := hno
        refine hω (huv (mk_mem_prod (hδu (Metric.mem_thickening_iff.2 ⟨(c ω, c ω), ⟨c ω, abs_le.1 a1, rfl⟩, ?_⟩)) a3))
        rw [Prod.dist_eq]
        simpa [Real.dist_eq, hδ] using a2
    _ ≤ η / 3 + η / 3 + η / 3 := (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add hR h2)) h1)
    _ = η := ENNReal.add_thirds η

variable {d : ℕ}

/-- `e^t L` -/
def scl (t : ℝ) (L : LSC d) : LSC d := ⟨fun p => ENNReal.ofReal (Real.exp t) * L p, (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp_lowerSemicontinuous L.2 fun _ _ h => mul_le_mul_right h _⟩

@[simp] theorem scl_apply (t : ℝ) (L : LSC d) (p : Space d × Space d) : scl t L p = ENNReal.ofReal (Real.exp t) * L p := rfl

theorem lsc_ext {L L' : LSC d} (h : ∀ p, L p = L' p) : L = L' := Subtype.ext (funext h)

theorem scl_scl (s t : ℝ) (L : LSC d) : scl s (scl t L) = scl (s + t) L := lsc_ext fun p => by
  rw [scl_apply, scl_apply, scl_apply, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]

theorem scl_zero (L : LSC d) : scl 0 L = L := lsc_ext fun p => by simp

theorem continuous_scl : Continuous fun q : ℝ × LSC d => scl q.1 q.2 := by
  have : TopologicalSpace.MetrizableSpace (LSC d) := (Appendix.epigraph_topology (Space d × Space d)).2.1
  refine continuous_iff_seqContinuous.2 fun q q₀ hq => ?_
  have h1 : Tendsto (fun n => ENNReal.ofReal (Real.exp (q n).1)) atTop (𝓝 (ENNReal.ofReal (Real.exp q₀.1))) :=
    ENNReal.tendsto_ofReal ((Real.continuous_exp.tendsto _).comp ((continuous_fst.tendsto _).comp hq))
  have h0 : ENNReal.ofReal (Real.exp q₀.1) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have h2 := (lsc_tendsto_iff _ _).1 ((continuous_snd.tendsto q₀).comp hq)
  refine (lsc_tendsto_iff _ _).2 ⟨fun z x hz => ?_, fun x => ?_⟩
  · have h3 := h2.1 z x hz
    calc ENNReal.ofReal (Real.exp q₀.1) * q₀.2 x ≤ liminf (fun n => ENNReal.ofReal (Real.exp (q n).1)) atTop * liminf (fun n => (q n).2 (z n)) atTop := mul_le_mul' h1.liminf_eq.ge h3
      _ ≤ _ := ENNReal.le_liminf_mul
  · obtain ⟨z, hz, hz'⟩ := h2.2 x
    exact ⟨z, hz, ENNReal.Tendsto.mul h1 (.inl h0) hz' (.inr ENNReal.ofReal_ne_top)⟩

end AlmostSureLFPP.Upc
