import NonposCharge.Defs.S14
import NonposCharge.Proofs.S14AxPath
import PositiveQMetric.Appendix.A12Compact
import Mathlib.Analysis.Convex.PartitionOfUnity

/-!
# Lemma 14.1 (`lem:axregular`): `X_η` is locally regular

The weight of Step 2 is deterministic here: by the lemma of Borel and Cantelli there are constants `c_n > 0` such that almost surely
`X_η(x,y) ≥ c_n` for `|x| ≤ n`, `|y| = n + 1` and all large `n`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

/-- The infimum of a metric over a compact set of pairs is a measurable function of the metric. -/
theorem measurable_iInf_compact {S : Set (Space d × Space d)} (hS : IsCompact S) :
    Measurable fun D : LSCMetric (Space d) => ⨅ p ∈ S, D p := by
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  have h : LowerSemicontinuous fun q : LSCMetric (Space d) × S => q.1 q.2 :=
    Appendix.EpigraphFun.lowerSemicontinuous_eval.comp
      ((LSCMetric.isEmbedding_toEpigraph.continuous.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  have h1 := (Appendix.lowerSemicontinuous_iInf_compact_parameter h).measurable
  have he : (fun D : LSCMetric (Space d) => ⨅ p ∈ S, D p) = fun D : LSCMetric (Space d) => ⨅ p : S, D p :=
    funext fun D => iInf_subtype'
  rw [he]; exact h1

/-- A continuous function which is at least `b n` outside the open ball of radius `n`, for all `n`. -/
theorem exists_large_continuous (b : ℕ → ℝ) : ∃ g : C(Space d, ℝ), ∀ (z : Space d) (n : ℕ), (n : ℝ) ≤ ‖z‖ → b n ≤ g z := by
  obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local_const (X := Space d) (E := ℝ)
    (t := fun z => {c | ∀ n : ℕ, (n : ℝ) ≤ ‖z‖ → b n ≤ c}) (fun z => by
      intro x hx y hy s t hs ht hst n hn
      have h1 := hx n hn; have h2 := hy n hn
      simp only [smul_eq_mul]
      obtain rfl : t = 1 - s := by linarith
      nlinarith) fun z => by
    obtain ⟨m, hm⟩ := exists_nat_gt ‖z‖
    refine ⟨∑ n ∈ Finset.range m, |b n|, ?_⟩
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hm)] with y hy n hn
    have hnm : n < m := by exact_mod_cast hn.trans_lt hy
    exact (le_abs_self _).trans
      (Finset.single_le_sum (f := fun n => |b n|) (fun i _ => abs_nonneg _) (Finset.mem_range.2 hnm))
  exact ⟨g, hg⟩

/-- A positive measurable function is at least some constant `c > 0` outside an event of small probability. -/
theorem exists_level {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {m : Ω → ℝ≥0∞}
    (hm : Measurable m) (hpos : ∀ ω, 0 < m ω) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ P {ω | m ω < ENNReal.ofReal c} < ε := by
  let s : ℕ → Set Ω := fun k => {ω | m ω < ENNReal.ofReal (1 / ((k : ℝ) + 1))}
  have hs : Antitone s := fun i j hij ω hω =>
    lt_of_lt_of_le hω (ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)))
  have hlim : Tendsto (fun k : ℕ => ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have he : ⋂ k, s k = ∅ := eq_empty_of_forall_notMem fun ω hω => by
    obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds (hpos ω))).exists
    exact lt_asymm hk (mem_iInter.1 hω k)
  have h := tendsto_measure_iInter_atTop (μ := P) (s := s)
    (fun k => (measurableSet_lt hm measurable_const).nullMeasurableSet) hs ⟨0, measure_ne_top _ _⟩
  rw [he, measure_empty] at h
  obtain ⟨k, hk⟩ := (h.eventually (gt_mem_nhds hε)).exists
  exact ⟨1 / ((k : ℝ) + 1), by positivity, hk⟩

/-- **Lemma 14.1** (`lem:axregular`): for every admissible input `η`, almost surely `X_η` is a locally regular metric. -/
theorem axioms_locallyRegular (hd : 3 ≤ d) {ξ q : ℝ} (hξ : 0 < ξ) {X : Distribution d → LSCMetric (Space d)}
    (hX : IsStrongExpMetric ξ q X) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (η : Ω → Distribution d) (hη : IsLGFPlusCont η P) : ∀ᵐ ω ∂P, IsLocallyRegular (X (η ω)).toExtMetric := by
  let S : ℕ → Set (Space d × Space d) := fun n => Metric.closedBall 0 (n : ℝ) ×ˢ Metric.sphere 0 ((n : ℝ) + 1)
  have hS : ∀ n, IsCompact (S n) := fun n => (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have hSne : ∀ n, ∀ p ∈ S n, p.1 ≠ p.2 := fun n p hp h => by
    have h1 := hp.1; have h2 := hp.2
    rw [Metric.mem_closedBall, dist_zero_right, h] at h1
    rw [mem_sphere_zero_iff_norm] at h2
    linarith
  obtain ⟨ε, hε, hsum⟩ := ENNReal.exists_pos_sum_of_countable' (one_ne_zero (α := ℝ≥0∞)) ℕ
  choose c hc hPc using fun n => exists_level P ((measurable_iInf_compact (hS n)).comp (hX.measurable.comp hη.1))
    (fun ω => iInf_compact_pos (X (η ω)) (hS n) (hSne n)) (hε n)
  have hBC := ae_eventually_notMem (ne_top_of_le_ne_top ENNReal.one_ne_top
    ((ENNReal.tsum_le_tsum fun n => (hPc n).le).trans hsum.le))
  obtain ⟨g, hg⟩ := exists_large_continuous (d := d) fun n => Real.log (n / c n) / ξ
  have hη' : IsLGFPlusCont (fun ω => addFun (η ω) g) P := hη.addFun (g := fun _ => g) measurable_const
  filter_upwards [hBC, hX.weyl P η hη, hX.weyl P _ hη', hX.length P η hη] with ω h1 h2 h3 h4
  obtain ⟨N, hN⟩ := eventually_atTop.1 h1
  refine isLocallyRegular_of_shells (X (η ω)) (X (addFun (η ω) g)) h4 (w := fun z => Real.exp (ξ * (-g) z)) (fun x y => ?_)
    (N := N + 1) fun n hn x hx y hy => ?_
  · have h := h3 (-g) x y
    rwa [addFun_neg] at h
  · rw [h2 g x y]
    refine weyl_shell_ge (X (η ω)) (hc n) (fun x hx y hy => ?_) (fun z hz => ?_) hx hy
    · exact (not_lt.1 (hN n (by omega))).trans (iInf₂_le (x, y) ⟨hx, hy⟩)
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have h5 := hg z n hz
      rw [div_le_iff₀ hξ] at h5
      rw [← Real.log_le_iff_le_exp (div_pos hn0 (hc n)), mul_comm]
      exact h5

end NonposCharge.Proofs
