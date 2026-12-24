import ChargeContinuity.SkelS
import AllChargeCovariance.PulFun

/-!
# One Borel map gives the limits

`main : Skel.StS9b d`, for every `d`.

* `exists_lim`: a sequence of Borel maps into a Polish space has one Borel map which is the limit wherever the limit exists.
* `exists_near`: for a list `e` of points which is dense in `J` there are Borel indices `k_n(t)`, `t ∈ J`, with `|e(k_n(t)) - t| < 1/(n+1)`.
* `main`: `(g,t) ↦ D_{e(k_n(t))}(g)` is Borel; the limit is taken in the compact space of epigraphs, and a Borel left inverse of `LSCMetric → epigraphs` goes back (`LSCMetric` is standard Borel, so this embedding is a Borel embedding).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric
open scoped Distributions ENNReal

namespace ChargeContinuity.S9b

/-- one Borel map which is the limit wherever the limit exists -/
theorem exists_lim {Ω α : Type*} [MeasurableSpace Ω] [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α] [PolishSpace α] [Nonempty α] {G : ℕ → Ω → α} (hG : ∀ n, Measurable (G n)) :
    ∃ L : Ω → α, Measurable L ∧ ∀ ω c, Tendsto (fun n => G n ω) atTop (𝓝 c) → L ω = c := by
  classical
  let A : Set Ω := {ω | ∃ c, Tendsto (fun n => G n ω) atTop (𝓝 c)}
  have hA : MeasurableSet A := measurableSet_exists_tendsto hG
  let a : α := Classical.arbitrary α
  have h : ∀ ω, ∃ c, Tendsto (fun n => A.piecewise (G n) (fun _ => a) ω) atTop (𝓝 c) := fun ω => by
    by_cases hω : ω ∈ A
    · obtain ⟨c, hc⟩ := id hω
      exact ⟨c, by simpa only [piecewise_eq_of_mem _ _ _ hω] using hc⟩
    · exact ⟨a, by simpa only [piecewise_eq_of_notMem _ _ _ hω] using tendsto_const_nhds⟩
  choose L hL using h
  refine ⟨L, measurable_of_tendsto_metrizable (fun n => (hG n).piecewise hA measurable_const) (tendsto_pi_nhds.2 hL), fun ω c hc => ?_⟩
  have hω : ω ∈ A := ⟨c, hc⟩
  have h1 := hL ω
  simp only [piecewise_eq_of_mem _ _ _ hω] at h1
  exact tendsto_nhds_unique h1 hc

/-- Borel indices of near points -/
theorem exists_near {e : ℕ → ℝ} {J : Set ℝ} (hJ : J ⊆ closure (range e)) :
    ∃ k : ℕ → J → ℕ, (∀ n, Measurable (k n)) ∧ ∀ t : J, Tendsto (fun n => e (k n t)) atTop (𝓝 (t : ℝ)) := by
  classical
  have h : ∀ (n : ℕ) (t : J), ∃ i : ℕ, dist (e i) (t : ℝ) < 1 / ((n : ℝ) + 1) := fun n t => by
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := Metric.mem_closure_iff.1 (hJ t.2) (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨i, by rwa [dist_comm]⟩
  refine ⟨fun n t => Nat.find (h n t), fun n => measurable_find (h n) fun i => measurableSet_lt (measurable_const.dist measurable_subtype_coe) measurable_const, fun t => ?_⟩
  exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => (Nat.find_spec (h n t)).le) tendsto_one_div_add_atTop_nhds_zero_nat)

variable {d : ℕ}

/-- a Borel left inverse of `LSCMetric → epigraphs` -/
theorem exists_leftInv [MeasurableSpace (Appendix.EpigraphFun (Space d × Space d))] [BorelSpace (Appendix.EpigraphFun (Space d × Space d))] :
    ∃ r : Appendix.EpigraphFun (Space d × Space d) → LSCMetric (Space d), Measurable r ∧ ∀ D, r (LSCMetric.toEpigraph D) = D := by
  have := AllChargeCovariance.Pul.std_lscMetric (d := d)
  have hm : Measurable (LSCMetric.toEpigraph (α := Space d)) := LSCMetric.isEmbedding_toEpigraph.continuous.measurable
  obtain ⟨r, hr, h⟩ := (hm.measurableEmbedding LSCMetric.toEpigraph_injective).exists_measurable_extend measurable_id fun _ => ⟨ST.euclid d⟩
  exact ⟨r, hr, fun D => congrFun h D⟩

/-- **`StS9b`.** -/
theorem main [NeZero d] : Skel.StS9b d := by
  classical
  intro S J D hSc _ hJ hD
  rcases S.eq_empty_or_nonempty with rfl | hne
  · have hJ0 : J = ∅ := by simpa using hJ
    subst hJ0
    exact ⟨fun _ _ => ST.euclid d, @measurable_const _ _ _ (_) _, fun _ t ht => absurd ht (notMem_empty t)⟩
  obtain ⟨e, rfl⟩ := hSc.exists_eq_range hne
  obtain ⟨k, hk, hlim⟩ := exists_near hJ
  let _ : MeasurableSpace (Distr d) := AllChargeCovariance.cylinder ⊤
  let _ : MeasurableSpace (Appendix.EpigraphFun (Space d × Space d)) := borel _
  have : BorelSpace (Appendix.EpigraphFun (Space d × Space d)) := ⟨rfl⟩
  have : Nonempty (Appendix.EpigraphFun (Space d × Space d)) := ⟨LSCMetric.toEpigraph (ST.euclid d)⟩
  obtain ⟨r, hr, hrD⟩ := exists_leftInv (d := d)
  have hF : Measurable fun q : Distr d × ℕ => LSCMetric.toEpigraph (D (e q.2) q.1) :=
    measurable_from_prod_countable_left fun i => LSCMetric.isEmbedding_toEpigraph.continuous.measurable.comp (hD (e i) (mem_range_self i))
  have hG : ∀ n, Measurable fun p : Distr d × J => LSCMetric.toEpigraph (D (e (k n p.2)) p.1) := fun n =>
    hF.comp (measurable_fst.prodMk ((hk n).comp measurable_snd))
  obtain ⟨L, hL, hLlim⟩ := exists_lim hG
  refine ⟨fun g t => if h : t ∈ J then r (L (g, ⟨t, h⟩)) else ST.euclid d, ?_, fun g t ht M hM => ?_⟩
  · have h1 : (fun p : Distr d × J => if h : (p.2 : ℝ) ∈ J then r (L (p.1, ⟨p.2, h⟩)) else ST.euclid d) = fun p => r (L p) := funext fun p => dite_eq_left p.2.2
    exact h1 ▸ hr.comp hL
  · have h1 := (ST.lscConverges_iff _ _).1 (hM (fun n => e (k n ⟨t, ht⟩)) (fun n => mem_range_self _) (hlim ⟨t, ht⟩))
    have h2 := hLlim (g, ⟨t, ht⟩) _ ((LSCMetric.isEmbedding_toEpigraph.continuous.tendsto M).comp h1)
    simp only [dite_eq_left ht, h2, hrD]

end ChargeContinuity.S9b
