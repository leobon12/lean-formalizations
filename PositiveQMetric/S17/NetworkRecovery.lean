import PositiveQMetric.S17.Inputs
import PositiveQMetric.S17.Arms
import PositiveQMetric.S17.NetworkAttachment
import PositiveQMetric.S12.IntrinsicPaths
import PositiveQMetric.S12.WeightedTopology
import Mathlib.Topology.MetricSpace.Thickening
import SupercriticalLQGUniqueness.B2.DG20Lim.Diagonal

/-!
# Incidence-preserving buffered finite networks

SV-17.8, Lemma 13.22(2), paper text lines 3778–3809, using the rational local
access and buffered weighted recovery of Proposition 12.7, Lemma 12.8 and
Proposition 12.16 (lines 2345–2375, 2575–2618). Vertices are shared literal
points for every incident edge. No embedding of the recovered graph is required.
-/

noncomputable section

open Set Filter TopologicalSpace MeasureTheory
open scoped Topology ENNReal

namespace PositiveQMetric.S17

/-- A finite abstract network realized by actual rectifiable curves in open
buffers. Every edge records its literal endpoint incidences. -/
structure BufferedNetwork {X : Type*} [MetricSpace X] (D : ExtMetric X)
    (V E : Type*) [Fintype V] [Fintype E] where
  source : E → V
  target : E → V
  vertex : V → X
  edge : E → ℝ → X
  edge_curve : ∀ e, D.IsCurve (edge e) 0 1
  edge_continuous : ∀ e, ContinuousOn (edge e) (Icc 0 1)
  edge_finite : ∀ e, D.len (edge e) 0 1 < ∞
  edge_source : ∀ e, edge e 0 = vertex (source e)
  edge_target : ∀ e, edge e 1 = vertex (target e)
  buffer : E → Set X
  open_buffer : ∀ e, IsOpen (buffer e)
  edge_in_buffer : ∀ e, MapsTo (edge e) (Icc 0 1) (buffer e)

/-- The common open neighborhood of one vertex allowed by all incident edges. -/
def BufferedNetwork.vertexBuffer {X : Type*} [MetricSpace X] {D : ExtMetric X}
    {V E : Type*} [Fintype V] [Fintype E] (G : BufferedNetwork D V E) (i : V) : Set X :=
  by
    classical
    exact ⋂ e, if G.source e = i ∨ G.target e = i then G.buffer e else univ

/-- Finitely many open edge buffers have an open common vertex buffer. -/
theorem BufferedNetwork.open_vertexBuffer {X : Type*} [MetricSpace X] {D : ExtMetric X}
    {V E : Type*} [Fintype V] [Fintype E] (G : BufferedNetwork D V E) (i : V) :
    IsOpen (G.vertexBuffer i) := by
  classical
  apply isOpen_iInter_of_finite
  intro e
  split_ifs
  · exact G.open_buffer e
  · exact isOpen_univ

/-- The original vertex lies simultaneously in every incident edge buffer. -/
theorem BufferedNetwork.vertex_mem_vertexBuffer {X : Type*} [MetricSpace X] {D : ExtMetric X}
    {V E : Type*} [Fintype V] [Fintype E] (G : BufferedNetwork D V E) (i : V) :
    G.vertex i ∈ G.vertexBuffer i := by
  classical
  apply mem_iInter.mpr
  intro e
  split_ifs with h
  · rcases h with h | h
    · simpa only [← h, ← G.edge_source e] using
        G.edge_in_buffer e (show (0 : ℝ) ∈ Icc 0 1 by simp)
    · simpa only [← h, ← G.edge_target e] using
        G.edge_in_buffer e (show (1 : ℝ) ∈ Icc 0 1 by simp)
  · exact mem_univ _

/-- Actual internal access below a strict budget supplies an actual metric path,
with its ambient continuity obtained from the metric-to-ambient identity. -/
theorem exists_short_access_curve {X : Type*} [TopologicalSpace X] (D : ExtMetric X)
    (hambient : Continuous D.val) {U : Set X} {x q : X} (hx : x ∈ U) (hq : q ∈ U)
    {η : ℝ} (haccess : D.internal U (⟨x, hx⟩, ⟨q, hq⟩) < ENNReal.ofReal η) :
    ∃ A : ℝ → X, D.IsCurve A 0 1 ∧ ContinuousOn A (Icc 0 1) ∧
      A 0 = x ∧ A 1 = q ∧ MapsTo A (Icc 0 1) U ∧ D.len A 0 1 < ENNReal.ofReal η := by
  obtain ⟨A, hA, hU, h0, h1, hlen, _⟩ :=
    D.exists_lipschitz_curve_of_internal_lt ⟨x, hx⟩ ⟨q, hq⟩
      (ENNReal.ofReal_lt_top) haccess
  exact ⟨A, hA, hambient.comp_continuousOn hA.2, h0, h1, hU, hlen⟩

/-- Constant access works even at a singular point, with zero unweighted cost. -/
theorem constant_access_curve {X : Type*} [TopologicalSpace X] (D : ExtMetric X)
    {U : Set X} {x : X} (hx : x ∈ U) :
    D.IsCurve (fun _ : ℝ => x) 0 1 ∧ ContinuousOn (fun _ : ℝ => x) (Icc 0 1) ∧
      MapsTo (fun _ : ℝ => x) (Icc 0 1) U ∧ D.len (fun _ : ℝ => x) 0 1 = 0 := by
  refine ⟨⟨zero_le_one, continuousOn_const⟩, continuousOn_const, fun _ _ => hx, ?_⟩
  exact eVariationOn.constant_on (by simp)

/-- A literal short vertex-to-rational access route, with both topologies and
its allowed image buffer recorded. -/
structure ShortVertexAccess {X : Type*} [TopologicalSpace X] (D : ExtMetric X)
    (x q : X) (U : Set X) (ε : ℝ) where
  curve : ℝ → X
  metric_curve : D.IsCurve curve 0 1
  ambient_continuous : ContinuousOn curve (Icc 0 1)
  source : curve 0 = x
  target : curve 1 = q
  in_buffer : MapsTo curve (Icc 0 1) U
  length_lt : D.len curve 0 1 < ENNReal.ofReal ε

/-- Choose one access route per abstract vertex, shared by every incident edge.
Prescribed rational vertices and singular vertices are retained exactly; a
singular vertex never receives an invented rational connection. -/
theorem exists_shared_vertex_access {X V : Type*} [MetricSpace X]
    (D : ExtMetric X) (hambient : Continuous D.val) (Q : Set X)
    (haccess : LocalRationalAccessInput D Q) (v : V → X) (U : V → Set X)
    (hU : ∀ i, IsOpen (U i)) (hvU : ∀ i, v i ∈ U i)
    (fixed : Set V) (hfixed : ∀ i ∈ fixed, v i ∈ Q)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) :
    ∃ q : ℕ → V → X,
      ∃ _A : ∀ n i, ShortVertexAccess D (v i) (q n i)
          (U i ∩ Metric.ball (v i) (ε n)) (ε n),
        (∀ n i, D.Nonsingular (v i) → q n i ∈ Q) ∧
        ∀ n i, i ∈ fixed ∨ ¬ D.Nonsingular (v i) → q n i = v i := by
  classical
  have hex (n : ℕ) (i : V) : ∃ q : X,
      ∃ A : ShortVertexAccess D (v i) q (U i ∩ Metric.ball (v i) (ε n)) (ε n),
        (D.Nonsingular (v i) → q ∈ Q) ∧
          (i ∈ fixed ∨ ¬ D.Nonsingular (v i) → q = v i) := by
    let W := U i ∩ Metric.ball (v i) (ε n)
    have hvW : v i ∈ W := ⟨hvU i, Metric.mem_ball_self (hε n)⟩
    by_cases hkeep : i ∈ fixed ∨ ¬ D.Nonsingular (v i)
    · have hc := constant_access_curve D hvW
      refine ⟨v i, ⟨fun _ => v i, hc.1, hc.2.1, rfl, rfl, hc.2.2.1, ?_⟩, ?_, fun _ => rfl⟩
      · rw [hc.2.2.2]
        exact ENNReal.ofReal_pos.mpr (hε n)
      · intro hns
        rcases hkeep with hfix | hsing
        · exact hfixed i hfix
        · exact False.elim (hsing hns)
    · have hns : D.Nonsingular (v i) := not_not.mp (not_or.mp hkeep).2
      obtain ⟨q, hqW, hqQ, hcost⟩ := haccess W ((hU i).inter Metric.isOpen_ball)
        (v i) hvW hns (ε n) (hε n)
      obtain ⟨P, hP, hPa, h0, h1, hbuf, hlen⟩ :=
        exists_short_access_curve D hambient hvW hqW hcost
      exact ⟨q, ⟨P, hP, hPa, h0, h1, hbuf, hlen⟩, fun _ => hqQ,
        fun h => False.elim (hkeep h)⟩
  choose q A hQ hfix using hex
  exact ⟨q, A, hQ, hfix⟩

/-- Access routes confined to shrinking Euclidean balls converge uniformly to
their vertex. This supplies the small endpoint blocks in network recovery. -/
theorem ShortVertexAccess.tendstoUniformlyOn {X : Type*} [MetricSpace X]
    {D : ExtMetric X} {x : X} {q : ℕ → X} {U : Set X} {ε : ℕ → ℝ}
    (A : ∀ n, ShortVertexAccess D x (q n) (U ∩ Metric.ball x (ε n)) (ε n))
    (hε : Tendsto ε atTop (𝓝 0)) :
    TendstoUniformlyOn (fun n => (A n).curve) (fun _ => x) atTop (Icc 0 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  filter_upwards [hε.eventually (gt_mem_nhds hδ)] with n hn t ht
  have ht' : dist x ((A n).curve t) < ε n := by
    simpa only [Metric.mem_ball, dist_comm] using ((A n).in_buffer ht).2
  exact ht'.trans hn

/-- The very same chosen vertex position is used for all incidences and
converges to the original position. -/
theorem ShortVertexAccess.vertex_tendsto {X : Type*} [MetricSpace X]
    {D : ExtMetric X} {x : X} {q : ℕ → X} {U : Set X} {ε : ℕ → ℝ}
    (A : ∀ n, ShortVertexAccess D x (q n) (U ∩ Metric.ball x (ε n)) (ε n))
    (hε : Tendsto ε atTop (𝓝 0)) : Tendsto q atTop (𝓝 x) := by
  have h := (ShortVertexAccess.tendstoUniformlyOn A hε).tendsto_at
    (show (1 : ℝ) ∈ Icc 0 1 by simp)
  simpa only [(A _).target] using h

/-- The actual unweighted cost of every small access tends to zero. -/
theorem ShortVertexAccess.length_tendsto_zero {X : Type*} [MetricSpace X]
    {D : ExtMetric X} {x : X} {q : ℕ → X} {U : Set X} {ε : ℕ → ℝ}
    (A : ∀ n, ShortVertexAccess D x (q n) (U ∩ Metric.ball x (ε n)) (ε n))
    (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => D.len (A n).curve 0 1) atTop (𝓝 0) := by
  have hbound : Tendsto (fun n => ENNReal.ofReal (ε n)) atTop (𝓝 0) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hε
    change Tendsto (fun n => ENNReal.ofReal (ε n)) atTop (𝓝 (ENNReal.ofReal 0)) at h
    rwa [ENNReal.ofReal_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
    (fun _ => bot_le) (fun n => (A n).length_lt.le)

/-- Positive continuous weights have vanishing cost on the same shrinking
accesses. The proof uses a fixed local upper bound for the actual weight. -/
theorem ShortVertexAccess.weightedLength_tendsto_zero {X : Type*} [MetricSpace X]
    {D : ExtMetric X} {x : X} {q : ℕ → X} {U : Set X} {ε : ℕ → ℝ}
    (A : ∀ n, ShortVertexAccess D x (q n) (U ∩ Metric.ball x (ε n)) (ε n))
    (hε : Tendsto ε atTop (𝓝 0)) (w : PositiveWeight X) :
    Tendsto (fun n => D.weightedLen w (A n).curve 0 1) atTop (𝓝 0) := by
  let M : ℝ := w x + 1
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp
    (isOpen_lt w.continuous continuous_const) x (show w x < M by dsimp [M]; linarith)
  have hbound : ∀ᶠ n in atTop,
      D.weightedLen w (A n).curve 0 1 ≤ ENNReal.ofReal M * D.len (A n).curve 0 1 := by
    filter_upwards [hε.eventually (gt_mem_nhds hδ)] with n hn
    apply HigherDimLQGMetric.weightedLength_le_ofReal_mul_curveLength
    intro t ht
    apply le_of_lt
    apply hball
    exact lt_trans ((A n).in_buffer ht).2 hn
  have hupper : Tendsto
      (fun n => ENNReal.ofReal M * D.len (A n).curve 0 1) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal M)
      (ShortVertexAccess.length_tendsto_zero A hε) (Or.inr ENNReal.ofReal_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun _ => bot_le) hbound

/-- Finite distance transports nonsingularity, including coincident endpoints. -/
theorem nonsingular_of_finiteDist {X : Type*} (D : ExtMetric X) {x y : X}
    (hxy : D.FiniteDist x y) (hx : D.Nonsingular x) : D.Nonsingular y := by
  by_cases h : y = x
  · exact h.symm ▸ hx
  · exact ⟨x, Ne.symm h, by simpa only [ExtMetric.FiniteDist, D.comm y x] using hxy⟩

/-- Finite variation from a singular starting point forces a constant curve. -/
theorem curve_constant_of_singular {X : Type*} (D : ExtMetric X) (P : ℝ → X)
    (hfinite : D.len P 0 1 < ∞) (hsing : ¬ D.Nonsingular (P 0)) :
    ∀ t ∈ Icc (0 : ℝ) 1, P t = P 0 := by
  intro t ht
  by_contra hne
  apply hsing
  exact ⟨P t, hne, (D.le_len P ht.1).trans_lt
    ((D.len_subinterval_le P le_rfl ht.2).trans_lt hfinite)⟩

/-- A finite edge beginning at a singular point is constant on its whole
parameter interval. Thus all its endpoint incidences can be retained exactly. -/
theorem BufferedNetwork.edge_constant_of_singular {X : Type*} [MetricSpace X]
    {D : ExtMetric X} {V E : Type*} [Fintype V] [Fintype E]
    (G : BufferedNetwork D V E) (e : E)
    (hsing : ¬ D.Nonsingular (G.vertex (G.source e))) :
    ∀ t ∈ Icc (0 : ℝ) 1, G.edge e t = G.vertex (G.source e) := by
  have h := curve_constant_of_singular D (G.edge e) (G.edge_finite e)
    (by simpa only [G.edge_source e] using hsing)
  simpa only [G.edge_source e] using h

/-- Both endpoints of a finite network edge belong to the same nonsingular
component whenever one endpoint is nonsingular. -/
theorem BufferedNetwork.target_nonsingular {X : Type*} [MetricSpace X]
    {D : ExtMetric X} {V E : Type*} [Fintype V] [Fintype E]
    (G : BufferedNetwork D V E) (e : E)
    (hsrc : D.Nonsingular (G.vertex (G.source e))) :
    D.Nonsingular (G.vertex (G.target e)) := by
  apply nonsingular_of_finiteDist D _ hsrc
  change D (G.vertex (G.source e), G.vertex (G.target e)) < ∞
  simpa only [G.edge_source, G.edge_target] using
    (D.le_len (G.edge e) zero_le_one).trans_lt (G.edge_finite e)

/-- Reversing a vertex access preserves actual metric continuity. -/
theorem isCurve_reverse_unit {X : Type*} (D : ExtMetric X) {P : ℝ → X}
    (hP : D.IsCurve P 0 1) : D.IsCurve (fun t => P (1 - t)) 0 1 := by
  refine ⟨zero_le_one, hP.2.comp (by fun_prop) ?_⟩
  intro t ht
  exact ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- Reversing a vertex access preserves its ambient continuity. -/
theorem continuousOn_reverse_unit {X : Type*} [TopologicalSpace X] {P : ℝ → X}
    (hP : ContinuousOn P (Icc (0 : ℝ) 1)) :
    ContinuousOn (fun t => P (1 - t)) (Icc (0 : ℝ) 1) := by
  refine hP.comp (by fun_prop) ?_
  intro t ht
  exact ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- Reflection preserves the weighted cost, using the pinned weighted calculus. -/
theorem weightedLen_reverse_unit {X : Type*} (D : ExtMetric X) (w : X → ℝ)
    (P : ℝ → X) : D.weightedLen w (fun t => P (1 - t)) 0 1 = D.weightedLen w P 0 1 := by
  simpa only [ExtMetric.weightedLen, Function.comp_def, zero_add] using
    (HigherDimLQGMetric.weightedLength_comp_reflect (w := w ∘ D.val) (P := D.pt ∘ P)
      0 1)

/-- A constant actual curve has zero cost under every common weight. -/
theorem weightedLen_zero_of_constant_on {X : Type*} (D : ExtMetric X) (w : X → ℝ)
    {P : ℝ → X} {x : X} (hP : ∀ t ∈ Icc (0 : ℝ) 1, P t = x) :
    D.weightedLen w P 0 1 = 0 := by
  have hlen : D.len P 0 1 = 0 :=
    eVariationOn.constant_on (by
      rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
      simp only [Function.comp_apply, hP s hs, hP t ht])
  apply le_antisymm _ bot_le
  calc
    D.weightedLen w P 0 1 ≤ ENNReal.ofReal (w x) * D.len P 0 1 :=
      HigherDimLQGMetric.weightedLength_le_ofReal_mul_curveLength
        (fun t ht => by simpa only [Function.comp_apply, ExtMetric.val_pt, hP t ht] using (le_refl (w x)))
    _ = 0 := by rw [hlen, mul_zero]

/-- Every incident edge contains the common source access buffer. -/
theorem BufferedNetwork.vertexBuffer_subset_source {X : Type*} [MetricSpace X]
    {D : ExtMetric X} {V E : Type*} [Fintype V] [Fintype E]
    (G : BufferedNetwork D V E) (e : E) :
    G.vertexBuffer (G.source e) ⊆ G.buffer e := by
  classical
  intro x hx
  have he := mem_iInter.mp hx e
  change x ∈ (if G.source e = G.source e ∨ G.target e = G.source e then G.buffer e else univ) at he
  rwa [ite_eq_left (Or.inl rfl)] at he

/-- Every incident edge contains the common target access buffer. -/
theorem BufferedNetwork.vertexBuffer_subset_target {X : Type*} [MetricSpace X]
    {D : ExtMetric X} {V E : Type*} [Fintype V] [Fintype E]
    (G : BufferedNetwork D V E) (e : E) :
    G.vertexBuffer (G.target e) ⊆ G.buffer e := by
  classical
  intro x hx
  have he := mem_iInter.mp hx e
  change x ∈ (if G.source e = G.target e ∨ G.target e = G.target e then G.buffer e else univ) at he
  rwa [ite_eq_left (Or.inr rfl)] at he

/-- Unit-interval reflection preserves unweighted path cost. -/
theorem len_reverse_unit {X : Type*} (D : ExtMetric X) (P : ℝ → X) :
    D.len (fun t => P (1 - t)) 0 1 = D.len P 0 1 := by
  simpa only [zero_add] using D.len_reverse P (a := (0 : ℝ)) (b := (1 : ℝ)) zero_le_one

/-- SV-17.8's common rationalization stage. One shared vertex is chosen for
all incident edges; every edge is obtained by attaching the corresponding
short accesses. Singular vertices are kept fixed, and their incident curves
are constant by `BufferedNetwork.edge_constant_of_singular`. -/
theorem rationalize_buffered_network {X : Type*} [MetricSpace X]
    (D : ExtMetric X) (hambient : Continuous D.val) (Q : Set X)
    (haccess : LocalRationalAccessInput D Q)
    {V E : Type*} [Fintype V] [Fintype E] (G : BufferedNetwork D V E)
    (fixed : Set V) (hfixed : ∀ i ∈ fixed, G.vertex i ∈ Q)
    (m : ℕ) (w : Fin m → PositiveWeight X) :
    ∃ (q : ℕ → V → X) (Pj : ℕ → E → ℝ → X),
      (∀ j i, D.Nonsingular (G.vertex i) → q j i ∈ Q) ∧
      (∀ j i, i ∈ fixed ∨ ¬ D.Nonsingular (G.vertex i) → q j i = G.vertex i) ∧
      (∀ i, Tendsto (fun j => q j i) atTop (𝓝 (G.vertex i))) ∧
      (∀ e, TendstoUniformlyOn (fun j => Pj j e) (G.edge e) atTop (Icc 0 1)) ∧
      (∀ j e, D.IsCurve (Pj j e) 0 1 ∧ ContinuousOn (Pj j e) (Icc 0 1) ∧
        MapsTo (Pj j e) (Icc 0 1) (G.buffer e) ∧
        Pj j e 0 = q j (G.source e) ∧ Pj j e 1 = q j (G.target e) ∧
        D.len (Pj j e) 0 1 < ∞) ∧
      (∀ e, Tendsto (fun j => D.len (Pj j e) 0 1) atTop (𝓝 (D.len (G.edge e) 0 1))) ∧
      ∀ e k, Tendsto (fun j => D.weightedLen (w k) (Pj j e) 0 1) atTop
        (𝓝 (D.weightedLen (w k) (G.edge e) 0 1)) := by
  classical
  obtain ⟨q, A, hQ, hkeep⟩ := exists_shared_vertex_access D hambient Q haccess G.vertex
    G.vertexBuffer G.open_vertexBuffer G.vertex_mem_vertexBuffer fixed hfixed
    attachmentTime attachmentTime_pos
  let L : E → ℕ → ℝ → X := fun e j t => (A j (G.source e)).curve (1 - t)
  let R : E → ℕ → ℝ → X := fun e j => (A j (G.target e)).curve
  have hedge (e : E) : ∃ Pj : ℕ → ℝ → X,
      TendstoUniformlyOn Pj (G.edge e) atTop (Icc 0 1) ∧
      ∀ j, D.IsCurve (Pj j) 0 1 ∧ ContinuousOn (Pj j) (Icc 0 1) ∧
        MapsTo (Pj j) (Icc 0 1) (G.buffer e) ∧
        Pj j 0 = L e j 0 ∧ Pj j 1 = R e j 1 ∧
        D.len (Pj j) 0 1 = D.len (L e j) 0 1 + D.len (G.edge e) 0 1 + D.len (R e j) 0 1 ∧
        ∀ u : X → ℝ, D.weightedLen u (Pj j) 0 1 =
          D.weightedLen u (L e j) 0 1 + D.weightedLen u (G.edge e) 0 1 +
            D.weightedLen u (R e j) 0 1 := by
    apply exists_attached_paths D (G.edge_curve e) (G.edge_continuous e)
      (fun j => isCurve_reverse_unit D (A j (G.source e)).metric_curve)
      (fun j => (A j (G.target e)).metric_curve)
      (fun j => continuousOn_reverse_unit (A j (G.source e)).ambient_continuous)
      (fun j => (A j (G.target e)).ambient_continuous)
    · intro j
      simpa only [L, sub_self] using
        (A j (G.source e)).source.trans (G.edge_source e).symm
    · intro j
      exact (G.edge_target e).trans (A j (G.target e)).source.symm
    · exact G.edge_in_buffer e
    · intro j t ht
      apply G.vertexBuffer_subset_source e
      exact ((A j (G.source e)).in_buffer
        ⟨by linarith [ht.2], by linarith [ht.1]⟩).1
    · intro j t ht
      exact G.vertexBuffer_subset_target e ((A j (G.target e)).in_buffer ht).1
    · exact attachmentTime_tendsto
    · intro j t ht
      rw [G.edge_source e]
      exact (((A j (G.source e)).in_buffer
        ⟨by linarith [ht.2], by linarith [ht.1]⟩).2).le
    · intro j t ht
      rw [G.edge_target e]
      exact (((A j (G.target e)).in_buffer ht).2).le
  choose Pj hconv hspec using hedge
  refine ⟨q, fun j e => Pj e j, hQ, hkeep,
    fun i => ShortVertexAccess.vertex_tendsto (fun j => A j i) attachmentTime_tendsto,
    hconv, ?_, ?_, ?_⟩
  · intro j e
    rcases hspec e j with ⟨hcurve, hcont, hbuf, h0, h1, hlen, _⟩
    refine ⟨hcurve, hcont, hbuf, ?_, h1.trans (A j (G.target e)).target, ?_⟩
    · exact h0.trans (by simpa only [L, sub_zero] using (A j (G.source e)).target)
    · rw [hlen]
      have hl : D.len (L e j) 0 1 < ∞ := by
        rw [show L e j = (fun t => (A j (G.source e)).curve (1 - t)) from rfl,
          len_reverse_unit]
        exact (A j (G.source e)).length_lt.trans ENNReal.ofReal_lt_top
      exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hl, G.edge_finite e⟩,
        (A j (G.target e)).length_lt.trans ENNReal.ofReal_lt_top⟩
  · intro e
    have hl := ShortVertexAccess.length_tendsto_zero (fun j => A j (G.source e))
      attachmentTime_tendsto
    have hr := ShortVertexAccess.length_tendsto_zero (fun j => A j (G.target e))
      attachmentTime_tendsto
    have hconst : Tendsto (fun _ : ℕ => D.len (G.edge e) 0 1) atTop
        (𝓝 (D.len (G.edge e) 0 1)) := tendsto_const_nhds
    have hsum := (hl.add hconst).add hr
    have hs : Tendsto (fun j => D.len (L e j) 0 1 + D.len (G.edge e) 0 1 + D.len (R e j) 0 1)
        atTop (𝓝 (D.len (G.edge e) 0 1)) := by
      simpa only [L, R, len_reverse_unit, zero_add, add_zero] using hsum
    apply hs.congr'
    exact Eventually.of_forall fun j => (hspec e j).2.2.2.2.2.1.symm
  · intro e k
    have hl := ShortVertexAccess.weightedLength_tendsto_zero (fun j => A j (G.source e))
      attachmentTime_tendsto (w k)
    have hr := ShortVertexAccess.weightedLength_tendsto_zero (fun j => A j (G.target e))
      attachmentTime_tendsto (w k)
    have hconst : Tendsto (fun _ : ℕ => D.weightedLen (w k) (G.edge e) 0 1) atTop
        (𝓝 (D.weightedLen (w k) (G.edge e) 0 1)) := tendsto_const_nhds
    have hsum := (hl.add hconst).add hr
    have hs : Tendsto (fun j => D.weightedLen (w k) (L e j) 0 1 +
        D.weightedLen (w k) (G.edge e) 0 1 + D.weightedLen (w k) (R e j) 0 1)
        atTop (𝓝 (D.weightedLen (w k) (G.edge e) 0 1)) := by
      simpa only [L, R, weightedLen_reverse_unit, zero_add, add_zero] using hsum
    apply hs.congr'
    exact Eventually.of_forall fun j => ((hspec e j).2.2.2.2.2.2 (w k)).symm

/-- A path in the common raw-curve vocabulary, restricted to the compact
unit interval for the already proved continuous-map topology. -/
def unitCurveCode {X : Type*} [TopologicalSpace X] (P : ℝ → X)
    (hP : ContinuousOn P (Icc (0 : ℝ) 1)) : C(unitInterval, X) :=
  ⟨fun t => P t, hP.comp_continuous continuous_subtype_val (fun t => t.2)⟩

/-- The continuous-map coordinate is exactly uniform convergence of the
original raw curves on their compact source interval. -/
theorem unitCurveCode_tendsto_iff {X : Type*} [MetricSpace X]
    {Pn : ℕ → ℝ → X} {P : ℝ → X}
    (hPn : ∀ n, ContinuousOn (Pn n) (Icc (0 : ℝ) 1))
    (hP : ContinuousOn P (Icc (0 : ℝ) 1)) :
    Tendsto (fun n => unitCurveCode (Pn n) (hPn n)) atTop (𝓝 (unitCurveCode P hP)) ↔
      TendstoUniformlyOn Pn P atTop (Icc (0 : ℝ) 1) := by
  rw [ContinuousMap.tendsto_iff_tendstoUniformly]
  exact tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.symm

/-- SV-17.8: recover the finite network with shared vertex positions, fixed
prescribed rational vertices, confinement in the original buffers, uniform
edge convergence, and simultaneous convergence of all recorded weighted costs.
One slow diagonal is used for the entire network. -/
theorem recover_finite_buffered_network {X : Type*} [MetricSpace X]
    (Dn : ℕ → ExtMetric X) (D : ExtMetric X) (hambient : Continuous D.val)
    (Q : Set X) (haccess : LocalRationalAccessInput D Q)
    (hrecovery : RationalBufferedWeightedRecoveryInput Dn D Q)
    {V E : Type*} [Fintype V] [Fintype E] (G : BufferedNetwork D V E)
    (fixed : Set V) (hfixed : ∀ i ∈ fixed, G.vertex i ∈ Q)
    (m : ℕ) (w : Fin m → PositiveWeight X) :
    ∃ (vn : ℕ → V → X) (Pn : ℕ → E → ℝ → X),
      (∀ n i, i ∈ fixed → vn n i = G.vertex i) ∧
      (∀ i, Tendsto (fun n => vn n i) atTop (𝓝 (G.vertex i))) ∧
      (∀ n e, (Dn n).IsCurve (Pn n e) 0 1 ∧ ContinuousOn (Pn n e) (Icc 0 1) ∧
        MapsTo (Pn n e) (Icc 0 1) (G.buffer e) ∧
        Pn n e 0 = vn n (G.source e) ∧ Pn n e 1 = vn n (G.target e)) ∧
      (∀ e, TendstoUniformlyOn (fun n => Pn n e) (G.edge e) atTop (Icc 0 1)) ∧
      (∀ e, Tendsto (fun n => (Dn n).len (Pn n e) 0 1) atTop
        (𝓝 (D.len (G.edge e) 0 1))) ∧
      ∀ e k, Tendsto (fun n => (Dn n).weightedLen (w k) (Pn n e) 0 1) atTop
        (𝓝 (D.weightedLen (w k) (G.edge e) 0 1)) := by
  classical
  obtain ⟨q, Pj, hQ, hkeep, hqconv, hPjconv, hPj, hlenj, hweightj⟩ :=
    rationalize_buffered_network D hambient Q haccess G fixed hfixed m w
  have hrec (j : ℕ) (e : E) : ∃ Rn : ℕ → ℝ → X,
      (∀ n, (Dn n).IsCurve (Rn n) 0 1 ∧ ContinuousOn (Rn n) (Icc 0 1) ∧
        MapsTo (Rn n) (Icc 0 1) (G.buffer e) ∧
        Rn n 0 = q j (G.source e) ∧ Rn n 1 = q j (G.target e)) ∧
      TendstoUniformlyOn Rn (Pj j e) atTop (Icc 0 1) ∧
      Tendsto (fun n => (Dn n).len (Rn n) 0 1) atTop (𝓝 (D.len (Pj j e) 0 1)) ∧
      ∀ k, Tendsto (fun n => (Dn n).weightedLen (w k) (Rn n) 0 1) atTop
        (𝓝 (D.weightedLen (w k) (Pj j e) 0 1)) := by
    rcases hPj j e with ⟨hcurve, hcont, hbuf, h0, h1, hfin⟩
    by_cases hns : D.Nonsingular (G.vertex (G.source e))
    · obtain ⟨Rn, hs, hu, hl, hw⟩ := hrecovery (Pj j e) hcurve hcont hfin
        (h0 ▸ hQ j (G.source e) hns)
        (h1 ▸ hQ j (G.target e) (G.target_nonsingular e hns))
        (G.buffer e) (G.open_buffer e) hbuf m w
      refine ⟨Rn, ?_, hu, hl, hw⟩
      intro n
      rcases hs n with ⟨hc, ha, hs0, hs1, hb⟩
      exact ⟨hc, ha, hb, hs0.trans h0, hs1.trans h1⟩
    · have hq0 := hkeep j (G.source e) (Or.inr hns)
      have hPj0 : Pj j e 0 = G.vertex (G.source e) := h0.trans hq0
      have hconst : ∀ t ∈ Icc (0 : ℝ) 1, Pj j e t = G.vertex (G.source e) := by
        have hs : ¬ D.Nonsingular (Pj j e 0) := by simpa only [hPj0] using hns
        simpa only [hPj0] using curve_constant_of_singular D (Pj j e) hfin hs
      have hq1 : q j (G.target e) = G.vertex (G.source e) :=
        h1.symm.trans (hconst 1 (by simp))
      have hbufx : G.vertex (G.source e) ∈ G.buffer e :=
        hPj0 ▸ hbuf (show (0 : ℝ) ∈ Icc 0 1 by simp)
      have hcost (E' : ExtMetric X) : E'.len (fun _ : ℝ => G.vertex (G.source e)) 0 1 = 0 :=
        eVariationOn.constant_on (by simp)
      have hcostj : D.len (Pj j e) 0 1 = 0 :=
        eVariationOn.constant_on (by
          rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
          simp only [Function.comp_apply, hconst s hs, hconst t ht])
      refine ⟨fun _ _ => G.vertex (G.source e), ?_, ?_, ?_, ?_⟩
      · intro n
        exact ⟨⟨zero_le_one, continuousOn_const⟩, continuousOn_const,
          fun _ _ => hbufx, hq0.symm, hq1.symm⟩
      · rw [Metric.tendstoUniformlyOn_iff]
        intro δ hδ
        exact Eventually.of_forall fun n t ht => by rw [hconst t ht, dist_self]; exact hδ
      · simpa only [hcost, hcostj] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))
      · intro k
        simpa only [weightedLen_zero_of_constant_on (Dn _) (w k) (fun _ _ => rfl),
          weightedLen_zero_of_constant_on D (w k) hconst] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))
  choose R hs hu hl hw using hrec
  let Z := (E → C(unitInterval, X)) × ((E → ℝ≥0∞) × (Fin m → E → ℝ≥0∞))
  let F : ℕ → ℕ → Z := fun n j =>
    (fun e => unitCurveCode (R j e n) (hs j e n).2.1,
      (fun e => (Dn n).len (R j e n) 0 1,
        fun k e => (Dn n).weightedLen (w k) (R j e n) 0 1))
  let a : ℕ → Z := fun j =>
    (fun e => unitCurveCode (Pj j e) (hPj j e).2.1,
      (fun e => D.len (Pj j e) 0 1, fun k e => D.weightedLen (w k) (Pj j e) 0 1))
  let L : Z :=
    (fun e => unitCurveCode (G.edge e) (G.edge_continuous e),
      (fun e => D.len (G.edge e) 0 1, fun k e => D.weightedLen (w k) (G.edge e) 0 1))
  have hF (j : ℕ) : Tendsto (fun n => F n j) atTop (𝓝 (a j)) := by
    exact (tendsto_pi_nhds.mpr fun e =>
      (unitCurveCode_tendsto_iff _ _).mpr (hu j e)).prodMk_nhds
      ((tendsto_pi_nhds.mpr (hl j)).prodMk_nhds
        (tendsto_pi_nhds.mpr fun k => tendsto_pi_nhds.mpr fun e => hw j e k))
  have ha : Tendsto a atTop (𝓝 L) := by
    exact (tendsto_pi_nhds.mpr fun e =>
      (unitCurveCode_tendsto_iff _ _).mpr (hPjconv e)).prodMk_nhds
      ((tendsto_pi_nhds.mpr hlenj).prodMk_nhds
        (tendsto_pi_nhds.mpr fun k => tendsto_pi_nhds.mpr fun e => hweightj e k))
  let : MetricSpace Z := metrizableSpaceMetric Z
  obtain ⟨k, hk, hdiag⟩ :=
    SupercriticalLQGUniqueness.B2.DG20Lim.exists_tendsto_diagonal F a L hF ha
  refine ⟨fun n => q (k n), fun n e => R (k n) e n,
    fun n i hi => hkeep (k n) i (Or.inl hi), fun i => (hqconv i).comp hk,
    fun n e => hs (k n) e n, ?_, ?_, ?_⟩
  · intro e
    apply (unitCurveCode_tendsto_iff (fun n => (hs (k n) e n).2.1)
      (G.edge_continuous e)).mp
    exact (continuous_apply e).continuousAt.tendsto.comp hdiag.fst_nhds
  · intro e
    exact (continuous_apply e).continuousAt.tendsto.comp hdiag.snd_nhds.fst_nhds
  · intro e l
    exact (continuous_apply e).continuousAt.tendsto.comp
      ((continuous_apply l).continuousAt.tendsto.comp hdiag.snd_nhds.snd_nhds)

/-- Every finite source edge has finite cost for the paper's positive
continuous weights, because its compact image gives a finite upper bound. -/
theorem weighted_cost_finite {X : Type*} [MetricSpace X] (D : ExtMetric X)
    (w : PositiveWeight X) {P : ℝ → X}
    (hP : ContinuousOn P (Icc (0 : ℝ) 1)) (hfinite : D.len P 0 1 < ∞) :
    D.weightedLen w P 0 1 < ∞ := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn
    (w.continuous.comp_continuousOn hP)).bddAbove
  apply lt_top_iff_ne_top.mpr
  apply HigherDimLQGMetric.weightedLength_ne_top (M := M) _ hfinite.ne
  intro t ht
  exact hM ⟨t, ht, rfl⟩

/-- SV-17.8: any recorded finite edge sum converges, so every strict upper
budget for that sum holds eventually. This applies to unweighted or weighted
cost arrays produced by network recovery. -/
theorem eventually_finite_cost_sum_lt {E : Type*} {s : Finset E}
    {cost : ℕ → E → ℝ≥0∞} {limit : E → ℝ≥0∞}
    (hcost : ∀ e ∈ s, Tendsto (fun n => cost n e) atTop (𝓝 (limit e)))
    {budget : ℝ≥0∞} (hbudget : (∑ e ∈ s, limit e) < budget) :
    ∀ᶠ n in atTop, (∑ e ∈ s, cost n e) < budget := by
  have hsum := tendsto_finsetSum s hcost
  exact hsum.eventually (gt_mem_nhds hbudget)

/-- SV-17.8: a recovered edge remains in every prescribed open neighborhood
of its original compact image. -/
theorem eventually_mapsTo_of_uniformly {X : Type*} [MetricSpace X]
    {Pn : ℕ → ℝ → X} {P : ℝ → X}
    (hPn : ∀ n, ContinuousOn (Pn n) (Icc (0 : ℝ) 1))
    (hP : ContinuousOn P (Icc (0 : ℝ) 1))
    (hconv : TendstoUniformlyOn Pn P atTop (Icc (0 : ℝ) 1))
    {O : Set X} (hO : IsOpen O) (hPO : MapsTo P (Icc 0 1) O) :
    ∀ᶠ n in atTop, MapsTo (Pn n) (Icc 0 1) O := by
  have hc := (unitCurveCode_tendsto_iff hPn hP).mpr hconv
  have hmem : MapsTo (unitCurveCode P hP) univ O := fun t _ => hPO t.2
  have hev := hc.eventually (ContinuousMap.eventually_mapsTo isCompact_univ hO hmem)
  exact hev.mono fun n hn t ht => hn (x := (⟨t, ht⟩ : unitInterval)) (mem_univ _)

/-- SV-17.8: avoidance of a fixed closed obstacle persists with one common
positive Euclidean clearance for all sufficiently late recovered edges. -/
theorem eventually_positive_clearance_of_uniformly {X : Type*} [MetricSpace X]
    {Pn : ℕ → ℝ → X} {P : ℝ → X}
    (hP : ContinuousOn P (Icc (0 : ℝ) 1))
    (hconv : TendstoUniformlyOn Pn P atTop (Icc (0 : ℝ) 1))
    {F : Set X} (hF : IsClosed F) (havoid : MapsTo P (Icc 0 1) Fᶜ) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      Metric.ball (Pn n t) r ⊆ Fᶜ := by
  have hK := isCompact_Icc.image_of_continuousOn hP
  obtain ⟨δ, hδ, hthick⟩ := hK.exists_cthickening_subset_open hF.isOpen_compl
    (by rintro _ ⟨t, ht, rfl⟩; exact havoid ht)
  refine ⟨δ / 2, by positivity, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hconv (δ / 2) (by positivity)]
    with n hn t ht z hz
  apply hthick
  apply Metric.mem_cthickening_of_dist_le z (P t) δ (P '' Icc 0 1) ⟨t, ht, rfl⟩
  have hzt := dist_triangle z (Pn n t) (P t)
  have hzn : dist z (Pn n t) < δ / 2 := hz
  have hnt : dist (Pn n t) (P t) < δ / 2 := by
    simpa only [dist_comm] using hn t ht
  linarith

/-- SV-17.8 on the source's lsc metric vocabulary: the metric-to-Euclidean
continuity needed for endpoint access follows from the already registered
Proposition 12.7 bounded-ball input. -/
theorem recover_finite_buffered_network_lsc {X : Type*} [MetricSpace X] [ProperSpace X]
    (Dn : ℕ → ExtMetric X) (D : LSCMetric X)
    (hbounded : MetricBallsBoundedInput D.toExtMetric)
    (Q : Set X) (haccess : LocalRationalAccessInput D.toExtMetric Q)
    (hrecovery : RationalBufferedWeightedRecoveryInput Dn D.toExtMetric Q)
    {V E : Type*} [Fintype V] [Fintype E] (G : BufferedNetwork D.toExtMetric V E)
    (fixed : Set V) (hfixed : ∀ i ∈ fixed, G.vertex i ∈ Q)
    (m : ℕ) (w : Fin m → PositiveWeight X) :
    ∃ (vn : ℕ → V → X) (Pn : ℕ → E → ℝ → X),
      (∀ n i, i ∈ fixed → vn n i = G.vertex i) ∧
      (∀ i, Tendsto (fun n => vn n i) atTop (𝓝 (G.vertex i))) ∧
      (∀ n e, (Dn n).IsCurve (Pn n e) 0 1 ∧ ContinuousOn (Pn n e) (Icc 0 1) ∧
        MapsTo (Pn n e) (Icc 0 1) (G.buffer e) ∧
        Pn n e 0 = vn n (G.source e) ∧ Pn n e 1 = vn n (G.target e)) ∧
      (∀ e, TendstoUniformlyOn (fun n => Pn n e) (G.edge e) atTop (Icc 0 1)) ∧
      (∀ e, Tendsto (fun n => (Dn n).len (Pn n e) 0 1) atTop
        (𝓝 (D.toExtMetric.len (G.edge e) 0 1))) ∧
      ∀ e k, Tendsto (fun n => (Dn n).weightedLen (w k) (Pn n e) 0 1) atTop
        (𝓝 (D.toExtMetric.weightedLen (w k) (G.edge e) 0 1)) :=
  recover_finite_buffered_network Dn D.toExtMetric (sv12_continuous_val D hbounded)
    Q haccess hrecovery G fixed hfixed m w

end PositiveQMetric.S17

#print axioms PositiveQMetric.S17.exists_shared_vertex_access
#print axioms PositiveQMetric.S17.rationalize_buffered_network
#print axioms PositiveQMetric.S17.recover_finite_buffered_network
#print axioms PositiveQMetric.S17.recover_finite_buffered_network_lsc
#print axioms PositiveQMetric.S17.eventually_finite_cost_sum_lt
#print axioms PositiveQMetric.S17.eventually_positive_clearance_of_uniformly
