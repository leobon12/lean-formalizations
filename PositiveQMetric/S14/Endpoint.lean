import PositiveQMetric.S11.CompactSeparation
import LQGMetric.Papers.GM.S4.P412eAccess
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Completion of shrinking chains

SV-14.9, paper Lemma 13.6, text lines 2976–2995. Lower semicontinuity
identifies the actual Euclidean endpoint, without metric completeness.
The concatenation construction is reused from `LQGMetric.GM.p412eCat`.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric.S14

/-- A bounded metric-continuous path is ambient-continuous in a proper
ambient space, by lower semicontinuity and separation. -/
theorem continuousOn_ambient_of_bounded {X : Type*} [MetricSpace X] [ProperSpace X]
    (D : LSCMetric X) {P : ℝ → X} {a b : ℝ}
    (hP : ContinuousOn (D.toExtMetric.pt ∘ P) (Icc a b))
    {x : X} {R : ℝ} (hR : ∀ t ∈ Icc a b, dist (P t) x ≤ R) :
    ContinuousOn P (Icc a b) := by
  by_cases hab : a ≤ b
  · exact D.continuousOn_curve_of_compact_range (isCompact_closedBall x R)
      ⟨hab, hP⟩ hR
  · simp only [Icc_eq_empty_of_lt (lt_of_not_ge hab)]
    exact continuousOn_empty _

/-- Lsc converts a Euclidean limit of chain endpoints and a uniform finite
chain bound into a bound to the actual endpoint. -/
theorem distance_to_chain_limit_le {X : Type*} [TopologicalSpace X]
    (D : LSCMetric X) {q : ℕ → X} {x : X}
    (hq : Tendsto q atTop (𝓝 x)) (u : ℕ → ℝ≥0∞)
    (hlink : ∀ j, D (q j, q (j + 1)) ≤ u j) (j : ℕ) :
    D (q j, x) ≤ ∑' k, u (j + k) := by
  have hfin : ∀ n, D (q j, q (j + n)) ≤ ∑ k ∈ Finset.range n, u (j + k) := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.add_zero, Finset.sum_range_zero]
      exact (D.toExtMetric.self (q j)).le
    | succ n ih =>
      calc D (q j, q (j + (n + 1)))
          ≤ D (q j, q (j + n)) + D (q (j + n), q (j + n + 1)) :=
            D.toExtMetric.triangle _ _ _
        _ ≤ (∑ k ∈ Finset.range n, u (j + k)) + u (j + n) :=
            add_le_add ih (hlink (j + n))
        _ = ∑ k ∈ Finset.range (n + 1), u (j + k) :=
            (Finset.sum_range_succ _ _).symm
  have hnat : Tendsto (fun n : ℕ => j + n) atTop atTop := by
    simpa only [Nat.add_comm] using tendsto_add_atTop_nat j
  have ht := hq.comp hnat
  have hep := D.lowerSemicontinuous.isClosed_epigraph
  exact hep.mem_of_tendsto
    ((tendsto_const_nhds.prodMk_nhds ht).prodMk_nhds tendsto_const_nhds)
    (Eventually.of_forall fun n => (hfin n).trans (ENNReal.sum_le_tsum _))

/-- SV-14.9 / Lemma 13.6: ordered concatenation of summably paid links,
with the actual ambient limit appended. The literal concatenation preserves
the union of the link images. No completeness premise is used. Shifting
`q`, `J`, and `u` by `L` gives the blueprint's tail-indexed statement. -/
theorem append_endpoint_of_summable_links {X : Type*} [MetricSpace X] [ProperSpace X]
    (D : LSCMetric X) (q : ℕ → X) (x : X)
    (J : ∀ n, Path (D.toExtMetric.pt (q n)) (D.toExtMetric.pt (q (n + 1))))
    (u : ℕ → ℝ≥0∞) (hu : ∑' n, u n ≠ ∞)
    (hlen : ∀ n, pathLength (J n) ≤ u n)
    (hq : Tendsto q atTop (𝓝 x)) (e : ℕ → ℝ)
    (he : Tendsto e atTop (𝓝 0))
    (hshrink : ∀ n t, dist (D.toExtMetric.val (J n t)) x ≤ e n) :
    ∃ P : ℝ → X, D.toExtMetric.IsCurve P 0 1 ∧
      ContinuousOn P (Icc 0 1) ∧ P 0 = q 0 ∧ P 1 = x ∧
      D.toExtMetric.len P 0 1 ≤ ∑' n, u n ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        P t ∈ (⋃ n, D.toExtMetric.val '' Set.range (J n)) ∪ {x} := by
  let E := D.toExtMetric
  have hut (n : ℕ) : u n < ∞ := ENNReal.lt_top_of_tsum_ne_top hu n
  have hlink (n : ℕ) : D (q n, q (n + 1)) ≤ u n :=
    (edist_le_pathLength (J n)).trans (hlen n)
  have hqfin : ∀ n, E.FiniteDist (q 0) (q n) := by
    intro n
    induction n with
    | zero => simp [ExtMetric.FiniteDist]
    | succ n ih =>
      exact (E.triangle _ _ _).trans_lt
        (ENNReal.add_lt_top.mpr ⟨ih, (hlink n).trans_lt (hut n)⟩)
  have htail (n : ℕ) : D (q n, x) ≤ ∑' k, u (k + n) := by
    simpa only [Nat.add_comm] using distance_to_chain_limit_le D hq u hlink n
  have hxfin : E.FiniteDist (q 0) x := by
    have hz : D (q 0, x) ≤ ∑' n, u n := by simpa only [Nat.add_zero] using htail 0
    exact hz.trans_lt (lt_top_iff_ne_top.mpr hu)
  have hjfin (n : ℕ) (t : unitInterval) : E.FiniteDist (q 0) (E.val (J n t)) := by
    exact (E.triangle _ _ _).trans_lt (ENNReal.add_lt_top.mpr
      ⟨hqfin n, ((edist_le_pathLength_apply (J n) t).trans (hlen n)).trans_lt (hut n)⟩)
  let : MetricSpace (E.Component (q 0)) := E.componentMetricSpace (q 0)
  let Q (n : ℕ) : E.Component (q 0) := ⟨E.pt (q n), hqfin n⟩
  let y : E.Component (q 0) := ⟨E.pt x, hxfin⟩
  let K (n : ℕ) : Path (Q n) (Q (n + 1)) :=
    { toFun := fun t => ⟨J n t, hjfin n t⟩
      continuous_toFun := (J n).continuous.subtype_mk _
      source' := Subtype.ext (J n).source
      target' := Subtype.ext (J n).target }
  have hKlen (n : ℕ) : pathLength (K n) = pathLength (J n) := rfl
  have hsum : ∑' n, pathLength (K n) ≠ ∞ :=
    ne_top_of_le_ne_top hu (ENNReal.tsum_le_tsum fun n => (hKlen n).trans_le (hlen n))
  have hQ : Tendsto Q atTop (𝓝 y) := by
    apply tendsto_iff_edist_tendsto_0.mpr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ENNReal.tendsto_sum_nat_add u hu) (fun _ => bot_le) htail
  let γ (n : ℕ) : ℝ → E.Component (q 0) := (K n).extend
  have hc (n : ℕ) : ContinuousOn (γ n) (Icc 0 1) := (K n).continuous_extend.continuousOn
  have hj (n : ℕ) : γ n 1 = γ (n + 1) 0 := by simp [γ]
  have hp : Tendsto (fun n => γ n 0) atTop (𝓝 y) := by simpa [γ] using hQ
  obtain ⟨hcat, hcat0, hcat1, hcatlen, hcatrange⟩ :=
    LQGMetric.GM.p412e_concat hc hj hp hsum
  let P : ℝ → X := fun t => E.val (LQGMetric.GM.p412eCat γ y t).val
  have hP : E.IsCurve P 0 1 := ⟨zero_le_one, continuous_subtype_val.comp_continuousOn hcat⟩
  have hP0 : P 0 = q 0 := by
    simpa [P, γ, Q, K] using congrArg (fun v : E.Component (q 0) => E.val v.val) hcat0
  have hP1 : P 1 = x := congrArg (fun v : E.Component (q 0) => E.val v.val) hcat1
  have hlength : E.len P 0 1 ≤ ∑' n, u n :=
    hcatlen.trans (ENNReal.tsum_le_tsum fun n => (hKlen n).trans_le (hlen n))
  let γX (n : ℕ) : ℝ → X := fun t => E.val ((J n).extend t)
  have hcX (n : ℕ) : ContinuousOn (γX n) (Icc 0 1) :=
    continuousOn_ambient_of_bounded D (x := x) (R := e n) (J n).continuous_extend.continuousOn
      (fun t ht => by simpa [γX, (J n).extend_apply ht] using hshrink n ⟨t, ht⟩)
  have hjX (n : ℕ) : γX n 1 = γX (n + 1) 0 := by simp [γX]
  have hcatX := LQGMetric.GM.p412e_concat_shrink hcX hjX he
    (fun n t ht => by simpa [γX, (J n).extend_apply ht] using hshrink n ⟨t, ht⟩)
  have heq : LQGMetric.GM.p412eCat γX x = P := by
    funext t
    simp only [LQGMetric.GM.p412eCat, γX, P, γ]
    split_ifs <;> rfl
  refine ⟨P, hP, heq ▸ hcatX.1, hP0, hP1, hlength, ?_⟩
  intro t ht
  rcases hcatrange t ht with hh | ⟨n, s, hs, hh⟩
  · exact Or.inr (congrArg (fun v : E.Component (q 0) => E.val v.val) hh)
  · left
    apply mem_iUnion.mpr
    refine ⟨n, ?_⟩
    exact ⟨J n ⟨s, hs⟩, Set.mem_range_self _, by
      simpa [P, γ, (K n).extend_apply hs, K] using
        (congrArg (fun v : E.Component (q 0) => E.val v.val) hh).symm⟩

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.distance_to_chain_limit_le

#print axioms PositiveQMetric.S14.append_endpoint_of_summable_links
