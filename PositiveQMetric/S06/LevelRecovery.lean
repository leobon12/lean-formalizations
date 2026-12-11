import Mathlib.Topology.Order.LocalExtr
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Exceptional levels and exact-level recovery

Blueprint SV-06.3: the local-extremum-value and exact-level recovery arguments used
in Lemma 6.1 and the approximation of (6.1), §6, paper text lines 1352–1497.
Curves have their actual parameter space `Set.Icc (0 : ℝ) 1`.
-/

open Set Filter Topology

namespace PositiveQMetric

private theorem countable_local_extremum_values {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] (q : X → ℝ) :
    (q '' {s | IsLocalMin q s ∨ IsLocalMax q s}).Countable := by
  let B := TopologicalSpace.countableBasis X
  let Vmin : Set ℝ := Set.range (fun b : B => sInf (q '' (b : Set X)))
  let Vmax : Set ℝ := Set.range (fun b : B => sSup (q '' (b : Set X)))
  have hmin : Vmin.Countable := Set.countable_range _
  have hmax : Vmax.Countable := Set.countable_range _
  apply (hmin.union hmax).mono
  rintro _ ⟨s, hs, rfl⟩
  rcases hs with hs | hs
  · obtain ⟨b, hb, hsb, hsub⟩ :=
      (TopologicalSpace.isBasis_countableBasis X).mem_nhds_iff.mp hs
    apply Or.inl
    refine ⟨⟨b, hb⟩, ?_⟩
    exact (IsMinOn.isGLB hsb hsub).csInf_eq ⟨q s, s, hsb, rfl⟩
  · obtain ⟨b, hb, hsb, hsub⟩ :=
      (TopologicalSpace.isBasis_countableBasis X).mem_nhds_iff.mp hs
    apply Or.inr
    refine ⟨⟨b, hb⟩, ?_⟩
    exact (IsMaxOn.isLUB hsb hsub).csSup_eq ⟨q s, s, hsb, rfl⟩

/-- SV-06.3: endpoint and local-extremum values form a countable exceptional set.
Outside it every neighborhood of each preimage contains values on both sides. -/
theorem countable_exceptional_levels (q : Set.Icc (0 : ℝ) 1 → ℝ) :
    ∃ V : Set ℝ, V.Countable ∧
      q ⟨0, by constructor <;> norm_num⟩ ∈ V ∧
      q ⟨1, by constructor <;> norm_num⟩ ∈ V ∧
      (∀ s, IsLocalMin q s ∨ IsLocalMax q s → q s ∈ V) ∧
      ∀ t ∉ V, ∀ s, q s = t → ∀ N ∈ 𝓝 s,
        (∃ a ∈ N, q a < t) ∧ (∃ b ∈ N, t < q b) := by
  let V : Set ℝ := q '' {s | IsLocalMin q s ∨ IsLocalMax q s} ∪
    {q ⟨0, by constructor <;> norm_num⟩, q ⟨1, by constructor <;> norm_num⟩}
  have hV : V.Countable := (countable_local_extremum_values q).union (Set.to_countable _)
  refine ⟨V, hV, Or.inr (by simp), Or.inr (by simp), ?_, ?_⟩
  · intro s hs
    exact Or.inl ⟨s, hs, rfl⟩
  · intro t ht s hs N hN
    constructor
    · by_contra h
      push Not at h
      have he : IsLocalMin q s := Filter.mem_of_superset hN fun a ha => by
        rw [hs]
        exact h a ha
      exact ht (Or.inl ⟨s, Or.inl he, hs⟩)
    · by_contra h
      push Not at h
      have he : IsLocalMax q s := Filter.mem_of_superset hN fun b hb => by
        rw [hs]
        exact h b hb
      exact ht (Or.inl ⟨s, Or.inr he, hs⟩)

private theorem eventual_nearby_exact_level
    {q : Set.Icc (0 : ℝ) 1 → ℝ}
    {qk : ℕ → Set.Icc (0 : ℝ) 1 → ℝ}
    (hqk : ∀ k, Continuous (qk k)) (hlim : TendstoUniformly qk q atTop)
    {t : ℝ} {s : Set.Icc (0 : ℝ) 1}
    (hcross : ∀ N ∈ 𝓝 s, (∃ a ∈ N, q a < t) ∧ (∃ b ∈ N, t < q b))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∃ c, qk k c = t ∧ dist c s < ε := by
  obtain ⟨⟨a, ha, hat⟩, ⟨b, hb, hbt⟩⟩ :=
    hcross (Metric.ball s ε) (Metric.ball_mem_nhds s hε)
  have hka : ∀ᶠ k in atTop, qk k a < t :=
    (hlim.tendsto_at a).eventually (Iio_mem_nhds hat)
  have hkb : ∀ᶠ k in atTop, t < qk k b :=
    (hlim.tendsto_at b).eventually (Ioi_mem_nhds hbt)
  filter_upwards [hka, hkb] with k hka hkb
  obtain ⟨c, hc, hct⟩ := intermediate_value_uIcc (hqk k).continuousOn
    (mem_uIcc_of_le hka.le hkb.le)
  refine ⟨c, hct, ?_⟩
  have ha' : |(a : ℝ) - (s : ℝ)| < ε := ha
  have hb' : |(b : ℝ) - (s : ℝ)| < ε := hb
  have ha₁ : (s : ℝ) - ε < (a : ℝ) := by linarith [(abs_lt.mp ha').1]
  have ha₂ : (a : ℝ) < (s : ℝ) + ε := by linarith [(abs_lt.mp ha').2]
  have hb₁ : (s : ℝ) - ε < (b : ℝ) := by linarith [(abs_lt.mp hb').1]
  have hb₂ : (b : ℝ) < (s : ℝ) + ε := by linarith [(abs_lt.mp hb').2]
  have hc₁ : min (a : ℝ) (b : ℝ) ≤ (c : ℝ) := hc.1
  have hc₂ : (c : ℝ) ≤ max (a : ℝ) (b : ℝ) := hc.2
  change |(c : ℝ) - (s : ℝ)| < ε
  have hlo := (lt_min ha₁ hb₁).trans_le hc₁
  have hhi := hc₂.trans_lt (max_lt ha₂ hb₂)
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- SV-06.3: a non-extremizing preimage is recovered at its exact level under
uniform continuous approximation. The finitely many early indices are unrestricted. -/
theorem exact_level_recovery
    {q : Set.Icc (0 : ℝ) 1 → ℝ}
    {qk : ℕ → Set.Icc (0 : ℝ) 1 → ℝ}
    (hqk : ∀ k, Continuous (qk k)) (hlim : TendstoUniformly qk q atTop)
    {t : ℝ} {s : Set.Icc (0 : ℝ) 1}
    (hcross : ∀ N ∈ 𝓝 s, (∃ a ∈ N, q a < t) ∧ (∃ b ∈ N, t < q b)) :
    ∃ sk : ℕ → Set.Icc (0 : ℝ) 1,
      Tendsto sk atTop (𝓝 s) ∧ ∀ᶠ k in atTop, qk k (sk k) = t := by
  classical
  have hchoice : ∀ k, ∃ x : Set.Icc (0 : ℝ) 1,
      (∃ y, qk k y = t) → qk k x = t ∧
        ∀ y, qk k y = t → dist x s ≤ dist y s := by
    intro k
    by_cases hex : ∃ y, qk k y = t
    · have hc : IsCompact {x | qk k x = t} :=
        (isClosed_eq (hqk k) continuous_const).isCompact
      obtain ⟨x, hx, hmin⟩ := hc.exists_isMinOn hex
        (continuous_id.dist continuous_const).continuousOn
      exact ⟨x, fun _ => ⟨hx, fun y hy => hmin hy⟩⟩
    · exact ⟨s, fun h => (hex h).elim⟩
  choose sk hsk using hchoice
  refine ⟨sk, Metric.tendsto_nhds.mpr ?_, ?_⟩
  · intro ε hε
    filter_upwards [eventual_nearby_exact_level hqk hlim hcross hε] with k hk
    obtain ⟨c, hct, hcs⟩ := hk
    exact ((hsk k ⟨c, hct⟩).2 c hct).trans_lt hcs
  · filter_upwards [eventual_nearby_exact_level hqk hlim hcross zero_lt_one] with k hk
    obtain ⟨c, hct, _⟩ := hk
    exact (hsk k ⟨c, hct⟩).1

/-- SV-06.3 in its complete source-facing form. The exceptional set is fixed by
`q`, before choosing a continuous uniformly approximating sequence. -/
theorem countable_levels_and_recovery (q : Set.Icc (0 : ℝ) 1 → ℝ)
    (_hq : Continuous q) :
    ∃ V : Set ℝ, V.Countable ∧
      q ⟨0, by constructor <;> norm_num⟩ ∈ V ∧
      q ⟨1, by constructor <;> norm_num⟩ ∈ V ∧
      (∀ s, IsLocalMin q s ∨ IsLocalMax q s → q s ∈ V) ∧
      ∀ t ∉ V, ∀ s, q s = t →
        (∀ N ∈ 𝓝 s, (∃ a ∈ N, q a < t) ∧ (∃ b ∈ N, t < q b)) ∧
        ∀ qk : ℕ → Set.Icc (0 : ℝ) 1 → ℝ,
          (∀ k, Continuous (qk k)) → TendstoUniformly qk q atTop →
          ∃ sk : ℕ → Set.Icc (0 : ℝ) 1,
            Tendsto sk atTop (𝓝 s) ∧ ∀ᶠ k in atTop, qk k (sk k) = t := by
  obtain ⟨V, hV, h0, h1, hext, hcross⟩ := countable_exceptional_levels q
  refine ⟨V, hV, h0, h1, hext, ?_⟩
  intro t ht s hs
  exact ⟨hcross t ht s hs, fun qk hqk hlim =>
    exact_level_recovery hqk hlim (hcross t ht s hs)⟩

end PositiveQMetric
