import NonposCharge.Defs.S15

/-!
# Lemma 15.14 and Lemma 15.21

`countable_bad_levels` (`lem:lev1`) and `lowerMed_tendsto` (`lem:medconv`). `exists_maxNorm`: the maximum norm as a seminorm, for `lem:epidist`(c).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

/-- **Lemma 15.14** (`lem:lev1`): only countably many levels are inner bad or outer bad. -/
theorem countable_bad_levels {D : ExtMetric (Space d)} (hQ : ∃ Q : Set (Space d), Q.Countable ∧ ∀ x ∈ nonsing D, ∀ e : ℝ≥0∞, 0 < e → ∃ p ∈ Q, D (x, p) < e)
    (N : Seminorm ℝ (Space d)) (hN : ∀ x, N x = 0 → x = 0) (z : Space d) : {r : ℝ | InnerBad D N z r ∨ OuterBad D N z r}.Countable := by
  obtain ⟨Q, hQ, hd⟩ := hQ
  -- `R r r'` : the relation "y at level r is far from the point at level r'"
  have key : ∀ (T : ℝ → ℝ → Prop), (∀ r r', r ≠ r' → T r r' ∨ T r' r) →
      {r : ℝ | ∃ x ∈ nonsing D, N (x - z) = r ∧ ∃ e : ℝ≥0∞, 0 < e ∧ ∀ y, T (N (y - z)) r → e ≤ D (y, x)}.Countable := by
    intro T hT
    have h1 : {r : ℝ | ∃ x ∈ nonsing D, N (x - z) = r ∧ ∃ e : ℝ≥0∞, 0 < e ∧ ∀ y, T (N (y - z)) r → e ≤ D (y, x)} ⊆
        ⋃ n : ℕ, {r : ℝ | ∃ x ∈ nonsing D, N (x - z) = r ∧ ∀ y, T (N (y - z)) r → ((n : ℝ≥0∞))⁻¹ ≤ D (y, x)} := by
      rintro r ⟨x, hx, hr, e, he, h⟩
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt he.ne'
      exact mem_iUnion.2 ⟨n, x, hx, hr, fun y hy => hn.le.trans (h y hy)⟩
    refine (countable_iUnion fun n => ?_).mono h1
    have hn : (0 : ℝ≥0∞) < (n : ℝ≥0∞)⁻¹ / 2 := ENNReal.half_pos (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n))
    choose! x hx hxr hxd using fun (r : ℝ) (hr : r ∈ {r : ℝ | ∃ x ∈ nonsing D, N (x - z) = r ∧ ∀ y, T (N (y - z)) r → ((n : ℝ≥0∞))⁻¹ ≤ D (y, x)}) => hr
    choose! p hpQ hp using fun (r : ℝ) (hr : r ∈ {r : ℝ | ∃ x ∈ nonsing D, N (x - z) = r ∧ ∀ y, T (N (y - z)) r → ((n : ℝ≥0∞))⁻¹ ≤ D (y, x)}) => hd (x r) (hx r hr) _ hn
    refine MapsTo.countable_of_injOn (f := p) (fun r hr => hpQ r hr) ?_ hQ
    intro r hr r' hr' hpp
    by_contra hne
    have hlt : D (x r, x r') < (n : ℝ≥0∞)⁻¹ := by
      calc D (x r, x r') ≤ D (x r, p r) + D (p r, x r') := D.triangle _ _ _
        _ < (n : ℝ≥0∞)⁻¹ / 2 + (n : ℝ≥0∞)⁻¹ / 2 := by
          refine ENNReal.add_lt_add (hp r hr) ?_
          rw [hpp, D.comm]; exact hp r' hr'
        _ = _ := ENNReal.add_halves _
    rcases hT r r' hne with h | h
    · exact absurd hlt (not_lt.2 (hxd r' hr' (x r) (by rw [hxr r hr]; exact h)))
    · refine absurd hlt (not_lt.2 ?_)
      rw [D.comm]
      exact hxd r hr (x r') (by rw [hxr r' hr']; exact h)
  exact (key (· < ·) fun _ _ h => lt_or_gt_of_ne h).union (key (· > ·) fun _ _ h => (lt_or_gt_of_ne h).symm)

/-- The hypothesis on `M` in Lemma 15.16(c) can be satisfied. -/
theorem exists_maxNorm : ∃ M : Seminorm ℝ (Space d), ∀ (x : Space d) (r : ℝ), 0 ≤ r → (M x ≤ r ↔ ∀ i, |x i| ≤ r) := by
  let e : Space d →ₗ[ℝ] (Fin d → ℝ) := (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap
  refine ⟨(normSeminorm ℝ (Fin d → ℝ)).comp e, fun x r hr => ?_⟩
  simp only [Seminorm.comp_apply, coe_normSeminorm]
  rw [pi_norm_le_iff_of_nonneg hr]
  rfl

/-- **Lemma 15.21** (`lem:medconv`): convergence of medians. -/
theorem lowerMed_tendsto {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {l : Filter ι} {X : ι → Ω → ℝ≥0∞} {X₀ : Ω → ℝ≥0∞}
    (hX₀ : Measurable X₀) (h : TendstoInProb P X l X₀) (huniq : ∀ m, IsQuantileOf P X₀ 2⁻¹ m → m = lowerMed P X₀) :
    Tendsto (fun i => lowerMed P (X i)) l (𝓝 (lowerMed P X₀)) := by
  -- for a < b: the set where one variable is ≤ a and the other > b is far from the diagonal
  have far : ∀ a b : ℝ≥0∞, a < b → Tendsto (fun i => P {ω | X i ω ≤ a ∧ b < X₀ ω}) l (𝓝 0) ∧ Tendsto (fun i => P {ω | b < X i ω ∧ X₀ ω ≤ a}) l (𝓝 0) := by
    intro a b hab
    constructor
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (h {p | a < p.1 ∨ p.2 < b} ((isOpen_lt continuous_const continuous_fst).union (isOpen_lt continuous_snd continuous_const))
          fun e => (lt_or_ge a e).imp id fun he => he.trans_lt hab) (fun _ => bot_le) fun i => measure_mono fun ω hω => ?_
      simpa only [mem_ofPred_eq, not_or, not_lt] using ⟨hω.1, hω.2.le⟩
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (h {p | a < p.2 ∨ p.1 < b} ((isOpen_lt continuous_const continuous_snd).union (isOpen_lt continuous_fst continuous_const))
          fun e => (lt_or_ge a e).imp id fun he => he.trans_lt hab) (fun _ => bot_le) fun i => measure_mono fun ω hω => ?_
      simpa only [mem_ofPred_eq, not_or, not_lt] using ⟨hω.2, hω.1.le⟩
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨a₁, h1, h2⟩ := exists_between ha
    obtain ⟨a₂, h3, h4⟩ := exists_between h2
    have hlt : P {ω | X₀ ω ≤ a₂} < 2⁻¹ := by
      by_contra hn
      have h5 : lowerMed P X₀ ≤ a₂ := sInf_le (show a₂ ∈ {m | 2⁻¹ ≤ P {ω | X₀ ω ≤ m}} from not_lt.1 hn)
      exact absurd h5 (not_le.2 h4)
    filter_upwards [(tendsto_order.1 (far a₁ a₂ h3).1).2 _ (tsub_pos_of_lt hlt)] with i hi
    refine h1.trans_le (le_sInf fun m hm => ?_)
    by_contra hma
    have h5 : P {ω | X i ω ≤ m} ≤ P {ω | X₀ ω ≤ a₂} + P {ω | X i ω ≤ a₁ ∧ a₂ < X₀ ω} := by
      refine (measure_mono fun ω (hω : X i ω ≤ m) => ?_).trans (measure_union_le _ _)
      rcases le_or_gt (X₀ ω) a₂ with h6 | h6
      · exact Or.inl h6
      · exact Or.inr ⟨hω.trans (not_le.1 hma).le, h6⟩
    have h6 : P {ω | X₀ ω ≤ a₂} + P {ω | X i ω ≤ a₁ ∧ a₂ < X₀ ω} < 2⁻¹ := by
      calc _ < P {ω | X₀ ω ≤ a₂} + (2⁻¹ - P {ω | X₀ ω ≤ a₂}) := (ENNReal.add_lt_add_iff_left hlt.ne_top).2 hi
        _ = 2⁻¹ := add_tsub_cancel_of_le hlt.le
    exact absurd (hm.trans h5) (not_le.2 h6)
  · obtain ⟨b₁, h1, h2⟩ := exists_between hb
    obtain ⟨b₂, h3, h4⟩ := exists_between h1
    have hm := half_le_measure_le_lowerMed (P := P) hX₀
    have hlt : 2⁻¹ < P {ω | X₀ ω ≤ b₂} := by
      refine lt_of_le_of_ne (hm.trans (measure_mono fun ω (hω : _ ≤ _) => hω.trans h3.le)) fun he => ?_
      refine h3.ne' (huniq b₂ ⟨he.le, ?_⟩)
      have hc : P {ω | X₀ ω ≤ b₂}ᶜ = 1 - 2⁻¹ := by
        rw [prob_compl_eq_one_sub (measurableSet_le hX₀ measurable_const), ← he]
      rw [← hc]
      exact measure_mono fun ω hω => (not_le.1 (show ¬ X₀ ω ≤ b₂ from hω)).le
    filter_upwards [(tendsto_order.1 (far b₂ b₁ h4).2).2 _ (tsub_pos_of_lt hlt)] with i hi
    suffices hs : 2⁻¹ ≤ P {ω | X i ω ≤ b₁} from
      lt_of_le_of_lt (sInf_le (show b₁ ∈ {m | 2⁻¹ ≤ P {ω | X i ω ≤ m}} from hs)) h2
    have h5 : P {ω | X₀ ω ≤ b₂} ≤ P {ω | X i ω ≤ b₁} + P {ω | b₁ < X i ω ∧ X₀ ω ≤ b₂} := by
      refine (measure_mono fun ω (hω : X₀ ω ≤ b₂) => ?_).trans (measure_union_le _ _)
      rcases le_or_gt (X i ω) b₁ with h6 | h6
      · exact Or.inl h6
      · exact Or.inr ⟨h6, hω⟩
    by_contra hn
    have h6 : P {ω | X i ω ≤ b₁} + P {ω | b₁ < X i ω ∧ X₀ ω ≤ b₂} < 2⁻¹ + (P {ω | X₀ ω ≤ b₂} - 2⁻¹) :=
      ENNReal.add_lt_add (not_le.1 hn) hi
    rw [add_tsub_cancel_of_le hlt.le] at h6
    exact absurd h5 (not_le.2 h6)
end NonposCharge.Proofs
