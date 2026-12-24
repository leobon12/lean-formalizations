import ThickPoints.PfDefs

/-! # Step P5 (Proposition 7.2): the proof from P1, P2b, P2c, P4b -/

set_option autoImplicit false
noncomputable section
open Filter Topology Set
open PositiveQMetric
open scoped unitInterval NNReal

namespace ThickPoints.Pf
open ThickPoints.RT4

/-- **Proposition 7.2, uniform form**: on the ball of radius `R` one error `e` and one pair `K, q` serve all curves `P` and all `δ`. -/
theorem critical_uniform (h1 : StP1) (h2b : StP2b) (h2c : StP2c) (h4b : StP4b) {d : ℕ} (H : ℕ → Space d → ℝ) (a : ℝ)
    (hH : GoodBands H a) (R : ℝ) :
    ∃ (e : ℕ → ℝ) (K : ℝ) (q : ℕ), Small e ∧ (∀ n, 0 ≤ e n) ∧ 0 ≤ K ∧ ∀ P : Curve d, (∀ t, ‖P t‖ ≤ R) → ∀ δ > 0,
      ∃ Q : Curve d, Q 0 = P 0 ∧ Q 1 = P 1 ∧ (∀ t, ‖Q t - P t‖ < δ) ∧ CriticalWith H a e K q Q := by
  obtain ⟨π, K₀, q, e₀, n₁, he, hn⟩ := h4b H a R hH
  obtain ⟨C, hC1, hC⟩ := h1.2.2.2.1 q
  have hK : (0 : ℝ) ≤ |K₀| := abs_nonneg _
  have hKC : 0 ≤ |K₀| * C := by positivity
  have up : ∀ k, disp K₀ q k ≤ disp |K₀| q k := fun k => by
    rw [disp_eq, disp_eq |K₀|]; exact mul_le_mul_of_nonneg_right (le_abs_self _) (disp_one_nonneg q k)
  refine ⟨fun n => |e₀ n|, |K₀| * C, q, small_abs he, fun n => abs_nonneg _, hKC, fun P hP δ hδ => ?_⟩
  obtain ⟨n₂, hn₂⟩ := eventually_atTop.1 ((h1.2.2.2.2 (|K₀| * C) q).eventually (gt_mem_nhds (half_pos hδ)))
  obtain ⟨n, hn1, hn2, hn3⟩ : ∃ n, n₁ ≤ n ∧ n₂ ≤ n ∧ 1 ≤ n :=
    ⟨max n₁ (max n₂ 1), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  -- the middle part
  obtain ⟨M, hM0, hM1, hM⟩ := (hn n hn1).1 P hP
  have hMP : ∀ t, ‖M t - P t‖ ≤ disp (|K₀| * C) q n := fun t => by
    refine ((hM t).1.trans (up n)).trans ?_
    have := mul_le_mul_of_nonneg_left (hC n n le_rfl) hK
    rw [disp_eq, disp_eq (|K₀| * C)]; linarith
  have hMlow : ∃ c, ∀ u (j : ℕ), a * (j * Real.log 2) - |e₀ j| - c ≤ H j (M u) := by
    choose f hf using fun j => curve_lower (H j) (hH.cont j) M
    obtain ⟨c₁, hc₁⟩ := finite_bound (fun j => a * (j * Real.log 2) - f j) n
    obtain ⟨c₂, hc₂⟩ := curve_lower (H n) (hH.cont n) P
    refine ⟨max c₁ (a * (n * Real.log 2) - c₂), fun u j => ?_⟩
    rcases le_total n j with h | h
    · obtain ⟨s, hs⟩ := (hM u).2 j h
      have := hc₂ s
      have := le_max_right c₁ (a * (n * Real.log 2) - c₂)
      have := le_abs_self (e₀ j)
      linarith
    · have h3 := hc₁ j h
      have := hf j u
      have := le_max_left c₁ (a * (n * Real.log 2) - c₂)
      have := abs_nonneg (e₀ j)
      linarith
  -- the two tails
  have T : ∀ x : Space d, ‖x‖ ≤ R → ∃ A : Curve d, A 0 = x ∧ A 1 = π n x ∧ (∀ t, ‖A t - x‖ ≤ disp (|K₀| * C) q n) ∧
      ∀ t, t ≠ 0 → OnTail H a |K₀| q (fun n => |e₀ n|) x (A t) := fun x hx =>
    tail h1 h2b H a |K₀| C q _ π n₁ x hK hC (fun m hm => by
      obtain ⟨Λ, h⟩ := (hn m hm).2 x hx
      refine ⟨Λ, fun u j => ?_⟩
      obtain ⟨k, hk, h3, h4⟩ := h u j
      exact ⟨k, hk, h3.trans (up k), by have := le_abs_self (e₀ j); linarith⟩) n hn1 hn3
  obtain ⟨A, hA0, hA1, hA, hA'⟩ := T (P 0) (hP 0)
  obtain ⟨B, hB0, hB1, hB, hB'⟩ := T (P 1) (hP 1)
  obtain ⟨Q, hQ0, hQ1, hQ, hQ'⟩ := h2c P M A B _ (δ / 2) (half_pos hδ) hA0 hB0 (hA1.trans hM0.symm) (hB1.trans hM1.symm) hMP hA hB
  obtain ⟨c, hc⟩ := hMlow
  refine ⟨Q, hQ0, hQ1, fun t => (hQ t).trans ?_, c, fun t ht => ?_, fun t j => ?_⟩
  · have := hn₂ n hn2; linarith
  · rcases hQ' t ht with ⟨u, hu⟩ | ⟨s, hs, hu⟩ | ⟨s, hs, hu⟩
    · exact ⟨c, fun j => hu ▸ hc u j⟩
    · exact hu ▸ (hA' s hs).height
    · exact hu ▸ (hB' s hs).height
  · have triv : ∀ v : Space d, ∃ k ≤ j, ‖v - v‖ ≤ disp (|K₀| * C) q k ∧ H k v + a * ((j - k : ℝ) * Real.log 2) - |e₀ j| ≤ H j v := fun v => by
      refine ⟨j, le_rfl, ?_, ?_⟩
      · rw [sub_self, norm_zero, disp_eq]; exact mul_nonneg hKC (disp_one_nonneg q j)
      · have := abs_nonneg (e₀ j); simp only [sub_self, zero_mul, mul_zero, add_zero]; linarith
    by_cases h0 : t = 0
    · subst h0; exact Or.inr ⟨Q 0, Or.inl rfl, triv _⟩
    by_cases h1' : t = 1
    · subst h1'; exact Or.inr ⟨Q 1, Or.inr rfl, triv _⟩
    rcases hQ' t ⟨unitInterval.pos_iff_ne_zero.2 h0, unitInterval.lt_one_iff_ne_one.2 h1'⟩ with ⟨u, hu⟩ | ⟨s, hs, hu⟩ | ⟨s, hs, hu⟩
    · exact Or.inl (hu ▸ hc u j)
    · refine Or.inr ⟨Q 0, Or.inl rfl, ?_⟩
      rw [hQ0, hu]; exact (hA' s hs).alt hK hC j
    · refine Or.inr ⟨Q 1, Or.inr rfl, ?_⟩
      rw [hQ1, hu]; exact (hB' s hs).alt hK hC j

/-- **Step P5, Proposition 7.2**, from the steps P1, P2b, P2c, P4b. -/
theorem main_P5_of (h1 : StP1) (h2b : StP2b) (h2c : StP2c) (h4b : StP4b) : StP5 := by
  intro d H a hH P δ hδ
  obtain ⟨R, hR⟩ := (isCompact_range P.continuous).isBounded.exists_norm_le
  obtain ⟨e, K, q, he, -, -, h⟩ := critical_uniform h1 h2b h2c h4b H a hH R
  obtain ⟨Q, h0, h1', h2, C, h3⟩ := h P (fun t => hR _ (mem_range_self t)) δ hδ
  exact ⟨Q, h0, h1', h2, e, K, q, C, he, h3⟩

end ThickPoints.Pf
