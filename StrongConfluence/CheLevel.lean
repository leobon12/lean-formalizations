import NonposCharge.Proofs.S05MtaTS

/-!
# The chaining, part (e), part 1: a random level from the tails of the single levels

**`exists_level`**: events `Bad k` with `P (Bad k) ≤ C e^{-ck²/log(k+2)}` give a measurable `M₀ : Ω → ℕ` with a tail of the same form such that almost surely `Bad k` fails for all `k ≥ M₀`.
The events need not be measurable. The new constants depend on `c`, `C` only.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open NonposCharge.Proofs.S05Mta (tl tl_pos sum_tail)
open scoped ENNReal

namespace StrongConfluence.Che

theorem exists_level {c C : ℝ} (hc : 0 < c) (hC : 0 < C) : ∃ c' C' : ℝ, 0 < c' ∧ 0 < C' ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Bad : ℕ → Set Ω), (∀ k, P (Bad k) ≤ ENNReal.ofReal (C * tl c k)) →
    ∃ M₀ : Ω → ℕ, Measurable M₀ ∧ (∀ m, P {ω | m < M₀ ω} ≤ ENNReal.ofReal (C' * tl c' m)) ∧ ∀ᵐ ω ∂P, ∀ k, M₀ ω ≤ k → ω ∉ Bad k := by
  classical
  obtain ⟨A, hA, hsum⟩ := sum_tail hc
  refine ⟨c / 2, C * A, by positivity, by positivity, fun {Ω _} P Bad hBad => ?_⟩
  let B : ℕ → Set Ω := fun k => toMeasurable P (Bad k)
  have hB : ∀ k, MeasurableSet (B k) := fun k => measurableSet_toMeasurable _ _
  have htail : ∀ m, P (⋃ k ≥ m, B k) ≤ ENNReal.ofReal (C * A * tl (c / 2) m) := fun m => by
    have e : (⋃ k ≥ m, B k) = ⋃ N : ℕ, ⋃ k ∈ Finset.Icc m N, B k := by
      ext ω; simp only [mem_iUnion, Finset.mem_Icc, exists_prop]
      exact ⟨fun ⟨k, h, h'⟩ => ⟨k, k, ⟨h, le_rfl⟩, h'⟩, fun ⟨_, k, h, h'⟩ => ⟨k, h.1, h'⟩⟩
    have hmono : Monotone fun N : ℕ => ⋃ k ∈ Finset.Icc m N, B k := fun N N' h => biUnion_subset_biUnion_left fun k hk => by
      simp only [Finset.coe_Icc, mem_Icc] at hk ⊢; exact ⟨hk.1, hk.2.trans h⟩
    rw [e, hmono.measure_iUnion]
    refine iSup_le fun N => (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun k _ => (measure_toMeasurable (Bad k)).trans_le (hBad k)).trans ?_)
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => (mul_pos hC (tl_pos c k)).le, ← Finset.mul_sum, mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hsum m N) hC.le)
  let G : ℕ → Set Ω := fun m => (⋃ k ≥ m, B k)ᶜ
  have hG : ∀ m, MeasurableSet (G m) := fun m => (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => hB k).compl
  let p : Ω → ℕ → Prop := fun ω m => ω ∈ G m ∨ ∀ n, ω ∉ G n
  have hp : ∀ ω, ∃ m, p ω m := fun ω => by
    by_cases h : ∃ n, ω ∈ G n
    · exact h.imp fun _ => Or.inl
    · exact ⟨0, Or.inr fun n hn => h ⟨n, hn⟩⟩
  refine ⟨fun ω => Nat.find (hp ω), measurable_find hp fun m => ?_, fun m => ?_, ?_⟩
  · exact (hG m).union (show MeasurableSet {ω | ∀ n, ω ∉ G n} by rw [ofPred_forall]; exact MeasurableSet.iInter fun n => (hG n).compl)
  · refine (measure_mono fun ω (hω : m < Nat.find (hp ω)) => ?_).trans (htail m)
    by_contra h
    exact (Nat.find_min (hp ω) hω) (Or.inl h)
  · have h0 : P (⋂ n, (G n)ᶜ) = 0 := by
      have h1 : Tendsto (fun m : ℕ => tl (c / 2) m) atTop (𝓝 0) := by
        obtain ⟨A', hA', hs'⟩ := sum_tail (half_pos hc)
        have hs : Summable fun m : ℕ => tl (c / 2) m := by
          refine summable_of_sum_range_le (c := A' * tl (c / 2 / 2) 0) (fun m => (tl_pos _ _).le) fun N => ?_
          refine (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k _ _ => (tl_pos _ _).le).trans (hs' 0 N)
          simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega
        exact hs.tendsto_atTop_zero
      have h2 := ENNReal.tendsto_ofReal (h1.const_mul (C * A))
      rw [mul_zero, ENNReal.ofReal_zero] at h2
      refine le_antisymm (ge_of_tendsto' h2 fun m => (measure_mono (iInter_subset _ m)).trans ?_) zero_le
      rw [compl_compl]; exact htail m
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with ω hω k hk hbad
    rcases Nat.find_spec (hp ω) with h | h
    · exact h (mem_iUnion₂.2 ⟨k, hk, subset_toMeasurable _ _ hbad⟩)
    · exact hω (mem_iInter.2 h)

end StrongConfluence.Che
