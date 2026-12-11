import Mathlib

/-!
# Tools for Lemma B8.1 (packet PB9)

Small general facts used in the proof of `MarksBufferedStatement`:

* `isStoppingTime_add_nnreal`: `τ + c` is a stopping time for `ℝ≥0`-indexed filtrations (Mathlib's `add_const` needs
  an additive group of times);
* `delayedSeq`: the delayed anchors `S''_0 = T_0`, `S''_{n+1} = max(T_{n+1}, S''_n + 1)` of blueprint B8.1, Step 5:
  stopping times with gaps `≥ 1`, equal to `T_n` when the `T_n` already have gaps `≥ 1`;
* `exists_enum_strictMono`: enumeration of a finite index set in increasing order of an injective real label;
* `sum_sub_le_of_disjoint`: increments of a monotone function over disjoint subintervals of `[x₀, x₁]` add up to at
  most its increment over `[x₀, x₁]`;
* `measure_le_lintegral_of_ae_one_le`: outer-measure Markov bound `μ s ≤ ∫ F` when `1 ≤ F` a.e. on `s`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace ConformalDimension.Radial.PB9

/-! ### Stopping times -/

/-- `τ + c` is a stopping time (times in `ℝ≥0`, values in `ℝ≥0∞`). -/
theorem isStoppingTime_add_nnreal {Ω : Type*} {m : MeasurableSpace Ω} {f : Filtration ℝ≥0 m}
    {τ : Ω → ℝ≥0∞} (hτ : IsStoppingTime f τ) (c : ℝ≥0) :
    IsStoppingTime f fun ω => (τ ω + (c : ℝ≥0∞) : ℝ≥0∞) := by
  intro j
  by_cases hcj : c ≤ j
  · have h := f.mono (tsub_le_self : j - c ≤ j) _ (hτ (j - c))
    convert h using 1
    ext ω
    change τ ω + (c : ℝ≥0∞) ≤ (j : ℝ≥0∞) ↔ τ ω ≤ ((j - c : ℝ≥0) : ℝ≥0∞)
    rw [ENNReal.coe_sub, ENNReal.le_sub_iff_add_le_right ENNReal.coe_ne_top (ENNReal.coe_le_coe.2 hcj)]
  · convert @MeasurableSet.empty Ω (f j) using 1
    ext ω
    simp only [mem_empty_iff_false, iff_false]
    change ¬ τ ω + (c : ℝ≥0∞) ≤ (j : ℝ≥0∞)
    intro h
    exact hcj (ENNReal.coe_le_coe.1 (le_add_self.trans h))

/-- **Delayed anchors** `S''_0 = T_0`, `S''_{n+1} = max(T_{n+1}, S''_n + 1)`. -/
def delayedSeq {Ω : Type*} (T : ℕ → Ω → ℝ≥0∞) : ℕ → Ω → ℝ≥0∞
  | 0 => T 0
  | n + 1 => fun ω => max (T (n + 1) ω) (delayedSeq T n ω + 1)

theorem isStoppingTime_delayedSeq {Ω : Type*} {m : MeasurableSpace Ω} {f : Filtration ℝ≥0 m}
    {T : ℕ → Ω → ℝ≥0∞} (hT : ∀ n, IsStoppingTime f (T n)) (n : ℕ) : IsStoppingTime f (delayedSeq T n) := by
  induction n with
  | zero => exact hT 0
  | succ n ih =>
    have h1 : IsStoppingTime f fun ω => (delayedSeq T n ω + 1 : ℝ≥0∞) := by
      have := isStoppingTime_add_nnreal ih 1
      simpa only [ENNReal.coe_one] using this
    exact (hT (n + 1)).max h1

theorem delayedSeq_add_one_le {Ω : Type*} (T : ℕ → Ω → ℝ≥0∞) (n : ℕ) (ω : Ω) :
    delayedSeq T n ω + 1 ≤ delayedSeq T (n + 1) ω := le_max_right _ _

theorem ae_delayedSeq_ne_top {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} {T : ℕ → Ω → ℝ≥0∞}
    (hT : ∀ n, ∀ᵐ ω ∂μ, T n ω ≠ ⊤) (n : ℕ) : ∀ᵐ ω ∂μ, delayedSeq T n ω ≠ ⊤ := by
  induction n with
  | zero => exact hT 0
  | succ n ih =>
    filter_upwards [hT (n + 1), ih] with ω h1 h2
    exact (max_lt (lt_top_iff_ne_top.2 h1) (ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 h2, ENNReal.one_lt_top⟩)).ne

/-- If the `T_n` (`n < N`) already have gaps `≥ 1`, the delayed anchors are the `T_n`. -/
theorem delayedSeq_eq {Ω : Type*} (T : ℕ → Ω → ℝ≥0∞) {N : ℕ} {ω : Ω}
    (h : ∀ n, n + 1 < N → T n ω + 1 ≤ T (n + 1) ω) : ∀ n < N, delayedSeq T n ω = T n ω := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    change max (T (n + 1) ω) (delayedSeq T n ω + 1) = T (n + 1) ω
    rw [ih (by omega)]
    exact max_eq_left (h n hn)

/-! ### Enumerations and sums -/

/-- **Enumeration in increasing order of a label.** If `b` is injective on the finite set `S`, there is an enumeration
`e : Fin |S| → ℕ` of `S` with `b ∘ e` strictly increasing. -/
theorem exists_enum_strictMono {S : Finset ℕ} {b : ℕ → ℝ} (hb : Set.InjOn b S) :
    ∃ e : Fin S.card → ℕ, (∀ n, e n ∈ S) ∧ StrictMono (b ∘ e) ∧ Function.Injective e ∧
      ∀ f : ℕ → ℝ, ∑ i ∈ S, f i = ∑ n, f (e n) := by
  classical
  set T : Finset ℝ := S.image b with hT
  have hcard : T.card = S.card := Finset.card_image_of_injOn hb
  set o : Fin S.card ↪o ℝ := T.orderEmbOfFin hcard with ho
  have hoT : ∀ n, o n ∈ T := fun n => Finset.orderEmbOfFin_mem T hcard n
  have hex : ∀ n, ∃ i ∈ S, b i = o n := fun n => by
    obtain ⟨i, hi, h⟩ := Finset.mem_image.1 (hoT n)
    exact ⟨i, hi, h⟩
  set e : Fin S.card → ℕ := fun n => Function.invFunOn b (S : Set ℕ) (o n) with he
  have hmem : ∀ n, e n ∈ S := fun n => by
    obtain ⟨i, hi, h⟩ := hex n
    exact Function.invFunOn_mem ⟨i, hi, h⟩
  have hbe : ∀ n, b (e n) = o n := fun n => by
    obtain ⟨i, hi, h⟩ := hex n
    exact Function.invFunOn_eq ⟨i, hi, h⟩
  have hmono : StrictMono (b ∘ e) := fun n m hnm => by
    simp only [Function.comp_apply, hbe]
    exact o.strictMono hnm
  have hinj : Function.Injective e := fun n m h => o.injective (by rw [← hbe n, ← hbe m, h])
  refine ⟨e, hmem, hmono, hinj, fun f => ?_⟩
  have himg : Finset.univ.image e = S := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 hx
      exact hmem n
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_congr himg.symm fun _ _ => rfl, Finset.sum_image fun n _ m _ h => hinj h]

/-- **Increments over disjoint subintervals.** For monotone `f` and intervals `[b_i, c_i] ⊆ [x₀, x₁]` (`i ∈ S`)
pairwise disjoint up to endpoints: `Σ_i (f(c_i) − f(b_i)) ≤ f(x₁) − f(x₀)`. -/
theorem sum_sub_le_of_disjoint {f : ℝ → ℝ} (hf : Monotone f) (S : Finset ℕ) (b c : ℕ → ℝ)
    (hbc : ∀ i ∈ S, b i ≤ c i) (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → c i ≤ b j ∨ c j ≤ b i)
    {x₀ x₁ : ℝ} (h01 : x₀ ≤ x₁) (hrange : ∀ i ∈ S, x₀ ≤ b i ∧ c i ≤ x₁) :
    ∑ i ∈ S, (f (c i) - f (b i)) ≤ f x₁ - f x₀ := by
  classical
  induction S using Finset.induction_on_max_value b generalizing x₁ with
  | empty => simp only [Finset.sum_empty, sub_nonneg]; exact hf h01
  | insert m S hmS hmax ih =>
    rw [Finset.sum_insert hmS]
    have hbcS : ∀ i ∈ S, b i ≤ c i := fun i hi => hbc i (Finset.mem_insert_of_mem hi)
    have hdisjS : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → c i ≤ b j ∨ c j ≤ b i := fun i hi j hj hij =>
      hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    have hm := hrange m (Finset.mem_insert_self m S)
    have hbcm := hbc m (Finset.mem_insert_self m S)
    by_cases hA : ∀ i ∈ S, c i ≤ b m
    · have := ih hbcS hdisjS hm.1 fun i hi => ⟨(hrange i (Finset.mem_insert_of_mem hi)).1, hA i hi⟩
      have := hf hm.2
      linarith
    · push Not at hA
      obtain ⟨i, hi, hci⟩ := hA
      have him : i ≠ m := fun h => hmS (h ▸ hi)
      have hcm : c m ≤ b i := by
        rcases hdisj i (Finset.mem_insert_of_mem hi) m (Finset.mem_insert_self m S) him with h | h
        · exact absurd h (not_le.2 hci)
        · exact h
      have hbm : b m = c m := le_antisymm hbcm (hcm.trans (hmax i hi))
      have := ih hbcS hdisjS h01 fun i hi => hrange i (Finset.mem_insert_of_mem hi)
      rw [hbm, sub_self, zero_add]
      exact this

/-! ### Outer measures -/

/-- **Markov bound for an arbitrary set**: if `1 ≤ F` almost everywhere on `s`, then `μ s ≤ ∫⁻ F`. -/
theorem measure_le_lintegral_of_ae_one_le {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} {s : Set Ω}
    {F : Ω → ℝ≥0∞} (hF : AEMeasurable F μ) (h : ∀ᵐ ω ∂μ, ω ∈ s → 1 ≤ F ω) : μ s ≤ ∫⁻ ω, F ω ∂μ := by
  calc μ s ≤ μ {ω | 1 ≤ F ω} := measure_mono_ae (h.mono fun ω hω hs => hω hs)
    _ = 1 * μ {ω | 1 ≤ F ω} := (one_mul _).symm
    _ ≤ ∫⁻ ω, F ω ∂μ := mul_meas_ge_le_lintegral₀ hF 1

end ConformalDimension.Radial.PB9
