import Mathlib

/-!
# O16-SpanMeas, deterministic part: visit spans and visit orders of closed sets are Borel

For a path `γ ∈ C([0,1], Y)` run at unit speed on `[0, L]` (`τ ↦ IccExtend γ (τ / L)`, the shape of
`s18CommonUnitPath`) and a closed set `A ⊆ Y`:

* **the span set** `o16SpanSet A ⊆ C([0,1], Y) × ℝ × ℝ`: the triples `(γ, L, v)` such that any two
  visits of `A` at times `τ₁ ≤ τ₂ ∈ [0, L]` satisfy `τ₂ − τ₁ ≤ v`;
* **the order set** `o16OrderSet A A' ⊆ C([0,1], Y) × ℝ`: the pairs `(γ, L)` such that no visit of
  `A'` lies between two visits of `A`.

Both are Borel (`o16_measurableSet_spanSet`, `o16_measurableSet_orderSet`) for the Borel σ-algebra
of the compact-open topology on `C([0,1], Y)` (no countability assumption on `Y`). Route: split by
the sign of `L`. For `L < 0` the clause is vacuous; for `L = 0` every time is `0` and `τ / 0 = 0`,
so the clause only involves `γ 0`; for `L > 0` substitute `τ = L s` with `s ∈ [0,1]`: the
complement of the clause is the projection along the compact factor `[0,1]²` (resp. `[0,1]³`) of a
countable union of closed sets (the strict inequality `L(s₂ − s₁) > v` is the union over `n` of
`L(s₂ − s₁) ≥ v + 1/(n+1)`; evaluation `C([0,1], Y) × [0,1] → Y` is continuous), hence `F_σ`
(`isClosedMap_fst_of_compactSpace`).
-/

set_option autoImplicit false

noncomputable section

open Set MeasureTheory Topology

namespace PositiveQMetric

/-! ## Two general facts -/

/-- A set cut by the sign of a measurable real function into three measurable pieces is
measurable. -/
theorem o16_measurableSet_of_trichotomy {X : Type*} [MeasurableSpace X] {S : Set X}
    {f : X → ℝ} (hf : Measurable f) {A B C : Set X} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hC : MeasurableSet C)
    (h₁ : ∀ x, f x < 0 → (x ∈ S ↔ x ∈ A)) (h₂ : ∀ x, f x = 0 → (x ∈ S ↔ x ∈ B))
    (h₃ : ∀ x, 0 < f x → (x ∈ S ↔ x ∈ C)) : MeasurableSet S := by
  have e : S = ({x | f x < 0} ∩ A) ∪ ({x | f x = 0} ∩ B) ∪ ({x | 0 < f x} ∩ C) := by
    ext x
    simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
    rcases lt_trichotomy (f x) 0 with h | h | h
    · rw [h₁ x h]
      constructor
      · intro hx
        exact Or.inl (Or.inl ⟨h, hx⟩)
      · rintro ((⟨_, hx⟩ | ⟨h', _⟩) | ⟨h', _⟩)
        · exact hx
        · exact absurd h' h.ne
        · exact absurd h' (not_lt.mpr h.le)
    · rw [h₂ x h]
      constructor
      · intro hx
        exact Or.inl (Or.inr ⟨h, hx⟩)
      · rintro ((⟨h', _⟩ | ⟨_, hx⟩) | ⟨h', _⟩)
        · exact absurd h' (not_lt.mpr h.ge)
        · exact hx
        · exact absurd h' (not_lt.mpr h.le)
    · rw [h₃ x h]
      constructor
      · intro hx
        exact Or.inr ⟨h, hx⟩
      · rintro ((⟨h', _⟩ | ⟨h', _⟩) | ⟨_, hx⟩)
        · exact absurd h' (not_lt.mpr h.le)
        · exact absurd h' h.ne'
        · exact hx
  rw [e]
  exact (((measurableSet_lt hf measurable_const).inter hA).union
    ((hf (measurableSet_singleton 0)).inter hB)).union ((measurableSet_lt measurable_const hf).inter hC)

/-- The projection along a compact factor of a countable union of closed sets is Borel. -/
theorem o16_measurableSet_fst_image {X K : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace K] [CompactSpace K] {T : ℕ → Set (X × K)}
    (hT : ∀ n, IsClosed (T n)) : MeasurableSet (Prod.fst '' ⋃ n, T n) := by
  rw [image_iUnion]
  exact MeasurableSet.iUnion fun n => (isClosedMap_fst_of_compactSpace _ (hT n)).measurableSet

/-! ## The unit-speed path at times `L s` and at `L = 0` -/

section Path

variable {Y : Type*} [TopologicalSpace Y]

/-- At `L > 0`, the unit-speed path at time `L s` is `γ s`. -/
theorem o16_iccExtend_mul {γ : C(unitInterval, Y)} {L : ℝ} (hL : 0 < L) (s : unitInterval) :
    Set.IccExtend zero_le_one γ (L * (s : ℝ) / L) = γ s := by
  rw [mul_div_cancel_left₀ _ hL.ne']
  exact Set.IccExtend_val _ _ s

/-- At `L = 0`, the unit-speed path is `γ 0` at every time. -/
theorem o16_iccExtend_zero (γ : C(unitInterval, Y)) (τ : ℝ) :
    Set.IccExtend zero_le_one γ (τ / 0) = γ 0 := by
  rw [div_zero, Set.IccExtend_left]
  rfl

/-- At `L > 0`, a time of `[0, L]` divided by `L` lies in `[0, 1]`. -/
theorem o16_div_mem {L τ : ℝ} (hL : 0 < L) (hτ : τ ∈ Icc 0 L) : τ / L ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg hτ.1 hL.le, (div_le_one hL).mpr hτ.2⟩

/-- `L s ∈ [0, L]` for `s ∈ [0, 1]`, `L ≥ 0`. -/
theorem o16_mul_mem {L : ℝ} (hL : 0 ≤ L) (s : unitInterval) : L * (s : ℝ) ∈ Icc 0 L :=
  ⟨mul_nonneg hL s.2.1, mul_le_of_le_one_right hL s.2.2⟩

end Path

/-! ## The span set -/

section Span

variable {Y : Type*} [TopologicalSpace Y]

/-- **The span set** of a set `A ⊆ Y`: the triples `(γ, L, v)` such that any two visits of `A` by
the unit-speed path `τ ↦ IccExtend γ (τ / L)` at times `τ₁ ≤ τ₂ ∈ [0, L]` are at most `v` apart
(the span clause of `i11SpanEvent`, with `v = Λ' · u`). -/
def o16SpanSet (A : Set Y) : Set (C(unitInterval, Y) × ℝ × ℝ) :=
  {w | ∀ τ₁ ∈ Icc 0 w.2.1, ∀ τ₂ ∈ Icc 0 w.2.1, τ₁ ≤ τ₂ →
    Set.IccExtend zero_le_one w.1 (τ₁ / w.2.1) ∈ A →
    Set.IccExtend zero_le_one w.1 (τ₂ / w.2.1) ∈ A → τ₂ - τ₁ ≤ w.2.2}

/-- The bad set at level `n`: two visits `s₁ ≤ s₂` of `A` with `v + 1/(n+1) ≤ L (s₂ − s₁)`. -/
def o16SpanBad (A : Set Y) (n : ℕ) :
    Set ((C(unitInterval, Y) × ℝ × ℝ) × (unitInterval × unitInterval)) :=
  {u | (u.2.1 : ℝ) ≤ u.2.2 ∧ u.1.1 u.2.1 ∈ A ∧ u.1.1 u.2.2 ∈ A ∧
    u.1.2.2 + 1 / ((n : ℝ) + 1) ≤ u.1.2.1 * ((u.2.2 : ℝ) - u.2.1)}

/-- The bad sets are closed. -/
theorem o16_isClosed_spanBad {A : Set Y} (hA : IsClosed A) (n : ℕ) :
    IsClosed (o16SpanBad A n) := by
  have hγ : Continuous fun u : (C(unitInterval, Y) × ℝ × ℝ) × (unitInterval × unitInterval) =>
      u.1.1 := continuous_fst.fst
  have hs₁ : Continuous fun u : (C(unitInterval, Y) × ℝ × ℝ) × (unitInterval × unitInterval) =>
      u.2.1 := continuous_snd.fst
  have hs₂ : Continuous fun u : (C(unitInterval, Y) × ℝ × ℝ) × (unitInterval × unitInterval) =>
      u.2.2 := continuous_snd.snd
  have hL : Continuous fun u : (C(unitInterval, Y) × ℝ × ℝ) × (unitInterval × unitInterval) =>
      u.1.2.1 := continuous_fst.snd.fst
  have hv : Continuous fun u : (C(unitInterval, Y) × ℝ × ℝ) × (unitInterval × unitInterval) =>
      u.1.2.2 := continuous_fst.snd.snd
  refine (isClosed_le (continuous_subtype_val.comp hs₁) (continuous_subtype_val.comp hs₂)).inter
    ((hA.preimage (hγ.eval hs₁)).inter ((hA.preimage (hγ.eval hs₂)).inter
      (isClosed_le (hv.add continuous_const) (hL.mul ((continuous_subtype_val.comp hs₂).sub
        (continuous_subtype_val.comp hs₁))))))

/-- **The span set is Borel.** -/
theorem o16_measurableSet_spanSet [MeasurableSpace C(unitInterval, Y)]
    [OpensMeasurableSpace C(unitInterval, Y)] {A : Set Y} (hA : IsClosed A) :
    MeasurableSet (o16SpanSet A) := by
  have hf : Measurable fun w : C(unitInterval, Y) × ℝ × ℝ => w.2.1 := measurable_snd.fst
  have h0 : IsClosed {w : C(unitInterval, Y) × ℝ × ℝ | w.1 0 ∈ A} :=
    hA.preimage ((continuous_eval_const 0).comp continuous_fst)
  refine o16_measurableSet_of_trichotomy hf MeasurableSet.univ
    (h0.measurableSet.compl.union
      (measurableSet_le (f := fun _ => (0 : ℝ)) measurable_const measurable_snd.snd))
    (o16_measurableSet_fst_image fun n => o16_isClosed_spanBad hA n).compl ?_ ?_ ?_
  · -- `L < 0`: no times
    intro w hw
    simp only [mem_univ, iff_true]
    intro τ₁ h₁
    exact absurd (h₁.1.trans h₁.2) (not_le.mpr hw)
  · -- `L = 0`: every time is `0`, the path is `γ 0`
    intro w hw
    simp only [o16SpanSet, mem_ofPred_eq, mem_union, mem_compl_iff]
    rw [hw]
    simp only [o16_iccExtend_zero]
    constructor
    · intro hS
      by_cases hγ : w.1 0 ∈ A
      · right
        have := hS 0 ⟨le_rfl, le_rfl⟩ 0 ⟨le_rfl, le_rfl⟩ le_rfl hγ hγ
        linarith
      · exact Or.inl hγ
    · rintro (hγ | hv) τ₁ h₁ τ₂ h₂ _ hv₁ _
      · exact absurd hv₁ hγ
      · have e₁ : τ₁ = 0 := le_antisymm h₁.2 h₁.1
        have e₂ : τ₂ = 0 := le_antisymm h₂.2 h₂.1
        rw [e₁, e₂]
        linarith
  · -- `L > 0`: substitute `τ = L s`
    intro w hw
    rw [mem_compl_iff, mem_image]
    constructor
    · rintro hS ⟨⟨w', s⟩, hmem, rfl⟩
      rw [mem_iUnion] at hmem
      obtain ⟨n, hs12, hv1, hv2, hlt⟩ := hmem
      have h := hS (w'.2.1 * (s.1 : ℝ)) (o16_mul_mem hw.le s.1) (w'.2.1 * (s.2 : ℝ))
        (o16_mul_mem hw.le s.2) (mul_le_mul_of_nonneg_left hs12 hw.le)
        (by rw [o16_iccExtend_mul hw]; exact hv1) (by rw [o16_iccExtend_mul hw]; exact hv2)
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      rw [mul_sub] at hlt
      linarith
    · intro hnot τ₁ h₁ τ₂ h₂ h12 hv₁ hv₂
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      have m₁ := o16_div_mem hw h₁
      have m₂ := o16_div_mem hw h₂
      refine hnot ⟨(w, (⟨τ₁ / w.2.1, m₁⟩, ⟨τ₂ / w.2.1, m₂⟩)), mem_iUnion.mpr ⟨n, ?_, ?_, ?_, ?_⟩, rfl⟩
      · exact div_le_div_of_nonneg_right h12 hw.le
      · rw [Set.IccExtend_of_mem _ _ m₁] at hv₁
        exact hv₁
      · rw [Set.IccExtend_of_mem _ _ m₂] at hv₂
        exact hv₂
      · show w.2.2 + 1 / ((n : ℝ) + 1) ≤ w.2.1 * (τ₂ / w.2.1 - τ₁ / w.2.1)
        rw [mul_sub, mul_div_cancel₀ _ hw.ne', mul_div_cancel₀ _ hw.ne']
        linarith

end Span

/-! ## The order set -/

section Order

variable {Y : Type*} [TopologicalSpace Y]

/-- **The order set** of `A, A' ⊆ Y`: the pairs `(γ, L)` such that no visit of `A'` by the
unit-speed path `τ ↦ IccExtend γ (τ / L)` lies between two visits of `A` at times of `[0, L]`
(the non-interleaving clause of `i11SpanEvent`). -/
def o16OrderSet (A A' : Set Y) : Set (C(unitInterval, Y) × ℝ) :=
  {w | ∀ τ₁ τ₂ τ₃ : ℝ, τ₁ ∈ Icc 0 w.2 → τ₃ ∈ Icc 0 w.2 → τ₁ ≤ τ₂ → τ₂ ≤ τ₃ →
    Set.IccExtend zero_le_one w.1 (τ₁ / w.2) ∈ A →
    Set.IccExtend zero_le_one w.1 (τ₂ / w.2) ∈ A' →
    Set.IccExtend zero_le_one w.1 (τ₃ / w.2) ∈ A → False}

/-- The bad set: visits `s₁ ≤ s₂ ≤ s₃` of `A`, `A'`, `A`. -/
def o16OrderBad (A A' : Set Y) :
    Set ((C(unitInterval, Y) × ℝ) × (unitInterval × unitInterval × unitInterval)) :=
  {u | (u.2.1 : ℝ) ≤ u.2.2.1 ∧ (u.2.2.1 : ℝ) ≤ u.2.2.2 ∧ u.1.1 u.2.1 ∈ A ∧ u.1.1 u.2.2.1 ∈ A' ∧
    u.1.1 u.2.2.2 ∈ A}

/-- The bad set is closed. -/
theorem o16_isClosed_orderBad {A A' : Set Y} (hA : IsClosed A) (hA' : IsClosed A') :
    IsClosed (o16OrderBad A A') := by
  have hγ : Continuous fun u : (C(unitInterval, Y) × ℝ) ×
      (unitInterval × unitInterval × unitInterval) => u.1.1 := continuous_fst.fst
  have hs₁ : Continuous fun u : (C(unitInterval, Y) × ℝ) ×
      (unitInterval × unitInterval × unitInterval) => u.2.1 := continuous_snd.fst
  have hs₂ : Continuous fun u : (C(unitInterval, Y) × ℝ) ×
      (unitInterval × unitInterval × unitInterval) => u.2.2.1 := continuous_snd.snd.fst
  have hs₃ : Continuous fun u : (C(unitInterval, Y) × ℝ) ×
      (unitInterval × unitInterval × unitInterval) => u.2.2.2 := continuous_snd.snd.snd
  exact (isClosed_le (continuous_subtype_val.comp hs₁) (continuous_subtype_val.comp hs₂)).inter
    ((isClosed_le (continuous_subtype_val.comp hs₂) (continuous_subtype_val.comp hs₃)).inter
      ((hA.preimage (hγ.eval hs₁)).inter ((hA'.preimage (hγ.eval hs₂)).inter
        (hA.preimage (hγ.eval hs₃)))))

/-- **The order set is Borel.** -/
theorem o16_measurableSet_orderSet [MeasurableSpace C(unitInterval, Y)]
    [OpensMeasurableSpace C(unitInterval, Y)] {A A' : Set Y} (hA : IsClosed A)
    (hA' : IsClosed A') : MeasurableSet (o16OrderSet A A') := by
  have hf : Measurable fun w : C(unitInterval, Y) × ℝ => w.2 := measurable_snd
  have h0 : IsClosed {w : C(unitInterval, Y) × ℝ | w.1 0 ∈ A ∧ w.1 0 ∈ A'} :=
    (hA.preimage ((continuous_eval_const 0).comp continuous_fst)).inter
      (hA'.preimage ((continuous_eval_const 0).comp continuous_fst))
  have hbad : MeasurableSet (Prod.fst '' ⋃ _n : ℕ, o16OrderBad A A') :=
    o16_measurableSet_fst_image fun _ => o16_isClosed_orderBad hA hA'
  refine o16_measurableSet_of_trichotomy hf MeasurableSet.univ h0.measurableSet.compl hbad.compl
    ?_ ?_ ?_
  · -- `L < 0`: no times
    intro w hw
    simp only [mem_univ, iff_true]
    intro τ₁ τ₂ τ₃ h₁
    exact absurd (h₁.1.trans h₁.2) (not_le.mpr hw)
  · -- `L = 0`: the path is `γ 0` at every time
    intro w hw
    simp only [o16OrderSet, mem_ofPred_eq, mem_compl_iff]
    rw [hw]
    simp only [o16_iccExtend_zero]
    constructor
    · rintro hS ⟨h1, h2⟩
      exact hS 0 0 0 ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩ le_rfl le_rfl h1 h2 h1
    · intro hn τ₁ τ₂ τ₃ _ _ _ _ h1 h2 _
      exact hn ⟨h1, h2⟩
  · -- `L > 0`: substitute `τ = L s`
    intro w hw
    rw [mem_compl_iff, mem_image]
    constructor
    · rintro hS ⟨⟨w', s⟩, hmem, rfl⟩
      rw [mem_iUnion] at hmem
      obtain ⟨_, h12, h23, hv1, hv2, hv3⟩ := hmem
      exact hS (w'.2 * (s.1 : ℝ)) (w'.2 * (s.2.1 : ℝ)) (w'.2 * (s.2.2 : ℝ))
        (o16_mul_mem hw.le s.1) (o16_mul_mem hw.le s.2.2)
        (mul_le_mul_of_nonneg_left h12 hw.le) (mul_le_mul_of_nonneg_left h23 hw.le)
        (by rw [o16_iccExtend_mul hw]; exact hv1) (by rw [o16_iccExtend_mul hw]; exact hv2)
        (by rw [o16_iccExtend_mul hw]; exact hv3)
    · intro hnot τ₁ τ₂ τ₃ h₁ h₃ h12 h23 hv₁ hv₂ hv₃
      have h₂ : τ₂ ∈ Icc 0 w.2 := ⟨h₁.1.trans h12, h23.trans h₃.2⟩
      have m₁ := o16_div_mem hw h₁
      have m₂ := o16_div_mem hw h₂
      have m₃ := o16_div_mem hw h₃
      rw [Set.IccExtend_of_mem _ _ m₁] at hv₁
      rw [Set.IccExtend_of_mem _ _ m₂] at hv₂
      rw [Set.IccExtend_of_mem _ _ m₃] at hv₃
      exact hnot ⟨(w, (⟨τ₁ / w.2, m₁⟩, ⟨τ₂ / w.2, m₂⟩, ⟨τ₃ / w.2, m₃⟩)),
        mem_iUnion.mpr ⟨0, div_le_div_of_nonneg_right h12 hw.le,
          div_le_div_of_nonneg_right h23 hw.le, hv₁, hv₂, hv₃⟩, rfl⟩

end Order

end PositiveQMetric
