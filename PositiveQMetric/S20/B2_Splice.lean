import PositiveQMetric.Metric.Length
import HigherDimLQGMetric.Metric.Reparam
import Mathlib.Tactic

/-!
# Splicing finitely many replacement arcs into a curve

SV-20.10 (paper p. 92, text lines 4835–4840): "Pick an interior point of each edge and finitely
many pairwise disjoint replacement neighbourhoods ... Replace that subarc."

`s20Splice γ n sm sp R` replaces `γ` on each open window `(sm i, sp i)`, `i < n`, by the arc
`R i` on `[0,1]` (affinely reparametrized). We prove continuity (in any topology), injectivity,
and the length identities on windows and gaps. We also record the length function of a
finite curve (`s20_exists_lengthFun`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Topology
open LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric

/-- The length function of a finite metric-continuous curve. -/
theorem s20_exists_lengthFun {X : Type*} (E : ExtMetric X) {γ : ℝ → X} {L : ℝ}
    (hγ : E.IsCurve γ 0 L) (hfin : E.len γ 0 L ≠ ∞) :
    ∃ Λ : ℝ → ℝ, (∀ a b, 0 ≤ a → a ≤ b → b ≤ L → E.len γ a b = ENNReal.ofReal (Λ b - Λ a)) ∧
      MonotoneOn Λ (Icc 0 L) ∧ ContinuousOn Λ (Icc 0 L) ∧ Λ 0 = 0 := by
  have hfin' : ∀ a b, 0 ≤ a → a ≤ b → b ≤ L → E.len γ a b ≠ ∞ := fun a b ha _ hb =>
    ne_top_of_le_ne_top hfin (curveLength_mono _ ha hb)
  have hadd : ∀ a b, 0 ≤ a → a ≤ b → b ≤ L →
      E.len γ a b = ENNReal.ofReal ((E.len γ 0 b).toReal - (E.len γ 0 a).toReal) := by
    intro a b ha hab hb
    have h := E.len_add γ ha hab
    rw [← h, ENNReal.toReal_add (hfin' 0 a le_rfl ha (hab.trans hb)) (hfin' a b ha hab hb),
      add_sub_cancel_left, ENNReal.ofReal_toReal (hfin' a b ha hab hb)]
  refine ⟨fun s => (E.len γ 0 s).toReal, hadd, ?_, ?_, by simp⟩
  · intro a ha b hb hab
    have h := E.len_add γ ha.1 hab
    have h2 : E.len γ 0 a ≤ E.len γ 0 b := h ▸ le_add_right le_rfl
    exact ENNReal.toReal_mono (hfin' 0 b le_rfl hb.1 hb.2) h2
  · have hc := HigherDimLQGMetric.continuousOn_variationOnFromTo (Q := E.pt ∘ γ) hγ.1 hγ.2 hfin
    refine hc.congr fun s hs => ?_
    rw [variationOnFromTo.eq_of_le _ _ hs.1, inter_eq_right.mpr (Icc_subset_Icc le_rfl hs.2)]
    rfl

/-- Continuity on a finite union of closed sets. -/
theorem s20_continuousOn_biUnion_closed {Y : Type*} [TopologicalSpace Y] {f : ℝ → Y}
    (S : ℕ → Set ℝ) (hS : ∀ i, IsClosed (S i)) (m : ℕ)
    (h : ∀ i, i < m → ContinuousOn f (S i)) : ContinuousOn f (⋃ i ∈ Finset.range m, S i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.range_add_one, Finset.set_biUnion_insert]
    exact (h m (Nat.lt_succ_self m)).union_of_isClosed
      (ih fun i hi => h i (Nat.lt_succ_of_lt hi)) (hS m)
      (isClosed_biUnion_finset fun i _ => hS i)

section Splice
variable {Y : Type*}

/-- The affine window coordinate. -/
def s20aff (sm sp x : ℝ) : ℝ := (x - sm) / (sp - sm)

/-- Replace `γ` on the windows `(sm i, sp i)` by the arcs `R i`. -/
def s20Splice (γ : ℝ → Y) (n : ℕ) (sm sp : ℕ → ℝ) (R : ℕ → ℝ → Y) (x : ℝ) : Y :=
  if h : ∃ i, i < n ∧ x ∈ Ioo (sm i) (sp i) then R h.choose (s20aff (sm h.choose) (sp h.choose) x)
  else γ x

theorem s20aff_mem_Ioo {sm sp x : ℝ} (hx : x ∈ Ioo sm sp) : s20aff sm sp x ∈ Ioo 0 1 := by
  have h : 0 < sp - sm := by linarith [hx.1, hx.2]
  refine ⟨div_pos (by linarith [hx.1]) h, (div_lt_one h).mpr (by linarith [hx.2])⟩

theorem s20aff_mem_Icc {sm sp x : ℝ} (hlt : sm < sp) (hx : x ∈ Icc sm sp) :
    s20aff sm sp x ∈ Icc 0 1 := by
  have h : 0 < sp - sm := by linarith
  refine ⟨div_nonneg (by linarith [hx.1]) h.le, (div_le_one h).mpr (by linarith [hx.2])⟩

theorem s20aff_left {sm sp : ℝ} : s20aff sm sp sm = 0 := by simp [s20aff]

theorem s20aff_right {sm sp : ℝ} (hlt : sm < sp) : s20aff sm sp sp = 1 := by
  simp only [s20aff]
  exact div_self (by linarith)

theorem s20aff_point {sm sp u : ℝ} (hlt : sm < sp) : s20aff sm sp (sm + u * (sp - sm)) = u := by
  simp only [s20aff]
  rw [add_sub_cancel_left, mul_div_assoc, div_self (by linarith), mul_one]

theorem continuous_s20aff (sm sp : ℝ) : Continuous (s20aff sm sp) := by
  unfold s20aff
  fun_prop

theorem s20aff_injective {sm sp : ℝ} (hlt : sm < sp) : Function.Injective (s20aff sm sp) := by
  intro x y h
  simp only [s20aff] at h
  rw [div_left_inj' (by linarith)] at h
  linarith

theorem s20aff_mono {sm sp : ℝ} (hlt : sm < sp) : Monotone (s20aff sm sp) := by
  intro x y hxy
  simp only [s20aff]
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

variable {γ : ℝ → Y} {n : ℕ} {sm sp : ℕ → ℝ} {R : ℕ → ℝ → Y}

theorem s20Splice_in (hsep : ∀ i j, i < j → j < n → sp i ≤ sm j) {i : ℕ} (hi : i < n) {x : ℝ}
    (hx : x ∈ Ioo (sm i) (sp i)) : s20Splice γ n sm sp R x = R i (s20aff (sm i) (sp i) x) := by
  have h : ∃ j, j < n ∧ x ∈ Ioo (sm j) (sp j) := ⟨i, hi, hx⟩
  have huniq : ∀ j, j < n → x ∈ Ioo (sm j) (sp j) → j = i := by
    intro j hj hxj
    rcases lt_trichotomy j i with hji | rfl | hij
    · have := hsep j i hji hi
      linarith [hxj.2, hx.1]
    · rfl
    · have := hsep i j hij hj
      linarith [hx.2, hxj.1]
  unfold s20Splice
  rw [dif_pos h, huniq _ h.choose_spec.1 h.choose_spec.2]

theorem s20Splice_out {x : ℝ} (hx : ∀ i, i < n → x ∉ Ioo (sm i) (sp i)) :
    s20Splice γ n sm sp R x = γ x := by
  unfold s20Splice
  rw [dif_neg]
  rintro ⟨i, hi, hxi⟩
  exact hx i hi hxi

/-- Window endpoints lie in no open window. -/
theorem s20_endpoint_out (hord : ∀ i, i < n → sm i < sp i)
    (hsep : ∀ i j, i < j → j < n → sp i ≤ sm j) {i : ℕ} (hi : i < n) {x : ℝ}
    (hx : x = sm i ∨ x = sp i) : ∀ j, j < n → x ∉ Ioo (sm j) (sp j) := by
  intro j hj hxj
  rcases lt_trichotomy j i with hji | rfl | hij
  · have := hsep j i hji hi
    have := hord i hi
    rcases hx with rfl | rfl <;> linarith [hxj.2]
  · rcases hx with rfl | rfl
    · exact lt_irrefl _ hxj.1
    · exact lt_irrefl _ hxj.2
  · have := hsep i j hij hj
    have := hord i hi
    rcases hx with rfl | rfl <;> linarith [hxj.1]

theorem s20Splice_Icc (hord : ∀ i, i < n → sm i < sp i)
    (hsep : ∀ i j, i < j → j < n → sp i ≤ sm j)
    (hR0 : ∀ i, i < n → R i 0 = γ (sm i)) (hR1 : ∀ i, i < n → R i 1 = γ (sp i))
    {i : ℕ} (hi : i < n) {x : ℝ} (hx : x ∈ Icc (sm i) (sp i)) :
    s20Splice γ n sm sp R x = R i (s20aff (sm i) (sp i) x) := by
  rcases eq_or_lt_of_le hx.1 with h | h
  · subst h
    rw [s20Splice_out (s20_endpoint_out hord hsep hi (Or.inl rfl)), s20aff_left, hR0 i hi]
  rcases eq_or_lt_of_le hx.2 with h' | h'
  · subst h'
    rw [s20Splice_out (s20_endpoint_out hord hsep hi (Or.inr rfl)), s20aff_right (hord i hi),
      hR1 i hi]
  exact s20Splice_in hsep hi ⟨h, h'⟩

theorem s20Splice_continuousOn [TopologicalSpace Y] {L : ℝ} (hγ : ContinuousOn γ (Icc 0 L))
    (hR : ∀ i, i < n → ContinuousOn (R i) (Icc 0 1)) (hord : ∀ i, i < n → sm i < sp i)
    (hsep : ∀ i j, i < j → j < n → sp i ≤ sm j)
    (hR0 : ∀ i, i < n → R i 0 = γ (sm i)) (hR1 : ∀ i, i < n → R i 1 = γ (sp i)) :
    ContinuousOn (s20Splice γ n sm sp R) (Icc 0 L) := by
  set G : Set ℝ := Icc 0 L \ ⋃ i ∈ Finset.range n, Ioo (sm i) (sp i)
  set W : Set ℝ := ⋃ i ∈ Finset.range n, Icc (sm i) (sp i)
  have hG : IsClosed G := isClosed_Icc.sdiff (isOpen_biUnion fun i _ => isOpen_Ioo)
  have hW : IsClosed W := isClosed_biUnion_finset fun i _ => isClosed_Icc
  have hcG : ContinuousOn (s20Splice γ n sm sp R) G := by
    refine (hγ.mono sdiff_subset).congr fun x hx => ?_
    refine s20Splice_out fun i hi hxi => hx.2 ?_
    exact mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hi, hxi⟩
  have hcW : ContinuousOn (s20Splice γ n sm sp R) W := by
    refine s20_continuousOn_biUnion_closed _ (fun i => isClosed_Icc) n fun i hi => ?_
    refine ContinuousOn.congr ?_ fun x hx => s20Splice_Icc hord hsep hR0 hR1 hi hx
    exact (hR i hi).comp (continuous_s20aff _ _).continuousOn
      fun x hx => s20aff_mem_Icc (hord i hi) hx
  refine (hcG.union_of_isClosed hcW hG hW).mono fun x hx => ?_
  by_cases h : x ∈ ⋃ i ∈ Finset.range n, Ioo (sm i) (sp i)
  · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp h
    exact Or.inr (mem_iUnion₂.mpr ⟨i, hi, Ioo_subset_Icc_self hxi⟩)
  · exact Or.inl ⟨hx, h⟩

theorem s20Splice_injOn {L : ℝ} (hγi : InjOn γ (Icc 0 L))
    (hRi : ∀ i, i < n → InjOn (R i) (Icc 0 1)) (hord : ∀ i, i < n → sm i < sp i)
    (hsep : ∀ i j, i < j → j < n → sp i ≤ sm j)
    (hRoff : ∀ i, i < n → ∀ σ ∈ Ioo (0 : ℝ) 1, R i σ ∉ γ '' Icc 0 L)
    (hRdisj : ∀ i j, i < n → j < n → i ≠ j → ∀ σ ∈ Ioo (0 : ℝ) 1, ∀ σ' ∈ Ioo (0 : ℝ) 1,
      R i σ ≠ R j σ') :
    InjOn (s20Splice γ n sm sp R) (Icc 0 L) := by
  intro x hx y hy hxy
  by_cases hxw : ∃ i, i < n ∧ x ∈ Ioo (sm i) (sp i) <;>
    by_cases hyw : ∃ j, j < n ∧ y ∈ Ioo (sm j) (sp j)
  · obtain ⟨i, hi, hxi⟩ := hxw
    obtain ⟨j, hj, hyj⟩ := hyw
    rw [s20Splice_in hsep hi hxi, s20Splice_in hsep hj hyj] at hxy
    by_cases hij : i = j
    · subst hij
      exact s20aff_injective (hord i hi) (hRi i hi (Ioo_subset_Icc_self (s20aff_mem_Ioo hxi))
        (Ioo_subset_Icc_self (s20aff_mem_Ioo hyj)) hxy)
    · exact absurd hxy (hRdisj i j hi hj hij _ (s20aff_mem_Ioo hxi) _ (s20aff_mem_Ioo hyj))
  · obtain ⟨i, hi, hxi⟩ := hxw
    rw [s20Splice_in hsep hi hxi, s20Splice_out fun j hj hyj => hyw ⟨j, hj, hyj⟩] at hxy
    exact absurd ⟨y, hy, hxy.symm⟩ (hRoff i hi _ (s20aff_mem_Ioo hxi))
  · obtain ⟨j, hj, hyj⟩ := hyw
    rw [s20Splice_in hsep hj hyj, s20Splice_out fun i hi hxi => hxw ⟨i, hi, hxi⟩] at hxy
    exact absurd ⟨x, hx, hxy⟩ (hRoff j hj _ (s20aff_mem_Ioo hyj))
  · rw [s20Splice_out fun i hi hxi => hxw ⟨i, hi, hxi⟩,
      s20Splice_out fun j hj hyj => hyw ⟨j, hj, hyj⟩] at hxy
    exact hγi hx hy hxy

/-- Composition with `E.pt` commutes with splicing. -/
theorem s20Splice_pt {X : Type*} (E : ExtMetric X) (γ : ℝ → X) (n : ℕ) (sm sp : ℕ → ℝ)
    (R : ℕ → ℝ → X) :
    E.pt ∘ s20Splice γ n sm sp R = s20Splice (E.pt ∘ γ) n sm sp (fun i => E.pt ∘ R i) := by
  funext x
  simp only [Function.comp, s20Splice]
  split_ifs <;> rfl

end Splice

section SpliceLength
variable {X : Type*} (E : ExtMetric X) {γ : ℝ → X} {n : ℕ} {sm sp : ℕ → ℝ} {R : ℕ → ℝ → X}

/-- Length on a sub-window equals the length of the replacement arc. -/
theorem s20Splice_len_window (hord : ∀ i, i < n → sm i < sp i)
    (hsep : ∀ i j, i < j → j < n → sp i ≤ sm j)
    (hR0 : ∀ i, i < n → R i 0 = γ (sm i)) (hR1 : ∀ i, i < n → R i 1 = γ (sp i))
    {i : ℕ} (hi : i < n) {a b : ℝ} (ha : sm i ≤ a) (hab : a ≤ b) (hb : b ≤ sp i) :
    E.len (s20Splice γ n sm sp R) a b =
      E.len (R i) (s20aff (sm i) (sp i) a) (s20aff (sm i) (sp i) b) := by
  have hlt := hord i hi
  have heq : EqOn (E.pt ∘ s20Splice γ n sm sp R) ((E.pt ∘ R i) ∘ s20aff (sm i) (sp i))
      (Icc a b) := fun x hx => by
    simp only [Function.comp]
    rw [s20Splice_Icc hord hsep hR0 hR1 hi ⟨ha.trans hx.1, hx.2.trans hb⟩]
  change curveLength (E.pt ∘ s20Splice γ n sm sp R) a b =
    curveLength (E.pt ∘ R i) (s20aff (sm i) (sp i) a) (s20aff (sm i) (sp i) b)
  rw [curveLength_congr heq]
  exact curveLength_comp_of_continuousOn_monotoneOn _ hab
    (continuous_s20aff _ _).continuousOn ((s20aff_mono hlt).monotoneOn _)

/-- Length on a gap equals the old length. -/
theorem s20Splice_len_gap {a b : ℝ} (hgap : ∀ x ∈ Icc a b, ∀ i, i < n → x ∉ Ioo (sm i) (sp i)) :
    E.len (s20Splice γ n sm sp R) a b = E.len γ a b := by
  change curveLength (E.pt ∘ s20Splice γ n sm sp R) a b = curveLength (E.pt ∘ γ) a b
  exact curveLength_congr fun x hx => by
    simp only [Function.comp]
    rw [s20Splice_out (hgap x hx)]

end SpliceLength

end PositiveQMetric
