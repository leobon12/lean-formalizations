import ThickPoints.DeDefs

/-!
# Two arcs with common ends give a simple closed curve; an arc and a path give one
-/

open Set Topology
open scoped unitInterval

namespace ThickPoints.De

/-- **Two arcs with the same ends and nothing else in common** are run through one after the other by an injective map of the circle. -/
theorem exists_circle_of_two_arcs {X : Type*} [TopologicalSpace X] (A B : C(I, X)) (hA : Function.Injective A) (hB : Function.Injective B)
    (h0 : A 0 = B 0) (h1 : A 1 = B 1) (hAB : ∀ s t, A s = B t → t = 0 ∨ t = 1) :
    ∃ γ : C(Circle, X), Function.Injective γ ∧ range γ ⊆ range A ∪ range B := by
  let f : ℝ → X := fun t => if t ≤ 1 / 2 then A (projIcc 0 1 zero_le_one (2 * t)) else B (projIcc 0 1 zero_le_one (2 - 2 * t))
  have hc : Continuous f := by
    refine Continuous.if_le ?_ ?_ continuous_id continuous_const ?_
    · exact A.continuous.comp (continuous_projIcc.comp (by fun_prop))
    · exact B.continuous.comp (continuous_projIcc.comp (by fun_prop))
    · rintro t rfl
      have e1 : projIcc (0 : ℝ) 1 zero_le_one (2 * (1 / 2)) = 1 := projIcc_of_right_le _ (by norm_num)
      have e2 : projIcc (0 : ℝ) 1 zero_le_one (2 - 2 * (1 / 2)) = 1 := projIcc_of_right_le _ (by norm_num)
      simp only [e1, e2, h1]
  have f0 : f 0 = f 1 := by
    have e1 : projIcc (0 : ℝ) 1 zero_le_one (2 * 0) = 0 := projIcc_of_le_left _ (by norm_num)
    have e2 : projIcc (0 : ℝ) 1 zero_le_one (2 - 2 * 1) = 0 := projIcc_of_le_left _ (by norm_num)
    have n : ¬ (1 : ℝ) ≤ 1 / 2 := by norm_num
    have p : (0 : ℝ) ≤ 1 / 2 := by norm_num
    simp only [f, ite_eq_right n, ite_eq_left p, e1, e2, h0]
  have mixed : ∀ s ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1, s ≤ 1 / 2 → ¬ t ≤ 1 / 2 → f s ≠ f t := by
    intro s hs t ht h h' e
    simp only [f, ite_eq_left h, ite_eq_right h'] at e
    push Not at h'
    have ht2 := ht.2
    rw [projIcc_of_mem _ (show 2 - 2 * t ∈ Icc (0 : ℝ) 1 from ⟨by linarith, by linarith⟩)] at e
    rcases hAB _ _ e with e | e
    · have := congrArg Subtype.val e; simp at this; linarith
    · have := congrArg Subtype.val e; simp at this; linarith
  have hi : InjOn f (Ico 0 1) := by
    intro s hs t ht e
    by_cases h : s ≤ 1 / 2 <;> by_cases h' : t ≤ 1 / 2
    · simp only [f, ite_eq_left h, ite_eq_left h'] at e
      have hs1 := hs.1; have ht1 := ht.1
      rw [projIcc_of_mem _ (show 2 * s ∈ Icc (0 : ℝ) 1 from ⟨by linarith, by linarith⟩),
        projIcc_of_mem _ (show 2 * t ∈ Icc (0 : ℝ) 1 from ⟨by linarith, by linarith⟩)] at e
      have := congrArg Subtype.val (hA e); simp at this; linarith
    · exact (mixed s hs t ht h h' e).elim
    · exact (mixed t ht s hs h' h e.symm).elim
    · simp only [f, ite_eq_right h, ite_eq_right h'] at e
      push Not at h h'
      have hs1 := hs.2; have ht1 := ht.2
      rw [projIcc_of_mem _ (show 2 - 2 * s ∈ Icc (0 : ℝ) 1 from ⟨by linarith, by linarith⟩),
        projIcc_of_mem _ (show 2 - 2 * t ∈ Icc (0 : ℝ) 1 from ⟨by linarith, by linarith⟩)] at e
      have := congrArg Subtype.val (hB e); simp at this; linarith
  have hr : ∀ t, f t ∈ range A ∪ range B := by
    intro t
    simp only [f]
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have hg : Continuous (AddCircle.liftIco (1 : ℝ) 0 f) := AddCircle.liftIco_zero_continuous f0 hc.continuousOn
  have hgi : Function.Injective (AddCircle.liftIco (1 : ℝ) 0 f) := by
    intro a b e
    obtain ⟨x, hx, rfl⟩ := AddCircle.eq_coe_Ico a
    obtain ⟨y, hy, rfl⟩ := AddCircle.eq_coe_Ico b
    rw [AddCircle.liftIco_zero_coe_apply hx, AddCircle.liftIco_zero_coe_apply hy] at e
    rw [hi hx hy e]
  let H := (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm
  refine ⟨⟨_, hg.comp H.continuous⟩, hgi.comp H.injective, ?_⟩
  rintro _ ⟨z, rfl⟩
  obtain ⟨x, hx, e⟩ := AddCircle.eq_coe_Ico (H z)
  change AddCircle.liftIco (1 : ℝ) 0 f (H z) ∈ _
  rw [← e, AddCircle.liftIco_zero_coe_apply hx]
  exact hr x

/-- The affine map of the unit interval from `a` to `b` (in either order). -/
def seg (a b : I) : C(I, I) where
  toFun t := ⟨(1 - t.1) * a.1 + t.1 * b.1, by
    have := a.2; have := b.2; have := t.2
    exact (convex_Icc (0 : ℝ) 1) a.2 b.2 (sub_nonneg.2 t.2.2) t.2.1 (by ring)⟩
  continuous_toFun := by fun_prop

@[simp] theorem seg_zero (a b : I) : seg a b 0 = a := by ext; simp [seg]
@[simp] theorem seg_one (a b : I) : seg a b 1 = b := by ext; simp [seg]

theorem seg_injective {a b : I} (h : a ≠ b) : Function.Injective (seg a b) := by
  intro s t e
  have e := congrArg Subtype.val e
  simp only [seg, ContinuousMap.coe_mk] at e
  have : (s.1 - t.1) * (b.1 - a.1) = 0 := by linarith
  rcases mul_eq_zero.1 this with h' | h'
  · exact Subtype.ext (by linarith)
  · exact (h (Subtype.ext (by linarith))).elim

theorem seg_mem {a b : I} (h : a ≤ b) (t : I) : seg a b t ∈ Icc a b := by
  have h : a.1 ≤ b.1 := h
  have h0 := t.2.1; have h1 := t.2.2
  constructor <;> change (_ : ℝ) ≤ _ <;> simp only [seg, ContinuousMap.coe_mk] <;> nlinarith

/-- **An arc `A` and a path `P` between two of its points**, whose other meetings with `A` lie in two disjoint closed sets `L ∋ P 0`, `R ∋ P 1`:
their union contains a simple closed curve. -/
theorem exists_circle_of_arc_path (h3 : StD3) {X : Type} [MetricSpace X] (A P : C(I, X)) (hA : Function.Injective A) {L R : Set X}
    (hL : IsClosed L) (hR : IsClosed R) (hLR : Disjoint L R) (h0 : P 0 ∈ range A ∩ L) (h1 : P 1 ∈ range A ∩ R)
    (hP : ∀ t, P t ∈ range A → P t ∈ L ∪ R) :
    ∃ γ : C(Circle, X), Function.Injective γ ∧ range γ ⊆ range A ∪ range P := by
  have hAc : IsClosed (range A) := (isCompact_range A.continuous).isClosed
  -- the last time in `A ∩ L`
  obtain ⟨s, ⟨hsA, hsL⟩, hs⟩ := (((hAc.inter hL).preimage P.continuous).isCompact).exists_isGreatest ⟨0, h0⟩
  -- the first time after it in `A ∩ R`
  obtain ⟨u, ⟨⟨huA, huR⟩, hsu⟩, hu⟩ := (((hAc.inter hR).preimage P.continuous).inter (isClosed_Ici (a := s))).isCompact.exists_isLeast
    ⟨1, h1, unitInterval.le_one'⟩
  have hne : P s ≠ P u := fun e => disjoint_left.1 hLR hsL (e ▸ huR)
  have hbetween : ∀ t ∈ Icc s u, P t ∈ range A → t = s ∨ t = u := by
    intro t ht hA'
    rcases hP t hA' with h | h
    · exact Or.inl (le_antisymm (hs ⟨hA', h⟩) ht.1)
    · exact Or.inr (le_antisymm ht.2 (hu ⟨⟨hA', h⟩, ht.1⟩))
  obtain ⟨B, hB, hB0, hB1, hBr⟩ := h3 X (P.comp (seg s u)) (by simpa using hne)
  simp only [ContinuousMap.comp_apply, seg_zero, seg_one] at hB0 hB1
  obtain ⟨a, ha⟩ := hsA
  obtain ⟨b, hb⟩ := huA
  have hab : a ≠ b := by rintro rfl; exact hne (ha.symm.trans hb)
  obtain ⟨γ, hγ, hr⟩ := exists_circle_of_two_arcs (A.comp (seg a b)) B (hA.comp (seg_injective hab)) hB
    (by simp [ha, hB0]) (by simp [hb, hB1]) (by
      intro x y e
      obtain ⟨t, ht⟩ := hBr ⟨y, rfl⟩
      simp only [ContinuousMap.comp_apply] at e ht
      rcases hbetween _ (seg_mem hsu t) ⟨_, e.trans ht.symm⟩ with h | h
      · left; apply hB; rw [hB0, ← ht, h]
      · right; apply hB; rw [hB1, ← ht, h])
  refine ⟨γ, hγ, hr.trans (union_subset_union ?_ (hBr.trans ?_))⟩ <;> rintro _ ⟨t, rfl⟩ <;> exact ⟨_, rfl⟩

end ThickPoints.De
