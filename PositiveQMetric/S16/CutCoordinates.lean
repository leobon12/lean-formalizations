import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic

/-!
# Compatible successive cut coordinates (SV-16.8)

Proposition 13.19, source lines 3626–3636: monotone coordinates on two
successive degree-two cuts are extended using one common ambient tree
retraction. The construction below glues the actual inverse arc parameter
to the two compact attachment components, then applies two successive
clamped ramps. It uses literal embedded-arc incidence data, never a
universal path-routing or access certificate.
-/

open Set Topology
open scoped Topology

noncomputable section

namespace PositiveQMetric

/-- SV-16.8: the inverse parameter of an embedded degree-two tree arc extends
continuously by zero and one on its two disjoint compact attachment components.
The hypotheses state the exact closed-cover and endpoint incidence data. -/
theorem s16_exists_branch_position {X : Type*} [TopologicalSpace X] [T2Space X]
    {K A B : Set X} (S : C(Icc (0 : ℝ) 1, X)) (hSi : Function.Injective S)
    (hA : IsCompact A) (hB : IsCompact B) (hAB : Disjoint A B)
    (hK : K = A ∪ range S ∪ B)
    (hSA : ∀ t, S t ∈ A ↔ t = ⟨0, by norm_num⟩)
    (hSB : ∀ t, S t ∈ B ↔ t = ⟨1, by norm_num⟩) :
    ∃ c : C(K, ℝ), (∀ x, c x ∈ Icc 0 1) ∧
      (∀ x : K, (x : X) ∈ A → c x = 0) ∧
      (∀ x : K, (x : X) ∈ B → c x = 1) ∧
      (∀ t (ht : S t ∈ K), c ⟨S t, ht⟩ = (t : ℝ)) := by
  classical
  have hEmb : IsClosedEmbedding S := S.continuous.isClosedEmbedding hSi
  let e : Icc (0 : ℝ) 1 ≃ₜ range S := hEmb.isEmbedding.toHomeomorph
  let u : X → ℝ := fun x => if hx : x ∈ range S then (e.symm ⟨x, hx⟩ : ℝ) else 0
  let p : X → ℝ := fun x => if x ∈ A then 0 else if x ∈ B then 1 else u x
  have hpA (x : X) (hx : x ∈ A) : p x = 0 := by simp [p, hx]
  have hpB (x : X) (hx : x ∈ B) : p x = 1 := by
    have hxA : x ∉ A := fun ha => Set.disjoint_left.mp hAB ha hx
    simp [p, hxA, hx]
  have hpS (t : Icc (0 : ℝ) 1) : p (S t) = (t : ℝ) := by
    by_cases htA : S t ∈ A
    · rw [hpA _ htA, (hSA t).mp htA]
    · by_cases htB : S t ∈ B
      · rw [hpB _ htB, (hSB t).mp htB]
      · have hst : S t ∈ range S := mem_range_self t
        dsimp [p]
        rw [ite_eq_right htA, ite_eq_right htB]
        change (if hx : S t ∈ range S then (e.symm ⟨S t, hx⟩ : ℝ) else 0) = _
        rw [dite_eq_left hst]
        change (e.symm (e t) : ℝ) = (t : ℝ)
        rw [e.symm_apply_apply]
  have hpAc : ContinuousOn p A := continuousOn_const.congr fun x hx => hpA x hx
  have hpBc : ContinuousOn p B := continuousOn_const.congr fun x hx => hpB x hx
  have hpSc : ContinuousOn p (range S) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hc : Continuous (fun z : range S => (e.symm z : ℝ)) :=
      continuous_subtype_val.comp e.symm.continuous
    apply hc.congr
    rintro ⟨x, ⟨t, rfl⟩⟩
    change (e.symm (e t) : ℝ) = p (S t)
    rw [e.symm_apply_apply, hpS]
  have hpKc : ContinuousOn p K := by
    rw [hK]
    exact (hpAc.union_of_isClosed hpSc hA.isClosed hEmb.isClosed_range).union_of_isClosed
      hpBc (hA.isClosed.union hEmb.isClosed_range) hB.isClosed
  let c : C(K, ℝ) := ⟨fun x => p x, hpKc.domRestrict⟩
  refine ⟨c, ?_, ?_, ?_, ?_⟩
  · intro x
    have hx : (x : X) ∈ A ∪ range S ∪ B := hK ▸ x.property
    rcases hx with (hxA | ⟨t, ht⟩) | hxB
    · change p x ∈ Icc 0 1
      rw [hpA _ hxA]
      norm_num
    · change p x ∈ Icc 0 1
      rw [← ht, hpS]
      exact t.property
    · change p x ∈ Icc 0 1
      rw [hpB _ hxB]
      norm_num
  · intro x hx
    exact hpA x hx
  · intro x hx
    exact hpB x hx
  · intro t ht
    exact hpS t


/-- The literal continuous monotone transition from `-1` to `1` on `[a,b]`.
This is applied to the branch parameter for the successive cuts of SV-16.8. -/
def s16_cutRamp (a b x : ℝ) : ℝ :=
  -1 + 2 * max 0 (min 1 ((x - a) / (b - a)))

theorem s16_cutRamp_continuous (a b : ℝ) : Continuous (s16_cutRamp a b) := by
  unfold s16_cutRamp
  fun_prop

theorem s16_cutRamp_bounds (a b x : ℝ) : s16_cutRamp a b x ∈ Icc (-1) 1 := by
  have h0 : 0 ≤ max 0 (min 1 ((x - a) / (b - a))) := le_max_left _ _
  have h1 : max 0 (min 1 ((x - a) / (b - a))) ≤ 1 :=
    max_le (by norm_num) (min_le_left _ _)
  unfold s16_cutRamp
  constructor <;> linarith

theorem s16_cutRamp_monotone {a b : ℝ} (hab : a < b) : Monotone (s16_cutRamp a b) := by
  intro x y hxy
  have hd : (x - a) / (b - a) ≤ (y - a) / (b - a) :=
    div_le_div_of_nonneg_right (sub_le_sub_right hxy a) (sub_pos.mpr hab).le
  have hm := max_le_max_left (0 : ℝ) (min_le_min_left (1 : ℝ) hd)
  unfold s16_cutRamp
  linarith

theorem s16_cutRamp_eq_neg_one {a b x : ℝ} (hab : a < b) (hx : x ≤ a) :
    s16_cutRamp a b x = -1 := by
  have hd : (x - a) / (b - a) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_pos.mpr hab).le
  have hm : min 1 ((x - a) / (b - a)) ≤ 0 := (min_le_right _ _).trans hd
  simp [s16_cutRamp, max_eq_left hm]

theorem s16_cutRamp_eq_one {a b x : ℝ} (hab : a < b) (hx : b ≤ x) :
    s16_cutRamp a b x = 1 := by
  have hd : 1 ≤ (x - a) / (b - a) :=
    (le_div_iff₀ (sub_pos.mpr hab)).mpr (by linarith)
  norm_num [s16_cutRamp, min_eq_left hd]

/-- Disjoint successive transition intervals give the two global compatibility
implications, before any ambient extension is performed. -/
theorem s16_cutRamp_successive_compatible {au bu av bv x : ℝ}
    (hu : au < bu) (hgap : bu < av) (hv : av < bv) :
    (s16_cutRamp au bu x < 1 → s16_cutRamp av bv x = -1) ∧
      (-1 < s16_cutRamp av bv x → s16_cutRamp au bu x = 1) := by
  constructor
  · intro h
    have hx : x < bu := by
      by_contra hn
      rw [s16_cutRamp_eq_one hu (le_of_not_gt hn)] at h
      exact lt_irrefl _ h
    exact s16_cutRamp_eq_neg_one hv (hx.trans hgap).le
  · intro h
    have hx : av < x := by
      by_contra hn
      rw [s16_cutRamp_eq_neg_one hv (le_of_not_gt hn)] at h
      exact lt_irrefl _ h
    exact s16_cutRamp_eq_one hu (hgap.trans hx).le

/-- SV-16.8: construct the two actual cut coordinates from the degree-two
arc and attachment components and extend both by one common ambient
retraction. Their global compatibility is retained, as are their literal
arc parameters and their constant values on the two attachment components. -/
theorem s16_exists_compatible_ambient_cuts {X : Type*} [TopologicalSpace X] [T2Space X]
    {K A B : Set X} (S : C(Icc (0 : ℝ) 1, X)) (hSi : Function.Injective S)
    (hA : IsCompact A) (hB : IsCompact B) (hAB : Disjoint A B)
    (hK : K = A ∪ range S ∪ B)
    (hSA : ∀ t, S t ∈ A ↔ t = ⟨0, by norm_num⟩)
    (hSB : ∀ t, S t ∈ B ↔ t = ⟨1, by norm_num⟩)
    (r : C(X, K)) (hr : ∀ t : K, r (t : X) = t)
    {au bu av bv : ℝ} (hau : 0 < au) (hu : au < bu)
    (hgap : bu < av) (hv : av < bv) (hbv : bv < 1) :
    ∃ (c : C(K, ℝ)) (Φu Φv : C(X, ℝ)),
      (∀ t, c t ∈ Icc 0 1) ∧
      (∀ x, Φu x = s16_cutRamp au bu (c (r x)) ∧
        Φv x = s16_cutRamp av bv (c (r x))) ∧
      (∀ x, Φu x ∈ Icc (-1) 1 ∧ Φv x ∈ Icc (-1) 1) ∧
      (∀ x, (Φu x < 1 → Φv x = -1) ∧ (-1 < Φv x → Φu x = 1)) ∧
      (∀ x ∈ A, Φu x = -1 ∧ Φv x = -1) ∧
      (∀ x ∈ B, Φu x = 1 ∧ Φv x = 1) ∧
      (∀ t, Φu (S t) = s16_cutRamp au bu (t : ℝ) ∧
        Φv (S t) = s16_cutRamp av bv (t : ℝ)) ∧
      (∀ x : K, (x : X) ∈ A → c x = 0) ∧ (∀ x : K, (x : X) ∈ B → c x = 1) := by
  obtain ⟨c, hc, hcA, hcB, hcS⟩ := s16_exists_branch_position S hSi hA hB hAB hK hSA hSB
  let Φu : C(X, ℝ) := ⟨fun x => s16_cutRamp au bu (c (r x)),
    (s16_cutRamp_continuous au bu).comp (c.continuous.comp r.continuous)⟩
  let Φv : C(X, ℝ) := ⟨fun x => s16_cutRamp av bv (c (r x)),
    (s16_cutRamp_continuous av bv).comp (c.continuous.comp r.continuous)⟩
  refine ⟨c, Φu, Φv, hc, (fun _ => ⟨rfl, rfl⟩), ?_, ?_, ?_, ?_, ?_, hcA, hcB⟩
  · intro x
    exact ⟨s16_cutRamp_bounds _ _ _, s16_cutRamp_bounds _ _ _⟩
  · intro x
    exact s16_cutRamp_successive_compatible hu hgap hv
  · intro x hx
    have hxK : x ∈ K := by rw [hK]; exact Or.inl (Or.inl hx)
    have hcx : c (r x) = 0 := by
      rw [show r x = ⟨x, hxK⟩ from hr ⟨x, hxK⟩]
      exact hcA ⟨x, hxK⟩ hx
    change s16_cutRamp au bu (c (r x)) = -1 ∧ s16_cutRamp av bv (c (r x)) = -1
    rw [hcx]
    exact ⟨s16_cutRamp_eq_neg_one hu hau.le,
      s16_cutRamp_eq_neg_one hv (hau.trans (hu.trans hgap)).le⟩
  · intro x hx
    have hxK : x ∈ K := by rw [hK]; exact Or.inr hx
    have hcx : c (r x) = 1 := by
      rw [show r x = ⟨x, hxK⟩ from hr ⟨x, hxK⟩]
      exact hcB ⟨x, hxK⟩ hx
    change s16_cutRamp au bu (c (r x)) = 1 ∧ s16_cutRamp av bv (c (r x)) = 1
    rw [hcx]
    exact ⟨s16_cutRamp_eq_one hu (hgap.trans (hv.trans hbv)).le,
      s16_cutRamp_eq_one hv hbv.le⟩
  · intro t
    have htK : S t ∈ K := by rw [hK]; exact Or.inl (Or.inr (mem_range_self t))
    have hct : c (r (S t)) = (t : ℝ) := by
      rw [show r (S t) = ⟨S t, htK⟩ from hr ⟨S t, htK⟩]
      exact hcS t htK
    change s16_cutRamp au bu (c (r (S t))) = _ ∧ s16_cutRamp av bv (c (r (S t))) = _
    rw [hct]
    exact ⟨rfl, rfl⟩

end PositiveQMetric
