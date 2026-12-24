import SupercriticalConformalCovariance.Root.AllXi

/-!
# From local to global for extended length metrics

No dimension, no field and no probability occurs in this file.

* `glue M x y`: the infimum over finite chains `x = z₀, z₁, …, z_{n+1} = y` of `∑ M_{i_k}(z_k, z_{k+1})`: the metric which is glued
  from local metrics `M_i` (value `∞` where `M_i` is not defined, `extOn`). It is the largest function with the triangle
  inequality below all the `M_i` (`glue_le`, `le_glue`).
* `le_of_cover`: the heart of the localisation. If `E` satisfies the triangle inequality and is at most the length of every piece of a
  path which stays in one member of an open cover, it is at most the length of the path. (The path has compact image.)
* `le_weylDistOn_of_cover`, `le_internalWith_of_cover`, `internalWith_eq_of_cover`: the same for the length metrics of
  `HigherDimLQGMetric` on an open set, with or without weight.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal
open HigherDimLQGMetric

namespace AllChargeCovariance.Plane

/-- The triangle inequality for a function with values in `[0, ∞]`. -/
def Tri {X : Type*} (E : X → X → ℝ≥0∞) : Prop := ∀ x y z, E x z ≤ E x y + E y z

section Glue
variable {X ι : Type*}

/-- The metric glued from local metrics: cheapest chain. Chains have at least one step. -/
def glue (M : ι → X → X → ℝ≥0∞) (x y : X) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (z : ℕ → X) (i : ℕ → ι) (_ : z 0 = x) (_ : z (n + 1) = y),
    ∑ k ∈ Finset.range (n + 1), M (i k) (z k) (z (k + 1))

theorem glue_le_sum (M : ι → X → X → ℝ≥0∞) (n : ℕ) (z : ℕ → X) (i : ℕ → ι) :
    glue M (z 0) (z (n + 1)) ≤ ∑ k ∈ Finset.range (n + 1), M (i k) (z k) (z (k + 1)) :=
  iInf_le_of_le n <| iInf_le_of_le z <| iInf_le_of_le i <| iInf_le_of_le rfl <| iInf_le_of_le rfl le_rfl

/-- The glued metric is below every local metric. -/
theorem glue_le (M : ι → X → X → ℝ≥0∞) (i : ι) (x y : X) : glue M x y ≤ M i x y := by
  have h := glue_le_sum M 0 (fun k => if k = 0 then x else y) (fun _ => i)
  simpa using h

theorem sum_ge_of_tri {E : X → X → ℝ≥0∞} (hE : Tri E) (z : ℕ → X) (n : ℕ) :
    E (z 0) (z (n + 1)) ≤ ∑ k ∈ Finset.range (n + 1), E (z k) (z (k + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact (hE _ (z (n + 1)) _).trans (add_le_add ih le_rfl)

/-- The glued metric is the largest function with the triangle inequality below all local metrics. -/
theorem le_glue {M : ι → X → X → ℝ≥0∞} {E : X → X → ℝ≥0∞} (hE : Tri E)
    (h : ∀ i x y, E x y ≤ M i x y) (x y : X) : E x y ≤ glue M x y := by
  refine le_iInf fun n => le_iInf fun z => le_iInf fun i => le_iInf fun h0 => le_iInf fun h1 => ?_
  rw [← h0, ← h1]
  exact (sum_ge_of_tri hE z n).trans (Finset.sum_le_sum fun k _ => h _ _ _)

/-- One more step at the end of a chain. -/
theorem glue_step (M : ι → X → X → ℝ≥0∞) (j : ι) (x y z : X) : glue M x z ≤ glue M x y + M j y z := by
  rw [← tsub_le_iff_right]
  refine le_iInf fun n => le_iInf fun u => le_iInf fun i => le_iInf fun h0 => le_iInf fun h1 => ?_
  rw [tsub_le_iff_right]
  have h := glue_le_sum M (n + 1) (fun k => if k ≤ n + 1 then u k else z) (fun k => if k ≤ n then i k else j)
  rw [Finset.sum_range_succ] at h
  simp only [Nat.zero_le, ite_true, h0, show ¬ (n + 1 + 1 ≤ n + 1) by omega, ite_false, le_refl, h1,
    show ¬ (n + 1 ≤ n) by omega] at h
  refine h.trans (add_le_add (le_of_eq (Finset.sum_congr rfl fun k hk => ?_)) le_rfl)
  have hk' : k ≤ n := by have := Finset.mem_range.1 hk; omega
  rw [ite_eq_left hk', ite_eq_left (by omega), ite_eq_left (by omega)]

theorem glue_tri (M : ι → X → X → ℝ≥0∞) : Tri (glue M) := by
  intro x y z
  rw [← tsub_le_iff_left]
  refine le_iInf fun n => le_iInf fun u => le_iInf fun i => le_iInf fun h0 => le_iInf fun h1 => ?_
  rw [tsub_le_iff_left, ← h1]
  have key : ∀ m, glue M x (u (m + 1)) ≤ glue M x y + ∑ k ∈ Finset.range (m + 1), M (i k) (u k) (u (k + 1)) := by
    intro m
    induction m with
    | zero => simpa [h0] using glue_step M (i 0) x y (u 1)
    | succ m ih =>
      rw [Finset.sum_range_succ, ← add_assoc]
      exact (glue_step M (i (m + 1)) x (u (m + 1)) _).trans (add_le_add ih le_rfl)
  exact key n

theorem glue_mono {M M' : ι → X → X → ℝ≥0∞} (h : ∀ i x y, M i x y ≤ M' i x y) (x y : X) :
    glue M x y ≤ glue M' x y :=
  le_glue (glue_tri M) (fun i x y => (glue_le M i x y).trans (h i x y)) x y

theorem glue_self {M : ι → X → X → ℝ≥0∞} {i : ι} {x : X} (h : M i x x = 0) : glue M x x = 0 :=
  le_antisymm ((glue_le M i x x).trans h.le) bot_le

theorem glue_comm {M : ι → X → X → ℝ≥0∞} (h : ∀ i x y, M i x y = M i y x) (x y : X) : glue M x y = glue M y x := by
  have key : ∀ x y, glue M y x ≤ glue M x y := fun x y =>
    le_glue (E := fun a b => glue M b a) (fun a b c => (glue_tri M c b a).trans (add_comm _ _).le)
      (fun i a b => (glue_le M i b a).trans (h i b a).le) x y
  exact le_antisymm (key y x) (key x y)

/-- A single local metric with the triangle inequality is its own glued metric. -/
theorem glue_const [Nonempty ι] {E : X → X → ℝ≥0∞} (hE : Tri E) (x y : X) : glue (fun _ : ι => E) x y = E x y :=
  le_antisymm (glue_le _ (Classical.arbitrary ι) x y) (le_glue hE (fun _ _ _ => le_rfl) x y)

/-- Gluing commutes with an injective change of coordinates which carries the local metrics to each other; outside the image the local
metrics are `∞`. -/
theorem glue_comp {Y : Type*} {M : ι → X → X → ℝ≥0∞} {N : ι → Y → Y → ℝ≥0∞} {S : Set X} (φ : X → Y) (ψ : Y → X)
    (hMN : ∀ i, ∀ x ∈ S, ∀ y ∈ S, N i (φ x) (φ y) = M i x y)
    (hM : ∀ i x y, M i x y ≠ ∞ → x ∈ S ∧ y ∈ S)
    (hN : ∀ i u v, N i u v ≠ ∞ → (u ∈ φ '' S ∧ v ∈ φ '' S)) (hψ : ∀ x ∈ S, ψ (φ x) = x)
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) : glue N (φ x) (φ y) = glue M x y := by
  apply le_antisymm
  · refine le_glue (E := fun a b => glue N (φ a) (φ b)) (fun a b c => glue_tri N _ _ _) (fun i a b => ?_) x y
    by_cases h : M i a b = ∞
    · rw [h]; exact le_top
    · obtain ⟨ha, hb⟩ := hM i a b h
      exact (glue_le N i _ _).trans (hMN i a ha b hb).le
  · have h := le_glue (M := N) (E := fun a b => glue M (ψ a) (ψ b)) (fun a b c => glue_tri M _ _ _) (fun i a b => ?_)
      (φ x) (φ y)
    · simpa only [hψ x hx, hψ y hy] using h
    · by_cases h : N i a b = ∞
      · rw [h]; exact le_top
      · obtain ⟨⟨a', ha', rfl⟩, ⟨b', hb', rfl⟩⟩ := hN i a b h
        simp only [hψ a' ha', hψ b' hb']
        exact (glue_le M i _ _).trans (hMN i a' ha' b' hb').ge

end Glue

/-! ### A metric on a subset, extended by `∞` -/

section ExtOn
variable {X : Type*}

open Classical in
/-- `m` on `W × W`, `∞` elsewhere. -/
def extOn {W : Set X} (m : W × W → ℝ≥0∞) (x y : X) : ℝ≥0∞ := if h : x ∈ W ∧ y ∈ W then m (⟨x, h.1⟩, ⟨y, h.2⟩) else ∞

theorem extOn_of_mem {W : Set X} (m : W × W → ℝ≥0∞) {x y : X} (hx : x ∈ W) (hy : y ∈ W) :
    extOn m x y = m (⟨x, hx⟩, ⟨y, hy⟩) := dite_eq_left ⟨hx, hy⟩

theorem extOn_ne_top {W : Set X} {m : W × W → ℝ≥0∞} {x y : X} (h : extOn m x y ≠ ∞) : x ∈ W ∧ y ∈ W := by
  by_contra hc
  exact h (dite_eq_right hc)

theorem le_extOn {W : Set X} {m : W × W → ℝ≥0∞} {E : X → X → ℝ≥0∞} (h : ∀ p : W × W, E p.1 p.2 ≤ m p) (x y : X) :
    E x y ≤ extOn m x y := by
  unfold extOn
  split_ifs with hc
  · exact h (⟨x, hc.1⟩, ⟨y, hc.2⟩)
  · exact le_top

end ExtOn

/-! ### Paths -/

/-- **Localisation along a path.** `P` is a path on `[a, b]` in a space covered (along the path) by open sets `T i`; `ℓ s t` is a
superadditive length of the pieces of `P`; `E` has the triangle inequality and is at most `ℓ` on every piece which stays in one `T i`.
Then `E (P a) (P b) ≤ ℓ a b`. -/
theorem le_of_cover {X ι : Type*} [TopologicalSpace X] {T : ι → Set X} (hT : ∀ i, IsOpen (T i)) {E : X → X → ℝ≥0∞} (hE : Tri E)
    {P : ℝ → X} {a b : ℝ} (hab : a ≤ b) (hP : ContinuousOn P (Icc a b)) (hcov : ∀ t ∈ Icc a b, ∃ i, P t ∈ T i)
    {ℓ : ℝ → ℝ → ℝ≥0∞} (hadd : ∀ s t u, a ≤ s → s ≤ t → t ≤ u → u ≤ b → ℓ s t + ℓ t u ≤ ℓ s u)
    (hle : ∀ i s t, a ≤ s → s ≤ t → t ≤ b → (∀ r ∈ Icc s t, P r ∈ T i) → E (P s) (P t) ≤ ℓ s t) :
    E (P a) (P b) ≤ ℓ a b := by
  obtain ⟨t, ht0, htm, ⟨m, hm⟩, hti⟩ := exists_monotone_Icc_subset_open_cover_Icc hab
    (c := fun i => {s : Icc a b | P s ∈ T i})
    (fun i => (hT i).preimage (continuousOn_iff_continuous_domRestrict.1 hP))
    (fun s _ => mem_iUnion.2 (hcov s s.2))
  have hpiece : ∀ n, E (P (t n)) (P (t (n + 1))) ≤ ℓ (t n) (t (n + 1)) := by
    intro n
    obtain ⟨i, hi⟩ := hti n
    refine hle i _ _ (t n).2.1 (htm n.le_succ) (t (n + 1)).2.2 fun r hr => ?_
    exact hi (show (⟨r, (t n).2.1.trans hr.1, hr.2.trans (t (n + 1)).2.2⟩ : Icc a b) ∈ Icc (t n) (t (n + 1)) from ⟨hr.1, hr.2⟩)
  have key : ∀ n, E (P (t 0)) (P (t (n + 1))) ≤ ℓ (t 0) (t (n + 1)) := by
    intro n
    induction n with
    | zero => exact hpiece 0
    | succ n ih =>
      exact (hE _ (P (t (n + 1))) _).trans ((add_le_add ih (hpiece (n + 1))).trans
        (hadd _ _ _ (t 0).2.1 (htm (Nat.zero_le _)) (htm (n + 1).le_succ) (t _).2.2))
  have h := key m
  rw [ht0, hm (m + 1) m.le_succ] at h
  exact h

/-- **Localisation for a weighted length metric** `(w · d)_S` on an open cover: a function with the triangle inequality which is below
`(w · d)_{S ∩ T i}` on every `S ∩ T i` is below `(w · d)_S`. -/
theorem le_weylDistOn_of_cover {X ι : Type*} [PseudoEMetricSpace X] {S : Set X} {w : X → ℝ} {T : ι → Set X}
    (hT : ∀ i, IsOpen (T i)) (hcov : S ⊆ ⋃ i, T i) {E : X → X → ℝ≥0∞} (hE : Tri E)
    (h : ∀ i, ∀ x ∈ S ∩ T i, ∀ y ∈ S ∩ T i, E x y ≤ weylDistOn w (S ∩ T i) x y) (x y : X) :
    E x y ≤ weylDistOn w S x y := by
  refine le_weylDistOn fun P hc h0 h1 hS => ?_
  rw [← h0, ← h1]
  refine le_of_cover hT hE zero_le_one hc (fun t ht => mem_iUnion.1 (hcov (hS ht))) (ℓ := weightedLength w P)
    (fun s t u _ hst htu _ => (weightedLength_add hst htu).le) fun i s t hs hst ht hi => ?_
  have hsub : Icc s t ⊆ Icc 0 1 := Icc_subset_Icc hs ht
  have hm : MapsTo P (Icc s t) (S ∩ T i) := fun r hr => ⟨hS (hsub hr), hi r hr⟩
  exact (h i _ (hm (left_mem_Icc.2 hst)) _ (hm (right_mem_Icc.2 hst))).trans
    (weylDistOn_le_of_curve hst (hc.mono hsub) hm)

end AllChargeCovariance.Plane
