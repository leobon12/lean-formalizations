import AlmostSureLFPP.OrtCurve

/-!
# Step CUa, part 3: the choice of disjoint shells

`exists_light`: finitely many pairs `C i ⊆ D i` which are nested or disjoint, a set `A` of points each of which is in at least `N` of the `C i`, weights `w`: there is a subfamily with disjoint `D i` which covers `A` and has weight `≤ (total weight)/N`.
(Induction on `N`: take the maximal pairs away.)

`exists_nodes`: the shells of `StCUa` around the points of a bounded set: such a family, by a maximal separated set at every radius.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal

namespace AlmostSureLFPP.Cua
open Skel Ort
variable {d : ℕ}

theorem exists_light {α ι : Type*} [DecidableEq ι] (C D : ι → Set α) (rk : ι → ℝ) (w : ι → ℝ≥0∞) (hCD : ∀ i, C i ⊆ D i) (A : Set α) {N : ℕ} (hN : 1 ≤ N) :
    ∀ T : Finset ι, (∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (D i) (D j) ∨ (rk i < rk j ∧ D i ⊆ C j) ∨ (rk j < rk i ∧ D j ⊆ C i)) →
      (∀ x ∈ A, ∃ S ⊆ T, N ≤ S.card ∧ ∀ i ∈ S, x ∈ C i) →
      ∃ S ⊆ T, (∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (D i) (D j)) ∧ (∀ x ∈ A, ∃ i ∈ S, x ∈ C i) ∧ N * ∑ i ∈ S, w i ≤ ∑ i ∈ T, w i := by
  classical
  have top : ∀ T : Finset ι, (∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (D i) (D j) ∨ (rk i < rk j ∧ D i ⊆ C j) ∨ (rk j < rk i ∧ D j ⊆ C i)) →
      ∃ S₀ ⊆ T, (∀ i ∈ S₀, ∀ j ∈ S₀, i ≠ j → Disjoint (D i) (D j)) ∧ ∀ x, (∃ i ∈ T, x ∈ C i) → ∃ i ∈ S₀, x ∈ C i := by
    intro T hT
    refine ⟨T.filter fun i => ∀ j ∈ T, ¬ (rk i < rk j ∧ D i ⊆ C j), Finset.filter_subset _ _, fun i hi j hj hij => ?_, fun x ⟨i, hi, hx⟩ => ?_⟩
    · obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 hi
      obtain ⟨hj1, hj2⟩ := Finset.mem_filter.1 hj
      rcases hT i hi1 j hj1 hij with h | h | h
      · exact h
      · exact absurd h (hi2 j hj1)
      · exact absurd h (hj2 i hi1)
    · obtain ⟨m, hm, hmax⟩ := (T.filter fun i => x ∈ C i).exists_max_image rk ⟨i, Finset.mem_filter.2 ⟨hi, hx⟩⟩
      obtain ⟨hm1, hm2⟩ := Finset.mem_filter.1 hm
      exact ⟨m, Finset.mem_filter.2 ⟨hm1, fun j hj h => absurd (hmax j (Finset.mem_filter.2 ⟨hj, h.2 (hCD m hm2)⟩)) (not_le.2 h.1)⟩, hm2⟩
  induction N, hN using Nat.le_induction with
  | base =>
    intro T hT hA
    obtain ⟨S₀, h1, h2, h3⟩ := top T hT
    refine ⟨S₀, h1, h2, fun x hx => h3 x ?_, ?_⟩
    · obtain ⟨S, hS, hc, hi⟩ := hA x hx
      obtain ⟨i, his⟩ := Finset.card_pos.1 hc
      exact ⟨i, hS his, hi i his⟩
    · rw [Nat.cast_one, one_mul]; exact Finset.sum_le_sum_of_subset h1
  | succ N hN ih =>
    intro T hT hA
    obtain ⟨S₀, h1, h2, h3⟩ := top T hT
    obtain ⟨S₁, k1, k2, k3, k4⟩ := ih (T \ S₀) (fun i hi j hj => hT i (Finset.mem_sdiff.1 hi).1 j (Finset.mem_sdiff.1 hj).1) fun x hx => by
      obtain ⟨S, hS, hc, hi⟩ := hA x hx
      refine ⟨S \ S₀, Finset.sdiff_subset_sdiff hS le_rfl, ?_, fun i hi' => hi i (Finset.mem_sdiff.1 hi').1⟩
      have h5 : (S ∩ S₀).card ≤ 1 := Finset.card_le_one.2 fun i hi1 j hj1 => by
        by_contra hij
        obtain ⟨p1, p2⟩ := Finset.mem_inter.1 hi1
        obtain ⟨q1, q2⟩ := Finset.mem_inter.1 hj1
        exact disjoint_left.1 (h2 i p2 j q2 hij) (hCD i (hi i p1)) (hCD j (hi j q1))
      have h6 := Finset.card_sdiff_add_card_inter S S₀
      omega
    have hsum : ∑ i ∈ T \ S₀, w i + ∑ i ∈ S₀, w i = ∑ i ∈ T, w i := Finset.sum_sdiff h1
    have hx0 : ∀ x ∈ A, ∃ i ∈ S₀, x ∈ C i := fun x hx => by
      obtain ⟨S, hS, hc, hi⟩ := hA x hx
      obtain ⟨i, his⟩ := Finset.card_pos.1 ((Nat.succ_pos N).trans_le hc)
      exact h3 x ⟨i, hS his, hi i his⟩
    rcases le_total (∑ i ∈ S₀, w i) (∑ i ∈ S₁, w i) with h | h
    · refine ⟨S₀, h1, h2, hx0, ?_⟩
      rw [← hsum, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact add_le_add_left ((mul_le_mul_right h _).trans k4) _
    · refine ⟨S₁, k1.trans Finset.sdiff_subset, k2, k3, ?_⟩
      rw [← hsum, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact add_le_add k4 h

/-- a finite subset of `A`, separated by more than `ρ`, such that every point of `A` is within `ρ'` of it, `ρ < ρ'` -/
theorem exists_sep {A : Set (Space d)} {x₀ : Space d} {M : ℝ} (hA : A ⊆ cbox x₀ M) {ρ ρ' : ℝ} (hρ : 0 ≤ ρ) (h : ρ < ρ') :
    ∃ T : Finset (Space d), (T : Set (Space d)) ⊆ A ∧ (∀ x ∈ T, ∀ y ∈ T, x ≠ y → ρ < sup y x) ∧ ∀ x ∈ A, ∃ y ∈ T, sup y x ≤ ρ' := by
  classical
  have hb : TotallyBounded A := ((isCompact_cbox x₀ M).totallyBounded).subset hA
  obtain ⟨t, htA, htf, ht⟩ := Metric.finite_approx_of_totallyBounded hb (ρ' - ρ) (sub_pos.2 h)
  set t' := htf.toFinset
  obtain ⟨T, hT, hmax⟩ := (t'.powerset.filter fun T => ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ρ < sup y x).exists_max_image Finset.card ⟨∅, by simp⟩
  obtain ⟨hT1, hT2⟩ := Finset.mem_filter.1 hT
  have hTt : ∀ x ∈ T, x ∈ t := fun x hx => htf.mem_toFinset.1 (Finset.mem_powerset.1 hT1 hx)
  refine ⟨T, fun x hx => htA (hTt x hx), hT2, fun x hx => ?_⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht hx)
  have h1 : sup y x ≤ ρ' - ρ := by
    refine (pi_norm_le_iff_of_nonneg (sub_pos.2 h).le).2 fun i => ?_
    exact ((PiLp.norm_apply_le (x - y) i).trans (dist_eq_norm x y ▸ (Metric.mem_ball.1 hxy).le))
  have h2 : ∃ w ∈ T, sup w y ≤ ρ := by
    by_contra! hcon
    have hyT : y ∉ T := fun hyT => absurd (hcon y hyT) (not_lt.2 (((mem_cbox_iff hρ).1 (fun i => by simpa using hρ))))
    have := hmax (insert y T) (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.insert_subset (htf.mem_toFinset.2 hy) (Finset.mem_powerset.1 hT1)), fun u hu v hv huv => ?_⟩)
    · rw [Finset.card_insert_of_notMem hyT] at this; omega
    · rcases Finset.mem_insert.1 hu with hu' | hu' <;> rcases Finset.mem_insert.1 hv with hv' | hv'
      · exact absurd (hu'.trans hv'.symm) huv
      · rw [hu']; exact hcon v hv'
      · rw [hv', Ort.sup_comm]; exact hcon u hu'
      · exact hT2 u hu' v hv' huv
  obtain ⟨w, hw, h2⟩ := h2
  exact ⟨w, hw, by linarith [sup_triangle x y w]⟩

/-- **The shells**: `A` bounded, `A ⊆ X`; every point `x` of `A` has at least `N` radii `r ∈ R` (ratios `≥ 100`) with centres `z`, `|z-x| ≤ r/20`, with the property `Good z r` and no point of `X` in `{r/4 ≤ |y-z| ≤ 7r}`. Then finitely many of these shells have disjoint cubes `Q_{9r/4}(z)`, the cubes `Q_{3r/4}(z)` cover `A`,
and the weight of the shells is at most `1/N` of the total weight. -/
theorem exists_nodes {A X : Set (Space d)} (hAX : A ⊆ X) {x₀ : Space d} {M : ℝ} (hA : A ⊆ cbox x₀ M) {R : Finset ℝ} (hR : ∀ r ∈ R, 0 < r) (hR' : ∀ r ∈ R, ∀ r' ∈ R, r < r' → 100 * r ≤ r') {N : ℕ} (hN : 1 ≤ N)
    {Good : Space d → ℝ → Prop} (h : ∀ x ∈ A, ∃ S ⊆ R, N ≤ S.card ∧ ∀ r ∈ S, ∃ z ∈ cbox x (r / 20), Good z r ∧ ∀ y ∈ X, y ∈ cbox z (7 * r) → y ∈ obox z (r / 4))
    {W : ℝ≥0∞} (w : Space d × ℝ → ℝ≥0∞) (hw : ∀ T : Finset (Space d × ℝ), (∀ i ∈ T, 0 < i.2 ∧ ∃ x ∈ A, i.1 ∈ cbox x (i.2 / 20) ∧ i.2 ∈ R) → (∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (shl i.1 i.2) (shl j.1 j.2)) → ∑ i ∈ T, w i ≤ W) :
    ∃ S : Finset (Space d × ℝ), (∀ i ∈ S, i.2 ∈ R ∧ Good i.1 i.2 ∧ (∃ x ∈ A, i.1 ∈ cbox x (i.2 / 20)) ∧ ∀ y ∈ X, y ∈ cbox i.1 (7 * i.2) → y ∈ obox i.1 (i.2 / 4)) ∧
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (cbox i.1 (9 / 4 * i.2)) (cbox j.1 (9 / 4 * j.2))) ∧ (∀ x ∈ A, ∃ i ∈ S, x ∈ cbox i.1 (3 / 4 * i.2)) ∧ N * ∑ i ∈ S, w i ≤ W := by
  classical
  choose! S hS1 hS2 z hz1 hz2 hz3 using h
  -- representatives at every radius
  have hsep : ∀ r : ℝ, ∃ T : Finset (Space d), 0 < r → (T : Set (Space d)) ⊆ {x | x ∈ A ∧ r ∈ S x} ∧ (∀ x ∈ T, ∀ y ∈ T, x ≠ y → 6 * r < sup y x) ∧ ∀ x ∈ {x | x ∈ A ∧ r ∈ S x}, ∃ y ∈ T, sup y x ≤ 6.5 * r := fun r => by
    by_cases hr : 0 < r
    · obtain ⟨T, hT⟩ := exists_sep (A := {x | x ∈ A ∧ r ∈ S x}) (fun x hx => hA hx.1) (by positivity : 0 ≤ 6 * r) (by linarith : 6 * r < 6.5 * r)
      exact ⟨T, fun _ => hT⟩
    · exact ⟨∅, fun h => absurd h hr⟩
  choose T hT using hsep
  -- the nodes
  set 𝓥 : Finset (Space d × ℝ) := R.biUnion fun r => (T r).image fun x => (z x r, r) with h𝓥
  have hmem : ∀ i ∈ 𝓥, ∃ x, x ∈ T i.2 ∧ x ∈ A ∧ i.2 ∈ S x ∧ i.1 = z x i.2 ∧ i.2 ∈ R ∧ 0 < i.2 := fun i hi => by
    obtain ⟨r, hr, hi⟩ := Finset.mem_biUnion.1 hi
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hi
    have h1 := (hT r (hR r hr)).1 hx
    exact ⟨x, hx, h1.1, h1.2, rfl, hr, hR r hr⟩
  have key : ∀ i ∈ 𝓥, ∀ j ∈ 𝓥, i ≠ j → Disjoint (cbox i.1 (9 / 4 * i.2)) (cbox j.1 (9 / 4 * j.2)) ∨ (i.2 < j.2 ∧ cbox i.1 (9 / 4 * i.2) ⊆ cbox j.1 (3 / 4 * j.2)) ∨
      (j.2 < i.2 ∧ cbox j.1 (9 / 4 * j.2) ⊆ cbox i.1 (3 / 4 * i.2)) := by
    have lt : ∀ i ∈ 𝓥, ∀ j ∈ 𝓥, i.2 < j.2 → Disjoint (cbox i.1 (9 / 4 * i.2)) (cbox j.1 (9 / 4 * j.2)) ∨ cbox i.1 (9 / 4 * i.2) ⊆ cbox j.1 (3 / 4 * j.2) := fun i hi j hj hij => by
      obtain ⟨x, -, hx1, hx2, hx3, hx4, hx5⟩ := hmem i hi
      obtain ⟨y, -, hy1, hy2, hy3, hy4, hy5⟩ := hmem j hj
      have h1 := hR' _ hx4 _ hy4 hij
      have h2 : sup x i.1 ≤ i.2 / 20 := (mem_cbox_iff (by positivity)).1 (hx3 ▸ hz1 x hx1 _ hx2)
      by_cases h3 : x ∈ cbox j.1 (7 * j.2)
      · right
        have h4 : x ∈ obox j.1 (j.2 / 4) := by rw [hy3] at h3 ⊢; exact hz3 y hy1 _ hy2 x (hAX hx1) h3
        rw [Ort.mem_obox_iff (by positivity)] at h4
        intro u hu
        rw [mem_cbox_iff (by positivity)] at hu ⊢
        linarith [sup_triangle u i.1 j.1, sup_triangle i.1 x j.1]
      · left
        rw [mem_cbox_iff (by positivity), not_le] at h3
        refine disjoint_left.2 fun u hu hu' => ?_
        rw [mem_cbox_iff (by positivity)] at hu hu'
        linarith [sup_triangle x u j.1, sup_triangle x i.1 u, Ort.sup_comm i.1 u, Ort.sup_comm x i.1]
    intro i hi j hj hij
    rcases lt_trichotomy i.2 j.2 with h | h | h
    · rcases lt i hi j hj h with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl ⟨h, h'⟩)
    · left
      obtain ⟨x, hx0, hx1, hx2, hx3, hx4, hx5⟩ := hmem i hi
      obtain ⟨y, hy0, hy1, hy2, hy3, hy4, hy5⟩ := hmem j hj
      rw [h] at hx0
      have hxy : x ≠ y := fun e => hij (Prod.ext (by rw [hx3, hy3, e, h]) h)
      have h1 := (hT j.2 hy5).2.1 x hx0 y hy0 hxy
      have h2 : sup x i.1 ≤ i.2 / 20 := (mem_cbox_iff (by positivity)).1 (hx3 ▸ hz1 x hx1 _ hx2)
      have h3 : sup y j.1 ≤ j.2 / 20 := (mem_cbox_iff (by positivity)).1 (hy3 ▸ hz1 y hy1 _ hy2)
      refine disjoint_left.2 fun u hu hu' => ?_
      rw [mem_cbox_iff (by positivity)] at hu hu'
      linarith [sup_triangle x u y, sup_triangle x i.1 u, Ort.sup_comm i.1 u, Ort.sup_comm x i.1, sup_triangle u j.1 y]
    · rcases lt j hj i hi h with h' | h'
      · exact Or.inl h'.symm
      · exact Or.inr (Or.inr ⟨h, h'⟩)
  obtain ⟨S', k1, k2, k3, k4⟩ := exists_light (fun i : Space d × ℝ => {x | x ∈ cbox i.1 (3 / 4 * i.2) ∧ 0 < i.2}) (fun i => {x | x ∈ cbox i.1 (9 / 4 * i.2) ∧ 0 < i.2}) (fun i => i.2) w
    (fun i x hx => ⟨fun l => (hx.1 l).trans (by linarith [hx.2]), hx.2⟩) A hN 𝓥 (fun i hi j hj hij => by
      rcases key i hi j hj hij with h | h | h
      · exact Or.inl (h.mono (fun _ hx => hx.1) fun _ hx => hx.1)
      · exact Or.inr (Or.inl ⟨h.1, fun x hx => ⟨h.2 hx.1, hx.2.trans h.1⟩⟩)
      · exact Or.inr (Or.inr ⟨h.1, fun x hx => ⟨h.2 hx.1, hx.2.trans h.1⟩⟩)) fun x hx => by
      have hrep : ∀ r ∈ S x, ∃ y ∈ T r, sup y x ≤ 6.5 * r := fun r hr => (hT r (hR r (hS1 x hx hr))).2.2 x ⟨hx, hr⟩
      choose! y hy1 hy2 using hrep
      refine ⟨(S x).image fun r => (z (y r) r, r), fun i hi => ?_, ?_, fun i hi => ?_⟩
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hi
        exact Finset.mem_biUnion.2 ⟨r, hS1 x hx hr, Finset.mem_image.2 ⟨y r, hy1 r hr, rfl⟩⟩
      · rw [Finset.card_image_of_injective _ fun r r' h => congrArg Prod.snd h]; exact hS2 x hx
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hi
        have hr0 := hR r (hS1 x hx hr)
        obtain ⟨g1, g2⟩ := (hT r hr0).1 (hy1 r hr)
        have h2 : sup (y r) (z (y r) r) ≤ r / 20 := (mem_cbox_iff (by positivity)).1 (hz1 _ g1 _ g2)
        have h3 := hz3 _ g1 _ g2 x (hAX hx) ((mem_cbox_iff (by positivity)).2 (by linarith [hy2 r hr, sup_triangle x (y r) (z (y r) r), Ort.sup_comm (y r) (z (y r) r)]))
        exact ⟨fun l => (h3 l).le.trans (by linarith), hr0⟩
  refine ⟨S', fun i hi => ?_, fun i hi j hj hij => ?_, fun x hx => ?_, k4.trans (hw 𝓥 (fun i hi => ?_) fun i hi j hj hij => ?_)⟩
  · obtain ⟨x, -, hx1, hx2, hx3, hx4, hx5⟩ := hmem i (k1 hi)
    rw [hx3]; exact ⟨hx4, hz2 x hx1 _ hx2, ⟨x, hx1, hz1 x hx1 _ hx2⟩, hz3 x hx1 _ hx2⟩
  · obtain ⟨-, -, -, -, -, -, h5⟩ := hmem i (k1 hi)
    obtain ⟨-, -, -, -, -, -, h6⟩ := hmem j (k1 hj)
    exact disjoint_left.2 fun x hx hx' => disjoint_left.1 (k2 i hi j hj hij) ⟨hx, h5⟩ ⟨hx', h6⟩
  · obtain ⟨i, hi, h1⟩ := k3 x hx; exact ⟨i, hi, h1.1⟩
  · obtain ⟨x, -, hx1, hx2, hx3, hx4, hx5⟩ := hmem i hi
    exact ⟨hx5, x, hx1, hx3 ▸ hz1 x hx1 _ hx2, hx4⟩
  · obtain ⟨-, -, -, -, -, -, h5⟩ := hmem i hi
    obtain ⟨-, -, -, -, -, -, h6⟩ := hmem j hj
    have s1 : ∀ i : Space d × ℝ, 0 < i.2 → shl i.1 i.2 ⊆ cbox i.1 (9 / 4 * i.2) := fun i h x hx l => (hx.1 l).trans (by linarith)
    have s2 : ∀ i : Space d × ℝ, 0 < i.2 → Disjoint (cbox i.1 (3 / 4 * i.2)) (shl i.1 i.2) := fun i h => disjoint_left.2 fun x hx hx' => hx'.2 fun l => (hx l).trans_lt (by linarith)
    rcases key i hi j hj hij with h | h | h
    · exact h.mono (s1 i h5) (s1 j h6)
    · exact (s2 j h6).mono_left ((s1 i h5).trans h.2)
    · exact ((s2 i h5).mono_left ((s1 j h6).trans h.2)).symm

end AlmostSureLFPP.Cua
