import MinkowskiContent.Scale.Cubes
import LQGMetric.Metric.InternalOps

/-!
# Path surgery for internal covering numbers (blueprint B §5.1–5.2; packet MB-3)

Source: [MC] §9 (Lemma 9.1 and the deterministic estimates (9.2)–(9.5)); blueprint `blueprint/B.md` §5.1 (proofs of
(a), (c)) and §5.2 (child nets).

Generic, deterministic tools (no length hypothesis: only the curve form of internal metrics is used):

* exit times of curves: `exists_last_exit` (last exit from an open set), `exists_last_exit_closed`,
  `exists_first_exit` (first exit from the interior of a closed set), `exists_hit_frontier` (a curve from outside the
  interior of a closed set to a point of it meets its frontier);
* `exists_curve_of_internal_lt`: near-optimal curves;
* the three surgeries behind Lemma 9.1: `exists_frontier_of_exit` (the curve of (a) crosses `F₂ \ F₁`),
  `exists_frontier_or_inside` and `internal_le_add_diamIn` (the two cases of (c));
* `encard` of pairwise disjoint pieces (`sum_encard_le_of_disjoint`).

All statements are for closed sets `F₁ ⊆ int F₂`, `F₂ ⊆ V` (for cubes: `F₁ = 2C`, `F₂ = (5/2)C`, `V = 3C`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter Topology
open scoped ENNReal

namespace MinkowskiContent.Toll

open HigherDimLQGMetric (ContMetric diamIn setDistIn)
open HigherDimLFPP (Rd)

/-! ## Exit times -/

section Exit

variable {X : Type*} [TopologicalSpace X]

/-- **Last exit** from an open set on `[a, b]`: if `P b ∈ G` and `P a ∉ G`, the last time `τ` outside `G` satisfies
`P τ ∈ closure G` and `P (τ, b] ⊆ G`. -/
theorem exists_last_exit {P : ℝ → X} {a b : ℝ} (hab : a ≤ b) (hP : ContinuousOn P (Icc a b)) {G : Set X}
    (hG : IsOpen G) (hb : P b ∈ G) (ha : P a ∉ G) :
    ∃ τ ∈ Ico a b, P τ ∈ closure G ∧ P τ ∉ G ∧ ∀ t ∈ Ioc τ b, P t ∈ G := by
  set S : Set ℝ := Icc a b ∩ P ⁻¹' Gᶜ with hS
  have hSc : IsClosed S := hP.preimage_isClosed_of_isClosed isClosed_Icc hG.isClosed_compl
  have haS : a ∈ S := ⟨⟨le_rfl, hab⟩, ha⟩
  have hSb : BddAbove S := ⟨b, fun t ht => ht.1.2⟩
  have hτS : sSup S ∈ S := hSc.csSup_mem ⟨a, haS⟩ hSb
  have haτ : a ≤ sSup S := le_csSup hSb haS
  have hτb : sSup S < b := lt_of_le_of_ne hτS.1.2 fun h => hτS.2 (by rw [h]; exact hb)
  have hafter : ∀ t ∈ Ioc (sSup S) b, P t ∈ G := fun t ht => by
    by_contra hcon
    exact absurd (le_csSup hSb ⟨⟨haτ.trans ht.1.le, ht.2⟩, hcon⟩) (not_le.2 ht.1)
  refine ⟨sSup S, ⟨haτ, hτb⟩, ?_, hτS.2, hafter⟩
  have hcw : ContinuousWithinAt P (Ioc (sSup S) b) (sSup S) :=
    (hP _ ⟨haτ, hτb.le⟩).mono fun t ht => ⟨haτ.trans ht.1.le, ht.2⟩
  have hmem := hcw.mem_closure_image (by rw [closure_Ioc hτb.ne]; exact left_mem_Icc.2 hτb.le)
  exact closure_mono (by rintro _ ⟨u, hu, rfl⟩; exact hafter u hu) hmem

/-- **Last exit** from the interior of a closed set: `P τ ∈ ∂F` and `P [τ, b] ⊆ F`. -/
theorem exists_last_exit_closed {P : ℝ → X} {a b : ℝ} (hab : a ≤ b) (hP : ContinuousOn P (Icc a b))
    {F : Set X} (hF : IsClosed F) (hb : P b ∈ interior F) (ha : P a ∉ interior F) :
    ∃ τ ∈ Ico a b, P τ ∈ frontier F ∧ MapsTo P (Icc τ b) F := by
  obtain ⟨τ, hτ, hcl, hnot, hafter⟩ := exists_last_exit hab hP isOpen_interior hb ha
  have hτF : P τ ∈ F := closure_minimal interior_subset hF hcl
  refine ⟨τ, hτ, ?_, fun t ht => ?_⟩
  · rw [hF.frontier_eq]; exact ⟨hτF, hnot⟩
  · rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h]; exact hτF
    · exact interior_subset (hafter t ⟨h, ht.2⟩)

/-- **First exit** from the interior of a closed set `F` (`P a ∈ F`): `P t₁ ∈ ∂F` and `P [a, t₁] ⊆ F`. -/
theorem exists_first_exit {P : ℝ → X} {a b : ℝ} (hP : ContinuousOn P (Icc a b)) {F : Set X} (hF : IsClosed F)
    (ha : P a ∈ F) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (hout : P t₀ ∉ interior F) :
    ∃ t₁ ∈ Icc a t₀, P t₁ ∈ frontier F ∧ MapsTo P (Icc a t₁) F := by
  obtain ⟨s₀, hs₀, hs₀A, hbefore⟩ := LQGMetric.MetricGeometry.exists_first_hit
    (hP.mono (Icc_subset_Icc le_rfl ht₀.2)) isOpen_interior.isClosed_compl ⟨t₀, ⟨ht₀.1, le_rfl⟩, hout⟩
  have hin : ∀ t ∈ Ico a s₀, P t ∈ interior F := fun t ht => not_not.1 (hbefore t ht)
  have hs₀F : P s₀ ∈ F := by
    rcases eq_or_lt_of_le hs₀.1 with h | h
    · rw [← h]; exact ha
    · have hcw : ContinuousWithinAt P (Ico a s₀) s₀ :=
        (hP s₀ ⟨hs₀.1, hs₀.2.trans ht₀.2⟩).mono fun t ht => ⟨ht.1, ht.2.le.trans (hs₀.2.trans ht₀.2)⟩
      have hmem := hcw.mem_closure_image (by rw [closure_Ico h.ne]; exact right_mem_Icc.2 h.le)
      exact closure_minimal (by rintro _ ⟨u, hu, rfl⟩; exact interior_subset (hin u hu)) hF hmem
  refine ⟨s₀, hs₀, ?_, fun t ht => ?_⟩
  · rw [hF.frontier_eq]; exact ⟨hs₀F, hs₀A⟩
  · rcases eq_or_lt_of_le ht.2 with h | h
    · rw [h]; exact hs₀F
    · exact interior_subset (hin t ⟨ht.1, h⟩)

/-- A curve from a point outside `int K` to a point of the closed set `K` meets `∂K`. -/
theorem exists_hit_frontier {P : ℝ → X} {a b : ℝ} (hP : ContinuousOn P (Icc a b)) {K : Set X}
    (hK : IsClosed K) (ha : P a ∉ interior K) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (hin : P t₀ ∈ K) :
    ∃ t ∈ Icc a t₀, P t ∈ frontier K := by
  obtain ⟨s₀, hs₀, hs₀K, hbefore⟩ := LQGMetric.MetricGeometry.exists_first_hit
    (hP.mono (Icc_subset_Icc le_rfl ht₀.2)) hK ⟨t₀, ⟨ht₀.1, le_rfl⟩, hin⟩
  refine ⟨s₀, hs₀, ?_⟩
  rw [hK.frontier_eq]
  refine ⟨hs₀K, fun hint => ?_⟩
  rcases eq_or_lt_of_le hs₀.1 with h | h
  · rw [← h] at hint; exact ha hint
  · have hcw : ContinuousWithinAt P (Ico a s₀) s₀ :=
      (hP s₀ ⟨hs₀.1, hs₀.2.trans ht₀.2⟩).mono fun t ht => ⟨ht.1, ht.2.le.trans (hs₀.2.trans ht₀.2)⟩
    have hmem := hcw.mem_closure_image (by rw [closure_Ico h.ne]; exact right_mem_Icc.2 h.le)
    have hsub : P '' Ico a s₀ ⊆ Kᶜ := by rintro _ ⟨u, hu, rfl⟩; exact hbefore u hu
    have := closure_mono hsub hmem
    rw [closure_compl] at this
    exact this hint

end Exit

/-! ## Curves and internal metrics -/

variable {d : ℕ}

/-- A near-optimal curve: `D^U(x, y) < e` gives a curve in `U` from `x` to `y` of `D`-length `< e`. -/
theorem exists_curve_of_internal_lt (D : ContMetric d) {U : Set (Rd d)} {x y : Rd d} {e : ℝ≥0∞}
    (h : D.internal U x y < e) :
    ∃ P : ℝ → Rd d, ContinuousOn P (Icc 0 1) ∧ P 0 = x ∧ P 1 = y ∧ MapsTo P (Icc 0 1) U ∧ D.len P 0 1 < e := by
  rw [D.internal_eq_iInf_len] at h
  simp only [iInf_lt_iff] at h
  obtain ⟨P, hc, h0, h1, hU, hP⟩ := h
  exact ⟨P, hc, h0, h1, hU, hP⟩

/-- Sub-curves bound internal distances. -/
theorem internal_le_len_sub (D : ContMetric d) {V : Set (Rd d)} {P : ℝ → Rd d}
    (hP : ContinuousOn P (Icc 0 1)) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1)
    (hV : MapsTo P (Icc u v) V) : D.internal V (P u) (P v) ≤ D.len P u v :=
  D.internal_le_len huv (hP.mono (Icc_subset_Icc hu hv)) hV

/-- **Surgery of Lemma 9.1 (a).** Let `F₁ ⊆ int F₂`, `F₂ ⊆ V` be closed, `x ∈ int F₁`, `D^U(c, x) < e`, and assume that
`c ∉ V` or `D^V(c, x) ≥ e`. Then a near-optimal curve from `c` to `x` leaves `V`, crosses from `∂F₂` to `∂F₁` inside `V`
and ends in `F₁` after its last visit `y` of `∂F₁`: `D^V(∂F₁, ∂F₂) + D^V(y, x) < e`. -/
theorem exists_frontier_of_exit (D : ContMetric d) {U V F₁ F₂ : Set (Rd d)} (hF₁ : IsClosed F₁)
    (hF₂ : IsClosed F₂) (h12 : F₁ ⊆ interior F₂) (h2V : F₂ ⊆ V) {c x : Rd d} (hx : x ∈ interior F₁)
    {e : ℝ≥0∞} (hcx : D.internal U c x < e) (hout : c ∈ V → e ≤ D.internal V c x) :
    ∃ y ∈ frontier F₁, setDistIn D V (frontier F₁) (frontier F₂) + D.internal V y x < e := by
  obtain ⟨P, hPc, hP0, hP1, -, hlen⟩ := exists_curve_of_internal_lt D hcx
  have hF₁V : F₁ ⊆ V := fun y hy => h2V (interior_subset (h12 hy))
  -- the curve leaves `V`
  obtain ⟨s₁, hs₁, hs₁V⟩ : ∃ s₁ ∈ Icc (0 : ℝ) 1, P s₁ ∉ V := by
    by_contra hno
    simp only [not_exists, not_and, not_not] at hno
    have hcV : c ∈ V := hP0 ▸ hno 0 ⟨le_rfl, zero_le_one⟩
    have h := D.internal_le_len zero_le_one hPc fun t ht => hno t ht
    rw [hP0, hP1] at h
    exact absurd (h.trans_lt hlen) (not_lt.2 (hout hcV))
  -- last exit from `F₁` after `s₁`
  obtain ⟨τ, hτ, hτfr, hτmaps⟩ := exists_last_exit_closed hs₁.2 (hPc.mono (Icc_subset_Icc hs₁.1 le_rfl)) hF₁
    (by rw [hP1]; exact hx) fun h => hs₁V (hF₁V (interior_subset h))
  have hτF₁ : P τ ∈ F₁ := hF₁.frontier_subset hτfr
  have hτ1 : τ ≤ 1 := hτ.2.le
  -- last exit from `F₂` on `[s₁, τ]`
  obtain ⟨s₂, hs₂, hs₂fr, hs₂maps⟩ := exists_last_exit_closed hτ.1
    (hPc.mono (Icc_subset_Icc hs₁.1 hτ1)) hF₂ (h12 hτF₁) fun h => hs₁V (h2V (interior_subset h))
  have hs₂0 : 0 ≤ s₂ := hs₁.1.trans hs₂.1
  have hs₂τ : s₂ ≤ τ := hs₂.2.le
  have hZ : setDistIn D V (frontier F₁) (frontier F₂) ≤ D.internal V (P s₂) (P τ) := by
    rw [D.internal_comm]
    exact iInf₂_le_of_le (P τ) hτfr (iInf₂_le (P s₂) hs₂fr)
  have h1 : D.internal V (P s₂) (P τ) ≤ D.len P s₂ τ :=
    internal_le_len_sub D hPc hs₂0 hs₂τ hτ1 fun t ht => h2V (hs₂maps ht)
  have h2 : D.internal V (P τ) (P 1) ≤ D.len P τ 1 :=
    internal_le_len_sub D hPc (hs₂0.trans hs₂τ) hτ1 le_rfl fun t ht => hF₁V (hτmaps ht)
  refine ⟨P τ, hτfr, ?_⟩
  calc setDistIn D V (frontier F₁) (frontier F₂) + D.internal V (P τ) x
      ≤ D.len P s₂ τ + D.len P τ 1 := by rw [← hP1]; exact add_le_add (hZ.trans h1) h2
    _ = D.len P s₂ 1 := D.len_add P hs₂τ hτ1
    _ ≤ D.len P 0 1 := D.len_mono P hs₂0 le_rfl
    _ < e := hlen

/-- **Surgery of Lemma 9.1 (c), general case.** For `x ∈ int F₁` (`F₁ ⊆ V` closed) and `D^U(c, x) < e`: either `c ∈ F₁`
and `D^V(c, x) < e` (the near-optimal curve stays in `F₁`), or some `y ∈ ∂F₁` has `D^V(y, x) < e` (its last visit
of `∂F₁`). -/
theorem exists_frontier_or_inside (D : ContMetric d) {U V F₁ : Set (Rd d)} (hF₁ : IsClosed F₁) (h1V : F₁ ⊆ V)
    {c x : Rd d} (hx : x ∈ interior F₁) {e : ℝ≥0∞} (hcx : D.internal U c x < e) :
    (c ∈ F₁ ∧ D.internal V c x < e) ∨ ∃ y ∈ frontier F₁, D.internal V y x < e := by
  obtain ⟨P, hPc, hP0, hP1, -, hlen⟩ := exists_curve_of_internal_lt D hcx
  by_cases hin : MapsTo P (Icc 0 1) F₁
  · left
    refine ⟨hP0 ▸ hin ⟨le_rfl, zero_le_one⟩, ?_⟩
    have h := D.internal_le_len zero_le_one hPc fun t ht => h1V (hin ht)
    rw [hP0, hP1] at h
    exact h.trans_lt hlen
  · right
    obtain ⟨s₁, hs₁, hs₁F⟩ : ∃ s₁ ∈ Icc (0 : ℝ) 1, P s₁ ∉ F₁ := by
      by_contra hno
      simp only [not_exists, not_and, not_not] at hno
      exact hin fun t ht => hno t ht
    obtain ⟨τ, hτ, hτfr, hτmaps⟩ := exists_last_exit_closed hs₁.2 (hPc.mono (Icc_subset_Icc hs₁.1 le_rfl))
      hF₁ (by rw [hP1]; exact hx) fun h => hs₁F (interior_subset h)
    refine ⟨P τ, hτfr, ?_⟩
    have h := internal_le_len_sub D hPc (hs₁.1.trans hτ.1) hτ.2.le le_rfl fun t ht => h1V (hτmaps ht)
    rw [hP1] at h
    exact h.trans_lt ((D.len_mono P (hs₁.1.trans hτ.1) le_rfl).trans_lt hlen)

/-- **Surgery of Lemma 9.1 (c), small frontier.** For `c ∈ F₁`, `x ∈ int F₁` (`F₁ ⊆ V` closed) and `D^U(c, x) < e`:
`D^V(c, x) ≤ e + diam(∂F₁; D^V)` (the arc between the first and the last visit of `∂F₁` is replaced by `diam(∂F₁)`). -/
theorem internal_le_add_diamIn (D : ContMetric d) {U V F₁ : Set (Rd d)} (hF₁ : IsClosed F₁) (h1V : F₁ ⊆ V)
    {c x : Rd d} (hc : c ∈ F₁) (hx : x ∈ interior F₁) {e : ℝ≥0∞} (hcx : D.internal U c x < e) :
    D.internal V c x ≤ e + diamIn D V (frontier F₁) := by
  obtain ⟨P, hPc, hP0, hP1, -, hlen⟩ := exists_curve_of_internal_lt D hcx
  by_cases hin : MapsTo P (Icc 0 1) F₁
  · have h := D.internal_le_len zero_le_one hPc fun t ht => h1V (hin ht)
    rw [hP0, hP1] at h
    exact (h.trans hlen.le).trans le_self_add
  obtain ⟨s₁, hs₁, hs₁F⟩ : ∃ s₁ ∈ Icc (0 : ℝ) 1, P s₁ ∉ F₁ := by
    by_contra hno
    simp only [not_exists, not_and, not_not] at hno
    exact hin fun t ht => hno t ht
  obtain ⟨t₁, ht₁, ht₁fr, ht₁maps⟩ := exists_first_exit hPc hF₁ (by rw [hP0]; exact hc) hs₁
    fun h => hs₁F (interior_subset h)
  obtain ⟨τ, hτ, hτfr, hτmaps⟩ := exists_last_exit_closed hs₁.2 (hPc.mono (Icc_subset_Icc hs₁.1 le_rfl))
    hF₁ (by rw [hP1]; exact hx) fun h => hs₁F (interior_subset h)
  have ht₁τ : t₁ ≤ τ := ht₁.2.trans hτ.1
  have hτ1 : τ ≤ 1 := hτ.2.le
  have hA : D.internal V (P 0) (P t₁) ≤ D.len P 0 t₁ :=
    internal_le_len_sub D hPc le_rfl ht₁.1 (ht₁τ.trans hτ1) fun t ht => h1V (ht₁maps ht)
  have hB : D.internal V (P t₁) (P τ) ≤ diamIn D V (frontier F₁) :=
    MinkowskiContent.Scale.internal_le_diamIn D V ht₁fr hτfr
  have hC : D.internal V (P τ) (P 1) ≤ D.len P τ 1 :=
    internal_le_len_sub D hPc (ht₁.1.trans ht₁τ) hτ1 le_rfl fun t ht => h1V (hτmaps ht)
  calc D.internal V c x = D.internal V (P 0) (P 1) := by rw [hP0, hP1]
    _ ≤ D.internal V (P 0) (P t₁) + D.internal V (P t₁) (P τ) + D.internal V (P τ) (P 1) :=
        (D.internal_triangle V _ (P τ) _).trans (add_le_add (D.internal_triangle V _ _ _) le_rfl)
    _ ≤ D.len P 0 t₁ + diamIn D V (frontier F₁) + D.len P τ 1 := add_le_add (add_le_add hA hB) hC
    _ = (D.len P 0 t₁ + D.len P τ 1) + diamIn D V (frontier F₁) := by ring
    _ ≤ D.len P 0 1 + diamIn D V (frontier F₁) := by
        refine add_le_add ?_ le_rfl
        calc D.len P 0 t₁ + D.len P τ 1 ≤ D.len P 0 t₁ + D.len P t₁ 1 :=
              add_le_add le_rfl (D.len_mono P ht₁τ le_rfl)
          _ = D.len P 0 1 := D.len_add P ht₁.1 (ht₁τ.trans hτ1)
    _ ≤ e + diamIn D V (frontier F₁) := add_le_add hlen.le le_rfl

/-! ## Cardinalities -/

/-- Pairwise disjoint pieces of a set: `Σ_i #(G i) ≤ #F`. -/
theorem sum_encard_le_of_disjoint {ι α : Type*} [DecidableEq ι] (s : Finset ι) (G : ι → Set α) {F : Set α}
    (hGF : ∀ i ∈ s, G i ⊆ F) (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (G i) (G j)) :
    ∑ i ∈ s, (G i).encard ≤ F.encard := by
  have key : ∀ t : Finset ι, t ⊆ s → ∑ i ∈ t, (G i).encard = (⋃ i ∈ t, G i).encard := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simp
    | insert a t ha ih =>
      intro hts
      rw [Finset.sum_insert ha, Finset.set_biUnion_insert, ih ((Finset.subset_insert a t).trans hts),
        encard_union_eq]
      refine disjoint_left.2 fun x hxa hxt => ?_
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hxt
      exact disjoint_left.1 (hdisj a (hts (Finset.mem_insert_self a t)) j
        (hts (Finset.mem_insert_of_mem hj)) fun h => ha (h ▸ hj)) hxa hxj
  rw [key s subset_rfl]
  exact encard_le_encard (iUnion₂_subset hGF)

end MinkowskiContent.Toll
