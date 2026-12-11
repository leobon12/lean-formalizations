import PositiveQMetric.S18.Savings
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# SV-18.4: finitely many failed capped witnesses give a definite saving

Lemma 13.29, proof, paper text lines 4199–4222 (PDF p. 79). A buffered
macroscopic `A[K]`-geodesic `P : [0,L] → K` whose central parameter half
`[L/4, 3L/4]` is covered by finitely many *outer visit intervals*, each of
which carries the single-interval saving `B[K] ≤ (C₀-γ)|I|`, has
`B[K](P 0, P L) ≤ (C₀ - γ/6) L`. This contradicts a buffered witness at the
threshold `C₀ - γ/8` used by the paper and the blueprint.

Route (recorded as SIMPLER in the report). The paper and blueprint prune the
cover to multiplicity two and two-colour it, so that one colour has total
length `≥ L/4`. We instead use the one-dimensional greedy (Vitali) selection
`exists_disjoint_interval_subfamily`: a pairwise disjoint subfamily of total
length at least a third of the measure of the union, hence `≥ L/6`. The
resulting bound `(C₀-γ/6)L` is still strictly below the contradictory
threshold `(C₀-γ/8)L`, which is the only use of the bound.

The single-interval saving `outer_interval_saving` is stated on an arbitrary
outer visit interval `[α,β]` containing the middle crossing `[u,v]`; this is
the paper's "full outer visit interval I" (see the IMPRECISE note in the
report: the blueprint's `I=[t_in,t_out]` does not contain the visit time,
while the paper's outer visit interval does).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric

/-- One-dimensional greedy selection: a finite family of closed intervals has
a pairwise disjoint subfamily whose total length is at least a third of the
Lebesgue measure of the union. -/
theorem exists_disjoint_interval_subfamily {ι : Type*} [DecidableEq ι]
    (a b : ι → ℝ) (s : Finset ι) (hab : ∀ i ∈ s, a i ≤ b i) :
    ∃ t ⊆ s, (∀ i ∈ t, ∀ j ∈ t, i ≠ j →
        Disjoint (Icc (a i) (b i)) (Icc (a j) (b j))) ∧
      volume (⋃ i ∈ s, Icc (a i) (b i)) ≤
        ENNReal.ofReal (3 * ∑ i ∈ t, (b i - a i)) := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
    obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image s (fun i => b i - a i) hne
    let s' := s.filter (fun j => Disjoint (Icc (a j) (b j)) (Icc (a i₀) (b i₀)))
    have hi₀s' : i₀ ∉ s' := by
      intro h
      have hd := (Finset.mem_filter.mp h).2
      have hmem : a i₀ ∈ Icc (a i₀) (b i₀) := left_mem_Icc.mpr (hab i₀ hi₀)
      exact Set.disjoint_left.mp hd hmem hmem
    have hss : s' ⊂ s :=
      Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.filter_subset _ _, fun h => hi₀s' (h ▸ hi₀)⟩
    obtain ⟨t', ht's, hdisj', hvol'⟩ :=
      ih s' hss (fun i hi => hab i (Finset.filter_subset _ _ hi))
    have hi₀t' : i₀ ∉ t' := fun h => hi₀s' (ht's h)
    refine ⟨insert i₀ t', Finset.insert_subset hi₀ (ht's.trans (Finset.filter_subset _ _)),
      ?_, ?_⟩
    · intro i hi j hj hij
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact absurd rfl hij
        · exact (Finset.mem_filter.mp (ht's hj')).2.symm
      · rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact (Finset.mem_filter.mp (ht's hi')).2
        · exact hdisj' i hi' j hj' hij
    · have hcover : (⋃ i ∈ s, Icc (a i) (b i)) ⊆
          Icc (a i₀ - (b i₀ - a i₀)) (b i₀ + (b i₀ - a i₀)) ∪
            ⋃ i ∈ s', Icc (a i) (b i) := by
        intro x hx
        simp only [mem_iUnion] at hx
        obtain ⟨j, hj, hxj⟩ := hx
        by_cases hdj : Disjoint (Icc (a j) (b j)) (Icc (a i₀) (b i₀))
        · right
          simp only [mem_iUnion]
          exact ⟨j, Finset.mem_filter.mpr ⟨hj, hdj⟩, hxj⟩
        · left
          obtain ⟨y, hyj, hyi⟩ := Set.not_disjoint_iff.mp hdj
          have hlen := hmax j hj
          constructor <;> linarith [hxj.1, hxj.2, hyj.1, hyj.2, hyi.1, hyi.2]
      have hsum0 : 0 ≤ ∑ i ∈ t', (b i - a i) :=
        Finset.sum_nonneg fun i hi =>
          sub_nonneg.mpr (hab i (Finset.filter_subset _ _ (ht's hi)))
      have hℓ0 : 0 ≤ b i₀ - a i₀ := sub_nonneg.mpr (hab i₀ hi₀)
      calc volume (⋃ i ∈ s, Icc (a i) (b i))
          ≤ volume (Icc (a i₀ - (b i₀ - a i₀)) (b i₀ + (b i₀ - a i₀)) ∪
              ⋃ i ∈ s', Icc (a i) (b i)) := measure_mono hcover
        _ ≤ volume (Icc (a i₀ - (b i₀ - a i₀)) (b i₀ + (b i₀ - a i₀))) +
              volume (⋃ i ∈ s', Icc (a i) (b i)) := measure_union_le _ _
        _ ≤ ENNReal.ofReal (3 * (b i₀ - a i₀)) +
              ENNReal.ofReal (3 * ∑ i ∈ t', (b i - a i)) := by
          gcongr
          rw [Real.volume_Icc]
          exact le_of_eq (congrArg ENNReal.ofReal (by ring))
        _ = ENNReal.ofReal (3 * ∑ i ∈ insert i₀ t', (b i - a i)) := by
          rw [← ENNReal.ofReal_add (by linarith) (by linarith), Finset.sum_insert hi₀t']
          congr 1
          ring

/-- Comparison along a unit-speed `A`-curve: every parameter piece costs at
most `C₀` times its parameter length in the constrained `B[K]` metric. -/
theorem constrained_piece_le {X : Type*} (A B : ExtMetric X) (K : Set X)
    (P : ℝ → K) {L C : ℝ} (hC : 0 < C)
    (hcomp : ∀ x y, B (x, y) ≤ ENNReal.ofReal C * A (x, y))
    (hP : A.IsCurve (fun t => (P t : X)) 0 L)
    (hunit : HasUnitSpeedOn (A.pt ∘ fun t => (P t : X)) (Icc 0 L))
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ L) :
    B.internal K (P x, P y) ≤ ENNReal.ofReal (C * (y - x)) := by
  have hCu : Real.toNNReal C ≠ 0 := (Real.toNNReal_pos.mpr hC).ne'
  have hcurve : A.IsCurve (fun t => (P t : X)) x y :=
    ⟨hxy, hP.2.mono (Icc_subset_Icc hx hy)⟩
  have hint := ExtMetric.internal_le_mul_of_dist_le hCu hcomp K (P x, P y)
  have hlen : A.len (fun t => (P t : X)) x y = ENNReal.ofReal (y - x) :=
    curveLength_of_hasUnitSpeedOn hunit ⟨hx, hxy.trans hy⟩ ⟨hx.trans hxy, hy⟩
  calc
    B.internal K (P x, P y) ≤ ENNReal.ofReal C * A.internal K (P x, P y) := hint
    _ ≤ ENNReal.ofReal C * A.len (fun t => (P t : X)) x y := by
      gcongr
      exact A.internal_le_len K hcurve (fun t _ => (P t).property)
    _ = ENNReal.ofReal (C * (y - x)) := by
      rw [hlen, ENNReal.ofReal_mul hC.le]

/-- SV-18.4, single outer visit interval. If the middle crossing `[u,v]` of
an outer visit interval `[α,β]` has a `B[K]` connection of cost at most
`c (v-u)` (the failed capped witness), its `A`-length is at least `aH s`
(lower crossing) and `β-α ≤ AH s` (span envelope), then the whole interval
saves `γ(c)|I|`, `γ(c) = (C₀-c) aH / AH`. -/
theorem outer_interval_saving {X : Type*} (A B : ExtMetric X) (K : Set X)
    (P : ℝ → K) {L C c aH AH s α β u v : ℝ}
    (hC : 0 < C) (hc : 0 ≤ c) (hcC : c < C) (haH : 0 < aH) (hAH : 0 < AH)
    (hs : 0 ≤ s)
    (hcomp : ∀ x y, B (x, y) ≤ ENNReal.ofReal C * A (x, y))
    (hP : A.IsCurve (fun t => (P t : X)) 0 L)
    (hunit : HasUnitSpeedOn (A.pt ∘ fun t => (P t : X)) (Icc 0 L))
    (hα : 0 ≤ α) (hαu : α ≤ u) (huv : u ≤ v) (hvβ : v ≤ β) (hβ : β ≤ L)
    (hmiddle : B.internal K (P u, P v) ≤ ENNReal.ofReal (c * (v - u)))
    (hcross : aH * s ≤ v - u) (hspan : β - α ≤ AH * s) :
    B.internal K (P α, P β) ≤
      ENNReal.ofReal ((C - (C - c) * aH / AH) * (β - α)) := by
  have hleft := constrained_piece_le A B K P hC hcomp hP hunit hα hαu
    (huv.trans (hvβ.trans hβ))
  have hright := constrained_piece_le A B K P hC hcomp hP hunit
    (hα.trans (hαu.trans huv)) hvβ hβ
  obtain ⟨-, hγ⟩ := capped_charge_proportional_saving (C := C) (c := c)
    (parent := β - α) (middle := v - u) hcC haH hAH hs hspan hcross
  calc
    B.internal K (P α, P β) ≤
        B.internal K (P α, P u) + B.internal K (P u, P v) +
          B.internal K (P v, P β) :=
      (B.internal_triangle K (P α) (P v) (P β)).trans
        (add_le_add (B.internal_triangle K (P α) (P u) (P v)) le_rfl)
    _ ≤ ENNReal.ofReal (C * (u - α)) + ENNReal.ofReal (c * (v - u)) +
        ENNReal.ofReal (C * (β - v)) := add_le_add (add_le_add hleft hmiddle) hright
    _ = ENNReal.ofReal (C * (β - α) - (C - c) * (v - u)) := by
      rw [← ENNReal.ofReal_add (mul_nonneg hC.le (by linarith))
        (mul_nonneg hc (sub_nonneg.mpr huv)),
        ← ENNReal.ofReal_add (by nlinarith) (mul_nonneg hC.le (sub_nonneg.mpr hvβ))]
      congr 1
      ring
    _ ≤ ENNReal.ofReal ((C - (C - c) * aH / AH) * (β - α)) := by
      apply ENNReal.ofReal_le_ofReal
      have : (C - (C - c) * aH / AH) * (β - α) =
          C * (β - α) - (C - c) * aH / AH * (β - α) := by ring
      rw [this]
      linarith

/-- Pairwise disjoint saving intervals inside `[x,y]` add up: their total
length is at most `y-x`, and the constrained cost drops by `γ` times it. -/
theorem disjoint_intervals_savings {X : Type*} (A B : ExtMetric X) (K : Set X)
    (P : ℝ → K) {L C γ : ℝ} (hC : 0 < C) (hγC : γ ≤ C)
    (hcomp : ∀ x y, B (x, y) ≤ ENNReal.ofReal C * A (x, y))
    (hP : A.IsCurve (fun t => (P t : X)) 0 L)
    (hunit : HasUnitSpeedOn (A.pt ∘ fun t => (P t : X)) (Icc 0 L))
    {ι : Type*} [DecidableEq ι] (a b : ι → ℝ) (t : Finset ι) :
    (∀ i ∈ t, ∀ j ∈ t, i ≠ j → Disjoint (Icc (a i) (b i)) (Icc (a j) (b j))) →
    (∀ i ∈ t, a i ≤ b i) →
    (∀ i ∈ t, B.internal K (P (a i), P (b i)) ≤
      ENNReal.ofReal ((C - γ) * (b i - a i))) →
    ∀ x y, 0 ≤ x → x ≤ y → y ≤ L → (∀ i ∈ t, x ≤ a i ∧ b i ≤ y) →
      ∑ i ∈ t, (b i - a i) ≤ y - x ∧
      B.internal K (P x, P y) ≤
        ENNReal.ofReal (C * (y - x) - γ * ∑ i ∈ t, (b i - a i)) := by
  induction t using Finset.strongInduction with
  | H t ih =>
    intro hdisj hab hsave x y hx hxy hy hin
    rcases t.eq_empty_or_nonempty with rfl | hne
    · simp only [Finset.sum_empty, mul_zero, sub_zero]
      exact ⟨by linarith, constrained_piece_le A B K P hC hcomp hP hunit hx hxy hy⟩
    obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image t a hne
    let t' := t.erase i₀
    have ht't : t' ⊂ t := Finset.erase_ssubset hi₀
    have hafter : ∀ j ∈ t', b i₀ ≤ a j := by
      intro j hj
      have hjt := Finset.mem_of_mem_erase hj
      have hji : j ≠ i₀ := Finset.ne_of_mem_erase hj
      by_contra hlt
      push Not at hlt
      have hd := hdisj i₀ hi₀ j hjt (Ne.symm hji)
      have h1 : a j ∈ Icc (a i₀) (b i₀) := ⟨hmin j hjt, hlt.le⟩
      have h2 : a j ∈ Icc (a j) (b j) := left_mem_Icc.mpr (hab j hjt)
      exact Set.disjoint_left.mp hd h1 h2
    have hab₀ := hab i₀ hi₀
    obtain ⟨hx₀, hy₀⟩ := hin i₀ hi₀
    obtain ⟨hsum', hcost'⟩ := ih t' ht't
      (fun i hi j hj hij => hdisj i (Finset.mem_of_mem_erase hi) j
        (Finset.mem_of_mem_erase hj) hij)
      (fun i hi => hab i (Finset.mem_of_mem_erase hi))
      (fun i hi => hsave i (Finset.mem_of_mem_erase hi))
      (b i₀) y (by linarith) hy₀ hy
      (fun j hj => ⟨hafter j hj, (hin j (Finset.mem_of_mem_erase hj)).2⟩)
    have hsplit : ∑ i ∈ t, (b i - a i) = (b i₀ - a i₀) + ∑ i ∈ t', (b i - a i) :=
      (Finset.add_sum_erase t (fun i => b i - a i) hi₀).symm
    have hsum'0 : 0 ≤ ∑ i ∈ t', (b i - a i) :=
      Finset.sum_nonneg fun i hi => sub_nonneg.mpr (hab i (Finset.mem_of_mem_erase hi))
    refine ⟨by rw [hsplit]; linarith, ?_⟩
    have hleft := constrained_piece_le A B K P hC hcomp hP hunit hx hx₀
      (hab₀.trans (hy₀.trans hy))
    have hmid := hsave i₀ hi₀
    have hnonneg3 : 0 ≤ C * (y - b i₀) - γ * ∑ i ∈ t', (b i - a i) := by
      have h1 : γ * ∑ i ∈ t', (b i - a i) ≤ C * ∑ i ∈ t', (b i - a i) :=
        mul_le_mul_of_nonneg_right hγC hsum'0
      have h2 : C * ∑ i ∈ t', (b i - a i) ≤ C * (y - b i₀) :=
        mul_le_mul_of_nonneg_left hsum' hC.le
      linarith
    calc
      B.internal K (P x, P y) ≤
          B.internal K (P x, P (a i₀)) + B.internal K (P (a i₀), P (b i₀)) +
            B.internal K (P (b i₀), P y) :=
        (B.internal_triangle K (P x) (P (b i₀)) (P y)).trans
          (add_le_add (B.internal_triangle K (P x) (P (a i₀)) (P (b i₀))) le_rfl)
      _ ≤ ENNReal.ofReal (C * (a i₀ - x)) +
            ENNReal.ofReal ((C - γ) * (b i₀ - a i₀)) +
            ENNReal.ofReal (C * (y - b i₀) - γ * ∑ i ∈ t', (b i - a i)) :=
        add_le_add (add_le_add hleft hmid) hcost'
      _ = ENNReal.ofReal (C * (y - x) - γ * ∑ i ∈ t, (b i - a i)) := by
        rw [← ENNReal.ofReal_add (mul_nonneg hC.le (by linarith))
          (mul_nonneg (by linarith) (by linarith)),
          ← ENNReal.ofReal_add (by nlinarith) hnonneg3, hsplit]
        congr 1
        ring

/-- SV-18.4, the finite-cover saving: if finitely many saving intervals in
`[0,L]` cover the central half `[L/4,3L/4]`, then
`B[K](P 0, P L) ≤ (C₀ - γ/6) L`. -/
theorem central_cover_savings {X : Type*} (A B : ExtMetric X) (K : Set X)
    (P : ℝ → K) {L C γ : ℝ} (hL : 0 ≤ L) (hC : 0 < C) (hγ : 0 ≤ γ) (hγC : γ ≤ C)
    (hcomp : ∀ x y, B (x, y) ≤ ENNReal.ofReal C * A (x, y))
    (hP : A.IsCurve (fun t => (P t : X)) 0 L)
    (hunit : HasUnitSpeedOn (A.pt ∘ fun t => (P t : X)) (Icc 0 L))
    {ι : Type*} [DecidableEq ι] (a b : ι → ℝ) (s : Finset ι)
    (hab : ∀ i ∈ s, a i ≤ b i) (hin : ∀ i ∈ s, 0 ≤ a i ∧ b i ≤ L)
    (hsave : ∀ i ∈ s, B.internal K (P (a i), P (b i)) ≤
      ENNReal.ofReal ((C - γ) * (b i - a i)))
    (hcover : Icc (L / 4) (3 * L / 4) ⊆ ⋃ i ∈ s, Icc (a i) (b i)) :
    B.internal K (P 0, P L) ≤ ENNReal.ofReal ((C - γ / 6) * L) := by
  obtain ⟨t, hts, hdisj, hvol⟩ := exists_disjoint_interval_subfamily a b s hab
  have hsum0 : 0 ≤ ∑ i ∈ t, (b i - a i) :=
    Finset.sum_nonneg fun i hi => sub_nonneg.mpr (hab i (hts hi))
  have hlarge : L / 2 ≤ 3 * ∑ i ∈ t, (b i - a i) := by
    have h1 : volume (Icc (L / 4) (3 * L / 4)) ≤
        ENNReal.ofReal (3 * ∑ i ∈ t, (b i - a i)) :=
      (measure_mono hcover).trans hvol
    rw [Real.volume_Icc] at h1
    have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
    linarith
  obtain ⟨-, hcost⟩ := disjoint_intervals_savings A B K P hC hγC hcomp hP hunit a b t
    hdisj (fun i hi => hab i (hts hi)) (fun i hi => hsave i (hts hi))
    0 L le_rfl hL le_rfl (fun i hi => hin i (hts hi))
  refine hcost.trans (ENNReal.ofReal_le_ofReal ?_)
  have : γ * (L / 6) ≤ γ * ∑ i ∈ t, (b i - a i) :=
    mul_le_mul_of_nonneg_left (by linarith) hγ
  nlinarith

/-- SV-18.4, the contradiction: a central cover by saving intervals rules
out a buffered-witness ratio `C₀ - γ/8` on the same geodesic. -/
theorem not_buffered_ratio_of_central_cover {X : Type*} (A B : ExtMetric X)
    (K : Set X) (P : ℝ → K) {L C γ : ℝ} (hL : 0 ≤ L) (hC : 0 < C) (hγ : 0 ≤ γ)
    (hγC : γ ≤ C)
    (hcomp : ∀ x y, B (x, y) ≤ ENNReal.ofReal C * A (x, y))
    (hP : A.IsCurve (fun t => (P t : X)) 0 L)
    (hunit : HasUnitSpeedOn (A.pt ∘ fun t => (P t : X)) (Icc 0 L))
    {ι : Type*} [DecidableEq ι] (a b : ι → ℝ) (s : Finset ι)
    (hab : ∀ i ∈ s, a i ≤ b i) (hin : ∀ i ∈ s, 0 ≤ a i ∧ b i ≤ L)
    (hsave : ∀ i ∈ s, B.internal K (P (a i), P (b i)) ≤
      ENNReal.ofReal ((C - γ) * (b i - a i)))
    (hcover : Icc (L / 4) (3 * L / 4) ⊆ ⋃ i ∈ s, Icc (a i) (b i)) :
    ¬ ENNReal.ofReal (C - γ / 8) * ENNReal.ofReal L < B.internal K (P 0, P L) := by
  intro hlt
  have hcost := central_cover_savings A B K P hL hC hγ hγC hcomp hP hunit a b s hab hin
    hsave hcover
  rw [← ENNReal.ofReal_mul (by linarith)] at hlt
  have hle : ENNReal.ofReal ((C - γ / 6) * L) ≤ ENNReal.ofReal ((C - γ / 8) * L) :=
    ENNReal.ofReal_le_ofReal (by nlinarith)
  exact (not_lt_of_ge (hcost.trans hle)) hlt

end PositiveQMetric

#print axioms PositiveQMetric.exists_disjoint_interval_subfamily
#print axioms PositiveQMetric.outer_interval_saving
#print axioms PositiveQMetric.disjoint_intervals_savings
#print axioms PositiveQMetric.central_cover_savings
#print axioms PositiveQMetric.not_buffered_ratio_of_central_cover
