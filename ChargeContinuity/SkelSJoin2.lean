import ChargeContinuity.SkelSJoin1
import ChargeContinuity.SkelSTpl
import ChargeContinuity.SkelSTrans

/-!
# Derivations between the steps of Section 8, part 2: the simultaneous event has probability one; `StS9`

* `ae_simEvent`: `StS4a`, `StS5`, `StS6b`, `IsFam` and the existence of templates give `SimEvent` almost surely, for every countable `S ⊆ I`, with one exponent `p`, one list `w j` of weights and one `C`.
* `stS9`: `StS9` from `StS4a`, `StS5`, `StS6b`, `StS8`, `StS9b`. For a fixed `t` the event is used for `S ∪ {t}`; no measurability of the event is used (`ae_transfer`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open NonposCharge (Setup)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.SkelS
open ChargeContinuity.Skel

variable {d : ℕ}

/-- a compact subset of an open ball is in a smaller closed ball -/
theorem exists_closedBall {F : Set (Space d)} (hF : IsCompact F) {R : ℝ} (hR : F ⊆ Metric.ball 0 R) : ∃ n : ℕ, F ⊆ Metric.closedBall 0 (R - 1 / (n + 1)) := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, empty_subset _⟩
  obtain ⟨x, hx, hmax⟩ := hF.exists_isMaxOn hne continuous_norm.continuousOn
  have h1 : ‖x‖ < R := by simpa using hR hx
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 h1)
  exact ⟨n, fun y hy => by have := hmax hy; simp only [mem_closedBall_zero_iff]; simp only [mem_ofPred_eq] at this; linarith⟩

variable [NeZero d]

/-- **the simultaneous event has probability one** -/
theorem ae_simEvent (hd : 2 ≤ d) (h4 : StS4a d) (h5 : StS5 d) (h6 : StS6b d) {K : NoiseKernel d} {χ : ℝ → ℝ} {D : ℝ → Distr d → LSCMetric (Space d)} (hD : IsFam K χ D) {a b : ℝ} (ha : 0 < a) (hab : a < b) (hI : Incr K χ D (Icc a b))
    {S : Set ℝ} (hSc : S.Countable) (hS : S ⊆ Icc a b) (p₁ : ℝ) : ∃ (p : ℝ) (w : ℕ → Space d → ℝ) (C : ℝ), p₁ ≤ p ∧ (∀ j : ℕ, IsTpl p 0 (3 * (j + 1)) (w j) (Pj d j)) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (N : Setup K P), ∀ᵐ ω ∂P, SimEvent S (Icc a b) (fun s => D s (N.h ω)) p w C := by
  obtain ⟨p4, hp4⟩ := h4 K χ D hD a b ha hab hI
  obtain ⟨p5, hp5⟩ := h5 K χ D hD a b ha hab hI
  obtain ⟨C, hC, h6'⟩ := h6 K χ D hD a b ha hab hI S hSc hS
  set p := max (max p4 p5) (max p₁ 0) with hp
  have e4 : p4 ≤ p := (le_max_left _ _).trans (le_max_left _ _)
  have e5 : p5 ≤ p := (le_max_right _ _).trans (le_max_left _ _)
  have e1 : p₁ ≤ p := (le_max_left _ _).trans (le_max_right _ _)
  have e0 : 0 ≤ p := (le_max_right _ _).trans (le_max_right _ _)
  have hw : ∀ j : ℕ, ∃ w : Space d → ℝ, IsTpl p 0 (3 * (j + 1)) w (Pj d j) := fun j => exists_tpl e0 (by positivity) (by nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
  choose w hw using hw
  refine ⟨p, w, C, e1, hw, fun {Ω _ P} N => ?_⟩
  have := N.isProbabilityMeasure
  have hadm := ST.isAdmissible_of_field (A2.isSpherePinnedField_h hd N).field
  have hpos : ∀ s ∈ S, 0 < s := fun s hs => ha.trans_le (hS hs).1
  have a1 : ∀ᵐ ω ∂P, ∀ s ∈ S, (D s (N.h ω)).toExtMetric.IsLength := (ae_ball_iff hSc).2 fun s hs => (hD s (hpos s hs)).length P N.h hadm
  have a2 : ∀ᵐ ω ∂P, ∀ s ∈ S, Curves (D s (N.h ω)) := (ae_ball_iff hSc).2 fun s hs => (hD s (hpos s hs)).curves P N.h hadm
  have a3 : ∀ᵐ ω ∂P, ∀ j : ℕ, ∃ F, EpiExt S (Icc a b) (Uj d j) (Mloc D (w j) (Uj d j) (N.h ω)) F := ae_all_iff.2 fun j =>
    (hp4 p e4 _ _ _ _ (hw j) S hSc hS N).mono fun ω h => h.2
  have a4 : ∀ᵐ ω ∂P, ∀ j n k : ℕ, ∃ m : ℝ, 0 < m ∧ ∀ s ∈ S, ∀ x ∈ Metric.closedBall (0 : Space d) (3 * (j + 1) - 1 / (n + 1)), ∀ y ∈ Metric.closedBall (0 : Space d) (3 * (j + 1) - 1 / (n + 1)), (1 / (k + 1) : ℝ) ≤ ‖x - y‖ →
      ENNReal.ofReal m ≤ Mloc D (w j) (Uj d j) (N.h ω) s x y := ae_all_iff.2 fun j => ae_all_iff.2 fun n => ae_all_iff.2 fun k =>
    hp5 p e5 _ _ _ _ (hw j) S hSc hS _ (isCompact_closedBall _ _) (Metric.closedBall_subset_ball (sub_lt_self _ (by positivity))) _ (by positivity) N
  filter_upwards [a1, a2, a3, a4, h6' N] with ω b1 b2 b3 b4 b5
  refine ⟨hC, hw, b1, b2, b3, fun j F hF hFU a' ha' => ?_, b5.1, b5.2⟩
  obtain ⟨n, hn⟩ := exists_closedBall hF hFU
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt ha'
  obtain ⟨m, hm, h1⟩ := b4 j n k
  exact ⟨m, hm, fun s hs x hx y hy hxy => h1 s hs x (hn hx) y (hn hy) (hk.le.trans hxy)⟩

/-- the rational points of `[a,b]` -/
def ratI (a b : ℝ) : Set ℝ := range ((↑) : ℚ → ℝ) ∩ Icc a b

theorem ratI_countable (a b : ℝ) : (ratI a b).Countable := (countable_range _).mono inter_subset_left
theorem ratI_subset (a b : ℝ) : ratI a b ⊆ Icc a b := inter_subset_right
theorem ratI_dense {a b : ℝ} (hab : a < b) : Icc a b ⊆ closure (ratI a b) := by
  rw [← closure_Ioo hab.ne]
  refine closure_minimal (fun x hx => mem_closure_iff_nhds.2 fun U hU => ?_) isClosed_closure
  obtain ⟨V, hV, hVo, hxV⟩ := mem_nhds_iff.1 (inter_mem hU (Ioo_mem_nhds hx.1 hx.2))
  obtain ⟨q, hq⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open hVo ⟨x, hxV⟩
  exact ⟨q, (hV hq).1, ⟨q, rfl⟩, Ioo_subset_Icc_self (hV hq).2⟩

/-- the family of limits along `S` for the field `g` (the conclusion of `StS8`) -/
def LimFam (S I : Set ℝ) (E Eh : ℝ → LSCMetric (Space d)) : Prop :=
  (∀ s ∈ S, Eh s = E s) ∧ (∀ t ∈ I, ∀ sn : ℕ → ℝ, (∀ n, sn n ∈ S) → Tendsto sn atTop (𝓝 t) → LscConverges (fun n => E (sn n)) (Eh t)) ∧ ∀ t ∈ I, (Eh t).toExtMetric.IsLength

/-- **`StS9` from `StS4a`, `StS5`, `StS6b`, `StS8`, `StS9b`** -/
theorem stS9 (hd : 2 ≤ d) (h4 : StS4a d) (h5 : StS5 d) (h6 : StS6b d) (h8 : StS8 d) (h9 : StS9b d) : StS9 d := by
  intro K χ D hD a b ha hab hI
  set S := ratI a b
  have hSc := ratI_countable a b
  have hS := ratI_subset a b
  have hSd := ratI_dense hab
  obtain ⟨Dhat, hmeas, hlim⟩ := h9 S (Icc a b) D hSc hS hSd fun s hs => (hD s (ha.trans_le (hS hs).1)).measurable
  -- for every countable `S' ⊇ S` the limits exist, almost surely, for every pinned field
  have key : ∀ S' : Set ℝ, S'.Countable → S ⊆ S' → S' ⊆ Icc a b → ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (g : Ω → Distr d), IsSpherePinnedField g P →
      ∀ᵐ ω ∂P, ∃ Eh, LimFam S' (Icc a b) (fun s => D s (g ω)) Eh := fun S' hc h1 h2 Ω _ P g hg => by
    obtain ⟨p, w, C, -, -, h3⟩ := ae_simEvent hd h4 h5 h6 hD ha hab hI hc h2 0
    exact ae_transfer hd K (Q := fun g => ∃ Eh, LimFam S' (Icc a b) (fun s => D s g) Eh) (fun {Ω _ P} N => (h3 N).mono fun ω hω => h8 S' (Icc a b) _ p w C hω h2 (hSd.trans (closure_mono h1))) hg
  have hval : ∀ (S' : Set ℝ) (g : Distr d) (Eh : ℝ → LSCMetric (Space d)), S ⊆ S' → LimFam S' (Icc a b) (fun s => D s g) Eh → ∀ t ∈ Icc a b, Dhat g t = Eh t := fun S' g Eh h1 h t ht =>
    hlim g t ht (Eh t) fun sn hsn hl => h.2.1 t ht sn (fun n => h1 (hsn n)) hl
  refine ⟨Dhat, hmeas, fun {Ω _} P _ g hg t ht => ?_, fun {Ω _} P _ g hg => ?_, fun {Ω _} P _ g hg => ?_⟩
  · filter_upwards [key (insert t S) (hSc.insert t) (subset_insert t S) (insert_subset ht hS) P g hg] with ω ⟨Eh, h⟩
    rw [hval _ _ Eh (subset_insert t S) h t ht, h.1 t (mem_insert t S)]
  · filter_upwards [key S hSc Subset.rfl hS P g hg] with ω ⟨Eh, h⟩ t ht
    rw [hval _ _ Eh Subset.rfl h t ht]; exact h.2.2 t ht
  · filter_upwards [key S hSc Subset.rfl hS P g hg] with ω ⟨Eh, h⟩ ψn ψ hψn hψ hl
    simp only [hval _ _ Eh Subset.rfl h _ (hψn _), hval _ _ Eh Subset.rfl h ψ hψ]
    exact lscContOn_of_ext (S := S) (E := fun s => D s (g ω)) hSd h.2.1 ψn ψ hψn hψ hl

end ChargeContinuity.SkelS
