import Mathlib

/-!
# Visits of a process with independent increments below a barrier

An abstract form of the iterated trials in the proof of Lemma 4.1. Instead of stopping times we use an induction on the remaining time:
from a visit at time `k` the process is looked at again at time `k + L`, where it has already violated the barrier with probability `≥ 1 - exp (-δ)`.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace SubcriticalLimit.Br

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Fubini for an independent pair, as a bound. -/
theorem indep_bound [IsProbabilityMeasure μ] {F : Type*} [MeasurableSpace F] {Y : Ω → ℝ} {Z : Ω → F} (hY : AEMeasurable Y μ)
    (hZ : AEMeasurable Z μ) (h : IndepFun Y Z μ) {A : Set ℝ} (hA : MeasurableSet A) {D : Set (ℝ × F)} (hD : MeasurableSet D)
    {g : ℝ≥0∞} (hg : ∀ y ∈ A, μ {ω | (y, Z ω) ∈ D} ≤ g) :
    μ {ω | Y ω ∈ A ∧ (Y ω, Z ω) ∈ D} ≤ g * μ {ω | Y ω ∈ A} := by
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hY hZ).1 h
  have hE : MeasurableSet ((Prod.fst ⁻¹' A : Set (ℝ × F)) ∩ D) := (measurable_fst hA).inter hD
  have : μ {ω | Y ω ∈ A ∧ (Y ω, Z ω) ∈ D} = (μ.map fun ω => (Y ω, Z ω)) ((Prod.fst ⁻¹' A : Set (ℝ × F)) ∩ D) := by
    rw [Measure.map_apply_of_aemeasurable (hY.prodMk hZ) hE]; rfl
  rw [this, hmap, Measure.prod_apply hE]
  calc _ ≤ ∫⁻ y, A.indicator (fun _ => g) y ∂(μ.map Y) := by
        refine lintegral_mono fun y => ?_
        by_cases hy : y ∈ A
        · rw [Set.indicator_of_mem hy, Measure.map_apply_of_aemeasurable hZ (measurable_prodMk_left hE)]
          exact (measure_mono fun ω hω => hω.2).trans (hg y hy)
        · have : Prod.mk y ⁻¹' ((Prod.fst ⁻¹' A : Set (ℝ × F)) ∩ D) = ∅ := by
            ext z; simp [hy]
          simp [this]
    _ = g * μ {ω | Y ω ∈ A} := by
        rw [lintegral_indicator_const hA, Measure.map_apply_of_aemeasurable hY hA]; rfl

/-- The paths `w`, started from `x` at time `k`, which stay in `A` during `[k, k + r]` and visit `J` at least `s` times. -/
def Good (A J : ℕ → Set ℝ) (k r : ℕ) (s : ℝ) : Set (ℝ × (ℕ → ℝ)) :=
  {p | (∀ j ≤ r, p.1 + p.2 j ∈ A (k + j)) ∧ s ≤ ∑ j ∈ range (r + 1), (J (k + j)).indicator (fun _ => (1 : ℝ)) (p.1 + p.2 j)}

theorem measurableSet_good {A J : ℕ → Set ℝ} (hA : ∀ k, MeasurableSet (A k)) (hJ : ∀ k, MeasurableSet (J k)) (k r : ℕ) (s : ℝ) :
    MeasurableSet (Good A J k r s) := by
  have hm : ∀ j, Measurable fun p : ℝ × (ℕ → ℝ) => p.1 + p.2 j := fun j => by fun_prop
  have e : Good A J k r s = {p : ℝ × (ℕ → ℝ) | ∀ j ≤ r, p.1 + p.2 j ∈ A (k + j)} ∩
      {p : ℝ × (ℕ → ℝ) | s ≤ ∑ j ∈ range (r + 1), (J (k + j)).indicator (fun _ => (1 : ℝ)) (p.1 + p.2 j)} := by
    ext; simp [Good]
  rw [e]
  refine MeasurableSet.inter ?_ ?_
  · have : {p : ℝ × (ℕ → ℝ) | ∀ j ≤ r, p.1 + p.2 j ∈ A (k + j)} = ⋂ j, ⋂ (_ : j ≤ r), (fun p => p.1 + p.2 j) ⁻¹' A (k + j) := by
      ext; simp
    rw [this]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => hm j (hA _)
  · refine measurableSet_le measurable_const (Finset.measurable_sum _ fun j _ => ?_)
    exact (measurable_const.indicator (hJ (k + j))).comp (hm j)

theorem indicator_le_one' (J : Set ℝ) (x : ℝ) : J.indicator (fun _ => (1 : ℝ)) x ≤ 1 :=
  Set.indicator_le_self' (fun _ _ => zero_le_one) x |>.trans le_rfl

/-- Restart after `l` steps, of which at most `t` were visits. -/
theorem good_restart {A J : ℕ → Set ℝ} {k r l : ℕ} (hl : l ≤ r) {s t x : ℝ} {w : ℕ → ℝ} (h : (x, w) ∈ Good A J k r s)
    (ht : ∑ j ∈ range l, (J (k + j)).indicator (fun _ => (1 : ℝ)) (x + w j) ≤ t) :
    x + w l ∈ A (k + l) ∧ (x + w l, fun j => w (l + j) - w l) ∈ Good A J (k + l) (r - l) (s - t) := by
  refine ⟨h.1 l hl, fun j hj => ?_, ?_⟩
  · have := h.1 (l + j) (by omega)
    simpa [add_assoc] using this
  · have h2 : s ≤ ∑ j ∈ range (r + 1), (J (k + j)).indicator (fun _ => (1 : ℝ)) (x + w j) := h.2
    have h3 : r + 1 = l + (r - l + 1) := by omega
    rw [h3, sum_range_add] at h2
    have h4 : ∀ j, x + w l + (w (l + j) - w l) = x + w (l + j) := fun j => by ring
    simp only [h4, add_assoc] at h2 ⊢
    linarith

/-- **Iterated trials.** `W` has independent increments. If from every visit at a time `k ≤ T + 1 - 2 L` the process is in the allowed set `A` after `L`
steps with probability at most `exp (-δ)`, then `s` visits without leaving `A` have probability at most `exp (-δ (s / L - 2))`. -/
theorem visit_bound [IsProbabilityMeasure μ] {W : ℕ → Ω → ℝ} (hW : ∀ k, AEMeasurable (W k) μ)
    (hind : ∀ k l, IndepFun (fun ω => W (k + l) ω - W k ω) (fun ω j => W (k + l + j) ω - W (k + l) ω) μ)
    {A J : ℕ → Set ℝ} (hA : ∀ k, MeasurableSet (A k)) (hJ : ∀ k, MeasurableSet (J k)) {T L : ℕ} (hL : 1 ≤ L) {δ : ℝ} (hδ : 0 ≤ δ)
    (hjump : ∀ k, k + 2 * L ≤ T + 1 → ∀ x ∈ J k, μ {ω | x + (W (k + L) ω - W k ω) ∈ A (k + L)} ≤ ENNReal.ofReal (Real.exp (-δ))) :
    ∀ r k, k + r = T → ∀ x s : ℝ, μ {ω | (x, fun j => W (k + j) ω - W k ω) ∈ Good A J k r s} ≤
      ENNReal.ofReal (Real.exp (-(δ * (s / L - 2)))) := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro k hk x s
  rcases le_or_gt s (2 * L) with hs | hs
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
    have : s / L ≤ 2 := (div_le_iff₀ hLpos).2 hs
    nlinarith
  rcases lt_or_ge (r + 1) (2 * L) with hr | hr
  · refine le_trans (le_of_eq ?_) zero_le
    convert measure_empty (μ := μ)
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    have h1 : s ≤ ∑ j ∈ range (r + 1), (1 : ℝ) := h.2.trans (sum_le_sum fun j _ => indicator_le_one' _ _)
    simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at h1
    have h2 : ((r + 1 : ℕ) : ℝ) < ((2 * L : ℕ) : ℝ) := by exact_mod_cast hr
    push_cast at h1 h2
    linarith
  -- one step of length `l`, of which at most `t` times are visits
  have key : ∀ (l : ℕ) (t : ℝ) (g : ℝ≥0∞), 1 ≤ l → l ≤ r →
      (∀ w : ℕ → ℝ, w 0 = 0 → ∑ j ∈ range l, (J (k + j)).indicator (fun _ => (1 : ℝ)) (x + w j) ≤ t) →
      μ {ω | x + (W (k + l) ω - W k ω) ∈ A (k + l)} ≤ g →
      μ {ω | (x, fun j => W (k + j) ω - W k ω) ∈ Good A J k r s} ≤ ENNReal.ofReal (Real.exp (-(δ * ((s - t) / L - 2)))) * g := by
    intro l t g hl1 hlr ht hg
    have hYm : AEMeasurable (fun ω => W (k + l) ω - W k ω) μ := (hW _).sub (hW _)
    have hZm : AEMeasurable (fun ω j => W (k + l + j) ω - W (k + l) ω) μ := AEMeasurable.of_eval fun j => (hW _).sub (hW _)
    have hmA : MeasurableSet {y : ℝ | x + y ∈ A (k + l)} := (measurable_const_add x) (hA _)
    have hmD : MeasurableSet {p : ℝ × (ℕ → ℝ) | (x + p.1, p.2) ∈ Good A J (k + l) (r - l) (s - t)} := by
      have : Measurable fun p : ℝ × (ℕ → ℝ) => (x + p.1, p.2) := by fun_prop
      exact this (measurableSet_good hA hJ _ _ _)
    refine le_trans (measure_mono fun ω hω => ?_) ((indep_bound hYm hZm (hind k l) hmA hmD
      (g := ENNReal.ofReal (Real.exp (-(δ * ((s - t) / L - 2))))) fun y _ => ?_).trans (mul_le_mul_right hg _))
    · have := good_restart hlr hω (ht _ (by simp))
      refine ⟨this.1, ?_⟩
      have h2 := this.2
      simp only [Set.mem_ofPred_eq]
      have h3 : (fun j => W (k + l + j) ω - W (k + l) ω) = fun j => W (k + (l + j)) ω - W k ω - (W (k + l) ω - W k ω) := by
        funext j; rw [add_assoc k l j]; ring
      rw [← h3] at h2
      exact h2
    · exact ih (r - l) (by omega) (k + l) (by omega) (x + y) (s - t)
  by_cases hx : x ∈ J k
  · refine (key L L _ hL (by omega) (fun w _ => ?_) (hjump k (by omega) x hx)).trans (le_of_eq ?_)
    · exact (sum_le_sum fun j _ => indicator_le_one' _ _).trans (by simp)
    · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      field_simp
      ring
  · refine (key 1 0 1 le_rfl (by omega) (fun w hw => ?_) prob_le_one).trans (by simp)
    simp [hw, hx]

end SubcriticalLimit.Br
