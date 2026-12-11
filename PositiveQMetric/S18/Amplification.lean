import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# SV-18.11: amplification of a uniform strict witness in trial boxes

Lemma 13.28, amplification part, paper text lines 4120–4140 (PDF p. 78),
blueprint SV-18.11: "Choose `n` trials so `(1-q'/2)^n < ζ/4` … These fine
events depend on disjoint enlarged noise footprints … Restore coarse fields;
on the small-oscillation event the protected mark retains a strict reserve.
Union-bound restoration failures."

This file proves the probabilistic core on abstract events of one
probability space:

* `F i` — the relaxed fine-field witness in trial box `i`, probability
  `≥ p` (`p = q'/2`, from the full-field witness at the **trial radius** by
  uniform Weyl comparison), jointly independent (`iIndepSet`: whole two-metric
  fine blocks on disjoint footprints, SV-12.16 per XR-F05);
* `O i` — small coarse oscillation in box `i`, failure `≤ ζ/(4n)` (Lemma 2.5);
* `M i ⊇ F i ∩ O i` — the protected mark after coarse restoration.

`protected_mark_amplification`: no box carries a mark with probability
`≤ (1-p)^n + ζ/4 ≤ ζ/2`. The XR-F04 gate is respected: the witness
probability `p` is a hypothesis **at the trial radius**, not inferred from
enhanced compactness.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PositiveQMetric

/-- Enough independent trials make the probability of no success small. -/
theorem exists_trials {p ζ : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hζ : 0 < ζ) :
    ∃ n : ℕ, 0 < n ∧ (1 - p) ^ n < ζ / 4 := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ζ / 4)
    (by linarith : 1 - p < 1)
  exact ⟨n + 1, Nat.succ_pos n, lt_of_le_of_lt
    (pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.le_succ n)) hn⟩

/-- All `n` independent trials fail with probability `≤ (1-p)^n`. -/
theorem independent_trials_fail_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (F : Fin n → Set Ω) (hF : ∀ i, MeasurableSet (F i))
    (hind : iIndepSet F P) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hFp : ∀ i, ENNReal.ofReal p ≤ P (F i)) :
    P (⋂ i, (F i)ᶜ) ≤ ENNReal.ofReal ((1 - p) ^ n) := by
  have hi : iIndep (fun i => MeasurableSpace.generateFrom {F i}) P := hind
  rw [hi.meas_iInter (fun i => (MeasurableSpace.measurableSet_generateFrom
    (Set.mem_singleton (F i))).compl)]
  have hterm : ∀ i, P (F i)ᶜ ≤ ENNReal.ofReal (1 - p) := by
    intro i
    rw [prob_compl_eq_one_sub (hF i), ENNReal.ofReal_sub 1 hp0, ENNReal.ofReal_one]
    exact tsub_le_tsub_left (hFp i) 1
  calc ∏ i, P (F i)ᶜ ≤ ∏ _i : Fin n, ENNReal.ofReal (1 - p) :=
        Finset.prod_le_prod' fun i _ => hterm i
    _ = ENNReal.ofReal ((1 - p) ^ n) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ENNReal.ofReal_pow (by linarith)]

/-- SV-18.11, probabilistic core: with independent fine witnesses of
probability `≥ p` and coarse failures `≤ ζ/(4n)`, some trial box carries a
protected mark except with probability `≤ ζ/2`. -/
theorem protected_mark_amplification {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) (F O M : Fin n → Set Ω)
    (hF : ∀ i, MeasurableSet (F i)) (hind : iIndepSet F P) {p ζ : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hζ : 0 < ζ) (hFp : ∀ i, ENNReal.ofReal p ≤ P (F i))
    (hO : ∀ i, P (O i)ᶜ ≤ ENNReal.ofReal (ζ / (4 * n)))
    (hFOM : ∀ i, F i ∩ O i ⊆ M i) (htrials : (1 - p) ^ n ≤ ζ / 4) :
    P (⋂ i, (M i)ᶜ) ≤ ENNReal.ofReal (ζ / 2) := by
  have hincl : (⋂ i, (M i)ᶜ) ⊆ (⋂ i, (F i)ᶜ) ∪ ⋃ i, (O i)ᶜ := by
    intro ω hω
    by_cases hall : ∀ i, ω ∉ F i
    · left; exact Set.mem_iInter.mpr hall
    · right
      push Not at hall
      obtain ⟨i, hi⟩ := hall
      refine Set.mem_iUnion.mpr ⟨i, fun hOi => ?_⟩
      exact (Set.mem_iInter.mp hω i) (hFOM i ⟨hi, hOi⟩)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  calc P (⋂ i, (M i)ᶜ) ≤ P ((⋂ i, (F i)ᶜ) ∪ ⋃ i, (O i)ᶜ) := measure_mono hincl
    _ ≤ P (⋂ i, (F i)ᶜ) + P (⋃ i, (O i)ᶜ) := measure_union_le _ _
    _ ≤ ENNReal.ofReal ((1 - p) ^ n) + ∑ i, P (O i)ᶜ :=
        add_le_add (independent_trials_fail_le P F hF hind hp0 hp1 hFp)
          (measure_iUnion_fintype_le P _)
    _ ≤ ENNReal.ofReal (ζ / 4) + ∑ _i : Fin n, ENNReal.ofReal (ζ / (4 * n)) :=
        add_le_add (ENNReal.ofReal_le_ofReal htrials) (Finset.sum_le_sum fun i _ => hO i)
    _ = ENNReal.ofReal (ζ / 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        field_simp
        ring

end PositiveQMetric

#print axioms PositiveQMetric.exists_trials
#print axioms PositiveQMetric.independent_trials_fail_le
#print axioms PositiveQMetric.protected_mark_amplification
