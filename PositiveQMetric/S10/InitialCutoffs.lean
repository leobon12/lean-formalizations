import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

/-!
# Absorbing the finitely many initial cutoffs

SV-10.3, paper Lemma 10.1 / (10.1), text lines 1971–1997,
PDF pp. 36–37. Finiteness of each prelimit distance suffices; no
atomlessness of its law is required. The deletion and stopped-path
estimates remain separate premises of this assembly lemma.
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace PositiveQMetric

/-- A finite extended-valued random cost has a positive-probability bound
in any fixed positive normalization. No measurability is needed for this
outer-measure assertion. -/
theorem s10_exists_cheap_event
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℝ≥0∞) (hY : ∀ ω, Y ω ≠ ⊤) {c : ℝ} (hc : 0 < c) :
    ∃ L a : ℝ, 0 < L ∧ 0 < a ∧
      ENNReal.ofReal a ≤ μ {ω | Y ω ≤ ENNReal.ofReal (L * c)} := by
  let events : ℕ → Set Ω := fun n => {ω | Y ω ≤ ENNReal.ofReal (((n : ℝ) + 1) * c)}
  have hcover : ⋃ n, events n = univ := by
    apply eq_univ_of_forall
    intro ω
    obtain ⟨n, hn⟩ := exists_nat_ge ((Y ω).toReal / c)
    apply mem_iUnion.mpr
    refine ⟨n, ?_⟩
    dsimp [events]
    rw [← ENNReal.ofReal_toReal (hY ω)]
    apply ENNReal.ofReal_le_ofReal
    have hd := (div_le_iff₀ hc).mp hn
    nlinarith
  have hμ : μ ≠ 0 := by
    intro h
    have hm := measure_univ (μ := μ)
    rw [h] at hm
    simp at hm
  obtain ⟨n, hn⟩ := exists_pos_measure_of_cover hcover hμ
  refine ⟨(n : ℝ) + 1, (μ (events n)).toReal, by positivity,
    ENNReal.toReal_pos hn.ne' (measure_ne_top μ _), ?_⟩
  rw [ENNReal.ofReal_toReal (measure_ne_top μ _)]

/-- SV-10.3: combine SV-10.1 and SV-10.2 and absorb all initial cutoffs.
The variable `Y n` is the actual distance between the two endpoint cubes
for one fixed admissible radius. -/
theorem s10_cheap_event_all_cutoffs
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : ℕ → Ω → ℝ≥0∞) (hY : ∀ n ω, Y n ω ≠ ⊤)
    (c : ℕ → ℝ) (hc : ∀ n, 0 < c n) (k : ℕ)
    {K : ℝ} (hK : 0 < K) (hdel : ∀ n, k ≤ n → c (n - k) ≤ K * c n)
    (hlarge : ∃ L a : ℝ, 0 < L ∧ 0 < a ∧ ∀ n, k ≤ n →
      ENNReal.ofReal a ≤ μ {ω | Y n ω ≤ ENNReal.ofReal (L * c (n - k))}) :
    ∃ L a : ℝ, 0 < L ∧ 0 < a ∧ ∀ n,
      ENNReal.ofReal a ≤ μ {ω | Y n ω ≤ ENNReal.ofReal (L * c n)} := by
  classical
  obtain ⟨L, a, hL, ha, hlarge⟩ := hlarge
  choose Ls as hLs has hs using fun n => s10_exists_cheap_event μ (Y n) (hY n) (hc n)
  let Lt := max (L * K) ((Finset.range (k + 1)).sup' (by simp) Ls)
  let aTotal := min a ((Finset.range (k + 1)).inf' (by simp) as)
  have hLt : 0 < Lt := (mul_pos hL hK).trans_le (le_max_left _ _)
  have haminpos : 0 < (Finset.range (k + 1)).inf' (by simp) as := by
    obtain ⟨i, _, heq⟩ := Finset.exists_mem_eq_inf' (s := Finset.range (k + 1)) (by simp) as
    rw [heq]
    exact has i
  have hat : 0 < aTotal := lt_min ha haminpos
  refine ⟨Lt, aTotal, hLt, hat, fun n => ?_⟩
  by_cases hn : k ≤ n
  · apply (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans ((hlarge n hn).trans ?_)
    apply measure_mono
    intro ω hω
    apply hω.trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      L * c (n - k) ≤ L * (K * c n) := mul_le_mul_of_nonneg_left (hdel n hn) hL.le
      _ ≤ Lt * c n := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (hc n).le
  · have hmem : n ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
    have hamin : aTotal ≤ as n := (min_le_right _ _).trans (Finset.inf'_le _ hmem)
    have hLmax : Ls n ≤ Lt := (Finset.le_sup' Ls hmem).trans (le_max_right _ _)
    apply (ENNReal.ofReal_le_ofReal hamin).trans ((hs n).trans ?_)
    apply measure_mono
    intro ω hω
    exact hω.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hLmax (hc n).le))

end PositiveQMetric

#print axioms PositiveQMetric.s10_exists_cheap_event
#print axioms PositiveQMetric.s10_cheap_event_all_cutoffs
