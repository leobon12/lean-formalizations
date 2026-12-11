import PositiveQMetric.S21.Binning
import PositiveQMetric.S18.CoverSavings
import Mathlib.MeasureTheory.Measure.Regular

/-!
# SV-21.9: visited mass at good central times and the selected bin

Theorem 13.46, paper p. 96, text lines 5076–5082 (SV-21.9 of the blueprint):
"SV-21.2 removes at most `10δS/C` bad time. The central good time still has a
fixed positive fraction of `L`... The common 2.9 environment supplies enough
nested annuli at every good point... Sum covering interval lengths bounded by
`A s_i` and use dyadic binning to obtain `Nq ≥ c_v (log ε⁻¹)^{-2}`."

Deterministic part proved here. Each label `i` has a visit interval
`(α i, β i) ⊆ [0,L]` of length at most `A s_i`. If every good central time
(outside a bad set of outer measure `≤ L/32`) lies in some label's visit
interval, then (inner regularity, finite subcover, three-fold disjoint
selection) a finite set of labels with pairwise disjoint intervals has total
length `> 7L/48`, hence total unit mass `> 7L/(48A)`
(`s21_visited_mass_of_goodTime_cover`); with the bin pigeonhole of
`Binning.lean` some bin has `N q ≥ 7L/(96 A S #bins)`
(`s21_bin_of_goodTime_cover`). With `L ≥ ℓ₀S` and `#bins ≤ C_B (log ε⁻¹)^2`
this is `Nq ≥ v_ε`. The existence of the labels (2.9 environment and the
local profile successes of Proposition 13.42) is not proved here.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open scoped ENNReal

namespace PositiveQMetric

/-- **SV-21.9, disjoint visited mass.** -/
theorem s21_visited_mass_of_goodTime_cover {ι : Type*} [DecidableEq ι] {L : ℝ} (hL : 0 < L)
    (Bad : Set ℝ) (hBad : volume Bad ≤ ENNReal.ofReal (L / 32))
    (α β : ι → ℝ) (hαβ : ∀ i, α i < β i)
    (hcover : ∀ t ∈ Icc (L / 4) (3 * L / 4), t ∉ Bad → ∃ i, α i < t ∧ t < β i) :
    ∃ F : Finset ι, (∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (Icc (α i) (β i)) (Icc (α j) (β j))) ∧
      7 * L / 48 < ∑ i ∈ F, (β i - α i) := by
  classical
  let G : Set ℝ := Icc (L / 4) (3 * L / 4) \ Bad
  let U : Set ℝ := ⋃ i : ι, Ioo (α i) (β i)
  have hUopen : IsOpen U := isOpen_iUnion fun _ => isOpen_Ioo
  have hGU : G ⊆ U := fun t ht => by
    obtain ⟨i, h1, h2⟩ := hcover t ht.1 ht.2
    exact mem_iUnion.mpr ⟨i, h1, h2⟩
  have hUvol : ENNReal.ofReal (15 * L / 32) ≤ volume U := by
    have h1 : volume (Icc (L / 4) (3 * L / 4)) ≤ volume G + volume Bad := by
      calc volume (Icc (L / 4) (3 * L / 4)) ≤ volume (G ∪ Bad) := by
            apply measure_mono
            intro x hx
            by_cases hb : x ∈ Bad
            · exact Or.inr hb
            · exact Or.inl ⟨hx, hb⟩
        _ ≤ volume G + volume Bad := measure_union_le _ _
    rw [Real.volume_Icc] at h1
    have h2 : ENNReal.ofReal (3 * L / 4 - L / 4) ≤ volume U + ENNReal.ofReal (L / 32) :=
      h1.trans (add_le_add (measure_mono hGU) hBad)
    by_contra hlt
    push Not at hlt
    have h3 : volume U + ENNReal.ofReal (L / 32) <
        ENNReal.ofReal (15 * L / 32) + ENNReal.ofReal (L / 32) :=
      ENNReal.add_lt_add_right ENNReal.ofReal_ne_top hlt
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at h3
    have h4 : ENNReal.ofReal (3 * L / 4 - L / 4) = ENNReal.ofReal (15 * L / 32 + L / 32) := by
      congr 1; ring
    rw [h4] at h2
    exact absurd (h2.trans_lt h3) (lt_irrefl _)
  have hlt : ENNReal.ofReal (14 * L / 32) < volume U :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith) |>.trans_le hUvol
  obtain ⟨Kc, hKcU, hKc, hKcvol⟩ := hUopen.exists_lt_isCompact hlt
  obtain ⟨T, hT⟩ := hKc.elim_finite_subcover (fun i : ι => Ioo (α i) (β i))
    (fun _ => isOpen_Ioo) hKcU
  have hcovvol : ENNReal.ofReal (14 * L / 32) < volume (⋃ i ∈ T, Icc (α i) (β i)) := by
    refine hKcvol.trans_le (measure_mono ?_)
    intro x hx
    have := hT hx
    simp only [mem_iUnion] at this ⊢
    obtain ⟨i, hi, hxi⟩ := this
    exact ⟨i, hi, Ioo_subset_Icc_self hxi⟩
  obtain ⟨F, hFT, hdisj, hvol⟩ := exists_disjoint_interval_subfamily α β T
    (fun i _ => (hαβ i).le)
  refine ⟨F, hdisj, ?_⟩
  have h1 := hcovvol.trans_le hvol
  have h2 := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mp h1
  linarith

/-- **SV-21.9, the selected bin.** Each label has a visit interval of length at
most `A s_i`, a bin `bin i` among finitely many, and `s_i ≤ 2 q_b S` in its
bin. Under the good-time cover, some bin `b` has `N_b q_b ≥ 7L/(96 A S #bins)`
counting the labels of a disjoint family. -/
theorem s21_bin_of_goodTime_cover {ι β : Type*} [DecidableEq ι] [DecidableEq β] {L A S : ℝ}
    (hL : 0 < L) (hA : 0 < A) (hS : 0 < S)
    (Bad : Set ℝ) (hBad : volume Bad ≤ ENNReal.ofReal (L / 32))
    (α β' : ι → ℝ) (hαβ : ∀ i, α i < β' i) (s : ι → ℝ) (hlen : ∀ i, β' i - α i ≤ A * s i)
    (bins : Finset β) (hne : bins.Nonempty) (bin : ι → β) (hbin : ∀ i, bin i ∈ bins)
    (q : β → ℝ) (hs : ∀ i, s i ≤ 2 * q (bin i) * S)
    (hcover : ∀ t ∈ Icc (L / 4) (3 * L / 4), t ∉ Bad → ∃ i, α i < t ∧ t < β' i) :
    ∃ F : Finset ι, (∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (Icc (α i) (β' i)) (Icc (α j) (β' j))) ∧
      ∃ b ∈ bins, 7 * L / (48 * A) / (2 * S * bins.card) ≤
        ((F.filter (fun i => bin i = b)).card : ℝ) * q b := by
  obtain ⟨F, hdisj, hsum⟩ := s21_visited_mass_of_goodTime_cover hL Bad hBad α β' hαβ hcover
  have hmass : 7 * L / (48 * A) ≤ ∑ i ∈ F, s i := by
    have h1 : ∑ i ∈ F, (β' i - α i) ≤ ∑ i ∈ F, A * s i := Finset.sum_le_sum fun i _ => hlen i
    rw [← Finset.mul_sum] at h1
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨b, hb, hineq⟩ := s21_bin_pigeonhole bins F bin (fun i _ => hbin i) s q hS hne
    (fun i _ => hs i) hmass
  exact ⟨F, hdisj, b, hb, hineq⟩

end PositiveQMetric

#print axioms PositiveQMetric.s21_visited_mass_of_goodTime_cover
#print axioms PositiveQMetric.s21_bin_of_goodTime_cover
