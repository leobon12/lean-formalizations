import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic

/-!
# SV-21.9: dyadic binning of the visited labels

Theorem 13.46, paper p. 96, text lines 5076–5082 ("yield a bin of N visited
labels with the same inequalities (13.26)"), the binning proof of (13.26).
Deterministic pigeonhole: if the visited labels carry total unit mass
`Σ s_i ≥ T` and every label in bin `b` has `s_i ≤ 2 q_b S` (dyadic unit classes
`q_b S ≤ s_i ≤ 2 q_b S`), then some bin `b` has `N_b q_b ≥ T/(2 S #bins)`.
With `T ≥ c₀ S` and at most `C_B (log ε⁻¹)^2` bins this is
`N q ≥ v_ε = c_v (log ε⁻¹)^{-2}`.

The covering of the good central time by successful visit intervals, the
spatial coloring and the profile classes that produce the labels and their
total mass are the probabilistic/geometric part of SV-21.9 and are not proved
here.
-/

set_option autoImplicit false
open Finset

namespace PositiveQMetric

/-- **SV-21.9, pigeonhole over bins.** -/
theorem s21_bin_pigeonhole {ι β : Type*} [DecidableEq β] (bins : Finset β)
    (labels : Finset ι) (bin : ι → β) (hbin : ∀ i ∈ labels, bin i ∈ bins)
    (s : ι → ℝ) (q : β → ℝ) {S T : ℝ} (hS : 0 < S) (hne : bins.Nonempty)
    (hs : ∀ i ∈ labels, s i ≤ 2 * q (bin i) * S)
    (htotal : T ≤ ∑ i ∈ labels, s i) :
    ∃ b ∈ bins, T / (2 * S * bins.card) ≤ ((labels.filter (fun i => bin i = b)).card : ℝ) * q b := by
  have hcard : (0 : ℝ) < bins.card := by exact_mod_cast hne.card_pos
  have hfib : ∑ i ∈ labels, s i = ∑ b ∈ bins, ∑ i ∈ labels.filter (fun i => bin i = b), s i :=
    (Finset.sum_fiberwise_of_maps_to hbin s).symm
  have hle : ∑ b ∈ bins, ∑ i ∈ labels.filter (fun i => bin i = b), s i ≤
      ∑ b ∈ bins, ((labels.filter (fun i => bin i = b)).card : ℝ) * (2 * q b * S) := by
    apply Finset.sum_le_sum
    intro b _
    calc ∑ i ∈ labels.filter (fun i => bin i = b), s i
        ≤ ∑ _i ∈ labels.filter (fun i => bin i = b), 2 * q b * S := by
          apply Finset.sum_le_sum
          intro i hi
          obtain ⟨hil, hib⟩ := Finset.mem_filter.mp hi
          rw [← hib]
          exact hs i hil
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have htot : T ≤ ∑ b ∈ bins, ((labels.filter (fun i => bin i = b)).card : ℝ) * (2 * q b * S) :=
    htotal.trans (hfib ▸ hle)
  have hconst : ∑ _b ∈ bins, T / (2 * S * bins.card) * (2 * S) = T := by
    rw [sum_const, nsmul_eq_mul]
    field_simp
  have hsum_le : ∑ b ∈ bins, T / (2 * S * bins.card) * (2 * S) ≤
      ∑ b ∈ bins, ((labels.filter (fun i => bin i = b)).card : ℝ) * q b * (2 * S) := by
    rw [hconst]
    refine htot.trans (le_of_eq ?_)
    apply Finset.sum_congr rfl
    intro b _
    ring
  obtain ⟨b, hb, hineq⟩ := Finset.exists_le_of_sum_le hne hsum_le
  refine ⟨b, hb, ?_⟩
  exact le_of_mul_le_mul_right hineq (by positivity)

/-- With total mass `≥ c₀ S` and at most `B` bins, the selected bin has
`N q ≥ c₀ / (2B)`; for `B ≤ C_B (log ε⁻¹)^2` this is the source's
`v_ε = c_v (log ε⁻¹)^{-2}` with `c_v = c₀/(2 C_B)`. -/
theorem s21_bin_lower_unit {T S c₀ B : ℝ} {nb : ℕ} (hS : 0 < S) (hc₀ : 0 ≤ c₀)
    (hnb : 0 < nb) (hB : (nb : ℝ) ≤ B) (hT : c₀ * S ≤ T) {x : ℝ}
    (hx : T / (2 * S * nb) ≤ x) : c₀ / (2 * B) ≤ x := by
  have hnb' : (0 : ℝ) < nb := by exact_mod_cast hnb
  have hBpos : 0 < B := hnb'.trans_le hB
  refine le_trans ?_ hx
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : c₀ * (2 * S * nb) ≤ c₀ * (2 * S * B) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hc₀
  nlinarith

end PositiveQMetric

#print axioms PositiveQMetric.s21_bin_pigeonhole
#print axioms PositiveQMetric.s21_bin_lower_unit
