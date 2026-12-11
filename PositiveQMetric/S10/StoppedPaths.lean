import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Tactic

/-!
# SV-10.2: stop, localize, and add the independent coarse field (probability part)

Paper, proof of Lemma 10.1, text lines 1976–1988 (PDF pp. 36–37); blueprint step
SV-10.2: for each `0<δ<δ₀` there are `L'_δ, a'_δ > 0` with
`P[D_n(B_{δ/8}(0), B_{δ/8}(e₁); B₂) ≤ L'_δ c_{n-k₀}] ≥ a'_δ` for every `n ≥ k₀`.

This file proves the probabilistic part of the argument, for arbitrary events:
* the cheap source crossing at cutoff `n-k₀` (probability `≥ p₀`, from the lower
  quantile) is covered by the finitely many deterministic patch-pair events
  (`hcover`: first Euclidean displacement `ℓ = 2^{k₀}` of the selected path, start
  patch and direction patch);
* one patch pair carries probability `≥ p₀/N` (pigeonhole for the outer measure;
  no measurability of the patch events is needed);
* the patch event of the source field is dominated in law by the fine event at
  cutoff `n` (`hlaw`: translation, rotation and scaling by `ℓ^{-1}` map the stopped
  path to a cube-to-cube path in `B₂`; the transformed field is the fine part of
  `X_n` in law, by (2.10) and Euclidean invariance);
* the coarse field is added at the cost `e^{ξM}`, outside the event
  `{sup_{B₂} G_{k₀,n} > M}` of probability `≤ p₀/(2N)` (Lemma 2.5 at the fixed
  depth `k₀`, uniform in `n`) (`hadd`).
The patch count `N` is finite and depends only on `δ` (and the fixed geometry);
the bound `N ≤ Cδ^{-2(d-1)}` of the blueprint is not needed for the statement.
The deterministic stopping/transformation geometry and the law identity are the
hypotheses `hcover`, `hlaw`, `hadd`; see the report.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace PositiveQMetric

/-- Pigeonhole for a finite cover by (not necessarily measurable) events, in
`ENNReal` form. -/
theorem s10_pigeonhole_cover {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) (hs : s.Nonempty) (E : ι → Set Ω) {A : Set Ω}
    (hA : A ⊆ ⋃ i ∈ s, E i) :
    ∃ i ∈ s, μ A / s.card ≤ μ (E i) := by
  classical
  by_contra hcon
  push Not at hcon
  have hsum : μ A ≤ ∑ i ∈ s, μ (E i) := (measure_mono hA).trans (measure_biUnion_finset_le s E)
  have hlt : ∑ i ∈ s, μ (E i) < ∑ i ∈ s, μ A / s.card :=
    ENNReal.sum_lt_sum_of_nonempty hs (fun i hi => hcon i hi)
  have hcard : (s.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  have hconst : ∑ _i ∈ s, μ A / s.card = μ A := by
    rw [Finset.sum_const, nsmul_eq_mul, ENNReal.mul_div_cancel hcard (by simp)]
  rw [hconst] at hlt
  exact absurd (hsum.trans_lt hlt) (lt_irrefl _)

/-- **SV-10.2, probability assembly.** For every `n ≥ k₀`, the target event
(the cube-to-cube distance at cutoff `n` is at most `L'_δ c_{n-k₀}`) has
probability at least `p₀/(2N)`, where `N` is the (deterministic, finite) number
of patch pairs. The constants depend on `δ` through `N` only. -/
theorem s10_stopped_patch_event {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (k₀ : ℕ) {p₀ : ℝ≥0∞} (hp₀ : 0 < p₀)
    (Cheap : ℕ → Set Ω) (hCheap : ∀ n, k₀ ≤ n → p₀ ≤ μ (Cheap n))
    (patches : Finset ι) (hne : patches.Nonempty) (Patch : ℕ → ι → Set Ω)
    (hcover : ∀ n, k₀ ≤ n → Cheap n ⊆ ⋃ i ∈ patches, Patch n i)
    (Fine : ℕ → Set Ω) (hlaw : ∀ n i, k₀ ≤ n → i ∈ patches → μ (Patch n i) ≤ μ (Fine n))
    (Big : ℕ → Set Ω) (hBig : ∀ n, k₀ ≤ n → μ (Big n) ≤ p₀ / patches.card / 2)
    (Target : ℕ → Set Ω) (hadd : ∀ n, k₀ ≤ n → Fine n \ Big n ⊆ Target n) :
    ∀ n, k₀ ≤ n → p₀ / patches.card / 2 ≤ μ (Target n) := by
  intro n hn
  obtain ⟨i, hi, hpi⟩ := s10_pigeonhole_cover (μ := μ) patches hne (Patch n) (hcover n hn)
  have hfine : p₀ / patches.card ≤ μ (Fine n) :=
    ((ENNReal.div_le_div_right (hCheap n hn) _).trans hpi).trans (hlaw n i hn hi)
  have hsplit : μ (Fine n) ≤ μ (Target n) + μ (Big n) := by
    calc μ (Fine n) ≤ μ ((Fine n \ Big n) ∪ Big n) :=
          measure_mono (show Fine n ⊆ (Fine n \ Big n) ∪ Big n from fun ω hω => by
            by_cases h : ω ∈ Big n
            · exact Or.inr h
            · exact Or.inl ⟨hω, h⟩)
      _ ≤ μ (Fine n \ Big n) + μ (Big n) := measure_union_le _ _
      _ ≤ μ (Target n) + μ (Big n) := add_le_add (measure_mono (hadd n hn)) le_rfl
  have hhalf : p₀ / patches.card = p₀ / patches.card / 2 + p₀ / patches.card / 2 :=
    (ENNReal.add_halves _).symm
  have hfin : p₀ / patches.card / 2 ≠ ⊤ := by
    have : p₀ ≤ 1 := (hCheap n hn).trans prob_le_one
    refine ENNReal.div_ne_top (ENNReal.div_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top this)
      (by exact_mod_cast hne.card_pos.ne')) (by norm_num)
  have h1 : p₀ / patches.card / 2 + p₀ / patches.card / 2 ≤
      μ (Target n) + p₀ / patches.card / 2 := by
    rw [← hhalf]
    exact hfine.trans (hsplit.trans (add_le_add le_rfl (hBig n hn)))
  exact (ENNReal.add_le_add_iff_right hfin).mp h1

end PositiveQMetric

#print axioms PositiveQMetric.s10_pigeonhole_cover
#print axioms PositiveQMetric.s10_stopped_patch_event
