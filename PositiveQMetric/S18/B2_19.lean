import PositiveQMetric.S18.B2_22
import PositiveQMetric.S18.OutputCount

/-!
# SV-18.19: measurable output events and the weighted many-output count (second backward prover)

Blueprint `SV-18.19`, Proposition 13.31, (13.29)–(13.30), paper text lines
4448–4460 (PDF p. 84):

> At fixed endpoint pair and deterministic bin let `A_Z` be the necessary
> output event for `Z` in the deterministic label universe [...]. These events
> are completed-field measurable by 13.26/A.2/A.9; choose Borel
> representatives once per finite universe. Let `A_m(h)=#{Z:|Z|=m, h∈A_Z}`.
> The actual survivor outputs belong to these events. [...]
> `Σ_(m=⌈κ₁k⌉)^k q^m A_m(h) ≥ c''_k v_ε^k`.

The finite counting (`weighted_output_count_by_size`, forward prover) is
already checked. This file proves:

* `s18b2_exists_borel_representatives` — completed (null-measurable) output
  events have Borel representatives differing inside measurable `h`-null sets,
  chosen once for the whole (finite or countable) universe; this is the data
  `(Ev, N)` consumed by SV-18.22 (`s18b2_output_moment_completed`);
* `s18b2_weighted_output_count_of_survivors` — on one realization, the
  survivor outputs of the allowed inputs belong to the output events, so the
  literal counts `A_m(h) = #{Z ∈ U_m : h ∈ A_Z}` satisfy the weighted lower bound;
* `s18b2_weighted_output_count_input` — PR-SV-18-B's
  `S18WeightedOutputCountInput` from the pointwise survivor structure on the
  macro near-maximal event (one endpoint pair and one bin per realization).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open HigherDimLQGMetric
open scoped ENNReal

namespace PositiveQMetric

/-- SV-18.19, Borel representatives: every completed-field measurable event
(`NullMeasurableSet` for the law of `h`) has a Borel representative that
differs from it only inside a measurable set of `h`-probability zero. One
choice is made for the whole family. -/
theorem s18b2_exists_borel_representatives {d : ℕ} {Ω κ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {h : Ω → Distribution d} (hm : Measurable h)
    (A : κ → Set (Distribution d)) (hA : ∀ i, NullMeasurableSet (A i) (P.map h)) :
    ∃ Ev N : κ → Set (Distribution d), ∀ i, MeasurableSet (Ev i) ∧ MeasurableSet (N i) ∧
      symmDiff (A i) (Ev i) ⊆ N i ∧ P {ω | h ω ∈ N i} = 0 := by
  have key : ∀ i, ∃ Ev N : Set (Distribution d), MeasurableSet Ev ∧ MeasurableSet N ∧
      symmDiff (A i) Ev ⊆ N ∧ P {ω | h ω ∈ N} = 0 := by
    intro i
    obtain ⟨t, hst, htm, hae⟩ := (hA i).exists_measurable_superset_ae_eq
    have hnull : P.map h (symmDiff (A i) t) = 0 := by
      have h1 : symmDiff (A i) t = t \ A i := by
        rw [Set.symmDiff_def, Set.sdiff_eq_empty.mpr hst, Set.empty_union]
      rw [h1]
      exact (ae_eq_set.mp hae).1
    refine ⟨t, toMeasurable (P.map h) (symmDiff (A i) t), htm,
      measurableSet_toMeasurable _ _, subset_toMeasurable _ _, ?_⟩
    have hN : P.map h (toMeasurable (P.map h) (symmDiff (A i) t)) = 0 := by
      rw [measure_toMeasurable]
      exact hnull
    rw [Measure.map_apply hm (measurableSet_toMeasurable _ _)] at hN
    exact hN
  choose Ev N hEv using key
  exact ⟨Ev, N, hEv⟩

open Classical in
/-- SV-18.19, one realization: the `N` labels `s` of a bin, an allowed family
`I` of `k`-subsets with `|I| ≥ c N^k` (SV-18.16), survivor outputs
`out t ⊆ t` with `|out t| ≥ m₀ = ⌈κ₁k⌉` (SV-18.17/18.18) that belong to the
deterministic size-`m` universe `U m` and whose output event holds at `h`
("the actual survivor outputs belong to these events"), and `v ≤ Nq`
((13.26)). Then the literal counts `A_m(h) = #{Z ∈ U m : h ∈ A_Z}` satisfy
`c v^k ≤ Σ_{m=m₀}^k q^m A_m(h)`. -/
theorem s18b2_weighted_output_count_of_survivors {α : Type*} [DecidableEq α]
    {Y : Type*} (g : Y) (U : ℕ → Finset (Finset α)) (Aev : ℕ → Finset α → Set Y)
    (s : Finset α) (I : Finset (Finset α)) (k m₀ : ℕ)
    (hI : I ⊆ s.powersetCard k) (out : Finset α → Finset α)
    (hout : ∀ t ∈ I, out t ⊆ t) (hmin : ∀ t ∈ I, m₀ ≤ (out t).card)
    (hU : ∀ t ∈ I, out t ∈ U (out t).card) (hev : ∀ t ∈ I, g ∈ Aev (out t).card (out t))
    {q v c : ℝ} (hq : 0 ≤ q) (hv : 0 < v) (hv1 : v ≤ 1)
    (hunit : v ≤ (s.card : ℝ) * q) (hN : 0 < s.card)
    (hlarge : c * (s.card : ℝ) ^ k ≤ I.card) :
    c * v ^ k ≤ ∑ m ∈ Finset.Icc m₀ k,
      q ^ m * (((U m).filter (fun Z => g ∈ Aev m Z)).card : ℝ) := by
  refine (weighted_output_count_by_size s I k m₀ hI out hout hmin hq hv hv1 hunit hN
    hlarge).trans (Finset.sum_le_sum fun m _ => ?_)
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq m)
  have hsub : (I.image out).filter (fun o => o.card = m) ⊆
      (U m).filter (fun Z => g ∈ Aev m Z) := by
    intro o ho
    obtain ⟨ho, hom⟩ := Finset.mem_filter.mp ho
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ho
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · have := hU t ht
      rwa [hom] at this
    · have := hev t ht
      rwa [hom] at this
  exact_mod_cast Finset.card_le_card hsub

open Classical in
/-- SV-18.19 → PR-SV-18-B's `S18WeightedOutputCountInput`: if on every
realization of the macro near-maximal event (with the common environment)
some deterministic endpoint pair `e` and bin `b` carry the survivor structure
of `s18b2_weighted_output_count_of_survivors` (labels, allowed inputs,
survivors in the output events, `v ≤ N q_b`), then the weighted count bound
holds for the literal counts `A e b m ω = #{Z ∈ U e b m : h ω ∈ Aev e b m Z}`. -/
theorem s18b2_weighted_output_count_input {d : ℕ} {Ω ι β α : Type*} [DecidableEq α]
    (h : Ω → Distribution d) (event : Set Ω) (menu : Finset ι) (bins : Finset β)
    (U : ι → β → ℕ → Finset (Finset α))
    (Aev : ι → β → ℕ → Finset α → Set (Distribution d)) (q : β → ℝ)
    (r k : ℕ) {c v : ℝ} (hv : 0 < v) (hv1 : v ≤ 1)
    (hsurv : ∀ ω ∈ event, ∃ e ∈ menu, ∃ b ∈ bins, 0 ≤ q b ∧
      ∃ (s : Finset α) (I : Finset (Finset α)) (out : Finset α → Finset α),
        I ⊆ s.powersetCard k ∧ (∀ t ∈ I, out t ⊆ t) ∧ (∀ t ∈ I, r ≤ (out t).card) ∧
        (∀ t ∈ I, out t ∈ U e b (out t).card) ∧
        (∀ t ∈ I, h ω ∈ Aev e b (out t).card (out t)) ∧
        v ≤ (s.card : ℝ) * q b ∧ 0 < s.card ∧ c * (s.card : ℝ) ^ k ≤ I.card) :
    S18WeightedOutputCountInput event menu bins
      (fun e b m ω => (((U e b m).filter (fun Z => h ω ∈ Aev e b m Z)).card : ℝ))
      q r k c v := by
  intro ω hω
  obtain ⟨e, he, b, hb, hq, s, I, out, hI, hout, hmin, hU, hev, hunit, hN, hlarge⟩ :=
    hsurv ω hω
  exact ⟨e, he, b, hb, s18b2_weighted_output_count_of_survivors (h ω) (U e b) (Aev e b)
    s I k r hI out hout hmin hU hev hq hv hv1 hunit hN hlarge⟩

end PositiveQMetric

#print axioms PositiveQMetric.s18b2_exists_borel_representatives
#print axioms PositiveQMetric.s18b2_weighted_output_count_of_survivors
#print axioms PositiveQMetric.s18b2_weighted_output_count_input
