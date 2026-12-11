import Mathlib.Probability.Martingale.BorelCantelli
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Conditional Borel–Cantelli, and divergence of sums of conditionally exponential variables

This file is **generic probability theory on a filtered probability space**: no graphs, no
conductances, nothing from any particular paper.  It supplies the two inputs that Lemma 3.11 of
Gwynne–Sung (arXiv:2506.18827) needs, packaged so that they can be applied directly.

## What Mathlib already has

`MeasureTheory.ae_mem_limsup_atTop_iff` **is** the conditional (Lévy) Borel–Cantelli lemma, and
it is an *iff*, so it covers both directions at once: for a filtration `ℱ : Filtration ℕ m0`, a
finite measure `μ` and sets `s` with `s n ∈ ℱ n`,

```
∀ᵐ ω ∂μ, ω ∈ limsup s atTop ↔
  Tendsto (fun n => ∑ k ∈ Finset.range n, (μ[(s (k + 1)).indicator (1 : Ω → ℝ) | ℱ k]) ω)
    atTop atTop
```

So *nothing here reproves the martingale argument*.  What Mathlib does not provide is the usable
packaging, and that is what §1 supplies:

* the events are indexed there so that `s n ∈ ℱ n` while the conditional probabilities are taken
  one step earlier; in applications one has events `A n ∈ ℱ (n + 1)` and the conditional
  probabilities `μ[1_{A n} | ℱ n]`, which needs a one-step re-indexing;
* the conclusion is phrased as membership in a `limsup` rather than as "infinitely many of the
  `A n` occur";
* the divergence hypothesis is phrased as divergence of the partial sums rather than as
  `∑ = ∞`, and there is no convenient sufficient condition for it.

## Main results

§1 (conditional Borel–Cantelli, packaged):

* `ae_frequently_iff_tendsto_sum_condExp` — the packaged two-sided statement;
* `ae_frequently_of_tendsto_sum_condExp`, `ae_infinite_setOf_mem_of_tendsto_sum_condExp` —
  the divergent half;
* `ae_frequently_of_tsum_ofReal_condExp_eq_top` — the divergent half with the hypothesis in the
  form `∑' k, P(A k | ℱ k) = ∞` in `ℝ≥0∞`;
* `ae_frequently_of_condExp_ge`, `ae_infinite_setOf_mem_of_condExp_ge` — the divergent half from
  a *uniform* lower bound `P(A n | ℱ n) ≥ ε > 0`, which is the form the application needs;
* `ae_eventually_notMem_of_summable_condExp` — the convergent half.

§2 (divergence of a sum of conditionally exponential variables):

* `ae_tsum_ofReal_eq_top_of_condExp_exceed_ge`, `ae_not_summable_of_condExp_exceed_ge`,
  `ae_tendsto_sum_atTop_of_condExp_exceed_ge` — the core statements, from a uniform lower bound
  on `P(L n > 1 | ℱ n)`;
* `ae_tsum_ofReal_eq_top_of_condExp_exponential`,
  `ae_tendsto_sum_atTop_of_condExp_exponential` — the payoff: if `L n ≥ 0` is adapted to
  `ℱ (· + 1)` and `P(L n > u | ℱ n) = exp (-(c * u))` for every `u ≥ 0` and a fixed `c > 0`,
  then a.s. `∑ n, L n = ∞`.  This rules out accumulation of sojourn times.

Throughout, the conditional probability of an event `A` given `ℱ n` is spelled exactly as
Mathlib spells it, namely `μ[A.indicator (1 : Ω → ℝ) | ℱ n]`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace ReflectedWalk
namespace CondBorelCantelli

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}

/-! ### Re-indexing

`MeasureTheory.ae_mem_limsup_atTop_iff` takes events `s n ∈ ℱ n` and forms the conditional
probabilities `μ[1_{s (k+1)} | ℱ k]`.  We want events `A n ∈ ℱ (n + 1)` and the conditional
probabilities `μ[1_{A n} | ℱ n]`, so we shift `A` up by one index and pad with `∅`. -/

/-- `A` shifted up by one index and padded with `∅` at index `0`. -/
private def shiftSets (A : ℕ → Set Ω) : ℕ → Set Ω
  | 0 => ∅
  | k + 1 => A k

@[simp] private lemma shiftSets_zero (A : ℕ → Set Ω) : shiftSets A 0 = (∅ : Set Ω) := rfl

@[simp] private lemma shiftSets_succ (A : ℕ → Set Ω) (k : ℕ) : shiftSets A (k + 1) = A k := rfl

private lemma frequently_shiftSets_iff (A : ℕ → Set Ω) (ω : Ω) :
    (∃ᶠ n in atTop, ω ∈ shiftSets A n) ↔ ∃ᶠ n in atTop, ω ∈ A n := by
  simp only [Filter.frequently_atTop]
  refine ⟨fun h a => ?_, fun h a => ?_⟩
  · obtain ⟨b, hb, hmem⟩ := h (a + 1)
    cases b with
    | zero => exact absurd hb (Nat.not_succ_le_zero a)
    | succ k => exact ⟨k, Nat.le_of_succ_le_succ hb, hmem⟩
  · obtain ⟨b, hb, hmem⟩ := h a
    exact ⟨b + 1, hb.trans (Nat.le_succ b), hmem⟩

/-! ### §1 The conditional Borel–Cantelli lemma, packaged -/

/-- Every conditional probability is almost surely nonnegative.  (Routine, but needed to pass
between the three shapes of the divergence hypothesis.) -/
lemma ae_forall_condExp_indicator_nonneg (μ : Measure Ω) (ℱ : Filtration ℕ m0)
    (A : ℕ → Set Ω) :
    ∀ᵐ ω ∂μ, ∀ k, 0 ≤ (μ[(A k).indicator (1 : Ω → ℝ) | ℱ k]) ω := by
  refine ae_all_iff.2 fun k => ?_
  have h0 : (0 : Ω → ℝ) ≤ᵐ[μ] (A k).indicator (1 : Ω → ℝ) :=
    Eventually.of_forall fun ω => Set.indicator_nonneg (fun _ _ => zero_le_one) ω
  filter_upwards [condExp_nonneg (m := ℱ k) h0] with ω hω
  simpa using hω

/-- **Conditional (Lévy) Borel–Cantelli lemma, packaged.**  Let `ℱ` be a filtration on a finite
measure space and let `A n` be an event measurable with respect to `ℱ (n + 1)`.  Then almost
surely, infinitely many of the `A n` occur if and only if the conditional probabilities
`P(A k | ℱ k)` have divergent partial sums.

This is `MeasureTheory.ae_mem_limsup_atTop_iff` re-indexed (`A n ∈ ℱ (n + 1)` rather than
`s n ∈ ℱ n`) and with `limsup` membership spelled out as "infinitely often". -/
theorem ae_frequently_iff_tendsto_sum_condExp [IsFiniteMeasure μ] {A : ℕ → Set Ω}
    (hA : ∀ n, MeasurableSet[ℱ (n + 1)] (A n)) :
    ∀ᵐ ω ∂μ, (∃ᶠ n in atTop, ω ∈ A n) ↔
      Tendsto (fun n => ∑ k ∈ Finset.range n,
        (μ[(A k).indicator (1 : Ω → ℝ) | ℱ k]) ω) atTop atTop := by
  have hs : ∀ n, MeasurableSet[ℱ n] (shiftSets A n) := by
    intro n
    cases n with
    | zero => exact @MeasurableSet.empty Ω (ℱ 0)
    | succ k => exact hA k
  filter_upwards [ae_mem_limsup_atTop_iff (ℱ := ℱ) μ hs] with ω hω
  have h1 : (ω ∈ limsup (shiftSets A) atTop) ↔ (∃ᶠ n in atTop, ω ∈ shiftSets A n) :=
    Filter.mem_limsup_iff_frequently_mem
  rw [← frequently_shiftSets_iff A ω, ← h1]
  simpa only [shiftSets_succ] using hω

/-- **Conditional Borel–Cantelli, divergent half.** -/
theorem ae_frequently_of_tendsto_sum_condExp [IsFiniteMeasure μ] {A : ℕ → Set Ω}
    (hA : ∀ n, MeasurableSet[ℱ (n + 1)] (A n))
    (hdiv : ∀ᵐ ω ∂μ, Tendsto (fun n => ∑ k ∈ Finset.range n,
      (μ[(A k).indicator (1 : Ω → ℝ) | ℱ k]) ω) atTop atTop) :
    ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, ω ∈ A n := by
  filter_upwards [ae_frequently_iff_tendsto_sum_condExp hA, hdiv] with ω hω hdivω
  exact hω.mpr hdivω

/-- **Conditional Borel–Cantelli, divergent half**, in the form "the set of indices `n` with
`ω ∈ A n` is infinite". -/
theorem ae_infinite_setOf_mem_of_tendsto_sum_condExp [IsFiniteMeasure μ] {A : ℕ → Set Ω}
    (hA : ∀ n, MeasurableSet[ℱ (n + 1)] (A n))
    (hdiv : ∀ᵐ ω ∂μ, Tendsto (fun n => ∑ k ∈ Finset.range n,
      (μ[(A k).indicator (1 : Ω → ℝ) | ℱ k]) ω) atTop atTop) :
    ∀ᵐ ω ∂μ, {n | ω ∈ A n}.Infinite := by
  filter_upwards [ae_frequently_of_tendsto_sum_condExp hA hdiv] with ω hω
  exact Nat.frequently_atTop_iff_infinite.mp hω

/-- Divergence of a series of nonnegative reals, from `∑' = ∞` in `ℝ≥0∞`. -/
private lemma tendsto_sum_atTop_of_tsum_ofReal_eq_top {g : ℕ → ℝ} (hg : ∀ n, 0 ≤ g n)
    (h : ∑' n, ENNReal.ofReal (g n) = ⊤) :
    Tendsto (fun n => ∑ k ∈ Finset.range n, g k) atTop atTop := by
  rw [← not_summable_iff_tendsto_nat_atTop_of_nonneg hg]
  intro hs
  rw [← ENNReal.ofReal_tsum_of_nonneg hg hs] at h
  exact ENNReal.ofReal_ne_top h

/-- **Conditional Borel–Cantelli, divergent half**, with the divergence hypothesis in the
`ℝ≥0∞`-valued form `∑' k, P(A k | ℱ k) = ∞`. -/
theorem ae_frequently_of_tsum_ofReal_condExp_eq_top [IsFiniteMeasure μ] {A : ℕ → Set Ω}
    (hA : ∀ n, MeasurableSet[ℱ (n + 1)] (A n))
    (hdiv : ∀ᵐ ω ∂μ,
      ∑' k, ENNReal.ofReal ((μ[(A k).indicator (1 : Ω → ℝ) | ℱ k]) ω) = ⊤) :
    ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, ω ∈ A n := by
  refine ae_frequently_of_tendsto_sum_condExp hA ?_
  filter_upwards [hdiv, ae_forall_condExp_indicator_nonneg μ ℱ A] with ω hdivω hnnω
  exact tendsto_sum_atTop_of_tsum_ofReal_eq_top hnnω hdivω

/-- **Conditional Borel–Cantelli from a uniform lower bound.**  If each conditional probability
`P(A n | ℱ n)` is almost surely at least a fixed `ε > 0`, then almost surely infinitely many of
the `A n` occur.

This is the form the application needs: the conditional probabilities are the *constant*
`exp (-c) > 0`. -/
theorem ae_frequently_of_condExp_ge [IsFiniteMeasure μ] {A : ℕ → Set Ω} {ε : ℝ} (hε : 0 < ε)
    (hA : ∀ n, MeasurableSet[ℱ (n + 1)] (A n))
    (hge : ∀ n, ∀ᵐ ω ∂μ, ε ≤ (μ[(A n).indicator (1 : Ω → ℝ) | ℱ n]) ω) :
    ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, ω ∈ A n := by
  refine ae_frequently_of_tendsto_sum_condExp hA ?_
  filter_upwards [ae_all_iff.2 hge] with ω hω
  refine tendsto_atTop_mono (fun n => ?_) (tendsto_natCast_atTop_atTop.atTop_mul_const hε)
  calc (n : ℝ) * ε = ∑ _k ∈ Finset.range n, ε := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ∑ k ∈ Finset.range n, (μ[(A k).indicator (1 : Ω → ℝ) | ℱ k]) ω :=
        Finset.sum_le_sum fun k _ => hω k

/-- `ae_frequently_of_condExp_ge` in the form "the set of indices `n` with `ω ∈ A n` is
infinite". -/
theorem ae_infinite_setOf_mem_of_condExp_ge [IsFiniteMeasure μ] {A : ℕ → Set Ω} {ε : ℝ}
    (hε : 0 < ε) (hA : ∀ n, MeasurableSet[ℱ (n + 1)] (A n))
    (hge : ∀ n, ∀ᵐ ω ∂μ, ε ≤ (μ[(A n).indicator (1 : Ω → ℝ) | ℱ n]) ω) :
    ∀ᵐ ω ∂μ, {n | ω ∈ A n}.Infinite := by
  filter_upwards [ae_frequently_of_condExp_ge hε hA hge] with ω hω
  exact Nat.frequently_atTop_iff_infinite.mp hω

/-- **Conditional Borel–Cantelli, convergent half.**  If the conditional probabilities
`P(A k | ℱ k)` are almost surely summable, then almost surely only finitely many of the `A n`
occur (phrased as: eventually `ω ∉ A n`). -/
theorem ae_eventually_notMem_of_summable_condExp [IsFiniteMeasure μ] {A : ℕ → Set Ω}
    (hA : ∀ n, MeasurableSet[ℱ (n + 1)] (A n))
    (hsum : ∀ᵐ ω ∂μ, Summable fun k => (μ[(A k).indicator (1 : Ω → ℝ) | ℱ k]) ω) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω ∉ A n := by
  filter_upwards [ae_frequently_iff_tendsto_sum_condExp hA, hsum,
    ae_forall_condExp_indicator_nonneg μ ℱ A] with ω hω hsumω hnnω
  refine Filter.not_frequently.mp fun hfreq => ?_
  exact (summable_iff_not_tendsto_nat_atTop_of_nonneg hnnω).mp hsumω (hω.mp hfreq)

/-! ### §1b From the measure level to conditional expectations

A conditional probability computation carried out at the level of measures — "for every event `B`
in the conditioning σ-algebra, `P(B ∩ A) = p · P(B)`", which is what a Fubini or Markov-property
argument produces — says exactly that `P(A | m) = p` almost surely.  Mathlib's uniqueness lemma
`MeasureTheory.ae_eq_condExp_of_forall_setIntegral_eq` gives this; the bookkeeping between
`μ (B ∩ A)` in `ℝ≥0∞` and `∫ x in B, 1_A x ∂μ` in `ℝ` is done once here. -/

/-- **A constant conditional probability, from the measure-level identity.**  If
`μ (B ∩ A) = p · μ B` for every `m`-measurable `B`, then `P(A | m) = p` almost surely. -/
lemma ae_condExp_indicator_eq_const_of_forall_measure_inter_eq [IsFiniteMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ m0) {A : Set Ω} (hA : MeasurableSet[m0] A) {p : ℝ}
    (hp : 0 ≤ p) (h : ∀ B, MeasurableSet[m] B → μ (B ∩ A) = ENNReal.ofReal p * μ B) :
    ∀ᵐ ω ∂μ, (μ[A.indicator (1 : Ω → ℝ) | m]) ω = p := by
  have hfint : Integrable (A.indicator (1 : Ω → ℝ)) μ :=
    IntegrableOn.integrable_indicator (integrable_const 1) hA
  have key : (fun _ : Ω => p) =ᵐ[μ] μ[A.indicator (1 : Ω → ℝ) | m] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hm hfint
      (fun B _ _ => (integrable_const p).integrableOn) (fun B hB _ => ?_)
      (stronglyMeasurable_const : StronglyMeasurable[m] fun _ : Ω => p).aestronglyMeasurable
    show ∫ _x in B, p ∂μ = ∫ x in B, A.indicator (1 : Ω → ℝ) x ∂μ
    have h1 : ∫ _x in B, p ∂μ = μ.real B * p := by rw [setIntegral_const, smul_eq_mul]
    have h2 : ∫ x in B, A.indicator (1 : Ω → ℝ) x ∂μ = μ.real (B ∩ A) := by
      rw [integral_indicator_one hA, measureReal_restrict_apply hA, Set.inter_comm]
    have h3 : μ.real (B ∩ A) = p * μ.real B := by
      simp only [measureReal_def, h B hB, ENNReal.toReal_mul, ENNReal.toReal_ofReal hp]
    rw [h1, h2, h3]
    ring
  filter_upwards [key] with ω hω
  exact hω.symm

/-! ### §2 Divergence of a sum of conditionally exponential variables

Given nonnegative `L n` adapted to `ℱ (· + 1)` whose conditional tail given `ℱ n` is
exponential with a fixed rate `c`, the series `∑ n, L n` diverges almost surely.  The reduction
is to §1 through the threshold events `{L n > 1}`, whose conditional probabilities are the
*constant* `exp (-c) > 0`, so the conditional Borel–Cantelli series diverges trivially. -/

section Divergence

variable {L : ℕ → Ω → ℝ}

/-- A threshold event of an `ℱ (n + 1)`-measurable variable is `ℱ (n + 1)`-measurable. -/
lemma measurableSet_exceed {n : ℕ} (h : Measurable[ℱ (n + 1)] (L n)) (u : ℝ) :
    MeasurableSet[ℱ (n + 1)] {ω | u < L n ω} := by
  have he : {ω | u < L n ω} = L n ⁻¹' Set.Ioi u := rfl
  rw [he]
  exact h measurableSet_Ioi

/-- **Core divergence statement.**  If for each `n` the conditional probability that `L n`
exceeds `1` is almost surely at least a fixed `ε > 0`, then almost surely `∑ n, L n = ∞`.

Stated in `ℝ≥0∞` through `ENNReal.ofReal`, which needs no sign assumption on `L`. -/
theorem ae_tsum_ofReal_eq_top_of_condExp_exceed_ge [IsFiniteMeasure μ] {ε : ℝ} (hε : 0 < ε)
    (hmeas : ∀ n, MeasurableSet[ℱ (n + 1)] {ω | 1 < L n ω})
    (hge : ∀ n, ∀ᵐ ω ∂μ, ε ≤ (μ[({ω | 1 < L n ω}).indicator (1 : Ω → ℝ) | ℱ n]) ω) :
    ∀ᵐ ω ∂μ, ∑' n, ENNReal.ofReal (L n ω) = ⊤ := by
  filter_upwards [ae_infinite_setOf_mem_of_condExp_ge hε hmeas hge] with ω hinf
  have hinf' : {n | (1 : ℝ≥0∞) ≤ ENNReal.ofReal (L n ω)}.Infinite := by
    refine Set.Infinite.mono (fun n hn => ?_) hinf
    have hn' : (1 : ℝ) < L n ω := hn
    calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal (L n ω) := ENNReal.ofReal_le_ofReal hn'.le
  by_contra htop
  exact hinf' (ENNReal.finite_const_le_of_tsum_ne_top htop one_ne_zero)

/-- `ae_tsum_ofReal_eq_top_of_condExp_exceed_ge` as non-summability of `L`. -/
theorem ae_not_summable_of_condExp_exceed_ge [IsFiniteMeasure μ] {ε : ℝ} (hε : 0 < ε)
    (hmeas : ∀ n, MeasurableSet[ℱ (n + 1)] {ω | 1 < L n ω})
    (hnonneg : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ L n ω)
    (hge : ∀ n, ∀ᵐ ω ∂μ, ε ≤ (μ[({ω | 1 < L n ω}).indicator (1 : Ω → ℝ) | ℱ n]) ω) :
    ∀ᵐ ω ∂μ, ¬ Summable fun n => L n ω := by
  filter_upwards [ae_tsum_ofReal_eq_top_of_condExp_exceed_ge hε hmeas hge,
    ae_all_iff.2 hnonneg] with ω htop hnn hs
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hs] at htop
  exact ENNReal.ofReal_ne_top htop

/-- `ae_tsum_ofReal_eq_top_of_condExp_exceed_ge` as divergence of the partial sums of `L`. -/
theorem ae_tendsto_sum_atTop_of_condExp_exceed_ge [IsFiniteMeasure μ] {ε : ℝ} (hε : 0 < ε)
    (hmeas : ∀ n, MeasurableSet[ℱ (n + 1)] {ω | 1 < L n ω})
    (hnonneg : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ L n ω)
    (hge : ∀ n, ∀ᵐ ω ∂μ, ε ≤ (μ[({ω | 1 < L n ω}).indicator (1 : Ω → ℝ) | ℱ n]) ω) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => ∑ k ∈ Finset.range n, L k ω) atTop atTop := by
  filter_upwards [ae_not_summable_of_condExp_exceed_ge hε hmeas hnonneg hge,
    ae_all_iff.2 hnonneg] with ω hns hnn
  exact (not_summable_iff_tendsto_nat_atTop_of_nonneg hnn).mp hns

/-- **Divergence of a sum of conditionally exponential variables** (in `ℝ≥0∞`).

Let `L n` be adapted to `ℱ (· + 1)` and suppose that for a fixed rate `c` the conditional tail
of `L n` given `ℱ n` is exponential, `P(L n > u | ℱ n) = exp (-(c * u))` for every `u ≥ 0`.
Then almost surely `∑ n, L n = ∞`.

Only the value `u = 1` of the hypothesis is used, and no positivity of `c` is needed (nor any
sign assumption on `L`): `exp (-(c * 1)) > 0` for every real `c`. -/
theorem ae_tsum_ofReal_eq_top_of_condExp_exponential [IsFiniteMeasure μ] {c : ℝ}
    (hadapt : ∀ n, Measurable[ℱ (n + 1)] (L n))
    (hexp : ∀ (n : ℕ) (u : ℝ), 0 ≤ u → ∀ᵐ ω ∂μ,
      (μ[({ω | u < L n ω}).indicator (1 : Ω → ℝ) | ℱ n]) ω = Real.exp (-(c * u))) :
    ∀ᵐ ω ∂μ, ∑' n, ENNReal.ofReal (L n ω) = ⊤ := by
  refine ae_tsum_ofReal_eq_top_of_condExp_exceed_ge (ε := Real.exp (-(c * 1)))
    (Real.exp_pos _) (fun n => measurableSet_exceed (hadapt n) 1) fun n => ?_
  filter_upwards [hexp n 1 zero_le_one] with ω hω
  exact hω.ge

/-- **Divergence of a sum of conditionally exponential variables**, as non-summability. -/
theorem ae_not_summable_of_condExp_exponential [IsFiniteMeasure μ] {c : ℝ}
    (hadapt : ∀ n, Measurable[ℱ (n + 1)] (L n))
    (hnonneg : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ L n ω)
    (hexp : ∀ (n : ℕ) (u : ℝ), 0 ≤ u → ∀ᵐ ω ∂μ,
      (μ[({ω | u < L n ω}).indicator (1 : Ω → ℝ) | ℱ n]) ω = Real.exp (-(c * u))) :
    ∀ᵐ ω ∂μ, ¬ Summable fun n => L n ω := by
  filter_upwards [ae_tsum_ofReal_eq_top_of_condExp_exponential hadapt hexp,
    ae_all_iff.2 hnonneg] with ω htop hnn hs
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hs] at htop
  exact ENNReal.ofReal_ne_top htop

/-- **Divergence of a sum of conditionally exponential variables**, as divergence of the partial
sums — the form that rules out accumulation of sojourn times. -/
theorem ae_tendsto_sum_atTop_of_condExp_exponential [IsFiniteMeasure μ] {c : ℝ}
    (hadapt : ∀ n, Measurable[ℱ (n + 1)] (L n))
    (hnonneg : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ L n ω)
    (hexp : ∀ (n : ℕ) (u : ℝ), 0 ≤ u → ∀ᵐ ω ∂μ,
      (μ[({ω | u < L n ω}).indicator (1 : Ω → ℝ) | ℱ n]) ω = Real.exp (-(c * u))) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => ∑ k ∈ Finset.range n, L k ω) atTop atTop := by
  filter_upwards [ae_not_summable_of_condExp_exponential hadapt hnonneg hexp,
    ae_all_iff.2 hnonneg] with ω hns hnn
  exact (not_summable_iff_tendsto_nat_atTop_of_nonneg hnn).mp hns

/-! #### The same, with the exponentiality hypothesis supplied at the level of measures -/

/-- Conditional exponentiality in conditional-expectation form, from the measure-level form
produced by a Fubini / Markov-property computation. -/
lemma ae_condExp_indicator_exceed_eq_of_forall_measure_inter_eq [IsFiniteMeasure μ] {c : ℝ}
    (hadapt : ∀ n, Measurable[ℱ (n + 1)] (L n))
    (hexp : ∀ (n : ℕ) (u : ℝ), 0 ≤ u → ∀ B, MeasurableSet[ℱ n] B →
      μ (B ∩ {ω | u < L n ω}) = ENNReal.ofReal (Real.exp (-(c * u))) * μ B) :
    ∀ (n : ℕ) (u : ℝ), 0 ≤ u → ∀ᵐ ω ∂μ,
      (μ[({ω | u < L n ω}).indicator (1 : Ω → ℝ) | ℱ n]) ω = Real.exp (-(c * u)) := by
  intro n u hu
  have hA : MeasurableSet {ω | u < L n ω} :=
    ℱ.le (n + 1) _ (measurableSet_exceed (hadapt n) u)
  exact ae_condExp_indicator_eq_const_of_forall_measure_inter_eq (ℱ.le n) hA
    (Real.exp_pos _).le (hexp n u hu)

/-- **Divergence of a sum of conditionally exponential variables** (in `ℝ≥0∞`), with the
exponentiality hypothesis at the level of measures: for every `ℱ n`-measurable event `B`,
`P(B ∩ {L n > u}) = exp (-(c * u)) · P(B)`. -/
theorem ae_tsum_ofReal_eq_top_of_measure_inter_exponential [IsFiniteMeasure μ] {c : ℝ}
    (hadapt : ∀ n, Measurable[ℱ (n + 1)] (L n))
    (hexp : ∀ (n : ℕ) (u : ℝ), 0 ≤ u → ∀ B, MeasurableSet[ℱ n] B →
      μ (B ∩ {ω | u < L n ω}) = ENNReal.ofReal (Real.exp (-(c * u))) * μ B) :
    ∀ᵐ ω ∂μ, ∑' n, ENNReal.ofReal (L n ω) = ⊤ :=
  ae_tsum_ofReal_eq_top_of_condExp_exponential hadapt
    (ae_condExp_indicator_exceed_eq_of_forall_measure_inter_eq hadapt hexp)

/-- **Divergence of a sum of conditionally exponential variables** (partial sums), with the
exponentiality hypothesis at the level of measures.  This is the statement that rules out
accumulation of sojourn times. -/
theorem ae_tendsto_sum_atTop_of_measure_inter_exponential [IsFiniteMeasure μ] {c : ℝ}
    (hadapt : ∀ n, Measurable[ℱ (n + 1)] (L n))
    (hnonneg : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ L n ω)
    (hexp : ∀ (n : ℕ) (u : ℝ), 0 ≤ u → ∀ B, MeasurableSet[ℱ n] B →
      μ (B ∩ {ω | u < L n ω}) = ENNReal.ofReal (Real.exp (-(c * u))) * μ B) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => ∑ k ∈ Finset.range n, L k ω) atTop atTop :=
  ae_tendsto_sum_atTop_of_condExp_exponential hadapt hnonneg
    (ae_condExp_indicator_exceed_eq_of_forall_measure_inter_eq hadapt hexp)

end Divergence

end CondBorelCantelli
end ReflectedWalk
