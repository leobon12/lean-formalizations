import PositiveQMetric.Prelim.E21TailMoment
import Mathlib.MeasureTheory.Order.Lattice

/-!
# Fixed-buffer coarse oscillation moments (SV-09.15)

Paper display (9.11), text lines 1905–1925. A finite family of nonnegative
buffer oscillations has uniform one-buffer Gaussian tails. A union bound over
at most `Cblk * exp (d * log 2 * K)` buffers gives a Gaussian tail after a fixed
multiple of `sqrt (K+1)`. The existing Lemma 2.5 tail-to-moment helper then gives
the moment bound. No independence among buffers is required. This module is
the analytic adapter; the field supplies the actual local oscillations.
-/

noncomputable section

open MeasureTheory Set

namespace PositiveQMetric

/-- Pointwise maximum of the actual finite, nonempty family of buffer oscillations. -/
def finiteBufferOsc {Ω ι : Type*} [Fintype ι] [Nonempty ι]
    (O : ι → Ω → ℝ) : Ω → ℝ := Finset.univ.sup' Finset.univ_nonempty O

/-- A finite maximum preserves measurability. -/
theorem measurable_finiteBufferOsc {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Nonempty ι] {O : ι → Ω → ℝ} (hO : ∀ i, Measurable (O i)) :
    Measurable (finiteBufferOsc O) := by
  exact Finset.measurable_sup' Finset.univ_nonempty (fun i _ => hO i)

/-- Nonnegativity of each buffer oscillation passes to the maximum. -/
theorem finiteBufferOsc_nonneg {Ω ι : Type*} [Fintype ι] [Nonempty ι]
    {O : ι → Ω → ℝ} (hO : ∀ i ω, 0 ≤ O i ω) (ω : Ω) :
    0 ≤ finiteBufferOsc O ω := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (hO i ω).trans (Finset.le_sup' (f := O) (Finset.mem_univ i) ω)

private theorem finiteBufferOsc_le_iff {Ω ι : Type*} [Fintype ι] [Nonempty ι]
    {O : ι → Ω → ℝ} {ω : Ω} {v : ℝ} :
    v ≤ finiteBufferOsc O ω ↔ ∃ i, v ≤ O i ω := by
  have heq : finiteBufferOsc O ω =
      Finset.univ.sup' Finset.univ_nonempty (fun i => O i ω) := by
    exact Finset.sup'_apply _ _ _
  rw [heq]
  simpa only [Finset.mem_univ, true_and] using
    (Finset.le_sup'_iff Finset.univ_nonempty (f := fun i => O i ω) (a := v))

private theorem exists_bufferOsc_sqrt_shift
    {a Cblk Ctail c : ℝ} (ha : 0 ≤ a) (_hCb : 0 < Cblk) (_hCt : 0 < Ctail) (hc : 0 < c) :
    ∃ B : ℝ, 0 < B ∧ ∀ K : ℕ,
      Real.log (Cblk * Ctail) + a * K ≤ c * (B * Real.sqrt ((K : ℝ) + 1)) ^ 2 := by
  let L := max (Real.log (Cblk * Ctail)) 0
  let D := a + L + 1
  have hL : 0 ≤ L := le_max_right _ _
  have hD : 0 < D := by dsimp [D]; positivity
  let B := Real.sqrt (D / c)
  have hB : 0 < B := Real.sqrt_pos.mpr (div_pos hD hc)
  have hBsq : B ^ 2 = D / c := Real.sq_sqrt (div_nonneg hD.le hc.le)
  refine ⟨B, hB, ?_⟩
  intro K
  have heq : c * (B * Real.sqrt ((K : ℝ) + 1)) ^ 2 = D * ((K : ℝ) + 1) := by
    rw [mul_pow, hBsq, Real.sq_sqrt (by positivity)]
    field_simp
  rw [heq]
  have hlog : Real.log (Cblk * Ctail) ≤ L := le_max_left _ _
  dsimp [D]
  nlinarith [mul_nonneg hL (Nat.cast_nonneg K)]

/-- A finite-buffer union bound after a square-root shift. Only marginal
one-buffer tail estimates are used. -/
theorem finiteBufferOsc_gaussian_tail
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    (P : Measure Ω) [IsProbabilityMeasure P] {O : ι → Ω → ℝ}
    {b0 B a Cblk Ctail c : ℝ} {K : ℕ}
    (hB : 0 ≤ B) (hCb : 0 < Cblk) (hCt : 0 < Ctail) (hc : 0 < c)
    (hcard : (Fintype.card ι : ℝ) ≤ Cblk * Real.exp (a * K))
    (hshift : Real.log (Cblk * Ctail) + a * K ≤ c * (B * Real.sqrt ((K : ℝ) + 1)) ^ 2)
    (htail : ∀ i x, 0 ≤ x →
      P.real {ω | b0 + x < O i ω} ≤ Ctail * Real.exp (-c * x ^ 2))
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | |b0| + 1 + B * Real.sqrt ((K : ℝ) + 1) + t ≤ finiteBufferOsc O ω} ≤
      2 * Real.exp (-c * t ^ 2) := by
  let x := B * Real.sqrt ((K : ℝ) + 1) + t
  have hx : 0 ≤ x := add_nonneg (mul_nonneg hB (Real.sqrt_nonneg _)) ht
  have hsub : {ω | |b0| + 1 + B * Real.sqrt ((K : ℝ) + 1) + t ≤ finiteBufferOsc O ω} ⊆
      ⋃ i, {ω | b0 + x < O i ω} := by
    intro ω hω
    obtain ⟨i, hi⟩ := finiteBufferOsc_le_iff.mp hω
    apply mem_iUnion.mpr
    refine ⟨i, ?_⟩
    dsimp [x]
    linarith [le_abs_self b0]
  calc
    _ ≤ P.real (⋃ i, {ω | b0 + x < O i ω}) := measureReal_mono hsub
    _ ≤ ∑ i, P.real {ω | b0 + x < O i ω} := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : ι, Ctail * Real.exp (-c * x ^ 2) := Finset.sum_le_sum (fun i _ => htail i x hx)
    _ = (Fintype.card ι : ℝ) * Ctail * Real.exp (-c * x ^ 2) := by simp [mul_assoc]
    _ ≤ Cblk * Real.exp (a * K) * Ctail * Real.exp (-c * x ^ 2) := by
      simpa only [mul_assoc] using (mul_le_mul_of_nonneg_right hcard
        (show 0 ≤ Ctail * Real.exp (-c * x ^ 2) by positivity))
    _ = Real.exp (Real.log (Cblk * Ctail) + a * K - c * x ^ 2) := by
      have he : Real.log (Cblk * Ctail) + a * K - c * x ^ 2 =
          Real.log (Cblk * Ctail) + (a * K + -c * x ^ 2) := by ring
      rw [he, Real.exp_add, Real.exp_log (mul_pos hCb hCt), Real.exp_add]
      ring
    _ ≤ Real.exp (-c * t ^ 2) := by
      apply Real.exp_le_exp.mpr
      dsimp [x]
      have hcross : 0 ≤ c * (B * Real.sqrt ((K : ℝ) + 1)) * t := by positivity
      nlinarith
    _ ≤ 2 * Real.exp (-c * t ^ 2) := by linarith [Real.exp_pos (-c * t ^ 2)]

/-- SV-09.15, (9.11): marginal Gaussian tails and the exponential buffer
count imply every fixed exponential moment of the maximum grows only as
`exp (Cq * sqrt K)`. The constants are uniform in the finer cutoff `n ≥ K`.
The variables are the actual oscillations supplied by the field; no block
independence or selected-point independence is assumed. -/
theorem coarse_buffer_osc_exp_moment
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {Blocks : ℕ → Type*} [∀ K, Fintype (Blocks K)] [∀ K, Nonempty (Blocks K)]
    {O : (n K : ℕ) → Blocks K → Ω → ℝ}
    (hOm : ∀ n K, K ≤ n → ∀ i, Measurable (O n K i))
    (hO0 : ∀ n K, K ≤ n → ∀ i ω, 0 ≤ O n K i ω)
    (d : ℕ) {b0 Cblk Ctail c : ℝ} (hCb : 0 < Cblk) (hCt : 0 < Ctail) (hc : 0 < c)
    (hcard : ∀ K, (Fintype.card (Blocks K) : ℝ) ≤
      Cblk * Real.exp ((d : ℝ) * Real.log 2 * K))
    (htail : ∀ n K, K ≤ n → ∀ i x, 0 ≤ x →
      P.real {ω | b0 + x < O n K i ω} ≤ Ctail * Real.exp (-c * x ^ 2)) :
    ∀ q : ℝ, 0 < q → ∃ Cq : ℝ, 0 < Cq ∧ ∀ n K : ℕ, K ≤ n →
      Integrable (fun ω => Real.exp (q * finiteBufferOsc (O n K) ω)) P ∧
      (∫ ω, Real.exp (q * finiteBufferOsc (O n K) ω) ∂P) ≤
        Cq * Real.exp (Cq * Real.sqrt (K : ℝ)) := by
  let a : ℝ := (d : ℝ) * Real.log 2
  have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  obtain ⟨B, hB, hshift⟩ := exists_bufferOsc_sqrt_shift ha hCb hCt hc
  intro q hq
  let V : ℝ := 1 / (2 * c)
  have hV : 0 < V := by dsimp [V]; positivity
  let Dq : ℝ := (1 + 2 * q) *
    Real.exp (q * (|b0| + 1 + B) + V * (q + 1) ^ 2 / 2)
  have hDq : 0 < Dq := by dsimp [Dq]; positivity
  let Cq : ℝ := max Dq (q * B) + 1
  have hCq : 0 < Cq := by dsimp [Cq]; linarith [le_max_left Dq (q * B)]
  have hDC : Dq ≤ Cq := by dsimp [Cq]; linarith [le_max_left Dq (q * B)]
  have hBC : q * B ≤ Cq := by dsimp [Cq]; linarith [le_max_right Dq (q * B)]
  refine ⟨Cq, hCq, ?_⟩
  intro n K hKn
  have hmax0 : ∀ ω, 0 ≤ finiteBufferOsc (O n K) ω := finiteBufferOsc_nonneg (hO0 n K hKn)
  have hmaxm : Measurable (finiteBufferOsc (O n K)) := measurable_finiteBufferOsc (hOm n K hKn)
  have hshift0 : 0 ≤ |b0| + 1 + B * Real.sqrt ((K : ℝ) + 1) := by positivity
  have hgtail : ∀ t : ℝ, 0 ≤ t →
      P.real {ω | |b0| + 1 + B * Real.sqrt ((K : ℝ) + 1) + t ≤ finiteBufferOsc (O n K) ω} ≤
        2 * Real.exp (-t ^ 2 / (2 * V)) := by
    intro t ht
    calc
      _ ≤ 2 * Real.exp (-c * t ^ 2) := finiteBufferOsc_gaussian_tail P hB.le hCb hCt hc
        (hcard K) (hshift K) (htail n K hKn) ht
      _ = _ := by
        congr 2
        dsimp [V]
        field_simp
  obtain ⟨hint, hbound⟩ := exp_moment_of_gaussian_upper_tail hmax0 hmaxm.aemeasurable
    hshift0 hV hq hgtail
  refine ⟨hint, hbound.trans ?_⟩
  have hsqrt : Real.sqrt ((K : ℝ) + 1) ≤ Real.sqrt (K : ℝ) + 1 := by
    apply (Real.sqrt_le_iff).2
    constructor
    · positivity
    · nlinarith [Real.sq_sqrt (Nat.cast_nonneg K), Real.sqrt_nonneg (K : ℝ)]
  calc
    _ ≤ (1 + 2 * q) * Real.exp
        (q * (|b0| + 1 + B * (Real.sqrt (K : ℝ) + 1)) + V * (q + 1) ^ 2 / 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left hsqrt (mul_nonneg hq.le hB.le)]
    _ = Dq * Real.exp (q * B * Real.sqrt (K : ℝ)) := by
      dsimp [Dq]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ Cq * Real.exp (Cq * Real.sqrt (K : ℝ)) := by
      apply mul_le_mul hDC _ (Real.exp_pos _).le hCq.le
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hBC (Real.sqrt_nonneg _))

#print axioms measurable_finiteBufferOsc
#print axioms finiteBufferOsc_nonneg
#print axioms finiteBufferOsc_gaussian_tail
#print axioms coarse_buffer_osc_exp_moment

end PositiveQMetric
