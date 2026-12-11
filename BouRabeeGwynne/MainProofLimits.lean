import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Quantifier bookkeeping for the main invariance-principle proof

This file isolates the limit argument in the proof of Theorem 4.1 of
Bou-Rabee--Gwynne.  The local probabilistic inputs (one-step harmonic-measure
coupling, a deterministic truncation of the random exit skeleton, the terminal
boundary oscillation estimate, and mesh control) are deliberately exposed as
hypotheses.  The theorem below proves the global uniform error tends to zero
with the correct order of choices

  tolerance -> spatial scale delta -> skeleton cutoff K -> mesh index n.

This repairs the informal use of the merely a.s.-finite random number of
skeleton steps in the printed proof.
-/

open scoped Topology

namespace BouRabeeGwynne

/-- Elementary epsilon formulation of convergence of a real sequence to zero. -/
def SeqTendsZero (f : ℕ → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → |f n| ≤ η

/-- Elementary positive-side epsilon formulation of `b δ -> 0` as `δ ↓ 0`. -/
def PosTendsZeroAtZero (b : ℝ → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η →
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → |b δ| ≤ η

/-- Any ordinary `Tendsto` statement for a real sequence implies `SeqTendsZero`. -/
lemma SeqTendsZero.of_tendsto {f : ℕ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop (𝓝 0)) : SeqTendsZero f := by
  rw [Metric.tendsto_atTop] at hf
  intro η hη
  obtain ⟨N, hN⟩ := hf η hη
  refine ⟨N, ?_⟩
  intro n hn
  have hdist := hN n hn
  simpa [Real.dist_eq] using hdist.le

/-- Standard calculus input `x log(1/x) -> 0`, specialized to a sequence. -/
theorem entropy_seqTendsZero {ε : ℕ → ℝ}
    (hε : Filter.Tendsto ε Filter.atTop (𝓝 0)) :
    SeqTendsZero (fun n ↦ ε n * Real.log (1 / ε n)) := by
  apply SeqTendsZero.of_tendsto
  have hneg :
      Filter.Tendsto (fun n ↦ Real.negMulLog (ε n)) Filter.atTop
        (𝓝 (Real.negMulLog 0)) :=
    Real.continuous_negMulLog.continuousAt.tendsto.comp hε
  have hfun :
      (fun n ↦ ε n * Real.log (1 / ε n)) =
        (fun n ↦ Real.negMulLog (ε n)) := by
    funext n
    simp only [one_div, Real.log_inv, Real.negMulLog]
    ring
  rw [hfun]
  simpa using hneg

lemma SeqTendsZero.add {f g : ℕ → ℝ}
    (hf : SeqTendsZero f) (hg : SeqTendsZero g) :
    SeqTendsZero (fun n ↦ f n + g n) := by
  intro η hη
  obtain ⟨Nf, hNf⟩ := hf (η / 2) (by linarith)
  obtain ⟨Ng, hNg⟩ := hg (η / 2) (by linarith)
  refine ⟨max Nf Ng, ?_⟩
  intro n hn
  have hnf : Nf ≤ n := by omega
  have hng : Ng ≤ n := by omega
  calc
    |f n + g n| ≤ |f n| + |g n| := abs_add_le _ _
    _ ≤ η / 2 + η / 2 := add_le_add (hNf n hnf) (hNg n hng)
    _ = η := by ring

lemma SeqTendsZero.const_mul {f : ℕ → ℝ} (hf : SeqTendsZero f) (c : ℝ) :
    SeqTendsZero (fun n ↦ c * f n) := by
  by_cases hc : c = 0
  · subst c
    intro η hη
    refine ⟨0, ?_⟩
    intro n hn
    simp [hη.le]
  · intro η hη
    have habsc : 0 < |c| := abs_pos.mpr hc
    obtain ⟨N, hN⟩ := hf (η / |c|) (div_pos hη habsc)
    refine ⟨N, ?_⟩
    intro n hn
    rw [abs_mul]
    have := hN n hn
    calc
      |c| * |f n| ≤ |c| * (η / |c|) :=
        mul_le_mul_of_nonneg_left this (abs_nonneg c)
      _ = η := by
        field_simp [ne_of_gt habsc]

/-- Squeeze criterion in the elementary epsilon formulation. -/
lemma SeqTendsZero.of_nonneg_le {f g : ℕ → ℝ}
    (hf0 : ∀ n, 0 ≤ f n)
    (hfg : ∀ n, f n ≤ g n)
    (hg : SeqTendsZero g) :
    SeqTendsZero f := by
  intro η hη
  obtain ⟨N, hN⟩ := hg η hη
  refine ⟨N, ?_⟩
  intro n hn
  rw [abs_of_nonneg (hf0 n)]
  exact le_trans (hfg n) (le_trans (le_abs_self (g n)) (hN n hn))

/--
Corrected global chaining limit used in Theorem 4.1.

Interpretation:
* `finalErr n` is the uniform Prokhorov error for the stopped path law;
* `stepErr δ n` is the one-ball exit-kernel coupling error;
* `tailErr δ K` is the probability that more than `K` skeleton exits are needed;
* `boundaryErr δ` includes the *spatial* terminal boundary-oscillation error
  (not merely an exit-time difference);
* `meshErr n` is the interpolation/mesh error.

The local coupling estimate is required only after fixing `δ` and a deterministic
cutoff `K`.  This is exactly the truncation missing from the informal argument
that the random number of skeleton steps is merely finite a.s.
-/
theorem corrected_chaining_limit
    (finalErr : ℕ → ℝ)
    (stepErr : ℝ → ℕ → ℝ)
    (tailErr : ℝ → ℕ → ℝ)
    (boundaryErr : ℝ → ℝ)
    (meshErr : ℕ → ℝ)
    (hfinal0 : ∀ n, 0 ≤ finalErr n)
    (hstep0 : ∀ δ n, 0 ≤ stepErr δ n)
    (htail0 : ∀ δ K, 0 ≤ tailErr δ K)
    (hboundary0 : ∀ δ, 0 ≤ boundaryErr δ)
    (hmesh0 : ∀ n, 0 ≤ meshErr n)
    (hstep : ∀ δ : ℝ, 0 < δ → SeqTendsZero (stepErr δ))
    (htail : ∀ δ : ℝ, 0 < δ → SeqTendsZero (tailErr δ))
    (hboundary : PosTendsZeroAtZero boundaryErr)
    (hmesh : SeqTendsZero meshErr)
    (hglobal : ∀ δ : ℝ, 0 < δ → ∀ K : ℕ,
      ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
        finalErr n ≤
          (K : ℝ) * stepErr δ n + tailErr δ K + boundaryErr δ + meshErr n) :
    SeqTendsZero finalErr := by
  intro η hη

  obtain ⟨δ₀, hδ₀, hbdy⟩ := hboundary (η / 4) (by linarith)
  let δ : ℝ := δ₀ / 2
  have hδ : 0 < δ := by
    dsimp [δ]
    linarith
  have hδle : δ ≤ δ₀ := by
    dsimp [δ]
    linarith
  have hbdyδabs : |boundaryErr δ| ≤ η / 4 := hbdy δ hδ hδle
  have hbdyδ : boundaryErr δ ≤ η / 4 :=
    le_trans (le_abs_self (boundaryErr δ)) hbdyδabs

  obtain ⟨K, hK⟩ := htail δ hδ (η / 4) (by linarith)
  have htailKabs : |tailErr δ K| ≤ η / 4 := hK K (le_refl K)
  have htailK : tailErr δ K ≤ η / 4 :=
    le_trans (le_abs_self (tailErr δ K)) htailKabs

  have hden : 0 < 4 * ((K : ℝ) + 1) := by positivity
  obtain ⟨Ns, hNs⟩ := hstep δ hδ (η / (4 * ((K : ℝ) + 1)))
    (div_pos hη hden)
  obtain ⟨Nm, hNm⟩ := hmesh (η / 4) (by linarith)
  obtain ⟨Ng, hNg⟩ := hglobal δ hδ K

  refine ⟨max Ng (max Ns Nm), ?_⟩
  intro n hn
  have hng : Ng ≤ n := by omega
  have hns : Ns ≤ n := by omega
  have hnm : Nm ≤ n := by omega

  have hstepabs : |stepErr δ n| ≤ η / (4 * ((K : ℝ) + 1)) := hNs n hns
  have hstepval : stepErr δ n ≤ η / (4 * ((K : ℝ) + 1)) :=
    le_trans (le_abs_self (stepErr δ n)) hstepabs
  have hmeshabs : |meshErr n| ≤ η / 4 := hNm n hnm
  have hmeshval : meshErr n ≤ η / 4 :=
    le_trans (le_abs_self (meshErr n)) hmeshabs

  have hKstep₁ :
      (K : ℝ) * stepErr δ n ≤ ((K : ℝ) + 1) * stepErr δ n := by
    apply mul_le_mul_of_nonneg_right
    · linarith
    · exact hstep0 δ n
  have hKstep₂ :
      ((K : ℝ) + 1) * stepErr δ n ≤
        ((K : ℝ) + 1) * (η / (4 * ((K : ℝ) + 1))) := by
    exact mul_le_mul_of_nonneg_left hstepval (by positivity)
  have hKstep : (K : ℝ) * stepErr δ n ≤ η / 4 := by
    calc
      (K : ℝ) * stepErr δ n
          ≤ ((K : ℝ) + 1) * stepErr δ n := hKstep₁
      _ ≤ ((K : ℝ) + 1) * (η / (4 * ((K : ℝ) + 1))) := hKstep₂
      _ = η / 4 := by
        have hne : 4 * ((K : ℝ) + 1) ≠ 0 := ne_of_gt hden
        field_simp [hne]
        <;> ring

  have hupper := hNg n hng
  rw [abs_of_nonneg (hfinal0 n)]
  linarith

/--
Final error estimate used in Theorem B(b).  After coupling the stopped exit
points, the Dirichlet error is bounded by a modulus-of-continuity term on the
good coupling event, a bounded-data contribution on the failure event, and the
mesh/boundary-representative error.  If each of those terms vanishes, so does
the Dirichlet error.
-/
theorem endpoint_expectation_endgame
    (err modulusErr failureErr meshErr : ℕ → ℝ)
    (M : ℝ)
    (herr0 : ∀ n, 0 ≤ err n)
    (hbound : ∀ n, err n ≤
      modulusErr n + (2 * M) * failureErr n + meshErr n)
    (hmodulus : SeqTendsZero modulusErr)
    (hfailure : SeqTendsZero failureErr)
    (hmesh : SeqTendsZero meshErr) :
    SeqTendsZero err := by
  have hfailure' : SeqTendsZero (fun n ↦ (2 * M) * failureErr n) :=
    hfailure.const_mul (2 * M)
  have hrhs :
      SeqTendsZero (fun n ↦ modulusErr n + (2 * M) * failureErr n + meshErr n) :=
    (hmodulus.add hfailure').add hmesh
  exact SeqTendsZero.of_nonneg_le herr0 hbound hrhs

end BouRabeeGwynne
