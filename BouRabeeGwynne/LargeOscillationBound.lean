import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

/-!
# Finite ball-skeleton counts on bounded time intervals

A continuous path can make only finitely many successive moves of a fixed
positive size before a fixed time. The bound applies to every monotone choice
of sampling times for that path; it does not depend on how ball centers were
selected. This is the deterministic ingredient for uniform skeleton truncation
in Section 4.
-/

open Set
open scoped NNReal

namespace BouRabeeGwynne

/-- Uniform continuity on `[0,T]` bounds the number of successive spatial
oscillations, uniformly over all monotone sampling sequences. -/
theorem exists_bound_large_oscillations {E : Type*} [PseudoMetricSpace E]
    {f : ℝ≥0 → E} (hf : Continuous f) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ τ : ℕ → ℝ≥0, Monotone τ →
      ∀ n : ℕ, M ≤ n → τ n ≤ T →
        ∃ k < n, dist (f (τ k)) (f (τ (k + 1))) < ε := by
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (hf.continuousOn : ContinuousOn f (Icc 0 T))) ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt ((T : ℝ) / δ)
  refine ⟨M, fun τ hmono n hMn hnT ↦ ?_⟩
  by_contra hsep
  push_neg at hsep
  have hgap (k : ℕ) (hk : k < n) : δ ≤ (τ (k + 1) : ℝ) - (τ k : ℝ) := by
    by_contra hsmall
    have hstep : (τ k : ℝ) ≤ (τ (k + 1) : ℝ) := by
      exact_mod_cast hmono (Nat.le_succ k)
    have htime : dist (τ k) (τ (k + 1)) < δ := by
      rw [NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr hstep)]
      linarith
    have hkT : τ k ≤ T := (hmono (Nat.le_of_lt hk)).trans hnT
    have hsuccT : τ (k + 1) ≤ T := (hmono (Nat.succ_le_of_lt hk)).trans hnT
    exact (not_lt_of_ge (hsep k hk))
      (hδ (τ k) ⟨bot_le, hkT⟩ (τ (k + 1)) ⟨bot_le, hsuccT⟩ htime)
  have hprogress : ∀ k : ℕ, k ≤ n → (k : ℝ) * δ ≤ (τ k : ℝ) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hp := ih (Nat.le_of_succ_le hk)
      have hg := hgap k (Nat.lt_of_succ_le hk)
      push_cast
      linarith
  have hlarge : (T : ℝ) < (M : ℝ) * δ := (div_lt_iff₀ hδpos).mp hM
  have hMn' : (M : ℝ) * δ ≤ (n : ℝ) * δ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hMn) hδpos.le
  have hsmall := hprogress n le_rfl
  have hnT' : (τ n : ℝ) ≤ T := by exact_mod_cast hnT
  linarith

end BouRabeeGwynne
