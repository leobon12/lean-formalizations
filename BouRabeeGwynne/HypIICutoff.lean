import Mathlib.Algebra.Order.Archimedean.Real.Basic
import BouRabeeGwynne.MainProofLimits

/-!
# Correct cutoff in the proof of Theorem B under hypothesis (II)

The printed proof chooses a floor of a logarithmic ratio.  That choice creates
rounding and `K >= 1` edge cases.  We use instead

  K(eps,m) = ceil(log m / log eps) + 1,

where `m` is the smallest tile volume.  For `0 < eps < 1` and `0 < m <= 1`,
this guarantees both `K >= 1` and `eps^K <= m`.  Its extra `+1` changes the
error only by another harmless `eps log(1/eps)` term.
-/

open scoped Topology

namespace BouRabeeGwynne

noncomputable def hypIICutoff (ε m : ℝ) : ℕ :=
  ⌈Real.log m / Real.log ε⌉₊ + 1

lemma log_ratio_nonneg {ε m : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hm0 : 0 < m) (hm1 : m ≤ 1) :
    0 ≤ Real.log m / Real.log ε := by
  have hle : Real.log m ≤ 0 := Real.log_nonpos hm0.le hm1
  have hlt : Real.log ε < 0 := Real.log_neg hε0 hε1
  have h : 0 ≤ (-Real.log m) / (-Real.log ε) :=
    div_nonneg (neg_nonneg.mpr hle) (neg_nonneg.mpr hlt.le)
  simpa using h

lemma one_le_hypIICutoff (ε m : ℝ) : 1 ≤ hypIICutoff ε m := by
  simp [hypIICutoff]

lemma ratio_le_hypIICutoff {ε m : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hm0 : 0 < m) (hm1 : m ≤ 1) :
    Real.log m / Real.log ε ≤ (hypIICutoff ε m : ℝ) := by
  have hceil :
      Real.log m / Real.log ε ≤
        (⌈Real.log m / Real.log ε⌉₊ : ℝ) := Nat.le_ceil _
  calc
    Real.log m / Real.log ε
        ≤ (⌈Real.log m / Real.log ε⌉₊ : ℝ) := hceil
    _ ≤ (⌈Real.log m / Real.log ε⌉₊ : ℝ) + 1 := by linarith
    _ = (hypIICutoff ε m : ℝ) := by simp [hypIICutoff]

/-- The corrected cutoff makes the exceptional small-tile set empty. -/
theorem pow_hypIICutoff_le {ε m : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hm0 : 0 < m) (hm1 : m ≤ 1) :
    ε ^ hypIICutoff ε m ≤ m := by
  rw [Real.pow_le_iff_le_log hε0 hm0]
  have hlogε : Real.log ε < 0 := Real.log_neg hε0 hε1
  have hratio := ratio_le_hypIICutoff hε0 hε1 hm0 hm1
  have hmul := mul_le_mul_of_nonpos_right hratio hlogε.le
  have hlogε_ne : Real.log ε ≠ 0 := ne_of_lt hlogε
  calc
    (hypIICutoff ε m : ℝ) * Real.log ε
        ≤ (Real.log m / Real.log ε) * Real.log ε := hmul
    _ = Real.log m := by
      exact div_mul_cancel₀ (Real.log m) hlogε_ne

/-- Quantitative cost of the corrected cutoff. -/
theorem hypIICutoff_cost_lt {ε m : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hm0 : 0 < m) (hm1 : m ≤ 1) :
    (hypIICutoff ε m : ℝ) * ε * Real.log (1 / ε) <
      ε * (Real.log (1 / m) + 2 * Real.log (1 / ε)) := by
  have hq0 := log_ratio_nonneg hε0 hε1 hm0 hm1
  have hceil :
      (⌈Real.log m / Real.log ε⌉₊ : ℝ) <
        Real.log m / Real.log ε + 1 := Nat.ceil_lt_add_one hq0
  have hKlt :
      (hypIICutoff ε m : ℝ) < Real.log m / Real.log ε + 2 := by
    calc
      (hypIICutoff ε m : ℝ)
          = (⌈Real.log m / Real.log ε⌉₊ : ℝ) + 1 := by simp [hypIICutoff]
      _ < (Real.log m / Real.log ε + 1) + 1 := by linarith [hceil]
      _ = Real.log m / Real.log ε + 2 := by ring
  have hlogε : Real.log ε < 0 := Real.log_neg hε0 hε1
  have hL : 0 < Real.log (1 / ε) := by
    simp only [one_div, Real.log_inv]
    linarith
  have hscale : 0 < ε * Real.log (1 / ε) := mul_pos hε0 hL
  have hmul := mul_lt_mul_of_pos_right hKlt hscale
  have hlogε_ne : Real.log ε ≠ 0 := ne_of_lt hlogε
  calc
    (hypIICutoff ε m : ℝ) * ε * Real.log (1 / ε)
        = (hypIICutoff ε m : ℝ) * (ε * Real.log (1 / ε)) := by ring
    _ < (Real.log m / Real.log ε + 2) *
          (ε * Real.log (1 / ε)) := hmul
    _ = ε * (Real.log (1 / m) + 2 * Real.log (1 / ε)) := by
      simp only [one_div, Real.log_inv]
      field_simp [hlogε_ne]
      ring

/--
Abstract asymptotic endgame for Theorem B under hypothesis (II).

`hQuantitative` is precisely the estimate furnished by Theorem 3.6 once the
exceptional set is empty.  `hHypII` is the paper's hypothesis (II) written as
the vanishing of `eps * log(1/minVol)`.  `hEntropy` is the standard consequence
of `eps -> 0`: `eps * log(1/eps) -> 0`.
-/
theorem theoremB_caseII_endgame
    (ε minVol err : ℕ → ℝ)
    (C : ℝ)
    (hC : 0 ≤ C)
    (hRange : ∀ n, 0 < ε n ∧ ε n < 1 ∧ 0 < minVol n ∧ minVol n ≤ 1)
    (herr0 : ∀ n, 0 ≤ err n)
    (hQuantitative : ∀ n : ℕ,
      err n ≤ C * (hypIICutoff (ε n) (minVol n) : ℝ) *
        ε n * Real.log (1 / ε n))
    (hHypII : SeqTendsZero (fun n ↦ ε n * Real.log (1 / minVol n)))
    (hEntropy : SeqTendsZero (fun n ↦ ε n * Real.log (1 / ε n))) :
    SeqTendsZero err := by
  let rhs : ℕ → ℝ := fun n ↦
    C * (ε n * Real.log (1 / minVol n) +
      2 * (ε n * Real.log (1 / ε n)))

  have hTwoEntropy :
      SeqTendsZero (fun n ↦ 2 * (ε n * Real.log (1 / ε n))) :=
    hEntropy.const_mul 2
  have hInside :
      SeqTendsZero (fun n ↦ ε n * Real.log (1 / minVol n) +
        2 * (ε n * Real.log (1 / ε n))) := hHypII.add hTwoEntropy
  have hrhs : SeqTendsZero rhs := hInside.const_mul C

  apply SeqTendsZero.of_nonneg_le herr0
  · intro n
    rcases hRange n with ⟨hε0, hε1, hm0, hm1⟩
    have hcut := hypIICutoff_cost_lt hε0 hε1 hm0 hm1
    have hcutle :
        (hypIICutoff (ε n) (minVol n) : ℝ) * ε n * Real.log (1 / ε n) ≤
          ε n * (Real.log (1 / minVol n) + 2 * Real.log (1 / ε n)) := hcut.le
    calc
      err n ≤ C * (hypIICutoff (ε n) (minVol n) : ℝ) *
          ε n * Real.log (1 / ε n) := hQuantitative n
      _ = C * ((hypIICutoff (ε n) (minVol n) : ℝ) *
          ε n * Real.log (1 / ε n)) := by ring
      _ ≤ C * (ε n * (Real.log (1 / minVol n) +
          2 * Real.log (1 / ε n))) := mul_le_mul_of_nonneg_left hcutle hC
      _ = rhs n := by dsimp [rhs]; ring
  · exact hrhs

/-- Version of the hypothesis-(II) endgame using only the mesh limit `ε_n -> 0`. -/
theorem theoremB_caseII_endgame_from_mesh
    (ε minVol err : ℕ → ℝ)
    (C : ℝ)
    (hC : 0 ≤ C)
    (hRange : ∀ n, 0 < ε n ∧ ε n < 1 ∧ 0 < minVol n ∧ minVol n ≤ 1)
    (herr0 : ∀ n, 0 ≤ err n)
    (hQuantitative : ∀ n : ℕ,
      err n ≤ C * (hypIICutoff (ε n) (minVol n) : ℝ) *
        ε n * Real.log (1 / ε n))
    (hMesh : Filter.Tendsto ε Filter.atTop (𝓝 0))
    (hHypII : SeqTendsZero (fun n ↦ ε n * Real.log (1 / minVol n))) :
    SeqTendsZero err := by
  exact theoremB_caseII_endgame ε minVol err C hC hRange herr0 hQuantitative
    hHypII (entropy_seqTendsZero hMesh)

end BouRabeeGwynne
