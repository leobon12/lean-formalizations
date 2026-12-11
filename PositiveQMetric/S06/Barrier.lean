import PositiveQMetric.S06.SectionEnergy

/-!
# The finite nonnegative barrier

The literal barrier (5.9), and the elementary finite maximum estimate used
in SV-06.10. The base fields may be any continuous finite-cutoff fields.
-/

set_option autoImplicit false

noncomputable section

open Set MeasureTheory
open scoped RealInnerProductSpace NNReal

namespace PositiveQMetric

/-- The literal finite maximum in (5.9), including its positive part. -/
def s06_barrier {d : ℕ} (H : ℕ → Space d → ℝ) (m n : ℕ)
    (z : Space d) (α : ℝ) (x : Space d) : ℝ :=
  (Finset.range (n - m + 1)).sup' Finset.nonempty_range_add_one
    (fun j => max (H (m + j) x - H m z - α * (j : ℝ) * Real.log 2) 0)

theorem s06_barrier_nonneg {d : ℕ} (H : ℕ → Space d → ℝ) (m n : ℕ)
    (z : Space d) (α : ℝ) (x : Space d) : 0 ≤ s06_barrier H m n z α x := by
  exact (le_max_right _ _).trans
    (Finset.le_sup' (fun j => max (H (m + j) x - H m z - α * (j : ℝ) * Real.log 2) 0)
      (by simp : 0 ∈ Finset.range (n - m + 1)))

theorem s06_continuous_barrier {d : ℕ} (H : ℕ → Space d → ℝ)
    (hH : ∀ k, Continuous (H k)) (m n : ℕ) (z : Space d) (α : ℝ) :
    Continuous (s06_barrier H m n z α) := by
  apply Continuous.finset_sup'_apply
  intro j _
  exact (((hH (m + j)).sub continuous_const).sub continuous_const).max continuous_const

theorem s06_continuous_barrier_of_le {d : ℕ} (H : ℕ → Space d → ℝ)
    {m n : ℕ} (hmn : m ≤ n) (hH : ∀ k ≤ n, Continuous (H k))
    (z : Space d) (α : ℝ) : Continuous (s06_barrier H m n z α) := by
  apply Continuous.finset_sup'_apply
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have hkj : m + j ≤ n := by omega
  exact (((hH (m + j) hkj).sub continuous_const).sub continuous_const).max continuous_const

/-- The Cameron--Martin shift of every cutoff field by its actual white-noise kernel. -/
def s06_shiftField {d : ℕ} (K : NoiseKernel d) (H : ℕ → Space d → ℝ)
    (v : WhiteNoiseIndex d) (k : ℕ) (x : Space d) : ℝ :=
  H k x + inner ℝ
    (bandVector K (dyadicScale (k : ℝ≥0)) ⟨1, zero_lt_one⟩ x) v

theorem s06_continuous_barrierKernel {d : ℕ} (K : NoiseKernel d)
    (m : ℕ) (z : Space d) (k : ℕ) : Continuous (s06_barrierKernel K m z k) := by
  apply Continuous.sub _ continuous_const
  change Continuous (fun x : Space d =>
    bandVector K (dyadicScale (k : ℝ≥0)) ⟨1, zero_lt_one⟩ x)
  simpa only [bandVector_eq_bandVec] using
    HigherDimLFPP.Upper.continuous_bandVec K.2 (dyadicScale (k : ℝ≥0)).2 1

theorem s06_continuous_shiftField {d : ℕ} (K : NoiseKernel d)
    (H : ℕ → Space d → ℝ) (hH : ∀ k, Continuous (H k))
    (v : WhiteNoiseIndex d) (k : ℕ) : Continuous (s06_shiftField K H v k) := by
  apply (hH k).add
  apply Continuous.inner _ continuous_const
  change Continuous (fun x : Space d =>
    bandVector K (dyadicScale (k : ℝ≥0)) ⟨1, zero_lt_one⟩ x)
  simpa only [bandVector_eq_bandVec] using
    HigherDimLFPP.Upper.continuous_bandVec K.2 (dyadicScale (k : ℝ≥0)).2 1

theorem s06_continuous_shiftField_at {d : ℕ} (K : NoiseKernel d)
    (H : ℕ → Space d → ℝ) (v : WhiteNoiseIndex d) (k : ℕ)
    (hH : Continuous (H k)) : Continuous (s06_shiftField K H v k) := by
  apply hH.add
  apply Continuous.inner _ continuous_const
  change Continuous (fun x : Space d =>
    bandVector K (dyadicScale (k : ℝ≥0)) ⟨1, zero_lt_one⟩ x)
  simpa only [bandVector_eq_bandVec] using
    HigherDimLFPP.Upper.continuous_bandVec K.2 (dyadicScale (k : ℝ≥0)).2 1

/-- A uniform bound on the finite kernel shifts bounds the barrier change.
This uses neither derivatives nor a unique maximizing scale. -/
theorem s06_barrier_shift_abs_le {d : ℕ} (K : NoiseKernel d)
    (H : ℕ → Space d → ℝ) (m n : ℕ) (z x : Space d) (α : ℝ)
    (v : WhiteNoiseIndex d) {M : ℝ} (hM : 0 ≤ M)
    (hshift : ∀ j < n - m + 1,
      |inner ℝ (s06_barrierKernel K m z (m + j) x) v| ≤ M) :
    |s06_barrier (s06_shiftField K H v) m n z α x - s06_barrier H m n z α x| ≤ M := by
  have hdiff (j : ℕ) :
      s06_shiftField K H v (m + j) x - s06_shiftField K H v m z -
          α * (j : ℝ) * Real.log 2 =
        (H (m + j) x - H m z - α * (j : ℝ) * Real.log 2) +
          inner ℝ (s06_barrierKernel K m z (m + j) x) v := by
    simp only [s06_shiftField, s06_barrierKernel, inner_sub_left]
    ring
  have hone (F G : ℕ → Space d → ℝ)
      (h : ∀ j < n - m + 1,
        |(F (m + j) x - F m z - α * (j : ℝ) * Real.log 2) -
          (G (m + j) x - G m z - α * (j : ℝ) * Real.log 2)| ≤ M) :
      s06_barrier F m n z α x ≤ s06_barrier G m n z α x + M := by
    apply Finset.sup'_le
    intro j hj
    have hj' : j < n - m + 1 := Finset.mem_range.mp hj
    have hu := (abs_le.mp (h j hj')).2
    have hsup := Finset.le_sup'
      (fun i => max (G (m + i) x - G m z - α * (i : ℝ) * Real.log 2) 0) hj
    have hzero := s06_barrier_nonneg G m n z α x
    have hmax := le_max_left (G (m + j) x - G m z - α * (j : ℝ) * Real.log 2) 0
    change max (G (m + j) x - G m z - α * (j : ℝ) * Real.log 2) 0 ≤
      s06_barrier G m n z α x at hsup
    apply max_le
    · linarith
    · linarith
  apply abs_le.mpr
  constructor
  · have hh := hone H (s06_shiftField K H v) (by
      intro j hj
      rw [hdiff]
      simpa only [sub_add_cancel_left, abs_neg] using hshift j hj)
    linarith
  · have hh := hone (s06_shiftField K H v) H (by
      intro j hj
      rw [hdiff]
      simpa only [add_sub_cancel_left] using hshift j hj)
    linarith

end PositiveQMetric
