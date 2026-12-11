import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Numerical point moment envelopes (SV-04.16)

This is the finite-maximum algebra of (4.11), source text lines 1121–1132
(PDF p. 21). `A` is the finite-family maximum of moment roots supplied by
SV-04.15 and the quantile lower bound. Taking that sequence as an argument
avoids introducing a second definition of fields, geometries, or moments.
This envelope is distinct from the envelope introduced in (7.1).
-/

set_option autoImplicit false

open Filter Topology

namespace PositiveQMetric

/-- The point-only envelope in (4.11), for the sequence `A` of finite moment
maxima. The real difference in the exponent equals the natural difference on
the range of indices used in this maximum. -/
noncomputable def pointMomentEnvelope (A : ℕ → ℝ) (χ η : ℝ) (n : ℕ) : ℝ :=
  (Finset.range (n + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
    (fun j => A j * (2 : ℝ) ^ (-(χ + η) * ((n : ℝ) - j)))

/-- Every candidate is below the point moment envelope. -/
theorem pointMomentEnvelope_candidate_le (A : ℕ → ℝ) (χ η : ℝ)
    {n j : ℕ} (hj : j ≤ n) :
    A j * (2 : ℝ) ^ (-(χ + η) * ((n : ℝ) - j)) ≤
      pointMomentEnvelope A χ η n := by
  exact Finset.le_sup'
    (fun i : ℕ => A i * (2 : ℝ) ^ (-(χ + η) * ((n : ℝ) - i)))
    (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hj))

/-- The newest candidate gives `A n ≤ B n` in (4.11). -/
theorem le_pointMomentEnvelope (A : ℕ → ℝ) (χ η : ℝ) (n : ℕ) :
    A n ≤ pointMomentEnvelope A χ η n := by
  simpa using pointMomentEnvelope_candidate_le A χ η (n := n) le_rfl

/-- Positivity of the moment maxima gives positivity of the envelope. -/
theorem pointMomentEnvelope_pos (A : ℕ → ℝ) (χ η : ℝ)
    (hA : ∀ n, 0 < A n) (n : ℕ) : 0 < pointMomentEnvelope A χ η n :=
  (hA n).trans_le (le_pointMomentEnvelope A χ η n)

/-- Earlier envelope candidates remain candidates after multiplication by the
common exponential factor. -/
theorem pointMomentEnvelope_mul_decay_le (A : ℕ → ℝ) (χ η : ℝ)
    {m n : ℕ} (hmn : m ≤ n) :
    pointMomentEnvelope A χ η m * (2 : ℝ) ^ (-(χ + η) * ((n : ℝ) - m)) ≤
      pointMomentEnvelope A χ η n := by
  have hpow : 0 < (2 : ℝ) ^ (-(χ + η) * ((n : ℝ) - m)) := by positivity
  rw [← le_div_iff₀ hpow]
  apply Finset.sup'_le
  intro j hj
  rw [le_div_iff₀ hpow]
  calc
    A j * (2 : ℝ) ^ (-(χ + η) * ((m : ℝ) - j)) *
        (2 : ℝ) ^ (-(χ + η) * ((n : ℝ) - m)) =
        A j * (2 : ℝ) ^ (-(χ + η) * ((n : ℝ) - j)) := by
      rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 2
      ring
    _ ≤ pointMomentEnvelope A χ η n :=
      pointMomentEnvelope_candidate_le A χ η
        ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hmn)

/-- The ratio inequality in (4.11). It uses no sign restriction on `χ`. -/
theorem pointMomentEnvelope_ratio (A : ℕ → ℝ) (χ η : ℝ)
    (hA : ∀ n, 0 < A n) {n k : ℕ} (hk : k ≤ n) :
    pointMomentEnvelope A χ η (n - k) / pointMomentEnvelope A χ η n ≤
      (2 : ℝ) ^ ((χ + η) * k) := by
  have hB := pointMomentEnvelope_pos A χ η hA n
  rw [div_le_iff₀ hB]
  have h := pointMomentEnvelope_mul_decay_le A χ η (Nat.sub_le n k)
  have hpow : 0 < (2 : ℝ) ^ (-(χ + η) * ((n : ℝ) - ((n - k : ℕ) : ℝ))) := by positivity
  have heq : (2 : ℝ) ^ ((χ + η) * k) *
      (2 : ℝ) ^ (-(χ + η) * ((n : ℝ) - ((n - k : ℕ) : ℝ))) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), Nat.cast_sub hk]
    have he : (χ + η) * (k : ℝ) + -(χ + η) * ((n : ℝ) - ((n : ℝ) - k)) = 0 := by ring
    rw [he, Real.rpow_zero]
  calc
    pointMomentEnvelope A χ η (n - k) =
        ((2 : ℝ) ^ ((χ + η) * k) *
          (2 : ℝ) ^ (-(χ + η) * ((n : ℝ) - ((n - k : ℕ) : ℝ)))) *
            pointMomentEnvelope A χ η (n - k) := by rw [heq, one_mul]
    _ = (2 : ℝ) ^ ((χ + η) * k) *
        (pointMomentEnvelope A χ η (n - k) *
          (2 : ℝ) ^ (-(χ + η) * ((n : ℝ) - ((n - k : ℕ) : ℝ)))) := by ring
    _ ≤ (2 : ℝ) ^ ((χ + η) * k) * pointMomentEnvelope A χ η n :=
      mul_le_mul_of_nonneg_left h (by positivity)

/-- The exponential moment bound of SV-04.15 passes through the finite
maximum, preserving its slack exponent. -/
theorem pointMomentEnvelope_exponentialBound (A : ℕ → ℝ) (χ η ε C : ℝ)
    (hC : 0 ≤ C) (hslack : 0 ≤ ε + η)
    (hA : ∀ j : ℕ, A j ≤ C * (2 : ℝ) ^ ((-χ + ε) * j)) (n : ℕ) :
    pointMomentEnvelope A χ η n ≤ C * (2 : ℝ) ^ ((-χ + ε) * n) := by
  apply Finset.sup'_le
  intro j hj
  have hjn : (j : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have he : (-χ + ε) * j + -(χ + η) * ((n : ℝ) - j) ≤ (-χ + ε) * n := by
    nlinarith [mul_nonneg hslack (sub_nonneg.mpr hjn)]
  calc
    A j * (2 : ℝ) ^ (-(χ + η) * ((n : ℝ) - j)) ≤
        (C * (2 : ℝ) ^ ((-χ + ε) * j)) *
          (2 : ℝ) ^ (-(χ + η) * ((n : ℝ) - j)) :=
      mul_le_mul_of_nonneg_right (hA j) (by positivity)
    _ = C * (2 : ℝ) ^ ((-χ + ε) * j + -(χ + η) * ((n : ℝ) - j)) := by
      rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    _ ≤ C * (2 : ℝ) ^ ((-χ + ε) * n) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) he) hC

/-- Converting an exponential estimate to the normalized logarithmic one
used in SV-04.16. -/
theorem normalizedLog2_le_of_exponentialBound {a C s : ℝ} {n : ℕ}
    (ha : 0 < a) (hC : 0 < C) (hn : 0 < n)
    (hbound : a ≤ C * (2 : ℝ) ^ (s * n)) :
    Real.log a / Real.log 2 / n ≤ Real.log C / Real.log 2 / n + s := by
  have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := Real.log_le_log ha hbound
  rw [Real.log_mul hC.ne' (by positivity), Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at h
  have hd := div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right h hlog.le) hn'.le
  calc
    Real.log a / Real.log 2 / n ≤
        (Real.log C + (s * n) * Real.log 2) / Real.log 2 / n := hd
    _ = Real.log C / Real.log 2 / n + s := by
      field_simp

/-- Numerical limsup argument of SV-04.16: a positive sequence squeezed below
by a constant multiple of the point quantile and above by all exponential
slack bounds has the point quantile's logarithmic limsup. The two boundedness
hypotheses are the finiteness estimates of SV-04.4. -/
theorem normalizedLog2_limsup_of_quantile_and_moment_bounds
    (A b : ℕ → ℝ) (c γ : ℝ) (hc : 0 < c)
    (hA : ∀ n, 0 < A n) (hb : ∀ n, 0 < b n)
    (hbAbove : IsBoundedUnder (· ≤ ·) atTop
      (fun n : ℕ => Real.log (b n) / Real.log 2 / n))
    (hbBelow : IsBoundedUnder (· ≥ ·) atTop
      (fun n : ℕ => Real.log (b n) / Real.log 2 / n))
    (hbL : limsup (fun n : ℕ => Real.log (b n) / Real.log 2 / n) atTop = γ)
    (hlower : ∀ n, c * b n ≤ A n)
    (hupper : ∀ ε : ℝ, 0 < ε → ∃ C > 0, ∀ n : ℕ,
      A n ≤ C * (2 : ℝ) ^ ((γ + ε) * n)) :
    limsup (fun n : ℕ => Real.log (A n) / Real.log 2 / n) atTop = γ := by
  let u : ℕ → ℝ := fun n => Real.log (b n) / Real.log 2 / n
  let v : ℕ → ℝ := fun n => Real.log c / Real.log 2 / n
  let w : ℕ → ℝ := fun n => Real.log (A n) / Real.log 2 / n
  have hv : Tendsto v atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (Real.log c / Real.log 2)
  have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlower' : ∀ n, u n + v n ≤ w n := by
    intro n
    have h := Real.log_le_log (mul_pos hc (hb n)) (hlower n)
    rw [Real.log_mul hc.ne' (hb n).ne'] at h
    have hd := div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right h hlog.le) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    calc
      u n + v n = (Real.log c + Real.log (b n)) / Real.log 2 / n := by
        dsimp [u, v]
        ring
      _ ≤ w n := hd
  have hupper' : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, w n < γ + ε := by
    intro ε hε
    obtain ⟨C, hC, hAC⟩ := hupper (ε / 2) (by linarith)
    have hCzero := tendsto_const_div_atTop_nhds_zero_nat (Real.log C / Real.log 2)
    filter_upwards [hCzero.eventually (eventually_lt_nhds (show (0 : ℝ) < ε / 2 by linarith)),
      eventually_ge_atTop (1 : ℕ)] with n hCn hn
    have h := normalizedLog2_le_of_exponentialBound (hA n) hC hn (hAC n)
    dsimp [w]
    linarith
  have hwAbove : IsBoundedUnder (· ≤ ·) atTop w :=
    ⟨γ + 1, (hupper' 1 (by norm_num)).mono fun _ h => h.le⟩
  have hsumBelow : IsBoundedUnder (· ≥ ·) atTop (u + v) :=
    isBoundedUnder_ge_add hbBelow hv.isBoundedUnder_ge
  have hwBelow : IsBoundedUnder (· ≥ ·) atTop w := by
    rcases hsumBelow with ⟨K, hK⟩
    refine ⟨K, ?_⟩
    change ∀ᶠ n : ℕ in atTop, K ≤ w n
    change ∀ᶠ n : ℕ in atTop, K ≤ (u + v) n at hK
    filter_upwards [hK] with n hn
    exact hn.trans (hlower' n)
  apply le_antisymm
  · apply (limsup_le_iff hwBelow.isCoboundedUnder_le hwAbove).mpr
    intro y hy
    simpa only [add_sub_cancel] using hupper' (y - γ) (sub_pos.mpr hy)
  · have hsum := le_limsup_add hbAbove hbBelow.isCoboundedUnder_le
      hv.isBoundedUnder_le hv.isBoundedUnder_ge
    have hmono : limsup (u + v) atTop ≤ limsup w atTop :=
      limsup_le_limsup (Eventually.of_forall hlower') hsumBelow.isCoboundedUnder_le hwAbove
    rw [hv.liminf_eq, add_zero] at hsum
    exact (show γ ≤ limsup (u + v) atTop by simpa only [u, hbL] using hsum).trans hmono

/-- Both normalized limsups in (4.11), from precisely the numerical point
quantile lower bound and the moment estimates used in that step. -/
theorem pointMomentEnvelope_limsup
    (A b : ℕ → ℝ) (χ η c : ℝ) (hη : 0 < η) (hc : 0 < c)
    (hA : ∀ n, 0 < A n) (hb : ∀ n, 0 < b n)
    (hbAbove : IsBoundedUnder (· ≤ ·) atTop
      (fun n : ℕ => Real.log (b n) / Real.log 2 / n))
    (hbBelow : IsBoundedUnder (· ≥ ·) atTop
      (fun n : ℕ => Real.log (b n) / Real.log 2 / n))
    (hbL : limsup (fun n : ℕ => Real.log (b n) / Real.log 2 / n) atTop = -χ)
    (hlower : ∀ n, c * b n ≤ A n)
    (hupper : ∀ ε : ℝ, 0 < ε → ∃ C > 0, ∀ n : ℕ,
      A n ≤ C * (2 : ℝ) ^ ((-χ + ε) * n)) :
    limsup (fun n : ℕ => Real.log (A n) / Real.log 2 / n) atTop = -χ ∧
    limsup (fun n : ℕ => Real.log (pointMomentEnvelope A χ η n) / Real.log 2 / n)
      atTop = -χ := by
  constructor
  · exact normalizedLog2_limsup_of_quantile_and_moment_bounds A b c (-χ) hc
      hA hb hbAbove hbBelow hbL hlower hupper
  · apply normalizedLog2_limsup_of_quantile_and_moment_bounds
      (pointMomentEnvelope A χ η) b c (-χ) hc
      (pointMomentEnvelope_pos A χ η hA) hb hbAbove hbBelow hbL
      (fun n => (hlower n).trans (le_pointMomentEnvelope A χ η n))
    intro ε hε
    obtain ⟨C, hC, hAC⟩ := hupper ε hε
    exact ⟨C, hC, pointMomentEnvelope_exponentialBound A χ η ε C hC.le
      (by linarith) hAC⟩

#print axioms pointMomentEnvelope_ratio
#print axioms pointMomentEnvelope_exponentialBound
#print axioms pointMomentEnvelope_limsup

end PositiveQMetric
