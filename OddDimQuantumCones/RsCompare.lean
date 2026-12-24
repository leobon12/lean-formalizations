import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Proposition 7.2 (ii): the case analysis

Second moments of the `j`-th differences at `0`: those of `S` are of order `r^{2m} log(1/r)` for `j = m`, those of the output
`D + N` of a finite linear system are of order `r^{2ℓ+3}` (`j = ℓ + 2 ≤ m`) or at most `C r^{2m}` (`j = m`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology fwdDiff

namespace OddDimQuantumCones.Rs

/-- The `j`-th forward difference with step `r` at `0`. -/
def dif (j : ℕ) (r : ℝ) (f : ℝ → ℝ) : ℝ := (Δ_[r]^[j]) f 0

/-- The binomial form. -/
lemma dif_eq_sum (j : ℕ) (r : ℝ) (f : ℝ → ℝ) :
    dif j r f = ∑ i ∈ Finset.range (j + 1), ((-1 : ℝ) ^ (j - i) * (j.choose i : ℝ)) * f (i * r) := by
  unfold dif
  rw [fwdDiff_iter_eq_sum_shift]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [zsmul_eq_mul]

lemma dif_congr {j : ℕ} {r : ℝ} (hr : 0 ≤ r) {f g : ℝ → ℝ} (h : ∀ t, 0 ≤ t → f t = g t) : dif j r f = dif j r g := by
  rw [dif_eq_sum, dif_eq_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [h _ (by positivity)]

lemma dif_add (j : ℕ) (r : ℝ) (f g : ℝ → ℝ) : dif j r (fun t => f t + g t) = dif j r f + dif j r g := by
  simp only [dif_eq_sum, mul_add, Finset.sum_add_distrib]

lemma tendsto_mul_log_inv : Tendsto (fun r : ℝ => r * Real.log (1 / r)) (𝓝[>] 0) (𝓝 0) := by
  have h := (Real.continuous_negMulLog.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  rw [Real.negMulLog_zero] at h
  refine h.congr fun r => ?_
  simp [Real.negMulLog]

lemma tendsto_log_inv : Tendsto (fun r : ℝ => Real.log (1 / r)) (𝓝[>] 0) atTop := by
  refine (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).congr fun r => ?_
  simp

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **The comparison.** No process is both `S`-like and the output of a finite linear system. -/
theorem compare_false {m : ℕ} {U D N : Ω → ℝ → ℝ}
    (hUDN : ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → U ω t = D ω t + N ω t)
    (hUi : ∀ j r, Integrable (fun ω => dif j r (U ω) ^ 2) P)
    (hDi : ∀ j r, 0 < r → Integrable (fun ω => dif j r (D ω) ^ 2) P)
    (hNi : ∀ j r, 0 < r → Integrable (fun ω => dif j r (N ω) ^ 2) P)
    (hU_le : ∀ j, 1 ≤ j → j ≤ m → ∃ C : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∫ ω, dif j r (U ω) ^ 2 ∂P ≤ C * (r ^ (2 * j) * Real.log (1 / r)))
    (hU_ge : ∃ c : ℝ, 0 < c ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
      c * (r ^ (2 * m) * Real.log (1 / r)) ≤ ∫ ω, dif m r (U ω) ^ 2 ∂P)
    (hD : ∀ j, ∃ C : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∫ ω, dif j r (D ω) ^ 2 ∂P ≤ C * r ^ (2 * j))
    (hN : (∃ l, l + 2 ≤ m ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
        c * r ^ (2 * l + 3) ≤ ∫ ω, dif (l + 2) r (N ω) ^ 2 ∂P) ∨
      ∃ C : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∫ ω, dif m r (N ω) ^ 2 ∂P ≤ C * r ^ (2 * m + 1)) : False := by
  have hae : ∀ j r, 0 < r → ∀ᵐ ω ∂P, dif j r (U ω) = dif j r (D ω) + dif j r (N ω) := fun j r hr => by
    filter_upwards [hUDN] with ω hω
    rw [dif_congr hr.le hω, dif_add]
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := eventually_mem_nhdsWithin
  rcases hN with ⟨l, hl, c, hc, hNl⟩ | ⟨C, hNu⟩
  · obtain ⟨C₁, h1⟩ := hU_le (l + 2) (by omega) hl
    obtain ⟨C₂, h2⟩ := hD (l + 2)
    have hlim : Tendsto (fun r : ℝ => 2 * C₁ * (r * Real.log (1 / r)) + 2 * C₂ * r) (𝓝[>] 0) (𝓝 0) := by
      have := (tendsto_mul_log_inv.const_mul (2 * C₁)).add
        ((tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0))).const_mul (2 * C₂))
      simpa using this
    obtain ⟨r, hr, h1, h2, h3, h4⟩ := (hpos.and (h1.and (h2.and (hNl.and (hlim.eventually (gt_mem_nhds hc)))))).exists
    have h5 : ∫ ω, dif (l + 2) r (N ω) ^ 2 ∂P ≤
        2 * ∫ ω, dif (l + 2) r (U ω) ^ 2 ∂P + 2 * ∫ ω, dif (l + 2) r (D ω) ^ 2 ∂P := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add ((hUi _ _).const_mul 2) ((hDi _ _ hr).const_mul 2)]
      refine integral_mono_ae (hNi _ _ hr) (((hUi _ _).const_mul 2).add ((hDi _ _ hr).const_mul 2)) ?_
      filter_upwards [hae (l + 2) r hr] with ω hω
      have h6 : dif (l + 2) r (N ω) = dif (l + 2) r (U ω) - dif (l + 2) r (D ω) := by linarith
      rw [h6]
      nlinarith [sq_nonneg (dif (l + 2) r (U ω) + dif (l + 2) r (D ω))]
    have h6 : c * r ^ (2 * l + 3) ≤ r ^ (2 * l + 3) * (2 * C₁ * (r * Real.log (1 / r)) + 2 * C₂ * r) := by
      calc c * r ^ (2 * l + 3) ≤ 2 * (C₁ * (r ^ (2 * (l + 2)) * Real.log (1 / r))) + 2 * (C₂ * r ^ (2 * (l + 2))) := by
            linarith
        _ = _ := by ring
    have h7 : 0 < r ^ (2 * l + 3) := by positivity
    nlinarith
  · obtain ⟨c, hc, h1⟩ := hU_ge
    obtain ⟨C₂, h2⟩ := hD m
    obtain ⟨r, hr, hr1, h1, h2, h3, h4⟩ := (hpos.and ((eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds one_pos)).and (h1.and (h2.and (hNu.and
        (tendsto_log_inv.eventually (eventually_gt_atTop ((2 * C₂ + 2 * |C|) / c)))))))).exists
    have h5 : ∫ ω, dif m r (U ω) ^ 2 ∂P ≤
        2 * ∫ ω, dif m r (D ω) ^ 2 ∂P + 2 * ∫ ω, dif m r (N ω) ^ 2 ∂P := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add ((hDi _ _ hr).const_mul 2) ((hNi _ _ hr).const_mul 2)]
      refine integral_mono_ae (hUi _ _) (((hDi _ _ hr).const_mul 2).add ((hNi _ _ hr).const_mul 2)) ?_
      filter_upwards [hae m r hr] with ω hω
      rw [hω]
      nlinarith [sq_nonneg (dif m r (D ω) - dif m r (N ω))]
    have h7 : 0 < r ^ (2 * m) := by positivity
    have h8 : C * r ^ (2 * m + 1) ≤ |C| * r ^ (2 * m) := by
      refine mul_le_mul (le_abs_self C) ?_ (by positivity) (abs_nonneg C)
      exact pow_le_pow_of_le_one hr.le hr1.le (by omega)
    have h9 : 2 * C₂ + 2 * |C| < c * Real.log (1 / r) := by
      rw [div_lt_iff₀ hc] at h4; linarith
    nlinarith

end OddDimQuantumCones.Rs
