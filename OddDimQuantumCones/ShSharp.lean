import OddDimQuantumCones.ShTop
import OddDimQuantumCones.ShMeas
import OddDimQuantumCones.ShNoMs
import LBMHigherDim.Sphere.Holder

/-!
# Theorem 7.1 for the moving average: the regularity of the paths
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open GMCTilings

namespace OddDimQuantumCones.Sh

/-- Large exponents suffice for `HolderPath`. -/
lemma holderPath_of_large {g : ℝ → ℝ} (h : ∀ β ∈ Ioo (1 / 2 : ℝ) 1, ∀ T : ℝ, ∃ C : ℝ, ∀ s ∈ Icc (-T) T,
    ∀ t ∈ Icc (-T) T, |g s - g t| ≤ C * |s - t| ^ β) : HolderPath g := by
  intro α hα T
  have hβ : max α (3 / 4) ∈ Ioo (1 / 2 : ℝ) 1 := ⟨lt_max_of_lt_right (by norm_num), max_lt hα.2 (by norm_num)⟩
  obtain ⟨C, hC⟩ := h _ hβ T
  set β := max α (3 / 4)
  have hαβ : α ≤ β := le_max_left _ _
  refine ⟨|C| * (2 * |T|) ^ (β - α), fun s hs t ht => (hC s hs t ht).trans ?_⟩
  refine (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg (abs_nonneg _) _)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rcases (abs_nonneg (s - t)).eq_or_lt with h0 | h0
  · have hβ0 : β ≠ 0 := by have := hβ.1; intro hh; linarith
    rw [← h0, Real.zero_rpow hβ0]
    positivity
  · have e : |s - t| ^ β = |s - t| ^ (β - α) * |s - t| ^ α := by
      rw [← Real.rpow_add h0]; ring_nf
    rw [e]
    refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow h0.le ?_ (by linarith)) (Real.rpow_nonneg h0.le _)
    have := le_abs_self T
    rw [abs_le]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]

/-- The top derivative of the moving average, as a function of `ω`. -/
noncomputable def topDeriv (m : ℕ) {Ω : Type*} (B : Ω → C(ℝ, ℝ)) (t : ℝ) (ω : Ω) : ℝ :=
  iteratedDeriv (m - 1) (maPath (2 * m + 1) (B ω)) t

/-- The moving average of a path is `C^{m-1}`, and the increments of its top derivative are those of `topConv`. -/
def DerivInput (m : ℕ) : Prop := ∀ ω : ℝ → ℝ, Continuous ω → PolyGrowth ω →
  ContDiff ℝ ((m - 1 : ℕ) : WithTop ℕ∞) (Sd (2 * m + 1) ω) ∧
    ∀ s t : ℝ, iteratedDeriv (m - 1) (Sd (2 * m + 1) ω) s - iteratedDeriv (m - 1) (Sd (2 * m + 1) ω) t =
      topConv m ω s - topConv m ω t

/-- The Hölder estimate: `topConv` raises the Hölder exponent by `1/2`. -/
def HolderInput (m : ℕ) : Prop := ∀ ω : ℝ → ℝ, Continuous ω → PolyGrowth ω → ∀ δ ∈ Ioo (0 : ℝ) (1 / 2), ∀ T : ℝ,
  (∃ C : ℝ, ∀ s ∈ Icc (-(T + 2)) (T + 2), ∀ t ∈ Icc (-(T + 2)) (T + 2), |ω s - ω t| ≤ C * |s - t| ^ δ) →
    ∃ C : ℝ, ∀ s ∈ Icc (-T) T, ∀ t ∈ Icc (-T) T, |topConv m ω s - topConv m ω t| ≤ C * |s - t| ^ (δ + 1 / 2)

variable {m : ℕ}

lemma topDeriv_incr (hm : 1 ≤ m) (hD : DerivInput m) {w : C(ℝ, ℝ)} (h : PolyGrowth w) (s t : ℝ) :
    iteratedDeriv (m - 1) (maPath (2 * m + 1) w) s - iteratedDeriv (m - 1) (maPath (2 * m + 1) w) t =
      topConv m w s - topConv m w t := by
  rw [coe_maPath (by omega) h]
  exact (hD w w.continuous h).2 s t

lemma maPath_mem_good (hm : 1 ≤ m) (hD : DerivInput m) (hH : HolderInput m) {w : C(ℝ, ℝ)} (h : PolyGrowth w)
    (hw : ∀ δ ∈ Ioo (0 : ℝ) (1 / 2), ∀ T : ℝ, ∃ C : ℝ, ∀ s ∈ Icc (-T) T, ∀ t ∈ Icc (-T) T,
      |w s - w t| ≤ C * |s - t| ^ δ) : maPath (2 * m + 1) w ∈ good (m - 1) := by
  refine ⟨?_, holderPath_of_large fun β hβ T => ?_⟩
  · rw [coe_maPath (by omega) h]
    exact (hD w w.continuous h).1
  · have hδ : β - 1 / 2 ∈ Ioo (0 : ℝ) (1 / 2) := ⟨by linarith [hβ.1], by linarith [hβ.2]⟩
    obtain ⟨C, hC⟩ := hH w w.continuous h _ hδ T (hw _ hδ (T + 2))
    refine ⟨C, fun s hs t ht => ?_⟩
    rw [topDeriv_incr hm hD h]
    simpa using hC s hs t ht

/-- The regularity (7.1), almost surely, for the moving average of a Brownian motion. -/
theorem ae_maPath_mem_good (hm : 1 ≤ m) (hD : DerivInput m) (hH : HolderInput m) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : Ω → C(ℝ, ℝ)} (hB : IsBMPath B P) :
    ∀ᵐ ω ∂P, maPath (2 * m + 1) (B ω) ∈ good (m - 1) := by
  filter_upwards [hB.ae_polyGrowth, LBMHigherDim.IsBMPath.ae_holder' hB] with ω h1 h2
  exact maPath_mem_good hm hD hH h1 h2

end OddDimQuantumCones.Sh
