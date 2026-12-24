import OddDimQuantumCones.ShSharp
import OddDimQuantumCones.ShVar
import OddDimQuantumCones.ShTransfer
import OddDimQuantumCones.VkNoDeriv

/-!
# Theorem 7.1 from its two inputs

`sharpRegularity_of`: the theorem for the moving average. `theorem71_of`: the theorem for the radial process of the field. The
bounds pass through the equality of the laws (Theorem A); the absence of a mean-square derivative follows from the lower bound
of the variance.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open GMCTilings

namespace OddDimQuantumCones.Sh

variable {m : ℕ}

lemma ae_topDeriv_incr (hm : 1 ≤ m) (hD : DerivInput m) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : Ω → C(ℝ, ℝ)} (hB : IsBMPath B P) (s t : ℝ) :
    (fun ω => topConv m (B ω) s - topConv m (B ω) t) =ᵐ[P] fun ω => topDeriv m B s ω - topDeriv m B t ω := by
  filter_upwards [hB.ae_polyGrowth] with ω h using (topDeriv_incr hm hD h s t).symm

lemma integral_sq_topDeriv (hm : 1 ≤ m) (hD : DerivInput m) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : Ω → C(ℝ, ℝ)} (hB : IsBMPath B P) (s t : ℝ) :
    ∫ ω, (topDeriv m B s ω - topDeriv m B t ω) ^ 2 ∂P = ∫ ω, (topConv m (B ω) s - topConv m (B ω) t) ^ 2 ∂P :=
  integral_congr_ae (by filter_upwards [ae_topDeriv_incr hm hD hB s t] with ω h; rw [h])

/-- Theorem 7.1 for the moving average of a two-sided Brownian motion, from `DerivInput` and `HolderInput`. -/
theorem sharpRegularity_of (hm : 1 ≤ m) (hD : DerivInput m) (hH : HolderInput m)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : Ω → C(ℝ, ℝ)} (hB : IsBMPath B P) :
    (∀ᵐ ω ∂P, ContDiff ℝ ((m - 1 : ℕ) : WithTop ℕ∞) (maPath (2 * m + 1) (B ω)) ∧
      ∀ α ∈ Ioo (0 : ℝ) 1, ∀ T : ℝ, ∃ C : ℝ, ∀ s ∈ Icc (-T) T, ∀ t ∈ Icc (-T) T,
        |topDeriv m B s ω - topDeriv m B t ω| ≤ C * |s - t| ^ α) ∧
    (∃ c C r₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < r₀ ∧ r₀ < 1 ∧ ∀ t r : ℝ, r ≠ 0 → |r| ≤ r₀ →
      MemLp (fun ω => topDeriv m B (t + r) ω - topDeriv m B t ω) 2 P ∧
      c * (r ^ 2 * Real.log (1 / |r|)) ≤ ∫ ω, (topDeriv m B (t + r) ω - topDeriv m B t ω) ^ 2 ∂P ∧
      ∫ ω, (topDeriv m B (t + r) ω - topDeriv m B t ω) ^ 2 ∂P ≤ C * (r ^ 2 * Real.log (1 / |r|))) ∧
    (∀ t : ℝ, ¬ ∃ L : Ω → ℝ, MemLp L 2 P ∧
      Tendsto (fun r => ∫ ω, ((topDeriv m B (t + r) ω - topDeriv m B t ω) / r - L ω) ^ 2 ∂P) (𝓝[≠] 0) (𝓝 0)) := by
  have hL : ∀ s t : ℝ, MemLp (fun ω => topDeriv m B s ω - topDeriv m B t ω) 2 P := fun s t =>
    (memLp_congr_ae (ae_topDeriv_incr hm hD hB s t)).1 (memLp_topConv_incr hm hB s t)
  obtain ⟨c, C, r₀, hc, hC, hr₀, hr₁, hb⟩ := topConv_incr_bounds hm
  refine ⟨ae_maPath_mem_good hm hD hH hB, ⟨c, C, r₀, hc, hC, hr₀, hr₁, fun t r hr hrr => ⟨hL _ _, ?_⟩⟩, ?_⟩
  · rw [integral_sq_topDeriv hm hD hB]
    exact hb hB t r hr hrr
  · rintro t ⟨L, hL2, hT⟩
    refine Vk.no_ms_deriv hc hr₀ (Y := fun s ω => topDeriv m B s ω) (t := t)
      (fun r hr hrr => ?_) ⟨L, hL2, tendsto_eLpNorm_of_integral_sq (Eventually.of_forall fun r => ?_) hT⟩
    · rw [integral_sq_topDeriv hm hD hB]
      exact (hb hB t r hr hrr).1
    · have h := ((hL (t + r) t).const_mul r⁻¹).sub hL2
      simp only [div_eq_inv_mul]
      exact h

open HigherDimLQGMetric

/-- Theorem 7.1 for the field, from `DerivInput` and `HolderInput`. -/
theorem theorem71_of (d m : ℕ) (hdm : d = 2 * m + 1) (hd : 3 ≤ d) (hD : DerivInput m)
    (hH : HolderInput m) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → DistRd d} (hh : IsNormalizedLGF h P) :
    ∃ X : Ω → ℝ → ℝ,
      (∀ t : ℝ, ∀ᵐ ω ∂P, X ω t = sphereAvg (h ω) (Real.exp (-t)) 0) ∧
      (∀ ω, ContDiff ℝ ((m - 1 : ℕ) : WithTop ℕ∞) (X ω) ∧
        ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ T : ℝ, ∃ C : ℝ, ∀ s ∈ Set.Icc (-T) T, ∀ t ∈ Set.Icc (-T) T,
          |iteratedDeriv (m - 1) (X ω) s - iteratedDeriv (m - 1) (X ω) t| ≤ C * |s - t| ^ α) ∧
      (∃ c C δ : ℝ, 0 < c ∧ 0 < C ∧ 0 < δ ∧ ∀ t r : ℝ, r ≠ 0 → |r| < δ →
        c * (r ^ 2 * Real.log (1 / |r|)) ≤
            ∫ ω, (iteratedDeriv (m - 1) (X ω) (t + r) - iteratedDeriv (m - 1) (X ω) t) ^ 2 ∂P ∧
          ∫ ω, (iteratedDeriv (m - 1) (X ω) (t + r) - iteratedDeriv (m - 1) (X ω) t) ^ 2 ∂P ≤
            C * (r ^ 2 * Real.log (1 / |r|))) ∧
      ∀ t : ℝ, ¬ ∃ Z : Ω → ℝ, MemLp Z 2 P ∧
        Tendsto (fun r : ℝ => eLpNorm (fun ω =>
            (iteratedDeriv (m - 1) (X ω) (t + r) - iteratedDeriv (m - 1) (X ω) t) / r - Z ω) 2 P)
          (𝓝[≠] 0) (𝓝 0) := by
  subst hdm
  have hm : 1 ≤ m := by omega
  obtain ⟨hreg, ⟨c, C, r₀, hc, hC, hr₀, -, hb⟩, -⟩ := sharpRegularity_of hm hD hH isBMPath_id
  obtain ⟨X, -, hXh, hXg, hXi⟩ := exists_regular_version (2 * m + 1) (m - 1) ⟨m, rfl⟩ (by omega) hreg hh
  have hI : ∀ s t : ℝ, ∫ ω, (iteratedDeriv (m - 1) (X ω) s - iteratedDeriv (m - 1) (X ω) t) ^ 2 ∂P =
      ∫ w, (topDeriv m id s w - topDeriv m id t w) ^ 2 ∂twoSidedWienerLaw := fun s t => (hXi s t).sq.integral_eq
  refine ⟨fun ω => X ω, fun t => hXh.mono fun ω hω => hω t, hXg, ⟨c, C, r₀, hc, hC, hr₀, fun t r hr hrr => ?_⟩,
    fun t => ?_⟩
  · rw [hI]
    exact (hb t r hr hrr.le).2
  · refine Vk.no_ms_deriv hc hr₀ (Y := fun s ω => iteratedDeriv (m - 1) (X ω) s) (t := t) fun r hr hrr => ?_
    rw [hI]
    exact (hb t r hr hrr).2.1

end OddDimQuantumCones.Sh
