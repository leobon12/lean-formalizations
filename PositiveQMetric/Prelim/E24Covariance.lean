import PositiveQMetric.Prelim.E24Field
import PositiveQMetric.Prelim.E24Rows

noncomputable section

open MeasureTheory ProbabilityTheory HigherDimLFPP Set
open scoped RealInnerProductSpace

namespace PositiveQMetric

/-- The source's coarse covariance estimate, uniform in two positive
mollifications and locations. Cauchy–Schwarz on the common scale range
gives the required ratio, with a deterministic constant depending on γ. -/
theorem e24_coarse_radius_covariance {d : ℕ} (K : NoiseKernel d) (γ : Scale)
    {D : ℝ} (hD : 0 ≤ D) :
    ∃ A : ℝ, 0 < A ∧ ∀ (r s : Scale) (μ ν : ProbabilityMeasure (Rd d))
      (x z y w : Rd d), ‖x-z‖ ≤ D*r.1 → ‖y-w‖ ≤ D*s.1 →
      |⟪e24AveragedCoarse K (e24SplitScale γ r) μ x z,
        e24AveragedCoarse K (e24SplitScale γ s) ν y w⟫| ≤
          A * (min r.1 s.1 / max r.1 s.1) := by
  obtain ⟨A, hA, hi⟩ := e24_averaged_inner_bound K
  let A' := A*D^2/γ.1^2
  have ha' : 0 ≤ A' := by dsimp [A']; positivity
  refine ⟨A'+1, by positivity, fun r s μ ν x z y w hx hy => ?_⟩
  have hb : |⟪e24AveragedCoarse K (e24SplitScale γ r) μ x z,
      e24AveragedCoarse K (e24SplitScale γ s) ν y w⟫| ≤
      A' * (min r.1 s.1 / max r.1 s.1) := by
    refine (hi _ _ μ ν x z y w).trans ?_
    calc
      A * ‖x-z‖ * ‖y-w‖ / (max (e24SplitScale γ r).1 (e24SplitScale γ s).1)^2 ≤
          A * (D*r.1) * (D*s.1) / (max (γ.1*r.1) (γ.1*s.1))^2 := by
        dsimp [e24SplitScale]
        gcongr
        exact mul_nonneg hA.le (mul_nonneg hD r.2.le)
      _ = A' * (min r.1 s.1 / max r.1 s.1) := by
        dsimp [A']
        rcases le_total r.1 s.1 with h | h
        · rw [max_eq_right (mul_le_mul_of_nonneg_left h γ.2.le), min_eq_left h, max_eq_right h]
          field_simp [γ.2.ne', s.2.ne']
        · rw [max_eq_left (mul_le_mul_of_nonneg_left h γ.2.le), min_eq_right h, max_eq_left h]
          field_simp [γ.2.ne', r.2.ne']
  refine hb.trans (mul_le_mul_of_nonneg_right (by linarith) ?_)
  exact div_nonneg (le_min r.2.le s.2.le) ((le_max_left _ _).trans' r.2.le)

/-- For the actual source fields, covariance decays geometrically in the
label index. All analytic hypotheses of the earlier abstract covariance
adapter are discharged by the source kernel construction. -/
theorem e24_actual_covariance_decay {d : ℕ} (K : NoiseKernel d) (γ : Scale)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ A : ℝ, 0 < A ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (W : WN d → Ω → ℝ),
      HigherDimLFPP.IsWhiteNoise P W → ∀ {N : ℕ} (r : Fin N → Scale)
      (z : Fin N → Rd d) (μ : Fin N → ProbabilityMeasure (Rd d))
      (G : Fin N → Rd d → Ω → ℝ),
      (∀ i, E24IsCoarseIncrement P W K (e24SplitScale γ (r i)) (μ i) (z i) (G i)) →
      (∀ i j, i<j → (r j).1 ≤ (1/2:ℝ)^(j.val-i.val)*(r i).1) →
      ∀ (i j : Fin N) (u v : Osc.box (0 : Rd d) R),
      |cov[(fun ω => G i (z i+(r i).1 • (u : Rd d)) ω),
        (fun ω => G j (z j+(r j).1 • (v : Rd d)) ω); P]| ≤
          A*(1/2:ℝ)^Nat.dist i.val j.val := by
  obtain ⟨A, hA, hi⟩ := e24_coarse_radius_covariance K γ
    (D := Real.sqrt d * R) (by positivity)
  refine ⟨A, hA, ?_⟩
  intro Ω _ P _ W hW N r z μ G hG hdec i j u v
  rw [HigherDimLFPP.covariance_congr_ae ((hG i).2.2.2 _) ((hG j).2.2.2 _), hW.cov_eq]
  have hdist (i : Fin N) (u : Osc.box (0 : Rd d) R) :
      ‖z i+(r i).1 • (u : Rd d)-z i‖ ≤ (Real.sqrt d * R)*(r i).1 := by
    have hn : ‖(u : Rd d)‖ ≤ Real.sqrt d * R := by
      simpa only [sub_zero] using Osc.norm_sub_le_of_mem_box hR u.2
    simpa only [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (r i).2.le, mul_comm] using
      mul_le_mul_of_nonneg_left hn (r i).2.le
  exact (hi (r i) (r j) (μ i) (μ j) _ _ _ _ (hdist i u) (hdist j v)).trans
    (mul_le_mul_of_nonneg_left (e24_radius_ratio (fun i => (r i).1)
      (fun i => (r i).2) hdec i j) hA.le)

end PositiveQMetric
