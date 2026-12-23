import NonposCharge.Defs.S04
import NonposCharge.Proofs.S16Neg
import NonposCharge.Proofs.S02LipMargins

/-!
# Lemma 4.4 (`lem:negmom`): negative moments of the masses

The case `b = β`, `I = {1,…,d}` of `negative_moments_general` (Lemma 16.17 without the finite support), for the uniform probability measure on
`B(0,ρ₀)`. `β² < 2d` is in `parameter_margins`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

theorem volume_cube (a : Fin d → ℝ) {ϱ : ℝ} (hϱ : 0 ≤ ϱ) :
    volume {x : Space d | ∀ i ∈ (Finset.univ : Finset (Fin d)), a i ≤ x i ∧ x i ≤ a i + ϱ} = ENNReal.ofReal (ϱ ^ d) := by
  have h : {x : Space d | ∀ i ∈ (Finset.univ : Finset (Fin d)), a i ≤ x i ∧ x i ≤ a i + ϱ} =
      (WithLp.ofLp : Space d → Fin d → ℝ) ⁻¹' Icc a fun i => a i + ϱ := by
    ext x; simp [Pi.le_def, forall_and]
  rw [h, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  simp [ENNReal.ofReal_pow hϱ]

/-- **Lemma 4.4** (`lem:negmom`). -/
theorem mesh_mass_negative_moments [NeZero d] (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0)
    {v : ℝ} (hv : 0 < v) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (t : ℝ≥0),
      ∫⁻ ω, (S.mu ξ 0 t ω (Metric.closedBall 0 rhoZero)) ^ (-v) ∂P ≤ ENNReal.ofReal C := by
  obtain ⟨hβ, hβ2⟩ := (parameter_margins hd K hξ hq).2.2.1
  set β := betaPar d ξ with hβdef
  set B : Set (Space d) := Metric.closedBall 0 rhoZero with hB
  have hρ : (0 : ℝ) < rhoZero := by norm_num [rhoZero]
  have hB0 : volume B ≠ 0 := (Metric.measure_closedBall_pos volume 0 hρ).ne'
  have hBt : volume B ≠ ∞ := measure_closedBall_lt_top.ne
  have hBm : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  set V : ℝ := (volume B).toReal with hV
  have hV0 : 0 < V := ENNReal.toReal_pos hB0 hBt
  have hVB : volume B = ENNReal.ofReal V := (ENNReal.ofReal_toReal hBt).symm
  have hcard : ((Finset.univ : Finset (Fin d)).card : ℝ) = d := by simp
  have hb2 : β ^ 2 < 2 * (Finset.univ : Finset (Fin d)).card := by
    rw [hcard, ← Real.sq_sqrt (show (0 : ℝ) ≤ 2 * d by positivity)]
    exact pow_lt_pow_left₀ hβ2 hβ.le two_ne_zero
  have hA : 1 ≤ max 1 V⁻¹ := le_max_left _ _
  obtain ⟨C, hC, h⟩ := negative_moments_general K (I := Finset.univ) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ hβ.le hb2 hA hv
  have : IsProbabilityMeasure (cond (volume : Measure (Space d)) B) := cond_isProbabilityMeasure_of_finite hB0 hBt
  refine ⟨V ^ (-v) * C, by positivity, fun {Ω _ P} S t => ?_⟩
  have hspread : SpreadB Finset.univ (max 1 V⁻¹) 0 t (cond (volume : Measure (Space d)) B) := fun a ϱ hϱ => by
    have h0 : 0 ≤ ϱ := (scale_pos _).le.trans hϱ
    rw [cond_apply hBm, Real.rpow_zero, one_mul, Finset.card_univ, Fintype.card_fin, hVB, ← ENNReal.ofReal_inv_of_pos hV0]
    refine (mul_le_mul' le_rfl ((measure_mono inter_subset_right).trans_eq (volume_cube a h0))).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hsupp : cond (volume : Measure (Space d)) B (cbox 0 (max 1 V⁻¹))ᶜ = 0 := by
    have hsub : B ⊆ cbox 0 (max 1 V⁻¹) := fun x hx i => by
      have h1 : ‖(x - 0) i‖ ≤ ‖x - 0‖ := PiLp.norm_apply_le _ i
      rw [PiLp.sub_apply, Real.norm_eq_abs, sub_zero x] at h1
      have h2 : ‖x‖ ≤ rhoZero := mem_closedBall_zero_iff.1 hx
      have h3 : rhoZero ≤ 1 := by norm_num [rhoZero]
      exact h1.trans (h2.trans (h3.trans hA))
    rw [cond_apply hBm, (disjoint_compl_right_iff_subset.2 hsub).inter_eq, measure_empty, mul_zero]
  have heq : ∀ ω, S.mu ξ 0 t ω B = volume B * massB S β 0 t (cond volume B) ω := fun ω => by
    rw [Setup.mu, withDensity_apply _ hBm, massB, ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel hB0 hBt, one_mul]
    simp only [wB, Nat.cast_zero, hβdef]
  have hpow : ∀ ω, (S.mu ξ 0 t ω B) ^ (-v) = ENNReal.ofReal (V ^ (-v)) * massB S β 0 t (cond volume B) ω ^ (-v) := fun ω => by
    have hne : massB S β 0 t (cond volume B) ω ≠ 0 := massB_ne_zero S β t.2 (cond volume B) ω
    rw [heq, ENNReal.mul_rpow_of_ne_zero hB0 hne, hVB, ENNReal.ofReal_rpow_of_pos hV0]
  simp only [hpow]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul' le_rfl (h S t t.2 _ hspread hsupp)

end NonposCharge.Proofs
