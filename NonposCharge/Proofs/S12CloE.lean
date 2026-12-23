import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-!
# Lemma 12.2 (`lem:close`), fifth part: averages along an orbit

`avg_tendsto_zero`: let `θ` be a continuous map of a compact metrizable space `Y`, and `0 ≤ f` a function such that for every `θ`-invariant probability measure `Π`, `f(u_k) → 0` for `Π`-almost every `y` and all `u_k → y`.
Then `(J+1)⁻¹ ∑_{j=J}^{2J} f(θ^j ω) → 0` for every `ω`. A limit point of the averages of the point masses at `θ^j ω` is a `θ`-invariant probability measure (Step 1 of the text). `f` need not be measurable.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace NonposCharge.Proofs.Clo12

variable {Y : Type*} [MeasurableSpace Y]

/-- `(J+1)⁻¹ ∑_{j=J}^{2J} δ_{θ^j ω}` -/
def orbMeas (θ : Y → Y) (ω : Y) (J : ℕ) : Measure Y := ((J : ℝ≥0∞) + 1)⁻¹ • ∑ j ∈ Finset.Icc J (2 * J), Measure.dirac (θ^[j] ω)

theorem card_Icc (J : ℕ) : (Finset.Icc J (2 * J)).card = J + 1 := by rw [Nat.card_Icc]; omega

theorem inv_mul_succ (J : ℕ) : ((J : ℝ≥0∞) + 1)⁻¹ * ((J : ℝ≥0∞) + 1) = 1 := ENNReal.inv_mul_cancel (by simp) (by finiteness)

instance (θ : Y → Y) (ω : Y) (J : ℕ) : IsProbabilityMeasure (orbMeas θ ω J) := ⟨by
  rw [orbMeas, Measure.smul_apply, Measure.finsetSum_apply]
  simp only [measure_univ, Finset.sum_const, card_Icc, smul_eq_mul, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
  exact inv_mul_succ J⟩

theorem orbMeas_apply (θ : Y → Y) (ω : Y) (J : ℕ) {C : Set Y} (hC : MeasurableSet C) :
    orbMeas θ ω J C = ((J : ℝ≥0∞) + 1)⁻¹ * ∑ j ∈ Finset.Icc J (2 * J), C.indicator 1 (θ^[j] ω) := by
  rw [orbMeas, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
  simp only [Measure.dirac_apply' _ hC]

variable [TopologicalSpace Y] [BorelSpace Y]

theorem integral_orbMeas (θ : Y → Y) (ω : Y) (J : ℕ) (φ : Y →ᵇ ℝ) :
    ∫ y, φ y ∂orbMeas θ ω J = ((J : ℝ) + 1)⁻¹ * ∑ j ∈ Finset.Icc J (2 * J), φ (θ^[j] ω) := by
  have hm := φ.continuous.measurable.stronglyMeasurable
  rw [orbMeas, integral_smul_measure, integral_finsetSum_measure fun j _ => φ.integrable _]
  simp only [integral_dirac' _ _ hm, smul_eq_mul]
  congr 1
  rw [ENNReal.toReal_inv, ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_natCast, ENNReal.toReal_one]

theorem integral_shift_sub {θ : Y → Y} (hθ : Continuous θ) (ω : Y) (J : ℕ) (φ : Y →ᵇ ℝ) :
    |∫ y, φ.compContinuous ⟨θ, hθ⟩ y ∂orbMeas θ ω J - ∫ y, φ y ∂orbMeas θ ω J| ≤ 2 * ‖φ‖ * (1 / ((J : ℝ) + 1)) := by
  rw [integral_orbMeas, integral_orbMeas, ← mul_sub, ← Finset.sum_sub_distrib]
  have h1 : ∑ j ∈ Finset.Icc J (2 * J), (φ.compContinuous ⟨θ, hθ⟩ (θ^[j] ω) - φ (θ^[j] ω)) = φ (θ^[2 * J + 1] ω) - φ (θ^[J] ω) := by
    have h2 := Finset.sum_Ico_sub (fun j => φ (θ^[j] ω)) (show J ≤ 2 * J + 1 by omega)
    rw [← h2]
    refine Finset.sum_congr (by ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega) fun j _ => ?_
    rw [Function.iterate_succ_apply']
    rfl
  have hJ : (0 : ℝ) < (J : ℝ) + 1 := by positivity
  rw [h1, abs_mul, abs_of_pos (inv_pos.2 hJ), mul_comm, one_div]
  refine mul_le_mul_of_nonneg_right ?_ (inv_pos.2 hJ).le
  have h3 := φ.norm_coe_le_norm (θ^[2 * J + 1] ω)
  have h4 := φ.norm_coe_le_norm (θ^[J] ω)
  rw [Real.norm_eq_abs] at h3 h4
  have h5 := abs_sub (φ (θ^[2 * J + 1] ω)) (φ (θ^[J] ω))
  linarith

theorem avg_tendsto_zero [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y] {θ : Y → Y} (hθ : Continuous θ) (ω : Y) (f : Y → ℝ≥0∞) (hf : ∀ y, f y ≤ 1)
    (H : ∀ Pi : Measure Y, IsProbabilityMeasure Pi → MeasurePreserving θ Pi Pi → ∀ᵐ y ∂Pi, ∀ u : ℕ → Y, Tendsto u atTop (𝓝 y) →
      Tendsto (fun k => f (u k)) atTop (𝓝 0)) :
    Tendsto (fun J : ℕ => (∑ j ∈ Finset.Icc J (2 * J), f (θ^[j] ω)) / ((J : ℝ≥0∞) + 1)) atTop (𝓝 0) := by
  let _ := TopologicalSpace.metrizableSpaceMetric Y
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  by_contra hcon
  have hfr : ∃ᶠ J : ℕ in atTop, ¬ (∑ j ∈ Finset.Icc J (2 * J), f (θ^[j] ω)) / ((J : ℝ≥0∞) + 1) ≤ ε := not_eventually.1 hcon
  let l : Filter ℕ := atTop ⊓ 𝓟 {J | ¬ (∑ j ∈ Finset.Icc J (2 * J), f (θ^[j] ω)) / ((J : ℝ≥0∞) + 1) ≤ ε}
  have hne : l.NeBot := frequently_mem_iff_neBot.1 hfr
  let 𝒰 := Ultrafilter.of l
  have h𝒰 : (𝒰 : Filter ℕ) ≤ l := Ultrafilter.of_le l
  let π : ℕ → ProbabilityMeasure Y := fun J => ⟨orbMeas θ ω J, inferInstance⟩
  obtain ⟨Pi, -, hPi⟩ := isCompact_univ.ultrafilter_le_nhds (𝒰.map π) (by simp)
  have hlim : Tendsto π 𝒰 (𝓝 Pi) := hPi
  have hint := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim
  -- the limit is invariant
  have hinv : MeasurePreserving θ (Pi : Measure Y) Pi := by
    refine ⟨hθ.measurable, ?_⟩
    have : IsProbabilityMeasure ((Pi : Measure Y).map θ) := (Measure.isProbabilityMeasure_map_iff hθ.measurable.aemeasurable).2 inferInstance
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ => ?_
    rw [integral_map hθ.measurable.aemeasurable φ.continuous.measurable.aestronglyMeasurable]
    have h1 := (hint (φ.compContinuous ⟨θ, hθ⟩)).sub (hint φ)
    have h2 : Tendsto (fun J : ℕ => 2 * ‖φ‖ * (1 / ((J : ℝ) + 1))) 𝒰 (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * ‖φ‖)
      rw [mul_zero] at this
      exact this.mono_left (h𝒰.trans inf_le_left)
    have h3 := tendsto_nhds_unique h1 (squeeze_zero_norm (fun J => integral_shift_sub hθ ω J φ) h2)
    exact sub_eq_zero.1 h3
  -- the closed set
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  let C : Set Y := closure {y | ε / 2 ≤ f y}
  have hC : (Pi : Measure Y) C = 0 := by
    refine measure_mono_null (fun y hy => ?_) (ae_iff.1 (H Pi inferInstance hinv))
    intro h
    obtain ⟨u, hu, hu'⟩ := mem_closure_iff_seq_limit.1 hy
    obtain ⟨k, hk⟩ := ((h u hu').eventually (gt_mem_nhds hε2)).exists
    exact absurd hk (not_lt.2 (hu k))
  have h4 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim (isClosed_closure (s := {y | ε / 2 ≤ f y}))
  have h5 : ∀ᶠ J in (𝒰 : Filter ℕ), orbMeas θ ω J C < ε / 2 := eventually_lt_of_limsup_lt (h4.trans_lt (hC.trans_lt hε2))
  obtain ⟨J, h6, h7⟩ := (h5.and (h𝒰 (mem_inf_of_right (mem_principal_self _)))).exists
  refine h7 ?_
  have h8 : ∀ y, f y ≤ ε / 2 + C.indicator 1 y := fun y => by
    by_cases hy : y ∈ C
    · rw [indicator_of_mem hy]; exact (hf y).trans le_add_self
    · exact (not_le.1 fun h => hy (subset_closure h)).le.trans le_self_add
  have h9 : ∑ j ∈ Finset.Icc J (2 * J), f (θ^[j] ω) ≤ ((J : ℝ≥0∞) + 1) * (ε / 2) + ∑ j ∈ Finset.Icc J (2 * J), C.indicator 1 (θ^[j] ω) := by
    refine (Finset.sum_le_sum fun j _ => h8 _).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, card_Icc, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  rw [orbMeas_apply _ _ _ isClosed_closure.measurableSet] at h6
  rw [div_eq_mul_inv, mul_comm]
  refine (mul_le_mul' le_rfl h9).trans ?_
  rw [mul_add, ← mul_assoc, inv_mul_succ, one_mul]
  exact (add_le_add le_rfl h6.le).trans_eq (ENNReal.add_halves ε)

end NonposCharge.Proofs.Clo12
