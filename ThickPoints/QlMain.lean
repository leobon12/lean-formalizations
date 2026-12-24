import ThickPoints.QlPiece
import ThickPoints.QbMain
import ThickPoints.QcMain

/-! # M14, part 4: the rotation for one step -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric Module Filter Topology
open PositiveQMetric
open ThickPoints.Qg
open scoped RealInnerProductSpace SchwartzMap

namespace ThickPoints.Ql

variable {m : ℕ} {S : ℝ}

section average
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {w : Space m → H} {a : ℝ}

omit [NormedSpace ℝ H] in
theorem continuous_of_holder (hh : ∀ u v, ‖u - v‖ ≤ 1 → ‖w u - w v‖ ≤ a * √‖u - v‖) : Continuous w := by
  refine continuous_iff_continuousAt.2 fun v => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun u => a * √‖u - v‖) (𝓝 v) (𝓝 0) := by
    have h : Continuous fun u => a * √‖u - v‖ := by fun_prop
    simpa using h.tendsto v
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
  filter_upwards [closedBall_mem_nhds v one_pos] with u hu
  exact hh u v (by rwa [mem_closedBall, dist_eq_norm] at hu)

/-- Averages with an approximate identity. -/
theorem average_le [CompleteSpace H] (φ : 𝓢(Space m, ℝ)) {ε R : ℝ} (h1 : ∫ x, φ x = 1) (h2 : ∫ x, |φ x| * min 1 (√‖x‖) ≤ ε) (ha : 0 ≤ a) (hb : ∀ u, ‖w u‖ ≤ a)
    (hh : ∀ u v, ‖u - v‖ ≤ 1 → ‖w u - w v‖ ≤ a * √‖u - v‖) {u : Space m} (hu : ‖u‖ ≤ R) :
    ‖(∫ v in closedBall (0 : Space m) (R + 1), φ (u - v) • w v) - w u‖ ≤ 2 * a * ε := by
  have hw := continuous_of_holder hh
  have i1 : Integrable fun v => φ (u - v) := φ.integrable.comp_sub_left u
  have i2 : Integrable fun v => φ (u - v) • w v := by
    refine (i1.norm.mul_const a).mono' ((φ.continuous.comp (by fun_prop)).smul hw).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hb v) (norm_nonneg _)
  have i3 : Integrable fun x => |φ x| * min 1 (√‖x‖) := by
    refine φ.integrable.norm.mono' (Continuous.aestronglyMeasurable (φ.continuous.abs.mul (by fun_prop))) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (abs_nonneg _) (min_le_left _ _)
  have e1 : w u = ∫ v, φ (u - v) • w u := by
    rw [integral_smul_const, integral_sub_left_eq_self (fun x => φ x) volume u, h1, one_smul]
  have hBm : MeasurableSet (closedBall (0 : Space m) (R + 1)) := measurableSet_closedBall
  calc ‖(∫ v in closedBall (0 : Space m) (R + 1), φ (u - v) • w v) - w u‖
      = ‖∫ v, ((closedBall (0 : Space m) (R + 1)).indicator (fun v => φ (u - v) • w v) v - φ (u - v) • w u)‖ := by
        rw [integral_sub (i2.indicator hBm) (i1.smul_const _), ← e1, integral_indicator hBm]
    _ ≤ ∫ v, 2 * a * (|φ (u - v)| * min 1 (√‖u - v‖)) := by
        refine norm_integral_le_of_norm_le ((i3.comp_sub_left u).const_mul _) (Eventually.of_forall fun v => ?_)
        have hφ := abs_nonneg (φ (u - v))
        rcases le_total ‖u - v‖ 1 with h | h
        · have hv : v ∈ closedBall (0 : Space m) (R + 1) := by
            rw [mem_closedBall_zero_iff]
            have := norm_sub_le u (u - v)
            rw [sub_sub_cancel] at this; linarith
          rw [indicator_of_mem hv, ← smul_sub, norm_smul, Real.norm_eq_abs, min_eq_right (Real.sqrt_le_one.2 h), norm_sub_rev]
          calc _ ≤ |φ (u - v)| * (a * √‖u - v‖) := mul_le_mul_of_nonneg_left (hh u v h) hφ
            _ ≤ _ := by nlinarith [mul_nonneg hφ (mul_nonneg ha (Real.sqrt_nonneg ‖u - v‖))]
        · rw [min_eq_left (Real.one_le_sqrt.2 h)]
          refine (norm_sub_le _ _).trans ?_
          have h3 : ‖(closedBall (0 : Space m) (R + 1)).indicator (fun v => φ (u - v) • w v) v‖ ≤ |φ (u - v)| * a := by
            refine (norm_indicator_le_norm_self _ _).trans ?_
            rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hb v) hφ
          have h4 : ‖φ (u - v) • w u‖ ≤ |φ (u - v)| * a := by
            rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hb u) hφ
          linarith
    _ = 2 * a * ∫ x, |φ x| * min 1 (√‖x‖) := by
        rw [integral_const_mul, integral_sub_left_eq_self (fun x => |φ x| * min 1 (√‖x‖)) volume u]
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

end average

/-- The dual family: `⟨ψ_v, p_u⟩ = φ(u - v)`, with integrable decay of `⟨ψ_v, ψ_v'⟩`. -/
theorem exists_dual (m : ℕ) (hS : 1 < S) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ψ : Space m → WhiteNoiseIndex (m + 1)) (φ : 𝓢(Space m, ℝ)) (g : Space m → ℝ), Continuous ψ ∧ ∫ x, φ x = 1 ∧ ∫ x, |φ x| * min 1 (√‖x‖) ≤ ε ∧
      (∀ u v, ⟪ψ v, kVec S (pt u 0)⟫ = φ (u - v)) ∧ Integrable g ∧ (∀ x, 0 ≤ g x) ∧ ∀ v v', |⟪ψ v, ψ v'⟫| ≤ g (v - v') := by
  obtain ⟨J, β, χ, hβ, φ, hφ, h1, h2⟩ := Qc.strong_M3 (m := m) (inv_pos.2 (one_pos.trans hS)) (inv_lt_one_of_one_lt₀ hS) continuous_flat hasCompactSupport_flat
    integral_flat_pos.ne' hε
  choose D hD using fun a => exists_dec hS (hβ a) (χ a) (m + 2)
  have hN : m + 1 < m + 2 := by omega
  have hM : 0 ≤ mass (m + 2) S⁻¹ (m + 1) := integral_nonneg fun p => mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _) (Q_pos _).le
  refine ⟨fun v => ∑ a, vec (shift (piece S (β a) (χ a)) (pt v 0)), φ, fun x => ∑ a, ∑ b, D a * D b * mass (m + 2) S⁻¹ (m + 1) * Q (m + 2) x, ?_, h1, h2, fun u v => ?_, ?_, fun x => ?_, fun v v' => ?_⟩
  · refine continuous_finsetSum _ fun a _ => (continuous_vec_shift ((hD a).memLp hN)).comp ?_
    simp only [pt_zero]; exact (incl m).continuous
  · rw [sum_inner, hφ]
    exact Finset.sum_congr rfl fun a _ => inner_piece hS (hβ a) u v
  · exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (integrable_Q volume (by simp)).const_mul _
  · exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => mul_nonneg (mul_nonneg (mul_nonneg (hD a).nonneg (hD b).nonneg) hM) (Q_pos _).le
  · rw [sum_inner]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [inner_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    have h := (hD a).inner_le hN (hD b) (pt v 0) (pt v' 0)
    rwa [Q, norm_pt_sub] at h

/-- M14 for every `m`, `S > 1`, `A > 0` and every range `ℓ` of the correlations of `w`. -/
theorem step_rotation (m : ℕ) {S A ε : ℝ} (ℓ : ℝ) (hS : 1 < S) (hA : 0 < A) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (η R : ℝ) (w : Space m → WhiteNoiseIndex (m + 1)), 0 < η → C * η ≤ 1 → (∀ u, ‖w u‖ ≤ A * η) →
      (∀ u v, ‖u - v‖ ≤ 1 → ‖w u - w v‖ ≤ A * η * √‖u - v‖) → (∀ u v, ℓ < ‖u - v‖ → ⟪w u, w v⟫ = 0) → (∀ u v, ⟪w u, kVec S (pt v 0)⟫ = 0) →
        ∃ O : WhiteNoiseIndex (m + 1) ≃ₗᵢ[ℝ] WhiteNoiseIndex (m + 1), (∀ h, ‖O h - h‖ ≤ C * η * ‖h‖) ∧
          ∀ u, ‖u‖ ≤ R → ‖O (kVec S (pt u 0)) - kVec S (pt u 0) - w u‖ ≤ ε * η := by
  obtain ⟨ψ, φ, g, hψ, h1, h2, hψφ, hg, hg0, hψg⟩ := exists_dual m hS (show 0 < ε / (4 * A) by positivity)
  set c : ℝ := A * √(volume.real (closedBall (0 : Space m) ℓ) * ∫ x, g x) with hc
  have hc0 : 0 ≤ c := by positivity
  set L : ℝ := √(Real.log S) with hL
  have hL0 : 0 ≤ L := Real.sqrt_nonneg _
  have hk : ∀ u : Space m, ‖kVec S (pt u 0)‖ = L := fun u => by rw [hL, ← norm_kVec_sq hS (pt u 0), Real.sqrt_sq (norm_nonneg _)]
  have hx0 : 0 ≤ 8 * c ^ 2 * L / ε := by positivity
  refine ⟨4 * c + 8 * c ^ 2 * L / ε + 1, by positivity, fun η R w hη hCη hb hh hfar hort => ?_⟩
  have hAη : 0 ≤ A * η := by positivity
  have k1 : 4 * (c * η) ≤ (4 * c + 8 * c ^ 2 * L / ε + 1) * η := by nlinarith [mul_nonneg hx0 hη.le]
  have k2 : 8 * c ^ 2 * L / ε * η ≤ 1 := by nlinarith [mul_nonneg hc0 hη.le]
  have k3 : 4 * (c * η) ^ 2 * L ≤ ε / 2 * η := by
    have h3 : 8 * c ^ 2 * L * η ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_one hε] at k2; exact k2
    nlinarith [mul_le_mul_of_nonneg_right h3 hη.le]
  obtain ⟨O, hO1, -, hO2⟩ := Qb.rotation (B := closedBall (0 : Space m) (R + 1)) isBounded_closedBall measurableSet_closedBall (continuous_of_holder hh) hψ (a := A * η) (ℓ := ℓ) hAη (g := g)
    (fun v _ v' _ => (abs_real_inner_le_norm _ _).trans (by rw [sq]; exact mul_le_mul (hb v) (hb v') (norm_nonneg _) hAη))
    (fun v _ v' _ h => hfar v v' h) hg hg0 (fun v _ v' _ => hψg v v') (κ := c * η) (le_of_eq (by rw [hc]; ring)) (by linarith)
  refine ⟨O, fun h => (hO1 h).trans (mul_le_mul_of_nonneg_right k1 (norm_nonneg h)), fun u hu => ?_⟩
  have h3 := hO2 (kVec S (pt u 0)) fun v _ => hort v u
  simp only [hψφ, hk] at h3
  have h4 := average_le φ h1 h2 hAη hb hh hu
  have h5 : 2 * (A * η) * (ε / (4 * A)) = ε / 2 * η := by field_simp; ring
  rw [h5] at h4
  calc _ = ‖(O (kVec S (pt u 0)) - kVec S (pt u 0) - ∫ v in closedBall (0 : Space m) (R + 1), φ (u - v) • w v) + ((∫ v in closedBall (0 : Space m) (R + 1), φ (u - v) • w v) - w u)‖ := by
        congr 1; abel
    _ ≤ ε / 2 * η + ε / 2 * η := (norm_add_le _ _).trans (add_le_add (h3.trans k3) h4)
    _ = ε * η := by ring

theorem main_M14 : RT8.StM14 := by
  intro m S A ε _ hS hA hε
  obtain ⟨C, hC, h⟩ := step_rotation m 8 (show 1 < S by linarith) (show 0 < A by linarith) hε
  exact ⟨C, hC, fun η R w hη hCη _ hb hh hfar hort => h η R w hη hCη hb hh hfar hort⟩

end ThickPoints.Ql
