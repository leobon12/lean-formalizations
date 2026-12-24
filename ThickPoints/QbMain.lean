import ThickPoints.QbExp
import ThickPoints.QbSchur

/-!
# A rotation which realizes a small change of vectors (step M2)

`rotation`: the general form (any finite dimensional Euclidean space, any universe, bounds only on `B`, error `4κ²` instead of `8κ²`,
and an estimate for every `h`, with the adjoint term `∫_B ⟨w_v, h⟩ ψ_v dv`). `main_M2`: the statement of `QbDefs.lean`.
-/

set_option autoImplicit false

open MeasureTheory Set ContinuousLinearMap

namespace ThickPoints.Qb

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Cauchy–Schwarz for two continuous functions on a bounded set. -/
theorem abs_integral_mul_le {B : Set E} (hB : Bornology.IsBounded B) {f k : E → ℝ} (hf : Continuous f) (hk : Continuous k) :
    |∫ v in B, f v * k v| ≤ √(∫ v in B, f v ^ 2) * √(∫ v in B, k v ^ 2) := by
  have m2 : ∀ {u : E → ℝ}, Continuous u → MemLp u (ENNReal.ofReal 2) (volume.restrict B) := fun {u} hu => by
    rw [ENNReal.ofReal_ofNat, memLp_two_iff_integrable_sq hu.aestronglyMeasurable]
    exact integrableOn_bdd hB (hu.pow 2)
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := volume.restrict B) (Real.HolderConjugate.two_two) (m2 hf) (m2 hk)
  have h1 : |∫ v in B, f v * k v| ≤ ∫ v in B, ‖f v‖ * ‖k v‖ := by
    refine (norm_integral_le_integral_norm (μ := volume.restrict B) fun v => f v * k v).trans (le_of_eq ?_)
    simp only [norm_mul]
  refine h1.trans (h.trans (le_of_eq ?_))
  simp only [Real.rpow_ofNat, Real.norm_eq_abs, sq_abs, Real.sqrt_eq_rpow]

/-- The operator `D h = ∫_B ⟨ψ_v, h⟩ w_v dv`, its adjoint and its norm. -/
theorem exists_operator {B : Set E} (hB : Bornology.IsBounded B) (hBm : MeasurableSet B) {w ψ : E → H} (hw : Continuous w) (hψ : Continuous ψ)
    {G g : E → ℝ} (hG : Integrable G) (hG0 : ∀ x, 0 ≤ G x) (hwG : ∀ v ∈ B, ∀ v' ∈ B, |inner ℝ (w v) (w v')| ≤ G (v - v'))
    (hg : Integrable g) (hg0 : ∀ x, 0 ≤ g x) (hψg : ∀ v ∈ B, ∀ v' ∈ B, |inner ℝ (ψ v) (ψ v')| ≤ g (v - v')) :
    ∃ D : H →L[ℝ] H, (∀ h, D h = ∫ v in B, inner ℝ (ψ v) h • w v) ∧ (∀ h, adjoint D h = ∫ v in B, inner ℝ (w v) h • ψ v) ∧
      ‖D‖ ≤ √((∫ x, G x) * ∫ x, g x) := by
  have key : ∀ {p q : E → H}, Continuous p → Continuous q →
      ∃ D : H →L[ℝ] H, ∀ h, D h = ∫ v in B, inner ℝ (q v) h • p v := fun {p q} hp hq => by
    have hc : Continuous fun v => (innerSL ℝ (q v)).smulRight (p v) := by fun_prop
    exact ⟨∫ v in B, (innerSL ℝ (q v)).smulRight (p v), fun h => by
      rw [ContinuousLinearMap.integral_apply (integrableOn_bdd hB hc)]; rfl⟩
  have form : ∀ {p q : E → H}, Continuous p → Continuous q → ∀ h k : H,
      inner ℝ k (∫ v in B, inner ℝ (q v) h • p v) = ∫ v in B, inner ℝ (q v) h * inner ℝ (p v) k := fun {p q} hp hq h k => by
    have hi : Integrable (fun v => inner ℝ (q v) h • p v) (volume.restrict B) := integrableOn_bdd hB (by fun_prop)
    rw [← integral_inner hi]
    refine integral_congr_ae (.of_forall fun v => ?_)
    simp only [inner_smul_right, real_inner_comm k]
  obtain ⟨D, hD⟩ := key hw hψ
  obtain ⟨D', hD'⟩ := key hψ hw
  have ha : D' = adjoint D := by
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    rw [real_inner_comm, hD, hD', form hψ hw, form hw hψ]
    exact integral_congr_ae (.of_forall fun v => mul_comm _ _)
  refine ⟨D, hD, fun h => by rw [← ha, hD'], ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun h => ?_⟩
  have h1 : ‖D h‖ ^ 2 ≤ √((∫ x, G x) * ∫ x, g x) * ‖h‖ * ‖D h‖ := by
    have e : ‖D h‖ ^ 2 = ∫ v in B, inner ℝ (ψ v) h * inner ℝ (w v) (D h) := by
      rw [← form hw hψ, ← hD, real_inner_self_eq_norm_sq]
    rw [e]
    refine (le_abs_self _).trans ((abs_integral_mul_le hB (by fun_prop) (by fun_prop)).trans ?_)
    have a1 := Real.sqrt_le_sqrt (schur hB hBm hψ hg hg0 hψg h)
    have a2 := Real.sqrt_le_sqrt (schur hB hBm hw hG hG0 hwG (D h))
    refine (mul_le_mul a1 a2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (integral_nonneg hg0), Real.sqrt_mul (integral_nonneg hG0), Real.sqrt_mul (integral_nonneg hG0),
      Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    ring
  rcases (norm_nonneg (D h)).eq_or_lt with h2 | h2
  · rw [← h2]; positivity
  · exact le_of_mul_le_mul_right (by rw [← sq]; exact h1) h2

/-- The general form of M2: bounds only on `B`, error `4κ²`, and the estimate for every `h`. -/
theorem rotation {B : Set E} (hB : Bornology.IsBounded B) (hBm : MeasurableSet B) {w ψ : E → H} (hw : Continuous w) (hψ : Continuous ψ)
    {a ℓ : ℝ} (ha : 0 ≤ a) {g : E → ℝ} (hwa : ∀ v ∈ B, ∀ v' ∈ B, |inner ℝ (w v) (w v')| ≤ a ^ 2)
    (hwl : ∀ v ∈ B, ∀ v' ∈ B, ℓ < ‖v - v'‖ → inner ℝ (w v) (w v') = 0) (hg : Integrable g) (hg0 : ∀ x, 0 ≤ g x)
    (hψg : ∀ v ∈ B, ∀ v' ∈ B, |inner ℝ (ψ v) (ψ v')| ≤ g (v - v')) {κ : ℝ}
    (hκ : a * √(volume.real (Metric.closedBall (0 : E) ℓ) * ∫ x, g x) ≤ κ) (hκ2 : κ ≤ 1 / 2) :
    ∃ O : H ≃ₗᵢ[ℝ] H, (∀ h, ‖O h - h‖ ≤ 4 * κ * ‖h‖) ∧
      (∀ h, ‖O h - h - ((∫ v in B, inner ℝ (ψ v) h • w v) - ∫ v in B, inner ℝ (w v) h • ψ v)‖ ≤ 4 * κ ^ 2 * ‖h‖) ∧
      ∀ h, (∀ v ∈ B, inner ℝ (w v) h = 0) → ‖O h - h - ∫ v in B, inner ℝ (ψ v) h • w v‖ ≤ 4 * κ ^ 2 * ‖h‖ := by
  set G : E → ℝ := (Metric.closedBall (0 : E) ℓ).indicator fun _ => a ^ 2 with hGd
  have hfin : volume (Metric.closedBall (0 : E) ℓ) ≠ ⊤ := measure_closedBall_lt_top.ne
  have hG : Integrable G := (integrable_indicator_iff measurableSet_closedBall).2 (integrableOn_const hfin)
  have hG0 : ∀ x, 0 ≤ G x := fun x => indicator_nonneg (fun _ _ => sq_nonneg a) x
  have hGi : ∫ x, G x = volume.real (Metric.closedBall (0 : E) ℓ) * a ^ 2 := by
    rw [hGd, integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul]
  have hwG : ∀ v ∈ B, ∀ v' ∈ B, |inner ℝ (w v) (w v')| ≤ G (v - v') := fun v hv v' hv' => by
    by_cases h : ‖v - v'‖ ≤ ℓ
    · rw [hGd, indicator_of_mem (mem_closedBall_zero_iff.2 h)]; exact hwa v hv v' hv'
    · rw [hwl v hv v' hv' (not_le.1 h), abs_zero]; exact hG0 _
  obtain ⟨D, hD, hD', hDn⟩ := exists_operator hB hBm hw hψ hG hG0 hwG hg hg0 hψg
  have hDk : ‖D‖ ≤ κ := by
    refine hDn.trans (le_trans (le_of_eq ?_) hκ)
    rw [hGi, mul_right_comm, Real.sqrt_mul (mul_nonneg measureReal_nonneg (integral_nonneg hg0)), Real.sqrt_sq ha, mul_comm]
  obtain ⟨O, h1, h2⟩ := exists_isometry D hDk hκ2
  simp only [hD, hD'] at h2
  refine ⟨O, h1, h2, fun h hh => ?_⟩
  have h3 : ∫ v in B, inner ℝ (w v) h • ψ v = 0 := setIntegral_eq_zero_of_forall_eq_zero fun v hv => by rw [hh v hv, zero_smul]
  have := h2 h
  rwa [h3, sub_zero] at this

/-- M2. -/
theorem main_M2 : StM2 := by
  intro H _ _ _ m B w ψ a l κ g hBm hB hw hψ ha _ hwa hwl hg hg0 hψg hκ hκ4
  obtain ⟨O, h1, -, h2⟩ := rotation hB hBm hw hψ ha (fun v _ v' _ => hwa v v') (fun v _ v' _ => hwl v v') hg hg0
    (fun v _ v' _ => hψg v v') hκ.ge (by linarith)
  exact ⟨O, h1, fun h hh => (h2 h hh).trans (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg κ]) (norm_nonneg h))⟩

end ThickPoints.Qb
