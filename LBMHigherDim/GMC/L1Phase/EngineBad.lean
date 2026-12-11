import LBMHigherDim.GMC.L1Phase.Tilt

/-!
# The good-points engine, step 1: bad points (packet LBM-GMC1; blueprint L1, Theorem L1.7 step 1)

Abstract setting: a centred Gaussian process `Z : I → Ω → ℝ`, a regularization `A : ℝ → ℝ^d → I` (`Z (A ε x)` is the
field regularized at scale `ε` at `x`), good variables `G : ℕ → ℝ^d → I` (`Z (G k x)` plays `h_{e^{-k}}(x)`).
* `scaleIdx ε = ⌊log(1/ε)⌋₊` (`ε ≤ e^{-k}` for `k ≤ scaleIdx ε`);
* `goodW G γ̄ S x z = Π_{k ∈ S} χ(z(G k x) − γ̄ k)` (the Lipschitz good weight, a function of the path `z`);
* `wickZ P Z α i = e^{α Z_i − α² Var Z_i / 2}`;
* `lintegral_wickZ_one_sub_goodW_le` (**step 1**, one point): with `b = γ̄ − α ≥ 0`, if `Var Z(G k x) ≤ k + c` and
  `Cov(Z(G k x), Z_i) ≤ k + c` for `k ∈ S`, then `E[e^{αZ_i − …}(1 − goodW)] ≤ e^{bαc + b²c/2} Σ_{k∈S} e^{−b²k/2}`;
* `lintegral_badMass_le`: integrated against `F(x) dx`; `≤ (∫ F) · pTail` with `pTail → 0` as `n₀ → ∞`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- The scale index `N(ε) = ⌊log(1/ε)⌋₊`. -/
noncomputable def scaleIdx (ε : ℝ) : ℕ := ⌊Real.log (1 / ε)⌋₊

theorem le_exp_neg_of_le_scaleIdx {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {k : ℕ} (hk : k ≤ scaleIdx ε) :
    ε ≤ Real.exp (-k) := by
  have h0 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have h1 : (k : ℝ) ≤ Real.log (1 / ε) := (Nat.le_floor_iff h0).1 hk
  have h2 : Real.exp (-Real.log (1 / ε)) = ε := by
    rw [one_div, Real.log_inv, neg_neg, Real.exp_log hε]
  rw [← h2]
  exact Real.exp_le_exp.2 (by linarith)

/-- The Lipschitz good weight `Π_{k ∈ S} χ(z(G k x) − γ̄ k)`. -/
noncomputable def goodW {I : Type*} (G : ℕ → Rd d → I) (gb : ℝ) (S : Finset ℕ) (x : Rd d) (z : I → ℝ) : ℝ :=
  ∏ k ∈ S, cutχ (z (G k x) - gb * k)

section GoodW

variable {I : Type*} (G : ℕ → Rd d → I) (gb : ℝ)

theorem goodW_nonneg (S : Finset ℕ) (x : Rd d) (z : I → ℝ) : 0 ≤ goodW G gb S x z :=
  (prod_nonneg_le_one S (fun k => cutχ_nonneg _) fun k => cutχ_le_one _).1

theorem goodW_le_one (S : Finset ℕ) (x : Rd d) (z : I → ℝ) : goodW G gb S x z ≤ 1 :=
  (prod_nonneg_le_one S (fun k => cutχ_nonneg _) fun k => cutχ_le_one _).2

theorem measurable_goodW (S : Finset ℕ) (x : Rd d) : Measurable (goodW G gb S x) := by
  unfold goodW
  exact Finset.measurable_prod _ fun k _ =>
    continuous_cutχ.measurable.comp ((measurable_pi_apply _).sub_const _)

/-- `1 − goodW ≤ Σ_{k∈S} 1{γ̄ k < z(G k x)}`. -/
theorem one_sub_goodW_le (S : Finset ℕ) (x : Rd d) (z : I → ℝ) :
    1 - goodW G gb S x z ≤ ∑ k ∈ S, (Set.Ioi (0 : ℝ)).indicator 1 (z (G k x) - gb * k) := by
  classical
  refine (one_sub_prod_le_sum S (a := fun k => cutχ (z (G k x) - gb * k)) (fun k => cutχ_nonneg _)
    fun k => cutχ_le_one _).trans ?_
  exact Finset.sum_le_sum fun k _ => one_sub_cutχ_le _

end GoodW

/-- `e^{α Z_i − α² Var Z_i / 2}`. -/
noncomputable def wickZ {Ω I : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : I → Ω → ℝ) (α : ℝ) (i : I)
    (ω : Ω) : ℝ :=
  Real.exp (α * Z i ω - α ^ 2 * cov[Z i, Z i; P] / 2)

theorem wickZ_pos {Ω I : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : I → Ω → ℝ) (α : ℝ) (i : I) (ω : Ω) :
    0 < wickZ P Z α i ω := Real.exp_pos _

/-- The tail constant of step 1: `e^{bαc + b²c/2} e^{−b² n₀/2} / (1 − e^{−b²/2})`, `b = γ̄ − α`. -/
noncomputable def pTail (c α gb : ℝ) (n0 : ℕ) : ℝ :=
  Real.exp ((gb - α) * α * c + (gb - α) ^ 2 * c / 2) *
    (Real.exp (-(gb - α) ^ 2 / 2) ^ n0 / (1 - Real.exp (-(gb - α) ^ 2 / 2)))

theorem tendsto_pTail (c α gb : ℝ) (hb : α < gb) : Tendsto (pTail c α gb) atTop (𝓝 0) := by
  unfold pTail
  have hq0 : 0 ≤ Real.exp (-(gb - α) ^ 2 / 2) := (Real.exp_pos _).le
  have hq1 : Real.exp (-(gb - α) ^ 2 / 2) < 1 := by
    have : 0 < (gb - α) ^ 2 := by have := sub_pos.2 hb; positivity
    have h := Real.exp_lt_exp.2 (show -(gb - α) ^ 2 / 2 < 0 by linarith)
    rwa [Real.exp_zero] at h
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).div_const (1 - Real.exp (-(gb - α) ^ 2 / 2))
  have h2 := h.const_mul (Real.exp ((gb - α) * α * c + (gb - α) ^ 2 * c / 2))
  simpa using h2

theorem pTail_nonneg (c α gb : ℝ) (hb : α < gb) (n0 : ℕ) : 0 ≤ pTail c α gb n0 := by
  unfold pTail
  have hq1 : Real.exp (-(gb - α) ^ 2 / 2) < 1 := by
    have : 0 < (gb - α) ^ 2 := by have := sub_pos.2 hb; positivity
    have h := Real.exp_lt_exp.2 (show -(gb - α) ^ 2 / 2 < 0 by linarith)
    rwa [Real.exp_zero] at h
  have : 0 < 1 - Real.exp (-(gb - α) ^ 2 / 2) := by linarith
  positivity

section Step1

variable {Ω I : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : I → Ω → ℝ}

/-- **Step 1, one point**: `E[e^{αZ_i − …}(1 − goodW)] ≤ e^{bαc + b²c/2} Σ_{k ∈ S} e^{−b²k/2}` (`b = γ̄ − α ≥ 0`). -/
theorem lintegral_wickZ_one_sub_goodW_le (hZ : IsGaussianProcess Z P) (hZm : ∀ i, Measurable (Z i))
    (hZc : ∀ i, P[Z i] = 0) (G : ℕ → Rd d → I) {α gb c : ℝ} (hα : 0 ≤ α) (hb : α ≤ gb) (S : Finset ℕ) (x : Rd d) (i : I)
    (hvar : ∀ k ∈ S, cov[Z (G k x), Z (G k x); P] ≤ k + c) (hup : ∀ k ∈ S, cov[Z (G k x), Z i; P] ≤ k + c) :
    ∫⁻ ω, ENNReal.ofReal (wickZ P Z α i ω * (1 - goodW G gb S x (fun j => Z j ω))) ∂P ≤
      ∑ k ∈ S, ENNReal.ofReal (Real.exp ((gb - α) * α * c + (gb - α) ^ 2 * c / 2) *
        Real.exp (-(gb - α) ^ 2 / 2) ^ k) := by
  set b := gb - α with hbdef
  have hb0 : 0 ≤ b := by rw [hbdef]; linarith
  set Φ : (I → ℝ) → ℝ≥0∞ := fun z => ENNReal.ofReal (1 - goodW G gb S x z) with hΦ
  have hΦm : Measurable Φ := ((measurable_goodW G gb S x).const_sub 1).ennreal_ofReal
  have e1 : ∀ ω, ENNReal.ofReal (wickZ P Z α i ω * (1 - goodW G gb S x (fun j => Z j ω))) =
      Φ (fun j => Z j ω) * ENNReal.ofReal (Real.exp (α * Z i ω - α ^ 2 * cov[Z i, Z i; P] / 2)) := fun ω => by
    rw [hΦ, ← ENNReal.ofReal_mul (sub_nonneg.2 (goodW_le_one G gb S x _)), mul_comm]
    rfl
  simp_rw [e1]
  rw [lintegral_mul_wick_one hZ hZm hZc i α hΦm]
  -- the union bound
  have hpt : ∀ ω, Φ (fun j => Z j ω + α * cov[Z j, Z i; P]) ≤
      ∑ k ∈ S, {ω | gb * k ≤ Z (G k x) ω + α * cov[Z (G k x), Z i; P]}.indicator 1 ω := by
    intro ω
    rw [hΦ]
    refine (ENNReal.ofReal_le_ofReal (one_sub_goodW_le G gb S x _)).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (f := fun k => (Set.Ioi (0 : ℝ)).indicator 1
      (Z (G k x) ω + α * cov[Z (G k x), Z i; P] - gb * k)) fun k _ =>
        Set.indicator_nonneg (fun _ _ => zero_le_one) _]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hk : 0 < Z (G k x) ω + α * cov[Z (G k x), Z i; P] - gb * k
    · rw [Set.indicator_of_mem (show _ ∈ Set.Ioi (0 : ℝ) from hk), Set.indicator_of_mem
        (show ω ∈ {ω | gb * k ≤ Z (G k x) ω + α * cov[Z (G k x), Z i; P]} by
          simp only [mem_ofPred_eq]; linarith)]
      simp
    · rw [Set.indicator_of_notMem (show _ ∉ Set.Ioi (0 : ℝ) from hk)]
      simp
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_finsetSum' _ fun k _ => (measurable_one.indicator
    (measurableSet_le measurable_const ((hZm _).add_const _))).aemeasurable]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [lintegral_indicator_one (measurableSet_le measurable_const ((hZm _).add_const _))]
  have hG := hZ.hasGaussianLaw_eval (G k x)
  have hV : Var[Z (G k x); P] ≤ k + c := by
    rw [← covariance_self hG.aemeasurable]
    exact hvar k hk
  refine (measure_le_add_ge_le hG (hZc _) hV hb0 _ _).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 := hup k hk
  have h2 : b * (α * cov[Z (G k x), Z i; P]) ≤ b * (α * (k + c)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hα) hb0
  have hgb : gb = b + α := by rw [hbdef]; ring
  rw [hgb]
  nlinarith

end Step1

end LBMHigherDim
