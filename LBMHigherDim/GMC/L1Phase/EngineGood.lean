import LBMHigherDim.GMC.L1Phase.EngineBad

/-!
# The good-points engine, step 2: second moments of the good parts (packet LBM-GMC1; blueprint L1, Thm L1.7 step 2)

* `pairT`: `E[e^{αZ_i−…} goodW_S(x) · e^{αZ_j−…} goodW_T(y)]`;
* `pairT_eq` (two-point Cameron–Martin): `= e^{α²Γ_ij} E[goodW_S(x) goodW_T(y)](Z + αΓ(·,i) + αΓ(·,j))`;
* `pairT_le` (**step 2**): with `a = 2α − γ̄ > 0`, `m = max(ε, δ, |x−y|)`, under the covariance hypotheses
  `Var Z(G k x) ≤ k + c`, `Cov(Z(G k x), Z_i) ≥ k − c`, `Cov(Z(G k x), Z_j) ≥ k − c` (for the scale `e^{−k} ≈ m`) and
  `Cov(Z_i, Z_j) ≤ −log m + c`: `pairT ≤ C₁ |x−y|^{−e₀} + C₂ e^{α² n₀}` with `e₀ = α² − a²/2`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim

open HigherDimLFPP (Rd)

variable {d : ℕ}

variable {Ω I : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : I → Ω → ℝ}

/-- The two-point quantity `E[e^{αZ_i−…} goodW_S(x) · e^{αZ_j−…} goodW_T(y)]`. -/
noncomputable def pairT (P : Measure Ω) (Z : I → Ω → ℝ) (α gb : ℝ) (G : ℕ → Rd d → I) (S T : Finset ℕ) (i j : I)
    (x y : Rd d) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (wickZ P Z α i ω * goodW G gb S x (fun k => Z k ω)) *
    ENNReal.ofReal (wickZ P Z α j ω * goodW G gb T y (fun k => Z k ω)) ∂P

/-- The tilted good probability `E[goodW_S(x) goodW_T(y)](Z + α Γ(·,i) + α Γ(·,j))`. -/
noncomputable def pairQ (P : Measure Ω) (Z : I → Ω → ℝ) (α gb : ℝ) (G : ℕ → Rd d → I) (S T : Finset ℕ) (i j : I)
    (x y : Rd d) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (goodW G gb S x (fun k => Z k ω + (α * cov[Z k, Z i; P] + α * cov[Z k, Z j; P])) *
    goodW G gb T y (fun k => Z k ω + (α * cov[Z k, Z i; P] + α * cov[Z k, Z j; P]))) ∂P

theorem pairQ_le_one (α gb : ℝ) (G : ℕ → Rd d → I) (S T : Finset ℕ) (i j : I) (x y : Rd d) :
    pairQ P Z α gb G S T i j x y ≤ 1 := by
  unfold pairQ
  calc _ ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂P := lintegral_mono fun ω => by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (mul_le_one₀ (goodW_le_one G gb S x _) (goodW_nonneg G gb T y _)
          (goodW_le_one G gb T y _))
    _ = 1 := by simp

/-- **Two-point Cameron–Martin for the good parts.** -/
theorem pairT_eq (hZ : IsGaussianProcess Z P) (hZm : ∀ i, Measurable (Z i)) (hZc : ∀ i, P[Z i] = 0) (α gb : ℝ)
    (G : ℕ → Rd d → I) (S T : Finset ℕ) (i j : I) (x y : Rd d) :
    pairT P Z α gb G S T i j x y =
      ENNReal.ofReal (Real.exp (α ^ 2 * cov[Z i, Z j; P])) * pairQ P Z α gb G S T i j x y := by
  set Φ : (I → ℝ) → ℝ≥0∞ := fun z => ENNReal.ofReal (goodW G gb S x z * goodW G gb T y z) with hΦ
  have hΦm : Measurable Φ :=
    ((measurable_goodW G gb S x).mul (measurable_goodW G gb T y)).ennreal_ofReal
  have h := lintegral_mul_wick_two hZ hZm hZc i j α α hΦm
  unfold pairT pairQ
  rw [show α ^ 2 = α * α by ring, ← h]
  refine lintegral_congr fun ω => ?_
  simp only [hΦ, wickZ]
  rw [← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (goodW_nonneg G gb S x _)),
    ← ENNReal.ofReal_mul (mul_nonneg (goodW_nonneg G gb S x _) (goodW_nonneg G gb T y _)),
    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (goodW_nonneg G gb S x _) (goodW_nonneg G gb T y _))
      (Real.exp_pos _).le)]
  congr 1
  ring_nf

/-- The exponent `e₀ = α² − (2α − γ̄)²/2`. -/
noncomputable def eZero (α gb : ℝ) : ℝ := α ^ 2 - (2 * α - gb) ^ 2 / 2

/-- **Step 2: domination of the two-point integrand.** Notation: `a = 2α − γ̄`, `m = max(ε, δ, |x−y|) ≤ 1`.
Hypotheses (for the scale `k = scaleIdx m`): `Var Z(G k x) ≤ k + c`, `Cov(Z(G k x), Z_i) ≥ k − c` and
`Cov(Z(G k x), Z_j) ≥ k − c` whenever `k ≤ scaleIdx m`, and `Cov(Z_i, Z_j) ≤ −log m + c`. Then
`pairT ≤ C₁ |x−y|^{−e₀} + C₂` with `C₁ = e^{α²c + a(2αc+1) + a²c/2 + a²/2}`, `C₂ = e^{α²c + α² n₀}`. -/
theorem pairT_le (hZ : IsGaussianProcess Z P) (hZm : ∀ i, Measurable (Z i)) (hZc : ∀ i, P[Z i] = 0)
    (G : ℕ → Rd d → I) {α gb c : ℝ} (hα : 0 ≤ α) (hgbα : α ≤ gb) (ha : gb < 2 * α) (n0 : ℕ) {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (i j : I) {x y : Rd d} (hxy : x ≠ y) (hm1 : max (max ε δ) ‖x - y‖ ≤ 1)
    (hvar : ∀ k : ℕ, cov[Z (G k x), Z (G k x); P] ≤ k + c)
    (hlowi : ∀ k : ℕ, k ≤ scaleIdx (max (max ε δ) ‖x - y‖) → (k : ℝ) - c ≤ cov[Z (G k x), Z i; P])
    (hlowj : ∀ k : ℕ, k ≤ scaleIdx (max (max ε δ) ‖x - y‖) → (k : ℝ) - c ≤ cov[Z (G k x), Z j; P])
    (hij : cov[Z i, Z j; P] ≤ -Real.log (max (max ε δ) ‖x - y‖) + c) :
    pairT P Z α gb G (Finset.Icc n0 (scaleIdx ε)) (Finset.Icc n0 (scaleIdx δ)) i j x y ≤
      ENNReal.ofReal (Real.exp (α ^ 2 * c + (2 * α - gb) * (2 * α * c + 1) + (2 * α - gb) ^ 2 * c / 2 +
        (2 * α - gb) ^ 2 / 2) * ‖x - y‖ ^ (-eZero α gb) + Real.exp (α ^ 2 * c + α ^ 2 * n0)) := by
  set a := 2 * α - gb with hadef
  have ha0 : 0 < a := by rw [hadef]; linarith
  set m := max (max ε δ) ‖x - y‖ with hmdef
  have hm0 : 0 < m := lt_max_of_lt_left (lt_max_of_lt_left hε)
  have hxy0 : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have hxym : ‖x - y‖ ≤ m := le_max_right _ _
  have hεm : ε ≤ m := le_trans (le_max_left _ _) (le_max_left _ _)
  have hδm : δ ≤ m := le_trans (le_max_right _ _) (le_max_left _ _)
  have hC1 : 0 ≤ Real.exp (α ^ 2 * c + a * (2 * α * c + 1) + a ^ 2 * c / 2 + a ^ 2 / 2) * ‖x - y‖ ^ (-eZero α gb) :=
    mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (norm_nonneg _) _)
  rw [pairT_eq hZ hZm hZc]
  -- the covariance factor
  have hcov : Real.exp (α ^ 2 * cov[Z i, Z j; P]) ≤ Real.exp (α ^ 2 * c) * m ^ (-α ^ 2) := by
    rw [Real.rpow_def_of_pos hm0, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left hij (sq_nonneg α)
    nlinarith
  by_cases hsmall : m ≤ Real.exp (-n0)
  · -- the good scale `k = ⌊log(1/m)⌋₊`
    set k := scaleIdx m with hk
    have hlog0 : 0 ≤ Real.log (1 / m) := Real.log_nonneg (by rw [le_div_iff₀ hm0]; linarith)
    have hk1 : (k : ℝ) ≤ Real.log (1 / m) := Nat.floor_le hlog0
    have hk2 : Real.log (1 / m) < k + 1 := Nat.lt_floor_add_one _
    have hkn0 : n0 ≤ k := by
      refine Nat.le_floor ?_
      rw [one_div, Real.log_inv]
      have := Real.log_le_log hm0 hsmall
      rw [Real.log_exp] at this
      linarith
    have hkε : k ≤ scaleIdx ε := Nat.floor_le_floor (Real.log_le_log (by positivity)
      (one_div_le_one_div_of_le hε hεm))
    have hkS : k ∈ Finset.Icc n0 (scaleIdx ε) := Finset.mem_Icc.2 ⟨hkn0, hkε⟩
    -- the tilted probability
    have hQ : pairQ P Z α gb G (Finset.Icc n0 (scaleIdx ε)) (Finset.Icc n0 (scaleIdx δ)) i j x y ≤
        ENNReal.ofReal (Real.exp (a * (2 * α * c + 1) + a ^ 2 * c / 2) * Real.exp (-k) ^ (a ^ 2 / 2)) := by
      unfold pairQ
      set sh : I → ℝ := fun l => α * cov[Z l, Z i; P] + α * cov[Z l, Z j; P] with hsh
      have hpt : ∀ ω, ENNReal.ofReal (goodW G gb (Finset.Icc n0 (scaleIdx ε)) x (fun l => Z l ω + sh l) *
          goodW G gb (Finset.Icc n0 (scaleIdx δ)) y (fun l => Z l ω + sh l)) ≤
          {ω | Z (G k x) ω + sh (G k x) ≤ gb * k + 1}.indicator 1 ω := by
        intro ω
        have h1 : goodW G gb (Finset.Icc n0 (scaleIdx ε)) x (fun l => Z l ω + sh l) ≤
            cutχ (Z (G k x) ω + sh (G k x) - gb * k) :=
          prod_le_of_mem (a := fun l => cutχ (Z (G l x) ω + sh (G l x) - gb * l)) (fun _ => cutχ_nonneg _)
            (fun _ => cutχ_le_one _) hkS
        have h2 := goodW_le_one G gb (Finset.Icc n0 (scaleIdx δ)) y (fun l => Z l ω + sh l)
        have h3 := goodW_nonneg G gb (Finset.Icc n0 (scaleIdx ε)) x (fun l => Z l ω + sh l)
        have hprod : goodW G gb (Finset.Icc n0 (scaleIdx ε)) x (fun l => Z l ω + sh l) *
            goodW G gb (Finset.Icc n0 (scaleIdx δ)) y (fun l => Z l ω + sh l) ≤
            cutχ (Z (G k x) ω + sh (G k x) - gb * k) := by nlinarith
        by_cases hω : Z (G k x) ω + sh (G k x) ≤ gb * k + 1
        · rw [Set.indicator_of_mem (show ω ∈ {ω | Z (G k x) ω + sh (G k x) ≤ gb * k + 1} from hω)]
          simp only [Pi.one_apply]
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (hprod.trans (cutχ_le_one _))
        · rw [Set.indicator_of_notMem (show ω ∉ {ω | Z (G k x) ω + sh (G k x) ≤ gb * k + 1} from hω)]
          have h0 := cutχ_of_one_le (show 1 ≤ Z (G k x) ω + sh (G k x) - gb * k by
            push_neg at hω; linarith)
          rw [h0] at hprod
          rw [ENNReal.ofReal_eq_zero.2 hprod]
      refine (lintegral_mono hpt).trans ?_
      rw [lintegral_indicator_one (measurableSet_le ((hZm _).add_const _) measurable_const)]
      have hG := hZ.hasGaussianLaw_eval (G k x)
      have hV : Var[Z (G k x); P] ≤ k + c := by
        rw [← covariance_self hG.aemeasurable]
        exact hvar k
      refine (measure_add_le_le hG (hZc _) hV ha0.le _ _).trans (ENNReal.ofReal_le_ofReal ?_)
      have hsh : 2 * α * (k - c) ≤ sh (G k x) := by
        simp only [hsh]
        have h1 := hlowi k le_rfl
        have h2 := hlowj k le_rfl
        nlinarith
      rw [← Real.exp_mul, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have hgb : gb = 2 * α - a := by rw [hadef]; ring
      rw [hgb]
      have h4 : a * (2 * α * (k - c)) ≤ a * sh (G k x) := mul_le_mul_of_nonneg_left hsh ha0.le
      nlinarith
    -- combine
    have hek : Real.exp (-k) ≤ Real.exp 1 * m := by
      have hlm : Real.log (1 / m) = -Real.log m := by rw [one_div, Real.log_inv]
      have : -(k : ℝ) ≤ 1 + Real.log m := by linarith
      calc Real.exp (-k) ≤ Real.exp (1 + Real.log m) := Real.exp_le_exp.2 this
        _ = Real.exp 1 * m := by rw [Real.exp_add, Real.exp_log hm0]
    have hek' : Real.exp (-k) ^ (a ^ 2 / 2) ≤ Real.exp (a ^ 2 / 2) * m ^ (a ^ 2 / 2) := by
      calc Real.exp (-k) ^ (a ^ 2 / 2) ≤ (Real.exp 1 * m) ^ (a ^ 2 / 2) :=
            Real.rpow_le_rpow (Real.exp_pos _).le hek (by positivity)
        _ = Real.exp (a ^ 2 / 2) * m ^ (a ^ 2 / 2) := by
            rw [Real.mul_rpow (Real.exp_pos _).le hm0.le, ← Real.exp_mul, one_mul]
    have hmpow : m ^ (-α ^ 2) * m ^ (a ^ 2 / 2) ≤ ‖x - y‖ ^ (-eZero α gb) := by
      rw [← Real.rpow_add hm0]
      have he : -α ^ 2 + a ^ 2 / 2 = -eZero α gb := by unfold eZero; rw [hadef]; ring
      rw [he]
      refine Real.rpow_le_rpow_of_nonpos hxy0 hxym ?_
      have h1 : a ≤ α := by rw [hadef]; linarith
      have h2 : a ^ 2 ≤ α ^ 2 := pow_le_pow_left₀ ha0.le h1 2
      have h3 : 0 ≤ eZero α gb := by unfold eZero; rw [← hadef]; nlinarith
      linarith
    calc ENNReal.ofReal (Real.exp (α ^ 2 * cov[Z i, Z j; P])) *
          pairQ P Z α gb G (Finset.Icc n0 (scaleIdx ε)) (Finset.Icc n0 (scaleIdx δ)) i j x y
        ≤ ENNReal.ofReal (Real.exp (α ^ 2 * c) * m ^ (-α ^ 2)) *
          ENNReal.ofReal (Real.exp (a * (2 * α * c + 1) + a ^ 2 * c / 2) * (Real.exp (a ^ 2 / 2) * m ^ (a ^ 2 / 2))) := by
          gcongr
          refine hQ.trans (ENNReal.ofReal_le_ofReal ?_)
          exact mul_le_mul_of_nonneg_left hek' (Real.exp_pos _).le
      _ = ENNReal.ofReal (Real.exp (α ^ 2 * c + a * (2 * α * c + 1) + a ^ 2 * c / 2 + a ^ 2 / 2) *
          (m ^ (-α ^ 2) * m ^ (a ^ 2 / 2))) := by
          rw [← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hm0.le _))]
          congr 1
          rw [show α ^ 2 * c + a * (2 * α * c + 1) + a ^ 2 * c / 2 + a ^ 2 / 2 =
            α ^ 2 * c + (a * (2 * α * c + 1) + a ^ 2 * c / 2) + a ^ 2 / 2 by ring,
            Real.exp_add (α ^ 2 * c + (a * (2 * α * c + 1) + a ^ 2 * c / 2)) (a ^ 2 / 2),
            Real.exp_add (α ^ 2 * c) (a * (2 * α * c + 1) + a ^ 2 * c / 2)]
          ring
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have := mul_le_mul_of_nonneg_left hmpow (Real.exp_pos (α ^ 2 * c + a * (2 * α * c + 1) +
            a ^ 2 * c / 2 + a ^ 2 / 2)).le
          linarith [Real.exp_pos (α ^ 2 * c + α ^ 2 * n0)]
  · -- `m > e^{-n₀}`: bound the probability by `1`
    have hm' : Real.exp (-n0) < m := not_le.1 hsmall
    have hmp : m ^ (-α ^ 2) ≤ Real.exp (α ^ 2 * n0) := by
      rw [Real.rpow_def_of_pos hm0]
      refine Real.exp_le_exp.2 ?_
      have := Real.log_lt_log (Real.exp_pos _) hm'
      rw [Real.log_exp] at this
      nlinarith [sq_nonneg α]
    calc ENNReal.ofReal (Real.exp (α ^ 2 * cov[Z i, Z j; P])) *
          pairQ P Z α gb G (Finset.Icc n0 (scaleIdx ε)) (Finset.Icc n0 (scaleIdx δ)) i j x y
        ≤ ENNReal.ofReal (Real.exp (α ^ 2 * c) * m ^ (-α ^ 2)) * 1 := by
          gcongr
          exact pairQ_le_one α gb G _ _ i j x y
      _ ≤ _ := by
          rw [mul_one]
          refine ENNReal.ofReal_le_ofReal ?_
          have : Real.exp (α ^ 2 * c) * m ^ (-α ^ 2) ≤ Real.exp (α ^ 2 * c + α ^ 2 * n0) := by
            rw [Real.exp_add]
            exact mul_le_mul_of_nonneg_left hmp (Real.exp_pos _).le
          linarith

end LBMHigherDim
