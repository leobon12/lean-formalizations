import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Variation of constants for a finite linear system

`kap A c x t = cᵀ e^{tA} x`. If `Y` is continuous and `Y_t = Y_0 + ∫_0^t A Y + W_t b` for `t ≥ 0`, then
`∫_0^t cᵀ Y = ∫_0^t cᵀ e^{sA} Y_0 ds + ∫_0^t cᵀ e^{(t-s)A} b W_s ds`. The proof uses the `C¹` equation
`V' = A V + (Y_0 + W b)` for `V_t = ∫_0^t Y`, so no Fubini argument is needed.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Matrix

namespace OddDimQuantumCones.Lt

variable {n : ℕ}

/-- `kap A c x t = cᵀ e^{tA} x`. -/
def kap (A : Matrix (Fin n) (Fin n) ℝ) (c x : Fin n → ℝ) (t : ℝ) : ℝ :=
  c ⬝ᵥ (NormedSpace.exp (t • A)).mulVec x

section
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

lemma hasDerivAt_exp_entry (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • A) i j) ((NormedSpace.exp (t • A) * A) i j) t := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) A t
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)
  exact L.hasFDerivAt.comp_hasDerivAt t h

end

lemma kap_eq_sum (A : Matrix (Fin n) (Fin n) ℝ) (c x : Fin n → ℝ) (t : ℝ) :
    kap A c x t = ∑ i, c i * ∑ j, NormedSpace.exp (t • A) i j * x j := rfl

lemma kap_zero (A : Matrix (Fin n) (Fin n) ℝ) (c x : Fin n → ℝ) : kap A c x 0 = c ⬝ᵥ x := by
  simp [kap]

lemma kap_add (A : Matrix (Fin n) (Fin n) ℝ) (c x y : Fin n → ℝ) (t : ℝ) :
    kap A c (x + y) t = kap A c x t + kap A c y t := by
  simp [kap, Matrix.mulVec_add]

lemma kap_smul (A : Matrix (Fin n) (Fin n) ℝ) (c x : Fin n → ℝ) (a t : ℝ) :
    kap A c (a • x) t = a * kap A c x t := by
  simp [kap, Matrix.mulVec_smul]

/-- Product rule: `d/ds cᵀ e^{sA} v(s) = cᵀ e^{sA} (A v + v')`. -/
lemma hasDerivAt_kap_comp (A : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) {v : ℝ → Fin n → ℝ} {v' : Fin n → ℝ}
    {u : ℝ → ℝ} {u' s : ℝ} (hu : HasDerivAt u u' s) (hv : HasDerivAt v v' s) :
    HasDerivAt (fun s => kap A c (v s) (u s)) (kap A c (u' • A.mulVec (v s) + v') (u s)) s := by
  have h : HasDerivAt (fun s => kap A c (v s) (u s))
      (∑ i, c i * ∑ j, ((NormedSpace.exp (u s • A) * A) i j * u' * v s j +
        NormedSpace.exp (u s • A) i j * v' j)) s := by
    have h1 : ∀ i, HasDerivAt (fun s => ∑ j, NormedSpace.exp (u s • A) i j * v s j)
        (∑ j, ((NormedSpace.exp (u s • A) * A) i j * u' * v s j + NormedSpace.exp (u s • A) i j * v' j)) s :=
      fun i => HasDerivAt.fun_sum fun j _ =>
        ((hasDerivAt_exp_entry A i j (u s)).comp s hu).mul (hasDerivAt_pi.1 hv j)
    simp only [kap_eq_sum]
    exact HasDerivAt.fun_sum fun i _ => (h1 i).const_mul (c i)
  convert h using 1
  rw [kap_add, kap_smul]
  simp only [Finset.sum_add_distrib, mul_add]
  congr 1
  have : ∀ i, ∑ j, (NormedSpace.exp (u s • A) * A) i j * u' * v s j =
      u' * (NormedSpace.exp (u s • A)).mulVec (A.mulVec (v s)) i := by
    intro i
    rw [Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [this, kap, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma hasDerivAt_kap (A : Matrix (Fin n) (Fin n) ℝ) (c x : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (kap A c x) (kap A c (A.mulVec x) t) t := by
  simpa using hasDerivAt_kap_comp A c (hasDerivAt_id t) (hasDerivAt_const t x)

lemma continuous_kap (A : Matrix (Fin n) (Fin n) ℝ) (c x : Fin n → ℝ) : Continuous (kap A c x) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_kap A c x t).continuousAt

/-- **Variation of constants**, in integrated form. -/
theorem integral_output_eq (A : Matrix (Fin n) (Fin n) ℝ) (b c : Fin n → ℝ) {Y : ℝ → Fin n → ℝ} {w : ℝ → ℝ}
    (hY : Continuous Y) (hw : Continuous w) {t : ℝ} (ht : 0 ≤ t)
    (hsde : ∀ s ∈ Set.Icc 0 t, Y s = Y 0 + (∫ u in (0 : ℝ)..s, A.mulVec (Y u)) + w s • b) :
    ∫ u in (0 : ℝ)..t, c ⬝ᵥ Y u =
      (∫ s in (0 : ℝ)..t, kap A c (Y 0) s) + ∫ s in (0 : ℝ)..t, kap A c b (t - s) * w s := by
  set V : ℝ → Fin n → ℝ := fun s => ∫ u in (0 : ℝ)..s, Y u with hV
  have hVd : ∀ s, HasDerivAt V (Y s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (hY.intervalIntegrable _ _)
      (hY.stronglyMeasurableAtFilter _ _) hY.continuousAt
  have hV0 : V 0 = 0 := by simp [hV]
  -- a constant linear map commutes with the integral
  have hAV : ∀ s, (∫ u in (0 : ℝ)..s, A.mulVec (Y u)) = A.mulVec (V s) := fun s =>
    (LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)).intervalIntegral_comp_comm (hY.intervalIntegrable 0 s)
  have hcV : (∫ u in (0 : ℝ)..t, c ⬝ᵥ Y u) = c ⬝ᵥ V t :=
    (LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ c)).intervalIntegral_comp_comm
      (hY.intervalIntegrable 0 t)
  have hder : ∀ s ∈ Set.uIcc 0 t, HasDerivAt (fun s => kap A c (V s) (t - s))
      (kap A c (Y 0) (t - s) + kap A c b (t - s) * w s) s := by
    intro s hs
    rw [Set.uIcc_of_le ht] at hs
    have hu : HasDerivAt (fun s : ℝ => t - s) (-1) s := by simpa using (hasDerivAt_id s).const_sub t
    have h := hasDerivAt_kap_comp A c hu (hVd s)
    convert h using 1
    rw [mul_comm, ← kap_smul, ← kap_add]
    congr 1
    rw [hsde s hs, hAV, neg_one_smul]
    abel
  have hc1 : Continuous fun s => kap A c (Y 0) (t - s) :=
    (continuous_kap A c _).comp (continuous_const.sub continuous_id)
  have hc2 : Continuous fun s => kap A c b (t - s) * w s :=
    ((continuous_kap A c _).comp (continuous_const.sub continuous_id)).mul hw
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hder ((hc1.add hc2).intervalIntegrable _ _)
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_left (fun s => kap A c (Y 0) s) t] at h
  simp only [sub_self, sub_zero, hV0, kap_zero] at h
  rw [hcV, h]
  simp [kap]

end OddDimQuantumCones.Lt
