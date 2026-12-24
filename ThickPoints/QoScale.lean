import ThickPoints.SkelRT8
import ThickPoints.LhPotential
import ThickPoints.QgMain

/-!
# Step M17, part 2: the scales fit together

`Σ_{l<n} ∫_{1/A}^1 q(A^l z/s) ds/s = ∫_{A^{-n}}^1 q(z/u) du/u`, for `A = S = 2^{M₀}` and for `A = λ`; the covariances of the two fields. The number of the reveals.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open PositiveQMetric
open scoped RealInnerProductSpace

namespace ThickPoints.Qo

variable {d : ℕ} {K : Space d → ℝ}

/-- One scale step: substitution `s = A^l u`. -/
theorem integral_scale {A : ℝ} (hA : 1 < A) (F : ℝ → ℝ) (l : ℕ) :
    ∫ s in Ioo A⁻¹ 1, F ((A ^ l)⁻¹ * s) / s = ∫ u in Ioo ((A ^ (l + 1))⁻¹) ((A ^ l)⁻¹), F u / u := by
  have h0 : (0 : ℝ) < A := by linarith
  have hp : (0 : ℝ) < (A ^ l)⁻¹ := by positivity
  have h1 : A⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hA.le
  have h2 : (A ^ (l + 1))⁻¹ ≤ (A ^ l)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ hA.le (Nat.le_succ l))
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h1, ← intervalIntegral.integral_of_le h2]
  have h := intervalIntegral.integral_comp_mul_left (a := A⁻¹) (b := 1) (fun u => F u / u) hp.ne'
  have e1 : (A ^ l)⁻¹ * A⁻¹ = (A ^ (l + 1))⁻¹ := by rw [pow_succ, mul_inv]
  rw [e1, mul_one, smul_eq_mul, inv_inv] at h
  have e2 : ∀ s, F ((A ^ l)⁻¹ * s) / s = (A ^ l)⁻¹ * (F ((A ^ l)⁻¹ * s) / ((A ^ l)⁻¹ * s)) := by
    intro s
    rcases eq_or_ne s 0 with rfl | hs
    · simp
    · field_simp
  simp only [e2]
  rw [intervalIntegral.integral_const_mul, h, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

theorem sum_scales (hK : IsBandKernel K) {A : ℝ} (hA : 1 < A) (z : Space d) (n : ℕ) :
    ∑ l ∈ Finset.range n, ∫ s in Ioo A⁻¹ 1, overlap K (s⁻¹ • (A ^ l • z)) / s = ∫ u in Ioo ((A ^ n)⁻¹) 1, overlap K (u⁻¹ • z) / u := by
  have h0 : (0 : ℝ) < A := by linarith
  have hint : ∀ {a b : ℝ}, 0 < a → a ≤ b → IntervalIntegrable (fun u : ℝ => overlap K (u⁻¹ • z) / u) volume a b := fun ha hab =>
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 (Lh.integrableOn_integrand hK z ha)
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : (A ^ (n + 1))⁻¹ ≤ (A ^ n)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ hA.le (Nat.le_succ n))
    have h3 : (A ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hA.le)
    have e : ∀ s : ℝ, overlap K (s⁻¹ • (A ^ n • z)) / s = (fun u => overlap K (u⁻¹ • z)) ((A ^ n)⁻¹ * s) / s := by
      intro s; simp only [mul_inv, inv_inv, smul_smul, mul_comm]
    rw [Finset.sum_range_succ, ih]
    simp only [e]
    rw [integral_scale hA (fun u => overlap K (u⁻¹ • z)) n, ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le h2, ← intervalIntegral.integral_of_le h3, ← intervalIntegral.integral_of_le (h2.trans h3), add_comm,
      intervalIntegral.integral_add_adjacent_intervals (hint (by positivity) h2) (hint (by positivity) h3)]

/-- The covariance of the field `Σ_l ξ_l(k_{S^l x})`. -/
theorem sum_inner_kVec {M₀ : ℕ} (hM : 1 ≤ M₀) (n : ℕ) (x y : Space d) :
    ∑ l : Fin n, ⟪RT8.kVec ((2 : ℝ) ^ M₀) (((2 : ℝ) ^ M₀) ^ (l : ℕ) • x), RT8.kVec ((2 : ℝ) ^ M₀) (((2 : ℝ) ^ M₀) ^ (l : ℕ) • y)⟫ = bandCov (RT8.kern d) 0 (n * M₀) x y := by
  have hK : IsBandKernel (RT8.kern d) := Qg.isBandKernel_kern
  have hS : (1 : ℝ) < 2 ^ M₀ := one_lt_pow₀ (by norm_num) (by omega)
  have h := sum_scales hK hS (x - y) n
  rw [Finset.sum_range] at h
  have e : (2 : ℝ) ^ (-((n : ℝ) * M₀)) = (((2 : ℝ) ^ M₀) ^ n)⁻¹ := by
    rw [Real.rpow_neg (by norm_num), ← pow_mul, ← Real.rpow_natCast]; push_cast; rw [mul_comm]
  rw [bandCov, e, neg_zero, Real.rpow_zero, ← h]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [smul_sub]
  exact ST.inner_bandVec hK (by positivity) 1 _ _

theorem pt_smul {m : ℕ} (c : ℝ) (v : Space m) : RT8.pt (c • v) 0 = c • RT8.pt v 0 := by
  simp only [RT8.pt, zero_smul, add_zero, map_smul]

/-- The covariance of the flat field `Σ_l ξ_l(p^λ_{λ^l v})`. -/
theorem sum_inner_pVec {m : ℕ} {S lam : ℝ} (hS : 1 < S) (hlam : S ≤ lam) (n : ℕ) (v v' : Space m) :
    ∑ l : Fin n, ⟪RT8.pVec S lam (lam ^ (l : ℕ) • v), RT8.pVec S lam (lam ^ (l : ℕ) • v')⟫ =
      Real.log S / Real.log lam * bandCov (RT8.kern (m + 1)) 0 (n * Real.logb 2 lam) (RT8.pt v 0) (RT8.pt v' 0) := by
  have hK : IsBandKernel (RT8.kern (m + 1)) := Qg.isBandKernel_kern
  have h1 : 1 < lam := hS.trans_le hlam
  have h := sum_scales hK h1 (RT8.pt v 0 - RT8.pt v' 0) n
  rw [Finset.sum_range] at h
  have e : (2 : ℝ) ^ (-((n : ℝ) * Real.logb 2 lam)) = (lam ^ n)⁻¹ := by
    rw [Real.rpow_neg (by norm_num), mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by linarith), Real.rpow_natCast]
  rw [bandCov, e, neg_zero, Real.rpow_zero, ← h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have := Qg.inner_pVec hS hlam (lam ^ (l : ℕ) • v) (lam ^ (l : ℕ) • v')
  refine Eq.trans this ?_
  have e2 : Qg.pt (lam ^ (l : ℕ) • v) 0 - Qg.pt (lam ^ (l : ℕ) • v') 0 = lam ^ (l : ℕ) • (RT8.pt v 0 - RT8.pt v' 0) := by
    rw [smul_sub, ← pt_smul, ← pt_smul]; rfl
  rw [e2]; rfl

/-! ### The number of the reveals -/

instance (K g : ℕ) : DecidablePred (RT8.IsReveal K g) := fun l => inferInstanceAs (Decidable (l % K + g + 2 ≤ K))

/-- At least half of the steps are reveals. -/
theorem card_reveals {K g : ℕ} (h : 2 * (g + 2) ≤ K) (n : ℕ) : n ≤ 2 * Fintype.card {l : Fin n // RT8.IsReveal K g l} := by
  have h1 := Fintype.card_subtype_compl fun l : Fin n => RT8.IsReveal K g l
  have h2 : Fintype.card {l : Fin n // ¬ RT8.IsReveal K g l} ≤ Fintype.card {l : Fin n // RT8.IsReveal K g l} := by
    have key : ∀ l : ℕ, ¬ RT8.IsReveal K g l → g + 1 ≤ l ∧ RT8.IsReveal K g (l - (g + 1)) := by
      intro l hl
      unfold RT8.IsReveal at hl ⊢
      have h3 := Nat.mod_lt l (show 0 < K by omega)
      have h4 := Nat.div_add_mod l K
      have h5 : (l - (g + 1)) % K = l % K - (g + 1) := by
        have : l - (g + 1) = (l % K - (g + 1)) + K * (l / K) := by omega
        rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have h6 := Nat.mod_le l K
      rw [h5]; omega
    refine Fintype.card_le_of_injective (fun l => ⟨⟨(l.1 : ℕ) - (g + 1), lt_of_le_of_lt (Nat.sub_le _ _) l.1.2⟩, (key _ l.2).2⟩) fun a b hab => ?_
    have h3 := (key _ a.2).1
    have h4 := (key _ b.2).1
    have h5 : (a.1 : ℕ) - (g + 1) = (b.1 : ℕ) - (g + 1) := by simpa using hab
    exact Subtype.ext (Fin.ext (by omega))
  have h3 := Fintype.card_subtype_le fun l : Fin n => RT8.IsReveal K g l
  rw [Fintype.card_fin] at h1 h3
  omega

end ThickPoints.Qo
