import ThickPoints.SkelRT7

/-!
# Step H7, part 2: the deterministic estimate

`later N i γ = ∑_{i ≤ l < N} θ ℓ_l φ(γ_l/√m)` is the vertical displacement of the walk after step `i`, as a function of the
gradients `γ`. `main_ineq`: the part of `Z_i` explained by the gradient is at least `θ √m ψ_δ(|γ_i|/√m)` at this displacement.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric
open scoped RealInnerProductSpace

namespace ThickPoints.Ma

variable {m : ℕ}

/-- The vertical displacement of the walk between the steps `i` and `N`, as a function of the gradients. -/
def later (J : ℕ) (ℓ₀ θ : ℝ) (N i : ℕ) (γ : ℕ → Space m) : Space m :=
  ∑ l ∈ Finset.Ico i N, (θ * RT7.ell J ℓ₀ l) • RT7.phi ((√m)⁻¹ • γ l)

lemma ell_pos {J : ℕ} {ℓ₀ : ℝ} (h : 0 < ℓ₀) (i : ℕ) : 0 < RT7.ell J ℓ₀ i := by unfold RT7.ell; positivity

lemma ell_succ (J : ℕ) (ℓ₀ : ℝ) (i : ℕ) : RT7.ell J ℓ₀ (i + 1) * 2 ^ J = RT7.ell J ℓ₀ i := by
  unfold RT7.ell
  rw [mul_add, pow_add, mul_one, inv_pow (2 : ℝ) J]
  field_simp

lemma two_le_pow {J : ℕ} (hJ : 1 ≤ J) : (2 : ℝ) ≤ 2 ^ J := by
  calc (2 : ℝ) = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ J := pow_le_pow_right₀ (by norm_num) hJ

lemma sum_ell (J : ℕ) (ℓ₀ : ℝ) (i n : ℕ) :
    (∑ l ∈ Finset.Ico (i + 1) (i + 1 + n), RT7.ell J ℓ₀ l) * (2 ^ J - 1) = RT7.ell J ℓ₀ i - RT7.ell J ℓ₀ (i + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), add_mul, ih, ← ell_succ J ℓ₀ (i + n)]
    rw [show i + 1 + n = i + n + 1 by ring, show i + (n + 1) = i + n + 1 by ring]; ring

lemma sum_ell_le {J : ℕ} (hJ : 1 ≤ J) {ℓ₀ : ℝ} (h0 : 0 < ℓ₀) {i N : ℕ} (hi : i < N) :
    ∑ l ∈ Finset.Ico (i + 1) N, RT7.ell J ℓ₀ l ≤ RT7.ell J ℓ₀ i / (2 ^ J - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hi)
  have h2 := two_le_pow hJ
  rw [le_div_iff₀ (by linarith), sum_ell]
  linarith [ell_pos (J := J) h0 (i + n)]

lemma norm_phi_le (w : Space m) : ‖RT7.phi w‖ ≤ 1 := by
  unfold RT7.phi
  have : 0 < 1 + ‖w‖ := by positivity
  rw [norm_smul, norm_inv, Real.norm_of_nonneg this.le, inv_mul_le_iff₀ this]
  linarith

lemma continuous_phi : Continuous (RT7.phi : Space m → Space m) := by
  unfold RT7.phi
  exact ((by fun_prop : Continuous fun w : Space m => 1 + ‖w‖).inv₀ fun w => by positivity).smul continuous_id

lemma continuous_later (J : ℕ) (ℓ₀ θ : ℝ) (N i : ℕ) : Continuous (later (m := m) J ℓ₀ θ N i) := by
  unfold later
  refine continuous_finsetSum _ fun l _ => ?_
  have h1 : Continuous fun γ : ℕ → Space m => (√m)⁻¹ • γ l :=
    ((continuous_apply l : Continuous fun γ : ℕ → Space m => γ l)).fun_const_smul _
  exact (continuous_phi.comp h1).fun_const_smul (θ * RT7.ell J ℓ₀ l)

/-- The one-band estimate: `A` is the part of the band explained by its gradient. -/
theorem main_ineq (hm : 1 ≤ m) {J : ℕ} (hJ : 1 ≤ J) {ℓ₀ θ σ M A : ℝ} (h0 : 0 < ℓ₀) (hθ : 0 < θ) (hσ : 0 < σ) (hM : 0 < M)
    {i N : ℕ} (hi : i < N) (γ : ℕ → Space m)
    (hA : |A - ⟪γ i, later J ℓ₀ θ N i γ⟫ / RT7.ell J ℓ₀ i| ≤
      M * ‖γ i‖ * ‖later J ℓ₀ θ N i γ‖ ^ 2 / (2 * σ * RT7.ell J ℓ₀ i ^ 2)) :
    θ * m * RT7.psi (2 / ((2 : ℝ) ^ J - 1) + 2 * M * θ / σ) (‖γ i‖ / √m) ≤ √m * A := by
  have hsm : 0 < √(m : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hm)
  have hmm : √(m : ℝ) * √m = m := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have h2 := two_le_pow hJ
  set ℓ := RT7.ell J ℓ₀ i with hℓ
  have hlp : 0 < ℓ := ell_pos h0 i
  set u : Space m := (√m)⁻¹ • γ i with hu
  have hγ : γ i = √m • u := by rw [hu, smul_smul, mul_inv_cancel₀ hsm.ne', one_smul]
  have hr : ‖γ i‖ / √m = ‖u‖ := by rw [hu, norm_smul, norm_inv, Real.norm_of_nonneg hsm.le]; field_simp
  have hγn : ‖γ i‖ = √m * ‖u‖ := by rw [← hr]; field_simp
  set τ : Space m := ∑ l ∈ Finset.Ico (i + 1) N, (θ * RT7.ell J ℓ₀ l) • RT7.phi ((√m)⁻¹ • γ l) with hτ
  have hW : later J ℓ₀ θ N i γ = (θ * ℓ) • RT7.phi u + τ := by
    unfold later; rw [Finset.sum_eq_sum_Ico_succ_bot hi]
  have hR : 0 < (2 : ℝ) ^ J - 1 := by linarith
  have hτn : ‖τ‖ ≤ θ * ℓ / (2 ^ J - 1) := by
    calc ‖τ‖ ≤ ∑ l ∈ Finset.Ico (i + 1) N, θ * RT7.ell J ℓ₀ l := by
          refine norm_sum_le_of_le _ fun l _ => ?_
          have h3 : 0 < θ * RT7.ell J ℓ₀ l := mul_pos hθ (ell_pos h0 l)
          rw [norm_smul, Real.norm_of_nonneg h3.le]
          exact mul_le_of_le_one_right h3.le (norm_phi_le _)
      _ = θ * ∑ l ∈ Finset.Ico (i + 1) N, RT7.ell J ℓ₀ l := by rw [Finset.mul_sum]
      _ ≤ θ * (ℓ / (2 ^ J - 1)) := mul_le_mul_of_nonneg_left (sum_ell_le hJ h0 hi) hθ.le
      _ = _ := by ring
  have hτ1 : θ * ℓ / (2 ^ J - 1) ≤ θ * ℓ := div_le_self (by positivity) (by linarith)
  have hWn : ‖later J ℓ₀ θ N i γ‖ ≤ 2 * θ * ℓ := by
    rw [hW]
    have h3 : ‖(θ * ℓ) • RT7.phi u‖ ≤ θ * ℓ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (norm_phi_le _)
    linarith [norm_add_le ((θ * ℓ) • RT7.phi u) τ]
  set r := ‖u‖ with hrdef
  have hr0 : 0 ≤ r := norm_nonneg _
  have hin : ⟪γ i, later J ℓ₀ θ N i γ⟫ ≥ θ * ℓ * √m * (r ^ 2 / (1 + r)) - √m * r * (θ * ℓ / (2 ^ J - 1)) := by
    have h3 : ⟪γ i, RT7.phi u⟫ = √m * (r ^ 2 / (1 + r)) := by
      rw [hγ, RT7.phi, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
    have h4 : -(√m * r * (θ * ℓ / (2 ^ J - 1))) ≤ ⟪γ i, τ⟫ := by
      have h5 := abs_le.1 (abs_real_inner_le_norm (γ i) τ)
      have h6 : ‖γ i‖ * ‖τ‖ ≤ √m * r * (θ * ℓ / (2 ^ J - 1)) := by
        rw [hγn]; exact mul_le_mul_of_nonneg_left hτn (by positivity)
      linarith [h5.1]
    rw [hW, inner_add_right, real_inner_smul_right, h3]; linarith
  have hq : M * ‖γ i‖ * ‖later J ℓ₀ θ N i γ‖ ^ 2 / (2 * σ * ℓ ^ 2) ≤ √m * r * (2 * M * θ ^ 2 / σ) := by
    have h3 : ‖later J ℓ₀ θ N i γ‖ ^ 2 ≤ (2 * θ * ℓ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hWn 2
    calc _ ≤ M * ‖γ i‖ * (2 * θ * ℓ) ^ 2 / (2 * σ * ℓ ^ 2) := by gcongr
      _ = _ := by rw [hγn]; field_simp
  have hA1 : θ * √m * (r ^ 2 / (1 + r)) - √m * r * (θ / (2 ^ J - 1)) - √m * r * (2 * M * θ ^ 2 / σ) ≤ A := by
    have h3 : (θ * ℓ * √m * (r ^ 2 / (1 + r)) - √m * r * (θ * ℓ / (2 ^ J - 1))) / ℓ ≤ ⟪γ i, later J ℓ₀ θ N i γ⟫ / ℓ :=
      div_le_div_of_nonneg_right hin hlp.le
    have h4 : (θ * ℓ * √m * (r ^ 2 / (1 + r)) - √m * r * (θ * ℓ / (2 ^ J - 1))) / ℓ =
        θ * √m * (r ^ 2 / (1 + r)) - √m * r * (θ / (2 ^ J - 1)) := by field_simp
    linarith [(abs_le.1 hA).1]
  rw [hr]
  have h5 := mul_le_mul_of_nonneg_left hA1 hsm.le
  refine le_trans ?_ h5
  have h6 : √m * (θ * √m * (r ^ 2 / (1 + r)) - √m * r * (θ / (2 ^ J - 1)) - √m * r * (2 * M * θ ^ 2 / σ)) =
      θ * (√m * √m) * (r ^ 2 / (1 + r) - r * (1 / (2 ^ J - 1)) - r * (2 * M * θ / σ)) := by ring
  rw [h6, hmm]
  unfold RT7.psi
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h7 : 0 ≤ r * (1 / (2 ^ J - 1)) := by positivity
  have h8 : (2 / ((2 : ℝ) ^ J - 1) + 2 * M * θ / σ) * r = 2 * (r * (1 / (2 ^ J - 1))) + r * (2 * M * θ / σ) := by ring
  rw [h8]; linarith

end ThickPoints.Ma
