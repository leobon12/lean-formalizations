import NonposCharge.Proofs.S13ResConv

/-!
# The cutoff family (for Lemma 13.1)

`Ψ_t` and its derivatives are `O(w)`, and `(x,s) ↦ χ(s²z) Ψ_t(x-z)` is locally Lipschitz with weight `w(z)`, down to `s = 0`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric

namespace NonposCharge.Proofs.S13Res

variable {d : ℕ}

/-- `s ↦ χ(s²z)` is Lipschitz with constant `C (1+|z|)^{1/2}`. -/
theorem exists_cutoff_lip (χ : Test d) : ∃ M : ℝ, 0 ≤ M ∧ ∀ (z : Space d) (s s' : ℝ),
    |χ (s ^ 2 • z) - χ (s' ^ 2 • z)| ≤ M * (1 + ‖z‖) ^ (1 / 2 : ℝ) * |s - s'| := by
  have hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ χ) := (contDiff_infty_iff_fderiv.1 χ.contDiff).2
  obtain ⟨M, hM⟩ := ((χ.hasCompactSupport.fderiv (𝕜 := ℝ)).norm.mul_left (f := fun w : Space d => √‖w‖)).exists_bound_of_continuous
    ((Real.continuous_sqrt.comp continuous_norm).mul hd.continuous.norm)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨2 * M, by positivity, fun z s s' => ?_⟩
  have h1 : ∀ r ∈ (univ : Set ℝ), HasDerivWithinAt (fun r : ℝ => χ (r ^ 2 • z)) (fderiv ℝ χ (r ^ 2 • z) ((2 * r) • z)) univ r := by
    intro r _
    have h2 : HasDerivAt (fun r : ℝ => r ^ 2 • z) ((2 * r) • z) r := by simpa using (hasDerivAt_pow 2 r).smul_const z
    exact (((χ.contDiff.differentiable (by simp)) (r ^ 2 • z)).hasFDerivAt.comp_hasDerivAt r h2).hasDerivWithinAt
  have h3 : ∀ r ∈ (univ : Set ℝ), ‖fderiv ℝ χ (r ^ 2 • z) ((2 * r) • z)‖ ≤ 2 * M * (1 + ‖z‖) ^ (1 / 2 : ℝ) := by
    intro r _
    have h4 := hM (r ^ 2 • z)
    simp only [Pi.mul_apply, norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_smul, norm_pow, Real.norm_eq_abs, sq_abs, abs_norm] at h4
    rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs] at h4
    have h5 : √‖z‖ ≤ (1 + ‖z‖) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt (by linarith)
    calc ‖fderiv ℝ χ (r ^ 2 • z) ((2 * r) • z)‖ ≤ ‖fderiv ℝ χ (r ^ 2 • z)‖ * ‖(2 * r) • z‖ := ContinuousLinearMap.le_opNorm _ _
      _ = 2 * (|r| * √‖z‖ * ‖fderiv ℝ χ (r ^ 2 • z)‖) * √‖z‖ := by
          have h6 := Real.mul_self_sqrt (norm_nonneg z)
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_two]
          linear_combination (-2 * |r| * ‖fderiv ℝ χ (r ^ 2 • z)‖) * h6
      _ ≤ 2 * M * (1 + ‖z‖) ^ (1 / 2 : ℝ) := by gcongr
  exact (convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le h1 h3 (mem_univ s') (mem_univ s))

variable {K : NoiseKernel d} (Ψ : ResidKernel K)

theorem iteratedFDeriv_dil_le {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Space d,
    ‖iteratedFDeriv ℝ n (Ψ.dil t) z‖ ≤ C * (1 + ‖z‖) ^ (-((d : ℝ) + 1)) := by
  obtain ⟨C, hC⟩ := Ψ.decay n
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  have ha : 1 ≤ (2 : ℝ) ^ t := Real.one_le_rpow one_le_two ht
  have ha0 : 0 < (2 : ℝ) ^ t := by positivity
  refine ⟨(2 : ℝ) ^ (t * d) * (((2 : ℝ) ^ t) ^ n * C), by positivity, fun z => ?_⟩
  have h1 : Ψ.dil t = (2 : ℝ) ^ (t * d) • fun x => Ψ.toFun ((2 : ℝ) ^ t • x) := by funext x; rfl
  have h2 : ContDiff ℝ n fun x => Ψ.toFun ((2 : ℝ) ^ t • x) := (Ψ.smooth.comp (contDiff_const_smul _)).of_le (by exact_mod_cast le_top)
  rw [h1, iteratedFDeriv_const_smul_apply h2.contDiffAt, iteratedFDeriv_comp_const_smul _ (Ψ.smooth.of_le (by exact_mod_cast le_top)),
    norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((hC _).trans (mul_le_mul_of_nonneg_left ?_ hC0)) (by positivity)) (by positivity)
  refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith)
  rw [norm_smul, Real.norm_of_nonneg ha0.le]
  nlinarith [norm_nonneg z]

theorem rpow_eq_wt (z : Space d) : (1 + ‖z‖) ^ (-((d : ℝ) + 1)) * (1 + ‖z‖) ^ (1 / 2 : ℝ) = wt z := by
  rw [wt, ← Real.rpow_add (by positivity)]; congr 1; ring

theorem nice_dil {t : ℝ} (ht : 0 ≤ t) : Nice (Ψ.dil t) := by
  refine ⟨Ψ.contDiff_dil t, fun n => ?_⟩
  obtain ⟨C, hC0, hC⟩ := iteratedFDeriv_dil_le Ψ ht n
  refine ⟨C, hC0, fun z => (hC z).trans (mul_le_mul_of_nonneg_left ?_ hC0)⟩
  rw [wt]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg z]) (by linarith)

/-- The function `z ↦ χ(s²z) Ψ_t(x-z)`. -/
def cfun (t : ℝ) (χ : Test d) (x : Space d) (s : ℝ) (z : Space d) : ℝ := χ (s ^ 2 • z) * Ψ.dil t (x - z)

theorem continuous_cfun (t : ℝ) (χ : Test d) (x : Space d) (s : ℝ) : Continuous (cfun Ψ t χ x s) :=
  (χ.continuous.comp (continuous_const_smul _)).mul ((Ψ.contDiff_dil t).continuous.comp (continuous_const.sub continuous_id))

theorem exists_cfun_adm {t : ℝ} (ht : 0 ≤ t) (χ : Test d) (x : Space d) : ∃ A : ℝ, ∀ s, Adm (cfun Ψ t χ x s) A := by
  obtain ⟨B, hB⟩ := χ.hasCompactSupport.exists_bound_of_continuous χ.continuous
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  obtain ⟨A, hA0, hA⟩ := (nice_dil Ψ ht).exists_adm
  refine ⟨B * (A * (1 + ‖x‖) ^ ((d : ℝ) + 1 / 2)), fun s => ⟨continuous_cfun Ψ t χ x s, fun z => ?_⟩⟩
  rw [cfun, abs_mul, mul_assoc]
  exact mul_le_mul (hB _) ((hA.refl hA0 x).bound z) (abs_nonneg _) hB0

/-- The weighted Lipschitz bound. -/
theorem exists_cfun_lip {t : ℝ} (ht : 0 ≤ t) (χ : Test d) (R : ℝ) : ∃ L : ℝ, 0 ≤ L ∧ ∀ (x x' : Space d) (s s' : ℝ),
    ‖x‖ ≤ R → ‖x'‖ ≤ R → ∀ z, |cfun Ψ t χ x s z - cfun Ψ t χ x' s' z| ≤ L * (‖x - x'‖ + |s - s'|) * wt z := by
  obtain ⟨B, hB⟩ := χ.hasCompactSupport.exists_bound_of_continuous χ.continuous
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  obtain ⟨M, hM0, hM⟩ := exists_cutoff_lip χ
  obtain ⟨A, hA0, hA⟩ := iteratedFDeriv_dil_le Ψ ht 0
  obtain ⟨L, hL0, hL⟩ := (nice_dil Ψ ht).exists_lip (2 * R)
  by_cases hR : 0 ≤ R
  swap
  · exact ⟨0, le_rfl, fun x _ _ _ hx => absurd ((norm_nonneg x).trans hx) hR⟩
  have hw : ∀ (x z : Space d), ‖x‖ ≤ R → (1 + ‖x - z‖) ^ (-((d : ℝ) + 1)) ≤ (1 + R) ^ ((d : ℝ) + 1) * (1 + ‖z‖) ^ (-((d : ℝ) + 1)) := by
    intro x z hx
    have h1 : 1 + ‖z‖ ≤ (1 + R) * (1 + ‖x - z‖) := by
      have := norm_sub_norm_le z x
      rw [norm_sub_rev] at this
      nlinarith [norm_nonneg (x - z)]
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ (d : ℝ) + 1)
    rw [Real.mul_rpow (by positivity) (by positivity)] at h2
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity),
      inv_mul_le_iff₀ (by positivity), mul_comm]
    exact h2
  set c1 : ℝ := M * A * (1 + R) ^ ((d : ℝ) + 1) with hc1
  set c2 : ℝ := B * L * (1 + R) ^ ((d : ℝ) + 1 / 2) with hc2
  have h1 : 0 ≤ c1 := by positivity
  have h2 : 0 ≤ c2 := by positivity
  refine ⟨c1 + c2, by positivity, fun x x' s s' hx hx' z => ?_⟩
  have hz := (wt_pos z).le
  have e : cfun Ψ t χ x s z - cfun Ψ t χ x' s' z = (χ (s ^ 2 • z) - χ (s' ^ 2 • z)) * Ψ.dil t (x - z) +
      χ (s' ^ 2 • z) * (Ψ.dil t (x - z) - Ψ.dil t (x' - z)) := by simp only [cfun]; ring
  have h3 : |(χ (s ^ 2 • z) - χ (s' ^ 2 • z)) * Ψ.dil t (x - z)| ≤ c1 * |s - s'| * wt z := by
    rw [abs_mul]
    have h4 : |Ψ.dil t (x - z)| ≤ A * ((1 + R) ^ ((d : ℝ) + 1) * (1 + ‖z‖) ^ (-((d : ℝ) + 1))) := by
      have := hA (x - z)
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
      exact this.trans (mul_le_mul_of_nonneg_left (hw x z hx) hA0)
    refine (mul_le_mul (hM z s s') h4 (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [← rpow_eq_wt z, hc1]; ring
  have h5 : |χ (s' ^ 2 • z) * (Ψ.dil t (x - z) - Ψ.dil t (x' - z))| ≤ c2 * ‖x - x'‖ * wt z := by
    rw [abs_mul]
    have h6 := hL (x' - z) (x - x') ((norm_sub_le _ _).trans (by linarith))
    rw [show x' - z + (x - x') = x - z by abel] at h6
    have h7 := wt_sub_le x' z hx'
    refine (mul_le_mul (hB _) (h6.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h7 hL0) (norm_nonneg _))) (abs_nonneg _) hB0).trans_eq ?_
    rw [hc2]; ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add h3 h5).trans ?_)
  have h8 := norm_nonneg (x - x')
  have h9 := abs_nonneg (s - s')
  have h10 : c1 * |s - s'| + c2 * ‖x - x'‖ ≤ (c1 + c2) * (‖x - x'‖ + |s - s'|) := by nlinarith [mul_nonneg h1 h8, mul_nonneg h2 h9]
  calc _ = (c1 * |s - s'| + c2 * ‖x - x'‖) * wt z := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h10 hz

end NonposCharge.Proofs.S13Res
