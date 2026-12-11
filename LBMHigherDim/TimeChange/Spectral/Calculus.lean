import LBMHigherDim.TimeChange.Spectral.Scalar

/-!
# The continuous functional calculus facts used (blueprint L2A, Lemmas L2A.7(d), L2A.8)

Stated for a self-adjoint element `G` of a C*-algebra `A` (applied to `A = L(L²(ν; ℂ))`); Mathlib's `cfc` replaces
[Reed–Simon I, Theorem VII.1] (L2A notes, R3-L2A#11, #12).

* `spectrum_nonneg_of_inv`: if `1 + λG` is invertible for every `λ > 0`, then `σ(G) ⊆ [0, ∞)` (Lemma L2A.7(d));
* `cfc_psiApprox_eq`: `ψ_m(G) = λ^m G^{m−k} W^m` with `W = (1 + λG)^{−1}`, `λ = m/s` (Lemma L2A.8);
* `tendsto_cfc_psiApprox`: `ψ_m(G) → Ψ_s(G)` in operator norm (Lemmas L2A.8(iii), L2A.9).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology
open scoped ENNReal NNReal

namespace LBMHigherDim.Spectral

variable {A : Type*} [CStarAlgebra A]

theorem algebraMap_real_eq_smul (r : ℝ) : algebraMap ℝ A r = (r : ℂ) • (1 : A) := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact (Complex.coe_smul r (1 : A)).symm

/-- **Lemma L2A.7(d)**: invertibility of `1 + λG` for all `λ > 0` puts the real spectrum in `[0, ∞)`. -/
theorem spectrum_nonneg_of_inv {G : A}
    (hinv : ∀ lam : ℝ, 0 < lam → ∃ W : A, W * (1 + (lam : ℂ) • G) = 1 ∧ (1 + (lam : ℂ) • G) * W = 1) :
    ∀ r ∈ spectrum ℝ G, 0 ≤ r := by
  intro r hr
  by_contra hneg
  push_neg at hneg
  obtain ⟨W, hW1, hW2⟩ := hinv (-1 / r) (by rw [neg_div, neg_pos]; exact div_neg_of_pos_of_neg one_pos hneg)
  apply hr
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hneg.ne
  have hx : algebraMap ℝ A r - G = (r : ℂ) • (1 + ((-1 / r : ℝ) : ℂ) • G) := by
    rw [algebraMap_real_eq_smul, smul_add, smul_smul]
    have : (r : ℂ) * ((-1 / r : ℝ) : ℂ) = -1 := by push_cast; field_simp
    rw [this, neg_one_smul, sub_eq_add_neg]
  show IsUnit (algebraMap ℝ A r - G)
  rw [hx]
  refine isUnit_iff_exists.2 ⟨((r : ℂ)⁻¹) • W, ?_, ?_⟩
  · rw [smul_mul_smul_comm, mul_inv_cancel₀ hr0, one_smul, hW2]
  · rw [smul_mul_smul_comm, inv_mul_cancel₀ hr0, one_smul, hW1]

section Psi

variable {G : A} (hG : IsSelfAdjoint G) (hspec : ∀ r ∈ spectrum ℝ G, 0 ≤ r)
include hG hspec

theorem spectrum_subset_Icc : spectrum ℝ G ⊆ Icc 0 ‖G‖ := by
  intro r hr
  rcases subsingleton_or_nontrivial A with hA | hA
  · rw [spectrum.of_subsingleton] at hr; exact absurd hr (Set.notMem_empty r)
  refine ⟨hspec r hr, ?_⟩
  have := spectrum.subset_closedBall_norm (𝕜 := ℝ) G hr
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
  exact (le_abs_self r).trans this

/-- **Lemma L2A.8**: `ψ_m(G) = λ^m G^{m−k} W^m`, `λ = m/s`, `W = (1 + λG)^{−1}`. -/
theorem cfc_psiApprox_eq {s : ℝ} (hs : 0 < s) {k m : ℕ} (hkm : k ≤ m) {W : A}
    (hW1 : W * (1 + (((m : ℝ) / s : ℝ) : ℂ) • G) = 1) (hW2 : (1 + (((m : ℝ) / s : ℝ) : ℂ) • G) * W = 1) :
    cfc (psiApprox s k m) G = ((((m : ℝ) / s) ^ m : ℝ) : ℂ) • (G ^ (m - k) * W ^ m) := by
  set lam : ℝ := (m : ℝ) / s with hlam
  have hlam0 : 0 ≤ lam := by positivity
  have hsub : spectrum ℝ G ⊆ Ici 0 := fun r hr => hspec r hr
  set P : A := 1 + (lam : ℂ) • G with hP
  have hφ : cfc (fun r : ℝ => 1 + lam * r) G = P := by
    rw [cfc_add G (fun _ => (1 : ℝ)) (fun r => lam * r), cfc_const_one ℝ G, cfc_const_mul lam (fun r => r) G,
      cfc_id' ℝ G, hP, Complex.coe_smul]
  have hψ : ContinuousOn (psiApprox s k m) (spectrum ℝ G) := (continuousOn_psiApprox hs k m).mono hsub
  have hφc : ContinuousOn (fun r : ℝ => (1 + lam * r) ^ m) (spectrum ℝ G) := by fun_prop
  have h1 : cfc (fun r => psiApprox s k m r * (1 + lam * r) ^ m) G = cfc (psiApprox s k m) G * P ^ m := by
    rw [cfc_mul _ _ G hψ hφc, cfc_pow (fun r : ℝ => 1 + lam * r) m G, hφ]
  have h2 : cfc (fun r => psiApprox s k m r * (1 + lam * r) ^ m) G = cfc (fun r : ℝ => lam ^ m * r ^ (m - k)) G := by
    refine cfc_congr fun r hr => ?_
    have hr0 : (0 : ℝ) ≤ r := hspec r hr
    have hpos : (0 : ℝ) < (1 + lam * r) ^ m := by positivity
    unfold psiApprox
    rw [← hlam, div_mul_cancel₀ _ hpos.ne']
  have h3 : cfc (fun r : ℝ => lam ^ m * r ^ (m - k)) G = (((lam ^ m : ℝ)) : ℂ) • G ^ (m - k) := by
    rw [cfc_const_mul (lam ^ m) (fun r : ℝ => r ^ (m - k)) G, cfc_pow_id G (m - k), Complex.coe_smul]
  have hcomm : Commute P W := by
    show P * W = W * P
    rw [hW2, hW1]
  have hPW : P ^ m * W ^ m = 1 := by rw [← hcomm.mul_pow, hW2, one_pow]
  calc cfc (psiApprox s k m) G = cfc (psiApprox s k m) G * (P ^ m * W ^ m) := by rw [hPW, mul_one]
    _ = (cfc (psiApprox s k m) G * P ^ m) * W ^ m := by rw [mul_assoc]
    _ = _ := by rw [← h1, h2, h3, smul_mul_assoc]

/-- **Lemmas L2A.8(iii), L2A.9**: `ψ_m(G) → Ψ_s(G)` in norm (`m = i + k + 1 → ∞`). -/
theorem tendsto_cfc_psiApprox {s : ℝ} (hs : 0 < s) (k : ℕ) :
    Tendsto (fun i : ℕ => cfc (psiApprox s k (i + k + 1)) G) atTop (𝓝 (cfc (psiLim s k) G)) := by
  have hsub := spectrum_subset_Icc hG hspec
  have hU := tendstoUniformlyOn_psiApprox hs k ‖G‖
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev := Metric.tendstoUniformlyOn_iff.1 hU (ε / 2) (by positivity)
  rw [eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨N, fun i hi => ?_⟩
  have hc1 : ContinuousOn (psiApprox s k (i + k + 1)) (spectrum ℝ G) :=
    (continuousOn_psiApprox hs k _).mono fun r hr => (hsub hr).1
  have hc2 : ContinuousOn (psiLim s k) (spectrum ℝ G) := (continuousOn_psiLim hs k).mono fun r hr => (hsub hr).1
  rw [dist_eq_norm, ← cfc_sub _ _ G hc1 hc2]
  refine lt_of_le_of_lt (norm_cfc_le (by positivity) fun r hr => ?_) (by linarith : ε / 2 < ε)
  have := hN i hi r (hsub hr)
  rw [Real.dist_eq, abs_sub_comm] at this
  rw [Real.norm_eq_abs]
  exact this.le

end Psi

/-- **Lemmas L2A.8–L2A.9, packaged**: for self-adjoint `G` with `1 + λG` invertible for all `λ > 0`, and inverses `W m` of
`1 + (m/s) G`, the operators `(m/s)^m G^{m−k} W_m^m` (`m = i + k + 1`) converge in norm to a self-adjoint `Q`
(namely `Ψ_s(G)`, `Ψ_s(r) = r^{−k} e^{−s/r}`). Stated without `cfc` so it applies to concrete operator algebras. -/
theorem exists_tendsto_resolvent_approx {G : A} (hG : IsSelfAdjoint G)
    (hinv : ∀ lam : ℝ, 0 < lam → ∃ W : A, W * (1 + (lam : ℂ) • G) = 1 ∧ (1 + (lam : ℂ) • G) * W = 1)
    {s : ℝ} (hs : 0 < s) (k : ℕ) (W : ℕ → A)
    (hW : ∀ m : ℕ, W m * (1 + (((m : ℝ) / s : ℝ) : ℂ) • G) = 1 ∧ (1 + (((m : ℝ) / s : ℝ) : ℂ) • G) * W m = 1) :
    ∃ Q : A, IsSelfAdjoint Q ∧ Tendsto (fun i : ℕ => (((((i + k + 1 : ℕ) : ℝ) / s) ^ (i + k + 1) : ℝ) : ℂ) •
      (G ^ (i + 1) * W (i + k + 1) ^ (i + k + 1))) atTop (𝓝 Q) := by
  have hspec := spectrum_nonneg_of_inv hinv
  refine ⟨cfc (psiLim s k) G, IsSelfAdjoint.cfc, (tendsto_cfc_psiApprox hG hspec hs k).congr fun i => ?_⟩
  rw [cfc_psiApprox_eq hG hspec hs (by omega) (hW _).1 (hW _).2]
  congr 3
  omega

end LBMHigherDim.Spectral
