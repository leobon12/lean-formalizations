import Mathlib

/-!
# The scalar approximation (blueprint L2A, Lemma L2A.9)

`ψ_m(r) = λ_m^m r^{m−k} (1 + λ_m r)^{−m}` with `λ_m = m/s` converges to `Ψ(r) = r^{−k} e^{−s/r}` (`Ψ(0) = 0`) uniformly on
`[0, M]`. Route: for `r > 0`, `ψ_m(r) = r^{−k} (1 + s/(mr))^{−m}` decreases in `m` (`(1 + a/m)^m` increases, Bernoulli) to
`Ψ(r)`, and `ψ_m(0) = 0 = Ψ(0)` for `m > k`; Dini's theorem (`Antitone.tendstoUniformlyOn_of_forall_tendsto`) on the compact
`[0, M]` replaces the blueprint's two-region estimate.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology
open scoped ENNReal NNReal

namespace LBMHigherDim.Spectral

/-- `ψ_m(r) = (m/s)^m r^{m−k} / (1 + (m/s) r)^m`. -/
noncomputable def psiApprox (s : ℝ) (k m : ℕ) (r : ℝ) : ℝ := (m / s) ^ m * r ^ (m - k) / (1 + (m / s) * r) ^ m

/-- `Ψ(r) = r^{−k} e^{−s/r}` for `r > 0`, `0` for `r ≤ 0`. -/
noncomputable def psiLim (s : ℝ) (k : ℕ) (r : ℝ) : ℝ := if 0 < r then (r ^ k)⁻¹ * Real.exp (-(s / r)) else 0

/-- `(1 + a/m)^m ≤ (1 + a/(m+1))^{m+1}` for `a ≥ 0`, `m ≥ 1` (Bernoulli). -/
theorem one_add_div_pow_le_succ {a : ℝ} (ha : 0 ≤ a) {m : ℕ} (hm : 1 ≤ m) :
    (1 + a / m) ^ m ≤ (1 + a / (m + 1)) ^ (m + 1) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set p : ℝ := (m + 1) / m with hp
  have hp1 : 1 ≤ p := by rw [hp, le_div_iff₀ hm0]; linarith
  have hy : -1 ≤ a / (m + 1) := le_trans (by norm_num) (by positivity : (0 : ℝ) ≤ a / (m + 1))
  have hB := one_add_mul_self_le_rpow_one_add hy hp1
  have e1 : 1 + p * (a / (m + 1)) = 1 + a / m := by
    rw [hp]; field_simp
  rw [e1] at hB
  have h0 : 0 ≤ 1 + a / m := by positivity
  calc (1 + a / m) ^ m ≤ ((1 + a / (m + 1)) ^ p) ^ m := pow_le_pow_left₀ h0 hB m
    _ = (1 + a / (m + 1)) ^ (m + 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), hp, div_mul_cancel₀ _ hm0.ne']
        norm_cast

/-- For `r > 0` and `m ≥ k`: `ψ_m(r) = r^{−k} ((1 + (s/r)/m)^m)^{−1}`. -/
theorem psiApprox_eq {s : ℝ} (hs : 0 < s) {k m : ℕ} (hkm : k ≤ m) (hm : 0 < m) {r : ℝ} (hr : 0 < r) :
    psiApprox s k m r = (r ^ k)⁻¹ * ((1 + s / r / m) ^ m)⁻¹ := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  unfold psiApprox
  have e : (1 + (m : ℝ) / s * r) = (m / s * r) * (1 + s / r / m) := by
    field_simp; ring
  have e2 : r ^ m = r ^ (m - k) * r ^ k := by rw [← pow_add, Nat.sub_add_cancel hkm]
  rw [e, mul_pow, mul_pow, e2]
  have h1 : (0 : ℝ) < 1 + s / r / m := by positivity
  field_simp

theorem psiApprox_zero (s : ℝ) {k m : ℕ} (hkm : k < m) : psiApprox s k m 0 = 0 := by
  unfold psiApprox
  rw [zero_pow (by omega)]
  simp

theorem continuousOn_psiApprox {s : ℝ} (hs : 0 < s) (k m : ℕ) : ContinuousOn (psiApprox s k m) (Ici 0) := by
  unfold psiApprox
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr => ?_
  have : (0 : ℝ) ≤ r := hr
  positivity

theorem continuousOn_psiLim {s : ℝ} (hs : 0 < s) (k : ℕ) : ContinuousOn (psiLim s k) (Ici 0) := by
  intro r hr
  rcases (show (0 : ℝ) ≤ r from hr).eq_or_lt with h0 | hpos
  · subst h0
    rw [← continuousWithinAt_Ioi_iff_Ici]
    have h1 : Tendsto (fun r : ℝ => s / r) (𝓝[>] 0) atTop := by
      simpa [div_eq_mul_inv] using (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop hs
    have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp h1
    have h3 : Tendsto (fun r : ℝ => (s ^ k)⁻¹ * ((s / r) ^ k * Real.exp (-(s / r)))) (𝓝[>] 0) (𝓝 0) := by
      simpa using h2.const_mul (s ^ k)⁻¹
    unfold ContinuousWithinAt
    have hl : psiLim s k 0 = 0 := by simp [psiLim]
    rw [hl]
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    simp only [psiLim, if_pos hr, Function.comp_apply]
    rw [div_pow]
    field_simp
  · have hc : ContinuousAt (fun r : ℝ => (r ^ k)⁻¹ * Real.exp (-(s / r))) r := by
      have : r ≠ 0 := hpos.ne'
      fun_prop (disch := positivity)
    refine (hc.congr ?_).continuousWithinAt
    filter_upwards [Ioi_mem_nhds hpos] with u (hu : 0 < u)
    simp [psiLim, if_pos hu]

/-- **Lemma L2A.9**: `ψ_m → Ψ` uniformly on `[0, M]`. -/
theorem tendstoUniformlyOn_psiApprox {s : ℝ} (hs : 0 < s) (k : ℕ) (M : ℝ) :
    TendstoUniformlyOn (fun i : ℕ => psiApprox s k (i + k + 1)) (psiLim s k) atTop (Icc 0 M) := by
  refine Antitone.tendstoUniformlyOn_of_forall_tendsto isCompact_Icc
    (fun i => (continuousOn_psiApprox hs k _).mono Icc_subset_Ici_self)
    (fun r hr => ?_) ((continuousOn_psiLim hs k).mono Icc_subset_Ici_self) (fun r hr => ?_)
  · rcases hr.1.eq_or_lt with h0 | hpos
    · subst h0
      intro i j _
      show psiApprox s k (j + k + 1) 0 ≤ psiApprox s k (i + k + 1) 0
      rw [psiApprox_zero s (by omega), psiApprox_zero s (by omega)]
    · refine antitone_nat_of_succ_le fun i => ?_
      rw [psiApprox_eq hs (by omega) (by omega) hpos, psiApprox_eq hs (by omega) (by omega) hpos]
      have key := one_add_div_pow_le_succ (le_of_lt (div_pos hs hpos)) (m := i + k + 1) (by omega)
      have e1 : i + 1 + k + 1 = (i + k + 1) + 1 := by ring
      rw [e1]
      refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) (by positivity)
      push_cast at key ⊢
      exact key
  · rcases hr.1.eq_or_lt with h0 | hpos
    · subst h0
      have : psiLim s k 0 = 0 := by simp [psiLim]
      rw [this]
      exact tendsto_const_nhds.congr fun i => (psiApprox_zero s (by omega)).symm
    · have h2 := (Real.tendsto_one_add_div_pow_exp (s / r)).comp (tendsto_add_atTop_nat (k + 1))
      have h3 : Tendsto (fun i : ℕ => (r ^ k)⁻¹ * ((1 + s / r / ((i + k + 1 : ℕ) : ℝ)) ^ (i + k + 1))⁻¹) atTop
          (𝓝 ((r ^ k)⁻¹ * (Real.exp (s / r))⁻¹)) := by
        refine (Tendsto.inv₀ ?_ (Real.exp_pos _).ne').const_mul _
        refine h2.congr fun i => ?_
        simp only [Function.comp_apply]
        rw [← Nat.add_assoc]
      have hl : psiLim s k r = (r ^ k)⁻¹ * (Real.exp (s / r))⁻¹ := by
        simp [psiLim, if_pos hpos, Real.exp_neg]
      rw [hl]
      refine h3.congr fun i => (psiApprox_eq hs (by omega) (by omega) hpos).symm

end LBMHigherDim.Spectral
