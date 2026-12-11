import LBMHigherDim.PCAF.Unconditional

/-!
# Right-endpoint dyadic Riemann sums against a measure on `ℝ` (blueprint L2, Lemma L2.12, Step 1)

`dyUp m t = ⌈2^m t⌉₊ / 2^m` rounds `t > 0` up to the dyadic grid of mesh `2^{-m}`. For a measure `μ` on `ℝ` without mass on
`(-∞, 0]`, `∫ h(dyUp m t) dμ(t) = ∑_k h((k+1)/2^m) μ((k/2^m, (k+1)/2^m])` (`lintegral_comp_dyUp`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace LBMHigherDim.PCAF

/-- The grid point `k / 2^m`. -/
noncomputable def dyPt (m k : ℕ) : ℝ := (k : ℝ) / 2 ^ m

/-- Right dyadic rounding `⌈2^m t⌉₊ / 2^m` (`= 0` for `t ≤ 0`). -/
noncomputable def dyUp (m : ℕ) (t : ℝ) : ℝ := (⌈(2 : ℝ) ^ m * t⌉₊ : ℝ) / 2 ^ m

theorem dyPt_nonneg (m k : ℕ) : 0 ≤ dyPt m k := by unfold dyPt; positivity

theorem dyUp_nonneg (m : ℕ) (t : ℝ) : 0 ≤ dyUp m t := by unfold dyUp; positivity

theorem monotone_dyPt (m : ℕ) : Monotone (dyPt m) := fun a b hab => by
  unfold dyPt; gcongr

theorem le_dyUp (m : ℕ) (t : ℝ) : t ≤ dyUp m t := by
  unfold dyUp
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  rw [le_div_iff₀ h2, mul_comm]
  exact Nat.le_ceil _

theorem dyUp_lt (m : ℕ) {t : ℝ} (ht : 0 ≤ t) : dyUp m t < t + 1 / 2 ^ m := by
  unfold dyUp
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  rw [div_lt_iff₀ h2, add_mul, one_div, inv_mul_cancel₀ h2.ne', mul_comm t]
  exact Nat.ceil_lt_add_one (by positivity)

theorem tendsto_dyUp {t : ℝ} (ht : 0 ≤ t) : Tendsto (fun m => dyUp m t) atTop (𝓝 t) := by
  have hlim : Tendsto (fun m : ℕ => t + 1 / (2 : ℝ) ^ m) atTop (𝓝 t) := by
    have : Tendsto (fun m : ℕ => 1 / (2 : ℝ) ^ m) atTop (𝓝 0) := by
      simp_rw [one_div, ← inv_pow]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using tendsto_const_nhds.add this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun m => le_dyUp m t)
    (fun m => (dyUp_lt m ht).le)

theorem dyUp_eq_of_mem {m k : ℕ} {t : ℝ} (ht : t ∈ Ioc (dyPt m k) (dyPt m (k + 1))) : dyUp m t = dyPt m (k + 1) := by
  unfold dyUp dyPt at *
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  congr 1
  have hc : ⌈(2 : ℝ) ^ m * t⌉₊ = k + 1 := by
    rw [Nat.ceil_eq_iff (Nat.succ_ne_zero k)]
    obtain ⟨h1, h3⟩ := ht
    rw [div_lt_iff₀ h2] at h1
    rw [le_div_iff₀ h2] at h3
    refine ⟨?_, ?_⟩
    · have hk : (k + 1 - 1 : ℕ) = k := by omega
      rw [hk]; linarith
    · push_cast at h3 ⊢; linarith
  rw [hc]

theorem iUnion_dyI (m : ℕ) : ⋃ k : ℕ, Ioc (dyPt m k) (dyPt m (k + 1)) = Ioi 0 := by
  ext t
  simp only [mem_iUnion, mem_Ioc, mem_Ioi]
  constructor
  · rintro ⟨k, hk, -⟩; exact (dyPt_nonneg m k).trans_lt hk
  · intro ht
    have h2 : (0 : ℝ) < 2 ^ m := by positivity
    have hpos : 0 < ⌈(2 : ℝ) ^ m * t⌉₊ := Nat.ceil_pos.mpr (by positivity)
    refine ⟨⌈(2 : ℝ) ^ m * t⌉₊ - 1, ?_, ?_⟩
    · unfold dyPt
      rw [div_lt_iff₀ h2, mul_comm t]
      have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 ^ m * t by positivity)
      rw [Nat.cast_sub (by omega)]
      push_cast; linarith
    · unfold dyPt
      rw [le_div_iff₀ h2, mul_comm t, Nat.sub_add_cancel (by omega)]
      exact Nat.le_ceil _

theorem pairwise_disjoint_dyI (m : ℕ) :
    Pairwise (Function.onFun Disjoint fun k : ℕ => Ioc (dyPt m k) (dyPt m (k + 1))) :=
  (monotone_dyPt m).pairwise_disjoint_on_Ioc_succ

/-- **Right-endpoint dyadic Riemann sums.** -/
theorem lintegral_comp_dyUp (μ : Measure ℝ) (hμ : μ (Iic 0) = 0) (m : ℕ) (h : ℝ → ℝ≥0∞) :
    ∫⁻ t, h (dyUp m t) ∂μ = ∑' k : ℕ, h (dyPt m (k + 1)) * μ (Ioc (dyPt m k) (dyPt m (k + 1))) := by
  rw [← lintegral_add_compl _ measurableSet_Ioi, compl_Ioi, setLIntegral_measure_zero _ _ hμ, add_zero,
    ← iUnion_dyI m, lintegral_iUnion (fun k => measurableSet_Ioc) (pairwise_disjoint_dyI m)]
  refine tsum_congr fun k => ?_
  rw [← setLIntegral_const]
  exact setLIntegral_congr_fun measurableSet_Ioc fun t ht => by rw [dyUp_eq_of_mem ht]

end LBMHigherDim.PCAF
