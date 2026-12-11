import PositiveQMetric.S18.C7Rev2

/-!
# O9-Nu: O15-Ex's chain bound at the mesoscopic depth `c7Nν ε ν` (QAUDIT-9 §K″2 item 5a)

`T18F4O9NuC7` asks for O15-Ex's corrected chain bound (`o15ex_chainBound`) at §L2's depth
`c7Nν ε ν = ⌈ν log₆₄ ε⁻¹⌉₊`, which grows as `ε → 0`, with `εc₀` and `AHc` chosen before the depth.

O15-Ex's proof chooses its per-centre constant `Cc` (so its `ε₀`) after the depth `N`, in two
places: the chain data's initial constant `Cinit` is taken at the margin `ρm = 8(√d+1)/64^N`, and
the trivial large-`ε` case uses `e^{B₀(N+4)}`. Neither has to be made uniform: **the chain failure
event shrinks as the depth grows**, so the bound at the one fixed depth `d + 1` covers every larger
depth.

* `o9nu_sum_top_mono`: a sum `∑_{k < (j₀ − j)₊} Φ((j₀ − j)₊ − 1 − k, j₀ − k)` (terms indexed by
  the absolute level `j₀ − k`, exponent `= (j₀ − k) − 1 − j`) only gains terms as `j₀` grows.
* `o9nu_chainEnv_mono_top`: `t18ChainEnv`'s envelope at top `j₀` gives it at every lower top
  `j₀' ≤ j₀` — each shell's term depends on its own level and on `j`, not on `j₀`.
* `o9nu_exChainD_anti`: `t18ExChainD … N ε R ⊆ t18ExChainD … N₁ ε R` for `N₁ ≤ N` (the grid
  `t18ChainGridD` does not depend on the depth).
* `o9nu_depth_ge`: `d + 1 ≤ c7Nν ε ν` for `0 < ε < e^{-((d+1)/ν) log 64}`.
* **`o9nu_holds : T18F4O9NuC7 p`**, from `o15ex_chainBound` at the depth `d + 1`.
-/

set_option autoImplicit false
noncomputable section

namespace PositiveQMetric

open Set MeasureTheory
open scoped _root_.ENNReal
open Assembly Interfaces HigherDimLQGMetric

/-- **A top-indexed sum only gains terms as the top rises.** For terms `Φ e t` indexed by the
exponent `e` and the absolute level `t`, the sum `∑_{k < (j₀ − j)₊} Φ((j₀ − j)₊ − 1 − k, j₀ − k)`
is monotone in `j₀`: for `j₀' ≤ j₀` its terms at `j₀'` are the last `(j₀' − j)₊` terms at `j₀`. -/
theorem o9nu_sum_top_mono (Φ : ℕ → ℤ → ℝ≥0∞) {j j₀ j₀' : ℤ} (hj : j₀' ≤ j₀) :
    ∑ k ∈ Finset.range (j₀' - j).toNat, Φ ((j₀' - j).toNat - 1 - k) (j₀' - k) ≤
      ∑ k ∈ Finset.range (j₀ - j).toNat, Φ ((j₀ - j).toNat - 1 - k) (j₀ - k) := by
  rcases le_or_gt j₀' j with h | h
  · have h0 : (j₀' - j).toNat = 0 := by omega
    rw [h0, Finset.range_zero, Finset.sum_empty]
    exact bot_le
  · set n' : ℕ := (j₀' - j).toNat with hn'
    set m : ℕ := (j₀ - j₀').toNat with hm
    have hn : (j₀ - j).toNat = m + n' := by omega
    rw [hn, Finset.sum_range_add]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun k hk => ?_)) le_add_self
    have hk' : k < n' := Finset.mem_range.mp hk
    have he : m + n' - 1 - (m + k) = n' - 1 - k := by omega
    have ht : j₀ - ((m + k : ℕ) : ℤ) = j₀' - (k : ℤ) := by push_cast; omega
    rw [he, ht]

/-- **The chain envelope survives lowering the chain top.** Each shell of `t18ChainEnv` (at level
`t = j₀ − k`, inner radius `4·64^{t−1}`, outer `4·64^t`) carries the weight `q^{t−1−j}` and the unit
`s_{64^{t−1}}(x')`, which do not depend on `j₀`; a lower top `j₀' ≤ j₀` keeps only the shells below
it, so its discounted sum is a sub-sum. (For `j₀' ≤ j` the sum is empty.) -/
theorem o9nu_chainEnv_mono_top {p : Parameters} (D : Rule p) (c : ℝ → ℝ) (εc AH R : ℝ)
    (h : Distribution p.d) (x' : Space p.d) {j₀ j₀' : ℤ} (j : ℤ) (hj : j₀' ≤ j₀)
    (H : t18ChainEnv p D c εc AH R h x' j₀ j) : t18ChainEnv p D c εc AH R h x' j₀' j := by
  unfold t18ChainEnv at H ⊢
  refine le_trans ?_ H
  exact o9nu_sum_top_mono (fun e t =>
    ENNReal.ofReal ((εc / (1 + εc)) ^ e * i11RawUnit p c ((64 : ℝ) ^ (t - 1)) x' h) *
      S15.localCoreExcess
        (S15.localRho (D h).toExtMetric
          (S15.annulusBox x' (4 * (64 : ℝ) ^ (t - 1)) (4 * (64 : ℝ) ^ t)))
        (S15.annulusBox x' (4 * (64 : ℝ) ^ (t - 1)) (4 * (64 : ℝ) ^ t) ∩ cappedConstraint 0 R)
        (HigherDimLFPP.DGZ.cbox x' (4 * (64 : ℝ) ^ (t - 1)))
        (HigherDimLFPP.DGZ.obox x' (4 * (64 : ℝ) ^ t)) εc
        (i11RawUnit p c ((64 : ℝ) ^ (t - 1)) x' h)) hj

/-- The window level `t18MesoLevel R N = ⌊log₆₄ R⌋ − N` is antitone in the depth. -/
theorem o9nu_mesoLevel_anti (R : ℝ) {N₁ N : ℕ} (hN : N₁ ≤ N) :
    t18MesoLevel R N ≤ t18MesoLevel R N₁ := by
  unfold t18MesoLevel
  have : (N₁ : ℤ) ≤ N := by exact_mod_cast hN
  omega

/-- **The chain failure event is antitone in the depth**: for `N₁ ≤ N`, a sample where some grid
centre fails the envelope on more than a sixteenth of the window at depth `N` fails it at depth `N₁`
too (same grid `t18ChainGridD`, same window `scaleWin ε R`, fewer good levels). -/
theorem o9nu_exChainD_anti {p : Parameters} (D : Rule p) (c : ℝ → ℝ) (εc AH : ℝ) {N₁ N : ℕ}
    (hN : N₁ ≤ N) {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) :
    t18ExChainD p D c εc AH N ε R ⊆ t18ExChainD p D c εc AH N₁ ε R := by
  intro h hh hgood
  apply hh
  intro x' hx'
  refine le_trans (Nat.mul_le_mul_left 16 (Set.ncard_le_ncard ?_
    ((s4c_scaleWin_finite hε hR).subset fun j hj => hj.1))) (hgood x' hx')
  intro j ⟨hj, hbad⟩
  exact ⟨hj, fun H => hbad (o9nu_chainEnv_mono_top D c εc AH R h x' j
    (o9nu_mesoLevel_anti R hN) H)⟩

/-- **The mesoscopic depth eventually exceeds any fixed depth**: `d + 1 ≤ c7Nν ε ν` once
`0 < ε < e^{-((d+1)/ν) log 64}` (that is, `ε < 64^{-(d+1)/ν}`). -/
theorem o9nu_depth_ge {ν : ℝ} (hν : 0 < ν) (M : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hεM : ε < Real.exp (-((M : ℝ) / ν) * Real.log 64)) : M ≤ c7Nν ε ν := by
  have hlog64 : 0 < Real.log 64 := Real.log_pos (by norm_num)
  have hlogε : Real.log ε < -((M : ℝ) / ν) * Real.log 64 := by
    rw [← Real.log_exp (-((M : ℝ) / ν) * Real.log 64)]
    exact Real.log_lt_log hε hεM
  have hL : (M : ℝ) / ν ≤ Real.logb 64 ε⁻¹ := by
    rw [Real.logb, Real.log_inv, le_div_iff₀ hlog64]
    linarith
  have hνL : (M : ℝ) ≤ ν * Real.logb 64 ε⁻¹ := by
    have := mul_le_mul_of_nonneg_left hL hν.le
    rwa [mul_div_cancel₀ _ hν.ne'] at this
  unfold c7Nν
  exact_mod_cast hνL.trans (Nat.le_ceil _)

/-- **O9-ν (`T18F4O9NuC7`) PROVED.** O15-Ex's corrected chain bound at §L2's mesoscopic depth
`c7Nν ε ν`, with `εc₀` and `AHc` from `o15ex_chainBound` (chosen before the depth), and `ε₀` the
minimum of O15-Ex's `ε₀` at the fixed depth `d + 1` and `64^{-(d+1)/ν}`: below the latter the depth
is `≥ d + 1`, and the failure event at a larger depth is contained in the one at depth `d + 1`
(`o9nu_exChainD_anti`). The hypothesis `ν < 1` is not used. -/
theorem o9nu_holds (p : Parameters) : T18F4O9NuC7 p := by
  intro hQ D hD hDpre cD hcD ν hν _hν1
  obtain ⟨εc₀, hεc₀, H⟩ := o15ex_chainBound p hQ hD hDpre hcD
  refine ⟨εc₀, hεc₀, fun εc hεc hεc₀' => ?_⟩
  obtain ⟨AHc, hAHc, H⟩ := H εc hεc hεc₀'
  refine ⟨AHc, hAHc, fun pUp hpUp => ?_⟩
  obtain ⟨ε₀, hε₀, H⟩ := H (p.d + 1) le_rfl pUp hpUp
  set ε₁ : ℝ := Real.exp (-(((p.d + 1 : ℕ) : ℝ) / ν) * Real.log 64) with hε₁
  refine ⟨min ε₀ ε₁, lt_min hε₀ (Real.exp_pos _), fun ε hε R hR => ?_⟩
  have hN : p.d + 1 ≤ c7Nν ε ν :=
    o9nu_depth_ge hν (p.d + 1) hε.1 (lt_of_lt_of_le hε.2 (min_le_right _ _))
  exact le_trans (measureReal_mono (o9nu_exChainD_anti D cD εc AHc hN hε.1 hR))
    (H ε ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩ R hR)

end PositiveQMetric
