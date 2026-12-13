import SmallParameterAllDim.F.Inputs.Window
import SmallParameterAllDim.F.Assembly.CommonField
import SmallParameterAllDim.F.Param.Prop71
import SmallParameterAllDim.F.Median.Expansion
import SmallParameterAllDim.F.Assembly.Thm11Lp
import SmallParameterAllDim.G.Remainder.Energy
import SmallParameterAllDim.G.Remainder.GoodEvent
import SmallParameterAllDim.R2.Inputs.Strong
import SmallParameterAllDim.Frozen.F.Defs.BetaD
import SmallParameterAllDim.Frozen.F.Defs.IsCommonFieldFamilyS
import SmallParameterAllDim.Frozen.F.Defs.IsLowerMedianOne
import SmallParameterAllDim.Frozen.F.Defs.SegPairing
import HigherDimLQGContinuity.Final.Xi
import HigherDimLQGContinuity.Param.Prop18

/-!
# PF-T11AS: the almost-sure half of F's Theorem 1.1 (PLAN-F, packet PF-T11AS)

F = `source/first-order-every-dimension-2026-10-26.pdf`, p. 3, Theorem 1.1, (1.8) a.s. and (1.9); §8, (8.3)–(8.5).

`theorem11_as_of_inputs` has the statement of the frozen anchor `SmallParameterAllDim.theorem11_as`
(`SmallParameterAllDim/Frozen/F/Thm11AS.lean`) byte for byte after `:`, with the three inputs still open as hypotheses:
* `hlead : R2.Gen.LeadsInput 2` (R2, RB-LEAD2; consumed by DISP `F.exists_window_inputs`, used only at `d = 2`);
* `hInc : ∀ d, 2 ≤ d → F.RhoIncrementSupLpStmt d` (PF-INC, `F/Param/Prop71.lean`);
* `hSup : ∀ d, 2 ≤ d → F.PairSupMomentStmt d` (PF-SP3's sup moments, `F/Param/Prop71.lean`).
PG-L43's `RemainderLqStmt` is discharged by the landed `G.remainder_Lq` (with `G.euclid_good_event`,
`G.maxDev_moment_uniform`).

## Route (F §8, pathwise)
DISP gives a window `(0, ξ₀)`, Prop 3.7 on it and the continuous version `X`; PF-CF (point-median instance) gives the
common-field family `D γ = m(γ)⁻¹ • X(ξ(γ))`, `ξ(γ) = xiOfGamma d γ`, `m(γ) = med X(ξ(γ))(0, e₁)`. The positivity input
of PF-CF is the version clause plus positivity of a metric off the diagonal (`ContMetric.apply_pos`), with a strong
metric at every window parameter from `R2.Inputs.strongAt_window`.
* PF-71: a.s., `X_ξ(0,e₁) = 1 + ξ H + O(ξ^{1+β})` for every `β < 1/24`, through all real `ξ ↓ 0`;
* PF-81: `|m(γ) − 1| ≤ C ξ^{1+1/16}` (median of `X_ξ` = median of `ρ_E` for a strong `E`, by the version clause);
* PF-82: `ξ ≤ γ`, `|ξ/γ − 1/d| ≤ 3γ/d`.
With `Y = X_ξ(0,e₁)`, `e = Y − 1 − ξH`, `t = ξ/γ`:
`(m⁻¹ Y − 1)/γ − H/d = (t/m)(e/ξ) + (t/m − 1/d) H + (1 − m)/(mγ)`, each term `O(γ^β)` (`as_bound`, which reuses
PF-T11Lp's `coeff_bound`). The `Tendsto` clause is the `O` clause at `β = betaD d / 2`. Everything is proved on
`normLGFLaw d` and transferred to every pinned LGF by HDC `ae_of_normLGFLaw` (no measurability of the event needed).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Asymptotics
open scoped ENNReal
open HigherDimLQGMetric
open HigherDimLFPP (Rd e₁)

namespace SmallParameterAllDim.F

open HigherDimLQGContinuity

variable {d : ℕ}

/-- **The pathwise bookkeeping of F (8.3)–(8.5).** For `0 < ξ ≤ γ ≤ 1`, `m ≥ 1/2`, `|m − 1| ≤ A ξ ξ^{1/16}`,
`|ξ/γ − 1/d| ≤ 3γ/d` (`d ≥ 1`), `0 < β ≤ 1/16` and `|Y − 1 − ξH| ≤ c ξ^{1+β}` (`c ≥ 0`):
`|(m⁻¹ Y − 1)/γ − H/d| ≤ ((2A + 3)|H| + 2A + 2c) γ^β`. -/
theorem as_bound {ξ γ m A c Y H dd β : ℝ} (hξ0 : 0 < ξ) (hξγ : ξ ≤ γ) (hγ1 : γ ≤ 1) (hm2 : 1 / 2 ≤ m)
    (hA : 0 ≤ A) (hm : |m - 1| ≤ A * ξ * ξ ^ (1 / 16 : ℝ)) (hdd : 1 ≤ dd) (ht : |ξ / γ - 1 / dd| ≤ 3 * γ / dd)
    (hβ0 : 0 < β) (hβ : β ≤ 1 / 16) (hc : 0 ≤ c) (he : |Y - 1 - ξ * H| ≤ c * ξ ^ (1 + β)) :
    |(m⁻¹ * Y - 1) / γ - H / dd| ≤ ((2 * A + 3) * |H| + 2 * A + 2 * c) * γ ^ β := by
  have hγ0 : 0 < γ := hξ0.trans_le hξγ
  have hm0 : 0 < m := by linarith
  have hdd0 : 0 < dd := by linarith
  have hmi0 : 0 < m⁻¹ := inv_pos.2 hm0
  have hmi2 : m⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hm0 (by norm_num)]; linarith
  set t := ξ / γ with htdef
  have ht0 : 0 < t := div_pos hξ0 hγ0
  have ht1 : t ≤ 1 := (div_le_one hγ0).2 hξγ
  have hcb := coeff_bound (z := 0) (K := |H|) hξ0 hξγ hγ1 hm2 hA hm hdd ht (by norm_num : (0 : ℝ) < 1 / 16)
    (by norm_num) le_rfl (abs_nonneg H)
  have hγ16 : γ ^ (1 / 16 : ℝ) ≤ γ ^ β := rpow_le_rpow_of_le_one hγ0 hγ1 hβ
  have hγβ0 : 0 ≤ γ ^ β := Real.rpow_nonneg hγ0.le β
  -- the error term
  set e := Y - 1 - ξ * H with hedef
  have heξ : |e / ξ| ≤ c * γ ^ β := by
    rw [abs_div, abs_of_pos hξ0, div_le_iff₀ hξ0]
    have h1 : c * ξ ^ (1 + β) = c * ξ ^ β * ξ := by
      rw [Real.rpow_add hξ0, Real.rpow_one]; ring
    have h2 : ξ ^ β ≤ γ ^ β := Real.rpow_le_rpow hξ0.le hξγ hβ0.le
    calc |e| ≤ c * ξ ^ (1 + β) := he
      _ = c * ξ ^ β * ξ := h1
      _ ≤ c * γ ^ β * ξ := by gcongr
  have hT1 : |t * m⁻¹ * (e / ξ)| ≤ 2 * c * γ ^ β := by
    rw [abs_mul, abs_of_pos (mul_pos ht0 hmi0)]
    have htm : t * m⁻¹ ≤ 2 := by nlinarith
    have h0 : 0 ≤ |e / ξ| := abs_nonneg _
    calc t * m⁻¹ * |e / ξ| ≤ 2 * (c * γ ^ β) := mul_le_mul htm heξ h0 (by norm_num)
      _ = 2 * c * γ ^ β := by ring
  have hid : (m⁻¹ * Y - 1) / γ - H / dd =
      t * m⁻¹ * (e / ξ) + ((t * m⁻¹ - 1 / dd) * H + (1 - m) * m⁻¹ / γ) := by
    rw [htdef, hedef]
    field_simp
    ring
  rw [hid]
  have hT23 : |(t * m⁻¹ - 1 / dd) * H + (1 - m) * m⁻¹ / γ| ≤ ((2 * A + 3) * |H| + 2 * A) * γ ^ β := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have hcb' : |t * m⁻¹ - 1 / dd| * |H| + |(1 - m) * m⁻¹ / γ| ≤ ((2 * A + 3) * |H| + 2 * A) * γ ^ (1 / 16 : ℝ) := by
      rw [← htdef] at hcb
      simp only [zero_mul, mul_zero, zero_add] at hcb
      linarith
    have hpos : 0 ≤ (2 * A + 3) * |H| + 2 * A := by positivity
    exact hcb'.trans (mul_le_mul_of_nonneg_left hγ16 hpos)
  calc |t * m⁻¹ * (e / ξ) + ((t * m⁻¹ - 1 / dd) * H + (1 - m) * m⁻¹ / γ)|
      ≤ |t * m⁻¹ * (e / ξ)| + |(t * m⁻¹ - 1 / dd) * H + (1 - m) * m⁻¹ / γ| := abs_add_le _ _
    _ ≤ 2 * c * γ ^ β + ((2 * A + 3) * |H| + 2 * A) * γ ^ β := add_le_add hT1 hT23
    _ = ((2 * A + 3) * |H| + 2 * A + 2 * c) * γ ^ β := by ring

/-- `betaD d ≤ 1/24` and `0 < betaD d`. -/
theorem betaD_pos_le (d : ℕ) : 0 < SmallParameterAllDim.betaD d ∧ SmallParameterAllDim.betaD d ≤ 1 / 24 := by
  unfold SmallParameterAllDim.betaD
  split_ifs <;> norm_num

end SmallParameterAllDim.F

namespace SmallParameterAllDim

open HigherDimLQGContinuity

/-- **F Theorem 1.1, almost surely, given the open inputs** (PF-T11AS). The statement after `:` is that of the frozen
anchor `SmallParameterAllDim.theorem11_as` (`SmallParameterAllDim/Frozen/F/Thm11AS.lean`), byte for byte; the extra
inputs are R2's `LeadsInput 2` (used only at `d = 2`, through DISP), PF-INC's `F.RhoIncrementSupLpStmt` and PF-SP3's
`F.PairSupMomentStmt` (named hypotheses of `F/Param/Prop71.lean`). In fact the `O` clause holds for every
`β < 1/24` in every `d ≥ 2`. -/
theorem theorem11_as_of_inputs (hlead : R2.Gen.LeadsInput 2)
    (hInc : ∀ d : ℕ, 2 ≤ d → F.RhoIncrementSupLpStmt d) (hSup : ∀ d : ℕ, 2 ≤ d → F.PairSupMomentStmt d) :
    ∀ d : ℕ, 2 ≤ d →
    ∃ γ₁ : ℝ, 0 < γ₁ ∧ γ₁ ≤ Real.sqrt (2 * d) ∧
    ∃ D : ℝ → DistRd d → C(Rd d × Rd d, ℝ),
      IsCommonFieldFamilyS d (IsLowerMedianOne d) γ₁ D ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → DistRd d), IsNormalizedLGF h P →
        ∀ᵐ ω ∂P,
          Tendsto (fun γ : ℝ => (D γ (h ω) (0, e₁ d) - 1) / γ) (𝓝[>] 0)
            (𝓝 (segPairing (h ω) 0 (e₁ d) / d)) ∧
          ∀ β : ℝ, 0 < β → β < betaD d →
            (fun γ : ℝ => (D γ (h ω) (0, e₁ d) - 1) / γ - segPairing (h ω) 0 (e₁ d) / d)
              =O[𝓝[>] 0] fun γ : ℝ => γ ^ β := by
  intro d hd
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : (0 : ℝ) < Real.sqrt (2 * d) := Real.sqrt_pos.2 (by linarith)
  have hGood := G.euclid_good_event hd
  have hMom := G.maxDev_moment_uniform hd
  have hRem : F.RemainderLqStmt d := G.remainder_Lq hd hGood hMom
  -- DISP
  obtain ⟨ξ₀, h0, hc, hP, ⟨X, hX⟩, hint⟩ := F.exists_window_inputs hd hlead
  have hne : (0 : Rd d) ≠ e₁ d := by
    intro h
    have := HigherDimLFPP.norm_e₁ (d := d) (by omega)
    rw [← h, norm_zero] at this
    exact zero_ne_one this
  have hsq : ∀ ξ ∈ Ioo (0 : ℝ) ξ₀, Real.sqrt (2 * d) < distExp d ξ := by
    intro ξ hξ
    have hsub : ξ ∈ subcritSet d := by rw [subcritSet_eq_Ioo hd]; exact ⟨hξ.1, hξ.2.trans hc⟩
    exact hsub.2
  -- the version agrees with `ρ_E` for a strong `E` at each window parameter
  have hver : ∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∃ E : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) E ∧
      ∀ᵐ g ∂(normLGFLaw d), X ξ g = (rho E g).1 := by
    intro ξ hξ
    obtain ⟨E, hE⟩ := R2.Inputs.strongAt_window hd hc ξ ⟨hξ.1, hξ.2.le⟩
    exact ⟨E, hE, hX.2.1 ξ hξ.1 hξ.2 (hsq ξ hξ) E hE⟩
  have hpos : ∀ ξ ∈ Ioo (0 : ℝ) ξ₀, ∀ᵐ g ∂(normLGFLaw d), 0 < X ξ g (0, e₁ d) := by
    intro ξ hξ
    obtain ⟨E, -, hEq⟩ := hver ξ hξ
    filter_upwards [hEq] with g hg
    rw [hg]
    exact (rho E g).apply_pos hne
  -- PF-CF
  obtain ⟨γ₁, hγ₁, hγ₁s, D, hCF, hDf⟩ := F.exists_commonField_lowerMedianOne hd h0 hc hX hint hpos
  refine ⟨γ₁, hγ₁, hγ₁s, D, hCF, ?_⟩
  intro Ω _ P _ h hh
  -- PF-81 at `r = 1/16`
  obtain ⟨ξ₄, CM, hξ₄, hM⟩ := F.median_expansion hd hGood hMom hRem (1 / 16) (by norm_num) (by norm_num)
  set A : ℝ := |CM| with hAdef
  have hA0 : 0 ≤ A := abs_nonneg _
  set xi : ℝ → ℝ := fun γ => xiOfGamma d γ with hxidef
  set m : ℝ → ℝ := fun γ => LQGMetric.lowerMedian (normLGFLaw d) (fun g' => X (xi γ) g' (0, e₁ d)) with hmdef
  -- the deterministic eventual facts
  have hξsmall : ∀ᶠ γ in 𝓝[>] (0 : ℝ), xi γ < min ξ₀ ξ₄ :=
    (tendsto_xiOfGamma_zero hd).eventually (gt_mem_nhds (lt_min h0 hξ₄))
  set γ₂ : ℝ := min γ₁ (min (1 / 2) (min (1 / (2 * (A + 1))) (Real.sqrt (2 * d)))) with hγ₂def
  have hγ₂ : 0 < γ₂ := lt_min hγ₁ (lt_min (by norm_num) (lt_min (by positivity) hs))
  have hdet : ∀ᶠ γ in 𝓝[>] (0 : ℝ), 0 < γ ∧ γ < γ₁ ∧ γ ≤ 1 / 2 ∧ γ ≤ 1 / (2 * (A + 1)) ∧
      IsParam d γ (xi γ) ∧ |m γ - 1| ≤ A * xi γ * xi γ ^ (1 / 16 : ℝ) := by
    filter_upwards [Ioo_mem_nhdsGT hγ₂, hξsmall] with γ hγ hξs
    have hγa : γ < γ₁ := hγ.2.trans_le (min_le_left _ _)
    have hγb : γ ≤ 1 / 2 := (hγ.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
    have hγc : γ ≤ 1 / (2 * (A + 1)) :=
      (hγ.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))).le
    have hγd : γ < Real.sqrt (2 * d) :=
      hγ.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    obtain ⟨hsub, hQ⟩ := xiOfGamma_spec hd ⟨hγ.1, hγd⟩
    have hξ0 : 0 < xi γ := hsub.1
    have hPar : IsParam d γ (xi γ) := ⟨hξ0, hQ⟩
    have hξ0' : xi γ < ξ₀ := hξs.trans_le (min_le_left _ _)
    have hξ4 : xi γ ≤ ξ₄ := (hξs.trans_le (min_le_right _ _)).le
    obtain ⟨E, hE, hEq⟩ := hver (xi γ) ⟨hξ0, hξ0'⟩
    have hmed : m γ = LQGMetric.lowerMedian (normLGFLaw d) (fun g => (rho E g).1 (0, e₁ d)) := by
      refine F.lowerMedian_congr_ae ?_
      filter_upwards [hEq] with g hg
      rw [hg]
    have hmb := hM (xi γ) ⟨hξ0, hξ4⟩ E hE
    rw [← hmed] at hmb
    refine ⟨hγ.1, hγa, hγb, hγc, hPar, ?_⟩
    calc |m γ - 1| ≤ CM * xi γ ^ (1 + 1 / 16 : ℝ) := hmb
      _ ≤ A * xi γ ^ (1 + 1 / 16 : ℝ) := mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hξ0.le _)
      _ = A * xi γ * xi γ ^ (1 / 16 : ℝ) := by rw [Real.rpow_add hξ0, Real.rpow_one]; ring
  -- `ξ(γ) ↓ 0`
  have hxiT : Tendsto xi (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_xiOfGamma_zero hd, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hs] with γ hγ
    exact xiOfGamma_pos hd hγ
  -- PF-71, on `normLGFLaw d`
  have hae := F.prop71_pathwise hd (hInc d hd) (hSup d hd) hRem h0 hc hP hX
  have key : ∀ᵐ g ∂(normLGFLaw d),
      Tendsto (fun γ : ℝ => (D γ g (0, e₁ d) - 1) / γ) (𝓝[>] 0) (𝓝 (segPairing g 0 (e₁ d) / d)) ∧
      ∀ β : ℝ, 0 < β → β < betaD d →
        (fun γ : ℝ => (D γ g (0, e₁ d) - 1) / γ - segPairing g 0 (e₁ d) / d) =O[𝓝[>] 0] fun γ : ℝ => γ ^ β := by
    filter_upwards [hae] with g hg
    set H : ℝ := segPairing g 0 (e₁ d) with hHdef
    have hbig : ∀ β : ℝ, 0 < β → β < 1 / 24 →
        (fun γ : ℝ => (D γ g (0, e₁ d) - 1) / γ - H / d) =O[𝓝[>] 0] fun γ : ℝ => γ ^ β := by
      intro β hβ hβ24
      obtain ⟨c, hc0, hcb⟩ := (hg β hβ hβ24).exists_nonneg
      have hcomp := hxiT.eventually hcb.bound
      refine IsBigO.of_bound ((2 * A + 3) * |H| + 2 * A + 2 * c) ?_
      filter_upwards [hdet, hcomp] with γ hγ he
      obtain ⟨hγ0, hγa, hγb, hγc, hPar, hmA⟩ := hγ
      have hξ0 : 0 < xi γ := hPar.1
      have hξγ : xi γ ≤ γ := F.xi_le_gamma_of_isParam hd hγ0 hγb hPar
      have hγ1 : γ ≤ 1 := by linarith
      -- `m ≥ 1/2`
      have hhalf : |m γ - 1| ≤ 1 / 2 := by
        have hξr1 : xi γ ^ (1 / 16 : ℝ) ≤ 1 := Real.rpow_le_one hξ0.le (by linarith) (by norm_num)
        have hξr0 : 0 ≤ xi γ ^ (1 / 16 : ℝ) := Real.rpow_nonneg hξ0.le _
        have h1 : A * xi γ * xi γ ^ (1 / 16 : ℝ) ≤ A * γ := by
          have : xi γ * xi γ ^ (1 / 16 : ℝ) ≤ γ := by nlinarith
          nlinarith
        have h2 : A * γ ≤ 1 / 2 := by
          have hc' := hγc
          rw [le_div_iff₀ (by positivity)] at hc'
          nlinarith
        linarith
      have hm2 : 1 / 2 ≤ m γ := by linarith [(abs_le.1 hhalf).1]
      -- the family at `(0, e₁)`
      have hDv : D γ g (0, e₁ d) = (m γ)⁻¹ * X (xi γ) g (0, e₁ d) := by
        rw [hDf γ ⟨hγ0, hγa⟩ g]
        simp only [ContinuousMap.smul_apply, smul_eq_mul, hmdef, hxidef]
      have he' : |X (xi γ) g (0, e₁ d) - 1 - xi γ * H| ≤ c * xi γ ^ (1 + β) := by
        have := he
        simp only [Real.norm_eq_abs] at this
        rwa [abs_of_nonneg (Real.rpow_nonneg hξ0.le _)] at this
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hγ0.le _), hDv]
      exact F.as_bound hξ0 hξγ hγ1 hm2 hA0 hmA (by linarith : (1 : ℝ) ≤ d)
        (F.xi_div_gamma_rate_explicit hd hγ0 hγb hPar) hβ (by linarith) hc0 he'
    obtain ⟨hbd0, hbd⟩ := F.betaD_pos_le d
    refine ⟨?_, fun β hβ hβd => hbig β hβ (hβd.trans_le hbd)⟩
    -- the limit: the `O` clause at `β = betaD d / 2`
    have hβ0 : 0 < betaD d / 2 := half_pos hbd0
    have hO := hbig (betaD d / 2) hβ0 (by linarith)
    have hT0 : Tendsto (fun γ : ℝ => γ ^ (betaD d / 2)) (𝓝[>] 0) (𝓝 0) := by
      have hc0 : ContinuousAt (fun γ : ℝ => γ ^ (betaD d / 2)) 0 :=
        Real.continuousAt_rpow_const 0 _ (Or.inr hβ0.le)
      have := hc0.tendsto
      rw [Real.zero_rpow hβ0.ne'] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hlim := hO.trans_tendsto hT0
    exact (tendsto_sub_nhds_zero_iff).1 hlim
  exact ae_of_normLGFLaw hd (A := {g | _}) key hh

end SmallParameterAllDim
