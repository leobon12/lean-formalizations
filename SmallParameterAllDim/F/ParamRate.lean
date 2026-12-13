import SmallParameterAllDim.Frozen.F.Defs.IsParam
import HigherDimLQGContinuity.Param.Lipschitz
import HigherDimLQGContinuity.Param.Prop18
import SmallParameterAllDim.Bridge.DistExpTwo

/-!
# F's parameter rate (8.2): `ξ/γ = 1/d + O(γ)` (packet PF-82, P-82 of `blueprint/F.md`)

F = `source/first-order-every-dimension-2026-10-26.pdf`, p. 19, (8.2): from `Q_d(ξ) = d/γ + γ/2` and the exponent
bounds (1.6), `ξ ≍ γ` and `ξ/γ = α(ξ)/(d + γ²/2) = 1/d + O(γ)`, with `α(ξ) = ξ Q_d(ξ)`.

Parameter convention: the frozen `SmallParameterAllDim.IsParam d γ ξ` (`0 < ξ ∧ distExp d ξ = d/γ + γ/2`, F (1.7)),
one equation in every dimension `d ≥ 2`. The only input is the exponent bound `|ξ Q_d(ξ) − 1| ≤ √(2d) ξ` for every
`ξ > 0` (`HigherDimLQGContinuity.phiXi_lipschitz` at `η = 0`, proved for every `d ≥ 2`; it is the bound behind
`HigherDimLQGContinuity.phiRate_holds`, which states it on `(0, 1]`). So no case split on `d` is needed; the planar
corollaries for Gwynne–Miller's `ξ_γ = LQGMetric.xiGamma γ` follow from `distExp_two_xiGamma` (PR-DX2).

Main results (all for `d ≥ 2`, every `ξ` with `IsParam d γ ξ`):
* `xi_le_two_mul_div_of_isParam`: `ξ ≤ 2γ/d` for `0 < γ ≤ 1/2` (hence `ξ ≤ γ`, `xi_le_gamma_of_isParam`);
* `xi_div_gamma_rate_explicit`: `|ξ/γ − 1/d| ≤ 3γ/d` for `0 < γ ≤ 1/2`;
* `xi_div_gamma_rate`: `∃ C > 0, ∃ γ₀ > 0, ∀ γ ∈ (0, γ₀), ∀ ξ, IsParam d γ ξ → |ξ/γ − 1/d| ≤ C γ` (F (8.2));
* `xi_comparable_of_isParam`: `γ/(2d) ≤ ξ ≤ 2γ/d` for `0 < γ ≤ 1/6` (`ξ ≍ γ`);
* `xi_lt_of_isParam`: for every `ξ₀ > 0`, all `ξ` with `IsParam d γ ξ` and `γ` small are `< ξ₀`
  (F p. 20: "their substitution at ξ(γ) holds for every sufficiently small real γ");
* function forms at `ξ(γ) = HigherDimLQGContinuity.xiOfGamma d γ`: `isParam_xiOfGamma`, `xiOfGamma_div_isBigO`,
  `tendsto_xiOfGamma_div`, `tendsto_xiOfGamma_nhdsGT`;
* planar forms at `LQGMetric.xiGamma`: `isParam_two_xiGamma`, `xiGamma_div_gamma_rate_explicit`, `xiGamma_div_gamma_rate`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace SmallParameterAllDim.F

open Filter Topology Set Asymptotics
open HigherDimLQGMetric
open SmallParameterAllDim (IsParam)

/-- `√(2d) ≤ d` for `d ≥ 2`. -/
theorem sqrt_two_mul_le_self {d : ℕ} (hd : 2 ≤ d) : Real.sqrt (2 * d) ≤ d := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rw [Real.sqrt_le_iff]
  exact ⟨by linarith, by nlinarith⟩

/-- **Exponent bound (F (1.6), two-sided with constant `√(2d)`)**: `|ξ Q_d(ξ) − 1| ≤ √(2d) ξ` for every `ξ > 0`
(`HigherDimLQGContinuity.phiXi_lipschitz` at `η = 0`). -/
theorem abs_xi_mul_distExp_sub_one_le {d : ℕ} (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) :
    |ξ * distExp d ξ - 1| ≤ Real.sqrt (2 * d) * ξ := by
  have h := HigherDimLQGContinuity.phiXi_lipschitz hd ξ 0
  rwa [HigherDimLQGContinuity.phiXi_of_pos hξ, HigherDimLQGContinuity.phiXi_zero, sub_zero,
    abs_of_pos hξ] at h

/-- The core of (8.2) in terms of `t = ξ/γ`: `|t (d + γ²/2) − 1| ≤ √(2d) γ t`. -/
theorem abs_ratio_mul_sub_one_le {d : ℕ} (hd : 2 ≤ d) {γ ξ : ℝ} (hγ : 0 < γ) (hP : IsParam d γ ξ) :
    |ξ / γ * ((d : ℝ) + γ ^ 2 / 2) - 1| ≤ Real.sqrt (2 * d) * γ * (ξ / γ) := by
  have h := abs_xi_mul_distExp_sub_one_le hd hP.1
  rw [hP.2] at h
  have e1 : ξ * ((d : ℝ) / γ + γ / 2) = ξ / γ * ((d : ℝ) + γ ^ 2 / 2) := by
    field_simp
  have e2 : Real.sqrt (2 * d) * ξ = Real.sqrt (2 * d) * γ * (ξ / γ) := by
    field_simp
  rwa [e1, e2] at h

/-- **`ξ ≤ 2γ/d`** for `0 < γ ≤ 1/2` and `IsParam d γ ξ` (F p. 19: `ξ → 0` as `γ → 0`, upper half of `ξ ≍ γ`). -/
theorem xi_le_two_mul_div_of_isParam {d : ℕ} (hd : 2 ≤ d) {γ ξ : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1 / 2)
    (hP : IsParam d γ ξ) : ξ ≤ 2 * γ / d := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h := abs_ratio_mul_sub_one_le hd hγ hP
  have hs := sqrt_two_mul_le_self hd
  set t := ξ / γ with ht
  have ht0 : 0 < t := div_pos hP.1 hγ
  have h1 := (abs_le.1 h).2
  -- `t d ≤ t (d + γ²/2) ≤ 1 + √(2d) γ t ≤ 1 + t d / 2`
  have hsγ : Real.sqrt (2 * d) * γ ≤ (d : ℝ) / 2 := by
    nlinarith [Real.sqrt_nonneg (2 * (d : ℝ))]
  have htd : t * d ≤ 2 := by nlinarith [sq_nonneg γ]
  have hξ : ξ = t * γ := by rw [ht]; field_simp
  rw [hξ, le_div_iff₀ (by linarith)]
  nlinarith

/-- **`ξ ≤ γ`** for `0 < γ ≤ 1/2` and `IsParam d γ ξ` (since `2/d ≤ 1`). -/
theorem xi_le_gamma_of_isParam {d : ℕ} (hd : 2 ≤ d) {γ ξ : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1 / 2)
    (hP : IsParam d γ ξ) : ξ ≤ γ := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  refine (xi_le_two_mul_div_of_isParam hd hγ hγ' hP).trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- **F (8.2), explicit**: `|ξ/γ − 1/d| ≤ 3γ/d` for `d ≥ 2`, `0 < γ ≤ 1/2` and `IsParam d γ ξ`. -/
theorem xi_div_gamma_rate_explicit {d : ℕ} (hd : 2 ≤ d) {γ ξ : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1 / 2)
    (hP : IsParam d γ ξ) : |ξ / γ - 1 / d| ≤ 3 * γ / d := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have h := abs_ratio_mul_sub_one_le hd hγ hP
  have hs := sqrt_two_mul_le_self hd
  have hle := xi_le_two_mul_div_of_isParam hd hγ hγ' hP
  set t := ξ / γ with ht
  have ht0 : 0 < t := div_pos hP.1 hγ
  have htd : t * d ≤ 2 := by
    have hξ : ξ = t * γ := by rw [ht]; field_simp
    rw [hξ, le_div_iff₀ hd0] at hle
    nlinarith
  -- `√(2d) γ t ≤ d γ t ≤ 2γ`
  have hA : |t * ((d : ℝ) + γ ^ 2 / 2) - 1| ≤ 2 * γ := by
    refine h.trans ?_
    have : Real.sqrt (2 * d) * γ * t ≤ d * γ * t := by
      have := mul_le_mul_of_nonneg_right hs (le_of_lt (mul_pos hγ ht0))
      nlinarith
    nlinarith
  -- `t − 1/d = (t (d + γ²/2) − 1 − t γ²/2)/d`
  have hid : t - 1 / d = (t * ((d : ℝ) + γ ^ 2 / 2) - 1 - t * γ ^ 2 / 2) / d := by
    field_simp
    ring
  rw [hid, abs_div, abs_of_pos hd0, div_le_div_iff_of_pos_right hd0]
  have hB : |t * γ ^ 2 / 2| ≤ γ := by
    rw [abs_of_nonneg (by positivity)]
    have : t ≤ 1 := by nlinarith
    nlinarith
  calc |t * ((d : ℝ) + γ ^ 2 / 2) - 1 - t * γ ^ 2 / 2|
      ≤ |t * ((d : ℝ) + γ ^ 2 / 2) - 1| + |t * γ ^ 2 / 2| := abs_sub _ _
    _ ≤ 2 * γ + γ := add_le_add hA hB
    _ = 3 * γ := by ring

/-- **F (8.2)** (P-82 `xi_div_gamma_rate`): for every `d ≥ 2` there are `C > 0` and `γ₀ > 0` such that
`|ξ/γ − 1/d| ≤ C γ` whenever `0 < γ < γ₀` and `IsParam d γ ξ`. (Explicitly `C = 3/d`, `γ₀ = 1/2`.) -/
theorem xi_div_gamma_rate {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∃ γ₀ : ℝ, 0 < γ₀ ∧
      ∀ γ ∈ Ioo (0 : ℝ) γ₀, ∀ ξ : ℝ, IsParam d γ ξ → |ξ / γ - 1 / d| ≤ C * γ := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  refine ⟨3 / d, by positivity, 1 / 2, by norm_num, fun γ hγ ξ hP => ?_⟩
  have := xi_div_gamma_rate_explicit hd hγ.1 hγ.2.le hP
  calc |ξ / γ - 1 / d| ≤ 3 * γ / d := this
    _ = 3 / d * γ := by ring

/-- **`ξ ≍ γ`** (F p. 19): `γ/(2d) ≤ ξ ≤ 2γ/d` for `d ≥ 2`, `0 < γ ≤ 1/6` and `IsParam d γ ξ`. -/
theorem xi_comparable_of_isParam {d : ℕ} (hd : 2 ≤ d) {γ ξ : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1 / 6)
    (hP : IsParam d γ ξ) : γ / (2 * d) ≤ ξ ∧ ξ ≤ 2 * γ / d := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hγ2 : γ ≤ 1 / 2 := by linarith
  refine ⟨?_, xi_le_two_mul_div_of_isParam hd hγ hγ2 hP⟩
  have h := (abs_le.1 (xi_div_gamma_rate_explicit hd hγ hγ2 hP)).1
  -- `ξ/γ ≥ 1/d − 3γ/d ≥ 1/(2d)`
  have h1 : 1 / (2 * d) ≤ ξ / γ := by
    have e : 1 / (2 * (d : ℝ)) = 1 / d - (1 / 2) / d := by field_simp; ring
    have : 3 * γ / d ≤ (1 / 2) / d := div_le_div_of_nonneg_right (by linarith) hd0.le
    linarith
  rw [le_div_iff₀ hγ] at h1
  calc γ / (2 * d) = 1 / (2 * d) * γ := by ring
    _ ≤ ξ := h1

/-- **Small `γ` gives small `ξ`** (F p. 20, "their substitution at ξ(γ) holds for every sufficiently small real γ"):
for every `ξ₀ > 0` there is `γ₀ > 0` with `ξ < ξ₀` whenever `0 < γ < γ₀` and `IsParam d γ ξ`. -/
theorem xi_lt_of_isParam {d : ℕ} (hd : 2 ≤ d) {ξ₀ : ℝ} (hξ₀ : 0 < ξ₀) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ ∈ Ioo (0 : ℝ) γ₀, ∀ ξ : ℝ, IsParam d γ ξ → ξ < ξ₀ := by
  refine ⟨min (1 / 2) ξ₀, lt_min (by norm_num) hξ₀, fun γ hγ ξ hP => ?_⟩
  exact (xi_le_gamma_of_isParam hd hγ.1 (hγ.2.le.trans (min_le_left _ _)) hP).trans_lt
    (hγ.2.trans_le (min_le_right _ _))

/-! ## Function forms at `ξ(γ) = HigherDimLQGContinuity.xiOfGamma d γ` -/

/-- `ξ(γ) = Ξ(γ)` satisfies the parameter correspondence on `0 < γ < √(2d)`
(`HigherDimLQGContinuity.xiOfGamma_spec`). -/
theorem isParam_xiOfGamma {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ : γ ∈ Ioo 0 (Real.sqrt (2 * d))) :
    IsParam d γ (HigherDimLQGContinuity.xiOfGamma d γ) := by
  obtain ⟨hS, hQ⟩ := HigherDimLQGContinuity.xiOfGamma_spec hd hγ
  exact ⟨hS.1, by rw [hQ, HigherDimLQGContinuity.gammaQ]⟩

/-- Every `ξ` with `IsParam d γ ξ` is `Ξ(γ)` (uniqueness, `HigherDimLQGContinuity.distExp_eq_gammaQ_iff`). -/
theorem eq_xiOfGamma_of_isParam {d : ℕ} (hd : 2 ≤ d) {γ ξ : ℝ} (hγ : γ ∈ Ioo 0 (Real.sqrt (2 * d)))
    (hP : IsParam d γ ξ) : ξ = HigherDimLQGContinuity.xiOfGamma d γ :=
  (HigherDimLQGContinuity.distExp_eq_gammaQ_iff hd hγ hP.1).1
    (by rw [hP.2, HigherDimLQGContinuity.gammaQ])

/-- `0 < γ ≤ 1/2` lies in `(0, √(2d))` for `d ≥ 2`. -/
theorem mem_Ioo_sqrt_of_le_half {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1 / 2) :
    γ ∈ Ioo 0 (Real.sqrt (2 * d)) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨hγ, hγ'.trans_lt ?_⟩
  rw [Real.lt_sqrt (by norm_num)]
  nlinarith

/-- **(8.2) as a big-O statement**: `Ξ(γ)/γ − 1/d = O(γ)` as `γ ↓ 0`. -/
theorem xiOfGamma_div_isBigO {d : ℕ} (hd : 2 ≤ d) :
    (fun γ : ℝ => HigherDimLQGContinuity.xiOfGamma d γ / γ - 1 / d) =O[𝓝[>] (0 : ℝ)] fun γ => γ := by
  refine IsBigO.of_bound (3 / d) ?_
  have hev : ∀ᶠ γ : ℝ in 𝓝[>] (0 : ℝ), γ ∈ Ioo (0 : ℝ) (1 / 2) := Ioo_mem_nhdsGT (by norm_num)
  filter_upwards [hev] with γ hγ
  have hP := isParam_xiOfGamma hd (mem_Ioo_sqrt_of_le_half hd hγ.1 hγ.2.le)
  have := xi_div_gamma_rate_explicit hd hγ.1 hγ.2.le hP
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hγ.1]
  calc _ ≤ 3 * γ / d := this
    _ = 3 / d * γ := by ring

/-- `Ξ(γ)/γ → 1/d` as `γ ↓ 0`. -/
theorem tendsto_xiOfGamma_div {d : ℕ} (hd : 2 ≤ d) :
    Tendsto (fun γ : ℝ => HigherDimLQGContinuity.xiOfGamma d γ / γ) (𝓝[>] (0 : ℝ)) (𝓝 (1 / d)) := by
  have h0 : Tendsto (fun γ : ℝ => γ) (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have := (xiOfGamma_div_isBigO hd).trans_tendsto h0
  have := this.add_const (1 / (d : ℝ))
  simpa using this

/-- `Ξ(γ) → 0⁺` as `γ ↓ 0`. -/
theorem tendsto_xiOfGamma_nhdsGT {d : ℕ} (hd : 2 ≤ d) :
    Tendsto (HigherDimLQGContinuity.xiOfGamma d) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
  have hev : ∀ᶠ γ : ℝ in 𝓝[>] (0 : ℝ), γ ∈ Ioo (0 : ℝ) (1 / 2) := Ioo_mem_nhdsGT (by norm_num)
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) ?_ ?_
    · filter_upwards [hev] with γ hγ
      exact (isParam_xiOfGamma hd (mem_Ioo_sqrt_of_le_half hd hγ.1 hγ.2.le)).1.le
    · filter_upwards [hev] with γ hγ
      exact xi_le_gamma_of_isParam hd hγ.1 hγ.2.le
        (isParam_xiOfGamma hd (mem_Ioo_sqrt_of_le_half hd hγ.1 hγ.2.le))
  · filter_upwards [hev] with γ hγ
    exact (isParam_xiOfGamma hd (mem_Ioo_sqrt_of_le_half hd hγ.1 hγ.2.le)).1

/-! ## Planar forms at Gwynne–Miller's `ξ_γ = LQGMetric.xiGamma γ` -/

/-- `IsParam 2 γ ξ_γ` on `0 < γ < 2` (`distExp_two_xiGamma`, PR-DX2). -/
theorem isParam_two_xiGamma {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) : IsParam 2 γ (LQGMetric.xiGamma γ) := by
  refine ⟨LQGMetric.DG.xiGamma_pos hγ, ?_⟩
  rw [distExp_two_xiGamma γ hγ hγ2]
  norm_num

/-- **F (8.2) at `d = 2`, explicit**: `|ξ_γ/γ − 1/2| ≤ 3γ/2` for `0 < γ ≤ 1/2`. -/
theorem xiGamma_div_gamma_rate_explicit {γ : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1 / 2) :
    |LQGMetric.xiGamma γ / γ - 1 / 2| ≤ 3 * γ / 2 := by
  have := xi_div_gamma_rate_explicit le_rfl hγ hγ' (isParam_two_xiGamma hγ (by linarith))
  simpa using this

/-- **F (8.2) at `d = 2`**: `ξ_γ/γ − 1/2 = O(γ)` as `γ ↓ 0`. -/
theorem xiGamma_div_gamma_rate :
    (fun γ : ℝ => LQGMetric.xiGamma γ / γ - 1 / 2) =O[𝓝[>] (0 : ℝ)] fun γ => γ := by
  refine IsBigO.of_bound (3 / 2) ?_
  have hev : ∀ᶠ γ : ℝ in 𝓝[>] (0 : ℝ), γ ∈ Ioo (0 : ℝ) (1 / 2) := Ioo_mem_nhdsGT (by norm_num)
  filter_upwards [hev] with γ hγ
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hγ.1]
  calc _ ≤ 3 * γ / 2 := xiGamma_div_gamma_rate_explicit hγ.1 hγ.2.le
    _ = 3 / 2 * γ := by ring

end SmallParameterAllDim.F

/-! ## Axiom check -/
#print axioms SmallParameterAllDim.F.xi_div_gamma_rate
#print axioms SmallParameterAllDim.F.xi_div_gamma_rate_explicit
#print axioms SmallParameterAllDim.F.xi_comparable_of_isParam
#print axioms SmallParameterAllDim.F.xi_lt_of_isParam
#print axioms SmallParameterAllDim.F.xiOfGamma_div_isBigO
#print axioms SmallParameterAllDim.F.tendsto_xiOfGamma_nhdsGT
#print axioms SmallParameterAllDim.F.xiGamma_div_gamma_rate
