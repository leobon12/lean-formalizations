import LBMHigherDim.Spectral.Estimates.Shell
import LBMHigherDim.Spectral.Estimates.Small

/-!
# Block SPEC, part 2: Lemma B.3 (blueprint L3, Appendix B, corrected; every `d ≥ 2`, every `β < Q`)

Deterministic form (`hasOriginKernelBound_of_ballBounds`): let `µ` be a measure on `ℝ^d` and
`µ̄ = |·|^{−αβ} 1_{·≠0} µ` (the body of `gmcLog α β 0`). If
* (F1) for every `ε > 0`: `µ̄(B(0,r)) ≤ C r^{a₀−ε}` for `r ∈ (0,1]`, `a₀ = d + α²/2 − αβ`;
* (F3) for every `ε > 0`: `µ(B(y,r)) ≤ C s^{√(2d)α−ε} r^{a₁−ε}` for `s ∈ (0,1]`, `r ∈ (0,s]`, `y ∈ B(0,s)`,
  `a₁ = d + α²/2 − √(2d)α`;
and `κ̄ = 2 + α²/2 − αβ > 0`, `κ_α = 2 + α²/2 − √(2d)α > 0`, then `HasOriginKernelBound µ̄ κ̄`: for every `η > 0` there are
`θ > 0`, `C` with `∫_{B(0,r)} |x−y|^{−(d−2+θ)} µ̄(dy) ≤ C r^{κ̄−η}` (`r ∈ (0,1]`, `x ∈ B(0,r)`).

Proof: two regions instead of the blueprint's four. Off `B(x,|x|/2)`, `|x−y| ≥ |y|/4`, and the integral of `|y|^{−ϑ}` over
`B(0,r)` is bounded by the layer-cake lemma with (F1). On `B(x,|x|/2)`, `|y|^{−αβ} ≤ 2^{|αβ|}|x|^{−αβ}` and the layer-cake
lemma with (F3) at the scale `s = min(1, 2|x|)` gives `|x|^{κ̄−θ−2ε}`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne

variable {d : ℕ}

namespace SpecEst

/-- Off `B(x,|x|/2)`: `|y|/4 ≤ |x−y|`. -/
theorem norm_div_four_le {x y : Euc d} (h : ‖x‖ / 2 ≤ ‖y - x‖) : ‖y‖ / 4 ≤ ‖x - y‖ := by
  have e := norm_sub_rev x y
  have f := norm_sub_norm_le y x
  have g := norm_nonneg y
  rcases le_or_gt ‖y‖ (2 * ‖x‖) with hy | hy
  · linarith
  · linarith

/-- On `B(x,|x|/2)`, `|y|^{−αβ} ≤ 2^{|αβ|}|x|^{−αβ}`. -/
theorem rpow_neg_le_of_mem_ball {x y : Euc d} (hy : y ∈ ball x (‖x‖ / 2)) (γ : ℝ) :
    ‖y‖ ^ (-γ) ≤ 2 ^ |γ| * ‖x‖ ^ (-γ) := by
  have hd : ‖y - x‖ < ‖x‖ / 2 := mem_ball_iff_norm.mp hy
  have hx : 0 < ‖x‖ := by have := norm_nonneg (y - x); linarith
  have h1 : ‖x‖ / 2 ≤ ‖y‖ := by
    have e := norm_sub_rev x y
    have f := norm_sub_norm_le x y
    linarith
  have h2 : ‖y‖ ≤ 2 * ‖x‖ := by
    have := norm_add_le (y - x) x
    rw [sub_add_cancel] at this
    linarith
  have hy0 : 0 < ‖y‖ := by linarith
  rcases le_total 0 γ with hγ | hγ
  · rw [abs_of_nonneg hγ]
    calc ‖y‖ ^ (-γ) ≤ (‖x‖ / 2) ^ (-γ) := Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
      _ = 2 ^ γ * ‖x‖ ^ (-γ) := by
          rw [Real.div_rpow hx.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
  · rw [abs_of_nonpos hγ]
    calc ‖y‖ ^ (-γ) ≤ (2 * ‖x‖) ^ (-γ) := Real.rpow_le_rpow hy0.le h2 (by linarith)
      _ = 2 ^ (-γ) * ‖x‖ ^ (-γ) := Real.mul_rpow (by norm_num) hx.le

end SpecEst

open SpecEst in
/-- **Lemma B.3** (blueprint L3, Appendix B, corrected; deterministic form, every `d ≥ 2`, every `β` with `κ̄ > 0`):
the ball bounds (F1) for `µ̄` at the origin and (F3) for `µ` give `HasOriginKernelBound µ̄ κ̄`, `κ̄ = 2 + α²/2 − αβ`. -/
theorem hasOriginKernelBound_of_ballBounds (hd : 2 ≤ d) {μ : Measure (Euc d)} {α β : ℝ} (hα : 0 < α)
    (hκ : 0 < 2 + α ^ 2 / 2 - α * β) (hκα : 0 < 2 + α ^ 2 / 2 - Real.sqrt (2 * d) * α)
    (hF1 : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ r ∈ Ioc (0 : ℝ) 1,
      μ.withDensity (({0}ᶜ : Set (Euc d)).indicator fun x => ENNReal.ofReal (‖x - 0‖ ^ (-(α * β)))) (ball 0 r) ≤
        ENNReal.ofReal (C * r ^ ((d : ℝ) + α ^ 2 / 2 - α * β - ε)))
    (hF3 : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ r ∈ Ioc (0 : ℝ) s, ∀ y ∈ ball (0 : Euc d) s,
      μ (ball y r) ≤ ENNReal.ofReal (C * s ^ (Real.sqrt (2 * d) * α - ε) *
        r ^ ((d : ℝ) + α ^ 2 / 2 - Real.sqrt (2 * d) * α - ε))) :
    HasOriginKernelBound (μ.withDensity (({0}ᶜ : Set (Euc d)).indicator
      fun x => ENNReal.ofReal (‖x - 0‖ ^ (-(α * β))))) (2 + α ^ 2 / 2 - α * β) := by
  intro η hη
  set φ : Euc d → ℝ≥0∞ := ({0}ᶜ : Set (Euc d)).indicator fun x => ENNReal.ofReal (‖x - 0‖ ^ (-(α * β))) with hφ
  have hφm : Measurable φ :=
    (ENNReal.measurable_ofReal.comp ((measurable_id.sub measurable_const).norm.pow_const _)).indicator
      (measurableSet_singleton 0).compl
  set κ : ℝ := 2 + α ^ 2 / 2 - α * β with hκdef
  set κa : ℝ := 2 + α ^ 2 / 2 - Real.sqrt (2 * d) * α with hκadef
  set b3 : ℝ := Real.sqrt (2 * d) * α with hb3
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hb30 : 0 < b3 := by positivity
  set m : ℝ := min (min η κ) (min κa b3) with hm
  have hm0 : 0 < m := lt_min (lt_min hη hκ) (lt_min hκα hb30)
  have hmη : m ≤ η := (min_le_left _ _).trans (min_le_left _ _)
  have hmκ : m ≤ κ := (min_le_left _ _).trans (min_le_right _ _)
  have hmκa : m ≤ κa := (min_le_right _ _).trans (min_le_left _ _)
  have hmb3 : m ≤ b3 := (min_le_right _ _).trans (min_le_right _ _)
  set θ : ℝ := m / 4 with hθ
  set ε : ℝ := m / 8 with hε
  have hθ0 : 0 < θ := by positivity
  have hε0 : 0 < ε := by positivity
  set ϑ : ℝ := (d : ℝ) - 2 + θ with hϑ
  have hϑ0 : 0 < ϑ := by rw [hϑ]; linarith
  set b1 : ℝ := (d : ℝ) + α ^ 2 / 2 - α * β - ε with hb1
  set b2 : ℝ := (d : ℝ) + α ^ 2 / 2 - Real.sqrt (2 * d) * α - ε with hb2
  have hb1ϑ : ϑ < b1 := by rw [hb1, hϑ]; linarith
  have hb2ϑ : ϑ < b2 := by rw [hb2, hϑ]; linarith
  obtain ⟨C1, hC1⟩ := hF1 ε hε0
  obtain ⟨C3, hC3⟩ := hF3 ε hε0
  set C1' := max C1 0
  set C3' := max C3 0
  set Kfar : ℝ := 4 ^ ϑ * (C1' * (1 + ϑ / (b1 - ϑ))) with hKfar
  set Knear : ℝ := 2 ^ |α * β| * (C3' * 2 ^ (b3 - ε) * (1 + ϑ / (b2 - ϑ)) * (1 / 2) ^ (b2 - ϑ)) with hKnear
  have hKfar0 : 0 ≤ Kfar := by
    have : 0 ≤ 1 + ϑ / (b1 - ϑ) := by have := div_pos hϑ0 (sub_pos.mpr hb1ϑ); linarith
    positivity
  have hKnear0 : 0 ≤ Knear := by
    have : 0 ≤ 1 + ϑ / (b2 - ϑ) := by have := div_pos hϑ0 (sub_pos.mpr hb2ϑ); linarith
    positivity
  refine ⟨θ, hθ0, Kfar + Knear, fun r hr x hx => ?_⟩
  have hr0 : 0 < r := hr.1
  have hr1 : r ≤ 1 := hr.2
  have hxr : ‖x‖ < r := mem_ball_zero_iff.mp hx
  set ρx : ℝ := ‖x‖ / 2 with hρx
  set g : Euc d → ℝ≥0∞ := fun y => ENNReal.ofReal ‖x - y‖ ^ (-ϑ) with hg
  have hgm : Measurable g := (ENNReal.measurable_ofReal.comp (measurable_const.sub measurable_id).norm).pow_const _
  -- the far region
  have hfar : ∫⁻ y in ball (0 : Euc d) r \ ball x ρx, g y ∂(μ.withDensity φ) ≤
      ENNReal.ofReal (Kfar * r ^ (κ - η)) := by
    have hpt : ∀ y ∈ ball (0 : Euc d) r \ ball x ρx,
        g y ≤ ENNReal.ofReal (4 ^ ϑ) * ENNReal.ofReal ‖y - 0‖ ^ (-ϑ) := by
      intro y hy
      rcases eq_or_ne y 0 with rfl | hy0
      · rw [sub_self, norm_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by linarith),
          ENNReal.mul_top (by simp; positivity)]
        exact le_top
      · have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
        have h4 : ‖y‖ / 4 ≤ ‖x - y‖ := norm_div_four_le (by
          have := hy.2; rw [mem_ball, not_lt, dist_eq_norm] at this; exact this)
        have hxy0 : 0 < ‖x - y‖ := lt_of_lt_of_le (by positivity) h4
        simp only [hg, sub_zero]
        rw [ENNReal.ofReal_rpow_of_pos hxy0,
          ENNReal.ofReal_rpow_of_pos hyn, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc ‖x - y‖ ^ (-ϑ) ≤ (‖y‖ / 4) ^ (-ϑ) := Real.rpow_le_rpow_of_nonpos (by positivity) h4 (by linarith)
          _ = 4 ^ ϑ * ‖y‖ ^ (-ϑ) := by
              rw [Real.div_rpow hyn.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 4), div_inv_eq_mul,
                mul_comm]
    have hball : ∀ s ∈ Ioc 0 r, μ.withDensity φ (ball 0 s) ≤ ENNReal.ofReal (C1' * s ^ b1) := fun s hs =>
      (hC1 s ⟨hs.1, hs.2.trans hr1⟩).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hs.1.le _)))
    have hsh := lintegral_ball_rpow_neg_le (ν := μ.withDensity φ) (z := 0) hr0 hϑ0 hb1ϑ (le_max_right _ _) hball
    calc ∫⁻ y in ball (0 : Euc d) r \ ball x ρx, g y ∂(μ.withDensity φ)
        ≤ ∫⁻ y in ball (0 : Euc d) r \ ball x ρx, ENNReal.ofReal (4 ^ ϑ) * ENNReal.ofReal ‖y - 0‖ ^ (-ϑ)
            ∂(μ.withDensity φ) :=
          setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) hpt
      _ ≤ ∫⁻ y in ball (0 : Euc d) r, ENNReal.ofReal (4 ^ ϑ) * ENNReal.ofReal ‖y - 0‖ ^ (-ϑ) ∂(μ.withDensity φ) :=
          lintegral_mono_set sdiff_subset
      _ = ENNReal.ofReal (4 ^ ϑ) * ∫⁻ y in ball (0 : Euc d) r, ENNReal.ofReal ‖y - 0‖ ^ (-ϑ) ∂(μ.withDensity φ) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (4 ^ ϑ) * ENNReal.ofReal (C1' * (1 + ϑ / (b1 - ϑ)) * r ^ (b1 - ϑ)) :=
          mul_le_mul' le_rfl hsh
      _ ≤ ENNReal.ofReal (Kfar * r ^ (κ - η)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hexp : r ^ (b1 - ϑ) ≤ r ^ (κ - η) :=
            Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (by rw [hb1, hϑ, hκdef]; linarith)
          calc 4 ^ ϑ * (C1' * (1 + ϑ / (b1 - ϑ)) * r ^ (b1 - ϑ)) = Kfar * r ^ (b1 - ϑ) := by rw [hKfar]; ring
            _ ≤ Kfar * r ^ (κ - η) := mul_le_mul_of_nonneg_left hexp hKfar0
  -- the near region
  have hnear : ∫⁻ y in ball x ρx, g y ∂(μ.withDensity φ) ≤ ENNReal.ofReal (Knear * r ^ (κ - η)) := by
    rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hx0
    · have : ball x ρx = ∅ := ball_eq_empty.mpr (by rw [hρx, ← hx0]; norm_num)
      rw [this, Measure.restrict_empty, lintegral_zero_measure]; exact bot_le
    have hρ0 : 0 < ρx := by positivity
    set s : ℝ := min 1 (2 * ‖x‖) with hs
    have hs0 : 0 < s := lt_min one_pos (by positivity)
    have hs1 : s ≤ 1 := min_le_left _ _
    have hs2 : s ≤ 2 * ‖x‖ := min_le_right _ _
    have hxs : x ∈ ball (0 : Euc d) s := mem_ball_zero_iff.mpr (lt_min (hxr.trans_le hr1) (by linarith))
    have hρs : ρx ≤ s := le_min (by linarith) (by linarith)
    have hball : ∀ s' ∈ Ioc 0 ρx, μ (ball x s') ≤ ENNReal.ofReal ((C3' * s ^ (b3 - ε)) * s' ^ b2) := fun s' hs' =>
      (hC3 s ⟨hs0, hs1⟩ s' ⟨hs'.1, hs'.2.trans hρs⟩ x hxs).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hs0.le _))
          (Real.rpow_nonneg hs'.1.le _)))
    have hsh := lintegral_ball_rpow_neg_le (ν := μ) (z := x) hρ0 hϑ0 hb2ϑ (by positivity) hball
    set Φ : ℝ := 2 ^ |α * β| * ‖x‖ ^ (-(α * β)) with hΦ
    have hpt : ∀ y ∈ ball x ρx, (φ * g) y ≤ ENNReal.ofReal Φ * ENNReal.ofReal ‖y - x‖ ^ (-ϑ) := by
      intro y hy
      have hy0 : y ≠ 0 := by
        intro h
        rw [h, mem_ball, dist_eq_norm, zero_sub, norm_neg] at hy
        linarith
      simp only [Pi.mul_apply, hφ, hg, indicator_of_mem (show y ∈ ({0}ᶜ : Set (Euc d)) from hy0), sub_zero,
        norm_sub_rev x y]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (rpow_neg_le_of_mem_ball hy (α * β))) le_rfl
    have hc2 : 0 ≤ 1 + ϑ / (b2 - ϑ) := by have := div_pos hϑ0 (sub_pos.mpr hb2ϑ); linarith
    set E : ℝ := κ - θ - 2 * ε with hE
    have hE0 : 0 < E := by rw [hE, hθ, hε]; linarith
    have hEη : κ - η ≤ E := by rw [hE, hθ, hε]; linarith
    calc ∫⁻ y in ball x ρx, g y ∂(μ.withDensity φ) = ∫⁻ y in ball x ρx, (φ * g) y ∂μ :=
          setLIntegral_withDensity_eq_setLIntegral_mul μ hφm hgm measurableSet_ball
      _ ≤ ∫⁻ y in ball x ρx, ENNReal.ofReal Φ * ENNReal.ofReal ‖y - x‖ ^ (-ϑ) ∂μ :=
          setLIntegral_mono' measurableSet_ball hpt
      _ = ENNReal.ofReal Φ * ∫⁻ y in ball x ρx, ENNReal.ofReal ‖y - x‖ ^ (-ϑ) ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal Φ * ENNReal.ofReal (C3' * s ^ (b3 - ε) * (1 + ϑ / (b2 - ϑ)) * ρx ^ (b2 - ϑ)) :=
          mul_le_mul' le_rfl hsh
      _ ≤ ENNReal.ofReal (Knear * r ^ (κ - η)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hb3ε : 0 ≤ b3 - ε := by rw [hε]; linarith
          have hsle : s ^ (b3 - ε) ≤ (2 * ‖x‖) ^ (b3 - ε) := Real.rpow_le_rpow hs0.le hs2 hb3ε
          have hexp : ‖x‖ ^ (-(α * β)) * ‖x‖ ^ (b3 - ε) * ‖x‖ ^ (b2 - ϑ) = ‖x‖ ^ E := by
            rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
            congr 1
            rw [hE, hκdef, hb3, hb2, hϑ]; ring
          calc Φ * (C3' * s ^ (b3 - ε) * (1 + ϑ / (b2 - ϑ)) * ρx ^ (b2 - ϑ))
              ≤ Φ * (C3' * (2 * ‖x‖) ^ (b3 - ε) * (1 + ϑ / (b2 - ϑ)) * ρx ^ (b2 - ϑ)) := by
                gcongr
            _ = Knear * (‖x‖ ^ (-(α * β)) * ‖x‖ ^ (b3 - ε) * ‖x‖ ^ (b2 - ϑ)) := by
                rw [Real.mul_rpow (by norm_num) hx0.le, hρx, show ‖x‖ / 2 = ‖x‖ * (1 / 2) by ring,
                  Real.mul_rpow hx0.le (by norm_num), hΦ, hKnear]
                ring
            _ = Knear * ‖x‖ ^ E := by rw [hexp]
            _ ≤ Knear * r ^ (κ - η) := mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow hx0.le hxr.le hE0.le).trans
                (Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hEη)) hKnear0
  -- combination
  have hcover : ball (0 : Euc d) r ⊆ (ball (0 : Euc d) r \ ball x ρx) ∪ ball x ρx := fun y hy => by
    by_cases h : y ∈ ball x ρx
    · exact Or.inr h
    · exact Or.inl ⟨hy, h⟩
  calc ∫⁻ y in ball (0 : Euc d) r, ENNReal.ofReal ‖x - y‖ ^ (-((d : ℝ) - 2 + θ)) ∂(μ.withDensity φ)
      ≤ ∫⁻ y in (ball (0 : Euc d) r \ ball x ρx) ∪ ball x ρx, g y ∂(μ.withDensity φ) := lintegral_mono_set hcover
    _ ≤ ∫⁻ y in ball (0 : Euc d) r \ ball x ρx, g y ∂(μ.withDensity φ) +
          ∫⁻ y in ball x ρx, g y ∂(μ.withDensity φ) := lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal (Kfar * r ^ (κ - η)) + ENNReal.ofReal (Knear * r ^ (κ - η)) := add_le_add hfar hnear
    _ = ENNReal.ofReal ((Kfar + Knear) * r ^ (κ - η)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]

end LBMHigherDim
