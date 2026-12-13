import CriticalCase.MK.Crit.Prop92
import MinkowskiContent.Prop92.BToll

/-!
# P92C: (9.8) and B-TOLL at δ = 0 (MK §9.3–9.4, §13)

Packet P92C of `planning/PACKETS-MK.md` (blueprint `MK-B.md` §3.10), second file.

* **(9.8), abstract** `P92.lip_abstract_frac` (node `MK:eq9.8`): if `|χ₁ − χ₂| ≤ K ϑ S'` for `ϑ ≤ 1`, `S'` has only a
  *fractional* moment `E S'^{q_f} ≤ K_X E min(ε^{−q_f Δ}, ε^{−q_f r₀})` (`q_f < 1`, TT-2) and `Y = |χ₁| + |χ₂|` has the
  Proposition 9.2 moments of orders `r` and `P`, then `E|χ₁ − χ₂|^r ≤ C E ϑ^θ ε^{−Δ} min(ε^{κ'}, ε^{−κ'})`: the paper's
  interpolation (9.6) `E min(Y, KϑS')^r ≤ (Kϑ)^θ (E S'^{q_f})^{θ/q_f} (E Y^P)^{(r−θ)/P}` with a small Hölder exponent
  `θ` (node `MK:eq9.8#exponent-choice`, `P92.exists_lip_exponents`).
* **(9.8) for `D_{X+g}`** `P92.lip_crit`, from the Weyl bound `Prop92.ae_abs_chiBar_sub_le` (§9.4, node
  `MK:s9.4-weyl-uniform`) and TT-2 at exponent `q_f`.
* **B-TOLL** `bTollStatement_crit_of`: the conditional headline (plan rule D-6), with TT-2's and L81's headline
  statements as hypotheses `hTT2`, `hL81`; PAR is proved and used through `exists_params_crit`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace CriticalCase.MK.Crit

open MinkowskiContent HigherDimLQGMetric
open MinkowskiContent.Endgame (cube tripleCube)
open MinkowskiContent.Field (fieldX)
open MinkowskiContent.Coarse (chi)
open MinkowskiContent.Prop92 (budget budget_nonneg budget_of_le_one budget_of_one_le budget_anti)

variable {d : ℕ}

namespace P92

/-! ## (9.8), abstractly -/

section LipAbstract

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **(9.8), abstract form** (MK l. 1288–1300, node `MK:eq9.8`). With `t₁ = θ/q_f`, `t₂ = (r − θ)/P`, `t₁ + t₂ ≤ 1`, the
exponent conditions `θΔ + (Δ − κ) t₂ ≤ Δ − κ'` (small radii) and `Δ + κ' ≤ θ r₀ + (Δ + κ) t₂` (large radii) give
`E|χ₁ − χ₂|^r ≤ (K_Y + K^θ (1 + K_X)(1 + K_Y)) E ϑ^θ budget(κ')`. For `ϑ > 1` the bound is the `r`-th moment of `Y`. -/
theorem lip_abstract_frac [IsProbabilityMeasure P] {χ₁ χ₂ : Ω → ℝ} {S' : Ω → ℝ≥0∞}
    (hm₁ : AEMeasurable (fun ω => ENNReal.ofReal |χ₁ ω|) P) (hm₂ : AEMeasurable (fun ω => ENNReal.ofReal |χ₂ ω|) P)
    (hmS : AEMeasurable S' P) {r θ qf Pm ϑ ε Δ κ κ' r₀ K KX KY E : ℝ} (hr : 1 ≤ r) (hθ0 : 0 < θ) (hθr : θ ≤ r)
    (hqf : 0 < qf) (hPm : 0 < Pm) (hHol : θ / qf + (r - θ) / Pm ≤ 1) (hϑ : 0 ≤ ϑ) (hε : 0 < ε) (hκ : 0 ≤ κ)
    (hκ' : 0 ≤ κ') (hκκ' : κ' ≤ κ) (hK : 0 ≤ K) (hKX : 0 ≤ KX) (hKY : 0 ≤ KY) (hE : 1 ≤ E)
    (hexp1 : θ * Δ + (Δ - κ) * ((r - θ) / Pm) ≤ Δ - κ')
    (hexp2 : Δ + κ' ≤ θ * r₀ + (Δ + κ) * ((r - θ) / Pm))
    (hYr : ∫⁻ ω, (ENNReal.ofReal |χ₁ ω| + ENNReal.ofReal |χ₂ ω|) ^ r ∂P ≤
      ENNReal.ofReal (KY * E * budget Δ κ ε))
    (hYP : ∫⁻ ω, (ENNReal.ofReal |χ₁ ω| + ENNReal.ofReal |χ₂ ω|) ^ Pm ∂P ≤
      ENNReal.ofReal (KY * E * budget Δ κ ε))
    (hX : ∫⁻ ω, S' ω ^ qf ∂P ≤ ENNReal.ofReal (KX * E * min (ε ^ (-(qf * Δ))) (ε ^ (-(qf * r₀)))))
    (hDX : ϑ ≤ 1 → ∀ᵐ ω ∂P, ENNReal.ofReal |χ₁ ω - χ₂ ω| ≤ ENNReal.ofReal (K * ϑ) * S' ω) :
    ∫⁻ ω, ENNReal.ofReal (|χ₁ ω - χ₂ ω| ^ r) ∂P ≤
      ENNReal.ofReal ((KY + K ^ θ * (1 + KX) * (1 + KY)) * E * ϑ ^ θ * budget Δ κ' ε) := by
  have hr0 : 0 ≤ r := by linarith
  have hconv : ∀ ω, ENNReal.ofReal (|χ₁ ω - χ₂ ω| ^ r) = ENNReal.ofReal |χ₁ ω - χ₂ ω| ^ r :=
    fun ω => (ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr0).symm
  simp only [hconv]
  have hDY : ∀ ω, ENNReal.ofReal |χ₁ ω - χ₂ ω| ≤ ENNReal.ofReal |χ₁ ω| + ENNReal.ofReal |χ₂ ω| := fun ω =>
    (ENNReal.ofReal_le_ofReal (abs_sub _ _)).trans ENNReal.ofReal_add_le
  have hb := budget_nonneg (Δ := Δ) (κ := κ) hε
  have hb' := budget_nonneg (Δ := Δ) (κ := κ') hε
  have hbb : budget Δ κ ε ≤ budget Δ κ' ε := budget_anti hε hκ' hκκ'
  have hE0 : 0 ≤ E := by linarith
  have hKθ : 0 ≤ K ^ θ := Real.rpow_nonneg hK _
  set Cf := KY + K ^ θ * (1 + KX) * (1 + KY) with hCf
  have hX0 : 0 ≤ K ^ θ * (1 + KX) * (1 + KY) := by positivity
  have hCfY : KY ≤ Cf := by rw [hCf]; linarith
  have hCfX : K ^ θ * (1 + KX) * (1 + KY) ≤ Cf := by rw [hCf]; linarith
  rcases le_or_gt ϑ 1 with hϑ1 | hϑ1
  · set t₁ := θ / qf with ht₁def
    set t₂ := (r - θ) / Pm with ht₂def
    have ht₁ : 0 ≤ t₁ := div_nonneg hθ0.le hqf.le
    have ht₂ : 0 ≤ t₂ := div_nonneg (by linarith) hPm.le
    have ht₁1 : t₁ ≤ 1 := by linarith
    have ht₂1 : t₂ ≤ 1 := by linarith
    have hmin : ∀ᵐ ω ∂P, ENNReal.ofReal |χ₁ ω - χ₂ ω| ^ r ≤
        min (ENNReal.ofReal |χ₁ ω| + ENNReal.ofReal |χ₂ ω|) (ENNReal.ofReal (K * ϑ) * S' ω) ^ r := by
      filter_upwards [hDX hϑ1] with ω hω
      exact ENNReal.rpow_le_rpow (le_min (hDY ω) hω) hr0
    have hH := lintegral_min_rpow_le_interp (P := P) (X := S')
      (Y := fun ω => ENNReal.ofReal |χ₁ ω| + ENNReal.ofReal |χ₂ ω|) hmS (hm₁.add hm₂)
      (c := ENNReal.ofReal (K * ϑ)) ENNReal.ofReal_ne_top hθ0.le hθr hqf hPm hHol
    refine (lintegral_mono_ae hmin).trans (hH.trans ?_)
    have h1 := ENNReal.rpow_le_rpow hX ht₁
    have h2 := ENNReal.rpow_le_rpow hYP ht₂
    refine (mul_le_mul' le_rfl (mul_le_mul' h1 h2)).trans ?_
    set mS := min (ε ^ (-(qf * Δ))) (ε ^ (-(qf * r₀))) with hmSdef
    have hmS0 : 0 ≤ mS := le_min (by positivity) (by positivity)
    have hA0 : 0 ≤ K * ϑ := mul_nonneg hK hϑ
    have hB0 : 0 ≤ KX * E * mS := by positivity
    have hC0 : 0 ≤ KY * E * budget Δ κ ε := by positivity
    rw [ENNReal.ofReal_rpow_of_nonneg hA0 hθ0.le, ENNReal.ofReal_rpow_of_nonneg hB0 ht₁,
      ENNReal.ofReal_rpow_of_nonneg hC0 ht₂, ← ENNReal.ofReal_mul (Real.rpow_nonneg hB0 _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hA0 _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hkey : mS ^ t₁ * budget Δ κ ε ^ t₂ ≤ budget Δ κ' ε := by
      rcases le_total ε 1 with hε1 | hε1
      · rw [budget_of_le_one hε hε1 hκ, budget_of_le_one hε hε1 hκ', rpow_neg_rpow hε]
        have hS : mS ^ t₁ ≤ ε ^ (-(θ * Δ)) := by
          calc mS ^ t₁ ≤ (ε ^ (-(qf * Δ))) ^ t₁ := Real.rpow_le_rpow hmS0 (min_le_left _ _) ht₁
            _ = ε ^ (-(θ * Δ)) := by
                rw [rpow_neg_rpow hε, ht₁def]
                congr 2
                field_simp
        calc mS ^ t₁ * ε ^ (-((Δ - κ) * t₂)) ≤ ε ^ (-(θ * Δ)) * ε ^ (-((Δ - κ) * t₂)) := by gcongr
          _ = ε ^ (-(θ * Δ + (Δ - κ) * t₂)) := by rw [← Real.rpow_add hε]; ring_nf
          _ ≤ ε ^ (-(Δ - κ')) := rpow_neg_le_of_le_one hε hε1 hexp1
      · rw [budget_of_one_le hε1 hκ, budget_of_one_le hε1 hκ', rpow_neg_rpow hε]
        have hS : mS ^ t₁ ≤ ε ^ (-(θ * r₀)) := by
          calc mS ^ t₁ ≤ (ε ^ (-(qf * r₀))) ^ t₁ := Real.rpow_le_rpow hmS0 (min_le_right _ _) ht₁
            _ = ε ^ (-(θ * r₀)) := by
                rw [rpow_neg_rpow hε, ht₁def]
                congr 2
                field_simp
        calc mS ^ t₁ * ε ^ (-((Δ + κ) * t₂)) ≤ ε ^ (-(θ * r₀)) * ε ^ (-((Δ + κ) * t₂)) := by gcongr
          _ = ε ^ (-(θ * r₀ + (Δ + κ) * t₂)) := by rw [← Real.rpow_add hε]; ring_nf
          _ ≤ ε ^ (-(Δ + κ')) := rpow_neg_le_of_one_le hε1 hexp2
    have hEt : E ^ t₁ * E ^ t₂ ≤ E := by
      rw [← Real.rpow_add (by linarith)]
      calc E ^ (t₁ + t₂) ≤ E ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hE hHol
        _ = E := Real.rpow_one E
    have hKX' : KX ^ t₁ ≤ 1 + KX := rpow_le_one_add hKX ht₁ ht₁1
    have hKY' : KY ^ t₂ ≤ 1 + KY := rpow_le_one_add hKY ht₂ ht₂1
    rw [Real.mul_rpow hK hϑ, Real.mul_rpow (by positivity) hmS0, Real.mul_rpow hKX hE0, Real.mul_rpow (by positivity) hb,
      Real.mul_rpow hKY hE0]
    have hϑθ : 0 ≤ ϑ ^ θ := Real.rpow_nonneg hϑ _
    calc K ^ θ * ϑ ^ θ * (KX ^ t₁ * E ^ t₁ * mS ^ t₁ * (KY ^ t₂ * E ^ t₂ * budget Δ κ ε ^ t₂))
        = K ^ θ * (KX ^ t₁ * KY ^ t₂) * (E ^ t₁ * E ^ t₂) * ϑ ^ θ * (mS ^ t₁ * budget Δ κ ε ^ t₂) := by ring
      _ ≤ K ^ θ * ((1 + KX) * (1 + KY)) * E * ϑ ^ θ * budget Δ κ' ε := by gcongr
      _ = (K ^ θ * (1 + KX) * (1 + KY)) * E * ϑ ^ θ * budget Δ κ' ε := by ring
      _ ≤ Cf * E * ϑ ^ θ * budget Δ κ' ε := by gcongr
  · calc ∫⁻ ω, ENNReal.ofReal |χ₁ ω - χ₂ ω| ^ r ∂P
        ≤ ∫⁻ ω, (ENNReal.ofReal |χ₁ ω| + ENNReal.ofReal |χ₂ ω|) ^ r ∂P :=
          lintegral_mono fun ω => ENNReal.rpow_le_rpow (hDY ω) hr0
      _ ≤ ENNReal.ofReal (KY * E * budget Δ κ ε) := hYr
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hϑθ : 1 ≤ ϑ ^ θ := Real.one_le_rpow hϑ1.le hθ0.le
          calc KY * E * budget Δ κ ε ≤ Cf * E * 1 * budget Δ κ' ε := by rw [mul_one]; gcongr
            _ ≤ Cf * E * ϑ ^ θ * budget Δ κ' ε := by gcongr

end LipAbstract

/-! ## The exponent choice of (9.8) -/

section Exponents

variable {γ ξ R₀ lam rb : ℝ}

/-- **The exponents of (9.8)** (node `MK:eq9.8#exponent-choice`): `q_f = Δ/(2r₀)` (a TT-2 exponent, `q_f < Δ/r₀`),
`p' = (1 + P)/2` and a Hölder exponent `θ ∈ (0, 1)` with, for every `r ∈ [1, p']`, `θ/q_f + (r − θ)/P ≤ 1` and the
small/large-radius exponent conditions of `lip_abstract_frac` at `κ = κ₀/2`, `κ' = κ₀/8`. The large-radius condition
uses `(P − 1)Δ < κ₀/8` (PAR's `hPκ`). -/
theorem exists_lip_exponents (pa : Params d γ ξ R₀ lam rb) (hγ : 0 < γ) (hξ : 0 < ξ) (hΔ1 : 1 < γ / ξ) :
    ∃ qf p' θ : ℝ, 0 < qf ∧ qf ≤ 1 ∧ qf < γ / ξ / pa.r₀ ∧ 1 < p' ∧ p' ≤ pa.P ∧ 0 < θ ∧
      ∀ r : ℝ, 1 ≤ r → r ≤ p' → θ ≤ r ∧ θ / qf + (r - θ) / pa.P ≤ 1 ∧
        θ * (γ / ξ) + (γ / ξ - pa.κ / 2) * ((r - θ) / pa.P) ≤ γ / ξ - pa.κ / 8 ∧
        γ / ξ + pa.κ / 8 ≤ θ * pa.r₀ + (γ / ξ + pa.κ / 2) * ((r - θ) / pa.P) := by
  set Δ := γ / ξ with hΔ
  have hΔ0 : 0 < Δ := by linarith
  have hr₀ : Δ < pa.r₀ := pa.hr₀
  have hr₀0 : 0 < pa.r₀ := by linarith
  have hP1 := pa.hP1
  have hP0 : 0 < pa.P := by linarith
  have hκ0 := pa.hκ0
  have hκ1 : pa.κ < 1 / 2 := by
    have h1 := pa.hκsu
    have h2 := pa.hs
    have h3 := pa.hu1
    have h4 := pa.hs0
    have h5 := pa.u_pos hγ hξ
    nlinarith
  have hκΔ : pa.κ < Δ := by linarith
  have hPκ := pa.hPκ
  have hP98 : pa.P < 9 / 8 := by
    by_contra hc
    push Not at hc
    have : (1 / 8 : ℝ) * Δ ≤ (pa.P - 1) * Δ := mul_le_mul_of_nonneg_right (by linarith) hΔ0.le
    linarith
  set qf := Δ / (2 * pa.r₀) with hqf
  have hqf0 : 0 < qf := by positivity
  have hqf2 : qf < 1 / 2 := by
    rw [hqf, div_lt_iff₀ (by positivity)]
    linarith
  have hqfr : qf < Δ / pa.r₀ := by
    rw [hqf]
    exact div_lt_div_of_pos_left hΔ0 hr₀0 (by linarith)
  set p' := (1 + pa.P) / 2 with hp'
  have hPq : 0 < pa.P - qf := by linarith
  have hPp : 0 < pa.P - p' := by rw [hp']; linarith
  set a := qf * (pa.P - p') / (pa.P - qf) with ha
  have ha0 : 0 < a := by positivity
  have hak : a * (pa.P - qf) = qf * (pa.P - p') := by
    rw [ha]
    field_simp
  have haqf : a ≤ qf := by
    rw [ha, div_le_iff₀ hPq]
    have : pa.P - p' ≤ pa.P - qf := by rw [hp']; linarith
    nlinarith
  set b := pa.κ / (8 * (Δ + pa.κ)) with hb
  have hb0 : 0 < b := by positivity
  have hb8 : b * (Δ + pa.κ) = pa.κ / 8 := by
    rw [hb]
    field_simp
  set θ := min a b with hθ
  have hθ0 : 0 < θ := lt_min ha0 hb0
  have hθa : θ ≤ a := min_le_left _ _
  have hθb : θ ≤ b := min_le_right _ _
  have hθΔκ : θ * (Δ + pa.κ) ≤ pa.κ / 8 := by
    have := mul_le_mul_of_nonneg_right hθb (by positivity : (0 : ℝ) ≤ Δ + pa.κ)
    linarith
  have hθκ : 0 ≤ θ * pa.κ := by positivity
  have hθΔ : θ * Δ ≤ pa.κ / 8 := by nlinarith
  refine ⟨qf, p', θ, hqf0, by linarith, hqfr, by rw [hp']; linarith, by rw [hp']; linarith, hθ0,
    fun r hr hrp => ⟨by linarith, ?_, ?_, ?_⟩⟩
  · rw [div_add_div _ _ hqf0.ne' hP0.ne', div_le_one (by positivity)]
    have h1 := mul_le_mul_of_nonneg_right hθa hPq.le
    have h2 := mul_le_mul_of_nonneg_left hrp hqf0.le
    nlinarith
  · have ht : (r - θ) / pa.P ≤ 1 := by
      rw [div_le_one hP0]
      linarith
    have := mul_le_mul_of_nonneg_left ht (by linarith : (0 : ℝ) ≤ Δ - pa.κ / 2)
    linarith
  · have h1 : pa.P * (Δ + pa.κ / 8) ≤ (Δ + pa.κ / 2) * (1 - θ) := by nlinarith
    have h2 : (1 - θ) / pa.P ≤ (r - θ) / pa.P := div_le_div_of_nonneg_right (by linarith) hP0.le
    have h3 : Δ + pa.κ / 8 ≤ (Δ + pa.κ / 2) * ((1 - θ) / pa.P) := by
      rw [← mul_div_assoc, le_div_iff₀ hP0]
      linarith
    have h4 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ Δ + pa.κ / 2)
    have h5 : 0 ≤ θ * pa.r₀ := by positivity
    linarith

end Exponents

/-! ## (9.8) for `D_{X+g}` -/

section Field

variable [NeZero d] {ξ γ : ℝ} {D : DistRd d → ContMetric d}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- **(9.8) at δ = 0** (node `MK:eq9.8`, with §9.4's perturbed moments, nodes `MK:s9.4-weyl-uniform`,
`#perturbed-cap`, `#perturbed-frozen-moments`): for deterministic continuous `g, g'` with `|g| ≤ L`, `|g'| ≤ L'`,
`|g − g'| ≤ ϑ` on `3A`, `E|χ̄_ε(g) − χ̄_ε(g')|^r ≤ C ϑ^θ e^{C(L+L')} ε^{−Δ} min(ε^{κ₀/8}, ε^{−κ₀/8})`. -/
theorem lip_crit (hd : 2 ≤ d) (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) (hξ : 0 < ξ) (hD : IsStrongExpMetric d ξ γ D)
    (hW : IsWhiteNoise P W) {R₀ lam rb : ℝ} (pa : Params d γ ξ R₀ lam rb) {m : ℕ} (hm : 1 ≤ m)
    (hFrac : FracAt P W D γ ξ pa.p pa.r₀) (hMin : MinAt P W D γ ξ pa.R lam) {qf θ : ℝ} (hqf0 : 0 < qf)
    (hqf1 : qf ≤ 1) (hFracQ : FracAt P W D γ ξ qf pa.r₀) {ρ : ℝ → ℝ} {vl vu : ℝ}
    (hρ : Cube.IsRadDensity ρ vl vu) {r : ℝ} (hr : 1 ≤ r) (hrP : r ≤ pa.P) (hθ0 : 0 < θ) (hθr : θ ≤ r)
    (hHol : θ / qf + (r - θ) / pa.P ≤ 1)
    (hexp1 : θ * (γ / ξ) + (γ / ξ - pa.κ / 2) * ((r - θ) / pa.P) ≤ γ / ξ - pa.κ / 8)
    (hexp2 : γ / ξ + pa.κ / 8 ≤ θ * pa.r₀ + (γ / ξ + pa.κ / 2) * ((r - θ) / pa.P)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g g' : C(Rd d, ℝ)) (L L' ϑ : ℝ), 0 ≤ L → 0 ≤ L' → 0 ≤ ϑ →
      (∀ x ∈ tripleCube (0 : Fin d → ℝ) 1, |g x| ≤ L) → (∀ x ∈ tripleCube (0 : Fin d → ℝ) 1, |g' x| ≤ L') →
      (∀ x ∈ tripleCube (0 : Fin d → ℝ) 1, |g x - g' x| ≤ ϑ) → ∀ ε : ℝ, 0 < ε →
        ∫⁻ ω, ENNReal.ofReal (|Cube.chiBar ρ m (D (addFun (fieldX P W ω) g)) 0 1 ε -
          Cube.chiBar ρ m (D (addFun (fieldX P W ω) g')) 0 1 ε| ^ r) ∂P ≤
        ENNReal.ofReal (C * ϑ ^ θ * Real.exp (C * (L + L')) * budget (γ / ξ) (pa.κ / 8) ε) := by
  have hPr := hW.isProbabilityMeasure
  have hm0 : 0 < m := hm
  have hD' : IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D := by rw [crit_Q_eq hγ hγd]; exact hD
  have hP1 := pa.hP1
  have hκ0 := pa.hκ0
  obtain ⟨Cr, hCr0, hYr⟩ := prop92_chiBar hd hγ hξ hD hW pa hm hFrac hMin hρ hr hrP
  obtain ⟨CP, hCP0, hYP⟩ := prop92_chiBar hd hγ hξ hD hW pa hm hFrac hMin hρ hP1.le le_rfl
  obtain ⟨CU, hCU0, hU⟩ := lintegral_tollU_rpow_le hD hW hqf0 hqf1 hm0 hFracQ
  obtain ⟨Kρ, hKρ0, hKρ⟩ := Prop92.exists_abs_rho_scale_le hρ ξ
  have hvl := hρ.pos
  have hvu : 0 < vu := hρ.pos.trans_le hρ.le
  set c' : ℝ := vl * Real.exp (-ξ) with hc'
  have hc'0 : 0 < c' := by positivity
  set K : ℝ := Kρ * ξ * vu with hK
  have hK0 : 0 ≤ K := by positivity
  set c4 : ℝ := (4 * c') ^ (-(qf * (γ / ξ))) + (4 * c') ^ (-(qf * pa.r₀)) with hc4
  have hc40 : 0 ≤ c4 := by positivity
  set KX : ℝ := 2 * CU * c4 with hKX
  have hKX0 : 0 ≤ KX := by positivity
  set KY : ℝ := 2 * (2 ^ (r - 1) + 2 ^ (pa.P - 1)) * (Cr + CP) with hKY
  have hKY0 : 0 ≤ KY := by positivity
  set Cs : ℝ := Cr + CP + CU with hCs
  have hCs0 : 0 ≤ Cs := by positivity
  set Cf : ℝ := KY + K ^ θ * (1 + KX) * (1 + KY) with hCf
  have hCf0 : 0 ≤ Cf := by positivity
  refine ⟨Cf + Cs, by positivity, fun g g' L L' ϑ hL hL' hϑ hg hg' hgg' ε hε => ?_⟩
  set E : ℝ := Real.exp (Cs * (L + L')) with hE
  have hS0 : 0 ≤ L + L' := by linarith
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hE0 : 0 ≤ E := by linarith
  have henv : ∀ C₁ Lh : ℝ, 0 ≤ C₁ → C₁ ≤ Cs → Lh ≤ L + L' → Real.exp (C₁ * Lh) ≤ E :=
    fun C₁ Lh h0 h1 h3 =>
      Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_left h3 h0).trans (mul_le_mul_of_nonneg_right h1 hS0))
  -- the moments of `Y = |χ̄(g)| + |χ̄(g')|`
  have hYb : ∀ v Cv : ℝ, 1 ≤ v → 0 ≤ Cv → Cv ≤ Cs → 2 * 2 ^ (v - 1) * Cv ≤ KY →
      (∀ (h : C(Rd d, ℝ)) (Lh : ℝ), 0 ≤ Lh → (∀ x ∈ tripleCube (0 : Fin d → ℝ) 1, |h x| ≤ Lh) →
        ∀ ε : ℝ, 0 < ε → ∫⁻ ω, ENNReal.ofReal (|Cube.chiBar ρ m (D (addFun (fieldX P W ω) h)) 0 1 ε| ^ v) ∂P ≤
          ENNReal.ofReal (Cv * Real.exp (Cv * Lh) * budget (γ / ξ) (pa.κ / 2) ε)) →
      ∫⁻ ω, (ENNReal.ofReal |Cube.chiBar ρ m (D (addFun (fieldX P W ω) g)) 0 1 ε| +
        ENNReal.ofReal |Cube.chiBar ρ m (D (addFun (fieldX P W ω) g')) 0 1 ε|) ^ v ∂P ≤
        ENNReal.ofReal (KY * E * budget (γ / ξ) (pa.κ / 2) ε) := by
    intro v Cv hv hCv0 hCv hKYv hmom
    have hv0 : 0 ≤ v := by linarith
    have hb := budget_nonneg (Δ := γ / ξ) (κ := pa.κ / 2) hε
    have hconv : ∀ x : ℝ, ENNReal.ofReal |x| ^ v = ENNReal.ofReal (|x| ^ v) :=
      fun x => ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hv0
    have hone : ∀ (h : C(Rd d, ℝ)) (Lh : ℝ), 0 ≤ Lh → Lh ≤ L + L' →
        (∀ x ∈ tripleCube (0 : Fin d → ℝ) 1, |h x| ≤ Lh) →
        ∫⁻ ω, ENNReal.ofReal |Cube.chiBar ρ m (D (addFun (fieldX P W ω) h)) 0 1 ε| ^ v ∂P ≤
          ENNReal.ofReal (Cv * E * budget (γ / ξ) (pa.κ / 2) ε) := by
      intro h Lh hLh hLhS hh
      simp only [hconv]
      refine (hmom h Lh hLh hh ε hε).trans (ENNReal.ofReal_le_ofReal ?_)
      have := henv Cv Lh hCv0 hCv hLhS
      gcongr
    refine (Prop92.lintegral_add_rpow_le (Prop92.aemeasurable_chiBar hD hW hρ hm g ε).abs.ennreal_ofReal
      hv).trans ?_
    calc 2 ^ (v - 1) * (∫⁻ ω, ENNReal.ofReal |Cube.chiBar ρ m (D (addFun (fieldX P W ω) g)) 0 1 ε| ^ v ∂P +
          ∫⁻ ω, ENNReal.ofReal |Cube.chiBar ρ m (D (addFun (fieldX P W ω) g')) 0 1 ε| ^ v ∂P)
        ≤ 2 ^ (v - 1) * (ENNReal.ofReal (Cv * E * budget (γ / ξ) (pa.κ / 2) ε) +
            ENNReal.ofReal (Cv * E * budget (γ / ξ) (pa.κ / 2) ε)) := by
          gcongr
          · exact hone g L hL (by linarith) hg
          · exact hone g' L' hL' (by linarith) hg'
      _ = ENNReal.ofReal ((2 * 2 ^ (v - 1) * Cv) * E * budget (γ / ξ) (pa.κ / 2) ε) := by
          rw [Prop92.two_rpow_eq_ofReal, ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by gcongr)
  have h2r : (0 : ℝ) ≤ 2 ^ (r - 1) := by positivity
  have h2P : (0 : ℝ) ≤ 2 ^ (pa.P - 1) := by positivity
  have hKYr : 2 * 2 ^ (r - 1) * Cr ≤ KY := by
    rw [hKY]
    have h1 : (2 : ℝ) ^ (r - 1) ≤ 2 ^ (r - 1) + 2 ^ (pa.P - 1) := le_add_of_nonneg_right h2P
    have h3 : Cr ≤ Cr + CP := le_add_of_nonneg_right hCP0
    gcongr
  have hKYP : 2 * 2 ^ (pa.P - 1) * CP ≤ KY := by
    rw [hKY]
    have h1 : (2 : ℝ) ^ (pa.P - 1) ≤ 2 ^ (r - 1) + 2 ^ (pa.P - 1) := le_add_of_nonneg_left h2r
    have h3 : CP ≤ Cr + CP := le_add_of_nonneg_left hCr0
    gcongr
  have hYr' := hYb r Cr hr hCr0 (by rw [hCs]; linarith) hKYr hYr
  have hYP' := hYb pa.P CP hP1.le hCP0 (by rw [hCs]; linarith) hKYP hYP
  -- the fractional moment of `S'`
  have hmS1 := Prop92.aemeasurable_uSum hD hW hm g (c' * ε) (P := P)
  have hmS2 := Prop92.aemeasurable_uSum hD hW hm g' (c' * ε) (P := P)
  have hmin0 : 0 ≤ min (ε ^ (-(qf * (γ / ξ)))) (ε ^ (-(qf * pa.r₀))) := le_min (by positivity) (by positivity)
  have hX : ∫⁻ ω, (Prop92.uSum m (D (addFun (fieldX P W ω) g)) (c' * ε) +
      Prop92.uSum m (D (addFun (fieldX P W ω) g')) (c' * ε)) ^ qf ∂P ≤
      ENNReal.ofReal (KX * E * min (ε ^ (-(qf * (γ / ξ)))) (ε ^ (-(qf * pa.r₀)))) := by
    have hone : ∀ (h : C(Rd d, ℝ)) (Lh : ℝ), 0 ≤ Lh → Lh ≤ L + L' →
        (∀ x ∈ tripleCube (0 : Fin d → ℝ) 1, |h x| ≤ Lh) →
        ∫⁻ ω, Prop92.uSum m (D (addFun (fieldX P W ω) h)) (c' * ε) ^ qf ∂P ≤
          ENNReal.ofReal (CU * c4 * E * min (ε ^ (-(qf * (γ / ξ)))) (ε ^ (-(qf * pa.r₀)))) := by
      intro h Lh hLh hLhS hh
      have e : ∀ ω, Prop92.uSum m (D (addFun (fieldX P W ω) h)) (c' * ε) =
          Toll.tollU (D (addFun (fieldX P W ω) h)) m 0 1 (4 * c' * ε) := fun ω => by
        rw [show Toll.tollU (D (addFun (fieldX P W ω) h)) m 0 1 (4 * c' * ε) =
          Prop92.excessU m (D (addFun (fieldX P W ω) h)) (4 * c' * ε) from rfl, Prop92.excessU_eq_uSum,
          show 4 * c' * ε / 4 = c' * ε by ring]
      simp only [e]
      refine (hU h Lh hLh hh (4 * c' * ε) (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
      have hm4 := min_rpow_mul_le (c := 4 * c') (by positivity) hε (qf * (γ / ξ)) (qf * pa.r₀)
      have hexp := henv CU Lh hCU0 (by rw [hCs]; linarith) hLhS
      calc CU * Real.exp (CU * Lh) * min ((4 * c' * ε) ^ (-(qf * (γ / ξ)))) ((4 * c' * ε) ^ (-(qf * pa.r₀)))
          ≤ CU * E * (c4 * min (ε ^ (-(qf * (γ / ξ)))) (ε ^ (-(qf * pa.r₀)))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexp hCU0) hm4 (le_min (by positivity) (by positivity))
              (by positivity)
        _ = _ := by ring
    calc _ ≤ ∫⁻ ω, (Prop92.uSum m (D (addFun (fieldX P W ω) g)) (c' * ε) ^ qf +
          Prop92.uSum m (D (addFun (fieldX P W ω) g')) (c' * ε) ^ qf) ∂P :=
          lintegral_mono fun ω => ENNReal.rpow_add_le_add_rpow _ _ hqf0.le hqf1
      _ = ∫⁻ ω, Prop92.uSum m (D (addFun (fieldX P W ω) g)) (c' * ε) ^ qf ∂P +
          ∫⁻ ω, Prop92.uSum m (D (addFun (fieldX P W ω) g')) (c' * ε) ^ qf ∂P :=
          lintegral_add_left' (hmS1.pow_const qf) _
      _ ≤ ENNReal.ofReal (CU * c4 * E * min (ε ^ (-(qf * (γ / ξ)))) (ε ^ (-(qf * pa.r₀)))) +
          ENNReal.ofReal (CU * c4 * E * min (ε ^ (-(qf * (γ / ξ)))) (ε ^ (-(qf * pa.r₀)))) :=
          add_le_add (hone g L hL (by linarith) hg) (hone g' L' hL' (by linarith) hg')
      _ = _ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), hKX]
          congr 1
          ring
  -- the Weyl bound
  have hDX : ϑ ≤ 1 → ∀ᵐ ω ∂P, ENNReal.ofReal |Cube.chiBar ρ m (D (addFun (fieldX P W ω) g)) 0 1 ε -
      Cube.chiBar ρ m (D (addFun (fieldX P W ω) g')) 0 1 ε| ≤
      ENNReal.ofReal (K * ϑ) * (Prop92.uSum m (D (addFun (fieldX P W ω) g)) (c' * ε) +
        Prop92.uSum m (D (addFun (fieldX P W ω) g')) (c' * ε)) :=
    fun hϑ1 => Prop92.ae_abs_chiBar_sub_le hξ hD' hW hm hρ hKρ0 hKρ g g' hϑ hϑ1 hgg' hε
  have hmain := lip_abstract_frac (P := P) (χ₁ := fun ω => Cube.chiBar ρ m (D (addFun (fieldX P W ω) g)) 0 1 ε)
    (χ₂ := fun ω => Cube.chiBar ρ m (D (addFun (fieldX P W ω) g')) 0 1 ε)
    (S' := fun ω => Prop92.uSum m (D (addFun (fieldX P W ω) g)) (c' * ε) +
      Prop92.uSum m (D (addFun (fieldX P W ω) g')) (c' * ε))
    (Δ := γ / ξ) (κ := pa.κ / 2) (κ' := pa.κ / 8) (r₀ := pa.r₀)
    (Prop92.aemeasurable_chiBar hD hW hρ hm g ε).abs.ennreal_ofReal
    (Prop92.aemeasurable_chiBar hD hW hρ hm g' ε).abs.ennreal_ofReal
    (hmS1.add hmS2) hr hθ0 hθr hqf0 (by linarith) hHol hϑ hε (by positivity) (by positivity)
    (by linarith) hK0 hKX0 hKY0 hE1 hexp1 hexp2 hYr' hYP' hX hDX
  refine hmain.trans (ENNReal.ofReal_le_ofReal ?_)
  have hb' := budget_nonneg (Δ := γ / ξ) (κ := pa.κ / 8) hε
  have hϑθ : 0 ≤ ϑ ^ θ := Real.rpow_nonneg hϑ _
  have hE' : E ≤ Real.exp ((Cf + Cs) * (L + L')) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) hS0)
  have hCf' : Cf ≤ Cf + Cs := by linarith
  calc Cf * E * ϑ ^ θ * budget (γ / ξ) (pa.κ / 8) ε = Cf * ϑ ^ θ * E * budget (γ / ξ) (pa.κ / 8) ε := by ring
    _ ≤ (Cf + Cs) * ϑ ^ θ * Real.exp ((Cf + Cs) * (L + L')) * budget (γ / ξ) (pa.κ / 8) ε := by gcongr

end Field

end P92


/-! ## B-TOLL at δ = 0 -/

section BToll

open MinkowskiContent.Cube (chiBar markLaw markMap MarkSp phiRho profR profR_pos ae_phiRho_markMap measurable_phiRho)
open MinkowskiContent.Profile (PBall extendP)

set_option linter.unusedVariables false in
/-- **P92C, conditional headline** (plan rule D-6): B-TOLL at δ = 0 for `m = 2` (MK-A's `hToll` at `Q = γ`; nodes
`MK:prop9.2`, `MK:eq9.8`, `MK:s13-smoothed-toll-estimates`), from the headline statements of TT-2
(`lintegral_cubeExcess_rpow_le_frac`, hypothesis `hTT2`) and L81 (`lemma81_crit`, hypothesis `hL81`), copied verbatim.
PAR (`exists_params_crit`) is proved and used directly. Under `markLaw D ρ 2`, `φ_ρ(u, g, ·) = χ̄_{e^{ξu}}(D_{X+ĝ})`
a.s.; Proposition 9.2 (`P92.prop92_chiBar`, `r ∈ {1, p'}`) and (9.8) (`P92.lip_crit`) give `ProfChar` with decay rate
`η = ξκ₀/8`, Hölder exponent `θ` and moment exponent `p' = (1 + P)/2`. The binder names inside `hTT2`, `hL81` are
kept verbatim from the plan (hence the unused-variables linter is off for this declaration). -/
theorem bTollStatement_crit_of
    (hTT2 : ∀ {d : ℕ} [NeZero d] (hd : 2 ≤ d) {γ ξ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d)
      (hξ : 0 < ξ) {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ γ D),
      ∃ rb : ℝ, γ / ξ < rb ∧ ∀ r p : ℝ, γ / ξ < r → r < rb → 0 < p → p < (γ / ξ) / r →
        ∀ (a : Fin d → ℝ) (ℓ : ℝ), 0 < ℓ →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ), IsWhiteNoise P W →
          ∀ (g : C(Rd d, ℝ)) (L : ℝ), 0 ≤ L → (∀ x ∈ tripleCube a ℓ, |g x| ≤ L) → ∀ ε : ℝ, 0 < ε →
            ∫⁻ ω, Scale.cubeExcess (D (addFun (fieldX P W ω) g)) ε a ℓ ^ p ∂P ≤
              ENNReal.ofReal (C * Real.exp (C * L) * min (ε ^ (-(p * (γ / ξ)))) (ε ^ (-(p * r)))))
    (hL81 : ∀ {d : ℕ} [NeZero d] (hd : 2 ≤ d) {γ ξ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) (hξ : 0 < ξ)
      {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ γ D),
      ∃ R₀ lam : ℝ, 1 < R₀ ∧ γ / ξ < lam ∧ ∀ R : ℝ, 1 < R → R ≤ R₀ → ∀ (a a' : Fin d → ℝ) (s : ℝ), 0 < s →
        Disjoint (interior (cube a s)) (interior (cube a' s)) → ∃ C : ℝ, 0 ≤ C ∧
          ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ), IsWhiteNoise P W →
          ∀ (g : C(Rd d, ℝ)) (L : ℝ), 0 ≤ L → (∀ x ∈ tripleCube a s ∪ tripleCube a' s, |g x| ≤ L) → ∀ ε : ℝ, 0 < ε →
            ∫⁻ ω, min (Scale.cubeExcess (D (addFun (fieldX P W ω) g)) ε a s)
                (Scale.cubeExcess (D (addFun (fieldX P W ω) g)) ε a' s) ^ R ∂P ≤
              ENNReal.ofReal (C * Real.exp (C * L) * min (ε ^ (-(R * (γ / ξ)))) (ε ^ (-(R * lam)))))
    [NeZero d] (hd : 2 ≤ d) {γ ξ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) (hξ : 0 < ξ)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ γ D) : Cube.BTollStatement d ξ γ D 2 := by
  intro ρ vl vu hρ
  obtain ⟨rb, hrb, hfrac⟩ := hTT2 hd hγ hγd hξ hD
  obtain ⟨R₀, lam, hR₀, hlam, hmin⟩ := hL81 hd hγ hγd hξ hD
  have hΔ1 : 1 < γ / ξ := one_lt_gamma_div_xi_crit hd hγ hγd hξ hD
  obtain ⟨pa⟩ := exists_params_crit hd hγ hγd hξ hΔ1 hR₀ hlam hrb
  have hW₀ := ConformalDimension.Field.isWhiteNoise_stdWN (d := d)
  have hPr := hW₀.isProbabilityMeasure
  have hD' : IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D := by rw [crit_Q_eq hγ hγd]; exact hD
  have hp0 : 0 < pa.p := (pa.u_pos hγ hξ).trans pa.hup
  have hFrac : P92.FracAt LQGDimension.ExistAsm.stdP (ConformalDimension.Field.stdWN d) D γ ξ pa.p pa.r₀ :=
    fun a ℓ hℓ => by
      obtain ⟨C, hC0, hC⟩ := hfrac pa.r₀ pa.p pa.hr₀ pa.hr₀b hp0 pa.hpr a ℓ hℓ
      exact ⟨C, hC0, hC _ _ hW₀⟩
  obtain ⟨qf, p', θ, hqf0, hqf1, hqfr, hp'1, hp'P, hθ0, hexps⟩ := P92.exists_lip_exponents pa hγ hξ hΔ1
  have hFracQ : P92.FracAt LQGDimension.ExistAsm.stdP (ConformalDimension.Field.stdWN d) D γ ξ qf pa.r₀ :=
    fun a ℓ hℓ => by
      obtain ⟨C, hC0, hC⟩ := hfrac pa.r₀ qf pa.hr₀ pa.hr₀b hqf0 hqfr a ℓ hℓ
      exact ⟨C, hC0, hC _ _ hW₀⟩
  have hMin : P92.MinAt LQGDimension.ExistAsm.stdP (ConformalDimension.Field.stdWN d) D γ ξ pa.R lam :=
    fun a a' s hs hdis => by
      obtain ⟨C, hC0, hC⟩ := hmin pa.R pa.hR1 pa.hRR₀ a a' s hs hdis
      exact ⟨C, hC0, hC _ _ hW₀⟩
  have hm : (1 : ℕ) ≤ 2 := by norm_num
  have hm0 : 0 < (2 : ℕ) := by norm_num
  obtain ⟨C₁, hC₁, h₁⟩ := P92.prop92_chiBar hd hγ hξ hD hW₀ pa hm hFrac hMin hρ le_rfl pa.hP1.le
  obtain ⟨C₂, hC₂, h₂⟩ := P92.prop92_chiBar hd hγ hξ hD hW₀ pa hm hFrac hMin hρ hp'1.le hp'P
  obtain ⟨h1θ, h1H, h1e1, h1e2⟩ := hexps 1 le_rfl hp'1.le
  obtain ⟨h2θ, h2H, h2e1, h2e2⟩ := hexps p' hp'1.le le_rfl
  obtain ⟨C₃, hC₃, h₃⟩ := P92.lip_crit hd hγ hγd hξ hD hW₀ pa hm hFrac hMin hqf0 hqf1 hFracQ hρ le_rfl
    (by linarith) hθ0 h1θ h1H h1e1 h1e2
  obtain ⟨C₄, hC₄, h₄⟩ := P92.lip_crit hd hγ hγd hξ hD hW₀ pa hm hFrac hMin hqf0 hqf1 hFracQ hρ hp'1.le hp'P
    hθ0 h2θ h2H h2e1 h2e2
  have hκ0 := pa.hκ0
  set C : ℝ := C₁ + C₂ + C₃ + C₄ with hC
  have hC0 : 0 ≤ C := by positivity
  set η : ℝ := ξ * (pa.κ / 8) with hη
  have hη0 : 0 < η := by positivity
  -- the decay factor
  have hdecay : ∀ κ' : ℝ, pa.κ / 8 ≤ κ' → ∀ u : ℝ,
      budget (γ / ξ) κ' (Real.exp (ξ * u)) ≤ Real.exp (-(γ * u) - η * |u|) := by
    intro κ' hκ' u
    rw [Prop92.budget_exp hξ (by linarith) u]
    refine Real.exp_le_exp.2 ?_
    have : η * |u| ≤ ξ * κ' * |u| := by
      rw [hη]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκ' hξ.le) (abs_nonneg u)
    linarith
  -- evaluation of the integrands under the mark law
  have hev := ae_phiRho_markMap hD hρ hm0 LQGDimension.ExistAsm.stdP
    (MinkowskiContent.Field.isLGFPlusCont_fieldX hW₀)
  have hbound : ∀ (r Cr : ℝ), 0 ≤ Cr → Cr ≤ C →
      (∀ (g : C(Rd d, ℝ)) (L : ℝ), 0 ≤ L → (∀ x ∈ tripleCube (0 : Fin d → ℝ) 1, |g x| ≤ L) → ∀ ε : ℝ, 0 < ε →
        ∫⁻ ω, ENNReal.ofReal (|chiBar ρ 2 (D (addFun (fieldX LQGDimension.ExistAsm.stdP
          (ConformalDimension.Field.stdWN d) ω) g)) 0 1 ε| ^ r) ∂LQGDimension.ExistAsm.stdP ≤
          ENNReal.ofReal (Cr * Real.exp (Cr * L) * budget (γ / ξ) (pa.κ / 2) ε)) →
      ∀ (u : ℝ) (g : C(PBall d (profR d), ℝ)),
        ∫⁻ z, ENNReal.ofReal (|phiRho ξ 2 u g z| ^ r) ∂(markLaw D ρ 2) ≤
          ENNReal.ofReal (C * Real.exp (C * ‖g‖) * Real.exp (-(γ * u) - η * |u|)) := by
    intro r Cr hCr0 hCrC hr u g
    have hΦ : Measurable fun z : MarkSp d 2 => ENNReal.ofReal (|phiRho ξ 2 u g z| ^ r) :=
      ((Prop92.measurable_phiRho_apply ξ 2 u g).abs.pow_const r).ennreal_ofReal
    rw [Prop92.lintegral_markLaw_eq hD hρ.measurable 2 hW₀ hΦ]
    have hcongr : (fun ω => ENNReal.ofReal (|phiRho ξ 2 u g (markMap D ρ 2
        (fieldX LQGDimension.ExistAsm.stdP (ConformalDimension.Field.stdWN d) ω))| ^ r)) =ᵐ[LQGDimension.ExistAsm.stdP]
        fun ω => ENNReal.ofReal (|chiBar ρ 2 (D (addFun (fieldX LQGDimension.ExistAsm.stdP
          (ConformalDimension.Field.stdWN d) ω) (extendP profR_pos g))) 0 1 (Real.exp (ξ * u))| ^ r) := by
      filter_upwards [hev] with ω hω
      rw [hω u g]
    rw [lintegral_congr_ae hcongr]
    refine (hr (extendP profR_pos g) ‖g‖ (norm_nonneg g) (fun x hx => Prop92.abs_extendP_le g hx) _
      (Real.exp_pos _)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hb := budget_nonneg (Δ := γ / ξ) (κ := pa.κ / 2) (Real.exp_pos (ξ * u))
    have h1 : budget (γ / ξ) (pa.κ / 2) (Real.exp (ξ * u)) ≤ Real.exp (-(γ * u) - η * |u|) :=
      hdecay (pa.κ / 2) (by linarith) u
    have h2 : Real.exp (Cr * ‖g‖) ≤ Real.exp (C * ‖g‖) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hCrC (norm_nonneg g))
    gcongr
  have hlip : ∀ (r Cr : ℝ), 0 ≤ Cr → Cr ≤ C →
      (∀ (g g' : C(Rd d, ℝ)) (L L' ϑ : ℝ), 0 ≤ L → 0 ≤ L' → 0 ≤ ϑ →
        (∀ x ∈ tripleCube (0 : Fin d → ℝ) 1, |g x| ≤ L) → (∀ x ∈ tripleCube (0 : Fin d → ℝ) 1, |g' x| ≤ L') →
        (∀ x ∈ tripleCube (0 : Fin d → ℝ) 1, |g x - g' x| ≤ ϑ) → ∀ ε : ℝ, 0 < ε →
          ∫⁻ ω, ENNReal.ofReal (|chiBar ρ 2 (D (addFun (fieldX LQGDimension.ExistAsm.stdP
            (ConformalDimension.Field.stdWN d) ω) g)) 0 1 ε - chiBar ρ 2 (D (addFun (fieldX LQGDimension.ExistAsm.stdP
            (ConformalDimension.Field.stdWN d) ω) g')) 0 1 ε| ^ r) ∂LQGDimension.ExistAsm.stdP ≤
          ENNReal.ofReal (Cr * ϑ ^ θ * Real.exp (Cr * (L + L')) * budget (γ / ξ) (pa.κ / 8) ε)) →
      ∀ (u : ℝ) (g g' : C(PBall d (profR d), ℝ)),
        ∫⁻ z, ENNReal.ofReal (|phiRho ξ 2 u g z - phiRho ξ 2 u g' z| ^ r) ∂(markLaw D ρ 2) ≤
          ENNReal.ofReal (C * ‖g - g'‖ ^ θ * Real.exp (C * (‖g‖ + ‖g'‖)) *
            Real.exp (-(γ * u) - η * |u|)) := by
    intro r Cr hCr0 hCrC hr u g g'
    have hΦ : Measurable fun z : MarkSp d 2 => ENNReal.ofReal (|phiRho ξ 2 u g z - phiRho ξ 2 u g' z| ^ r) :=
      (((Prop92.measurable_phiRho_apply ξ 2 u g).sub
        (Prop92.measurable_phiRho_apply ξ 2 u g')).abs.pow_const r).ennreal_ofReal
    rw [Prop92.lintegral_markLaw_eq hD hρ.measurable 2 hW₀ hΦ]
    have hcongr : (fun ω => ENNReal.ofReal (|phiRho ξ 2 u g (markMap D ρ 2
        (fieldX LQGDimension.ExistAsm.stdP (ConformalDimension.Field.stdWN d) ω)) - phiRho ξ 2 u g' (markMap D ρ 2
        (fieldX LQGDimension.ExistAsm.stdP (ConformalDimension.Field.stdWN d) ω))| ^ r)) =ᵐ[LQGDimension.ExistAsm.stdP]
        fun ω => ENNReal.ofReal (|chiBar ρ 2 (D (addFun (fieldX LQGDimension.ExistAsm.stdP
          (ConformalDimension.Field.stdWN d) ω) (extendP profR_pos g))) 0 1 (Real.exp (ξ * u)) -
          chiBar ρ 2 (D (addFun (fieldX LQGDimension.ExistAsm.stdP
          (ConformalDimension.Field.stdWN d) ω) (extendP profR_pos g'))) 0 1 (Real.exp (ξ * u))| ^ r) := by
      filter_upwards [hev] with ω hω
      rw [hω u g, hω u g']
    rw [lintegral_congr_ae hcongr]
    refine (hr (extendP profR_pos g) (extendP profR_pos g') ‖g‖ ‖g'‖ ‖g - g'‖ (norm_nonneg g) (norm_nonneg g')
      (norm_nonneg _) (fun x hx => Prop92.abs_extendP_le g hx) (fun x hx => Prop92.abs_extendP_le g' hx)
      (fun x hx => Prop92.abs_extendP_sub_le g g' hx) _ (Real.exp_pos _)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hb := budget_nonneg (Δ := γ / ξ) (κ := pa.κ / 8) (Real.exp_pos (ξ * u))
    have h1 : budget (γ / ξ) (pa.κ / 8) (Real.exp (ξ * u)) ≤ Real.exp (-(γ * u) - η * |u|) :=
      hdecay (pa.κ / 8) le_rfl u
    have h2 : Real.exp (Cr * (‖g‖ + ‖g'‖)) ≤ Real.exp (C * (‖g‖ + ‖g'‖)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hCrC (by positivity))
    have h3 : 0 ≤ ‖g - g'‖ ^ θ := Real.rpow_nonneg (norm_nonneg _) _
    gcongr
  refine ⟨η, θ, C, p', hη0, hθ0, hC0, hp'1, ⟨measurable_phiRho ξ 2, ?_, ?_⟩,
    ⟨measurable_phiRho ξ 2, ?_, ?_⟩⟩
  · exact hbound 1 C₁ hC₁ (by rw [hC]; linarith) h₁
  · exact hlip 1 C₃ hC₃ (by rw [hC]; linarith) h₃
  · exact hbound p' C₂ hC₂ (by rw [hC]; linarith) h₂
  · exact hlip p' C₄ hC₄ (by rw [hC]; linarith) h₄

end BToll

end CriticalCase.MK.Crit
