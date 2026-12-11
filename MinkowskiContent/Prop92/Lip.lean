import MinkowskiContent.Prop92.Main

/-!
# Proposition 9.2′ (packet MB-4): continuity under Weyl perturbations ((9.8))

Blueprint B §5.5 (b), **Proposition 5.5 ((9.8))**: for deterministic continuous `g, g'` with `|g| ≤ L`, `|g'| ≤ L'`
and `|g − g'| ≤ ϑ` on `3A`, and every `R ∈ [1, P]`,

`E|χ̄_ε(g) − χ̄_ε(g')|^R ≤ C ϑ^θ e^{C(L + L')} ε^{−Δ} min{ε^{κ/2}, ε^{−κ/2}}`.

*Proof.* For `ϑ ≤ 1`, the deterministic (9.9) (`abs_chiBar_sub_le` with the a.s. Weyl comparison of counts) gives
`D := |χ̄_ε(g) − χ̄_ε(g')| ≤ K ϑ (U_g + U_{g'})(vl e^{-ξ} ε) =: X`, and always `D ≤ |χ̄_ε(g)| + |χ̄_ε(g')| =: Y`.
Large radii: `E D^R ≤ E X^R ≲ ϑ^R ε^{−p₁}`. Small radii: Hölder (9.6), `E D^R ≤ (E X^R)^θ (E Y^R)^{1−θ}`, with
`E Y^R ≲ ε^{−(Δ−κ)}` (Proposition 9.2′) and `θ p₁ + (1−θ)(Δ − κ) ≤ Δ − κ/2` (`Params.hθ`). For `ϑ ≥ 1`: `D ≤ Y`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace MinkowskiContent.Prop92

open HigherDimLQGMetric (DistRd ContMetric IsStrongExpMetric addFun diamIn)
open HigherDimLFPP (Rd WN IsWhiteNoise)
open MinkowskiContent.Endgame (cube tripleCube internalCoverNum)
open MinkowskiContent.Boundary (descIdx descCorner)
open MinkowskiContent.Cube (tcount scount vbar chiBar IsRadDensity)
open MinkowskiContent.Scale (cubeExcess)
open MinkowskiContent.Field (fieldX)
open MinkowskiContent.Coarse (chi)

variable {d : ℕ}

/-- Real bookkeeping of the interpolation:
`(K_A ϑ^R E ε^{−p})^θ (K_B E ε^{−e})^{1−θ} ≤ K_A^θ K_B^{1−θ} ϑ^θ E ε^{−F}`
(`ϑ, ε ≤ 1`, `R ≥ 1`, `θ ∈ (0, 1)`, `E ≥ 0`, `θ p + (1−θ) e ≤ F`). -/
theorem interp_real {KA KB ϑ R θ E ε p e F : ℝ} (hKA : 0 ≤ KA) (hKB : 0 ≤ KB) (hϑ : 0 ≤ ϑ) (hϑ1 : ϑ ≤ 1)
    (hR : 1 ≤ R) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hE : 0 ≤ E) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hexp : θ * p + (1 - θ) * e ≤ F) :
    (KA * ϑ ^ R * E * ε ^ (-p)) ^ θ * (KB * E * ε ^ (-e)) ^ (1 - θ) ≤
      (KA ^ θ * KB ^ (1 - θ)) * ϑ ^ θ * E * ε ^ (-F) := by
  have h1θ : 0 ≤ 1 - θ := by linarith
  have hϑR : 0 ≤ ϑ ^ R := Real.rpow_nonneg hϑ _
  have hεp : 0 ≤ ε ^ (-p) := Real.rpow_nonneg hε.le _
  have hεe : 0 ≤ ε ^ (-e) := Real.rpow_nonneg hε.le _
  rw [Real.mul_rpow (by positivity) hεp, Real.mul_rpow (by positivity) hE, Real.mul_rpow hKA hϑR,
    Real.mul_rpow (by positivity) hεe, Real.mul_rpow hKB hE, ← Real.rpow_mul hϑ, ← Real.rpow_mul hε.le,
    ← Real.rpow_mul hε.le]
  have hϑ' : ϑ ^ (R * θ) ≤ ϑ ^ θ := Real.rpow_le_rpow_of_exponent_ge' hϑ hϑ1 hθ0.le (by nlinarith)
  have hEE : E ^ θ * E ^ (1 - θ) = E := by
    rw [← Real.rpow_add' hE (by linarith), add_sub_cancel, Real.rpow_one]
  have hεx : ε ^ (-p * θ) * ε ^ (-e * (1 - θ)) ≤ ε ^ (-F) := by
    rw [← Real.rpow_add hε]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε1 (by linarith)
  have hKA' : 0 ≤ KA ^ θ := Real.rpow_nonneg hKA _
  have hKB' : 0 ≤ KB ^ (1 - θ) := Real.rpow_nonneg hKB _
  calc KA ^ θ * ϑ ^ (R * θ) * E ^ θ * ε ^ (-p * θ) * (KB ^ (1 - θ) * E ^ (1 - θ) * ε ^ (-e * (1 - θ)))
      = (KA ^ θ * KB ^ (1 - θ)) * ϑ ^ (R * θ) * (E ^ θ * E ^ (1 - θ)) *
          (ε ^ (-p * θ) * ε ^ (-e * (1 - θ))) := by ring
    _ ≤ (KA ^ θ * KB ^ (1 - θ)) * ϑ ^ θ * E * ε ^ (-F) := by rw [hEE]; gcongr

/-- `E (f₁ + f₂)^R ≤ 2^{R−1} (E f₁^R + E f₂^R)` (`R ≥ 1`, `f₁` a.e.-measurable). -/
theorem lintegral_add_rpow_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f₁ f₂ : Ω → ℝ≥0∞}
    (h₁ : AEMeasurable f₁ P) {R : ℝ} (hR : 1 ≤ R) :
    ∫⁻ ω, (f₁ ω + f₂ ω) ^ R ∂P ≤ 2 ^ (R - 1) * (∫⁻ ω, f₁ ω ^ R ∂P + ∫⁻ ω, f₂ ω ^ R ∂P) := by
  calc ∫⁻ ω, (f₁ ω + f₂ ω) ^ R ∂P ≤ ∫⁻ ω, 2 ^ (R - 1) * (f₁ ω ^ R + f₂ ω ^ R) ∂P :=
        lintegral_mono fun ω => ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hR
    _ = _ := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top),
          lintegral_add_left' (h₁.pow_const R)]

theorem two_rpow_eq_two_rpow_sub_one_mul (R : ℝ) : (2 : ℝ) ^ R = 2 ^ (R - 1) * 2 := by
  rw [← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0), sub_add_cancel]

/-- **The interpolation step of (9.8), abstractly.** Random variables `χ₁, χ₂` (the tolls for `g`, `g'`) with
`E|χᵢ|^R ≤ K_Y E budget(κ)`, a random `S'` with `E S'^R ≤ K_X E ε^{−p}` (`p ≥ Δ + κ`) and, when `ϑ ≤ 1`,
`|χ₁ − χ₂| ≤ K ϑ S'` a.s. Then `E|χ₁ − χ₂|^R ≤ C_fin E ϑ^θ budget(κ/2)`, with
`C_fin = 2^R K_Y + K^R K_X + (K^R K_X)^θ (2^R K_Y)^{1−θ}`, provided `θ p + (1−θ)(Δ − κ) ≤ Δ − κ/2`. -/
theorem lip_abstract {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {χ₁ χ₂ : Ω → ℝ} {S' : Ω → ℝ≥0∞}
    (hm₁ : AEMeasurable (fun ω => ENNReal.ofReal |χ₁ ω|) P) (hm₂ : AEMeasurable (fun ω => ENNReal.ofReal |χ₂ ω|) P)
    (hmS : AEMeasurable S' P) {R θ ϑ ε Δ κ p K KX KY E : ℝ} (hR : 1 ≤ R) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hϑ : 0 ≤ ϑ) (hε : 0 < ε) (hκ : 0 < κ) (hK : 0 ≤ K) (hKX : 0 ≤ KX) (hKY : 0 ≤ KY) (hE : 0 ≤ E)
    (hpΔ : Δ + κ ≤ p) (hexp : θ * p + (1 - θ) * (Δ - κ) ≤ Δ - κ / 2)
    (hY₁ : ∫⁻ ω, ENNReal.ofReal |χ₁ ω| ^ R ∂P ≤ ENNReal.ofReal (KY * E * budget Δ κ ε))
    (hY₂ : ∫⁻ ω, ENNReal.ofReal |χ₂ ω| ^ R ∂P ≤ ENNReal.ofReal (KY * E * budget Δ κ ε))
    (hX : ∫⁻ ω, S' ω ^ R ∂P ≤ ENNReal.ofReal (KX * E * ε ^ (-p)))
    (hDX : ϑ ≤ 1 → ∀ᵐ ω ∂P, ENNReal.ofReal |χ₁ ω - χ₂ ω| ≤ ENNReal.ofReal (K * ϑ) * S' ω) :
    ∫⁻ ω, ENNReal.ofReal (|χ₁ ω - χ₂ ω| ^ R) ∂P ≤
      ENNReal.ofReal ((2 ^ R * KY + K ^ R * KX + (K ^ R * KX) ^ θ * (2 ^ R * KY) ^ (1 - θ)) * E * ϑ ^ θ *
        budget Δ (κ / 2) ε) := by
  have hR0 : 0 ≤ R := by linarith
  have hb := budget_nonneg (Δ := Δ) (κ := κ) hε
  have hb2 := budget_nonneg (Δ := Δ) (κ := κ / 2) hε
  have hbb : budget Δ κ ε ≤ budget Δ (κ / 2) ε := budget_anti hε (by positivity) (by linarith)
  have h2R : (0 : ℝ) ≤ 2 ^ R := by positivity
  have hKR : 0 ≤ K ^ R := Real.rpow_nonneg hK _
  have hmix : 0 ≤ (K ^ R * KX) ^ θ * (2 ^ R * KY) ^ (1 - θ) :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _)
  set Cf : ℝ := 2 ^ R * KY + K ^ R * KX + (K ^ R * KX) ^ θ * (2 ^ R * KY) ^ (1 - θ) with hCf
  have hconv : ∀ ω, ENNReal.ofReal (|χ₁ ω - χ₂ ω| ^ R) = ENNReal.ofReal |χ₁ ω - χ₂ ω| ^ R :=
    fun ω => (ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hR0).symm
  simp only [hconv]
  -- `Y = |χ₁| + |χ₂|`
  have hDY : ∀ ω, ENNReal.ofReal |χ₁ ω - χ₂ ω| ≤ ENNReal.ofReal |χ₁ ω| + ENNReal.ofReal |χ₂ ω| := fun ω =>
    (ENNReal.ofReal_le_ofReal (abs_sub _ _)).trans ENNReal.ofReal_add_le
  have hY : ∫⁻ ω, (ENNReal.ofReal |χ₁ ω| + ENNReal.ofReal |χ₂ ω|) ^ R ∂P ≤
      ENNReal.ofReal (2 ^ R * KY * E * budget Δ κ ε) := by
    refine (lintegral_add_rpow_le hm₁ hR).trans ?_
    calc 2 ^ (R - 1) * (∫⁻ ω, ENNReal.ofReal |χ₁ ω| ^ R ∂P + ∫⁻ ω, ENNReal.ofReal |χ₂ ω| ^ R ∂P)
        ≤ 2 ^ (R - 1) * (ENNReal.ofReal (KY * E * budget Δ κ ε) + ENNReal.ofReal (KY * E * budget Δ κ ε)) := by
          gcongr
      _ = _ := by
          rw [two_rpow_eq_ofReal, ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity), two_rpow_eq_two_rpow_sub_one_mul R]
          congr 1
          ring
  rcases le_or_gt ϑ 1 with hϑ1 | hϑ1
  · have hEX : ∫⁻ ω, (ENNReal.ofReal (K * ϑ) * S' ω) ^ R ∂P ≤ ENNReal.ofReal (K ^ R * KX * ϑ ^ R * E * ε ^ (-p)) := by
      simp only [ENNReal.mul_rpow_of_nonneg _ _ hR0]
      rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hR0 ENNReal.ofReal_ne_top)]
      refine (mul_le_mul_right hX _).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hR0, ← ENNReal.ofReal_mul (by positivity),
        Real.mul_rpow hK hϑ]
      congr 1
      ring
    rcases le_total ε 1 with hε1 | hε1
    · -- small radii: Hölder (9.6)
      have hmX : AEMeasurable (fun ω => ENNReal.ofReal (K * ϑ) * S' ω) P := hmS.const_mul _
      have hH := lintegral_rpow_le_of_le_min hmX (hm₁.add hm₂) hθ0 hθ1 hR0 (hDX hϑ1) (ae_of_all _ hDY)
      have hbκ : budget Δ κ ε = ε ^ (-(Δ - κ)) := budget_of_le_one hε hε1 hκ.le
      have hbκ2 : budget Δ (κ / 2) ε = ε ^ (-(Δ - κ / 2)) := budget_of_le_one hε hε1 (by positivity)
      refine hH.trans ?_
      have h1 := ENNReal.rpow_le_rpow hEX hθ0.le
      have h2 := ENNReal.rpow_le_rpow (hY.trans (le_of_eq (by rw [hbκ]))) (by linarith : 0 ≤ 1 - θ)
      refine (mul_le_mul' h1 h2).trans ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hθ0.le,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hint := interp_real (KA := K ^ R * KX) (KB := 2 ^ R * KY) (F := Δ - κ / 2) (by positivity)
        (by positivity) hϑ hϑ1 hR hθ0 hθ1 hE hε hε1 hexp
      refine hint.trans ?_
      rw [hbκ2]
      have hϑθ : 0 ≤ ϑ ^ θ := Real.rpow_nonneg hϑ _
      have hεF : 0 ≤ ε ^ (-(Δ - κ / 2)) := Real.rpow_nonneg hε.le _
      have hle : (K ^ R * KX) ^ θ * (2 ^ R * KY) ^ (1 - θ) ≤ Cf := by
        rw [hCf]; have := mul_nonneg h2R hKY; have := mul_nonneg hKR hKX; linarith
      calc (K ^ R * KX) ^ θ * (2 ^ R * KY) ^ (1 - θ) * ϑ ^ θ * E * ε ^ (-(Δ - κ / 2))
          ≤ Cf * ϑ ^ θ * E * ε ^ (-(Δ - κ / 2)) := by gcongr
        _ = Cf * E * ϑ ^ θ * ε ^ (-(Δ - κ / 2)) := by ring
    · -- large radii: `D ≤ X`
      have hbκ2 : budget Δ (κ / 2) ε = ε ^ (-(Δ + κ / 2)) := budget_of_one_le hε1 (by positivity)
      calc ∫⁻ ω, ENNReal.ofReal |χ₁ ω - χ₂ ω| ^ R ∂P
          ≤ ∫⁻ ω, (ENNReal.ofReal (K * ϑ) * S' ω) ^ R ∂P :=
            lintegral_mono_ae ((hDX hϑ1).mono fun ω h => ENNReal.rpow_le_rpow h hR0)
        _ ≤ ENNReal.ofReal (K ^ R * KX * ϑ ^ R * E * ε ^ (-p)) := hEX
        _ ≤ ENNReal.ofReal (Cf * E * ϑ ^ θ * budget Δ (κ / 2) ε) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [hbκ2]
            have hϑR : ϑ ^ R ≤ ϑ ^ θ := Real.rpow_le_rpow_of_exponent_ge' hϑ hϑ1 hθ0.le (by linarith)
            have hεp : ε ^ (-p) ≤ ε ^ (-(Δ + κ / 2)) := Real.rpow_le_rpow_of_exponent_le hε1 (by linarith)
            have hle : K ^ R * KX ≤ Cf := by rw [hCf]; have := mul_nonneg h2R hKY; linarith
            have h1 : 0 ≤ ϑ ^ R := Real.rpow_nonneg hϑ _
            have h2 : 0 ≤ ε ^ (-p) := Real.rpow_nonneg hε.le _
            calc K ^ R * KX * ϑ ^ R * E * ε ^ (-p) ≤ Cf * ϑ ^ θ * E * ε ^ (-(Δ + κ / 2)) := by gcongr
              _ = _ := by ring
  · -- `ϑ > 1`: `D ≤ Y`
    calc ∫⁻ ω, ENNReal.ofReal |χ₁ ω - χ₂ ω| ^ R ∂P
        ≤ ∫⁻ ω, (ENNReal.ofReal |χ₁ ω| + ENNReal.ofReal |χ₂ ω|) ^ R ∂P :=
          lintegral_mono fun ω => ENNReal.rpow_le_rpow (hDY ω) hR0
      _ ≤ ENNReal.ofReal (2 ^ R * KY * E * budget Δ κ ε) := hY
      _ ≤ ENNReal.ofReal (Cf * E * ϑ ^ θ * budget Δ (κ / 2) ε) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hϑθ : 1 ≤ ϑ ^ θ := Real.one_le_rpow hϑ1.le hθ0.le
          have hle : 2 ^ R * KY ≤ Cf := by rw [hCf]; have := mul_nonneg hKR hKX; linarith
          calc 2 ^ R * KY * E * budget Δ κ ε ≤ Cf * E * 1 * budget Δ (κ / 2) ε := by
                rw [mul_one]; gcongr
            _ ≤ Cf * E * ϑ ^ θ * budget Δ (κ / 2) ε := by gcongr

section Field

variable [NeZero d] {γ ξ : ℝ} {D : DistRd d → ContMetric d}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- The two-perturbation Weyl bound of (9.9) for `D_{X+g}`, `D_{X+g'}` (a.s.): if `|g − g'| ≤ ϑ ≤ 1` on `3A`, then
`|χ̄_ε(g) − χ̄_ε(g')| ≤ K_ρ ξ vu ϑ (U_g(vl e^{-ξ} ε) + U_{g'}(vl e^{-ξ} ε))`. -/
theorem ae_abs_chiBar_sub_le (hξ : 0 < ξ) (hD : IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D)
    (hW : IsWhiteNoise P W) {m : ℕ} (hm : 1 ≤ m) {ρ : ℝ → ℝ} {vl vu : ℝ} (hρ : IsRadDensity ρ vl vu) {Kρ : ℝ}
    (hKρ0 : 0 ≤ Kρ) (hKρ : ∀ a, 0 ≤ a → a ≤ ξ → ∀ w, |Real.exp a * ρ (Real.exp a * w) - ρ w| ≤ Kρ * a)
    (g g' : C(Rd d, ℝ)) {ϑ : ℝ} (hϑ : 0 ≤ ϑ) (hϑ1 : ϑ ≤ 1)
    (hgg' : ∀ x ∈ tripleCube (0 : Fin d → ℝ) 1, |g x - g' x| ≤ ϑ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ENNReal.ofReal |chiBar ρ m (D (addFun (fieldX P W ω) g)) 0 1 ε -
        chiBar ρ m (D (addFun (fieldX P W ω) g')) 0 1 ε| ≤
      ENNReal.ofReal (Kρ * ξ * vu * ϑ) * (uSum m (D (addFun (fieldX P W ω) g)) (vl * Real.exp (-ξ) * ε) +
        uSum m (D (addFun (fieldX P W ω) g')) (vl * Real.exp (-ξ) * ε)) := by
  have ha0 : 0 ≤ ξ * ϑ := mul_nonneg hξ.le hϑ
  have haξ : ξ * ϑ ≤ ξ := mul_le_of_le_one_right hξ.le hϑ1
  filter_upwards [ae_isLength_addFun hD hW, ae_tcount_addFun_le hD hW] with ω hL hW'
  have h12 : ∀ (c : Fin d → ℝ) (s : ℝ), 0 < s → tripleCube c s ⊆ tripleCube 0 1 → ∀ r,
      tcount (D (addFun (fieldX P W ω) g)) c s r ≤
        tcount (D (addFun (fieldX P W ω) g')) c s (r / Real.exp (ξ * ϑ)) :=
    fun c s hs hcs r => hW' g' g (ξ * ϑ) c s hs (fun x hx => by
      have h1 := hgg' x (hcs hx)
      have h2 : g x - g' x ≤ ϑ := (le_abs_self _).trans h1
      have h3 := mul_le_mul_of_nonneg_left h2 hξ.le
      linarith) r
  have h21 : ∀ (c : Fin d → ℝ) (s : ℝ), 0 < s → tripleCube c s ⊆ tripleCube 0 1 → ∀ r,
      tcount (D (addFun (fieldX P W ω) g')) c s r ≤
        tcount (D (addFun (fieldX P W ω) g)) c s (r / Real.exp (ξ * ϑ)) :=
    fun c s hs hcs r => hW' g g' (ξ * ϑ) c s hs (fun x hx => by
      have h1 := hgg' x (hcs hx)
      have h2 : g' x - g x ≤ ϑ := by rw [abs_le] at h1; linarith
      have h3 := mul_le_mul_of_nonneg_left h2 hξ.le
      linarith) r
  refine (abs_chiBar_sub_le hρ hKρ0 ha0 (hKρ _ ha0 haξ) hm (hL g) (hL g') hε h12 h21).trans ?_
  have hr : vl * Real.exp (-ξ) * ε ≤ vl * Real.exp (-(ξ * ϑ)) * ε := by
    have := hρ.pos
    gcongr
  rw [show Kρ * (ξ * ϑ) * vu = Kρ * ξ * vu * ϑ by ring]
  gcongr <;> exact uSum_anti m _ hr

/-- **Weyl continuity of the smoothed toll ((9.8))**, every `R ∈ [1, P]`: for deterministic continuous `g, g'` with
`|g| ≤ L`, `|g'| ≤ L'`, `|g − g'| ≤ ϑ` on `3A`,
`E|χ̄_ε(g) − χ̄_ε(g')|^R ≤ C ϑ^θ e^{C(L+L')} ε^{−Δ} min{ε^{κ/2}, ε^{−κ/2}}`. -/
theorem lip_rpow (hd : 2 ≤ d) (hγ : 0 < γ) (hξ : 0 < ξ) (hD : IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D)
    (hW : IsWhiteNoise P W) {m : ℕ} (hm : 1 ≤ m) {Pc CT : ℝ} (hCT : 0 ≤ CT) (hT : TollBoundAt P W D m Pc CT)
    (pa : Params d γ ξ Pc) {ρ : ℝ → ℝ} {vl vu : ℝ} (hρ : IsRadDensity ρ vl vu) {R : ℝ} (hR : 1 ≤ R)
    (hRP : R ≤ pa.P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g g' : C(Rd d, ℝ)) (L L' ϑ : ℝ), 0 ≤ L → 0 ≤ L' → 0 ≤ ϑ →
      (∀ x ∈ tripleCube (0 : Fin d → ℝ) 1, |g x| ≤ L) → (∀ x ∈ tripleCube (0 : Fin d → ℝ) 1, |g' x| ≤ L') →
      (∀ x ∈ tripleCube (0 : Fin d → ℝ) 1, |g x - g' x| ≤ ϑ) → ∀ ε : ℝ, 0 < ε →
        ∫⁻ ω, ENNReal.ofReal (|chiBar ρ m (D (addFun (fieldX P W ω) g)) 0 1 ε -
          chiBar ρ m (D (addFun (fieldX P W ω) g')) 0 1 ε| ^ R) ∂P ≤
        ENNReal.ofReal (C * ϑ ^ pa.θ * Real.exp (C * (L + L')) * budget (γ / ξ) (pa.κ / 2) ε) := by
  have hR0 : 0 ≤ R := by linarith
  have hp₁0 := pa.p₁_pos hγ hξ
  have hχ₁R : (d : ℝ) * R < chi ξ ((d : ℝ) / γ + γ / 2) pa.p₁ :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hRP (Nat.cast_nonneg d)) pa.hχ₁
  obtain ⟨C₀, hC₀, h₀⟩ := prop92_rpow hd hγ hξ hD hW hm hCT hT pa hρ hR hRP
  obtain ⟨CU, hCU0, hCU⟩ := lintegral_uSum_rpow_le hd hξ hD hW hm hR hp₁0 hχ₁R
  obtain ⟨Kρ, hKρ0, hKρ⟩ := exists_abs_rho_scale_le hρ ξ
  have hvl := hρ.pos
  have hvu : 0 < vu := hρ.pos.trans_le hρ.le
  have hc'0 : 0 < vl * Real.exp (-ξ) := by positivity
  have hθ0 := pa.hθ0
  have hθ1 := pa.hθ1
  set K : ℝ := Kρ * ξ * vu with hK
  have hK0 : 0 ≤ K := by positivity
  set KX : ℝ := 2 ^ R * CU * (vl * Real.exp (-ξ)) ^ (-pa.p₁) with hKX
  have hKX0 : 0 ≤ KX := by positivity
  set Cs : ℝ := C₀ + pa.p₁ * ξ with hCs
  have hpξ0 : 0 ≤ pa.p₁ * ξ := by positivity
  set Cf : ℝ := 2 ^ R * C₀ + K ^ R * KX + (K ^ R * KX) ^ pa.θ * (2 ^ R * C₀) ^ (1 - pa.θ) with hCf
  have hCf0 : 0 ≤ Cf := by
    have := mul_nonneg (Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg hK0 R) hKX0) pa.θ)
      (Real.rpow_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ R) hC₀) (1 - pa.θ))
    have := mul_nonneg (Real.rpow_nonneg hK0 R) hKX0
    have := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ R) hC₀
    rw [hCf]; linarith
  refine ⟨Cf + Cs, by positivity, fun g g' L L' ϑ hL hL' hϑ hg hg' hgg' ε hε => ?_⟩
  set E : ℝ := Real.exp (Cs * (L + L')) with hE
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hS0 : 0 ≤ L + L' := by linarith
  have hconv : ∀ x : ℝ, ENNReal.ofReal (|x| ^ R) = ENNReal.ofReal |x| ^ R :=
    fun x => (ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hR0).symm
  have hYg : ∀ (h : C(Rd d, ℝ)) (Lh : ℝ), 0 ≤ Lh → Lh ≤ L + L' →
      (∀ x ∈ tripleCube (0 : Fin d → ℝ) 1, |h x| ≤ Lh) →
      ∫⁻ ω, ENNReal.ofReal |chiBar ρ m (D (addFun (fieldX P W ω) h)) 0 1 ε| ^ R ∂P ≤
        ENNReal.ofReal (C₀ * E * budget (γ / ξ) pa.κ ε) := by
    intro h Lh hLh hLhS hh
    have h1 := h₀ h Lh hLh hh ε hε
    simp only [hconv] at h1
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    have hb := budget_nonneg (Δ := γ / ξ) (κ := pa.κ) hε
    have he : Real.exp (C₀ * Lh) ≤ E := by
      rw [hE]
      refine Real.exp_le_exp.2 ?_
      calc C₀ * Lh ≤ C₀ * (L + L') := mul_le_mul_of_nonneg_left hLhS hC₀
        _ ≤ Cs * (L + L') := mul_le_mul_of_nonneg_right (by rw [hCs]; linarith) hS0
    gcongr
  have hmS1 := aemeasurable_uSum hD hW hm g (vl * Real.exp (-ξ) * ε) (P := P)
  have hX : ∫⁻ ω, (uSum m (D (addFun (fieldX P W ω) g)) (vl * Real.exp (-ξ) * ε) +
      uSum m (D (addFun (fieldX P W ω) g')) (vl * Real.exp (-ξ) * ε)) ^ R ∂P ≤
      ENNReal.ofReal (KX * E * ε ^ (-pa.p₁)) := by
    refine (lintegral_add_rpow_le hmS1 hR).trans ?_
    have hU : ∀ (h : C(Rd d, ℝ)) (Lh : ℝ), 0 ≤ Lh → Lh ≤ L + L' →
        (∀ x ∈ tripleCube (0 : Fin d → ℝ) 1, |h x| ≤ Lh) →
        ∫⁻ ω, uSum m (D (addFun (fieldX P W ω) h)) (vl * Real.exp (-ξ) * ε) ^ R ∂P ≤
          ENNReal.ofReal (CU * E * (vl * Real.exp (-ξ) * ε) ^ (-pa.p₁)) := by
      intro h Lh hLh hLhS hh
      refine (hCU h Lh hLh hh _ (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
      have he : Real.exp (pa.p₁ * ξ * Lh) ≤ E := by
        rw [hE]
        refine Real.exp_le_exp.2 ?_
        calc pa.p₁ * ξ * Lh ≤ pa.p₁ * ξ * (L + L') := mul_le_mul_of_nonneg_left hLhS hpξ0
          _ ≤ Cs * (L + L') := mul_le_mul_of_nonneg_right (by rw [hCs]; linarith) hS0
      have : 0 ≤ (vl * Real.exp (-ξ) * ε) ^ (-pa.p₁) := Real.rpow_nonneg (by positivity) _
      gcongr
    calc 2 ^ (R - 1) * (∫⁻ ω, uSum m (D (addFun (fieldX P W ω) g)) (vl * Real.exp (-ξ) * ε) ^ R ∂P +
          ∫⁻ ω, uSum m (D (addFun (fieldX P W ω) g')) (vl * Real.exp (-ξ) * ε) ^ R ∂P)
        ≤ 2 ^ (R - 1) * (ENNReal.ofReal (CU * E * (vl * Real.exp (-ξ) * ε) ^ (-pa.p₁)) +
            ENNReal.ofReal (CU * E * (vl * Real.exp (-ξ) * ε) ^ (-pa.p₁))) := by
          gcongr
          · exact hU g L hL (by linarith) hg
          · exact hU g' L' hL' (by linarith) hg'
      _ = ENNReal.ofReal (KX * E * ε ^ (-pa.p₁)) := by
          rw [two_rpow_eq_ofReal, ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow hc'0.le hε.le]
          congr 1
          rw [hKX, two_rpow_eq_two_rpow_sub_one_mul R]
          ring
  have hmain := lip_abstract (χ₁ := fun ω => chiBar ρ m (D (addFun (fieldX P W ω) g)) 0 1 ε)
    (χ₂ := fun ω => chiBar ρ m (D (addFun (fieldX P W ω) g')) 0 1 ε)
    (S' := fun ω => uSum m (D (addFun (fieldX P W ω) g)) (vl * Real.exp (-ξ) * ε) +
      uSum m (D (addFun (fieldX P W ω) g')) (vl * Real.exp (-ξ) * ε))
    (aemeasurable_chiBar hD hW hρ hm g ε).abs.ennreal_ofReal
    (aemeasurable_chiBar hD hW hρ hm g' ε).abs.ennreal_ofReal
    (hmS1.add (aemeasurable_uSum hD hW hm g' _)) hR hθ0 hθ1 hϑ hε pa.hκ0 hK0 hKX0 hC₀ hE0
    (p := pa.p₁) (Δ := γ / ξ) (by linarith [pa.hκ₁]) (by linarith [pa.hθ])
    (hYg g L hL (by linarith) hg) (hYg g' L' hL' (by linarith) hg') hX
    (fun hϑ1 => ae_abs_chiBar_sub_le hξ hD hW hm hρ hKρ0 hKρ g g' hϑ hϑ1 hgg' hε)
  refine hmain.trans (ENNReal.ofReal_le_ofReal ?_)
  have hb2 := budget_nonneg (Δ := γ / ξ) (κ := pa.κ / 2) hε
  have hϑθ : 0 ≤ ϑ ^ pa.θ := Real.rpow_nonneg hϑ _
  have hE' : E ≤ Real.exp ((Cf + Cs) * (L + L')) := by
    rw [hE]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) hS0)
  calc Cf * E * ϑ ^ pa.θ * budget (γ / ξ) (pa.κ / 2) ε
      ≤ (Cf + Cs) * Real.exp ((Cf + Cs) * (L + L')) * ϑ ^ pa.θ * budget (γ / ξ) (pa.κ / 2) ε := by
        gcongr
        linarith
    _ = _ := by ring

end Field

end MinkowskiContent.Prop92
