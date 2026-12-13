import MinkowskiContent.CoarseOcc.Assembly

/-!
# The retained window at δ = 0: envelopes of `ψ_L` (packet CO-M)

Source: [MK] = `source/minkowski-content-2026-11-24.pdf`, §12, proof of Theorem 12.1 ("The retained window",
l. 1866–1880). Packet CO-M of `planning/PACKETS-MK.md`; graph node `MK:thm12.1#psi-envelopes` of
`planning/graph/MK/DEPGRAPH.md`.

The subcritical library proves the envelope of the window characteristic `ψ_L(v, ((β, g), z)) = e^{dL} φ(v + QL − β, g, z)`
(`MinkowskiContent.CoarseOcc.lintegral_psiW_rpow_le`, `isEnvelope_psiW`) under `IsParam d γ δ Q`, which requires `δ > 0`.
The proofs only use `δ ≥ 0`, `Q = γ + δ` and `γQ = d + γ²/2`. Here they are restated with exactly these three hypotheses
(`lintegral_psiW_rpow_le_of`, `isEnvelope_psiW_of`) and specialized to the critical point `δ = 0`, `Q = γ`, `γ² = 2d`:

* **`CriticalCase.MK.Crit.isEnvelope_psiW_crit`** (packet headline) — `ψ_L` satisfies (11.2) against
  `ν^{(L)} = refPairLaw d ρ L ⊗ ν` with exponent `p`, rate `η₀` and `A₁ = K e^{2η₀²L}`, `A_p = K e^{(d(p−1) + 2η₀²)L}`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)
open MinkowskiContent.Profile (PBall ProfChar refPairLaw tiltPairLaw refIncr gWin stdP)
open MinkowskiContent.Occupation (IsEnvelope)
open MinkowskiContent.CoarseOcc (psiW exists_lintegral_exp_norm_gWin_le lintegral_exp_abs_refIncr_le rpow_le_add_rpow)

namespace CriticalCase.MK.CoarseOcc

variable {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵] {ρ : ℝ}

/-! ## The envelope computation with the three parameter facts -/

/-- **The envelope computation for `ψ_L`** (twin of `MinkowskiContent.CoarseOcc.lintegral_psiW_rpow_le` with the parameter
facts `0 ≤ δ`, `Q = γ + δ`, `γQ = d + γ²/2` in place of `IsParam`, which needs `δ > 0`): if
`∫‖φ(u, g, ·)‖ₑ^r dν ≤ C_r e^{C‖g‖}e^{−γu−η|u|}` then
`∫‖ψ_L(v, ·)‖ₑ^r dν^{(L)} ≤ C_r (K_g + 2) e^{(d(r−1) + η₀δ + 2η₀²)L} e^{−γv − η₀|v|}` (`0 ≤ η₀ ≤ η`, `L ≥ 0`). -/
theorem lintegral_psiW_rpow_le_of [NeZero d] {γ δ Q : ℝ} (hδ : 0 ≤ δ) (hQ : Q = γ + δ)
    (hd : γ * Q = d + γ ^ 2 / 2) {ν : Measure 𝒵} [SFinite ν]
    {φ : ℝ → C(PBall d ρ, ℝ) → 𝒵 → ℝ} (hφm : Measurable fun p : ℝ × C(PBall d ρ, ℝ) × 𝒵 => φ p.1 p.2.1 p.2.2)
    {r Cr C η Kg : ℝ} (hr : 0 ≤ r) (hCr : 0 ≤ Cr) (hKg0 : 0 ≤ Kg)
    (hKg : ∀ L : ℝ, 0 ≤ L →
      ∫⁻ ω, ENNReal.ofReal (Real.exp ((2 * C) * ‖gWin stdP (ConformalDimension.Field.stdWN d) ρ γ L ω‖)) ∂stdP ≤
        ENNReal.ofReal Kg)
    (hb : ∀ u g, ∫⁻ z, ‖φ u g z‖ₑ ^ r ∂ν ≤
      ENNReal.ofReal (Cr * Real.exp (C * ‖g‖) * Real.exp (-(γ * u) - η * |u|)))
    {η₀ : ℝ} (hη₀ : 0 ≤ η₀) (hη₀η : η₀ ≤ η) {L : ℝ} (hL : 0 ≤ L) (v : ℝ) :
    ∫⁻ q, ‖psiW d Q L φ v q‖ₑ ^ r ∂((refPairLaw d ρ L).prod ν) ≤
      ENNReal.ofReal (Cr * (Kg + 2) * Real.exp ((d * (r - 1) + η₀ * δ + 2 * η₀ ^ 2) * L) *
        Real.exp (-(γ * v) - η₀ * |v|)) := by
  set W₀ := ConformalDimension.Field.stdWN d
  -- the integrand as a function of the pair, after integrating out the mark
  set F : ℝ × C(PBall d ρ, ℝ) → ℝ≥0∞ := fun q1 =>
    ENNReal.ofReal (Real.exp (r * (d * L)) * Cr * Real.exp (-(γ * v) - γ * Q * L + γ ^ 2 * L / 2)) *
      ENNReal.ofReal (Real.exp (C * ‖q1.2‖) * Real.exp (-(η * |v + Q * L - q1.1|))) with hFdef
  have hFm : Measurable F :=
    measurable_const.mul ((Real.measurable_exp.comp (measurable_const.mul
      (continuous_norm.measurable.comp measurable_snd))).mul (Real.measurable_exp.comp
      ((measurable_const.mul ((measurable_const.sub measurable_fst).abs)).neg))).ennreal_ofReal
  have hψm : Measurable fun q : (ℝ × C(PBall d ρ, ℝ)) × 𝒵 => ‖psiW d Q L φ v q‖ₑ ^ r :=
    ((measurable_const.mul (hφm.comp (((measurable_const.sub measurable_fst.fst)).prodMk
      (measurable_fst.snd.prodMk measurable_snd)))).enorm).pow_const r
  calc ∫⁻ q, ‖psiW d Q L φ v q‖ₑ ^ r ∂((refPairLaw d ρ L).prod ν)
      = ∫⁻ q1, ∫⁻ z, ‖psiW d Q L φ v (q1, z)‖ₑ ^ r ∂ν ∂(refPairLaw d ρ L) :=
        lintegral_prod _ hψm.aemeasurable
    _ ≤ ∫⁻ q1, F q1 * ENNReal.ofReal (Real.exp (γ * q1.1 - γ ^ 2 * L / 2)) ∂(refPairLaw d ρ L) := by
        refine lintegral_mono fun q1 => ?_
        have e : ∀ z, ‖psiW d Q L φ v (q1, z)‖ₑ ^ r =
            ENNReal.ofReal (Real.exp (r * (d * L))) * ‖φ (v + Q * L - q1.1) q1.2 z‖ₑ ^ r := fun z => by
          rw [psiW, enorm_mul, Real.enorm_of_nonneg (Real.exp_pos _).le, ENNReal.mul_rpow_of_nonneg _ _ hr,
            ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hr, ← Real.exp_mul, mul_comm (d * L) r]
        simp_rw [e]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine (mul_le_mul' le_rfl (hb _ _)).trans (le_of_eq ?_)
        simp only [hFdef]
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have e1 : Real.exp (-(γ * (v + Q * L - q1.1)) - η * |v + Q * L - q1.1|) =
            Real.exp (-(γ * v) - γ * Q * L + γ ^ 2 * L / 2) * Real.exp (-(η * |v + Q * L - q1.1|)) *
              Real.exp (γ * q1.1 - γ ^ 2 * L / 2) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        rw [e1]
        ring
    _ = ∫⁻ q1, F q1 ∂(tiltPairLaw d ρ γ L) := MinkowskiContent.Profile.lintegral_tilt_refPairLaw ρ hL γ hFm
    _ = ∫⁻ ω, F (refIncr W₀ L ω + γ * L, gWin stdP W₀ ρ γ L ω) ∂stdP := by
        rw [tiltPairLaw, lintegral_map hFm (MinkowskiContent.Profile.measurable_tiltPair ρ γ L)]
        rfl
    _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (r * (d * L)) * Cr * Real.exp (-(γ * v) - γ * Q * L + γ ^ 2 * L / 2)) *
          (ENNReal.ofReal (Real.exp (-(η₀ * |v|)) * Real.exp (η₀ * δ * L)) *
            (ENNReal.ofReal (Real.exp ((2 * C) * ‖gWin stdP W₀ ρ γ L ω‖)) +
              ENNReal.ofReal (Real.exp ((2 * η₀) * |refIncr W₀ L ω|)))) ∂stdP := by
        refine lintegral_mono fun ω => mul_le_mul' le_rfl ?_
        set B := refIncr W₀ L ω
        set g := gWin stdP W₀ ρ γ L ω
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hQ' : v + Q * L - (B + γ * L) = v + δ * L - B := by rw [hQ]; ring
        simp only
        rw [hQ']
        -- `e^{−η|v + δL − B|} ≤ e^{−η₀|v|} e^{η₀δL} e^{η₀|B|}`
        have h1 : -(η * |v + δ * L - B|) ≤ -(η₀ * |v|) + η₀ * δ * L + η₀ * |B| := by
          have h2 : |v| ≤ |v + δ * L - B| + δ * L + |B| := by
            calc |v| = |(v + δ * L - B) + (-(δ * L)) + B| := by ring_nf
              _ ≤ |v + δ * L - B| + |-(δ * L)| + |B| := abs_add_three _ _ _
              _ = |v + δ * L - B| + δ * L + |B| := by
                  rw [abs_neg, abs_of_nonneg (mul_nonneg hδ hL)]
          have h3 : η₀ * |v + δ * L - B| ≤ η * |v + δ * L - B| :=
            mul_le_mul_of_nonneg_right hη₀η (abs_nonneg _)
          nlinarith [mul_le_mul_of_nonneg_left h2 hη₀]
        have h4 := MinkowskiContent.Profile.exp_add_le_exp_two_mul_add (C * ‖g‖) (η₀ * |B|)
        calc Real.exp (C * ‖g‖) * Real.exp (-(η * |v + δ * L - B|))
            ≤ Real.exp (C * ‖g‖) * (Real.exp (-(η₀ * |v|) + η₀ * δ * L) * Real.exp (η₀ * |B|)) := by
              refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
              rw [← Real.exp_add]
              exact Real.exp_le_exp.2 h1
          _ = Real.exp (-(η₀ * |v|)) * Real.exp (η₀ * δ * L) * Real.exp (C * ‖g‖ + η₀ * |B|) := by
              rw [Real.exp_add, Real.exp_add]; ring
          _ ≤ Real.exp (-(η₀ * |v|)) * Real.exp (η₀ * δ * L) *
                (Real.exp (2 * C * ‖g‖) + Real.exp (2 * η₀ * |B|)) := by
              refine mul_le_mul_of_nonneg_left (h4.trans (le_of_eq ?_)) (by positivity)
              ring_nf
    _ = ENNReal.ofReal (Real.exp (r * (d * L)) * Cr * Real.exp (-(γ * v) - γ * Q * L + γ ^ 2 * L / 2)) *
          (ENNReal.ofReal (Real.exp (-(η₀ * |v|)) * Real.exp (η₀ * δ * L)) *
            (∫⁻ ω, ENNReal.ofReal (Real.exp ((2 * C) * ‖gWin stdP W₀ ρ γ L ω‖)) ∂stdP +
              ∫⁻ ω, ENNReal.ofReal (Real.exp ((2 * η₀) * |refIncr W₀ L ω|)) ∂stdP)) := by
        have hm1 : Measurable fun ω =>
            ENNReal.ofReal (Real.exp ((2 * C) * ‖gWin stdP W₀ ρ γ L ω‖)) :=
          (Real.measurable_exp.comp (measurable_const.mul (continuous_norm.measurable.comp
            (MinkowskiContent.Profile.measurable_gWin ρ γ L)))).ennreal_ofReal
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_left hm1]
    _ ≤ ENNReal.ofReal (Real.exp (r * (d * L)) * Cr * Real.exp (-(γ * v) - γ * Q * L + γ ^ 2 * L / 2)) *
          (ENNReal.ofReal (Real.exp (-(η₀ * |v|)) * Real.exp (η₀ * δ * L)) *
            (ENNReal.ofReal Kg + 2 * ENNReal.ofReal (Real.exp (L * (2 * η₀) ^ 2 / 2)))) := by
        gcongr
        · exact hKg L hL
        · exact lintegral_exp_abs_refIncr_le hL _
    _ ≤ ENNReal.ofReal (Cr * (Kg + 2) * Real.exp ((d * (r - 1) + η₀ * δ + 2 * η₀ ^ 2) * L) *
          Real.exp (-(γ * v) - η₀ * |v|)) := by
        have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
        rw [h2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add hKg0 (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hd' : (d : ℝ) = γ * Q - γ ^ 2 / 2 := by linarith
        have e1 : Real.exp (r * (d * L)) * Real.exp (-(γ * v) - γ * Q * L + γ ^ 2 * L / 2) =
            Real.exp (d * (r - 1) * L) * Real.exp (-(γ * v)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; rw [hd']; ring
        have e2 : L * (2 * η₀) ^ 2 / 2 = 2 * η₀ ^ 2 * L := by ring
        rw [e2]
        have h3 : Kg + 2 * Real.exp (2 * η₀ ^ 2 * L) ≤ (Kg + 2) * Real.exp (2 * η₀ ^ 2 * L) := by
          have := Real.one_le_exp (by positivity : 0 ≤ 2 * η₀ ^ 2 * L)
          nlinarith
        calc Real.exp (r * (d * L)) * Cr * Real.exp (-(γ * v) - γ * Q * L + γ ^ 2 * L / 2) *
              (Real.exp (-(η₀ * |v|)) * Real.exp (η₀ * δ * L) * (Kg + 2 * Real.exp (2 * η₀ ^ 2 * L)))
            = Cr * (Real.exp (r * (d * L)) * Real.exp (-(γ * v) - γ * Q * L + γ ^ 2 * L / 2)) *
                (Real.exp (-(η₀ * |v|)) * Real.exp (η₀ * δ * L) * (Kg + 2 * Real.exp (2 * η₀ ^ 2 * L))) := by ring
          _ ≤ Cr * (Real.exp (d * (r - 1) * L) * Real.exp (-(γ * v))) *
                (Real.exp (-(η₀ * |v|)) * Real.exp (η₀ * δ * L) * ((Kg + 2) * Real.exp (2 * η₀ ^ 2 * L))) := by
              rw [e1]; gcongr
          _ = Cr * (Kg + 2) * (Real.exp (d * (r - 1) * L) * Real.exp (η₀ * δ * L) * Real.exp (2 * η₀ ^ 2 * L)) *
                (Real.exp (-(γ * v)) * Real.exp (-(η₀ * |v|))) := by ring
          _ = Cr * (Kg + 2) * Real.exp ((d * (r - 1) + η₀ * δ + 2 * η₀ ^ 2) * L) *
                Real.exp (-(γ * v) - η₀ * |v|) := by
              rw [show ((d : ℝ) * (r - 1) + η₀ * δ + 2 * η₀ ^ 2) * L =
                  d * (r - 1) * L + η₀ * δ * L + 2 * η₀ ^ 2 * L by ring,
                show -(γ * v) - η₀ * |v| = -(γ * v) + -(η₀ * |v|) by ring]
              simp only [Real.exp_add]

/-- (12.1) at exponent `p ∈ [1, P']` from (12.1) at `1` and at `P'` (constant `2C`). -/
theorem profChar_lintegral_rpow_le {ν : Measure 𝒵} {φ : ℝ → C(PBall d ρ, ℝ) → 𝒵 → ℝ} {γ η κ C P' : ℝ}
    (hφ1 : ProfChar ν φ γ η κ C 1) (hφP : ProfChar ν φ γ η κ C P') {p : ℝ} (hp1 : 1 ≤ p) (hpP : p ≤ P')
    (hC : 0 ≤ C) (u : ℝ) (g : C(PBall d ρ, ℝ)) :
    ∫⁻ z, ‖φ u g z‖ₑ ^ p ∂ν ≤
      ENNReal.ofReal ((2 * C) * Real.exp (C * ‖g‖) * Real.exp (-(γ * u) - η * |u|)) := by
  have hP0 : 0 ≤ P' := by linarith
  have hm : Measurable fun z => ‖φ u g z‖ₑ := (hφ1.measurable_apply u g).enorm
  calc ∫⁻ z, ‖φ u g z‖ₑ ^ p ∂ν ≤ ∫⁻ z, (‖φ u g z‖ₑ ^ (1 : ℝ) + ‖φ u g z‖ₑ ^ P') ∂ν :=
        lintegral_mono fun z => by rw [ENNReal.rpow_one]; exact rpow_le_add_rpow hp1 hpP
    _ = ∫⁻ z, ‖φ u g z‖ₑ ^ (1 : ℝ) ∂ν + ∫⁻ z, ‖φ u g z‖ₑ ^ P' ∂ν :=
        lintegral_add_left (hm.pow_const _) _
    _ ≤ ENNReal.ofReal (C * Real.exp (C * ‖g‖) * Real.exp (-(γ * u) - η * |u|)) +
          ENNReal.ofReal (C * Real.exp (C * ‖g‖) * Real.exp (-(γ * u) - η * |u|)) := by
        refine add_le_add (le_trans (le_of_eq (lintegral_congr fun z => ?_)) (hφ1.bound u g))
          (le_trans (le_of_eq (lintegral_congr fun z => ?_)) (hφP.bound u g))
        · rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_one]
        · rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hP0]
    _ = ENNReal.ofReal ((2 * C) * Real.exp (C * ‖g‖) * Real.exp (-(γ * u) - η * |u|)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- (12.1) at exponent `1` in `‖·‖ₑ` form. -/
theorem profChar_lintegral_enorm_le {ν : Measure 𝒵} {φ : ℝ → C(PBall d ρ, ℝ) → 𝒵 → ℝ} {γ η κ C : ℝ}
    (hφ1 : ProfChar ν φ γ η κ C 1) (u : ℝ) (g : C(PBall d ρ, ℝ)) :
    ∫⁻ z, ‖φ u g z‖ₑ ^ (1 : ℝ) ∂ν ≤
      ENNReal.ofReal (C * Real.exp (C * ‖g‖) * Real.exp (-(γ * u) - η * |u|)) := by
  refine le_trans (le_of_eq (lintegral_congr fun z => ?_)) (hφ1.bound u g)
  rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_one]

/-- **The envelope (11.2) of the window characteristic** with the three parameter facts (twin of
`MinkowskiContent.CoarseOcc.isEnvelope_psiW`): for `1 ≤ p ≤ P'`, `0 ≤ η₀ ≤ η`, there is `K ≥ 0` with, for every `L ≥ 0`,
`ψ_L` satisfying (11.2) against `refPairLaw d ρ L ⊗ ν` with exponent `p`, rate `η₀`, `A₁ = K e^{(η₀δ + 2η₀²)L}` and
`A_p = K e^{(d(p−1) + η₀δ + 2η₀²)L}`. -/
theorem isEnvelope_psiW_of [NeZero d] {γ δ Q : ℝ} (hδ : 0 ≤ δ) (hQ : Q = γ + δ) (hd : γ * Q = d + γ ^ 2 / 2)
    (hρ : 0 < ρ) {ν : Measure 𝒵} [SFinite ν]
    {φ : ℝ → C(PBall d ρ, ℝ) → 𝒵 → ℝ} {η κ C P' : ℝ} (hφ1 : ProfChar ν φ γ η κ C 1)
    (hφP : ProfChar ν φ γ η κ C P') (hC : 0 ≤ C) {p : ℝ} (hp1 : 1 ≤ p) (hpP : p ≤ P') {η₀ : ℝ} (hη₀ : 0 ≤ η₀)
    (hη₀η : η₀ ≤ η) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ L : ℝ, 0 ≤ L →
      IsEnvelope ((refPairLaw d ρ L).prod ν) (psiW d Q L φ) γ η₀ p
        (K * Real.exp ((η₀ * δ + 2 * η₀ ^ 2) * L)) (K * Real.exp ((d * (p - 1) + η₀ * δ + 2 * η₀ ^ 2) * L)) := by
  obtain ⟨Kg, hKg0, hKg⟩ := exists_lintegral_exp_norm_gWin_le (d := d) hρ γ (by positivity : (0 : ℝ) ≤ 2 * C)
  have hb1 := profChar_lintegral_enorm_le hφ1
  have hbp := profChar_lintegral_rpow_le hφ1 hφP hp1 hpP hC
  refine ⟨2 * C * (Kg + 2), by positivity, fun L hL => ?_⟩
  have hφm := hφ1.measurable
  refine ⟨?_, fun v => ?_, fun v => ?_⟩
  · exact measurable_const.mul (hφm.comp (((measurable_fst.add_const _).sub measurable_snd.fst.fst).prodMk
      (measurable_snd.fst.snd.prodMk measurable_snd.snd)))
  · have h := lintegral_psiW_rpow_le_of hδ hQ hd hφm zero_le_one hC hKg0 hKg hb1 hη₀ hη₀η hL v
    simp only [ENNReal.rpow_one, sub_self, mul_zero, zero_add] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have h0 : 0 ≤ C * (Kg + 2) * Real.exp ((η₀ * δ + 2 * η₀ ^ 2) * L) * Real.exp (-(γ * v) - η₀ * |v|) := by
      positivity
    nlinarith
  · exact lintegral_psiW_rpow_le_of hδ hQ hd hφm (by linarith) (by positivity) hKg0 hKg hbp hη₀ hη₀η hL v

/-- The critical parameter facts: `Q = γ` (`δ = 0`) and `γ² = 2d` give `γQ = d + γ²/2`. -/
theorem crit_hd {γ : ℝ} (hγd : γ ^ 2 = 2 * d) : γ * γ = d + γ ^ 2 / 2 := by nlinarith

end CriticalCase.MK.CoarseOcc

namespace CriticalCase.MK.Crit

open MinkowskiContent
open MinkowskiContent.Profile (PBall ProfChar prof profLaw cPhi refPairLaw)

variable {d : ℕ}

/-- **CO-M headline** (`thm12.1#psi-envelopes` at δ = 0: twin of `MinkowskiContent.CoarseOcc.isEnvelope_psiW`, whose
`IsParam` premise requires δ > 0). -/
theorem isEnvelope_psiW_crit [NeZero d] {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) {ρ : ℝ} (hρ : 0 < ρ)
    {𝒵 : Type*} [MeasurableSpace 𝒵] {ν : Measure 𝒵} [SFinite ν] {φ : ℝ → C(PBall d ρ, ℝ) → 𝒵 → ℝ}
    {η κ C P' : ℝ} (hφ1 : ProfChar ν φ γ η κ C 1) (hφP : ProfChar ν φ γ η κ C P') (hC : 0 ≤ C) {p : ℝ}
    (hp1 : 1 ≤ p) (hpP : p ≤ P') {η₀ : ℝ} (hη₀ : 0 ≤ η₀) (hη₀η : η₀ ≤ η) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ L : ℝ, 0 ≤ L →
      Occupation.IsEnvelope ((refPairLaw d ρ L).prod ν) (CoarseOcc.psiW d γ L φ) γ η₀ p
        (K * Real.exp (2 * η₀ ^ 2 * L)) (K * Real.exp ((d * (p - 1) + 2 * η₀ ^ 2) * L)) := by
  obtain ⟨K, hK, h⟩ := CriticalCase.MK.CoarseOcc.isEnvelope_psiW_of (δ := 0) le_rfl (add_zero γ).symm
    (CriticalCase.MK.CoarseOcc.crit_hd hγd) hρ hφ1 hφP hC hp1 hpP hη₀ hη₀η
  refine ⟨K, hK, fun L hL => ?_⟩
  have h' := h L hL
  simp only [mul_zero, zero_add, add_zero] at h'
  exact h'

end CriticalCase.MK.Crit

namespace CriticalCase.MK.CoarseOcc

open HigherDimLQGMetric (wnsSigma)
open ConformalDimension.Chaos (bandField)
open MinkowskiContent.Filtration (height alive)
open MinkowskiContent.Profile (prof winProf winIncr meanTC kkC)
open MinkowskiContent.Occupation (IsMarks markVar occKappa)
open MinkowskiContent.CoarseOcc (winMk grid_add height_sub_add_sub_winIncr firstGens absGen lintegral_absGen_le
  measurable_absGen ofReal_exp_mul_mul_eq lintegral_freeze_prof lintegral_drift_eq occKappa_sqrt_le_exp
  norm_smul_meanTC_le isMarks_winMk)

variable {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵] {ρ : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-! ## The first generations (12.5) at δ = 0 -/

/-- (12.1)–(12.2) at a smaller rate: `ProfChar … η …` gives `ProfChar … η₀ …` for `η₀ ≤ η` (`C ≥ 0`). -/
theorem profChar_mono_eta {ν : Measure 𝒵} {φ : ℝ → C(PBall d ρ, ℝ) → 𝒵 → ℝ} {γ η κ C r η₀ : ℝ}
    (hφ : ProfChar ν φ γ η κ C r) (hC : 0 ≤ C) (hη₀η : η₀ ≤ η) : ProfChar ν φ γ η₀ κ C r where
  measurable := hφ.measurable
  bound u g := by
    refine (hφ.bound u g).trans (ENNReal.ofReal_le_ofReal ?_)
    have h : η₀ * |u| ≤ η * |u| := mul_le_mul_of_nonneg_right hη₀η (abs_nonneg u)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (mul_nonneg hC (Real.exp_pos _).le)
  lip u g g' := by
    refine (hφ.lip u g g').trans (ENNReal.ofReal_le_ofReal ?_)
    have h : η₀ * |u| ≤ η * |u| := mul_le_mul_of_nonneg_right hη₀η (abs_nonneg u)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) ?_
    exact mul_nonneg (mul_nonneg hC (Real.rpow_nonneg (norm_nonneg _) _)) (Real.exp_pos _).le

/-- `e^{dt} e^{−γ(Y − T)} = e^{γ(T − a)} e^{γX − γ²t/2}` for `Y = a + Qt − X` (`γQ = d + γ²/2`). -/
theorem exp_height_eq_of {γ Q : ℝ} (hd : γ * Q = d + γ ^ 2 / 2) (a t T X : ℝ) :
    d * t - γ * ((a + Q * t - X) - T) = γ * (T - a) + (γ * X - γ ^ 2 * t / 2) := by
  have hd' : (d : ℝ) = γ * Q - γ ^ 2 / 2 := by linarith
  rw [hd']; ring

/-- **The tilt (P3) by `γ` plus Cauchy–Schwarz** (twin of `MinkowskiContent.CoarseOcc.lintegral_tilt_cs_le` with the
parameter facts `Q = γ + δ`, `γQ = d + γ²/2`, any real `δ`; at δ = 0 this is the γ-tilt of [MK] l. 1860–1862):
`E[e^{dt} e^{−γ(Y−T) − η|Y−T|} H(g, g^{[L]})] ≤ e^{γ(T−a)} (E H(g + γm_t, g^{[L]} + γm_L)²)^{1/2} κ_t(T)^{1/2}`. -/
theorem lintegral_tilt_cs_le_of (hW : IsWhiteNoise P W) {γ δ Q : ℝ} (hQ : Q = γ + δ) (hd : γ * Q = d + γ ^ 2 / 2)
    (ρ : ℝ) {t L : ℝ} (hL : 0 ≤ L) (hLt : L ≤ t) (x : Rd d) (a T η : ℝ)
    {H : C(PBall d ρ, ℝ) × C(PBall d ρ, ℝ) → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (d * t) *
        Real.exp (-(γ * (height P W Q a t x ω - T)) - η * |height P W Q a t x ω - T|)) *
        H (prof P W ρ t x ω, winProf P W ρ L t x ω) ∂P ≤
      ENNReal.ofReal (Real.exp (γ * (T - a))) *
        ((∫⁻ ω, H (prof P W ρ t x ω + γ • meanTC ρ t, winProf P W ρ L t x ω + γ • meanTC ρ L) ^ (2 : ℝ) ∂P) ^
          (1 / 2 : ℝ) * occKappa δ a (2 * η) t T ^ (1 / 2 : ℝ)) := by
  have ht : 0 ≤ t := hL.trans hLt
  set Ψ : ℝ × C(PBall d ρ, ℝ) × C(PBall d ρ, ℝ) → ℝ≥0∞ := fun q =>
    ENNReal.ofReal (Real.exp (-(η * |a + Q * t - q.1 - T|))) * H (q.2.1, q.2.2) with hΨdef
  have hΨ : Measurable Ψ :=
    (Real.measurable_exp.comp ((measurable_const.mul ((measurable_const.sub measurable_fst).sub_const T).abs).neg)
      ).ennreal_ofReal.mul (hH.comp (measurable_snd.fst.prodMk measurable_snd.snd))
  have hpt : ∀ ω, ENNReal.ofReal (Real.exp (d * t) *
      Real.exp (-(γ * (height P W Q a t x ω - T)) - η * |height P W Q a t x ω - T|)) *
        H (prof P W ρ t x ω, winProf P W ρ L t x ω) =
      ENNReal.ofReal (Real.exp (γ * (T - a))) *
        (Ψ (bandField P W t x ω, prof P W ρ t x ω, winProf P W ρ L t x ω) *
          ENNReal.ofReal (Real.exp (γ * bandField P W t x ω - γ ^ 2 * t / 2))) := by
    intro ω
    simp only [hΨdef, height]
    have e : ENNReal.ofReal (Real.exp (d * t) * Real.exp (-(γ * (a + Q * t - bandField P W t x ω - T)) -
        η * |a + Q * t - bandField P W t x ω - T|)) =
        ENNReal.ofReal (Real.exp (γ * (T - a))) *
          ENNReal.ofReal (Real.exp (-(η * |a + Q * t - bandField P W t x ω - T|))) *
          ENNReal.ofReal (Real.exp (γ * bandField P W t x ω - γ ^ 2 * t / 2)) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add,
        ← Real.exp_add, ← Real.exp_add]
      congr 2
      have := exp_height_eq_of hd a t T (bandField P W t x ω)
      linarith
    rw [e]
    ring
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine mul_le_mul' le_rfl ?_
  rw [MinkowskiContent.Profile.lintegral_mul_tilt_prof hW ρ hL hLt x γ hΨ]
  have hQ' : ∀ X : ℝ, a + Q * t - (X + γ * t) - T = a + δ * t - X - T := fun X => by rw [hQ]; ring
  simp only [hΨdef, hQ']
  set f : Ω → ℝ≥0∞ := fun ω =>
    H (prof P W ρ t x ω + γ • meanTC ρ t, winProf P W ρ L t x ω + γ • meanTC ρ L) with hf
  set g : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (-(η * |a + δ * t - bandField P W t x ω - T|))) with hg
  have hfm : Measurable f := hH.comp
    ((((continuous_id.add continuous_const : Continuous fun g : C(PBall d ρ, ℝ) => g + γ • meanTC ρ t)).measurable.comp
      (MinkowskiContent.Profile.measurable_prof ρ t x)).prodMk
      (((continuous_id.add continuous_const : Continuous fun g : C(PBall d ρ, ℝ) => g + γ • meanTC ρ L)).measurable.comp
        (MinkowskiContent.Profile.measurable_winProf ρ L t x)))
  have hgm : Measurable g :=
    (Real.measurable_exp.comp ((measurable_const.mul (((measurable_const.sub
      (MinkowskiContent.Field.measurable_bandField t x)).sub_const T).abs)).neg)).ennreal_ofReal
  have e1 : (∫⁻ ω, ENNReal.ofReal (Real.exp (-(η * |a + δ * t - bandField P W t x ω - T|))) *
      H (prof P W ρ t x ω + γ • meanTC ρ t, winProf P W ρ L t x ω + γ • meanTC ρ L) ∂P) =
      ∫⁻ ω, (f * g) ω ∂P := lintegral_congr fun ω => by simp only [Pi.mul_apply, hf, hg]; ring
  rw [e1]
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two hfm.aemeasurable
    hgm.aemeasurable).trans (le_of_eq ?_)
  congr 2
  have e2 : ∀ ω, g ω ^ (2 : ℝ) = ENNReal.ofReal (Real.exp (-(2 * η * |a + δ * t - bandField P W t x ω - T|))) := by
    intro ω
    rw [hg, ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by norm_num), Real.rpow_two, ← Real.exp_nat_mul]
    congr 2
    push_cast; ring
  simp_rw [e2]
  have hG : Measurable fun y : ℝ => ENNReal.ofReal (Real.exp (-(2 * η * |y - T|))) :=
    (Real.measurable_exp.comp ((measurable_const.mul (measurable_id.sub_const T).abs).neg)).ennreal_ofReal
  exact lintegral_drift_eq hW ht x δ a (G := fun y => ENNReal.ofReal (Real.exp (-(2 * η * |y - T|)))) hG

/-- **(12.1) at one point** (twin of `MinkowskiContent.CoarseOcc.exists_point_le` with the parameter facts): for `t ≥ 0`
and a mark `Zx` of the fine noise after `t` with law `ν`, `E[e^{dt}|φ(Y^a_t(x) − T, g_{t,x}, Zx)|] ≤
K e^{γ(T−a)} κ_t(T)^{1/2}`, `K` uniform in `t, x, a, T`. -/
theorem exists_point_le_of (hW : IsWhiteNoise P W) {γ δ Q : ℝ} (hQ : Q = γ + δ) (hd : γ * Q = d + γ ^ 2 / 2)
    (hρ : 0 ≤ ρ) {ν : Measure 𝒵} {φ : ℝ → C(PBall d ρ, ℝ) → 𝒵 → ℝ} {η κ C : ℝ} (hφ : ProfChar ν φ γ η κ C 1)
    (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (t a T : ℝ) (x : Rd d) {S : Set (Rd d)} {Zx : Ω → 𝒵}, 0 ≤ t →
      Measurable[wnsSigma P W S (Real.exp (-t))] Zx → P.map Zx = ν →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (d * t) *
          |φ (height P W Q a t x ω - T) (prof P W ρ t x ω) (Zx ω)|) ∂P ≤
        ENNReal.ofReal (K * Real.exp (γ * (T - a))) * occKappa δ a (2 * η) t T ^ (1 / 2 : ℝ) := by
  obtain ⟨K₂, hK₂, hK₂b⟩ := MinkowskiContent.Profile.exists_lintegral_exp_norm_prof_le (P := P) hW hρ (2 * C)
  set c : ℝ := |γ| * (kkC d * ρ ^ 2 / 2) with hc
  have hc0 : 0 ≤ c := by have := MinkowskiContent.Profile.kkC_nonneg (d := d); positivity
  set K : ℝ := (C ^ 2 * Real.exp (2 * C * c) * K₂) ^ (1 / 2 : ℝ) with hK
  refine ⟨K, Real.rpow_nonneg (by positivity) _, ?_⟩
  intro t a T x S Zx ht hZ hlaw
  have hφm := hφ.measurable
  have hΨ : Measurable fun q : (ℝ × C(PBall d ρ, ℝ) × C(PBall d ρ, ℝ)) × 𝒵 =>
      ENNReal.ofReal (Real.exp (d * t) * |φ (a + Q * t - q.1.1 - T) q.1.2.1 q.2|) :=
    (measurable_const.mul (hφm.comp ((((measurable_const.sub measurable_fst.fst).sub_const T)).prodMk
      (measurable_fst.snd.fst.prodMk measurable_snd))).abs).ennreal_ofReal
  have h1 := lintegral_freeze_prof (P := P) hW ρ (le_refl (0 : ℝ)) x hZ hΨ
  rw [hlaw] at h1
  have hH : Measurable fun q : C(PBall d ρ, ℝ) × C(PBall d ρ, ℝ) =>
      ENNReal.ofReal (C * Real.exp (C * ‖q.1‖)) :=
    (measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul
      (continuous_norm.measurable.comp measurable_fst)))).ennreal_ofReal
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (d * t) *
          |φ (height P W Q a t x ω - T) (prof P W ρ t x ω) (Zx ω)|) ∂P
      = ∫⁻ ω, ∫⁻ z, ENNReal.ofReal (Real.exp (d * t) *
          |φ (height P W Q a t x ω - T) (prof P W ρ t x ω) z|) ∂ν ∂P := h1
    _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (d * t) *
          Real.exp (-(γ * (height P W Q a t x ω - T)) - η * |height P W Q a t x ω - T|)) *
          ENNReal.ofReal (C * Real.exp (C * ‖(prof P W ρ t x ω, winProf P W ρ 0 t x ω).1‖)) ∂P := by
        refine lintegral_mono fun ω => ?_
        set u := height P W Q a t x ω - T
        set g := prof P W ρ t x ω
        have hm : Measurable fun z => ENNReal.ofReal (|φ u g z| ^ (1 : ℝ)) :=
          ((hφ.measurable_apply u g).abs.pow_const _).ennreal_ofReal
        have e : ∀ z, ENNReal.ofReal (Real.exp (d * t) * |φ u g z|) =
            ENNReal.ofReal (Real.exp (d * t)) * ENNReal.ofReal (|φ u g z| ^ (1 : ℝ)) := fun z => by
          rw [Real.rpow_one, ENNReal.ofReal_mul (Real.exp_pos _).le]
        simp_rw [e]
        rw [lintegral_const_mul _ hm]
        refine (mul_le_mul' le_rfl (hφ.bound u g)).trans (le_of_eq ?_)
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
    _ ≤ ENNReal.ofReal (Real.exp (γ * (T - a))) *
          ((∫⁻ ω, ENNReal.ofReal (C * Real.exp (C * ‖(prof P W ρ t x ω + γ • meanTC ρ t,
            winProf P W ρ 0 t x ω + γ • meanTC ρ 0).1‖)) ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) *
            occKappa δ a (2 * η) t T ^ (1 / 2 : ℝ)) :=
        lintegral_tilt_cs_le_of hW hQ hd ρ le_rfl ht x a T η hH
    _ ≤ ENNReal.ofReal (Real.exp (γ * (T - a))) *
          (ENNReal.ofReal K * occKappa δ a (2 * η) t T ^ (1 / 2 : ℝ)) := by
        refine mul_le_mul' le_rfl (mul_le_mul' ?_ le_rfl)
        rw [hK, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
        refine ENNReal.rpow_le_rpow ?_ (by norm_num)
        calc ∫⁻ ω, ENNReal.ofReal (C * Real.exp (C * ‖(prof P W ρ t x ω + γ • meanTC ρ t,
              winProf P W ρ 0 t x ω + γ • meanTC ρ 0).1‖)) ^ (2 : ℝ) ∂P
            ≤ ∫⁻ ω, ENNReal.ofReal (C ^ 2 * Real.exp (2 * C * c)) *
                ENNReal.ofReal (Real.exp (2 * C * ‖prof P W ρ t x ω‖)) ∂P := by
              refine lintegral_mono fun ω => ?_
              rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.rpow_two,
                ← ENNReal.ofReal_mul (by positivity)]
              refine ENNReal.ofReal_le_ofReal ?_
              have hn : ‖prof P W ρ t x ω + γ • meanTC ρ t‖ ≤ ‖prof P W ρ t x ω‖ + c :=
                (norm_add_le _ _).trans (by linarith [norm_smul_meanTC_le (ρ := ρ) (d := d) γ ht])
              have h2 : (C * Real.exp (C * ‖prof P W ρ t x ω + γ • meanTC ρ t‖)) ^ 2 =
                  C ^ 2 * Real.exp (2 * C * ‖prof P W ρ t x ω + γ • meanTC ρ t‖) := by
                rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
              simp only
              rw [h2, mul_assoc (C ^ 2), ← Real.exp_add]
              gcongr
              nlinarith
          _ = ENNReal.ofReal (C ^ 2 * Real.exp (2 * C * c)) *
                ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * C * ‖prof P W ρ t x ω‖)) ∂P :=
              lintegral_const_mul _ (Real.measurable_exp.comp (measurable_const.mul (continuous_norm.measurable.comp
                (MinkowskiContent.Profile.measurable_prof ρ t x)))).ennreal_ofReal
          _ ≤ ENNReal.ofReal (C ^ 2 * Real.exp (2 * C * c)) * ENNReal.ofReal K₂ := mul_le_mul' le_rfl (hK₂b t x)
          _ = ENNReal.ofReal (C ^ 2 * Real.exp (2 * C * c) * K₂) := (ENNReal.ofReal_mul (by positivity)).symm
    _ = ENNReal.ofReal (K * Real.exp (γ * (T - a))) * occKappa δ a (2 * η) t T ^ (1 / 2 : ℝ) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm (Real.exp _)]

/-- **(12.5′)** (twin of `MinkowskiContent.CoarseOcc.lintegral_firstGens_le` with `0 ≤ δ` in place of `IsParam`):
`E firstGens ≤ (∫|v|) · m K e^{−γa} e^{−ηT + ηa + (ηδ+η²)(t₀ + mℓ)}`. -/
theorem lintegral_firstGens_le_of (hW : IsWhiteNoise P W) {γ δ Q : ℝ} (hδ : 0 ≤ δ) {a t₀ ℓ R : ℝ}
    {Z : ℕ → Rd d → Ω → 𝒵} {ν : Measure 𝒵} {φ : ℝ → C(PBall d ρ, ℝ) → 𝒵 → ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ)
    (hZ : IsMarks P W R t₀ ℓ Z ν) (hφ : Measurable fun p : ℝ × C(PBall d ρ, ℝ) × 𝒵 => φ p.1 p.2.1 p.2.2)
    {η K : ℝ} (hη : 0 ≤ η) (hK : 0 ≤ K)
    (hpt : ∀ (t T : ℝ) (x : Rd d) {S : Set (Rd d)} {Zx : Ω → 𝒵}, 0 ≤ t →
      Measurable[wnsSigma P W S (Real.exp (-t))] Zx → P.map Zx = ν →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (d * t) *
          |φ (height P W Q a t x ω - T) (prof P W ρ t x ω) (Zx ω)|) ∂P ≤
        ENNReal.ofReal (K * Real.exp (γ * (T - a))) * occKappa δ a (2 * η) t T ^ (1 / 2 : ℝ))
    {v : Rd d → ℝ} (hv : Measurable v) (T : ℝ) (m : ℕ) :
    ∫⁻ ω, firstGens P W γ Q a ρ t₀ ℓ T φ Z v m ω ∂P ≤
      (∫⁻ x, ENNReal.ofReal |v x|) * ENNReal.ofReal (K * Real.exp (-(γ * a)) *
        (m * Real.exp (-(η * T) + η * a + (η * δ + η ^ 2) * (t₀ + m * ℓ)))) := by
  have := hW.isProbabilityMeasure
  set G : ℝ := Real.exp (-(η * T) + η * a + (η * δ + η ^ 2) * (t₀ + m * ℓ)) with hG
  have hgen : ∀ n ∈ Finset.range m, ∫⁻ ω, absGen P W Q a ρ (t₀ + n * ℓ) T φ (Z n) v ω ∂P ≤
      (∫⁻ x, ENNReal.ofReal |v x|) * ENNReal.ofReal (K * Real.exp (γ * (T - a)) * G) := by
    intro n hn
    have htn : 0 ≤ t₀ + n * ℓ := by positivity
    refine (lintegral_absGen_le hφ (hZ.meas n) hv fun x => hpt _ T x htn (hZ.loc n x) (hZ.law n x)).trans ?_
    refine mul_le_mul' le_rfl ?_
    rw [ENNReal.ofReal_mul (p := K * Real.exp (γ * (T - a))) (by positivity)]
    refine mul_le_mul' le_rfl ((occKappa_sqrt_le_exp hη htn T).trans (ENNReal.ofReal_le_ofReal ?_))
    rw [hG, Real.exp_le_exp]
    have hnm : (n : ℝ) ≤ m := by exact_mod_cast (Finset.mem_range.1 hn).le
    have h1 : t₀ + n * ℓ ≤ t₀ + m * ℓ := by nlinarith
    have h2 : 0 ≤ η * δ + η ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 h2]
  unfold firstGens
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ (fun n _ =>
    measurable_absGen hφ Q a _ T (hZ.meas n) hv)]
  calc ENNReal.ofReal (Real.exp (-(γ * T))) * ∑ n ∈ Finset.range m, ∫⁻ ω, absGen P W Q a ρ (t₀ + n * ℓ) T φ (Z n) v ω ∂P
      ≤ ENNReal.ofReal (Real.exp (-(γ * T))) * ∑ n ∈ Finset.range m,
          (∫⁻ x, ENNReal.ofReal |v x|) * ENNReal.ofReal (K * Real.exp (γ * (T - a)) * G) :=
        mul_le_mul' le_rfl (Finset.sum_le_sum hgen)
    _ = ENNReal.ofReal (Real.exp (-(γ * T))) * ((∫⁻ x, ENNReal.ofReal |v x|) *
          ENNReal.ofReal (K * Real.exp (γ * (T - a)) * (m * G))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_left_comm (m : ℝ≥0∞),
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 3
        ring
    _ = _ := ofReal_exp_mul_mul_eq _ K (m * G) T

/-- **(12.5) at δ = 0** (graph node `MK:eq12.5`, [MK] l. 1857–1864): for the critical parameters (`Q = γ`, `γ² = 2d`),
marks of Theorem 12.1 and a characteristic with (12.1) at exponent `1` and rate `η`, for every `0 ≤ η₀ ≤ η` there is `K ≥ 0`
(depending only on the fixed data: `d, γ, ρ`, the constants of (12.1)) with, for every level `a`, every weight `v`,
every `T` and every `m`,
`E[e^{−γT} Σ_{n<m} e^{dt_n} ∫|v(x)||φ(Y^a_{t_n}(x) − T, g_{t_n,x}, Z_n(x))| dx]
  ≤ (∫|v|) K e^{−γa + η₀a + η₀²t₀} (1 + m) e^{−η₀T + η₀² mℓ}`,
i.e. `C_{a,w,t₀} (1 + m) e^{−η₀T + v₀L}` with `L = mℓ`, `C_{a,w,t₀} = (∫|v|) K e^{−γa + η₀a + η₀²t₀}` and `v₀ = η₀²`
(the paper's `v₀ = η₀²/2` comes from an exact second tilt; Cauchy–Schwarz gives `η₀²`, which is all the consumers use).
No killing is involved (the bound holds without it, hence also with it). -/
theorem eq12_5 [NeZero d] (hW : IsWhiteNoise P W) {γ : ℝ} (hγd : γ ^ 2 = 2 * d) (hρ : 0 ≤ ρ)
    {R t₀ ℓ : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) {Z : ℕ → Rd d → Ω → 𝒵} {ν : Measure 𝒵}
    (hZ : IsMarks P W R t₀ ℓ Z ν) {φ : ℝ → C(PBall d ρ, ℝ) → 𝒵 → ℝ} {η κ C : ℝ}
    (hφ : ProfChar ν φ γ η κ C 1) (hC : 0 ≤ C) {η₀ : ℝ} (hη₀ : 0 ≤ η₀) (hη₀η : η₀ ≤ η) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (a T : ℝ) {v : Rd d → ℝ}, Measurable v → ∀ m : ℕ,
      ∫⁻ ω, firstGens P W γ γ a ρ t₀ ℓ T φ Z v m ω ∂P ≤
        (∫⁻ x, ENNReal.ofReal |v x|) * ENNReal.ofReal (K * Real.exp (-(γ * a) + η₀ * a + η₀ ^ 2 * t₀) *
          ((1 + m) * Real.exp (-(η₀ * T) + η₀ ^ 2 * (m * ℓ)))) := by
  obtain ⟨K, hK, hpt⟩ := exists_point_le_of (P := P) (δ := 0) hW (add_zero γ).symm (crit_hd hγd) hρ
    (profChar_mono_eta hφ hC hη₀η) hC
  refine ⟨K, hK, fun a T v hv m => ?_⟩
  refine (lintegral_firstGens_le_of hW (δ := 0) le_rfl ht₀ hℓ hZ hφ.measurable hη₀ hK
    (fun t T x {S} {Zx} ht hZx hlaw => hpt t a T x ht hZx hlaw) hv T m).trans ?_
  refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
  have e : Real.exp (-(γ * a)) * Real.exp (-(η₀ * T) + η₀ * a + (η₀ * 0 + η₀ ^ 2) * (t₀ + m * ℓ)) =
      Real.exp (-(γ * a) + η₀ * a + η₀ ^ 2 * t₀) * Real.exp (-(η₀ * T) + η₀ ^ 2 * (m * ℓ)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hm : (m : ℝ) ≤ 1 + m := by linarith
  have hAB : 0 ≤ Real.exp (-(γ * a) + η₀ * a + η₀ ^ 2 * t₀) * Real.exp (-(η₀ * T) + η₀ ^ 2 * (m * ℓ)) := by
    positivity
  calc K * Real.exp (-(γ * a)) * (m * Real.exp (-(η₀ * T) + η₀ * a + (η₀ * 0 + η₀ ^ 2) * (t₀ + m * ℓ)))
      = K * m * (Real.exp (-(γ * a)) * Real.exp (-(η₀ * T) + η₀ * a + (η₀ * 0 + η₀ ^ 2) * (t₀ + m * ℓ))) := by
        ring
    _ = K * m * (Real.exp (-(γ * a) + η₀ * a + η₀ ^ 2 * t₀) * Real.exp (-(η₀ * T) + η₀ ^ 2 * (m * ℓ))) := by
        rw [e]
    _ ≤ K * (1 + m) * (Real.exp (-(γ * a) + η₀ * a + η₀ ^ 2 * t₀) * Real.exp (-(η₀ * T) + η₀ ^ 2 * (m * ℓ))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hK) hAB
    _ = K * Real.exp (-(γ * a) + η₀ * a + η₀ ^ 2 * t₀) *
          ((1 + m) * Real.exp (-(η₀ * T) + η₀ ^ 2 * (m * ℓ))) := by ring

/-! ## The retained-window characteristic -/

/-- **The reindexed retained-window characteristic** (graph node `MK:thm12.1#retained-window-characteristic`,
[MK] l. 1866–1872, at `Q = γ`): for marks `Z` of Theorem 12.1 (radius `R`, law `ν`), there is a radius `R'` independent of
the window length such that for every `L = mℓ`:
* the window marks `(B_L(s_n + L, x), g^{[L]}_{s_n+L,x}, Z_{n+m}(x))` attached to `(s_n, x)` satisfy (Z1)–(Z3) of
  Theorem 11.2 with radius `R'` and the fixed law `refPairLaw d ρ L ⊗ ν` (independent of `s, x`; noise after `s` in
  `B(x, R'e^{−s})`; jointly measurable);
* `ψ_L(v, ((β, g), z)) = e^{dL} φ(v + γL − β, g, z)` is jointly measurable;
* `Y^a_{s+L}(x) = Y^a_s(x) + γL − B_L(s + L, x)`;
* the window generation `n` (killed at `s_n = t_{n+m} − L`) is the original generation `n + m`:
  `1{s_n < τ_a(x)} e^{ds_n} ψ_L(Y_{s_n} − T, Z^{(L)}_n(x)) = 1{s_n < τ_a(x)} e^{dt_{n+m}} φ(Y_{t_{n+m}} − T, g^{[L]}, Z_{n+m})`,
  so the generations `n ≥ m` of the sum with killing at `s = t_n − L` form `J_T(ψ_L)` with phase `t₀`. -/
theorem retained_window_characteristic [NeZero d] (hW : IsWhiteNoise P W) (γ : ℝ) (hρ : 0 ≤ ρ) {R t₀ ℓ : ℝ}
    (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) {Z : ℕ → Rd d → Ω → 𝒵} {ν : Measure 𝒵} (hZ : IsMarks P W R t₀ ℓ Z ν)
    {φ : ℝ → C(PBall d ρ, ℝ) → 𝒵 → ℝ} (hφ : Measurable fun p : ℝ × C(PBall d ρ, ℝ) × 𝒵 => φ p.1 p.2.1 p.2.2) :
    ∃ R' : ℝ, R ≤ R' ∧ ρ + 1 ≤ R' ∧ ∀ m : ℕ,
      IsMarks P W R' t₀ ℓ (winMk P W ρ t₀ ℓ m Z) ((refPairLaw d ρ (m * ℓ)).prod ν) ∧
      Measurable (Function.uncurry (psiW d γ (m * ℓ) φ)) ∧
      (∀ (a s : ℝ) (x : Rd d) (ω : Ω), height P W γ a (s + m * ℓ) x ω =
          height P W γ a s x ω + γ * (m * ℓ) - winIncr P W (m * ℓ) (s + m * ℓ) x ω) ∧
      ∀ (a T : ℝ) (n : ℕ) (x : Rd d) (ω : Ω),
        markVar P W γ a (t₀ + n * ℓ) T (psiW d γ (m * ℓ) φ) (winMk P W ρ t₀ ℓ m Z n) x ω =
          (alive P W γ a (t₀ + n * ℓ) x).indicator (fun ω => Real.exp (d * (t₀ + ((n + m : ℕ) : ℝ) * ℓ)) *
            φ (height P W γ a (t₀ + ((n + m : ℕ) : ℝ) * ℓ) x ω - T)
              (winProf P W ρ (m * ℓ) (t₀ + ((n + m : ℕ) : ℝ) * ℓ) x ω) (Z (n + m) x ω)) ω := by
  refine ⟨max R (ρ + 1), le_max_left _ _, le_max_right _ _, fun m => ⟨isMarks_winMk hW hρ ht₀ hℓ hZ
    (le_max_right _ _) (le_max_left _ _) m, ?_, ?_, ?_⟩⟩
  · exact measurable_const.mul (hφ.comp (((measurable_fst.add_const _).sub measurable_snd.fst.fst).prodMk
      (measurable_snd.fst.snd.prodMk measurable_snd.snd)))
  · intro a s x ω
    have := height_sub_add_sub_winIncr P W γ a s (m * ℓ) 0 x ω
    linarith
  · intro a T n x ω
    simp only [markVar]
    by_cases h : ω ∈ alive P W γ a (t₀ + n * ℓ) x
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      simp only [psiW, winMk]
      rw [height_sub_add_sub_winIncr, ← mul_assoc, ← Real.exp_add, grid_add]
      congr 2
      ring
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]

end CriticalCase.MK.CoarseOcc

namespace CriticalCase.MK.CoarseOcc

/-! ## The window length -/

/-- **The window length** `L(T) = ℓ⌈b log(2 + T)/ℓ⌉` of [MK] l. 1881–1885 (an element of `ℓℕ`). -/
def winLen (b ℓ T : ℝ) : ℝ := (⌈b * Real.log (2 + T) / ℓ⌉₊ : ℝ) * ℓ

theorem winLen_bounds {b ℓ T : ℝ} (hb : 0 ≤ b) (hℓ : 0 < ℓ) (hT : 0 ≤ T) :
    b * Real.log (2 + T) ≤ winLen b ℓ T ∧ winLen b ℓ T ≤ b * Real.log (2 + T) + ℓ := by
  have hlog : 0 ≤ Real.log (2 + T) := Real.log_nonneg (by linarith)
  have hy : 0 ≤ b * Real.log (2 + T) / ℓ := by positivity
  have h1 := Nat.le_ceil (b * Real.log (2 + T) / ℓ)
  have h2 := Nat.ceil_lt_add_one hy
  have e : b * Real.log (2 + T) / ℓ * ℓ = b * Real.log (2 + T) := by field_simp
  unfold winLen
  constructor
  · calc b * Real.log (2 + T) = b * Real.log (2 + T) / ℓ * ℓ := e.symm
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 hℓ.le
  · calc (⌈b * Real.log (2 + T) / ℓ⌉₊ : ℝ) * ℓ ≤ (b * Real.log (2 + T) / ℓ + 1) * ℓ :=
          mul_le_mul_of_nonneg_right h2.le hℓ.le
      _ = b * Real.log (2 + T) + ℓ := by rw [add_mul, e, one_mul]

/-- `e^{cL(T)} ≤ e^{cℓ}(2 + T)^{cb}` (`c, b ≥ 0`, `T ≥ 0`). -/
theorem exp_mul_winLen_le {b ℓ T c : ℝ} (hb : 0 ≤ b) (hℓ : 0 < ℓ) (hT : 0 ≤ T) (hc : 0 ≤ c) :
    Real.exp (c * winLen b ℓ T) ≤ Real.exp (c * ℓ) * (2 + T) ^ (c * b) := by
  have h := (winLen_bounds hb hℓ hT).2
  rw [Real.rpow_def_of_pos (by linarith), ← Real.exp_add, Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left h hc]

/-- **The window-length choice** (graph node `MK:thm12.1#window-length-choice`, [MK] l. 1881–1885): for `κ > 0`
there is `b > 2/κ`, and for every such `b` the window length `L(T) = ℓ⌈b log(2+T)/ℓ⌉` satisfies, with `T_j = √j + b₀`
(`b₀ ≥ 0`): `L(T) ∈ ℓℕ`; `b log(2+T) ≤ L(T) ≤ b log(2+T) + ℓ`; `L(T) → ∞`; `Σ_j e^{−κL(T_j)} < ∞`;
`Σ_j (1 + L(T_j)/ℓ) e^{−η₀T_j + v₀L(T_j)} < ∞` for every `η₀ > 0`, `v₀ ≥ 0`; and `e^{cL(T)} ≤ e^{cℓ}(2+T)^{cb}` for every
`c ≥ 0` (the envelope constants of `ψ_{L(T)}` grow as fixed powers of `T`). -/
theorem window_length_choice {κ ℓ : ℝ} (hκ : 0 < κ) (hℓ : 0 < ℓ) :
    (∃ b : ℝ, 2 / κ < b) ∧ ∀ b : ℝ, 2 / κ < b →
      (∀ T : ℝ, ∃ m : ℕ, winLen b ℓ T = m * ℓ) ∧
      (∀ T : ℝ, 0 ≤ T → b * Real.log (2 + T) ≤ winLen b ℓ T ∧ winLen b ℓ T ≤ b * Real.log (2 + T) + ℓ) ∧
      Tendsto (winLen b ℓ) atTop atTop ∧
      (∀ b₀ : ℝ, 0 ≤ b₀ → Summable fun j : ℕ => Real.exp (-(κ * winLen b ℓ (√(j : ℝ) + b₀)))) ∧
      (∀ b₀ : ℝ, 0 ≤ b₀ → ∀ η₀ v₀ : ℝ, 0 < η₀ → 0 ≤ v₀ →
        Summable fun j : ℕ => (1 + winLen b ℓ (√(j : ℝ) + b₀) / ℓ) *
          Real.exp (-(η₀ * (√(j : ℝ) + b₀)) + v₀ * winLen b ℓ (√(j : ℝ) + b₀))) ∧
      (∀ c : ℝ, 0 ≤ c → ∀ T : ℝ, 0 ≤ T → Real.exp (c * winLen b ℓ T) ≤ Real.exp (c * ℓ) * (2 + T) ^ (c * b)) := by
  refine ⟨⟨2 / κ + 1, by linarith⟩, fun b hb => ?_⟩
  have hb0 : 0 < b := lt_trans (by positivity) hb
  have hκb : 2 < κ * b := by
    have := (div_lt_iff₀ hκ).1 hb
    linarith
  refine ⟨fun T => ⟨_, rfl⟩, fun T hT => winLen_bounds hb0.le hℓ hT, ?_, ?_, ?_,
    fun c hc T hT => exp_mul_winLen_le hb0.le hℓ hT hc⟩
  · -- `L(T) ≥ b log(2 + T) → ∞`
    have h1 : Tendsto (fun T : ℝ => b * Real.log (2 + T)) atTop atTop :=
      (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ 2 tendsto_id)).const_mul_atTop hb0
    refine tendsto_atTop_mono' atTop ?_ h1
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    exact (winLen_bounds hb0.le hℓ hT).1
  · -- `e^{−κL(T_j)} ≤ (2 + T_j)^{−κb} ≤ (1 + j)^{−κb/2}`
    intro b₀ hb₀
    have hs : Summable fun j : ℕ => (((j + 1 : ℕ) : ℝ)) ^ (-(κ * b / 2)) :=
      (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by linarith))
    refine Summable.of_nonneg_of_le (fun j => (Real.exp_pos _).le) (fun j => ?_) hs
    set T := √(j : ℝ) + b₀ with hTdef
    have hT : 0 ≤ T := by positivity
    have hpos : 0 < 2 + T := by linarith
    have h1 : Real.exp (-(κ * winLen b ℓ T)) ≤ (2 + T) ^ (-(κ * b)) := by
      rw [Real.rpow_def_of_pos hpos, Real.exp_le_exp]
      nlinarith [(winLen_bounds hb0.le hℓ hT).1]
    have hsq : √(((j + 1 : ℕ) : ℝ)) ≤ 2 + T := by
      have h2 : √(((j + 1 : ℕ) : ℝ)) ≤ 1 + √(j : ℝ) := by
        rw [Real.sqrt_le_left (by positivity)]
        push_cast
        nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) j), Real.sqrt_nonneg (j : ℝ)]
      linarith
    have h3 : (2 + T) ^ (-(κ * b)) ≤ (√(((j + 1 : ℕ) : ℝ))) ^ (-(κ * b)) :=
      Real.rpow_le_rpow_of_nonpos (Real.sqrt_pos.2 (by positivity)) hsq (by nlinarith)
    have h4 : (√(((j + 1 : ℕ) : ℝ))) ^ (-(κ * b)) = (((j + 1 : ℕ) : ℝ)) ^ (-(κ * b / 2)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    linarith
  · -- polynomial factor times `e^{−η₀√j}`
    intro b₀ hb₀ η₀ v₀ hη₀ hv₀
    set q : ℝ := 1 + v₀ * b with hq
    have hq0 : 0 < q := by positivity
    set A : ℝ := 2 + b / ℓ with hA
    set M : ℝ := A * Real.exp (v₀ * ℓ) * (2 * q / η₀) ^ q * Real.exp (2 * η₀) with hM
    have hM0 : 0 ≤ M := by positivity
    refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_)
      ((MinkowskiContent.Occupation.summable_exp_neg_mul_sqrt (by positivity : 0 < η₀ / 2)).mul_left M)
    · have hT : 0 ≤ √(j : ℝ) + b₀ := by positivity
      have := (winLen_bounds hb0.le hℓ hT).1
      have hl : 0 ≤ Real.log (2 + (√(j : ℝ) + b₀)) := Real.log_nonneg (by linarith)
      have : 0 ≤ winLen b ℓ (√(j : ℝ) + b₀) := le_trans (by positivity) this
      positivity
    set T := √(j : ℝ) + b₀ with hTdef
    have hT : 0 ≤ T := by positivity
    set y := 2 + T with hy
    have hy1 : 1 ≤ y := by linarith
    obtain ⟨hL1, hL2⟩ := winLen_bounds hb0.le hℓ hT
    -- `1 + L/ℓ ≤ A y`
    have hlog : Real.log y ≤ y := Real.log_le_self (by linarith)
    have hfac : 1 + winLen b ℓ T / ℓ ≤ A * y := by
      have h1 : winLen b ℓ T / ℓ ≤ b / ℓ * y + 1 := by
        rw [div_le_iff₀ hℓ]
        have : b * Real.log y ≤ b * y := mul_le_mul_of_nonneg_left hlog hb0.le
        have e : (b / ℓ * y + 1) * ℓ = b * y + ℓ := by field_simp
        rw [e]; linarith
      have h2 : 0 ≤ b / ℓ := by positivity
      nlinarith
    -- `e^{v₀L} ≤ e^{v₀ℓ} y^{v₀b}`
    have hexpL := exp_mul_winLen_le hb0.le hℓ hT hv₀
    -- `y^q ≤ (2q/η₀)^q e^{η₀y/2}`
    have hpow : y ^ q ≤ (2 * q / η₀) ^ q * Real.exp (η₀ * y / 2) := by
      have hx : 0 ≤ η₀ / (2 * q) * y := by positivity
      have h1 := MinkowskiContent.Profile.rpow_le_exp_mul hx hq0
      have e1 : y = 2 * q / η₀ * (η₀ / (2 * q) * y) := by field_simp
      have e2 : q * (η₀ / (2 * q) * y) = η₀ * y / 2 := by field_simp
      calc y ^ q = (2 * q / η₀ * (η₀ / (2 * q) * y)) ^ q := by rw [← e1]
        _ = (2 * q / η₀) ^ q * (η₀ / (2 * q) * y) ^ q := Real.mul_rpow (by positivity) hx
        _ ≤ (2 * q / η₀) ^ q * Real.exp (η₀ * y / 2) := by
            rw [← e2]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have hyq : y * y ^ (v₀ * b) = y ^ q := by
      rw [hq, Real.rpow_add (by linarith), Real.rpow_one]
    have hexpT : Real.exp (-(η₀ * T)) = Real.exp (2 * η₀) * Real.exp (-(η₀ * y)) := by
      rw [← Real.exp_add]; congr 1; rw [hy]; ring
    have hfin : Real.exp (-(η₀ * y)) * Real.exp (η₀ * y / 2) ≤ Real.exp (-(η₀ / 2 * √(j : ℝ))) := by
      rw [← Real.exp_add, Real.exp_le_exp, hy, hTdef]
      nlinarith
    calc (1 + winLen b ℓ T / ℓ) * Real.exp (-(η₀ * T) + v₀ * winLen b ℓ T)
        = (1 + winLen b ℓ T / ℓ) * (Real.exp (-(η₀ * T)) * Real.exp (v₀ * winLen b ℓ T)) := by
          rw [Real.exp_add]
      _ ≤ (A * y) * (Real.exp (2 * η₀) * Real.exp (-(η₀ * y)) * (Real.exp (v₀ * ℓ) * y ^ (v₀ * b))) := by
          rw [hexpT]
          have h0 : 0 ≤ 1 + winLen b ℓ T / ℓ := by
            have : 0 ≤ winLen b ℓ T := le_trans (by
              have := Real.log_nonneg (show (1 : ℝ) ≤ 2 + T by linarith); positivity) hL1
            positivity
          gcongr
      _ = A * Real.exp (v₀ * ℓ) * Real.exp (2 * η₀) * (y ^ q * Real.exp (-(η₀ * y))) := by
          rw [← hyq]; ring
      _ ≤ A * Real.exp (v₀ * ℓ) * Real.exp (2 * η₀) *
            ((2 * q / η₀) ^ q * Real.exp (η₀ * y / 2) * Real.exp (-(η₀ * y))) := by
          gcongr
      _ = M * (Real.exp (-(η₀ * y)) * Real.exp (η₀ * y / 2)) := by rw [hM]; ring
      _ ≤ M * Real.exp (-(η₀ / 2 * √(j : ℝ))) := mul_le_mul_of_nonneg_left hfin hM0

end CriticalCase.MK.CoarseOcc

namespace CriticalCase.MK.CoarseOcc

open ConformalDimension.Chaos (bandField bandG bandL)
open ConformalDimension.Field (kk)
open MinkowskiContent.Filtration (height incrPath)
open MinkowskiContent.Profile (prof winProf pastProf meanTC kkC)

variable {d : ℕ} {ρ : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-! ## The omitted past: tilted height and covariance estimates -/

/-- The constant of `‖Dk(z)‖ ≤ C ‖z‖` (`ConformalDimension.Field.exists_norm_fderiv_kk_le`). -/
def kkF (d : ℕ) : ℝ := Classical.choose (ConformalDimension.Field.exists_norm_fderiv_kk_le (d := d))

theorem kkF_nonneg : 0 ≤ kkF d :=
  (Classical.choose_spec (ConformalDimension.Field.exists_norm_fderiv_kk_le (d := d))).1

theorem norm_fderiv_kk_le (z : Rd d) : ‖fderiv ℝ (kk d) z‖ ≤ kkF d * ‖z‖ :=
  (Classical.choose_spec (ConformalDimension.Field.exists_norm_fderiv_kk_le (d := d))).2 z

/-- `|k(a) − k(b)| ≤ C_F M ‖a − b‖` for `‖a‖, ‖b‖ ≤ M` (mean value theorem, `‖Dk(z)‖ ≤ C_F‖z‖`). -/
theorem abs_kk_sub_kk_le {a b : Rd d} {M : ℝ} (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) :
    |kk d a - kk d b| ≤ kkF d * M * ‖a - b‖ := by
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := kk d) (C := kkF d * M)
    (s := Metric.closedBall (0 : Rd d) M)
    (fun y _ => ConformalDimension.Field.differentiable_kk.differentiableAt)
    (fun y hy => (norm_fderiv_kk_le y).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hy) kkF_nonneg))
    (convex_closedBall (0 : Rd d) M) (mem_closedBall_zero_iff.2 hb) (mem_closedBall_zero_iff.2 ha)
  rwa [Real.norm_eq_abs] at h

/-- **Cross covariance of a coarse value with a profile increment**: for `s, r ≥ 0`, `r ≤ t`, `‖z‖, ‖z'‖ ≤ ρ`,
`|Cov(X_s(x), X_r(x + e^{−t}z) − X_r(x + e^{−t}z'))| ≤ (C_F ρ/2) e^{−2(t−r)} ‖z − z'‖`. -/
theorem abs_cov_bandField_diff_le (hW : IsWhiteNoise P W) {s r t : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r)
    (hrt : r ≤ t) (x : Rd d) {z z' : Rd d} (hz : ‖z‖ ≤ ρ) (hz' : ‖z'‖ ≤ ρ) :
    |cov[bandField P W s x, fun ω => bandField P W r (x + Real.exp (-t) • z) ω -
        bandField P W r (x + Real.exp (-t) • z') ω; P]| ≤
      kkF d * ρ / 2 * Real.exp (-2 * (t - r)) * ‖z - z'‖ := by
  have := hW.isProbabilityMeasure
  rw [covariance_fun_sub_right (MinkowskiContent.Coarse.memLp_bandField hW s x)
    (MinkowskiContent.Coarse.memLp_bandField hW r _) (MinkowskiContent.Coarse.memLp_bandField hW r _),
    MinkowskiContent.Field.covariance_bandField hW hs hr, MinkowskiContent.Field.covariance_bandField hW hs hr]
  have hc : ∀ v : Rd d, Continuous fun u : ℝ => kk d (Real.exp u • v) := fun v =>
    ConformalDimension.Field.continuous_kk.comp (Real.continuous_exp.smul continuous_const)
  rw [← intervalIntegral.integral_sub ((hc _).intervalIntegrable _ _) ((hc _).intervalIntegrable _ _)]
  set m := min s r with hm
  have hm0 : 0 ≤ m := le_min hs hr
  have hmr : m ≤ r := min_le_right _ _
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hz
  set K : ℝ := kkF d * ρ * ‖z - z'‖ with hK
  have hK0 : 0 ≤ K := by have := kkF_nonneg (d := d); positivity
  have hpt : ∀ u : ℝ, ‖kk d (Real.exp u • (x - (x + Real.exp (-t) • z))) -
      kk d (Real.exp u • (x - (x + Real.exp (-t) • z')))‖ ≤ K * Real.exp (2 * (u - t)) := by
    intro u
    have e1 : ∀ v : Rd d, Real.exp u • (x - (x + Real.exp (-t) • v)) = -(Real.exp (u - t) • v) := by
      intro v
      rw [sub_add_cancel_left, smul_neg, smul_smul, ← Real.exp_add, sub_eq_add_neg]
    rw [e1, e1, Real.norm_eq_abs]
    have hn : ∀ v : Rd d, ‖-(Real.exp (u - t) • v)‖ = Real.exp (u - t) * ‖v‖ := fun v => by
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hE := Real.exp_pos (u - t)
    refine (abs_kk_sub_kk_le (M := Real.exp (u - t) * ρ) ((hn z).trans_le
      (mul_le_mul_of_nonneg_left hz hE.le)) ((hn z').trans_le (mul_le_mul_of_nonneg_left hz' hE.le))).trans ?_
    have e2 : -(Real.exp (u - t) • z) - -(Real.exp (u - t) • z') = Real.exp (u - t) • (z' - z) := by
      rw [smul_sub]; abel
    rw [e2, norm_smul, Real.norm_of_nonneg hE.le, norm_sub_rev z' z]
    have e3 : Real.exp (2 * (u - t)) = Real.exp (u - t) * Real.exp (u - t) := by
      rw [← Real.exp_add]; ring_nf
    rw [e3, hK]
    have := kkF_nonneg (d := d)
    nlinarith [mul_nonneg (mul_nonneg this hρ0) (norm_nonneg (z - z'))]
  have hg : Continuous fun u : ℝ => K * Real.exp (2 * (u - t)) := by fun_prop
  have h1 := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hm0
    (ae_of_all _ fun u (_ : u ∈ Set.Ioc 0 m) => hpt u) (hg.intervalIntegrable 0 m)
  rw [Real.norm_eq_abs] at h1
  refine h1.trans ?_
  -- `∫_0^m K e^{2(u−t)} du = K (e^{2(m−t)} − e^{−2t})/2 ≤ (K/2) e^{−2(t−r)}`
  have hderiv : ∀ u ∈ Set.uIcc 0 m, HasDerivAt (fun u : ℝ => K * Real.exp (2 * (u - t)) / 2)
      (K * Real.exp (2 * (u - t))) u := by
    intro u _
    have h := (((((hasDerivAt_id' u).sub_const t).const_mul 2).exp).const_mul K).div_const 2
    exact h.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hg.intervalIntegrable 0 m)]
  have h2 : Real.exp (2 * (m - t)) ≤ Real.exp (-2 * (t - r)) := Real.exp_le_exp.2 (by nlinarith)
  have h3 : 0 ≤ K * Real.exp (2 * (0 - t)) / 2 := by positivity
  have h4 : K * Real.exp (2 * (m - t)) ≤ K * Real.exp (-2 * (t - r)) := mul_le_mul_of_nonneg_left h2 hK0
  rw [hK] at h4 h3 ⊢
  linarith

/-- The constant of the omitted-past estimates: it depends only on the kernel (through `d`), on `γ` and on the
profile radius `ρ` (the box `U = B̄(0, ρ)`). -/
def omitConst (d : ℕ) (γ ρ : ℝ) : ℝ := bandL d + kkF d * ρ + |γ| * kkC d * ρ ^ 2

theorem omitConst_ge (γ : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    bandL d ≤ omitConst d γ ρ ∧ kkF d * ρ ≤ omitConst d γ ρ ∧ |γ| * (kkC d * ρ ^ 2 / 2) ≤ omitConst d γ ρ := by
  have h1 := ConformalDimension.Chaos.bandL_nonneg (d := d)
  have h2 : 0 ≤ kkF d * ρ := mul_nonneg kkF_nonneg hρ
  have h3 : 0 ≤ |γ| * kkC d * ρ ^ 2 :=
    mul_nonneg (mul_nonneg (abs_nonneg _) MinkowskiContent.Profile.kkC_nonneg) (sq_nonneg _)
  unfold omitConst
  refine ⟨by linarith, by linarith, by nlinarith⟩

/-- **The tilted height is a Brownian motion started at `a`** (at `Q = γ`, i.e. drift `δ = 0`; [MK] l. 1813–1814):
for `t ≥ 0` and every measurable path functional `F ≥ 0`,
`E[F((Y^a_{s∧t}(x))_{s ≥ 0}) e^{γX_t(x) − γ²t/2}] = E_Wiener[F((a + w_{s∧t})_{s ≥ 0})]`. -/
theorem lintegral_tilt_height_eq_wiener (hW : IsWhiteNoise P W) (γ : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : Rd d) (a : ℝ)
    {F : (ℝ≥0 → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F (fun s : ℝ≥0 => height P W γ a (min s t.toNNReal : ℝ≥0) x ω) *
        ENNReal.ofReal (Real.exp (γ * bandField P W t x ω - γ ^ 2 * t / 2)) ∂P =
      ∫⁻ w, F (fun s : ℝ≥0 => a + w (min s t.toNNReal)) ∂BouRabeeGwynne.realWienerLaw := by
  set t' : ℝ≥0 := t.toNNReal with ht'
  set Φ : (ℝ × Rd d → ℝ) → ℝ≥0∞ := fun f =>
    F (fun s : ℝ≥0 => a + γ * ((min s t' : ℝ≥0) : ℝ) - f (((min s t' : ℝ≥0) : ℝ), x)) with hΦdef
  have hΦ : Measurable Φ := hF.comp (Measurable.of_eval fun s =>
    measurable_const.sub (measurable_pi_apply _))
  have h1 := MinkowskiContent.Coarse.lintegral_mul_tilt_bandField hW ht x γ hΦ
  have hG : Measurable fun w : C(ℝ≥0, ℝ) => F (fun s : ℝ≥0 => a + w (min s t')) :=
    hF.comp (Measurable.of_eval fun s => measurable_const.add (continuous_eval_const _).measurable)
  rw [← MinkowskiContent.Filtration.map_neg_incrPath hW le_rfl x,
    lintegral_map hG (MinkowskiContent.Filtration.measurable_neg_incrPath 0 x)]
  refine Eq.trans (lintegral_congr fun ω => ?_) (h1.trans (lintegral_congr fun ω => ?_))
  · rfl
  · simp only [hΦdef]
    congr 1
    funext s
    have hst : ((min s t' : ℝ≥0) : ℝ) ≤ t := by
      have : ((min s t' : ℝ≥0) : ℝ) ≤ (t' : ℝ) := by exact_mod_cast min_le_right s t'
      rwa [ht', Real.coe_toNNReal _ ht] at this
    have hs0 : (0 : ℝ) ≤ ((min s t' : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
    rw [min_eq_left hst, sub_self, ConformalDimension.Chaos.bandG_self hs0, ContinuousMap.neg_apply,
      MinkowskiContent.Filtration.incrPath_apply, zero_add, ConformalDimension.Chaos.bandField_of_nonpos le_rfl,
      sub_zero]
    ring

/-- **The omitted-past estimates at δ = 0** (graph node `MK:s12-omitted-past-estimates`, [MK] l. 1813–1834). Fix the
profile box `U = B̄(0, ρ)` and `C = omitConst d γ ρ` (it depends only on `U`, the kernel `k` and `γ`). For every white
noise, all `0 ≤ L ≤ t` (in particular `L = mℓ`, `t ≥ L`), every `x`, `z, z' ∈ U`, with `R = R_{t,L,x}` the omitted past
(`pastProf`), `g = g_{t,x}` the full profile (`prof`) and `g^{[L]} = g^{[L]}_{t,x}` the retained profile (`winProf`):
* (tilted height) under the γ-tilt `e^{γX_t(x) − γ²t/2}`, `(Y^a_{s∧t}(x))_s` is a Brownian motion started at `a` with
  drift `δ = Q − γ = 0`;
* (variances) `E(R(z) − R(z'))² ≤ C e^{−2L} |z − z'|²`, and `≤ C |z − z'|²` for `g` and `g^{[L]}` (all centred);
* (joint covariances with the path) `sup_{s≥0} |Cov(X_s(x), R(z) − R(z'))| ≤ C e^{−2L} |z − z'|`, and `≤ C |z − z'|` for
  `g` and `g^{[L]}`;
* (tilted means) under the tilt the triple `(X_t(x), g, g^{[L]})` is shifted by `(γt, γm_t, γm_L)` (Cameron–Martin, all
  measurable functionals), so `R = g − g^{[L]}` is shifted by the deterministic `γ(m_t − m_L)`, with
  `‖γ(m_t − m_L)‖ ≤ C e^{−2L}`, `‖γm_t‖ ≤ C`, `‖γm_L‖ ≤ C`; `E R(z) = 0`;
* (base values) `R(0) = g(0) = g^{[L]}(0) = 0`.
These are joint covariance estimates; no independence of the profiles is used. -/
theorem s12_omitted_past_estimates [NeZero d] (hW : IsWhiteNoise P W) (γ : ℝ) (hρ : 0 ≤ ρ) {L t : ℝ}
    (hL : 0 ≤ L) (hLt : L ≤ t) (x : Rd d) :
    (∀ (a : ℝ) {F : (ℝ≥0 → ℝ) → ℝ≥0∞}, Measurable F →
      ∫⁻ ω, F (fun s : ℝ≥0 => height P W γ a (min s t.toNNReal : ℝ≥0) x ω) *
          ENNReal.ofReal (Real.exp (γ * bandField P W t x ω - γ ^ 2 * t / 2)) ∂P =
        ∫⁻ w, F (fun s : ℝ≥0 => a + w (min s t.toNNReal)) ∂BouRabeeGwynne.realWienerLaw) ∧
    (∀ z z' : PBall d ρ, ∫ ω, (pastProf P W ρ L t x ω z - pastProf P W ρ L t x ω z') ^ 2 ∂P ≤
      omitConst d γ ρ * Real.exp (-2 * L) * ‖(z : Rd d) - z'‖ ^ 2) ∧
    (∀ z z' : PBall d ρ, ∫ ω, (prof P W ρ t x ω z - prof P W ρ t x ω z') ^ 2 ∂P ≤
      omitConst d γ ρ * ‖(z : Rd d) - z'‖ ^ 2) ∧
    (∀ z z' : PBall d ρ, ∫ ω, (winProf P W ρ L t x ω z - winProf P W ρ L t x ω z') ^ 2 ∂P ≤
      omitConst d γ ρ * ‖(z : Rd d) - z'‖ ^ 2) ∧
    (∀ s : ℝ, 0 ≤ s → ∀ z z' : PBall d ρ,
      |cov[bandField P W s x, fun ω => pastProf P W ρ L t x ω z - pastProf P W ρ L t x ω z'; P]| ≤
        omitConst d γ ρ * Real.exp (-2 * L) * ‖(z : Rd d) - z'‖) ∧
    (∀ s : ℝ, 0 ≤ s → ∀ z z' : PBall d ρ,
      |cov[bandField P W s x, fun ω => prof P W ρ t x ω z - prof P W ρ t x ω z'; P]| ≤
        omitConst d γ ρ * ‖(z : Rd d) - z'‖) ∧
    (∀ s : ℝ, 0 ≤ s → ∀ z z' : PBall d ρ,
      |cov[bandField P W s x, fun ω => winProf P W ρ L t x ω z - winProf P W ρ L t x ω z'; P]| ≤
        omitConst d γ ρ * ‖(z : Rd d) - z'‖) ∧
    (∀ {Ψ : ℝ × C(PBall d ρ, ℝ) × C(PBall d ρ, ℝ) → ℝ≥0∞}, Measurable Ψ →
      ∫⁻ ω, Ψ (bandField P W t x ω, prof P W ρ t x ω, winProf P W ρ L t x ω) *
          ENNReal.ofReal (Real.exp (γ * bandField P W t x ω - γ ^ 2 * t / 2)) ∂P =
        ∫⁻ ω, Ψ (bandField P W t x ω + γ * t, prof P W ρ t x ω + γ • meanTC ρ t,
          winProf P W ρ L t x ω + γ • meanTC ρ L) ∂P) ∧
    (∀ ω, pastProf P W ρ L t x ω = prof P W ρ t x ω - winProf P W ρ L t x ω) ∧
    ‖(γ • (meanTC ρ t - meanTC ρ L) : C(PBall d ρ, ℝ))‖ ≤ omitConst d γ ρ * Real.exp (-2 * L) ∧
    ‖(γ • meanTC ρ t : C(PBall d ρ, ℝ))‖ ≤ omitConst d γ ρ ∧
    ‖(γ • meanTC ρ L : C(PBall d ρ, ℝ))‖ ≤ omitConst d γ ρ ∧
    (∀ z : PBall d ρ, ∫ ω, pastProf P W ρ L t x ω z ∂P = 0) ∧
    (∀ ω, pastProf P W ρ L t x ω ⟨0, Metric.mem_closedBall_self hρ⟩ = 0 ∧
      prof P W ρ t x ω ⟨0, Metric.mem_closedBall_self hρ⟩ = 0 ∧
      winProf P W ρ L t x ω ⟨0, Metric.mem_closedBall_self hρ⟩ = 0) := by
  have := hW.isProbabilityMeasure
  have ht : 0 ≤ t := hL.trans hLt
  have htL : 0 ≤ t - L := sub_nonneg.2 hLt
  obtain ⟨hC1, hC2, hC3⟩ := omitConst_ge (d := d) γ hρ
  have hC0 : 0 ≤ omitConst d γ ρ := le_trans ConformalDimension.Chaos.bandL_nonneg hC1
  have hE := Real.exp_pos (-2 * L)
  have hE1 : Real.exp (-2 * L) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hHF := ConformalDimension.Chaos.isBandField_bandField hW (P := P)
  -- the covariance with the past and the full profile
  have hcovR : ∀ s : ℝ, 0 ≤ s → ∀ z z' : PBall d ρ,
      |cov[bandField P W s x, fun ω => pastProf P W ρ L t x ω z - pastProf P W ρ L t x ω z'; P]| ≤
        kkF d * ρ / 2 * Real.exp (-2 * L) * ‖(z : Rd d) - z'‖ := by
    intro s hs z z'
    have e : (fun ω => pastProf P W ρ L t x ω z - pastProf P W ρ L t x ω z') = fun ω =>
        bandField P W (t - L) (x + Real.exp (-t) • (z : Rd d)) ω -
          bandField P W (t - L) (x + Real.exp (-t) • (z' : Rd d)) ω := by
      funext ω; simp only [MinkowskiContent.Profile.pastProf_apply]; ring
    rw [e]
    have h := abs_cov_bandField_diff_le hW hs htL (by linarith : t - L ≤ t) x
      (MinkowskiContent.Profile.norm_pball_le z) (MinkowskiContent.Profile.norm_pball_le z')
    rwa [show t - (t - L) = L by ring] at h
  have hcovg : ∀ s : ℝ, 0 ≤ s → ∀ z z' : PBall d ρ,
      |cov[bandField P W s x, fun ω => prof P W ρ t x ω z - prof P W ρ t x ω z'; P]| ≤
        kkF d * ρ / 2 * ‖(z : Rd d) - z'‖ := by
    intro s hs z z'
    have e : (fun ω => prof P W ρ t x ω z - prof P W ρ t x ω z') = fun ω =>
        bandField P W t (x + Real.exp (-t) • (z : Rd d)) ω -
          bandField P W t (x + Real.exp (-t) • (z' : Rd d)) ω := by
      funext ω; simp only [MinkowskiContent.Profile.prof_apply]; ring
    rw [e]
    have h := abs_cov_bandField_diff_le hW hs ht le_rfl x
      (MinkowskiContent.Profile.norm_pball_le z) (MinkowskiContent.Profile.norm_pball_le z')
    rwa [sub_self, mul_zero, Real.exp_zero, mul_one] at h
  have hFn := kkF_nonneg (d := d)
  have hk2 : kkF d * ρ / 2 ≤ omitConst d γ ρ := by nlinarith [mul_nonneg hFn hρ]
  refine ⟨fun a F hF => lintegral_tilt_height_eq_wiener hW γ ht x a hF, fun z z' => ?_, fun z z' => ?_,
    fun z z' => ?_, fun s hs z z' => ?_, fun s hs z z' => ?_, fun s hs z z' => ?_,
    fun {Ψ} hΨ => MinkowskiContent.Profile.lintegral_mul_tilt_prof hW ρ hL hLt x γ hΨ, fun ω => ?_, ?_, ?_, ?_,
    fun z => ?_, fun ω => ?_⟩
  · refine (MinkowskiContent.Profile.integral_pastProf_sub_sq_le hW ρ L t x z z').trans ?_
    have := sq_nonneg ‖(z : Rd d) - z'‖
    nlinarith [mul_le_mul_of_nonneg_left hC1 (mul_nonneg hE.le this)]
  · refine (MinkowskiContent.Profile.integral_prof_sub_sq_le hW ρ t x z z').trans ?_
    exact mul_le_mul_of_nonneg_right hC1 (sq_nonneg _)
  · refine (MinkowskiContent.Profile.integral_winProf_sub_sq_le hW ρ hL hLt x z z').trans ?_
    exact mul_le_mul_of_nonneg_right hC1 (sq_nonneg _)
  · refine (hcovR s hs z z').trans ?_
    have h := mul_le_mul_of_nonneg_right hk2 (mul_nonneg hE.le (norm_nonneg ((z : Rd d) - z')))
    calc kkF d * ρ / 2 * Real.exp (-2 * L) * ‖(z : Rd d) - z'‖
        = kkF d * ρ / 2 * (Real.exp (-2 * L) * ‖(z : Rd d) - z'‖) := by ring
      _ ≤ omitConst d γ ρ * (Real.exp (-2 * L) * ‖(z : Rd d) - z'‖) := h
      _ = omitConst d γ ρ * Real.exp (-2 * L) * ‖(z : Rd d) - z'‖ := by ring
  · exact (hcovg s hs z z').trans (mul_le_mul_of_nonneg_right hk2 (norm_nonneg _))
  · -- `g^{[L]}(z) − g^{[L]}(z') = (g(z) − g(z')) − (R(z) − R(z'))`
    have e : (fun ω => winProf P W ρ L t x ω z - winProf P W ρ L t x ω z') = fun ω =>
        (prof P W ρ t x ω z - prof P W ρ t x ω z') - (pastProf P W ρ L t x ω z - pastProf P W ρ L t x ω z') := by
      funext ω
      simp only [MinkowskiContent.Profile.prof_apply, MinkowskiContent.Profile.winProf_apply,
        MinkowskiContent.Profile.pastProf_apply, MinkowskiContent.Profile.winIncr]
      ring
    have hm : ∀ (r : ℝ) (y : Rd d), MemLp (bandField P W r y) 2 P := fun r y =>
      MinkowskiContent.Coarse.memLp_bandField hW r y
    have hmg : MemLp (fun ω => prof P W ρ t x ω z - prof P W ρ t x ω z') 2 P := by
      simp only [MinkowskiContent.Profile.prof_apply]
      exact ((hm _ _).sub (hm _ _)).sub ((hm _ _).sub (hm _ _))
    have hmR : MemLp (fun ω => pastProf P W ρ L t x ω z - pastProf P W ρ L t x ω z') 2 P := by
      simp only [MinkowskiContent.Profile.pastProf_apply]
      exact ((hm _ _).sub (hm _ _)).sub ((hm _ _).sub (hm _ _))
    rw [e, covariance_fun_sub_right (hm s x) hmg hmR]
    refine (abs_sub _ _).trans ?_
    have h1 := hcovg s hs z z'
    have h2 := hcovR s hs z z'
    have hn := norm_nonneg ((z : Rd d) - z')
    have hk0 : 0 ≤ kkF d * ρ / 2 := by positivity
    have h3 : kkF d * ρ / 2 * Real.exp (-2 * L) * ‖(z : Rd d) - z'‖ ≤ kkF d * ρ / 2 * ‖(z : Rd d) - z'‖ := by
      have h4 := mul_le_mul_of_nonneg_left hE1 (mul_nonneg hk0 hn)
      calc kkF d * ρ / 2 * Real.exp (-2 * L) * ‖(z : Rd d) - z'‖
          = kkF d * ρ / 2 * ‖(z : Rd d) - z'‖ * Real.exp (-2 * L) := by ring
        _ ≤ kkF d * ρ / 2 * ‖(z : Rd d) - z'‖ * 1 := h4
        _ = kkF d * ρ / 2 * ‖(z : Rd d) - z'‖ := mul_one _
    have h5 : kkF d * ρ * ‖(z : Rd d) - z'‖ ≤ omitConst d γ ρ * ‖(z : Rd d) - z'‖ :=
      mul_le_mul_of_nonneg_right hC2 hn
    linarith
  · rw [MinkowskiContent.Profile.prof_eq_add P W ρ L t x ω]; abel
  · rw [norm_smul, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (MinkowskiContent.Profile.norm_meanTC_sub_meanTC_le hL hLt)
      (abs_nonneg γ)).trans ?_
    have h : |γ| * (kkC d * ρ ^ 2 * Real.exp (-2 * L) / 2) = |γ| * (kkC d * ρ ^ 2 / 2) * Real.exp (-2 * L) := by
      ring
    rw [h]
    exact mul_le_mul_of_nonneg_right hC3 hE.le
  · exact (MinkowskiContent.CoarseOcc.norm_smul_meanTC_le γ ht).trans hC3
  · exact (MinkowskiContent.CoarseOcc.norm_smul_meanTC_le γ hL).trans hC3
  · simp only [MinkowskiContent.Profile.pastProf_apply]
    rw [integral_sub (hHF.integrable hW _ _) (hHF.integrable hW _ _), hHF.integral_eq_zero hW,
      hHF.integral_eq_zero hW, sub_zero]
  · refine ⟨MinkowskiContent.Profile.pastProf_zero ρ L t x ω hρ, ?_, ?_⟩
    · simp only [MinkowskiContent.Profile.prof_apply, smul_zero, add_zero, sub_self]
    · simp only [MinkowskiContent.Profile.winProf_apply, smul_zero, add_zero, sub_self]

end CriticalCase.MK.CoarseOcc
