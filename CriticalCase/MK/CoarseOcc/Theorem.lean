import CriticalCase.MK.CoarseOcc.Window124
import CriticalCase.Chaos.Defs

/-!
# Theorem 12.1 at δ = 0: the fixed weight (packet CO0)

Source: MK l. 1790–1906 (Theorem 12.1 and its proof), at δ = 0 (`Q = γ`, `γ² = 2d`); graph nodes
`MK:thm12.1#apply-thm11.2-psiL`, `MK:thm12.1#fixed-weight-limit`, `MK:thm12.1#killing-on-barrier`,
`MK:thm12.1#window-borel-cantelli`. Template: `MinkowskiContent.CoarseOcc.theorem12_1_fixed` (whose `IsParam` premise
needs δ > 0).

**`_of` form (plan rule D-6, ruling CR16).** `theorem12_1_fixed_crit_of` takes, as hypotheses, the headlines of the two
predecessor packets that had not landed when this packet started: CO-M (`COMHead`, the statement of
`isEnvelope_psiW_crit`) and OCC-B (`OCCBHead`, the statement of `exists_theorem11_2_B_crit`), with their `Type*` binders
read at `Type` (the universe of `BOccAt`). Both have landed; the unconditional `theorem12_1_fixed_crit` is in `BOcc`.

* `charConst_psiW_crit` — the Mellin identity `c_{ψ_L} = c^{[L]}` at δ = 0 (twin of `charConst_psiW`; the integrability
  of `ψ_L` comes from the envelope (CO-M's headline) instead of the `IsParam` computation).
* `aemeasurable_of_isHarmLimCrit` — the characterized limit `H^a_∞(w)` is a.e.-measurable.
* **`theorem12_1_fixed_crit_of`** — fixed weight: a.s. on `E_a(K)`, `S_{T_j}(w) → c_φ H^a_∞(w)` along `T_j = √j + b₀`.
  Steps: window `L = ℓ⌊εT/ℓ⌋`; the killed first generations and the killed omitted past (`Window124`: OT's tuple
  comparison and KC-A's sampled Green bound, **(12.4) uniform in `T`**); on `E_a(K)` killed = unkilled
  (`#killing-on-barrier`); OCC-B's (11.3) for `ψ_L` with the window marks (`#apply-thm11.2-psiL`); summed Borel–Cantelli
  along `T_k ≥ 1` (`#window-borel-cantelli`); the Mellin identity and (G*4) for the constants.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

open HigherDimLFPP (Rd WN IsWhiteNoise)
open HigherDimLQGMetric (wnsSigma)

namespace CriticalCase.MK.CoarseOcc

open MinkowskiContent
open MinkowskiContent.Filtration (height alive)
open MinkowskiContent.Chaos (barrier)
open MinkowskiContent.Profile (PBall ProfChar prof winProf refPairLaw tiltPairLaw winLaw gWin stdP profLaw cPhi)
open MinkowskiContent.Occupation (IsMarks IsEnvelope occJ occJW charConst meanChar)
open MinkowskiContent.CoarseOcc (psiW winMk profOcc absGen firstGens pastErr exists_lintegral_exp_norm_gWin_le
  tiltPairLaw_prod_eq)

variable {d : ℕ}

/-! ## The two predecessor headlines (binders of the conditional theorems) -/

/-- CO-M's headline `CriticalCase.MK.Crit.isEnvelope_psiW_crit` (plan `PACKETS-MK.md`), with `𝒵 : Type`. -/
def COMHead (d : ℕ) [NeZero d] : Prop :=
  ∀ {γ : ℝ} (_hγ : 0 < γ) (_hγd : γ ^ 2 = 2 * d) {ρ : ℝ} (_hρ : 0 < ρ)
    {𝒵 : Type} [MeasurableSpace 𝒵] {ν : Measure 𝒵} [SFinite ν] {φ : ℝ → C(PBall d ρ, ℝ) → 𝒵 → ℝ}
    {η κ C P' : ℝ} (_hφ1 : ProfChar ν φ γ η κ C 1) (_hφP : ProfChar ν φ γ η κ C P') (_hC : 0 ≤ C) {p : ℝ}
    (_hp1 : 1 ≤ p) (_hpP : p ≤ P') {η₀ : ℝ} (_hη₀ : 0 ≤ η₀) (_hη₀η : η₀ ≤ η),
    ∃ K : ℝ, 0 ≤ K ∧ ∀ L : ℝ, 0 ≤ L →
      Occupation.IsEnvelope ((refPairLaw d ρ L).prod ν) (CoarseOcc.psiW d γ L φ) γ η₀ p
        (K * Real.exp (2 * η₀ ^ 2 * L)) (K * Real.exp ((d * (p - 1) + 2 * η₀ ^ 2) * L))

/-- OCC-B's headline `CriticalCase.MK.Occupation.exists_theorem11_2_B_crit` (plan `PACKETS-MK.md`), with `Ω : Type`. -/
def OCCBHead (d : ℕ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
    (_hW : IsWhiteNoise P W) {γ : ℝ} (_hγ : 0 < γ) (_hγd : γ ^ 2 = 2 * d) {a : ℝ}
    (_ha : 0 < a) {t₀ ℓ : ℝ} (_ht₀ : 0 ≤ t₀) (_hℓ : 0 < ℓ) (R : ℝ) {η p : ℝ} (_hp1 : 1 < p) (_hp2 : p < 3 / 2)
    (_hη : 0 < η) {w : Rd d → ℝ} (_hwm : Measurable w) (_hwc : HasCompactSupport w) {Cw : ℝ} (_hCw : ∀ x, |w x| ≤ Cw)
    {Hinf : (Rd d → ℝ) → Ω → ℝ} (_hH : CriticalCase.Chaos.IsHarmLimCrit P W γ a Hinf),
    ∃ C c₀ : ℝ, 0 ≤ C ∧ 0 < c₀ ∧ ∀ {𝒵 : Type} [MeasurableSpace 𝒵] (Z : ℕ → Rd d → Ω → 𝒵) (ν : Measure 𝒵)
      (φ : ℝ → 𝒵 → ℝ) (A₁ Ap : ℝ), IsMarks P W R t₀ ℓ Z ν → IsEnvelope ν φ γ η p A₁ Ap → 0 ≤ A₁ → 0 ≤ Ap →
      ∀ T : ℝ, 1 ≤ T →
        ∫⁻ ω, ‖occJ P W γ γ a t₀ ℓ T φ Z w ω - charConst γ ℓ ν φ * Hinf w ω‖ₑ ^ p ∂P ≤
          ENNReal.ofReal (C * (A₁ ^ p * Real.exp (-(c₀ * p * T)) +
            Ap * (1 + T) ^ (2 * p - 2) * Real.exp (-((p - 1) * γ * T))))

/-! ## The Mellin identity at δ = 0 -/

section Mellin

variable {𝒵 : Type*} [MeasurableSpace 𝒵] {ρ : ℝ}

/-- **The Mellin identity** `c_{ψ_L} = c^{[L]}` at δ = 0 (MK l. 1894–1901; twin of
`MinkowskiContent.CoarseOcc.charConst_psiW`): given the integrability bound `∫|ψ_L(v, ·)| ≤ A₁ e^{−γv − η₀|v|}` (the
envelope of CO-M's headline), the constant of Theorem 11.2 for `ψ_L` against `refPairLaw d ρ L ⊗ ν` is
`cPhi ℓ γ (winLaw d ρ γ L) ν φ`. -/
theorem charConst_psiW_crit [NeZero d] {γ : ℝ} (hγd : γ ^ 2 = 2 * d) (hρ : 0 < ρ) {ν : Measure 𝒵}
    [IsProbabilityMeasure ν] {φ : ℝ → C(PBall d ρ, ℝ) → 𝒵 → ℝ} {η κ C : ℝ} (hφ : ProfChar ν φ γ η κ C 1)
    (hC : 0 ≤ C) (hη : 0 < η) (ℓ : ℝ) {L : ℝ} (hL : 0 ≤ L) {η₀ A₁ : ℝ} (hη₀ : 0 < η₀)
    (hψ1 : ∀ v, ∫⁻ q, ‖psiW d γ L φ v q‖ₑ ∂((refPairLaw d ρ L).prod ν) ≤
      ENNReal.ofReal (A₁ * Real.exp (-(γ * v) - η₀ * |v|))) :
    charConst γ ℓ ((refPairLaw d ρ L).prod ν) (psiW d γ L φ) = cPhi ℓ γ (winLaw d ρ γ L) ν φ := by
  unfold charConst cPhi meanChar
  congr 1
  have hφm := hφ.measurable
  set μν := (refPairLaw d ρ L).prod ν with hμν
  set I : C(PBall d ρ, ℝ) × 𝒵 → ℝ := fun p => ∫ u, Real.exp (γ * u) * φ u p.1 p.2 with hIdef
  -- moments of the windows
  obtain ⟨Kg', hKg'0, hKg'⟩ := exists_lintegral_exp_norm_gWin_le (d := d) hρ γ hC
  have hwin : ∫⁻ g, ENNReal.ofReal (Real.exp (C * ‖g‖)) ∂(winLaw d ρ γ L) ≤ ENNReal.ofReal Kg' := by
    have hm : Measurable fun g : C(PBall d ρ, ℝ) => ENNReal.ofReal (Real.exp (C * ‖g‖)) :=
      (Real.measurable_exp.comp (measurable_const.mul continuous_norm.measurable)).ennreal_ofReal
    rw [winLaw, lintegral_map hm (MinkowskiContent.Profile.measurable_gWin ρ γ L)]
    exact hKg' L hL
  have hexp : ∀ (η' A u : ℝ), ENNReal.ofReal (Real.exp (γ * u)) * ENNReal.ofReal (A * Real.exp (-(γ * u) - η' * |u|)) =
      ENNReal.ofReal (A * Real.exp (-(η' * |u - 0|))) := by
    intro η' A u
    rcases le_or_gt 0 A with hA | hA
    · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, sub_zero]
      congr 1
      rw [mul_left_comm, ← Real.exp_add]
      congr 2; ring
    · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hA.le (Real.exp_pos _).le),
        ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hA.le (Real.exp_pos _).le), mul_zero]
  have hfin : ∀ η' : ℝ, 0 < η' → ∀ A : ℝ, ∫⁻ u, ENNReal.ofReal (A * Real.exp (-(η' * |u - 0|))) < ⊤ := by
    intro η' hη' A
    rcases le_or_gt 0 A with hA | hA
    · have e : ∀ u : ℝ, ENNReal.ofReal (A * Real.exp (-(η' * |u - 0|))) =
          ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-(η' * |u - 0|))) := fun u => ENNReal.ofReal_mul hA
      simp_rw [e]
      rw [lintegral_const_mul _ (MinkowskiContent.Occupation.measurable_exp_neg_abs_sub η' 0),
        MinkowskiContent.Occupation.lintegral_exp_neg_abs_sub hη' 0]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    · simp_rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hA.le (Real.exp_pos _).le)]
      simp
  -- (1) the left side: Fubini and the translation `u = v + γL − β`
  have hF1m : Measurable fun p : ℝ × ((ℝ × C(PBall d ρ, ℝ)) × 𝒵) =>
      Real.exp (γ * p.1) * psiW d γ L φ p.1 p.2 :=
    (Real.measurable_exp.comp (measurable_const.mul measurable_fst)).mul (measurable_const.mul
      (hφm.comp (((measurable_fst.add_const _).sub measurable_snd.fst.fst).prodMk
        (measurable_snd.fst.snd.prodMk measurable_snd.snd))))
  have hint1 : Integrable (fun p : ℝ × ((ℝ × C(PBall d ρ, ℝ)) × 𝒵) =>
      Real.exp (γ * p.1) * psiW d γ L φ p.1 p.2) (volume.prod μν) := by
    refine ⟨hF1m.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hF1m.enorm.aemeasurable]
    refine lt_of_le_of_lt (lintegral_mono fun v => ?_) (hfin η₀ hη₀ A₁)
    have e : ∀ q, ‖Real.exp (γ * (v, q).1) * psiW d γ L φ (v, q).1 (v, q).2‖ₑ =
        ENNReal.ofReal (Real.exp (γ * v)) * ‖psiW d γ L φ v q‖ₑ := fun q => by
      rw [enorm_mul, Real.enorm_of_nonneg (Real.exp_pos _).le]
    simp_rw [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hexp η₀]
    exact mul_le_mul' le_rfl (hψ1 v)
  have hL1 : ∫ v, Real.exp (γ * v) * ∫ q, psiW d γ L φ v q ∂μν =
      ∫ q, Real.exp (γ * q.1.1 - γ ^ 2 * L / 2) * I (q.1.2, q.2) ∂μν := by
    have e1 : ∀ v, Real.exp (γ * v) * ∫ q, psiW d γ L φ v q ∂μν =
        ∫ q, Real.exp (γ * v) * psiW d γ L φ v q ∂μν := fun v => (integral_const_mul _ _).symm
    simp_rw [e1]
    rw [integral_integral_swap hint1]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp only [psiW, hIdef]
    set c : ℝ := γ * L - q.1.1 with hc
    have e2 : ∀ v : ℝ, Real.exp (γ * v) * (Real.exp (d * L) * φ (v + γ * L - q.1.1) q.1.2 q.2) =
        (fun u => Real.exp (γ * (u - c)) * (Real.exp (d * L) * φ u q.1.2 q.2)) (v + c) := by
      intro v
      simp only [hc, add_sub_cancel_right]
      rw [add_sub_assoc]
    simp_rw [e2]
    rw [integral_add_right_eq_self (fun u => Real.exp (γ * (u - c)) * (Real.exp (d * L) * φ u q.1.2 q.2)) c]
    have e3 : ∀ u : ℝ, Real.exp (γ * (u - c)) * (Real.exp (d * L) * φ u q.1.2 q.2) =
        Real.exp (γ * q.1.1 - γ ^ 2 * L / 2) * (Real.exp (γ * u) * φ u q.1.2 q.2) := by
      intro u
      have hd : (d : ℝ) = γ * γ - γ ^ 2 / 2 := by linarith
      have : Real.exp (γ * (u - c)) * Real.exp (d * L) =
          Real.exp (γ * q.1.1 - γ ^ 2 * L / 2) * Real.exp (γ * u) := by
        rw [← Real.exp_add, ← Real.exp_add, hc, hd]
        congr 1; ring
      calc Real.exp (γ * (u - c)) * (Real.exp (d * L) * φ u q.1.2 q.2)
          = (Real.exp (γ * (u - c)) * Real.exp (d * L)) * φ u q.1.2 q.2 := by ring
        _ = _ := by rw [this]; ring
    simp_rw [e3]
    exact integral_const_mul _ _
  -- (2) the right side: Fubini
  have hlw : ∀ u, ∫⁻ p, ‖φ u p.1 p.2‖ₑ ∂((winLaw d ρ γ L).prod ν) ≤
      ENNReal.ofReal (C * Kg' * Real.exp (-(γ * u) - η * |u|)) := by
    intro u
    have hm : Measurable fun p : C(PBall d ρ, ℝ) × 𝒵 => ‖φ u p.1 p.2‖ₑ :=
      (hφm.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))).enorm
    rw [lintegral_prod _ hm.aemeasurable]
    calc ∫⁻ g, ∫⁻ z, ‖φ u (g, z).1 (g, z).2‖ₑ ∂ν ∂(winLaw d ρ γ L)
        ≤ ∫⁻ g, ENNReal.ofReal (C * Real.exp (-(γ * u) - η * |u|)) *
            ENNReal.ofReal (Real.exp (C * ‖g‖)) ∂(winLaw d ρ γ L) := by
          refine lintegral_mono fun g => ?_
          refine le_trans (le_of_eq (lintegral_congr fun z => ?_)) ((hφ.lintegral_le u g).trans (le_of_eq ?_))
          · exact (ofReal_norm _).symm
          · rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
      _ = ENNReal.ofReal (C * Real.exp (-(γ * u) - η * |u|)) *
            ∫⁻ g, ENNReal.ofReal (Real.exp (C * ‖g‖)) ∂(winLaw d ρ γ L) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (C * Real.exp (-(γ * u) - η * |u|)) * ENNReal.ofReal Kg' := mul_le_mul' le_rfl hwin
      _ = ENNReal.ofReal (C * Kg' * Real.exp (-(γ * u) - η * |u|)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have hint3 : ∀ u, Integrable (fun p : C(PBall d ρ, ℝ) × 𝒵 => φ u p.1 p.2) ((winLaw d ρ γ L).prod ν) :=
    fun u => ⟨(hφm.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))).aestronglyMeasurable,
      (hlw u).trans_lt ENNReal.ofReal_lt_top⟩
  have hF2m : Measurable fun p : ℝ × (C(PBall d ρ, ℝ) × 𝒵) => Real.exp (γ * p.1) * φ p.1 p.2.1 p.2.2 :=
    (Real.measurable_exp.comp (measurable_const.mul measurable_fst)).mul
      (hφm.comp (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd)))
  have hint2 : Integrable (fun p : ℝ × (C(PBall d ρ, ℝ) × 𝒵) => Real.exp (γ * p.1) * φ p.1 p.2.1 p.2.2)
      (volume.prod ((winLaw d ρ γ L).prod ν)) := by
    refine ⟨hF2m.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hF2m.enorm.aemeasurable]
    refine lt_of_le_of_lt (lintegral_mono fun u => ?_) (hfin η hη (C * Kg'))
    have e : ∀ p : C(PBall d ρ, ℝ) × 𝒵, ‖Real.exp (γ * (u, p).1) * φ (u, p).1 (u, p).2.1 (u, p).2.2‖ₑ =
        ENNReal.ofReal (Real.exp (γ * u)) * ‖φ u p.1 p.2‖ₑ := fun p => by
      rw [enorm_mul, Real.enorm_of_nonneg (Real.exp_pos _).le]
    simp_rw [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hexp η]
    exact mul_le_mul' le_rfl (hlw u)
  have hR1 : ∫ u, Real.exp (γ * u) * ∫ g, ∫ z, φ u g z ∂ν ∂(winLaw d ρ γ L) =
      ∫ p, I p ∂((winLaw d ρ γ L).prod ν) := by
    have e1 : ∀ u, Real.exp (γ * u) * ∫ g, ∫ z, φ u g z ∂ν ∂(winLaw d ρ γ L) =
        ∫ p, Real.exp (γ * u) * φ u p.1 p.2 ∂((winLaw d ρ γ L).prod ν) := by
      intro u
      rw [integral_const_mul, integral_prod _ (hint3 u)]
    simp_rw [e1]
    exact integral_integral_swap hint2
  -- (3) `winLaw ⊗ ν` is the image of `tiltPairLaw ⊗ ν`
  have hIm : StronglyMeasurable I := by
    have h : StronglyMeasurable fun q : (C(PBall d ρ, ℝ) × 𝒵) × ℝ => Real.exp (γ * q.2) * φ q.2 q.1.1 q.1.2 :=
      ((Real.measurable_exp.comp (measurable_const.mul measurable_snd)).mul
        (hφm.comp (measurable_snd.prodMk (measurable_fst.fst.prodMk measurable_fst.snd)))).stronglyMeasurable
    exact h.integral_prod_right'
  have hmap : (winLaw d ρ γ L).prod ν =
      ((tiltPairLaw d ρ γ L).prod ν).map (Prod.map Prod.snd id) := by
    rw [← Measure.map_prod_map _ _ measurable_snd measurable_id, Measure.map_id,
      MinkowskiContent.Profile.map_snd_tiltPairLaw]
  have h3 : ∫ p, I p ∂((winLaw d ρ γ L).prod ν) = ∫ q, I (q.1.2, q.2) ∂((tiltPairLaw d ρ γ L).prod ν) := by
    rw [hmap, integral_map (measurable_snd.prodMap measurable_id).aemeasurable hIm.aestronglyMeasurable]
    rfl
  -- (4) the tilt, real form
  have h4 : ∫ q, I (q.1.2, q.2) ∂((tiltPairLaw d ρ γ L).prod ν) =
      ∫ q, Real.exp (γ * q.1.1 - γ ^ 2 * L / 2) * I (q.1.2, q.2) ∂μν := by
    have hD : Measurable fun q : (ℝ × C(PBall d ρ, ℝ)) × 𝒵 =>
        ENNReal.ofReal (Real.exp (γ * q.1.1 - γ ^ 2 * L / 2)) :=
      (Real.measurable_exp.comp ((measurable_const.mul measurable_fst.fst).sub_const _)).ennreal_ofReal
    rw [tiltPairLaw_prod_eq ρ hL γ ν, integral_withDensity_eq_integral_toReal_smul hD
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  rw [hL1, hR1, h3, h4]


end Mellin

/-! ## Theorem 12.1 at δ = 0 with a fixed weight -/

section Fixed

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} {𝒵 : Type} [MeasurableSpace 𝒵] {ρ : ℝ}

omit [MeasurableSpace 𝒵] in
/-- The characterized limit `H^a_∞(w)` (an a.s. limit of measurable occupations) is a.e.-measurable. -/
theorem aemeasurable_of_isHarmLimCrit {β a : ℝ} {Hinf : (Rd d → ℝ) → Ω → ℝ}
    (hH : CriticalCase.Chaos.IsHarmLimCrit P W β a Hinf) {w : Rd d → ℝ} (hwm : Measurable w) {Cw : ℝ}
    (hCw : ∀ x, |w x| ≤ Cw) (hwc : HasCompactSupport w) : AEMeasurable (Hinf w) P := by
  refine aemeasurable_of_tendsto_metrizable_ae' (fun n : ℕ => (Filtration.measurable_occ (P := P) (W := W) β a
    (Nat.cast_nonneg n)
    (CriticalCase.Chaos.measurable_harmonicH0 β) hwm).aemeasurable) ?_
  filter_upwards [hH w hwm ⟨Cw, hCw⟩ hwc] with ω hω
  exact hω.comp tendsto_natCast_atTop_atTop

/-- `T_k = √(k + N₀) + b₀ ≥ 1` for `N₀ ≥ ⌈(|b₀| + 1)²⌉`. -/
theorem one_le_sqrt_add (b₀ : ℝ) {N₀ : ℕ} (hN : ⌈(|b₀| + 1) ^ 2⌉₊ ≤ N₀) (k : ℕ) : 1 ≤ √((k + N₀ : ℕ) : ℝ) + b₀ := by
  have h1 : |b₀| + 1 ≤ √((k + N₀ : ℕ) : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ |b₀| + 1)]
    exact Real.sqrt_le_sqrt ((Nat.le_ceil _).trans (by exact_mod_cast hN.trans (Nat.le_add_left N₀ k)))
  linarith [neg_abs_le b₀]

/-- **Theorem 12.1 at δ = 0, fixed weight** (`MK:thm12.1#fixed-weight-limit`; MK l. 1790–1801, 1881–1901), conditional on CO-M's
and OCC-B's headlines: for marks with (Z1)–(Z3), a characteristic with (12.1)–(12.2) at `r = 1` and `r = P' > 1`,
`a > 0`, a bounded Borel weight `w` vanishing off the compact `K`, every real `b₀` and the characterized limit
`H^a_∞` of Lemma 10.1: a.s. on `E_a(K)`, `e^{−γT_j} Σ_n e^{dt_n} ∫ w φ(Y^a_{t_n}(x) − T_j, g_{t_n,x}, Z_n(x)) dx →
c_φ H^a_∞(w)`, `T_j = √j + b₀`. -/
theorem theorem12_1_fixed_crit_of [NeZero d] (hCOM : COMHead d) (hOCCB : OCCBHead d) (hW : IsWhiteNoise P W)
    {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) (hρ : 0 < ρ)
    {R t₀ ℓ : ℝ} (ht₀ : 0 ≤ t₀) (hℓ : 0 < ℓ) {Z : ℕ → Rd d → Ω → 𝒵} {ν : Measure 𝒵} [IsProbabilityMeasure ν]
    (hZ : IsMarks P W R t₀ ℓ Z ν) {φ : ℝ → C(PBall d ρ, ℝ) → 𝒵 → ℝ} {η κ C P' : ℝ} (hη : 0 < η) (hκ : 0 < κ)
    (hC : 0 ≤ C) (hP' : 1 < P') (hφ1 : ProfChar ν φ γ η κ C 1) (hφP : ProfChar ν φ γ η κ C P') {a : ℝ}
    (ha : 0 < a) {K : Set (Rd d)} (hK : IsCompact K) {w : Rd d → ℝ} (hwm : Measurable w) {Cw : ℝ}
    (hCw : ∀ x, |w x| ≤ Cw) (hwK : ∀ x, x ∉ K → w x = 0) (b₀ : ℝ) {Hinf : (Rd d → ℝ) → Ω → ℝ}
    (hH : CriticalCase.Chaos.IsHarmLimCrit P W γ a Hinf) :
    ∀ᵐ ω ∂P, ω ∈ barrier P W γ a K →
      Tendsto (fun j : ℕ => profOcc P W γ γ a ρ t₀ ℓ (√(j : ℝ) + b₀) φ Z (fun _ => w) ω) atTop
        (𝓝 (cPhi ℓ γ (profLaw d ρ γ) ν φ * Hinf w ω)) := by
  have := hW.isProbabilityMeasure
  have hwc : HasCompactSupport w := HasCompactSupport.intro hK hwK
  have hφm := hφ1.measurable
  set Bw : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal |w x| with hBwdef
  have hBw : Bw ≠ ⊤ := by
    have h := (MinkowskiContent.Occupation.integrable_of_compact hwm hwc hCw).2
    rw [HasFiniteIntegral] at h
    simp_rw [Real.enorm_eq_ofReal_abs] at h
    exact h.ne
  have htn : ∀ n : ℕ, 0 ≤ t₀ + n * ℓ := fun n => by positivity
  /- Step 0: the exponents, the rates and the window length. -/
  set p : ℝ := min P' (5 / 4) with hpdef
  have hp1 : 1 < p := lt_min hP' (by norm_num)
  have hp32 : p < 3 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  have hp2 : p ≤ 2 := by linarith
  have hpP : p ≤ P' := min_le_left _ _
  have hp0 : 0 < p := by linarith
  set η₀ : ℝ := η / 2 with hη₀def
  have hη₀ : 0 < η₀ := by positivity
  have hη₀η : η₀ ≤ η := by linarith
  set R' : ℝ := max R (ρ + 1) with hR'def
  obtain ⟨Kenv, hKenv0, hKenv⟩ := hCOM hγ hγd hρ hφ1 hφP hC hp1.le hpP hη₀.le hη₀η
  obtain ⟨CB, c₀, hCB0, hc₀, hB⟩ := hOCCB hW hγ hγd ha ht₀ hℓ R' hp1 hp32 hη₀ hwm hwc hCw hH
  obtain ⟨A₀, Kp, hA₀, hKp0, hpt⟩ := exists_point_killed_le (d := d) hγ hγd hρ.le hφ1 hη hκ hC
  have hptA : ∀ (t T : ℝ) (x : Rd d) {S : Set (Rd d)} {Zx : Ω → 𝒵}, 0 ≤ t →
      Measurable[wnsSigma P W S (Real.exp (-t))] Zx → P.map Zx = ν →
      ∫⁻ ω, (alive P W γ a t x).indicator (fun ω => ENNReal.ofReal (Real.exp (d * t) *
          |φ (height P W γ a t x ω - T) (prof P W ρ t x ω) (Zx ω)|)) ω ∂P ≤
        ENNReal.ofReal (Kp * Real.exp (γ * (T - a))) *
          ∫⁻ w in Killed.survSet (a + A₀) 0 t.toNNReal,
            ENNReal.ofReal (Real.exp (-(η * |a + w t.toNNReal - T|))) ∂BouRabeeGwynne.realWienerLaw :=
    fun t T x _ _ ht hZx hlaw => (hpt P W hW t 0 a T x le_rfl ht ha.le hZx hlaw).1
  have hptD : ∀ (t L T : ℝ) (x : Rd d) {S : Set (Rd d)} {Zx : Ω → 𝒵}, 0 ≤ L → L ≤ t →
      Measurable[wnsSigma P W S (Real.exp (-t))] Zx → P.map Zx = ν →
      ∫⁻ ω, (alive P W γ a t x).indicator (fun ω => ENNReal.ofReal (Real.exp (d * t) *
          |φ (height P W γ a t x ω - T) (prof P W ρ t x ω) (Zx ω) -
            φ (height P W γ a t x ω - T) (winProf P W ρ L t x ω) (Zx ω)|)) ω ∂P ≤
        ENNReal.ofReal (Kp * Real.exp (-(κ * L)) * Real.exp (γ * (T - a))) *
          ∫⁻ w in Killed.survSet (a + A₀) 0 t.toNNReal,
            ENNReal.ofReal (Real.exp (-(η * |a + w t.toNNReal - T|))) ∂BouRabeeGwynne.realWienerLaw :=
    fun t L T x _ _ hL hLt hZx hlaw => (hpt P W hW t L a T x hL hLt ha.le hZx hlaw).2
  obtain ⟨C4, hC4⟩ := hφ1.exists_abs_cPhi_winLaw_sub_le hC hη hκ hρ ℓ
  have hC40 : 0 ≤ C4 := by
    have h := hC4 0 le_rfl
    rw [mul_zero, neg_zero, Real.exp_zero, mul_one] at h
    exact (abs_nonneg _).trans h
  set v₁ : ℝ := 2 * η₀ ^ 2 with hv₁def
  set vp : ℝ := d * (p - 1) + 2 * η₀ ^ 2 with hvpdef
  have hv₁ : 0 ≤ v₁ := by positivity
  have hvp : 0 ≤ vp := by
    have : 0 ≤ (d : ℝ) * (p - 1) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    positivity
  set S : ℝ := 1 + 8 * √2 * (a + A₀) / (ℓ * η) with hSdef
  have hS : 0 ≤ S := by positivity
  set ε : ℝ := min (c₀ / (2 * (v₁ + 1))) (min ((p - 1) * γ / (2 * (vp + 1)))
    (η / (2 * ((η * 0 + η ^ 2) + 1)))) with hεdef
  have hε0 : 0 < ε := lt_min (by positivity) (lt_min (by
    have : 0 < p - 1 := by linarith
    positivity) (by positivity))
  have hε1 : v₁ * ε ≤ c₀ / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hv₁).trans (CoarseOcc.mul_div_two_mul_add_one_le hv₁ hc₀.le)
  have hε2 : vp * ε ≤ (p - 1) * γ / 2 :=
    (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hvp).trans
      (CoarseOcc.mul_div_two_mul_add_one_le hvp (by
        have : 0 < p - 1 := by linarith
        positivity))
  have hε3 : (η * 0 + η ^ 2) * ε ≤ η / 2 :=
    (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) (by positivity)).trans
      (CoarseOcc.mul_div_two_mul_add_one_le (by positivity) hη.le)
  set c : ℝ := min (κ * ε) (min (η / 2) (min (p * c₀ / 2) ((p - 1) * γ / 2))) with hcdef
  have hc : 0 < c := lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by
    have : 0 < p - 1 := by linarith
    positivity)))
  have hcκ : c ≤ κ * ε := min_le_left _ _
  have hcη : c ≤ η / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hc₀' : c ≤ p * c₀ / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcγ : c ≤ (p - 1) * γ / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  -- the sequence `T_k = √(k + N₀) + b₀ ≥ 1` and the windows `L_k = m_k ℓ`, `m_k = ⌊εT_k/ℓ⌋`
  set J : ℕ := ⌈(|b₀| + 1) ^ 2⌉₊ with hJ
  set j₀ : ℕ := ⌈b₀ ^ 2⌉₊ with hj₀
  set Tk : ℕ → ℝ := fun k => √((k + (J + j₀) : ℕ) : ℝ) + b₀ with hTkdef
  have hTk1 : ∀ k, 1 ≤ Tk k := fun k => one_le_sqrt_add b₀ (Nat.le_add_right J j₀) k
  have hTk : ∀ k, 0 ≤ Tk k := fun k => zero_le_one.trans (hTk1 k)
  set mk : ℕ → ℕ := fun k => ⌊ε * Tk k / ℓ⌋₊ with hmkdef
  have hwin : ∀ k, ((mk k : ℝ) ≤ ε * Tk k / ℓ) ∧ (mk k : ℝ) * ℓ ≤ ε * Tk k ∧ ε * Tk k - ℓ ≤ (mk k : ℝ) * ℓ :=
    fun k => CoarseOcc.floor_window_bounds hε0.le hℓ (hTk k)
  have hsum : Summable fun k => (1 + Tk k) ^ 2 * Real.exp (-(c * Tk k)) := by
    have h := (summable_nat_add_iff J).2 (CoarseOcc.summable_sq_mul_exp_neg hc b₀)
    refine h.congr fun k => ?_
    simp only [hTkdef, Nat.add_assoc, hj₀]
  have hsum0 : ∀ k, 0 ≤ (1 + Tk k) ^ 2 * Real.exp (-(c * Tk k)) := fun k => by positivity
  /- Steps 1–2: the killed first generations and the killed omitted past ((12.4), uniform in `T`). -/
  have hE1 : ∀ k, ∫⁻ ω, firstGensK P W γ γ a ρ t₀ ℓ (Tk k) φ Z w (mk k) ω ∂P ≤
      Bw * ENNReal.ofReal ((Kp * Real.exp (-(γ * a)) * Real.exp (η * a + (η * 0 + η ^ 2) * t₀) * (ε / ℓ)) *
        ((1 + Tk k) ^ 2 * Real.exp (-(c * Tk k)))) := by
    intro k
    refine (lintegral_firstGensK_le ht₀ hℓ hZ hφm hη.le hKp0 hptA hwm (Tk k) (mk k)).trans ?_
    refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
    have h := CoarseOcc.firstGens_real_le (K := Kp * Real.exp (-(γ * a))) (δ := 0) (a := a) (t₀ := t₀)
      (by positivity) hη.le le_rfl
      hℓ (hTk k) (Nat.cast_nonneg _) hε0.le (hwin k).1 (hwin k).2.1 hε3 hcη
    simp only [mul_zero, zero_add] at h ⊢
    exact h
  have hE2 : ∀ k, ∫⁻ ω, pastErrK P W γ γ a ρ t₀ ℓ (Tk k) φ Z w (mk k) ω ∂P ≤
      Bw * ENNReal.ofReal ((Kp * Real.exp (-(γ * a)) * Real.exp (κ * ℓ) * S) *
        ((1 + Tk k) ^ 2 * Real.exp (-(c * Tk k)))) := by
    intro k
    refine (lintegral_pastErrK_le ha ht₀ hℓ hZ hφm hη hKp0 hA₀ hptD hwm (Tk k) (mk k)).trans ?_
    refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
    have h1 : Kp * Real.exp (-(γ * a)) * (Real.exp (-(κ * (mk k * ℓ))) * S) ≤
        Kp * Real.exp (-(γ * a)) * (Real.exp (-(κ * (mk k * ℓ))) * (S * (1 + Tk k))) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) (by positivity)
      have := hTk k
      nlinarith
    exact h1.trans (CoarseOcc.pastErr_real_le (by positivity) hκ (hwin k).2.2 hcκ (hTk k) hS)
  /- Step 3: the retained window, OCC-B's (11.3) for `ψ_L` with the window marks. -/
  have hZk : ∀ k, IsMarks P W R' t₀ ℓ (winMk P W ρ t₀ ℓ (mk k) Z) ((refPairLaw d ρ (mk k * ℓ)).prod ν) :=
    fun k => CoarseOcc.isMarks_winMk hW hρ.le ht₀ hℓ hZ (le_max_right _ _) (le_max_left _ _) (mk k)
  have hE3 : ∀ k, ∫⁻ ω, ‖occJ P W γ γ a t₀ ℓ (Tk k) (psiW d γ (mk k * ℓ) φ) (winMk P W ρ t₀ ℓ (mk k) Z) w ω -
      charConst γ ℓ ((refPairLaw d ρ (mk k * ℓ)).prod ν) (psiW d γ (mk k * ℓ) φ) * Hinf w ω‖ₑ ^ p ∂P ≤
      ENNReal.ofReal ((CB * (Kenv ^ p + Kenv)) * ((1 + Tk k) ^ 2 * Real.exp (-(c * Tk k)))) := by
    intro k
    have hL : 0 ≤ (mk k : ℝ) * ℓ := by positivity
    refine (hB _ _ _ _ _ (hZk k) (hKenv _ hL) (by positivity) (by positivity) (Tk k) (hTk1 k)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hpow : (1 + Tk k) ^ (2 * p - 2) ≤ (1 + Tk k) ^ p :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [hTk k]) (by linarith)
    refine le_trans ?_ (CoarseOcc.windowB_real_le hCB0 hKenv0 hp1 hp2 (hTk k) (hwin k).2.1 hv₁ hvp hε1 hε2 hc₀' hcγ)
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hCB0
    have h0 : 0 ≤ Kenv * Real.exp ((d * (p - 1) + 2 * η₀ ^ 2) * (mk k * ℓ)) := by positivity
    have h1 : 0 ≤ Real.exp (-((p - 1) * γ * Tk k)) := (Real.exp_pos _).le
    calc Kenv * Real.exp ((d * (p - 1) + 2 * η₀ ^ 2) * (mk k * ℓ)) * (1 + Tk k) ^ (2 * p - 2) *
          Real.exp (-((p - 1) * γ * Tk k))
        ≤ Kenv * Real.exp ((d * (p - 1) + 2 * η₀ ^ 2) * (mk k * ℓ)) * (1 + Tk k) ^ p *
          Real.exp (-((p - 1) * γ * Tk k)) := by gcongr
      _ = _ := by rw [hvpdef]
  /- Step 5: summed Borel–Cantelli. -/
  have hA1 : ∀ᵐ ω ∂P, Tendsto (fun k => firstGensK P W γ γ a ρ t₀ ℓ (Tk k) φ Z w (mk k) ω) atTop (𝓝 0) := by
    refine CoarseOcc.ae_tendsto_zero_of_tsum_lintegral_ne_top' (fun k => ?_) ?_
    · exact (measurable_const.mul (Finset.measurable_fun_sum _ fun n _ =>
        measurable_absGenK hφm γ a (htn n) _ (hZ.meas n) hwm)).aemeasurable
    · exact ne_top_of_le_ne_top (CoarseOcc.tsum_mul_ofReal_ne_top hBw (by positivity) hsum0 hsum)
        (ENNReal.tsum_le_tsum hE1)
  have hA2 : ∀ᵐ ω ∂P, Tendsto (fun k => pastErrK P W γ γ a ρ t₀ ℓ (Tk k) φ Z w (mk k) ω) atTop (𝓝 0) := by
    refine CoarseOcc.ae_tendsto_zero_of_tsum_lintegral_ne_top' (fun k => ?_) ?_
    · exact (measurable_const.mul (Measurable.tsum fun n =>
        measurable_difGenK hφm γ a _ (htn _) _ (hZ.meas _) hwm)).aemeasurable
    · exact ne_top_of_le_ne_top (CoarseOcc.tsum_mul_ofReal_ne_top hBw (by positivity) hsum0 hsum)
        (ENNReal.tsum_le_tsum hE2)
  have hHm : AEMeasurable (Hinf w) P := aemeasurable_of_isHarmLimCrit hH hwm hCw hwc
  have hA3 : ∀ᵐ ω ∂P, Tendsto (fun k => occJ P W γ γ a t₀ ℓ (Tk k) (psiW d γ (mk k * ℓ) φ)
      (winMk P W ρ t₀ ℓ (mk k) Z) w ω - charConst γ ℓ ((refPairLaw d ρ (mk k * ℓ)).prod ν)
        (psiW d γ (mk k * ℓ) φ) * Hinf w ω) atTop (𝓝 0) := by
    refine MinkowskiContent.Occupation.ae_tendsto_zero_of_tsum_lintegral_ne_top hp0 (fun k => ?_) ?_
    · have hL : 0 ≤ (mk k : ℝ) * ℓ := by positivity
      exact (MinkowskiContent.Occupation.measurable_occJW γ a ht₀ hℓ γ _ (hKenv _ hL).meas (hZk k).meas
        fun _ => hwm).aemeasurable.sub (hHm.const_mul _)
    · refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hE3)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (by positivity) (hsum0 k))
        (hsum.mul_left _)]
      exact ENNReal.ofReal_ne_top
  have hA4 : ∀ᵐ ω ∂P, ∀ k, ∑' n : ℕ, absGenK P W γ a ρ (t₀ + n * ℓ) (Tk k) φ (Z n) w ω ≠ ⊤ := by
    refine ae_all_iff.2 fun k => ?_
    have h := lintegral_tsum_absGenK_le ha ht₀ hℓ hZ hφm hη hKp0 hA₀ hptA (ws := fun _ => w) (fun _ => hwm)
      (B := Bw) (fun _ => le_rfl) (Tk k)
    have hm : AEMeasurable (fun ω => ∑' n : ℕ, absGenK P W γ a ρ (t₀ + n * ℓ) (Tk k) φ (Z n) w ω) P :=
      (Measurable.tsum fun n => measurable_absGenK hφm γ a (htn n) _ (hZ.meas n) hwm).aemeasurable
    filter_upwards [ae_lt_top' hm (ne_top_of_le_ne_top (ENNReal.mul_ne_top hBw ENNReal.ofReal_ne_top) h)]
      with ω hω
    exact hω.ne
  /- Step 4: the constants of the windows converge to `c_φ`. -/
  have hTlim : Tendsto Tk atTop atTop :=
    tendsto_atTop_add_const_right _ b₀ (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat (J + j₀))))
  have hcconv : Tendsto (fun k => charConst γ ℓ ((refPairLaw d ρ (mk k * ℓ)).prod ν) (psiW d γ (mk k * ℓ) φ))
      atTop (𝓝 (cPhi ℓ γ (profLaw d ρ γ) ν φ)) := by
    have hck : ∀ k, charConst γ ℓ ((refPairLaw d ρ (mk k * ℓ)).prod ν) (psiW d γ (mk k * ℓ) φ) =
        cPhi ℓ γ (winLaw d ρ γ (mk k * ℓ)) ν φ := fun k =>
      charConst_psiW_crit hγd hρ hφ1 hC hη ℓ (by positivity) hη₀ (hKenv _ (by positivity)).one
    simp_rw [hck]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim0 : Tendsto (fun k => C4 * Real.exp (κ * ℓ) * Real.exp (-(κ * ε * Tk k))) atTop (𝓝 0) := by
      have h := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (hTlim.const_mul_atTop (by positivity : 0 < κ * ε))))
      have h2 := h.const_mul (C4 * Real.exp (κ * ℓ))
      rw [mul_zero] at h2
      refine h2.congr fun k => ?_
      simp only [Function.comp_apply]
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hlim0
    rw [Real.norm_eq_abs]
    refine (hC4 _ (by positivity)).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC40
    rw [← Real.exp_add, Real.exp_le_exp]
    have h := mul_le_mul_of_nonneg_left (hwin k).2.2 hκ.le
    rw [show κ * (ε * Tk k - ℓ) = κ * ε * Tk k - κ * ℓ by ring] at h
    linarith
  /- Conclusion on `E_a(K)`: killed = unkilled (`#killing-on-barrier`). -/
  filter_upwards [hA1, hA2, hA3, hA4] with ω h1 h2 h3 h4 hω
  have h1' : Tendsto (fun k => firstGens P W γ γ a ρ t₀ ℓ (Tk k) φ Z w (mk k) ω) atTop (𝓝 0) :=
    h1.congr fun k => firstGensK_eq_of_mem_barrier hwK (mk k) hω
  have h2' : Tendsto (fun k => pastErr P W γ γ a ρ t₀ ℓ (Tk k) φ Z w (mk k) ω) atTop (𝓝 0) :=
    h2.congr fun k => pastErrK_eq_of_mem_barrier hwK (mk k) hω
  have h4' : ∀ k, ∑' n : ℕ, absGen P W γ a ρ (t₀ + n * ℓ) (Tk k) φ (Z n) w ω ≠ ⊤ := fun k => by
    have e : ∀ n : ℕ, absGen P W γ a ρ (t₀ + n * ℓ) (Tk k) φ (Z n) w ω =
        absGenK P W γ a ρ (t₀ + n * ℓ) (Tk k) φ (Z n) w ω := fun n => (absGenK_eq_of_mem_barrier hwK hω).symm
    rw [tsum_congr e]
    exact h4 k
  have hev : ∀ᶠ k in atTop, pastErr P W γ γ a ρ t₀ ℓ (Tk k) φ Z w (mk k) ω ≠ ⊤ :=
    (h2'.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ≥0∞) < 1))).mono fun k hk => (hk.trans ENNReal.one_lt_top).ne
  have hdec : ∀ᶠ k in atTop, ‖profOcc P W γ γ a ρ t₀ ℓ (Tk k) φ Z (fun _ => w) ω -
      occJ P W γ γ a t₀ ℓ (Tk k) (psiW d γ (mk k * ℓ) φ) (winMk P W ρ t₀ ℓ (mk k) Z) w ω‖ ≤
      (firstGens P W γ γ a ρ t₀ ℓ (Tk k) φ Z w (mk k) ω +
        pastErr P W γ γ a ρ t₀ ℓ (Tk k) φ Z w (mk k) ω).toReal :=
    hev.mono fun k hk => by
      rw [Real.norm_eq_abs]
      exact CoarseOcc.abs_profOcc_sub_occJ_le hφm hZ.meas hwm hwK (mk k) hω (h4' k) hk
  have herr : Tendsto (fun k => (firstGens P W γ γ a ρ t₀ ℓ (Tk k) φ Z w (mk k) ω +
      pastErr P W γ γ a ρ t₀ ℓ (Tk k) φ Z w (mk k) ω).toReal) atTop (𝓝 0) := by
    have h12 := h1'.add h2'
    rw [add_zero] at h12
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h12
    rw [ENNReal.toReal_zero] at this
    exact this
  have hSJ := squeeze_zero_norm' hdec herr
  have hlim : Tendsto (fun k => profOcc P W γ γ a ρ t₀ ℓ (Tk k) φ Z (fun _ => w) ω) atTop
      (𝓝 (cPhi ℓ γ (profLaw d ρ γ) ν φ * Hinf w ω)) := by
    have h := (hSJ.add h3).add (hcconv.mul_const (Hinf w ω))
    rw [zero_add, zero_add] at h
    exact h.congr fun k => by ring
  rw [← tendsto_add_atTop_iff_nat (J + j₀)]
  exact hlim

end Fixed

end CriticalCase.MK.CoarseOcc
