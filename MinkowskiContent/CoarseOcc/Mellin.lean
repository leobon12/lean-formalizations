import MinkowskiContent.CoarseOcc.Window

/-!
# Occupation with the coarse profile: the constant of the window (blueprint C.12.1 Step 4)

Source: [MC] §12, proof of Theorem 12.1 ("In the Mellin integral for `c_{ψ_L}`, substitute `u = v + QL − B_L`…");
blueprint `blueprint/C.md` **C.12.1** Step 4.

* `tiltPairLaw_prod_eq` — `tiltPairLaw ⊗ ν = (refPairLaw ⊗ ν).withDensity e^{λβ − λ²L/2}` (MC-5's (G*3) with an
  independent mark);
* **`charConst_psiW`** — **the Mellin identity** `c_{ψ_L} = c^{[L]}`: MC-4's constant of the window characteristic
  `ψ_L` against `ν^{(L)} = refPairLaw d ρ L ⊗ ν` equals MC-5's `cPhi ℓ γ (winLaw d ρ γ L) ν φ`. Proof: Fubini, the
  translation `u = v + QL − β`, `e^{dL − γQL} = e^{−γ²L/2}`, the tilt of the pair law (real form, via `withDensity`), and
  `tiltPairLaw.map snd = winLaw` (MC-5).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)
open MinkowskiContent.Chaos (IsParam)
open MinkowskiContent.Profile (PBall ProfChar refPairLaw tiltPairLaw winLaw gWin stdP cPhi)
open MinkowskiContent.Occupation (charConst meanChar)

namespace MinkowskiContent.CoarseOcc

variable {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵] {ρ : ℝ}

/-- **The tilted pair law with an independent mark**: `tiltPairLaw ⊗ ν = (refPairLaw ⊗ ν).withDensity e^{λβ − λ²L/2}`. -/
theorem tiltPairLaw_prod_eq [NeZero d] (ρ : ℝ) {L : ℝ} (hL : 0 ≤ L) (lam : ℝ) (ν : Measure 𝒵) [SFinite ν] :
    (tiltPairLaw d ρ lam L).prod ν = ((refPairLaw d ρ L).prod ν).withDensity
      (fun q => ENNReal.ofReal (Real.exp (lam * q.1.1 - lam ^ 2 * L / 2))) := by
  have hD : Measurable fun q : (ℝ × C(PBall d ρ, ℝ)) × 𝒵 =>
      ENNReal.ofReal (Real.exp (lam * q.1.1 - lam ^ 2 * L / 2)) :=
    (Real.measurable_exp.comp ((measurable_const.mul measurable_fst.fst).sub_const _)).ennreal_ofReal
  ext s hs
  rw [withDensity_apply _ hs, Measure.prod_apply hs, ← lintegral_indicator hs,
    lintegral_prod _ (hD.indicator hs).aemeasurable,
    ← MinkowskiContent.Profile.lintegral_tilt_refPairLaw ρ hL lam (measurable_measure_prodMk_left hs)]
  refine lintegral_congr fun q1 => ?_
  have e : ∀ z, s.indicator (fun q : (ℝ × C(PBall d ρ, ℝ)) × 𝒵 =>
      ENNReal.ofReal (Real.exp (lam * q.1.1 - lam ^ 2 * L / 2))) (q1, z) =
      (Prod.mk q1 ⁻¹' s).indicator (fun _ => ENNReal.ofReal (Real.exp (lam * q1.1 - lam ^ 2 * L / 2))) z := by
    intro z
    by_cases h : (q1, z) ∈ s
    · rw [indicator_of_mem h, indicator_of_mem (show z ∈ Prod.mk q1 ⁻¹' s from h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (show z ∉ Prod.mk q1 ⁻¹' s from h)]
  simp_rw [e]
  rw [lintegral_indicator_const (measurable_prodMk_left hs), mul_comm]

/-- **The Mellin identity** `c_{ψ_L} = c^{[L]}` (blueprint C.12.1 Step 4): the constant of Theorem 11.2 for the window
characteristic `ψ_L` and the window mark law `refPairLaw d ρ L ⊗ ν` is `cPhi ℓ γ (winLaw d ρ γ L) ν φ`. -/
theorem charConst_psiW [NeZero d] {γ δ Q : ℝ} (hp : IsParam d γ δ Q) (hρ : 0 < ρ) {ν : Measure 𝒵}
    [IsProbabilityMeasure ν] {φ : ℝ → C(PBall d ρ, ℝ) → 𝒵 → ℝ} {η κ C : ℝ} (hφ : ProfChar ν φ γ η κ C 1)
    (hC : 0 ≤ C) (hη : 0 < η) (ℓ : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    charConst γ ℓ ((refPairLaw d ρ L).prod ν) (psiW d Q L φ) = cPhi ℓ γ (winLaw d ρ γ L) ν φ := by
  unfold charConst cPhi meanChar
  congr 1
  have hφm := hφ.measurable
  set μν := (refPairLaw d ρ L).prod ν with hμν
  set I : C(PBall d ρ, ℝ) × 𝒵 → ℝ := fun p => ∫ u, Real.exp (γ * u) * φ u p.1 p.2 with hIdef
  -- moments of the windows
  obtain ⟨Kg, hKg0, hKg⟩ := exists_lintegral_exp_norm_gWin_le (d := d) hρ γ (by positivity : (0 : ℝ) ≤ 2 * C)
  obtain ⟨Kg', hKg'0, hKg'⟩ := exists_lintegral_exp_norm_gWin_le (d := d) hρ γ hC
  have hwin : ∫⁻ g, ENNReal.ofReal (Real.exp (C * ‖g‖)) ∂(winLaw d ρ γ L) ≤ ENNReal.ofReal Kg' := by
    have hm : Measurable fun g : C(PBall d ρ, ℝ) => ENNReal.ofReal (Real.exp (C * ‖g‖)) :=
      (Real.measurable_exp.comp (measurable_const.mul continuous_norm.measurable)).ennreal_ofReal
    rw [winLaw, lintegral_map hm (MinkowskiContent.Profile.measurable_gWin ρ γ L)]
    exact hKg' L hL
  have hexp : ∀ (A u : ℝ), ENNReal.ofReal (Real.exp (γ * u)) * ENNReal.ofReal (A * Real.exp (-(γ * u) - η * |u|)) =
      ENNReal.ofReal (A * Real.exp (-(η * |u - 0|))) := by
    intro A u
    rcases le_or_gt 0 A with hA | hA
    · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, sub_zero]
      congr 1
      rw [mul_left_comm, ← Real.exp_add]
      congr 2; ring
    · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hA.le (Real.exp_pos _).le),
        ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hA.le (Real.exp_pos _).le), mul_zero]
  have hfin : ∀ A : ℝ, ∫⁻ u, ENNReal.ofReal (A * Real.exp (-(η * |u - 0|))) < ⊤ := by
    intro A
    rcases le_or_gt 0 A with hA | hA
    · have e : ∀ u : ℝ, ENNReal.ofReal (A * Real.exp (-(η * |u - 0|))) =
          ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-(η * |u - 0|))) := fun u => ENNReal.ofReal_mul hA
      simp_rw [e]
      rw [lintegral_const_mul _ (MinkowskiContent.Occupation.measurable_exp_neg_abs_sub η 0),
        MinkowskiContent.Occupation.lintegral_exp_neg_abs_sub hη 0]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    · simp_rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hA.le (Real.exp_pos _).le)]
      simp
  -- (1) the left side: Fubini and the translation `u = v + QL − β`
  have hψ1 : ∀ v, ∫⁻ q, ‖psiW d Q L φ v q‖ₑ ∂μν ≤
      ENNReal.ofReal (C * (Kg + 2) * Real.exp ((d * (1 - 1) + η * δ + 2 * η ^ 2) * L) *
        Real.exp (-(γ * v) - η * |v|)) := by
    intro v
    have hb1 : ∀ u g, ∫⁻ z, ‖φ u g z‖ₑ ^ (1 : ℝ) ∂ν ≤
        ENNReal.ofReal (C * Real.exp (C * ‖g‖) * Real.exp (-(γ * u) - η * |u|)) := by
      intro u g
      refine le_trans (le_of_eq (lintegral_congr fun z => ?_)) (hφ.bound u g)
      rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_one]
    have h := lintegral_psiW_rpow_le hp hφm zero_le_one hC hKg0 hKg hb1 hη.le le_rfl hL v
    simpa only [ENNReal.rpow_one] using h
  have hF1m : Measurable fun p : ℝ × ((ℝ × C(PBall d ρ, ℝ)) × 𝒵) =>
      Real.exp (γ * p.1) * psiW d Q L φ p.1 p.2 :=
    (Real.measurable_exp.comp (measurable_const.mul measurable_fst)).mul (measurable_const.mul
      (hφm.comp (((measurable_fst.add_const _).sub measurable_snd.fst.fst).prodMk
        (measurable_snd.fst.snd.prodMk measurable_snd.snd))))
  have hint1 : Integrable (fun p : ℝ × ((ℝ × C(PBall d ρ, ℝ)) × 𝒵) =>
      Real.exp (γ * p.1) * psiW d Q L φ p.1 p.2) (volume.prod μν) := by
    refine ⟨hF1m.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hF1m.enorm.aemeasurable]
    refine lt_of_le_of_lt (lintegral_mono fun v => ?_) (hfin (C * (Kg + 2) *
      Real.exp ((d * (1 - 1) + η * δ + 2 * η ^ 2) * L)))
    have e : ∀ q, ‖Real.exp (γ * (v, q).1) * psiW d Q L φ (v, q).1 (v, q).2‖ₑ =
        ENNReal.ofReal (Real.exp (γ * v)) * ‖psiW d Q L φ v q‖ₑ := fun q => by
      rw [enorm_mul, Real.enorm_of_nonneg (Real.exp_pos _).le]
    simp_rw [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hexp]
    exact mul_le_mul' le_rfl (hψ1 v)
  have hL1 : ∫ v, Real.exp (γ * v) * ∫ q, psiW d Q L φ v q ∂μν =
      ∫ q, Real.exp (γ * q.1.1 - γ ^ 2 * L / 2) * I (q.1.2, q.2) ∂μν := by
    have e1 : ∀ v, Real.exp (γ * v) * ∫ q, psiW d Q L φ v q ∂μν =
        ∫ q, Real.exp (γ * v) * psiW d Q L φ v q ∂μν := fun v => (integral_const_mul _ _).symm
    simp_rw [e1]
    rw [integral_integral_swap hint1]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp only [psiW, hIdef]
    set c : ℝ := Q * L - q.1.1 with hc
    have e2 : ∀ v : ℝ, Real.exp (γ * v) * (Real.exp (d * L) * φ (v + Q * L - q.1.1) q.1.2 q.2) =
        (fun u => Real.exp (γ * (u - c)) * (Real.exp (d * L) * φ u q.1.2 q.2)) (v + c) := by
      intro v
      simp only [hc, add_sub_cancel_right]
      rw [add_sub_assoc]
    simp_rw [e2]
    rw [integral_add_right_eq_self (fun u => Real.exp (γ * (u - c)) * (Real.exp (d * L) * φ u q.1.2 q.2)) c]
    have e3 : ∀ u : ℝ, Real.exp (γ * (u - c)) * (Real.exp (d * L) * φ u q.1.2 q.2) =
        Real.exp (γ * q.1.1 - γ ^ 2 * L / 2) * (Real.exp (γ * u) * φ u q.1.2 q.2) := by
      intro u
      have hd : (d : ℝ) = γ * Q - γ ^ 2 / 2 := by have := hp.hd; linarith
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
    refine lt_of_le_of_lt (lintegral_mono fun u => ?_) (hfin (C * Kg'))
    have e : ∀ p : C(PBall d ρ, ℝ) × 𝒵, ‖Real.exp (γ * (u, p).1) * φ (u, p).1 (u, p).2.1 (u, p).2.2‖ₑ =
        ENNReal.ofReal (Real.exp (γ * u)) * ‖φ u p.1 p.2‖ₑ := fun p => by
      rw [enorm_mul, Real.enorm_of_nonneg (Real.exp_pos _).le]
    simp_rw [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hexp]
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

end MinkowskiContent.CoarseOcc
