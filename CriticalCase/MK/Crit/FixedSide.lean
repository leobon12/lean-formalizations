import CriticalCase.MK.Crit.Frac
import CriticalCase.MK.Cube.Interfaces
import MinkowskiContent.Cube.Borel
import MinkowskiContent.Coarse.Lemma31

/-!
# TT-2, part 2: every corner and every fixed side; the headline and MK-A's adapter (packet TT-2)

Source: MK §7, (7.6) (l. 936–965) and the SOURCE_GAP `MK:eq7.6#fixed-side-cubes` (plan amendment A10); blueprint
`blueprint/MK-B.md` §3.8; plan `planning/PACKETS-MK.md` packet TT-2.

From the unit-cube bound (7.6) at the origin (`Frac.lean`) to every cube `cube a ℓ`:
* side `ℓ ≤ 1` (`lintegral_cubeExcess_side_le_one`): scaling `D_X^{3C} ≤ λ D_{X'}^{3C₀}` with
  `X' = X^{<ℓ}(ℓ · + a)` independent of the coarse Weyl factor `λ` (freezing), and the exponential moments of the coarse
  window supremum;
* side `ℓ > 1` (`lintegral_cubeExcess_side_gt_one`): the same scaling backwards, `D_{X'}^{3C} ≤ c D_X^{3C₁}` with the
  dependent factor `c` controlled by levels and Hölder (no independence needed);
* the constants are produced on the reference white noise `stdWN` and transferred by the law of `X` (the left side only
  depends on `law(X)`); the Weyl factor comes from `Scale.cubeExcess_addFun_le`.

Early start (plan rule D-6, ruling CR16): `lintegral_cubeExcess_rpow_le_frac_of` and `fracHalfAt_crit_of` take the
predecessor headlines KTH-1, BAR and GS verbatim as hypotheses.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace CriticalCase.MK.Crit.TT2

open MinkowskiContent HigherDimLQGMetric CriticalCase.MK.Crit
open MinkowskiContent.Endgame (cube tripleCube openCube internalCoverNum)
open MinkowskiContent.Chaos (barrier)
open MinkowskiContent.Filtration (height alive)
open MinkowskiContent.Field (fieldX fineShift coarseC filt)
open ConformalDimension.Chaos (bandField)

variable {d : ℕ}

/-! ## Borel version of `V_ε` and its monotonicity -/

section Borel

/-- Borel version of `V_ε(cube a s; D^{3C})` as a function of `(D, ε)`. -/
def excB (a : Fin d → ℝ) (s : ℝ) (q : ContMetric d × ℝ) : ℝ≥0∞ :=
  ((Coarse.internalCoverNumB (tripleCube a s) (cube a s) q : ℕ∞) : ℝ≥0∞) - 1

theorem measurable_excB (a : Fin d → ℝ) (s : ℝ) : Measurable (excB (d := d) a s) :=
  (measurable_from_top.comp (Coarse.measurable_internalCoverNumB _ _)).sub_const 1

theorem cubeExcess_eq_excB {D₀ : ContMetric d} (hD₀ : D₀.IsLength) (a : Fin d → ℝ) {s : ℝ} (hs : 0 < s) (ε : ℝ) :
    Scale.cubeExcess D₀ ε a s = excB a s (D₀, ε) := by
  rw [excB, Scale.cubeExcess, Scale.cubeCount,
    Coarse.internalCoverNum_eq_B D₀ hD₀ (Scale.isOpen_tripleCube a s) (Scale.cube_subset_tripleCube hs) ε]

/-- `V_ε` is antitone in `ε`. -/
theorem cubeExcess_anti (D₀ : ContMetric d) (a : Fin d → ℝ) {s : ℝ} (hs : 0 < s) {ε ε' : ℝ} (hε : 0 < ε')
    (h : ε' ≤ ε) : Scale.cubeExcess D₀ ε a s ≤ Scale.cubeExcess D₀ ε' a s := by
  have hc : 0 < ε / ε' := div_pos (hε.trans_le h) hε
  have h1 : 1 ≤ ε / ε' := (one_le_div hε).2 h
  have := Scale.cubeExcess_le_of_internal_le hs hc (D₁ := D₀) (D₂ := D₀) (fun x _ y _ => by
    calc D₀.internal (tripleCube a s) x y = 1 * D₀.internal (tripleCube a s) x y := (one_mul _).symm
      _ ≤ ENNReal.ofReal (ε / ε') * D₀.internal (tripleCube a s) x y := by
          gcongr; rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h1) ε
  rwa [div_div_cancel₀ (hε.trans_le h).ne'] at this

end Borel

/-! ## Laws -/

section Law

variable [NeZero d] {ξ γ : ℝ} {D : DistRd d → ContMetric d}

/-- `E[V_ε(cube a s; D_X)^p]` only depends on `law(X)`. -/
theorem lintegral_cubeExcess_eq_law (hD : IsStrongExpMetric d ξ γ D) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W) (a : Fin d → ℝ) {s : ℝ} (hs : 0 < s) (ε p : ℝ) :
    ∫⁻ ω, Scale.cubeExcess (D (fieldX P W ω)) ε a s ^ p ∂P =
      ∫⁻ h, excB a s (D h, ε) ^ p ∂(Field.fieldXLaw d) := by
  have hm : Measurable fun h : DistRd d => excB a s (D h, ε) ^ p :=
    ((measurable_excB a s).comp (hD.measurable.prodMk measurable_const)).pow_const p
  rw [← Field.map_fieldX hW, lintegral_map hm (Field.measurable_fieldX hW)]
  refine lintegral_congr_ae ((Field.ae_isLength_fieldX hD hW).mono fun ω hω => ?_)
  dsimp only
  rw [cubeExcess_eq_excB hω a hs]

/-- The rescaled fine field `X' = X^{<e^{-t}}(e^{-t} · + z)` has the counts of `X` in law (`t ≥ 0`). -/
theorem lintegral_cubeExcess_fineShift_eq (hD : IsStrongExpMetric d ξ γ D) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W) {t : ℝ} (ht : 0 ≤ t) (z : Rd d)
    (a : Fin d → ℝ) {s : ℝ} (hs : 0 < s) (ε p : ℝ) :
    ∫⁻ ω, Scale.cubeExcess (D (fineShift P W t z ω)) ε a s ^ p ∂P =
      ∫⁻ ω, Scale.cubeExcess (D (fieldX P W ω)) ε a s ^ p ∂P := by
  have hm : Measurable fun h : DistRd d => excB a s (D h, ε) ^ p :=
    ((measurable_excB a s).comp (hD.measurable.prodMk measurable_const)).pow_const p
  have e1 : ∫⁻ ω, Scale.cubeExcess (D (fineShift P W t z ω)) ε a s ^ p ∂P =
      ∫⁻ ω, excB a s (D (fineShift P W t z ω), ε) ^ p ∂P :=
    lintegral_congr_ae ((Scale.ae_isLength_fineShift hD hW t z).mono fun ω hω => by
      dsimp only; rw [cubeExcess_eq_excB hω a hs])
  have e2 : ∫⁻ ω, Scale.cubeExcess (D (fieldX P W ω)) ε a s ^ p ∂P =
      ∫⁻ ω, excB a s (D (fieldX P W ω), ε) ^ p ∂P :=
    lintegral_congr_ae ((Field.ae_isLength_fieldX hD hW).mono fun ω hω => by
      dsimp only; rw [cubeExcess_eq_excB hω a hs])
  rw [e1, e2, ← lintegral_map hm (Field.measurable_fineShift hW t z), Field.map_fineShift hW ht z,
    lintegral_map hm (Field.measurable_fieldX hW)]

end Law

/-! ## Cubes of side `ℓ ≤ 1` -/

section SideLeOne

variable [NeZero d] {ξ γ : ℝ} {D : DistRd d → ContMetric d}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

omit [NeZero d] in
theorem image_unit_affine {s : ℝ} (hs : 0 < s) (a : Fin d → ℝ) (ε : ℝ) (D₀ : ContMetric d) :
    Scale.cubeExcess (D₀.affine s hs.ne' (WithLp.toLp 2 a)) ε 0 1 = Scale.cubeExcess D₀ ε a s := by
  simp only [Scale.cubeExcess, Scale.cubeCount]
  rw [Coarse.internalCoverNum_affine, Cube.image_affine_unit_tripleCube hs, Cube.image_affine_unit_cube hs]

/-- `min{(ε/λ)^{−e₁}, (ε/λ)^{−e₂}} ≤ (λ^{e₁} + λ^{e₂}) min{ε^{−e₁}, ε^{−e₂}}`. -/
theorem min_div_rpow_le {ε l e₁ e₂ : ℝ} (hε : 0 < ε) (hl : 0 < l) :
    min ((ε / l) ^ (-e₁)) ((ε / l) ^ (-e₂)) ≤ (l ^ e₁ + l ^ e₂) * min (ε ^ (-e₁)) (ε ^ (-e₂)) := by
  have e : ∀ e : ℝ, (ε / l) ^ (-e) = ε ^ (-e) * l ^ e := fun e => by
    rw [Real.div_rpow hε.le hl.le, Real.rpow_neg hl.le, div_inv_eq_mul]
  rw [e, e]
  have h1 := Real.rpow_nonneg hl.le e₁
  have h2 := Real.rpow_nonneg hl.le e₂
  rcases le_total (ε ^ (-e₁)) (ε ^ (-e₂)) with h | h
  · rw [min_eq_left h]
    refine (min_le_left _ _).trans ?_
    nlinarith [Real.rpow_nonneg hε.le (-e₁)]
  · rw [min_eq_right h]
    refine (min_le_right _ _).trans ?_
    nlinarith [Real.rpow_nonneg hε.le (-e₂)]

/-- **Cubes of side `ℓ ≤ 1`, any corner** (`#fixed-side-cubes`, first half): from the unit-cube bound at the origin
with exponents `e₁, e₂ ≥ 0`, `E[V_ε(cube a ℓ)^p] ≤ C min{ε^{−e₁}, ε^{−e₂}}`. Scaling with the coarse field `X_t`,
`t = −log ℓ`, freezing of the independent rescaled fine field, and the exponential moments of `sup X_t`. -/
theorem lintegral_cubeExcess_side_le_one (hD : IsStrongExpMetric d ξ γ D) (hW : IsWhiteNoise P W) (hγ : 0 ≤ γ)
    (hξ : 0 < ξ) {p e₁ e₂ C₁ : ℝ} (hp : 0 ≤ p) (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂) (hC₁ : 0 ≤ C₁)
    (hU : ∀ ε : ℝ, 0 < ε → ∫⁻ ω, Scale.cubeExcess (D (fieldX P W ω)) ε 0 1 ^ p ∂P ≤
      ENNReal.ofReal (C₁ * min (ε ^ (-e₁)) (ε ^ (-e₂))))
    (a : Fin d → ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε →
      ∫⁻ ω, Scale.cubeExcess (D (fieldX P W ω)) ε a ℓ ^ p ∂P ≤ ENNReal.ofReal (C * min (ε ^ (-e₁)) (ε ^ (-e₂))) := by
  have hP := hW.isProbabilityMeasure
  set t := -Real.log ℓ with ht_def
  have ht : 0 ≤ t := by rw [ht_def]; exact neg_nonneg.2 (Real.log_nonpos hℓ.le hℓ1)
  have hexp : Real.exp (-t) = ℓ := by rw [ht_def, neg_neg, Real.exp_log hℓ]
  set z : Rd d := WithLp.toLp 2 a with hz
  -- the exponential moments of the coarse window supremum
  obtain ⟨M₁, hM₁, hmom₁⟩ := Coarse.exists_lintegral_iSup_exp_le hW (isCompact_oscBox (d := d)).isBounded
    (e₁ * ξ) 1 (by norm_num)
  obtain ⟨M₂, hM₂, hmom₂⟩ := Coarse.exists_lintegral_iSup_exp_le hW (isCompact_oscBox (d := d)).isBounded
    (e₂ * ξ) 1 (by norm_num)
  set B₁ := M₁ * Real.exp ((e₁ * ξ) ^ 2 * t / 2)
  set B₂ := M₂ * Real.exp ((e₂ * ξ) ^ 2 * t / 2)
  refine ⟨C₁ * (B₁ + B₂), by positivity, fun ε hε => ?_⟩
  set G : Ω → ℝ := fun ω => Coarse.winSup (oscBox d) z (Real.exp (-t)) (coarseC P W t ω) with hG
  set lam : Ω → ℝ := fun ω => Real.exp (ξ * G ω) * Real.exp (-(ξ * γ * t)) with hlam
  have hlam0 : ∀ ω, 0 < lam ω := fun ω => by positivity
  have hGf : Measurable[filt P W t] G :=
    (Coarse.measurable_winSup (isCompact_oscBox (d := d)) z (Real.exp (-t))).comp
      (Field.measurable_coarseC_filt hW (le_refl t))
  have hlamf : Measurable[filt P W t] lam :=
    (Real.measurable_exp.comp (measurable_const.mul hGf)).mul measurable_const
  have hlamm : Measurable lam := hlamf.mono (Field.filt_le _) le_rfl
  -- step 1: scaling, a.s.
  have h1 : ∀ᵐ ω ∂P, Scale.cubeExcess (D (fieldX P W ω)) ε a ℓ ≤
      Scale.cubeExcess (D (fineShift P W t z ω)) (ε / lam ω) 0 1 := by
    filter_upwards [Coarse.ae_internal_affine_fieldX_mem hD hξ hW (Scale.isOpen_tripleCube 0 1)
      (isCompact_oscBox (d := d)) tripleCube_subset_oscBox t z] with ω hω
    have hle := Scale.cubeExcess_le_of_internal_le (a := 0) one_pos (hlam0 ω)
      (D₁ := (D (fieldX P W ω)).affine (Real.exp (-t)) (Real.exp_pos (-t)).ne' z)
      (D₂ := D (fineShift P W t z ω)) (fun x _ y _ => by
        refine (hω x y).2.trans (le_of_eq ?_)
        rw [ContMetric.internal_smul, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]) ε
    have e := image_unit_affine (Real.exp_pos (-t)) a ε (D (fieldX P W ω))
    calc Scale.cubeExcess (D (fieldX P W ω)) ε a ℓ = Scale.cubeExcess (D (fieldX P W ω)) ε a (Real.exp (-t)) := by
          rw [hexp]
      _ = Scale.cubeExcess ((D (fieldX P W ω)).affine (Real.exp (-t)) (Real.exp_pos (-t)).ne' z) ε 0 1 := e.symm
      _ ≤ _ := hle
  -- step 2: freezing
  have hΦ : Measurable fun q : ℝ × DistRd d => excB 0 1 (D q.2, ε / q.1) ^ p :=
    ((measurable_excB 0 1).comp ((hD.measurable.comp measurable_snd).prodMk
      (measurable_const.div measurable_fst))).pow_const p
  have hVU : IndepFun lam (fineShift P W t z) P :=
    (Field.indepFun_fineShift_filt hW ht z hlamf).symm
  have h2 : ∫⁻ ω, Scale.cubeExcess (D (fineShift P W t z ω)) (ε / lam ω) 0 1 ^ p ∂P =
      ∫⁻ ω, ∫⁻ ω', Scale.cubeExcess (D (fieldX P W ω')) (ε / lam ω) 0 1 ^ p ∂P ∂P := by
    have e1 : ∫⁻ ω, Scale.cubeExcess (D (fineShift P W t z ω)) (ε / lam ω) 0 1 ^ p ∂P =
        ∫⁻ ω, (fun q : ℝ × DistRd d => excB 0 1 (D q.2, ε / q.1) ^ p) (lam ω, fineShift P W t z ω) ∂P :=
      lintegral_congr_ae ((Scale.ae_isLength_fineShift hD hW t z).mono fun ω hω => by
        simp only; rw [cubeExcess_eq_excB hω 0 one_pos])
    rw [e1, Filtration.lintegral_freeze hlamm (Field.measurable_fineShift hW t z) hVU hΦ,
      Field.map_fineShift hW ht z]
    refine lintegral_congr fun ω => ?_
    have hφ : Measurable fun x : DistRd d => excB 0 1 (D x, ε / lam ω) ^ p :=
      ((measurable_excB 0 1).comp (hD.measurable.prodMk measurable_const)).pow_const p
    rw [lintegral_map hφ (Field.measurable_fieldX hW)]
    refine lintegral_congr_ae ((Field.ae_isLength_fieldX hD hW).mono fun ω' hω' => ?_)
    simp only; rw [cubeExcess_eq_excB hω' 0 one_pos]
  -- step 3: the unit bound and the moments of `λ`
  have hmom : ∀ {e M : ℝ}, 0 ≤ e → (∫⁻ ω, ⨆ v ∈ oscBox d, ENNReal.ofReal (Real.exp ((e * ξ) *
      (1 * bandField P W t (z + Real.exp (-t) • v) ω))) ∂P ≤ ENNReal.ofReal (M * Real.exp ((e * ξ) ^ 2 * t / 2))) →
      ∫⁻ ω, ENNReal.ofReal (lam ω ^ e) ∂P ≤ ENNReal.ofReal (M * Real.exp ((e * ξ) ^ 2 * t / 2)) := by
    intro e M he hM
    refine le_trans (lintegral_mono fun ω => ?_) hM
    obtain ⟨v, hv, hveq⟩ := Coarse.exists_eq_winSup (isCompact_oscBox (d := d)) oscBox_nonempty z
      (Real.exp (-t)) (coarseC P W t ω)
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (le_iSup₂ (f := fun v (_ : v ∈ oscBox d) =>
      ENNReal.ofReal (Real.exp ((e * ξ) * (1 * bandField P W t (z + Real.exp (-t) • v) ω)))) v hv)
    rw [hlam, Real.mul_rpow (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_mul, ← Real.exp_mul,
      ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hGv : G ω = bandField P W t (z + Real.exp (-t) • v) ω := by
      rw [hG]; simp only; rw [← hveq, Field.coarseC_apply]
    rw [hGv]
    have : 0 ≤ ξ * γ * t * e := by positivity
    nlinarith
  calc ∫⁻ ω, Scale.cubeExcess (D (fieldX P W ω)) ε a ℓ ^ p ∂P
      ≤ ∫⁻ ω, Scale.cubeExcess (D (fineShift P W t z ω)) (ε / lam ω) 0 1 ^ p ∂P :=
        lintegral_mono_ae (h1.mono fun ω hω => ENNReal.rpow_le_rpow hω hp)
    _ = ∫⁻ ω, ∫⁻ ω', Scale.cubeExcess (D (fieldX P W ω')) (ε / lam ω) 0 1 ^ p ∂P ∂P := h2
    _ ≤ ∫⁻ ω, ENNReal.ofReal (C₁ * min ((ε / lam ω) ^ (-e₁)) ((ε / lam ω) ^ (-e₂))) ∂P :=
        lintegral_mono fun ω => hU _ (div_pos hε (hlam0 ω))
    _ ≤ ∫⁻ ω, ENNReal.ofReal (C₁ * min (ε ^ (-e₁)) (ε ^ (-e₂))) *
          (ENNReal.ofReal (lam ω ^ e₁) + ENNReal.ofReal (lam ω ^ e₂)) ∂P := by
        refine lintegral_mono fun ω => ?_
        rw [← ENNReal.ofReal_add (Real.rpow_nonneg (hlam0 ω).le _) (Real.rpow_nonneg (hlam0 ω).le _),
          ← ENNReal.ofReal_mul (mul_nonneg hC₁ (le_min (by positivity) (by positivity)))]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_assoc, mul_comm (min _ _)]
        exact mul_le_mul_of_nonneg_left (min_div_rpow_le hε (hlam0 ω)) hC₁
    _ = ENNReal.ofReal (C₁ * min (ε ^ (-e₁)) (ε ^ (-e₂))) *
          (∫⁻ ω, ENNReal.ofReal (lam ω ^ e₁) ∂P + ∫⁻ ω, ENNReal.ofReal (lam ω ^ e₂) ∂P) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left]
        exact ENNReal.measurable_ofReal.comp (hlamm.pow_const _)
    _ ≤ ENNReal.ofReal (C₁ * min (ε ^ (-e₁)) (ε ^ (-e₂))) * (ENNReal.ofReal B₁ + ENNReal.ofReal B₂) := by
        gcongr
        · exact hmom he₁ (hmom₁ t ht z)
        · exact hmom he₂ (hmom₂ t ht z)
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (mul_nonneg hC₁ (le_min (by positivity) (by positivity)))]
        congr 1; ring

end SideLeOne


/-! ## Cubes of side `ℓ > 1` -/

section SideGtOne

theorem cubeExcess_affine_zero_eq {r : ℝ} (hr : 0 < r) (D₀ : ContMetric d) (ε : ℝ) (a : Fin d → ℝ) (s : ℝ) :
    Scale.cubeExcess (D₀.affine r hr.ne' 0) ε a s = Scale.cubeExcess D₀ ε (fun i => r * a i) (r * s) := by
  simp only [Scale.cubeExcess, Scale.cubeCount]
  rw [Coarse.internalCoverNum_affine, Cube.image_affine_tripleCube hr, Cube.image_affine_cube hr]
  have e : (fun i => r * a i + (0 : Rd d) i) = fun i => r * a i := by funext i; simp
  rw [e]

theorem tripleCube_subset_cube (a : Fin d → ℝ) (s : ℝ) :
    tripleCube a s ⊆ cube (fun i => a i - s) (3 * s) :=
  fun _ hx i => ⟨(hx i).1.le, (hx i).2.le⟩

/-- `min{(ε/F)^{−e₁}, (ε/F)^{−e₂}} ≤ F^{e₂} min{ε^{−e₁}, ε^{−e₂}}` for `F ≥ 1`, `e₁ ≤ e₂`. -/
theorem min_div_rpow_le' {ε F e₁ e₂ : ℝ} (hε : 0 < ε) (hF : 1 ≤ F) (he : e₁ ≤ e₂) :
    min ((ε / F) ^ (-e₁)) ((ε / F) ^ (-e₂)) ≤ F ^ e₂ * min (ε ^ (-e₁)) (ε ^ (-e₂)) := by
  have hF0 : 0 < F := one_pos.trans_le hF
  have e : ∀ e : ℝ, (ε / F) ^ (-e) = ε ^ (-e) * F ^ e := fun e => by
    rw [Real.div_rpow hε.le hF0.le, Real.rpow_neg hF0.le, div_inv_eq_mul]
  rw [e, e, mul_min_of_nonneg _ _ (Real.rpow_nonneg hF0.le _)]
  refine min_le_min ?_ (le_of_eq (mul_comm _ _))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hF he) (Real.rpow_nonneg hε.le _)

theorem min_rpow_eq {x y q : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hq : 0 ≤ q) : min x y ^ q = min (x ^ q) (y ^ q) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (Real.rpow_le_rpow hx h hq)]
  · rw [min_eq_right h, min_eq_right (Real.rpow_le_rpow hy h hq)]

/-- The level summand of the side-`> 1` argument, real form. -/
theorem level_real {C₁ B Fc p p₁ r κ ξ m₁ mε : ℝ} (hC₁ : 0 ≤ C₁) (hB : 0 ≤ B) (hp : 0 < p) (hpp₁ : p < p₁)
    (hFc : 0 < Fc) (hm₁ : 0 ≤ m₁) (hmε : m₁ ^ (p / p₁) = mε) (n : ℕ) (hκ : κ * (1 - p / p₁) = p * r * ξ + 1) :
    (C₁ * (Fc * Real.exp (ξ * (n + 1))) ^ (p₁ * r) * m₁) ^ (p / p₁) * (Real.exp (-(κ * n)) * B) ^ (1 - p / p₁) =
      C₁ ^ (p / p₁) * B ^ (1 - p / p₁) * Fc ^ (p * r) * Real.exp (p * r * ξ) * mε * Real.exp (n * (-1)) := by
  have hp₁ : 0 < p₁ := hp.trans hpp₁
  have hpp : p₁ * r * (p / p₁) = p * r := by field_simp
  have hX : 0 ≤ Fc * Real.exp (ξ * (n + 1)) := by positivity
  rw [Real.mul_rpow (mul_nonneg hC₁ (Real.rpow_nonneg hX _)) hm₁, hmε,
    Real.mul_rpow hC₁ (Real.rpow_nonneg hX _), ← Real.rpow_mul hX, hpp,
    Real.mul_rpow hFc.le (Real.exp_pos _).le, ← Real.exp_mul,
    Real.mul_rpow (Real.exp_pos _).le hB, ← Real.exp_mul]
  have e : Real.exp (ξ * (n + 1) * (p * r)) * Real.exp (-(κ * n) * (1 - p / p₁)) =
      Real.exp (p * r * ξ) * Real.exp (n * (-1)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    have : -(κ * n) * (1 - p / p₁) = -(n * (κ * (1 - p / p₁))) := by ring
    rw [this, hκ]; ring
  calc C₁ ^ (p / p₁) * (Fc ^ (p * r) * Real.exp (ξ * (n + 1) * (p * r))) * mε *
        (Real.exp (-(κ * n) * (1 - p / p₁)) * B ^ (1 - p / p₁))
      = C₁ ^ (p / p₁) * B ^ (1 - p / p₁) * Fc ^ (p * r) * mε *
          (Real.exp (ξ * (n + 1) * (p * r)) * Real.exp (-(κ * n) * (1 - p / p₁))) := by ring
    _ = _ := by rw [e]; ring

variable [NeZero d] {ξ γ : ℝ} {D : DistRd d → ContMetric d}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- **Cubes of side `ℓ > 1`, any corner** (`#fixed-side-cubes`, second half): from the bound of exponent `p₁ > p` for
the unit cube at `a/ℓ`, `E[V_ε(cube a ℓ)^p] ≤ C min{ε^{−pΔ}, ε^{−pr}}`. With `t = log ℓ`, the rescaled fine field
`X' = X^{<1/ℓ}(· /ℓ)` has the law of `X` and `D_{X'}^{3C} ≤ e^{ξγt + ξ Y} D_X^{3C'}`, `Y = sup(−X_t)` on the window;
the dependent factor is split into levels `⌊Y⌋₊ = n` and each level is bounded by Hölder and the exponential
moments of `Y`. -/
theorem lintegral_cubeExcess_side_gt_one (hD : IsStrongExpMetric d ξ γ D) (hW : IsWhiteNoise P W) (hγ : 0 ≤ γ)
    (hξ : 0 < ξ) {p p₁ Δ r C₁ : ℝ} (hp : 0 < p) (hpp₁ : p < p₁) (hΔ : 0 ≤ Δ) (hΔr : Δ ≤ r) (hC₁ : 0 ≤ C₁)
    (a : Fin d → ℝ) {ℓ : ℝ} (hℓ : 1 < ℓ)
    (hU : ∀ ε : ℝ, 0 < ε → ∫⁻ ω, Scale.cubeExcess (D (fieldX P W ω)) ε (fun i => ℓ⁻¹ * a i) 1 ^ p₁ ∂P ≤
      ENNReal.ofReal (C₁ * min (ε ^ (-(p₁ * Δ))) (ε ^ (-(p₁ * r))))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε →
      ∫⁻ ω, Scale.cubeExcess (D (fieldX P W ω)) ε a ℓ ^ p ∂P ≤
        ENNReal.ofReal (C * min (ε ^ (-(p * Δ))) (ε ^ (-(p * r)))) := by
  have hP := hW.isProbabilityMeasure
  have hp₁ : 0 < p₁ := hp.trans hpp₁
  have hℓ0 : 0 < ℓ := one_pos.trans hℓ
  set t := Real.log ℓ with ht_def
  have ht : 0 ≤ t := Real.log_nonneg hℓ.le
  have hexp : Real.exp (-t) = ℓ⁻¹ := by rw [ht_def, Real.exp_neg, Real.exp_log hℓ0]
  set K : Set (Rd d) := cube (fun i => a i - ℓ) (3 * ℓ) with hK
  have hKc : IsCompact K := Scale.isCompact_cube _ _
  have hKne : K.Nonempty := ⟨WithLp.toLp 2 a, fun i => by
    change a i - ℓ ≤ a i ∧ a i ≤ a i - ℓ + 3 * ℓ; constructor <;> linarith⟩
  set a' : Fin d → ℝ := fun i => ℓ⁻¹ * a i with ha'
  have hq : 0 < p / p₁ := div_pos hp hp₁
  have hq1 : p / p₁ < 1 := (div_lt_one hp₁).2 hpp₁
  have hq1' : 0 < 1 - p / p₁ := by linarith
  have hr : 0 ≤ r := hΔ.trans hΔr
  set κ := (p * r * ξ + 1) / (1 - p / p₁) with hκ_def
  have hκ : κ * (1 - p / p₁) = p * r * ξ + 1 := by rw [hκ_def]; exact div_mul_cancel₀ _ hq1'.ne'
  have hκ0 : 0 ≤ κ := by rw [hκ_def]; positivity
  obtain ⟨Mκ, hMκ, hmomκ⟩ := Coarse.exists_lintegral_iSup_exp_le hW hKc.isBounded κ (-1) (by norm_num)
  set B := Mκ * Real.exp (κ ^ 2 * t / 2) + 1 with hB
  have hB0 : 0 ≤ B := by positivity
  set Fc := Real.exp (ξ * γ * t) with hFc
  have hFc1 : 1 ≤ Fc := Real.one_le_exp (by positivity)
  have hsum : Summable fun n : ℕ => Real.exp (n * (-1 : ℝ)) := Real.summable_exp_nat_mul_iff.2 (by norm_num)
  set Se := ∑' n : ℕ, Real.exp (n * (-1 : ℝ)) with hSe
  have hSe0 : 0 ≤ Se := tsum_nonneg fun n => (Real.exp_pos _).le
  set Cf := C₁ ^ (p / p₁) * B ^ (1 - p / p₁) * Fc ^ (p * r) * Real.exp (p * r * ξ) with hCf
  have hCf0 : 0 ≤ Cf := by positivity
  refine ⟨Cf * Se, by positivity, fun ε hε => ?_⟩
  set mε := min (ε ^ (-(p * Δ))) (ε ^ (-(p * r))) with hmε
  set m₁ := min (ε ^ (-(p₁ * Δ))) (ε ^ (-(p₁ * r))) with hm₁
  have hm₁0 : 0 ≤ m₁ := le_min (by positivity) (by positivity)
  have hm₁ε : m₁ ^ (p / p₁) = mε := by
    rw [hm₁, hmε, min_rpow_eq (by positivity) (by positivity) hq.le, ← Real.rpow_mul hε.le,
      ← Real.rpow_mul hε.le]
    congr 2 <;> field_simp
  -- step 1: the law of the rescaled fine field
  rw [← lintegral_cubeExcess_fineShift_eq hD hW ht (0 : Rd d) a hℓ0 ε p]
  -- the coarse quantities
  set Y : Ω → ℝ := fun ω => -Coarse.winInf K 0 (Real.exp (-t)) (coarseC P W t ω) with hY
  have hYm : Measurable Y := ((Coarse.measurable_winInf hKc 0 _).comp (Field.measurable_coarseC t)).neg
  set c : Ω → ℝ := fun ω => Real.exp (ξ * γ * t + ξ * Y ω) with hc
  -- step 2: scaling, a.s.
  have h2 : ∀ᵐ ω ∂P, Scale.cubeExcess (D (fineShift P W t 0 ω)) ε a ℓ ≤
      Scale.cubeExcess (D (fieldX P W ω)) (ε / c ω) a' 1 := by
    filter_upwards [Coarse.ae_internal_affine_fieldX_mem hD hξ hW (Scale.isOpen_tripleCube a ℓ) hKc
      (tripleCube_subset_cube a ℓ) t 0] with ω hω
    have hint : ∀ x ∈ tripleCube a ℓ, ∀ y ∈ tripleCube a ℓ,
        (D (fineShift P W t 0 ω)).internal (tripleCube a ℓ) x y ≤ ENNReal.ofReal (c ω) *
          ((D (fieldX P W ω)).affine (Real.exp (-t)) (Real.exp_pos (-t)).ne' 0).internal (tripleCube a ℓ) x y := by
      intro x _ y _
      have h1 := (hω x y).1
      rw [ContMetric.internal_smul, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le] at h1
      have hone : ENNReal.ofReal (c ω) * ENNReal.ofReal (Real.exp (ξ * Coarse.winInf K 0 (Real.exp (-t))
          (coarseC P W t ω)) * Real.exp (-(ξ * γ * t))) = 1 := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_one]
        congr 1
        show Real.exp (ξ * γ * t + ξ * -Coarse.winInf K 0 (Real.exp (-t)) (coarseC P W t ω)) * _ = 1
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_zero]
        congr 1; ring
      calc (D (fineShift P W t 0 ω)).internal (tripleCube a ℓ) x y
          = ENNReal.ofReal (c ω) * (ENNReal.ofReal (Real.exp (ξ * Coarse.winInf K 0 (Real.exp (-t))
              (coarseC P W t ω)) * Real.exp (-(ξ * γ * t))) *
              (D (fineShift P W t 0 ω)).internal (tripleCube a ℓ) x y) := by
            rw [← mul_assoc, hone, one_mul]
        _ ≤ _ := by gcongr
    have hle := Scale.cubeExcess_le_of_internal_le (a := a) hℓ0 (Real.exp_pos _ : 0 < c ω) hint ε
    rw [cubeExcess_affine_zero_eq (Real.exp_pos _), hexp, inv_mul_cancel₀ hℓ0.ne'] at hle
    exact hle
  -- step 3: levels
  have hmeasA : ∀ n : ℕ, MeasurableSet {ω | n ≤ ⌊Y ω⌋₊} := fun n =>
    measurableSet_le measurable_const (Nat.measurable_floor.comp hYm)
  have hVm : ∀ ε' : ℝ, AEMeasurable (fun ω => Scale.cubeExcess (D (fieldX P W ω)) ε' a' 1) P := fun ε' =>
    Scale.aemeasurable_cubeExcess (hD.measurable.comp (Field.measurable_fieldX hW)).aemeasurable
      (Field.ae_isLength_fieldX hD hW) ε' a' one_pos
  have hlev : ∀ ω, Scale.cubeExcess (D (fieldX P W ω)) (ε / c ω) a' 1 ^ p ≤
      ∑' n : ℕ, {ω | n ≤ ⌊Y ω⌋₊}.indicator (fun ω =>
        Scale.cubeExcess (D (fieldX P W ω)) (ε / (Fc * Real.exp (ξ * (n + 1)))) a' 1 ^ p) ω := by
    intro ω
    refine le_trans ?_ (ENNReal.le_tsum ⌊Y ω⌋₊)
    rw [indicator_of_mem (show ω ∈ {ω_1 | ⌊Y ω⌋₊ ≤ ⌊Y ω_1⌋₊} by simp)]
    refine ENNReal.rpow_le_rpow (cubeExcess_anti _ a' one_pos (by positivity) ?_) hp.le
    refine div_le_div_of_nonneg_left hε.le (Real.exp_pos _) ?_
    rw [hFc, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := Nat.lt_floor_add_one (Y ω)
    nlinarith
  have hPA : ∀ n : ℕ, P {ω | n ≤ ⌊Y ω⌋₊} ≤ ENNReal.ofReal (Real.exp (-(κ * n)) * B) := by
    intro n
    have hpt : ∀ ω, {ω | n ≤ ⌊Y ω⌋₊}.indicator (fun _ => (1 : ℝ≥0∞)) ω ≤
        ENNReal.ofReal (Real.exp (-(κ * n))) * (ENNReal.ofReal (Real.exp (κ * Y ω)) + 1) := by
      intro ω
      by_cases hω : ω ∈ {ω | n ≤ ⌊Y ω⌋₊}
      · rw [indicator_of_mem hω, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (Real.exp_pos _).le zero_le_one,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal ?_
        rcases Nat.eq_zero_or_pos n with h0 | hpos
        · subst h0; simp only [Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, one_mul]
          linarith [Real.exp_pos (κ * Y ω)]
        · have hnY : (n : ℝ) ≤ Y ω := (Nat.le_floor_iff' hpos.ne').1 hω
          rw [mul_add, mul_one, ← Real.exp_add]
          have : 1 ≤ Real.exp (-(κ * n) + κ * Y ω) := Real.one_le_exp (by nlinarith)
          linarith [Real.exp_pos (-(κ * n))]
      · rw [indicator_of_notMem hω]; exact zero_le
    have hmomY : ∫⁻ ω, ENNReal.ofReal (Real.exp (κ * Y ω)) ∂P ≤ ENNReal.ofReal (Mκ * Real.exp (κ ^ 2 * t / 2)) := by
      refine le_trans (lintegral_mono fun ω => ?_) (hmomκ t ht 0)
      obtain ⟨v, hv, hveq⟩ := Coarse.exists_eq_winSup hKc hKne 0 (Real.exp (-t)) (-coarseC P W t ω)
      refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun v (_ : v ∈ K) =>
        ENNReal.ofReal (Real.exp (κ * (-1 * bandField P W t (0 + Real.exp (-t) • v) ω)))) v hv)
      congr 2
      rw [hY]
      dsimp only
      rw [Coarse.winInf, neg_neg, ← hveq]
      simp
    calc P {ω | n ≤ ⌊Y ω⌋₊} = ∫⁻ ω, {ω | n ≤ ⌊Y ω⌋₊}.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P := by
          rw [lintegral_indicator_const (hmeasA n), one_mul]
      _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (-(κ * n))) * (ENNReal.ofReal (Real.exp (κ * Y ω)) + 1) ∂P :=
          lintegral_mono hpt
      _ = ENNReal.ofReal (Real.exp (-(κ * n))) * (∫⁻ ω, ENNReal.ofReal (Real.exp (κ * Y ω)) ∂P + 1) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right _ measurable_const,
            lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal (Real.exp (-(κ * n))) * (ENNReal.ofReal (Mκ * Real.exp (κ ^ 2 * t / 2)) + 1) := by
          gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) zero_le_one,
            ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hn : ∀ n : ℕ, ∫⁻ ω, {ω | n ≤ ⌊Y ω⌋₊}.indicator (fun ω =>
      Scale.cubeExcess (D (fieldX P W ω)) (ε / (Fc * Real.exp (ξ * (n + 1)))) a' 1 ^ p) ω ∂P ≤
      ENNReal.ofReal (Cf * mε * Real.exp (n * (-1))) := by
    intro n
    set Fn := Fc * Real.exp (ξ * (n + 1)) with hFn
    have hFn1 : 1 ≤ Fn := one_le_mul_of_one_le_of_one_le hFc1 (Real.one_le_exp (by positivity))
    have e : (fun ω => Scale.cubeExcess (D (fieldX P W ω)) (ε / Fn) a' 1 ^ p) =
        fun ω => (Scale.cubeExcess (D (fieldX P W ω)) (ε / Fn) a' 1 ^ p₁) ^ (p / p₁) := by
      funext ω; rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hp₁.ne']
    rw [e]
    refine (lintegral_indicator_rpow_le ((hVm _).pow_const p₁) (hmeasA n) hq hq1).trans ?_
    have hmom : ∫⁻ ω, Scale.cubeExcess (D (fieldX P W ω)) (ε / Fn) a' 1 ^ p₁ ∂P ≤
        ENNReal.ofReal (C₁ * Fn ^ (p₁ * r) * m₁) := by
      refine (hU _ (div_pos hε (one_pos.trans_le hFn1))).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (min_div_rpow_le' hε hFn1
        (mul_le_mul_of_nonneg_left hΔr hp₁.le)) hC₁
    calc (∫⁻ ω, Scale.cubeExcess (D (fieldX P W ω)) (ε / Fn) a' 1 ^ p₁ ∂P) ^ (p / p₁) *
          P {ω | n ≤ ⌊Y ω⌋₊} ^ (1 - p / p₁)
        ≤ ENNReal.ofReal (C₁ * Fn ^ (p₁ * r) * m₁) ^ (p / p₁) *
            ENNReal.ofReal (Real.exp (-(κ * n)) * B) ^ (1 - p / p₁) := by
          exact mul_le_mul' (ENNReal.rpow_le_rpow hmom hq.le) (ENNReal.rpow_le_rpow (hPA n) hq1'.le)
      _ = ENNReal.ofReal ((C₁ * Fn ^ (p₁ * r) * m₁) ^ (p / p₁) * (Real.exp (-(κ * n)) * B) ^ (1 - p / p₁)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le,
            ENNReal.ofReal_rpow_of_nonneg (by positivity) hq1'.le, ← ENNReal.ofReal_mul (by positivity)]
      _ = _ := by
          congr 1
          rw [hFn, level_real hC₁ hB0 hp hpp₁ (Real.exp_pos _) hm₁0 hm₁ε n hκ]
  calc ∫⁻ ω, Scale.cubeExcess (D (fineShift P W t 0 ω)) ε a ℓ ^ p ∂P
      ≤ ∫⁻ ω, Scale.cubeExcess (D (fieldX P W ω)) (ε / c ω) a' 1 ^ p ∂P :=
        lintegral_mono_ae (h2.mono fun ω hω => ENNReal.rpow_le_rpow hω hp.le)
    _ ≤ ∫⁻ ω, ∑' n : ℕ, {ω | n ≤ ⌊Y ω⌋₊}.indicator (fun ω =>
          Scale.cubeExcess (D (fieldX P W ω)) (ε / (Fc * Real.exp (ξ * (n + 1)))) a' 1 ^ p) ω ∂P :=
        lintegral_mono hlev
    _ = ∑' n : ℕ, ∫⁻ ω, {ω | n ≤ ⌊Y ω⌋₊}.indicator (fun ω =>
          Scale.cubeExcess (D (fieldX P W ω)) (ε / (Fc * Real.exp (ξ * (n + 1)))) a' 1 ^ p) ω ∂P :=
        lintegral_tsum fun n => ((hVm _).pow_const p).indicator (hmeasA n)
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (Cf * mε * Real.exp (n * (-1))) := ENNReal.tsum_le_tsum hn
    _ = ENNReal.ofReal (Cf * mε * Se) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (hsum.mul_left _), tsum_mul_left]
    _ = _ := by congr 1; ring

end SideGtOne


/-! ## Assembly on the reference white noise -/

section Assembly

set_option linter.unusedVariables false in
/-- **(7.6) for every cube, Ω-uniform constant** (no Weyl factor). The constants are produced on the reference white
noise `(stdP, stdWN d)`: KTH-1, BAR and GS are instantiated there, the unit-cube bound and the two scaling arguments
(side `≤ 1`, side `> 1`) are run there, and the result is transported to any white-noise space by the law of `X`. -/
theorem exists_lintegral_cubeExcess_le_of
    (hKTH1 : ∀ [NeZero d] (hd : 2 ≤ d) {γ ξ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d)
      (hξ : 0 < ξ) {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ γ D) {m : ℕ} (hm : 2 ≤ m),
      ∃ q K : ℝ, γ / ξ < q ∧ 0 ≤ K ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ),
        IsWhiteNoise P W → ∀ (a : Fin d → ℝ) (b : ℝ), 0 ≤ b →
          ∫⁻ ω, (ENNReal.ofReal (Real.exp (-(ξ * b))) * treeHtInfM P W γ b D m a 0 0 ω) ^ q ∂P ≤
            ENNReal.ofReal (K * Real.exp (-(γ * b))))
    (hBAR : ∀ {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) {K : Set (Rd d)} (hK : IsCompact K),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ), IsWhiteNoise P W →
        ∀ b : ℝ, 0 ≤ b → P (MinkowskiContent.Chaos.barrier P W γ b K)ᶜ ≤ ENNReal.ofReal (C * Real.exp (-(γ * b))))
    (hGS : ∀ {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) {V₀ : Set (Rd d)} (hV₀ : Bornology.IsBounded V₀)
      {l c h : ℝ} (hl : 0 ≤ l) (hc : 0 ≤ c) (hh : 0 < h),
      ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ),
        IsWhiteNoise P W → ∀ (b : ℝ) (x : ℕ → Rd d) (f : ℝ → ℝ), 0 ≤ b → Measurable f → (∀ y, 0 < f y) →
          (∀ y z, |Real.log (f y) - Real.log (f z)| ≤ c * |y - z|) →
          ∑' n : ℕ, ∫⁻ ω in alive P W γ b ((n + 1) * h) (x n),
            ENNReal.ofReal (Real.exp (d * ((n + 1) * h)) * Real.exp (-(γ * height P W γ b ((n + 1) * h) (x n) ω)) *
              f (height P W γ b ((n + 1) * h) (x n) ω)) * oscExp P W l V₀ ((n + 1) * h) (x n) ω ∂P ≤
            ENNReal.ofReal (C * Real.exp (-(γ * b))) * ∫⁻ z in Ioi (-A), ENNReal.ofReal (min (b + A) (z + A) * f z))
    [NeZero d] (hd : 2 ≤ d) {γ ξ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) (hξ : 0 < ξ)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ γ D) :
    ∃ rb : ℝ, γ / ξ < rb ∧ ∀ r p : ℝ, γ / ξ < r → r < rb → 0 < p → p < (γ / ξ) / r →
      ∀ (a : Fin d → ℝ) (ℓ : ℝ), 0 < ℓ →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ), IsWhiteNoise P W →
        ∀ ε : ℝ, 0 < ε → ∫⁻ ω, Scale.cubeExcess (D (fieldX P W ω)) ε a ℓ ^ p ∂P ≤
          ENNReal.ofReal (C * min (ε ^ (-(p * (γ / ξ)))) (ε ^ (-(p * r)))) := by
  have hΔ1 : 1 < γ / ξ := one_lt_gamma_div_xi_crit hd hγ hγd hξ hD
  have hΔ0 : 0 < γ / ξ := div_pos hγ hξ
  obtain ⟨q, K, hqΔ, hK, hKT⟩ := hKTH1 hd hγ hγd hξ hD (le_refl 2)
  have hq : 1 < q := hΔ1.trans hqΔ
  have hq0 : 0 < q := one_pos.trans hq
  refine ⟨1 + (γ / ξ) * (1 - 1 / q), ?_, fun r p hr hrb hp0 hpr a ℓ hℓ => ?_⟩
  · have h1 : (γ / ξ) / q < 1 := (div_lt_one hq0).2 hqΔ
    have e : (γ / ξ) * (1 - 1 / q) = γ / ξ - (γ / ξ) / q := by field_simp
    rw [e]; linarith
  have hW₀ := ConformalDimension.Field.isWhiteNoise_stdWN (d := d)
  set P₀ := LQGDimension.ExistAsm.stdP with hP₀def
  set W₀ := ConformalDimension.Field.stdWN d with hW₀def
  have hr1 : 1 < r := hΔ1.trans hr
  obtain ⟨C₀, hC₀, hBa⟩ := hBAR hγ hγd (Scale.isCompact_cube (0 : Fin d → ℝ) 1)
  obtain ⟨A, C_G, hA, hCG, hG⟩ := hGS hγ hγd (isCompact_oscBox (d := d)).isBounded
    (l := (1 + (r - 1)) * ξ) (c := (γ - ξ) + (r - 1) * ξ) (h := Real.log 2) (mul_nonneg (by linarith) hξ.le)
    (add_nonneg (by linarith [(one_lt_div hξ).1 hΔ1]) (mul_nonneg (by linarith) hξ.le)) (Real.log_pos one_lt_two)
  have hU : ∀ {p' : ℝ}, 0 < p' → p' < (γ / ξ) / r → ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε →
      ∫⁻ ω, Scale.cubeExcess (D (fieldX P₀ W₀ ω)) ε 0 1 ^ p' ∂P₀ ≤
        ENNReal.ofReal (C * min (ε ^ (-(p' * (γ / ξ)))) (ε ^ (-(p' * r)))) := fun hp' hp'r =>
    lintegral_cubeExcess_unit_rpow_le hD hW₀ hγ hξ hΔ1 hq hK hC₀ (fun b hb => hKT P₀ W₀ hW₀ 0 b hb)
      (fun b hb => hBa P₀ W₀ hW₀ b hb) hr hrb.le hA hCG
      (fun b x f hb hf hfp hfl => hG P₀ W₀ hW₀ b x f hb hf hfp hfl) hp' hp'r
  set p₁ := (p + (γ / ξ) / r) / 2 with hp₁
  have hpp₁ : p < p₁ := by linarith
  have hp₁r : p₁ < (γ / ξ) / r := by linarith
  have hp₁0 : 0 < p₁ := hp0.trans hpp₁
  have href : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε →
      ∫⁻ ω, Scale.cubeExcess (D (fieldX P₀ W₀ ω)) ε a ℓ ^ p ∂P₀ ≤
        ENNReal.ofReal (C * min (ε ^ (-(p * (γ / ξ)))) (ε ^ (-(p * r)))) := by
    rcases le_or_gt ℓ 1 with hℓ1 | hℓ1
    · obtain ⟨C₁, hC₁, hC₁b⟩ := hU hp0 hpr
      exact lintegral_cubeExcess_side_le_one hD hW₀ hγ.le hξ hp0.le (mul_pos hp0 hΔ0).le
        (mul_pos hp0 (hΔ0.trans hr)).le hC₁ hC₁b a hℓ hℓ1
    · obtain ⟨C₁, hC₁, hC₁b⟩ := hU hp₁0 hp₁r
      obtain ⟨C₂, hC₂, hC₂b⟩ := lintegral_cubeExcess_side_le_one hD hW₀ hγ.le hξ hp₁0.le (mul_pos hp₁0 hΔ0).le
        (mul_pos hp₁0 (hΔ0.trans hr)).le hC₁ hC₁b (fun i => ℓ⁻¹ * a i) one_pos le_rfl
      exact lintegral_cubeExcess_side_gt_one hD hW₀ hγ.le hξ hp0 hpp₁ hΔ0.le hr.le hC₂ a hℓ1 hC₂b
  obtain ⟨C, hC, hCb⟩ := href
  refine ⟨C, hC, ?_⟩
  intro Ω _ P W hW ε hε
  rw [lintegral_cubeExcess_eq_law hD hW a hℓ ε p, ← lintegral_cubeExcess_eq_law hD hW₀ a hℓ ε p]
  exact hCb ε hε

end Assembly

end CriticalCase.MK.Crit.TT2


/-! ## The headline (conditional, early start) and MK-A's adapter -/

namespace CriticalCase.MK.Crit

open MinkowskiContent HigherDimLQGMetric
open MinkowskiContent.Endgame (cube tripleCube)
open MinkowskiContent.Chaos (barrier)
open MinkowskiContent.Filtration (height alive)
open MinkowskiContent.Field (fieldX)

variable {d : ℕ}

set_option linter.unusedVariables false in
/-- **TT-2 headline, conditional form** (early start, plan rule D-6, ruling CR16): (7.6) with the Weyl factor for every
cube of every fixed side `ℓ > 0` (`#fixed-side-cubes`, A10), under the headlines of KTH-1, BAR and GS. -/
theorem lintegral_cubeExcess_rpow_le_frac_of
    (hKTH1 : ∀ [NeZero d] (hd : 2 ≤ d) {γ ξ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d)
      (hξ : 0 < ξ) {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ γ D) {m : ℕ} (hm : 2 ≤ m),
      ∃ q K : ℝ, γ / ξ < q ∧ 0 ≤ K ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ),
        IsWhiteNoise P W → ∀ (a : Fin d → ℝ) (b : ℝ), 0 ≤ b →
          ∫⁻ ω, (ENNReal.ofReal (Real.exp (-(ξ * b))) * treeHtInfM P W γ b D m a 0 0 ω) ^ q ∂P ≤
            ENNReal.ofReal (K * Real.exp (-(γ * b))))
    (hBAR : ∀ {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) {K : Set (Rd d)} (hK : IsCompact K),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ), IsWhiteNoise P W →
        ∀ b : ℝ, 0 ≤ b → P (MinkowskiContent.Chaos.barrier P W γ b K)ᶜ ≤ ENNReal.ofReal (C * Real.exp (-(γ * b))))
    (hGS : ∀ {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) {V₀ : Set (Rd d)} (hV₀ : Bornology.IsBounded V₀)
      {l c h : ℝ} (hl : 0 ≤ l) (hc : 0 ≤ c) (hh : 0 < h),
      ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ),
        IsWhiteNoise P W → ∀ (b : ℝ) (x : ℕ → Rd d) (f : ℝ → ℝ), 0 ≤ b → Measurable f → (∀ y, 0 < f y) →
          (∀ y z, |Real.log (f y) - Real.log (f z)| ≤ c * |y - z|) →
          ∑' n : ℕ, ∫⁻ ω in alive P W γ b ((n + 1) * h) (x n),
            ENNReal.ofReal (Real.exp (d * ((n + 1) * h)) * Real.exp (-(γ * height P W γ b ((n + 1) * h) (x n) ω)) *
              f (height P W γ b ((n + 1) * h) (x n) ω)) * oscExp P W l V₀ ((n + 1) * h) (x n) ω ∂P ≤
            ENNReal.ofReal (C * Real.exp (-(γ * b))) * ∫⁻ z in Ioi (-A), ENNReal.ofReal (min (b + A) (z + A) * f z))
    [NeZero d] (hd : 2 ≤ d) {γ ξ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d)
    (hξ : 0 < ξ) {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ γ D) :
    ∃ rb : ℝ, γ / ξ < rb ∧ ∀ r p : ℝ, γ / ξ < r → r < rb → 0 < p → p < (γ / ξ) / r →
      ∀ (a : Fin d → ℝ) (ℓ : ℝ), 0 < ℓ →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ), IsWhiteNoise P W →
        ∀ (g : C(Rd d, ℝ)) (L : ℝ), 0 ≤ L → (∀ x ∈ tripleCube a ℓ, |g x| ≤ L) → ∀ ε : ℝ, 0 < ε →
          ∫⁻ ω, Scale.cubeExcess (D (addFun (fieldX P W ω) g)) ε a ℓ ^ p ∂P ≤
            ENNReal.ofReal (C * Real.exp (C * L) * min (ε ^ (-(p * (γ / ξ)))) (ε ^ (-(p * r)))) := by
  obtain ⟨rb, hrb, H⟩ := TT2.exists_lintegral_cubeExcess_le_of hKTH1 hBAR hGS hd hγ hγd hξ hD
  refine ⟨rb, hrb, fun r p hr hrb' hp0 hpr a ℓ hℓ => ?_⟩
  obtain ⟨C, hC, hCb⟩ := H r p hr hrb' hp0 hpr a ℓ hℓ
  have hΔ0 : 0 < γ / ξ := div_pos hγ hξ
  set C' := max C (ξ * (p * r)) with hC'
  refine ⟨C', le_max_of_le_left hC, ?_⟩
  intro Ω _ P W hW g L hL hg ε hε
  have hF1 : 1 ≤ Real.exp (ξ * L) := Real.one_le_exp (mul_nonneg hξ.le hL)
  have hεF : 0 < ε / Real.exp (ξ * L) := div_pos hε (Real.exp_pos _)
  have hm0 : 0 ≤ min (ε ^ (-(p * (γ / ξ)))) (ε ^ (-(p * r))) := le_min (by positivity) (by positivity)
  have hm := TT2.min_div_rpow_le' hε hF1 (mul_le_mul_of_nonneg_left hr.le hp0.le)
  have hE : Real.exp (ξ * L) ^ (p * r) ≤ Real.exp (C' * L) := by
    rw [← Real.exp_mul]
    refine Real.exp_le_exp.2 ?_
    calc ξ * L * (p * r) = ξ * (p * r) * L := by ring
      _ ≤ C' * L := mul_le_mul_of_nonneg_right (le_max_right _ _) hL
  calc ∫⁻ ω, Scale.cubeExcess (D (addFun (fieldX P W ω) g)) ε a ℓ ^ p ∂P
      ≤ ∫⁻ ω, Scale.cubeExcess (D (fieldX P W ω)) (ε / Real.exp (ξ * L)) a ℓ ^ p ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [Scale.cubeExcess_addFun_le hD hW] with ω hω
        exact ENNReal.rpow_le_rpow (hω g (ξ * L) a ℓ hℓ (fun x hx =>
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hg x hx)) hξ.le) ε) hp0.le
    _ ≤ ENNReal.ofReal (C * min ((ε / Real.exp (ξ * L)) ^ (-(p * (γ / ξ))))
          ((ε / Real.exp (ξ * L)) ^ (-(p * r)))) := hCb P W hW _ hεF
    _ ≤ ENNReal.ofReal (C' * Real.exp (C' * L) * min (ε ^ (-(p * (γ / ξ)))) (ε ^ (-(p * r)))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc C * min ((ε / Real.exp (ξ * L)) ^ (-(p * (γ / ξ)))) ((ε / Real.exp (ξ * L)) ^ (-(p * r)))
            ≤ C * (Real.exp (ξ * L) ^ (p * r) * min (ε ^ (-(p * (γ / ξ)))) (ε ^ (-(p * r)))) :=
              mul_le_mul_of_nonneg_left hm hC
          _ ≤ C' * (Real.exp (C' * L) * min (ε ^ (-(p * (γ / ξ)))) (ε ^ (-(p * r)))) :=
              mul_le_mul (le_max_left _ _) (mul_le_mul_of_nonneg_right hE hm0)
                (mul_nonneg (Real.rpow_nonneg (Real.exp_pos _).le _) hm0) (hC.trans (le_max_left _ _))
          _ = _ := by ring

set_option linter.unusedVariables false in
/-- **TT-2 adapter, conditional form** (MK-A's I5): (7.6) at exponent `1/2` for every cube of side `≤ 1`, from the
conditional headline's Ω-uniform core with `g = 0`. -/
theorem fracHalfAt_crit_of
    (hKTH1 : ∀ [NeZero d] (hd : 2 ≤ d) {γ ξ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d)
      (hξ : 0 < ξ) {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ γ D) {m : ℕ} (hm : 2 ≤ m),
      ∃ q K : ℝ, γ / ξ < q ∧ 0 ≤ K ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ),
        IsWhiteNoise P W → ∀ (a : Fin d → ℝ) (b : ℝ), 0 ≤ b →
          ∫⁻ ω, (ENNReal.ofReal (Real.exp (-(ξ * b))) * treeHtInfM P W γ b D m a 0 0 ω) ^ q ∂P ≤
            ENNReal.ofReal (K * Real.exp (-(γ * b))))
    (hBAR : ∀ {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) {K : Set (Rd d)} (hK : IsCompact K),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ), IsWhiteNoise P W →
        ∀ b : ℝ, 0 ≤ b → P (MinkowskiContent.Chaos.barrier P W γ b K)ᶜ ≤ ENNReal.ofReal (C * Real.exp (-(γ * b))))
    (hGS : ∀ {γ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) {V₀ : Set (Rd d)} (hV₀ : Bornology.IsBounded V₀)
      {l c h : ℝ} (hl : 0 ≤ l) (hc : 0 ≤ c) (hh : 0 < h),
      ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ),
        IsWhiteNoise P W → ∀ (b : ℝ) (x : ℕ → Rd d) (f : ℝ → ℝ), 0 ≤ b → Measurable f → (∀ y, 0 < f y) →
          (∀ y z, |Real.log (f y) - Real.log (f z)| ≤ c * |y - z|) →
          ∑' n : ℕ, ∫⁻ ω in alive P W γ b ((n + 1) * h) (x n),
            ENNReal.ofReal (Real.exp (d * ((n + 1) * h)) * Real.exp (-(γ * height P W γ b ((n + 1) * h) (x n) ω)) *
              f (height P W γ b ((n + 1) * h) (x n) ω)) * oscExp P W l V₀ ((n + 1) * h) (x n) ω ∂P ≤
            ENNReal.ofReal (C * Real.exp (-(γ * b))) * ∫⁻ z in Ioi (-A), ENNReal.ofReal (min (b + A) (z + A) * f z))
    [NeZero d] (hd : 2 ≤ d) {γ ξ : ℝ} (hγ : 0 < γ) (hγd : γ ^ 2 = 2 * d) (hξ : 0 < ξ)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ γ D) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WN d → Ω → ℝ} (hW : IsWhiteNoise P W) : FracHalfAt P W D := by
  obtain ⟨rb, hrb, H⟩ := TT2.exists_lintegral_cubeExcess_le_of hKTH1 hBAR hGS hd hγ hγd hξ hD
  have hΔ0 : 0 < γ / ξ := div_pos hγ hξ
  have hm1 : γ / ξ < min rb (2 * (γ / ξ)) := lt_min hrb (by linarith)
  set r := (γ / ξ + min rb (2 * (γ / ξ))) / 2 with hr
  have hr1 : γ / ξ < r := by linarith
  have hr2 : r < rb := by linarith [min_le_left rb (2 * (γ / ξ))]
  have hr3 : r < 2 * (γ / ξ) := by linarith [min_le_right rb (2 * (γ / ξ))]
  have hp : (1 / 2 : ℝ) < (γ / ξ) / r := by rw [lt_div_iff₀ (hΔ0.trans hr1)]; linarith
  refine ⟨1 / 2 * (γ / ξ), by positivity, fun a s hs _ => ?_⟩
  obtain ⟨C, hC, hCb⟩ := H r (1 / 2) hr1 hr2 (by norm_num) hp a s hs
  refine ⟨C, hC, fun ε hε => (hCb P W hW ε hε).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  exact mul_le_mul_of_nonneg_left (min_le_left _ _) hC

end CriticalCase.MK.Crit
