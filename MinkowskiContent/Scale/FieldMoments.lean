import MinkowskiContent.Scale.Moments
import MinkowskiContent.Coarse.ScalingTilt

/-!
# Proposition 3.2 for the fine field and its Weyl perturbations (blueprint B §3.2, D3; packet MB-1)

Source: [MC] §7 (7.5)–(7.6) and §9.4 (Weyl uniformity), blueprint `blueprint/B.md` §3.2 (the last two bullets) and §5.5 (a).

For a strong metric `D` at `(ξ, Q)` (`ξ > 0`) and the fine field `X` of a white noise (packet MA-1), under the full-cube
moment hypothesis `FullCubeMoment (D ∘ X) P p χ(p)` (packet MA-4; `χ(p) > d`):

* `lintegral_cubeExcess_fieldX_le`: `E[V_ε(C; D_X)] ≤ C ε^{-p} r^{χ(p)}` for every cube of side `r ≤ 1`, every `ε > 0`;
* `cubeExcess_addFun_le` (pathwise Weyl comparison, blueprint §3.2 last bullet): a.s., for every continuous `g` and every
  cube with `ξ g ≤ b` on `3C`: `V_ε(C; D_{X+g}) ≤ V_{e^{-b} ε}(C; D_X)`;
* `lintegral_cubeExcess_addFun_le`: for deterministic `g ∈ C(ℝ^d)` with `ξ g ≤ b` on `3C`:
  `E[V_ε(C; D_{X+g})] ≤ C e^{p b} ε^{-p} r^{χ(p)}` (the blueprint's factor `e^{ξ q ‖g‖}`, `b = ξ ‖g‖`);
* `lintegral_cubeExcess_addFun_rpow_le`: the same for `E[V_ε^θ]`, `0 < θ ≤ 1` (Jensen).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace MinkowskiContent.Scale

open HigherDimLQGMetric (DistRd ContMetric IsStrongExpMetric addFun weylScale)
open HigherDimLFPP (Rd WN IsWhiteNoise)
open MinkowskiContent.Endgame (cube openCube tripleCube internalCoverNum)
open MinkowskiContent.Field (fieldX)
open MinkowskiContent.Coarse (chi)

variable {d : ℕ}

/-- **N2/N6 for `V_ε`**: if `D₁^{3C} ≤ c D₂^{3C}` on `3C` (`c > 0`) then `V_ε(C; D₁) ≤ V_{ε/c}(C; D₂)`. -/
theorem cubeExcess_le_of_internal_le {D₁ D₂ : ContMetric d} {a : Fin d → ℝ} {s : ℝ} (hs : 0 < s) {c : ℝ}
    (hc : 0 < c) (h : ∀ x ∈ tripleCube a s, ∀ y ∈ tripleCube a s,
      D₁.internal (tripleCube a s) x y ≤ ENNReal.ofReal c * D₂.internal (tripleCube a s) x y) (ε : ℝ) :
    cubeExcess D₁ ε a s ≤ cubeExcess D₂ (ε / c) a s :=
  tsub_le_tsub_right (ENat.toENNReal_le.2
    (MinkowskiContent.Coarse.internalCoverNum_le_of_internal_le (cube_subset_tripleCube hs) hc h ε)) 1

/-- A continuous function is bounded below on the triple of a cube. -/
theorem exists_le_on_tripleCube (f : C(Rd d, ℝ)) (a : Fin d → ℝ) (s : ℝ) :
    ∃ m : ℝ, ∀ x ∈ tripleCube a s, m ≤ f x := by
  have hK : IsCompact (closure (tripleCube a s)) := (isBounded_tripleCube a s).isCompact_closure
  obtain ⟨m, hm⟩ := hK.bddBelow_image f.continuous.continuousOn
  exact ⟨m, fun x hx => hm (mem_image_of_mem _ (subset_closure hx))⟩

section Field

variable [NeZero d] {ξ Q : ℝ} {D : DistRd d → ContMetric d}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

theorem aemeasurable_D_fieldX (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) :
    AEMeasurable (fun ω => D (fieldX P W ω)) P :=
  (hD.measurable.comp (MinkowskiContent.Field.measurable_fieldX hW)).aemeasurable

/-- **Proposition 3.2 for `D_X`**: `E[V_ε(C; D_X)] ≤ C ε^{-p} r^{χ(p)}` (cubes of side `r ≤ 1`, any position, `ε > 0`). -/
theorem lintegral_cubeExcess_fieldX_le (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) {p : ℝ}
    (hp : 0 < p) (hχ : (d : ℝ) < chi ξ Q p) (hfull : FullCubeMoment (fun ω => D (fieldX P W ω)) P p (chi ξ Q p)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Fin d → ℝ) (r : ℝ), 0 < r → r ≤ 1 → ∀ ε : ℝ, 0 < ε →
      ∫⁻ ω, cubeExcess (D (fieldX P W ω)) ε a r ∂P ≤ ENNReal.ofReal (C * ε ^ (-p) * r ^ chi ξ Q p) :=
  lintegral_cubeExcess_le (aemeasurable_D_fieldX hD hW) (MinkowskiContent.Field.ae_isLength_fieldX hD hW) hp hχ
    hfull

/-- **Weyl comparison of `V_ε` (blueprint B §3.2, last bullet)**: a.s., for every continuous `g`, every cube `C` and
every `b` with `ξ g ≤ b` on `3C`: `V_ε(C; D_{X+g}) ≤ V_{e^{-b} ε}(C; D_X)`. -/
theorem cubeExcess_addFun_le (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) :
    ∀ᵐ ω ∂P, ∀ (g : C(Rd d, ℝ)) (b : ℝ) (a : Fin d → ℝ) (r : ℝ), 0 < r →
      (∀ x ∈ tripleCube a r, ξ * g x ≤ b) → ∀ ε : ℝ,
        cubeExcess (D (addFun (fieldX P W ω) g)) ε a r ≤ cubeExcess (D (fieldX P W ω)) (ε / Real.exp b) a r := by
  filter_upwards [MinkowskiContent.Field.ae_weylScale_fieldX hD hW] with ω hω g b a r hr hb ε
  obtain ⟨m, hm⟩ := exists_le_on_tripleCube (ContinuousMap.const (Rd d) ξ * g) a r
  refine cubeExcess_le_of_internal_le hr (Real.exp_pos b) (fun x _ y _ => ?_) ε
  exact (HigherDimLQGMetric.internal_mem_Icc_of_le (D (addFun (fieldX P W ω) g)) (fun x y => (hω g x y).symm)
    (isOpen_tripleCube a r) (fun x hx => hm x hx) hb x y).2

/-- **Proposition 3.2 for `D_{X+g}`** (deterministic `g`, `ξ g ≤ b` on `3C`):
`E[V_ε(C; D_{X+g})] ≤ C e^{p b} ε^{-p} r^{χ(p)}`. -/
theorem lintegral_cubeExcess_addFun_le (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) {p : ℝ}
    (hp : 0 < p) (hχ : (d : ℝ) < chi ξ Q p) (hfull : FullCubeMoment (fun ω => D (fieldX P W ω)) P p (chi ξ Q p)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : C(Rd d, ℝ)) (b : ℝ) (a : Fin d → ℝ) (r : ℝ), 0 < r → r ≤ 1 →
      (∀ x ∈ tripleCube a r, ξ * g x ≤ b) → ∀ ε : ℝ, 0 < ε →
        ∫⁻ ω, cubeExcess (D (addFun (fieldX P W ω) g)) ε a r ∂P ≤
          ENNReal.ofReal (C * Real.exp (p * b) * ε ^ (-p) * r ^ chi ξ Q p) := by
  obtain ⟨C, hC, h⟩ := lintegral_cubeExcess_fieldX_le hD hW hp hχ hfull
  refine ⟨C, hC, fun g b a r hr hr1 hb ε hε => ?_⟩
  have hεb : 0 < ε / Real.exp b := div_pos hε (Real.exp_pos b)
  calc ∫⁻ ω, cubeExcess (D (addFun (fieldX P W ω) g)) ε a r ∂P
      ≤ ∫⁻ ω, cubeExcess (D (fieldX P W ω)) (ε / Real.exp b) a r ∂P :=
        lintegral_mono_ae ((cubeExcess_addFun_le hD hW).mono fun ω hω => hω g b a r hr hb ε)
    _ ≤ ENNReal.ofReal (C * (ε / Real.exp b) ^ (-p) * r ^ chi ξ Q p) := h a r hr hr1 _ hεb
    _ = ENNReal.ofReal (C * Real.exp (p * b) * ε ^ (-p) * r ^ chi ξ Q p) := by
        congr 1
        rw [Real.div_rpow hε.le (Real.exp_pos b).le, ← Real.exp_mul, Real.rpow_neg hε.le]
        have h2 : Real.exp (b * -p) = (Real.exp (p * b))⁻¹ := by
          rw [← Real.exp_neg]; ring_nf
        rw [h2, div_inv_eq_mul]
        ring

/-- Two bounds give the minimum: `x ≤ C₁A`, `x ≤ C₂B` ⇒ `x ≤ max(C₁, C₂) min(A, B)` (`A, B ≥ 0`). -/
theorem le_ofReal_max_mul_min {x : ℝ≥0∞} {C₁ C₂ A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h₁ : x ≤ ENNReal.ofReal (C₁ * A)) (h₂ : x ≤ ENNReal.ofReal (C₂ * B)) :
    x ≤ ENNReal.ofReal (max C₁ C₂ * min A B) := by
  rcases le_total A B with h | h
  · rw [min_eq_left h]
    exact h₁.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hA))
  · rw [min_eq_right h]
    exact h₂.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) hB))

/-- **Proposition 3.2 for `D_{X+g}`, two exponents**: for deterministic `g` with `ξ g ≤ b` on `3C`,
`E[V_ε(C; D_{X+g})] ≤ C min{e^{p₁b} ε^{-p₁} r^{χ(p₁)}, e^{p₂b} ε^{-p₂} r^{χ(p₂)}}`. -/
theorem lintegral_cubeExcess_addFun_le_min (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) {p₁ p₂ : ℝ}
    (hp₁ : 0 < p₁) (hχ₁ : (d : ℝ) < chi ξ Q p₁)
    (hfull₁ : FullCubeMoment (fun ω => D (fieldX P W ω)) P p₁ (chi ξ Q p₁))
    (hp₂ : 0 < p₂) (hχ₂ : (d : ℝ) < chi ξ Q p₂)
    (hfull₂ : FullCubeMoment (fun ω => D (fieldX P W ω)) P p₂ (chi ξ Q p₂)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : C(Rd d, ℝ)) (b : ℝ) (a : Fin d → ℝ) (r : ℝ), 0 < r → r ≤ 1 →
      (∀ x ∈ tripleCube a r, ξ * g x ≤ b) → ∀ ε : ℝ, 0 < ε →
        ∫⁻ ω, cubeExcess (D (addFun (fieldX P W ω) g)) ε a r ∂P ≤
          ENNReal.ofReal (C * min (Real.exp (p₁ * b) * ε ^ (-p₁) * r ^ chi ξ Q p₁)
            (Real.exp (p₂ * b) * ε ^ (-p₂) * r ^ chi ξ Q p₂)) := by
  obtain ⟨C₁, hC₁, h₁⟩ := lintegral_cubeExcess_addFun_le hD hW hp₁ hχ₁ hfull₁
  obtain ⟨C₂, hC₂, h₂⟩ := lintegral_cubeExcess_addFun_le hD hW hp₂ hχ₂ hfull₂
  refine ⟨max C₁ C₂, le_max_of_le_left hC₁, fun g b a r hr hr1 hb ε hε => ?_⟩
  refine le_ofReal_max_mul_min (by positivity) (by positivity) ?_ ?_
  · have := h₁ g b a r hr hr1 hb ε hε
    rwa [show C₁ * Real.exp (p₁ * b) * ε ^ (-p₁) * r ^ chi ξ Q p₁ =
      C₁ * (Real.exp (p₁ * b) * ε ^ (-p₁) * r ^ chi ξ Q p₁) by ring] at this
  · have := h₂ g b a r hr hr1 hb ε hε
    rwa [show C₂ * Real.exp (p₂ * b) * ε ^ (-p₂) * r ^ chi ξ Q p₂ =
      C₂ * (Real.exp (p₂ * b) * ε ^ (-p₂) * r ^ chi ξ Q p₂) by ring] at this

/-- **Proposition 3.2 for `D_{X+g}`, fractional moments** (Jensen, `0 < θ ≤ 1`). -/
theorem lintegral_cubeExcess_addFun_rpow_le (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) {p : ℝ}
    (hp : 0 < p) (hχ : (d : ℝ) < chi ξ Q p) (hfull : FullCubeMoment (fun ω => D (fieldX P W ω)) P p (chi ξ Q p)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : C(Rd d, ℝ)) (b : ℝ) (a : Fin d → ℝ) (r : ℝ), 0 < r → r ≤ 1 →
      (∀ x ∈ tripleCube a r, ξ * g x ≤ b) → ∀ ε : ℝ, 0 < ε → ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
        ∫⁻ ω, cubeExcess (D (addFun (fieldX P W ω) g)) ε a r ^ θ ∂P ≤
          ENNReal.ofReal ((C * Real.exp (p * b) * ε ^ (-p) * r ^ chi ξ Q p) ^ θ) := by
  have hP := hW.isProbabilityMeasure
  obtain ⟨C, hC, h⟩ := lintegral_cubeExcess_rpow_le (aemeasurable_D_fieldX hD hW)
    (MinkowskiContent.Field.ae_isLength_fieldX hD hW) hp hχ hfull
  refine ⟨C, hC, fun g b a r hr hr1 hb ε hε θ hθ0 hθ1 => ?_⟩
  have hεb : 0 < ε / Real.exp b := div_pos hε (Real.exp_pos b)
  calc ∫⁻ ω, cubeExcess (D (addFun (fieldX P W ω) g)) ε a r ^ θ ∂P
      ≤ ∫⁻ ω, cubeExcess (D (fieldX P W ω)) (ε / Real.exp b) a r ^ θ ∂P :=
        lintegral_mono_ae ((cubeExcess_addFun_le hD hW).mono fun ω hω =>
          ENNReal.rpow_le_rpow (hω g b a r hr hb ε) hθ0.le)
    _ ≤ ENNReal.ofReal ((C * (ε / Real.exp b) ^ (-p) * r ^ chi ξ Q p) ^ θ) := h a r hr hr1 _ hεb θ hθ0 hθ1
    _ = ENNReal.ofReal ((C * Real.exp (p * b) * ε ^ (-p) * r ^ chi ξ Q p) ^ θ) := by
        congr 2
        rw [Real.div_rpow hε.le (Real.exp_pos b).le, ← Real.exp_mul, Real.rpow_neg hε.le]
        have h2 : Real.exp (b * -p) = (Real.exp (p * b))⁻¹ := by
          rw [← Real.exp_neg]; ring_nf
        rw [h2, div_inv_eq_mul]
        ring

/-! ## The rescaled fine field `X′ = X^{<e^{-t}}(e^{-t} · + z)` -/

theorem aemeasurable_D_fineShift (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) (t : ℝ) (z : Rd d) :
    AEMeasurable (fun ω => D (MinkowskiContent.Field.fineShift P W t z ω)) P :=
  (hD.measurable.comp (MinkowskiContent.Field.measurable_fineShift hW t z)).aemeasurable

theorem ae_isLength_fineShift (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) (t : ℝ) (z : Rd d) :
    ∀ᵐ ω ∂P, (D (MinkowskiContent.Field.fineShift P W t z ω)).IsLength := by
  have := hW.isProbabilityMeasure
  exact hD.length P _ (MinkowskiContent.Field.isLGFPlusCont_fineShift hW t z)

/-- The full-cube moment transfers to the rescaled fine field `X′ = fineShift P W t z` (`t ≥ 0`), which has the law of
`X` (MA-1); hence every result of `Scale/Moments.lean` and `Scale/Shrink.lean` applies to `D_{X′}` as well. -/
theorem fullCubeMoment_fineShift (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) {t : ℝ} (ht : 0 ≤ t)
    (z : Rd d) {p κ : ℝ} (hfull : FullCubeMoment (fun ω => D (fieldX P W ω)) P p κ) :
    FullCubeMoment (fun ω => D (MinkowskiContent.Field.fineShift P W t z ω)) P p κ := by
  obtain ⟨C, hC, h⟩ := hfull
  refine ⟨C, hC, fun a r hr hr1 => ?_⟩
  set Φ : ContMetric d → ℝ≥0∞ := fun D₀ =>
    MinkowskiContent.Coarse.diamInAffB (tripleCube a r) (cube a r) (D₀, 0, 1) with hΦ
  have hΦm : Measurable Φ :=
    (MinkowskiContent.Coarse.measurable_diamInAffB _ _).comp (measurable_id.prodMk measurable_const)
  have e1 : ∫⁻ ω, cubeDiam (D (MinkowskiContent.Field.fineShift P W t z ω)) a r ^ p ∂P =
      ∫⁻ ω, Φ (D (MinkowskiContent.Field.fineShift P W t z ω)) ^ p ∂P :=
    lintegral_congr_ae ((ae_isLength_fineShift hD hW t z).mono fun ω hω => by
      simp only [hΦ, cubeDiam_eq_B hω a hr])
  have e2 : ∫⁻ ω, cubeDiam (D (fieldX P W ω)) a r ^ p ∂P = ∫⁻ ω, Φ (D (fieldX P W ω)) ^ p ∂P :=
    lintegral_congr_ae ((MinkowskiContent.Field.ae_isLength_fieldX hD hW).mono fun ω hω => by
      simp only [hΦ, cubeDiam_eq_B hω a hr])
  rw [e1, MinkowskiContent.Coarse.lintegral_fineShift_eq hD hW ht z hΦm p, ← e2]
  exact h a r hr hr1

end Field

end MinkowskiContent.Scale
