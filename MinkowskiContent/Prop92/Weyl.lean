import MinkowskiContent.Prop92.Smooth
import HigherDimLQGMetric.Metric.WeylCompose

/-!
# Proposition 9.2′ (packet MB-4): continuity of the smoothed toll under Weyl perturbations, deterministic part

Blueprint B §5.5 (b), the deterministic inequality (9.9). For a radius density `ρ` (smooth, supported in
`[vl, vu] ⊂ (0, ∞)`) and `0 ≤ a ≤ a₀`:

* `exists_abs_rho_scale_le`: `|e^a ρ(e^a w) − ρ(w)| ≤ K a` (`ρ` is bounded and Lipschitz), and the difference vanishes
  off `[vl e^{-a}, vu]`;
* `lintegral_rho_mul_comp_le` (change of variables `v = e^a w`): for antitone `F`,
  `∫ ρ(v) F(e^{-a} v) dv ≤ ∫ ρ F + K a vu F(vl e^{-a})`;
* `abs_chiBar_sub_le`: if `N_r(C; D₁^{3C}) ≤ N_{r e^{-a}}(C; D₂^{3C})` and vice versa for the cubes of the unit
  characteristic, then `|χ̄_ε(D₁) − χ̄_ε(D₂)| ≤ K a vu (U_1(vl e^{-a} ε) + U_2(vl e^{-a} ε))`;
* `ae_tcount_addFun_le`: a.s., for all continuous `g, g'` with `ξ g' ≤ ξ g + a` on `3C`,
  `N_r(C; D_{X+g'}^{3C}) ≤ N_{r e^{-a}}(C; D_{X+g}^{3C})` (Weyl comparison of internal metrics, HDM).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace MinkowskiContent.Prop92

open HigherDimLQGMetric (DistRd ContMetric IsStrongExpMetric addFun diamIn weylScaleOn weylScale)
open HigherDimLFPP (Rd WN IsWhiteNoise)
open MinkowskiContent.Endgame (cube tripleCube internalCoverNum)
open MinkowskiContent.Boundary (descIdx descCorner)
open MinkowskiContent.Cube (tcount scount vbar chiBar IsRadDensity tcount_lt_top tcount_anti one_le_tcount
  one_le_scount scount_le_tcount scount_lt_top)
open MinkowskiContent.Scale (cubeExcess)
open MinkowskiContent.Field (fieldX)

variable {d : ℕ}

/-! ## The density -/

section Density

variable {ρ : ℝ → ℝ} {vl vu : ℝ}

theorem rho_hasCompactSupport (hρ : IsRadDensity ρ vl vu) : HasCompactSupport ρ :=
  HasCompactSupport.intro isCompact_Icc fun _ hv => hρ.eq_zero_of_notMem hv

theorem exists_rho_le (hρ : IsRadDensity ρ vl vu) : ∃ M : ℝ, 0 ≤ M ∧ ∀ v, ρ v ≤ M := by
  obtain ⟨M, hM⟩ := hρ.continuous.bounded_above_of_compact_support (rho_hasCompactSupport hρ)
  refine ⟨max M 0, le_max_right _ _, fun v => ?_⟩
  have := hM v
  rw [Real.norm_eq_abs] at this
  exact (le_abs_self _).trans (this.trans (le_max_left _ _))

theorem rho_scale_sub_eq_zero (hρ : IsRadDensity ρ vl vu) {a : ℝ} (ha : 0 ≤ a) {w : ℝ}
    (hw : w ∉ Icc (vl * Real.exp (-a)) vu) : Real.exp a * ρ (Real.exp a * w) - ρ w = 0 := by
  have h1 : ρ w = 0 := by
    refine hρ.eq_zero_of_notMem fun hw' => hw ⟨?_, hw'.2⟩
    exact (mul_le_of_le_one_right hρ.pos.le (Real.exp_le_one_iff.2 (by linarith))).trans hw'.1
  have h2 : ρ (Real.exp a * w) = 0 := by
    refine hρ.eq_zero_of_notMem fun hw' => hw ⟨?_, ?_⟩
    · rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos a), mul_comm]; exact hw'.1
    · have hw0 : 0 ≤ w := by
        by_contra hneg
        have : Real.exp a * w < 0 := mul_neg_of_pos_of_neg (Real.exp_pos a) (not_le.1 hneg)
        linarith [hw'.1, hρ.pos]
      calc w ≤ Real.exp a * w := le_mul_of_one_le_left hw0 (Real.one_le_exp ha)
        _ ≤ vu := hw'.2
  rw [h1, h2, mul_zero, sub_zero]

/-- **The density changes by `O(a)` under `w ↦ e^a w`**: `|e^a ρ(e^a w) − ρ(w)| ≤ K a` for `0 ≤ a ≤ a₀`. -/
theorem exists_abs_rho_scale_le (hρ : IsRadDensity ρ vl vu) (a₀ : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a, 0 ≤ a → a ≤ a₀ → ∀ w, |Real.exp a * ρ (Real.exp a * w) - ρ w| ≤ K * a := by
  obtain ⟨M, hM0, hM⟩ := exists_rho_le hρ
  obtain ⟨L, hL⟩ := hρ.smooth.lipschitzWith_of_hasCompactSupport (rho_hasCompactSupport hρ) (by simp)
  have hvu : 0 < vu := hρ.pos.trans_le hρ.le
  refine ⟨Real.exp a₀ * (M + L * vu), by positivity, fun a ha ha₀ w => ?_⟩
  by_cases hw : w ∈ Icc (vl * Real.exp (-a)) vu
  · have hw0 : 0 ≤ w := (mul_nonneg hρ.pos.le (Real.exp_pos _).le).trans hw.1
    have h1 : |ρ (Real.exp a * w) - ρ w| ≤ L * |Real.exp a * w - w| := by
      have := hL.dist_le_mul (Real.exp a * w) w
      rwa [Real.dist_eq, Real.dist_eq] at this
    have h2 : |Real.exp a * w - w| = (Real.exp a - 1) * w := by
      rw [← sub_one_mul, abs_of_nonneg (mul_nonneg (by linarith [Real.one_le_exp ha]) hw0)]
    have h3 : Real.exp a - 1 ≤ a * Real.exp a₀ := by
      have h4 := Real.add_one_le_exp (-a)
      have h5 : Real.exp a * Real.exp (-a) = 1 := by rw [← Real.exp_add]; simp
      have h6 : Real.exp a - 1 ≤ a * Real.exp a := by nlinarith [Real.exp_pos a]
      exact h6.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ha₀) ha)
    have hρw := hρ.nonneg (Real.exp a * w)
    have hρw' : ρ (Real.exp a * w) ≤ M := hM _
    have hea : 0 ≤ Real.exp a - 1 := by linarith [Real.one_le_exp ha]
    calc |Real.exp a * ρ (Real.exp a * w) - ρ w|
        = |(Real.exp a - 1) * ρ (Real.exp a * w) + (ρ (Real.exp a * w) - ρ w)| := by ring_nf
      _ ≤ |(Real.exp a - 1) * ρ (Real.exp a * w)| + |ρ (Real.exp a * w) - ρ w| := abs_add_le _ _
      _ ≤ (Real.exp a - 1) * M + L * ((Real.exp a - 1) * w) := by
          rw [abs_of_nonneg (mul_nonneg hea hρw), ← h2]
          exact add_le_add (mul_le_mul_of_nonneg_left hρw' hea) h1
      _ = (Real.exp a - 1) * (M + L * w) := by ring
      _ ≤ (a * Real.exp a₀) * (M + L * vu) := by
          refine mul_le_mul h3 (by gcongr; exact hw.2) (by positivity) (by positivity)
      _ = Real.exp a₀ * (M + L * vu) * a := by ring
  · rw [rho_scale_sub_eq_zero hρ ha hw, abs_zero]; positivity

/-- **Change of variables `v = e^a w`** (blueprint B §5.5 (9.9)): for antitone `F`, `0 ≤ a` and
`|e^a ρ(e^a w) − ρ(w)| ≤ K a`: `∫ ρ(v) F(e^{-a} v) dv ≤ ∫ ρ F + K a vu F(vl e^{-a})`. -/
theorem lintegral_rho_mul_comp_le (hρ : IsRadDensity ρ vl vu) {K a : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a)
    (hKa : ∀ w, |Real.exp a * ρ (Real.exp a * w) - ρ w| ≤ K * a) {F : ℝ → ℝ≥0∞} (hF : Antitone F) :
    ∫⁻ v, ENNReal.ofReal (ρ v) * F (Real.exp (-a) * v) ≤
      (∫⁻ v, ENNReal.ofReal (ρ v) * F v) + ENNReal.ofReal (K * a * vu) * F (vl * Real.exp (-a)) := by
  have hvu : 0 ≤ vu := hρ.pos.le.trans hρ.le
  have hea := Real.exp_pos a
  set I : Set ℝ := Icc (vl * Real.exp (-a)) vu with hI
  -- the substitution
  have hsub : ∫⁻ v, ENNReal.ofReal (ρ v) * F (Real.exp (-a) * v) =
      ∫⁻ w, ENNReal.ofReal (Real.exp a * ρ (Real.exp a * w)) * F w := by
    have h := lintegral_comp_mul_left_pos (fun v => ENNReal.ofReal (ρ v) * F (Real.exp (-a) * v)) hea
    have e1 : ∀ w, Real.exp (-a) * (Real.exp a * w) = w := fun w => by
      rw [← mul_assoc, ← Real.exp_add]; simp
    simp only [e1] at h
    have e2 : ENNReal.ofReal (Real.exp a) * ENNReal.ofReal (Real.exp a)⁻¹ = 1 := by
      rw [← ENNReal.ofReal_mul hea.le, mul_inv_cancel₀ hea.ne', ENNReal.ofReal_one]
    calc ∫⁻ v, ENNReal.ofReal (ρ v) * F (Real.exp (-a) * v)
        = ENNReal.ofReal (Real.exp a) * (ENNReal.ofReal (Real.exp a)⁻¹ *
            ∫⁻ v, ENNReal.ofReal (ρ v) * F (Real.exp (-a) * v)) := by rw [← mul_assoc, e2, one_mul]
      _ = ENNReal.ofReal (Real.exp a) * ∫⁻ w, ENNReal.ofReal (ρ (Real.exp a * w)) * F w := by rw [h]
      _ = ∫⁻ w, ENNReal.ofReal (Real.exp a) * (ENNReal.ofReal (ρ (Real.exp a * w)) * F w) :=
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ = _ := lintegral_congr fun w => by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hea.le]
  -- the pointwise comparison
  have hpt : ∀ w, ENNReal.ofReal (Real.exp a * ρ (Real.exp a * w)) * F w ≤
      ENNReal.ofReal (ρ w) * F w + I.indicator (fun _ => ENNReal.ofReal (K * a) * F (vl * Real.exp (-a))) w := by
    intro w
    by_cases hw : w ∈ I
    · rw [indicator_of_mem hw]
      have h1 : Real.exp a * ρ (Real.exp a * w) ≤ ρ w + K * a := by
        have := hKa w
        rw [abs_le] at this
        linarith [this.2]
      calc ENNReal.ofReal (Real.exp a * ρ (Real.exp a * w)) * F w
          ≤ (ENNReal.ofReal (ρ w) + ENNReal.ofReal (K * a)) * F w := by
            gcongr
            exact (ENNReal.ofReal_le_ofReal h1).trans ENNReal.ofReal_add_le
        _ = ENNReal.ofReal (ρ w) * F w + ENNReal.ofReal (K * a) * F w := add_mul _ _ _
        _ ≤ _ := by gcongr; exact hF hw.1
    · rw [indicator_of_notMem hw, add_zero]
      have := rho_scale_sub_eq_zero hρ ha hw
      rw [show Real.exp a * ρ (Real.exp a * w) = ρ w by linarith]
  have hmeas : Measurable fun w => ENNReal.ofReal (ρ w) * F w :=
    hρ.measurable.ennreal_ofReal.mul hF.measurable
  rw [hsub]
  calc ∫⁻ w, ENNReal.ofReal (Real.exp a * ρ (Real.exp a * w)) * F w
      ≤ ∫⁻ w, (ENNReal.ofReal (ρ w) * F w +
          I.indicator (fun _ => ENNReal.ofReal (K * a) * F (vl * Real.exp (-a))) w) := lintegral_mono hpt
    _ = (∫⁻ w, ENNReal.ofReal (ρ w) * F w) +
          ∫⁻ w, I.indicator (fun _ => ENNReal.ofReal (K * a) * F (vl * Real.exp (-a))) w :=
        lintegral_add_left hmeas _
    _ ≤ _ := by
        gcongr
        rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc]
        have hvol : ENNReal.ofReal (vu - vl * Real.exp (-a)) ≤ ENNReal.ofReal vu := by
          have : 0 ≤ vl * Real.exp (-a) := mul_nonneg hρ.pos.le (Real.exp_pos _).le
          exact ENNReal.ofReal_le_ofReal (by linarith)
        calc ENNReal.ofReal (K * a) * F (vl * Real.exp (-a)) * ENNReal.ofReal (vu - vl * Real.exp (-a))
            ≤ ENNReal.ofReal (K * a) * F (vl * Real.exp (-a)) * ENNReal.ofReal vu := by gcongr
          _ = ENNReal.ofReal (K * a * vu) * F (vl * Real.exp (-a)) := by
            rw [ENNReal.ofReal_mul (by positivity : 0 ≤ K * a)]; ring

end Density

/-! ## Smoothed excesses -/

section Excess

variable {ρ : ℝ → ℝ} {vl vu : ℝ}

/-- `sV_ε(C) = ∫ ρ(v) V_{vε}(C) dv`. -/
def sV (ρ : ℝ → ℝ) (D : ContMetric d) (c : Fin d → ℝ) (s ε : ℝ) : ℝ≥0∞ :=
  ∫⁻ v, ENNReal.ofReal (ρ v) * ((tcount D c s (v * ε) : ℝ≥0∞) - 1)

theorem scount_eq_one_add_sV (hρ : IsRadDensity ρ vl vu) (D : ContMetric d) (c : Fin d → ℝ) {s : ℝ}
    (hs : 0 ≤ s) {ε : ℝ} : scount ρ D c s ε = 1 + sV ρ D c s ε := by
  unfold scount sV
  have h1 : ∀ v, (tcount D c s (v * ε) : ℝ≥0∞) = 1 + ((tcount D c s (v * ε) : ℝ≥0∞) - 1) := fun v => by
    have : (1 : ℝ≥0∞) ≤ (tcount D c s (v * ε) : ℝ≥0∞) := by
      have := one_le_tcount D c hs (v * ε)
      exact_mod_cast this
    rw [add_tsub_cancel_of_le this]
  calc ∫⁻ v, ENNReal.ofReal (ρ v) * (tcount D c s (v * ε) : ℝ≥0∞)
      = ∫⁻ v, (ENNReal.ofReal (ρ v) + ENNReal.ofReal (ρ v) * ((tcount D c s (v * ε) : ℝ≥0∞) - 1)) := by
        refine lintegral_congr fun v => ?_
        conv_lhs => rw [h1 v]
        rw [mul_add, mul_one]
    _ = (∫⁻ v, ENNReal.ofReal (ρ v)) + ∫⁻ v, ENNReal.ofReal (ρ v) * ((tcount D c s (v * ε) : ℝ≥0∞) - 1) :=
        lintegral_add_left hρ.measurable.ennreal_ofReal _
    _ = _ := by rw [hρ.lintegral_eq_one]

theorem vbar_eq_toReal_sV (hρ : IsRadDensity ρ vl vu) {D : ContMetric d} (hD : D.IsLength) (c : Fin d → ℝ)
    {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) : vbar ρ D c s ε = (sV ρ D c s ε).toReal := by
  have hfin := scount_lt_top hρ hD c hs hε
  rw [scount_eq_one_add_sV hρ D c hs.le] at hfin
  rw [vbar, scount_eq_one_add_sV hρ D c hs.le, ENNReal.toReal_add ENNReal.one_ne_top
    (ENNReal.add_lt_top.1 hfin).2.ne, ENNReal.toReal_one]
  ring

theorem sV_lt_top (hρ : IsRadDensity ρ vl vu) {D : ContMetric d} (hD : D.IsLength) (c : Fin d → ℝ)
    {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) : sV ρ D c s ε < ⊤ := by
  have hfin := scount_lt_top hρ hD c hs hε
  rw [scount_eq_one_add_sV hρ D c hs.le] at hfin
  exact (ENNReal.add_lt_top.1 hfin).2

/-- **One-sided comparison of smoothed excesses**: if `N_r(C; D₁) ≤ N_{r e^{-a}}(C; D₂)` for every `r`, then
`V̄_ε(C; D₁) ≤ V̄_ε(C; D₂) + K a vu V_{vl e^{-a} ε}(C; D₂)`. -/
theorem vbar_le_of_tcount_le (hρ : IsRadDensity ρ vl vu) {K a : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a)
    (hKa : ∀ w, |Real.exp a * ρ (Real.exp a * w) - ρ w| ≤ K * a) {D₁ D₂ : ContMetric d} (hD₁ : D₁.IsLength)
    (hD₂ : D₂.IsLength) {c : Fin d → ℝ} {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε)
    (h : ∀ r, tcount D₁ c s r ≤ tcount D₂ c s (r / Real.exp a)) :
    vbar ρ D₁ c s ε ≤ vbar ρ D₂ c s ε +
      (ENNReal.ofReal (K * a * vu) * cubeExcess D₂ (vl * Real.exp (-a) * ε) c s).toReal := by
  set F : ℝ → ℝ≥0∞ := fun w => (tcount D₂ c s (w * ε) : ℝ≥0∞) - 1 with hFdef
  have hF : Antitone F := fun w w' hww' => by
    simp only [hFdef]
    gcongr
    exact tcount_anti D₂ c s (mul_le_mul_of_nonneg_right hww' hε.le)
  have h1 : sV ρ D₁ c s ε ≤ ∫⁻ v, ENNReal.ofReal (ρ v) * F (Real.exp (-a) * v) := by
    refine lintegral_mono fun v => ?_
    gcongr
    simp only [hFdef]
    gcongr
    have e : v * ε / Real.exp a = Real.exp (-a) * v * ε := by rw [Real.exp_neg]; field_simp
    rw [← e]
    exact h (v * ε)
  have h2 := (h1.trans (lintegral_rho_mul_comp_le hρ hK ha hKa hF))
  have hfin₂ := sV_lt_top hρ hD₂ c hs hε
  have hX : ENNReal.ofReal (K * a * vu) * cubeExcess D₂ (vl * Real.exp (-a) * ε) c s ≠ ⊤ := by
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    unfold cubeExcess
    refine ne_top_of_le_ne_top (ENat.toENNReal_ne_top.2 ?_) tsub_le_self
    exact (tcount_lt_top hD₂ c hs (mul_pos (mul_pos hρ.pos (Real.exp_pos _)) hε)).ne
  rw [vbar_eq_toReal_sV hρ hD₁ c hs hε, vbar_eq_toReal_sV hρ hD₂ c hs hε,
    ← ENNReal.toReal_add hfin₂.ne hX]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin₂.ne, hX⟩) (h2.trans (le_of_eq ?_))
  rfl

end Excess

/-! ## The smoothed toll -/

section Toll

variable {ρ : ℝ → ℝ} {vl vu : ℝ}

theorem cubeExcess_ne_top {D : ContMetric d} (hD : D.IsLength) (c : Fin d → ℝ) {s r : ℝ} (hs : 0 < s)
    (hr : 0 < r) : cubeExcess D r c s ≠ ⊤ := by
  unfold cubeExcess
  exact ne_top_of_le_ne_top (ENat.toENNReal_ne_top.2 (tcount_lt_top hD c hs hr).ne) tsub_le_self

/-- Two-sided comparison of smoothed excesses. -/
theorem abs_vbar_sub_le (hρ : IsRadDensity ρ vl vu) {K a : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a)
    (hKa : ∀ w, |Real.exp a * ρ (Real.exp a * w) - ρ w| ≤ K * a) {D₁ D₂ : ContMetric d} (hD₁ : D₁.IsLength)
    (hD₂ : D₂.IsLength) {c : Fin d → ℝ} {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε)
    (h₁₂ : ∀ r, tcount D₁ c s r ≤ tcount D₂ c s (r / Real.exp a))
    (h₂₁ : ∀ r, tcount D₂ c s r ≤ tcount D₁ c s (r / Real.exp a)) :
    |vbar ρ D₁ c s ε - vbar ρ D₂ c s ε| ≤ K * a * vu *
      ((cubeExcess D₁ (vl * Real.exp (-a) * ε) c s).toReal + (cubeExcess D₂ (vl * Real.exp (-a) * ε) c s).toReal) := by
  have hvu : 0 ≤ vu := hρ.pos.le.trans hρ.le
  have hr : 0 < vl * Real.exp (-a) * ε := mul_pos (mul_pos hρ.pos (Real.exp_pos _)) hε
  have e : ∀ X : ℝ≥0∞, (ENNReal.ofReal (K * a * vu) * X).toReal = K * a * vu * X.toReal := fun X => by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have h1 := vbar_le_of_tcount_le hρ hK ha hKa hD₁ hD₂ hs hε h₁₂
  have h2 := vbar_le_of_tcount_le hρ hK ha hKa hD₂ hD₁ hs hε h₂₁
  rw [e] at h1 h2
  have hn1 : 0 ≤ (cubeExcess D₁ (vl * Real.exp (-a) * ε) c s).toReal := ENNReal.toReal_nonneg
  have hn2 : 0 ≤ (cubeExcess D₂ (vl * Real.exp (-a) * ε) c s).toReal := ENNReal.toReal_nonneg
  have hKav : 0 ≤ K * a * vu := by positivity
  rw [abs_le]
  constructor <;> nlinarith

/-- **(9.9)**: if `N_r(C; D₁^{3C}) ≤ N_{r e^{-a}}(C; D₂^{3C})` and vice versa for every cube `C` of side `s > 0` with
`3C ⊆ 3A`, then `|χ̄_ε(D₁) − χ̄_ε(D₂)| ≤ K a vu (U_1(vl e^{-a} ε) + U_2(vl e^{-a} ε))`. -/
theorem abs_chiBar_sub_le (hρ : IsRadDensity ρ vl vu) {K a : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a)
    (hKa : ∀ w, |Real.exp a * ρ (Real.exp a * w) - ρ w| ≤ K * a) {m : ℕ} (hm : 1 ≤ m) {D₁ D₂ : ContMetric d}
    (hD₁ : D₁.IsLength) (hD₂ : D₂.IsLength) {ε : ℝ} (hε : 0 < ε)
    (h₁₂ : ∀ (c : Fin d → ℝ) (s : ℝ), 0 < s → tripleCube c s ⊆ tripleCube 0 1 → ∀ r,
      tcount D₁ c s r ≤ tcount D₂ c s (r / Real.exp a))
    (h₂₁ : ∀ (c : Fin d → ℝ) (s : ℝ), 0 < s → tripleCube c s ⊆ tripleCube 0 1 → ∀ r,
      tcount D₂ c s r ≤ tcount D₁ c s (r / Real.exp a)) :
    ENNReal.ofReal |chiBar ρ m D₁ 0 1 ε - chiBar ρ m D₂ 0 1 ε| ≤
      ENNReal.ofReal (K * a * vu) * (uSum m D₁ (vl * Real.exp (-a) * ε) + uSum m D₂ (vl * Real.exp (-a) * ε)) := by
  have hvu : 0 ≤ vu := hρ.pos.le.trans hρ.le
  have hKav : 0 ≤ K * a * vu := by positivity
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hcs : (0 : ℝ) < 1 / (m : ℝ) ^ 1 := by positivity
  have hr : 0 < vl * Real.exp (-a) * ε := mul_pos (mul_pos hρ.pos (Real.exp_pos _)) hε
  have hsub : ∀ κ ∈ descIdx d m 1, tripleCube (descCorner 0 1 m 1 κ) (1 / (m : ℝ) ^ 1) ⊆ tripleCube 0 1 :=
    fun κ hκ => MinkowskiContent.Scale.tripleCube_subcube_subset (a := 0) zero_le_one hm hκ
  set r := vl * Real.exp (-a) * ε with hrdef
  -- the per-cube bounds
  have hA := abs_vbar_sub_le hρ hK ha hKa hD₁ hD₂ one_pos hε (h₁₂ 0 1 one_pos subset_rfl)
    (h₂₁ 0 1 one_pos subset_rfl) (c := 0)
  have hκ : ∀ κ ∈ descIdx d m 1, |vbar ρ D₁ (descCorner 0 1 m 1 κ) (1 / (m : ℝ) ^ 1) ε -
      vbar ρ D₂ (descCorner 0 1 m 1 κ) (1 / (m : ℝ) ^ 1) ε| ≤ K * a * vu *
      ((cubeExcess D₁ r (descCorner 0 1 m 1 κ) (1 / (m : ℝ) ^ 1)).toReal +
        (cubeExcess D₂ r (descCorner 0 1 m 1 κ) (1 / (m : ℝ) ^ 1)).toReal) := fun κ hκ =>
    abs_vbar_sub_le hρ hK ha hKa hD₁ hD₂ hcs hε (h₁₂ _ _ hcs (hsub κ hκ)) (h₂₁ _ _ hcs (hsub κ hκ))
  have habs : |chiBar ρ m D₁ 0 1 ε - chiBar ρ m D₂ 0 1 ε| ≤ K * a * vu *
      (((cubeExcess D₁ r 0 1).toReal + (cubeExcess D₂ r 0 1).toReal) +
        ∑ κ ∈ descIdx d m 1, ((cubeExcess D₁ r (descCorner 0 1 m 1 κ) (1 / (m : ℝ) ^ 1)).toReal +
          (cubeExcess D₂ r (descCorner 0 1 m 1 κ) (1 / (m : ℝ) ^ 1)).toReal)) := by
    unfold chiBar
    have e : vbar ρ D₁ 0 1 ε - ∑ κ ∈ descIdx d m 1, vbar ρ D₁ (descCorner 0 1 m 1 κ) (1 / (m : ℝ) ^ 1) ε -
        (vbar ρ D₂ 0 1 ε - ∑ κ ∈ descIdx d m 1, vbar ρ D₂ (descCorner 0 1 m 1 κ) (1 / (m : ℝ) ^ 1) ε) =
        (vbar ρ D₁ 0 1 ε - vbar ρ D₂ 0 1 ε) - ∑ κ ∈ descIdx d m 1,
          (vbar ρ D₁ (descCorner 0 1 m 1 κ) (1 / (m : ℝ) ^ 1) ε -
            vbar ρ D₂ (descCorner 0 1 m 1 κ) (1 / (m : ℝ) ^ 1) ε) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [e, mul_add, Finset.mul_sum]
    refine (abs_sub _ _).trans (add_le_add hA ((Finset.abs_sum_le_sum_abs _ _).trans ?_))
    exact Finset.sum_le_sum hκ
  have hfin : ∀ (D' : ContMetric d), D'.IsLength → ∀ (c : Fin d → ℝ) (s : ℝ), 0 < s →
      ENNReal.ofReal (cubeExcess D' r c s).toReal = cubeExcess D' r c s :=
    fun D' hD' c s hs => ENNReal.ofReal_toReal (cubeExcess_ne_top hD' c hs hr)
  calc ENNReal.ofReal |chiBar ρ m D₁ 0 1 ε - chiBar ρ m D₂ 0 1 ε|
      ≤ ENNReal.ofReal (K * a * vu *
          (((cubeExcess D₁ r 0 1).toReal + (cubeExcess D₂ r 0 1).toReal) +
            ∑ κ ∈ descIdx d m 1, ((cubeExcess D₁ r (descCorner 0 1 m 1 κ) (1 / (m : ℝ) ^ 1)).toReal +
              (cubeExcess D₂ r (descCorner 0 1 m 1 κ) (1 / (m : ℝ) ^ 1)).toReal))) :=
        ENNReal.ofReal_le_ofReal habs
    _ = ENNReal.ofReal (K * a * vu) * (uSum m D₁ r + uSum m D₂ r) := by
        rw [ENNReal.ofReal_mul hKav]
        congr 1
        rw [ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun _ _ => by positivity),
          ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
          ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
        simp only [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg, hfin D₁ hD₁ _ _ one_pos,
          hfin D₂ hD₂ _ _ one_pos, hfin D₁ hD₁ _ _ hcs, hfin D₂ hD₂ _ _ hcs, uSum, Finset.sum_add_distrib]
        ring

end Toll

/-! ## The Weyl comparison for the perturbed fine field -/

section Field

variable [NeZero d] {ξ Q : ℝ} {D : DistRd d → ContMetric d}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- **Weyl comparison of covering counts** (a.s., all `g, g'`, all cubes): if `ξ g' ≤ ξ g + a` on `3C`, then
`N_r(C; D_{X+g'}^{3C}) ≤ N_{r e^{-a}}(C; D_{X+g}^{3C})`. -/
theorem ae_tcount_addFun_le (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) :
    ∀ᵐ ω ∂P, ∀ (g g' : C(Rd d, ℝ)) (a : ℝ) (c : Fin d → ℝ) (s : ℝ), 0 < s →
      (∀ x ∈ tripleCube c s, ξ * g' x ≤ ξ * g x + a) → ∀ r,
        tcount (D (addFun (fieldX P W ω) g')) c s r ≤ tcount (D (addFun (fieldX P W ω) g)) c s (r / Real.exp a) := by
  filter_upwards [MinkowskiContent.Field.ae_weylScale_fieldX hD hW] with ω hω g g' a c s hs h r
  refine MinkowskiContent.Coarse.internalCoverNum_le_of_internal_le (MinkowskiContent.Scale.cube_subset_tripleCube hs)
    (Real.exp_pos a) (fun x _ y _ => ?_) r
  have hU := MinkowskiContent.Scale.isOpen_tripleCube c s
  rw [← HigherDimLQGMetric.weylScaleOn_eq_internal (D (addFun (fieldX P W ω) g')) (fun x y => (hω g' x y).symm) hU,
    ← HigherDimLQGMetric.weylScaleOn_eq_internal (D (addFun (fieldX P W ω) g)) (fun x y => (hω g x y).symm) hU]
  exact HigherDimLQGMetric.weylScaleOn_le_exp_mul h

end Field

end MinkowskiContent.Prop92
