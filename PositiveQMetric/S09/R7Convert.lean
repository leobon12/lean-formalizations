import PositiveQMetric.S09.BridgedConvSection

/-!
# Round 7: from the increment's penalty form to the residual's majorant `ddMaj`

`conv_active_increment_s08_face_unif_win` bounds each mark's penalty increment by
`cp⁻¹ · x · ((1 + log A) + log(δ / x))` (`x` the fraction of the selected section in the moved centre's
outer box, `δ` the window fraction), and by `0` when `x = 0`. The residual `S09ConvCellResidual` asks for
`ddMaj Cent D x' P` with the fraction `x' ≥ x` in the cell's penalty box, `P ≥ 1 + log A` and `D ≥ δ`.
`r7_dpen_le_ddMaj` is that comparison: `x ↦ x (P + log(D/x))` is nondecreasing on `(0, D]` for `P ≥ 1`
(`x log(x'/x) ≤ x' − x`).
-/

noncomputable section

open scoped ENNReal

namespace PositiveQMetric

/-- `x ↦ x (P + log (D / x))` is nondecreasing on `(0, D]` when `P ≥ 1`. -/
theorem r7_xlog_mono {x x' D P : ℝ} (hx : 0 < x) (hxx : x ≤ x') (hxD : x' ≤ D) (hP : 1 ≤ P) :
    x * (P + Real.log (D / x)) ≤ x' * (P + Real.log (D / x')) := by
  have hx' : 0 < x' := lt_of_lt_of_le hx hxx
  have hD : 0 < D := lt_of_lt_of_le hx' hxD
  have hlog1 : Real.log (x' / x) ≤ x' / x - 1 := Real.log_le_sub_one_of_pos (div_pos hx' hx)
  have hsplit : Real.log (D / x) = Real.log (D / x') + Real.log (x' / x) := by
    rw [← Real.log_mul (div_pos hD hx').ne' (div_pos hx' hx).ne']
    congr 1
    field_simp
  have hlogD : 0 ≤ Real.log (D / x') := Real.log_nonneg (by rw [le_div_iff₀ hx']; linarith)
  have h1 : x * Real.log (x' / x) ≤ x' - x := by
    have := mul_le_mul_of_nonneg_left hlog1 hx.le
    have e : x * (x' / x - 1) = x' - x := by field_simp
    linarith
  rw [hsplit]
  nlinarith [mul_nonneg (sub_nonneg.2 hxx) (add_nonneg (sub_nonneg.2 hP) hlogD)]

/-- **The penalty bound of the increment lemma under the residual's majorant.** -/
theorem r7_dpen_le_ddMaj {dpen x x' δ D Aamp cp Cent P : ℝ} (hcp : 0 < cp) (hCent : cp⁻¹ ≤ Cent)
    (hA : 1 ≤ Aamp) (hAP : 1 + Real.log Aamp ≤ P) (hP : 1 ≤ P) (hx0 : 0 ≤ x) (hxx : x ≤ x')
    (hxD : x' ≤ D) (hδD : δ ≤ D)
    (hzero : x = 0 → dpen = 0)
    (hpos : 0 < x → dpen ≤ cp⁻¹ * x * ((1 + Real.log Aamp) + Real.log (δ / x)))
    (hxδ : x ≤ δ) :
    dpen ≤ ddMaj Cent D x' P := by
  have hddMaj0 : 0 ≤ ddMaj Cent D x' P := by
    unfold ddMaj
    split_ifs with h
    · have hD : 0 < D := lt_of_lt_of_le h hxD
      have : 0 ≤ Real.log (D / x') := Real.log_nonneg (by rw [le_div_iff₀ h]; linarith)
      have hc : 0 ≤ Cent := le_trans (inv_nonneg.2 hcp.le) hCent
      positivity
    · exact le_rfl
  rcases hx0.lt_or_eq with hx | hx
  · have hx' : 0 < x' := lt_of_lt_of_le hx hxx
    have hδ : 0 < δ := lt_of_lt_of_le hx hxδ
    have hD : 0 < D := lt_of_lt_of_le hδ hδD
    have hlogA : 0 ≤ Real.log Aamp := Real.log_nonneg hA
    have hlogDx : 0 ≤ Real.log (D / x) := Real.log_nonneg (by rw [le_div_iff₀ hx]; linarith)
    have hlogδ : Real.log (δ / x) ≤ Real.log (D / x) :=
      Real.log_le_log (div_pos hδ hx) (div_le_div_of_nonneg_right hδD hx.le)
    have hinner : (1 + Real.log Aamp) + Real.log (δ / x) ≤ P + Real.log (D / x) := by linarith
    have hnn : 0 ≤ x * (P + Real.log (D / x)) := by positivity
    calc dpen ≤ cp⁻¹ * x * ((1 + Real.log Aamp) + Real.log (δ / x)) := hpos hx
      _ ≤ cp⁻¹ * (x * (P + Real.log (D / x))) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinner hx.le)
            (inv_nonneg.2 hcp.le)
      _ ≤ Cent * (x * (P + Real.log (D / x))) := mul_le_mul_of_nonneg_right hCent hnn
      _ ≤ Cent * (x' * (P + Real.log (D / x'))) :=
          mul_le_mul_of_nonneg_left (r7_xlog_mono hx hxx hxD hP)
            (le_trans (inv_nonneg.2 hcp.le) hCent)
      _ = ddMaj Cent D x' P := by unfold ddMaj; rw [ite_eq_left hx']; ring
  · rw [hzero hx.symm]; exact hddMaj0

/-- **The increment's right-hand side under the residual's** (ENNReal bookkeeping): the band term of
`…_face_unif_win` (coefficient `a`, exponential factor `e^{ξ(X+G)}/e^{ξ(X−G)} = e^{2ξG}`), its core term plus
`δ₀`, and the two marks' surgery budgets (`≤ a_m e^{2ξG} · band + core_m + δ₀`) are at most
`Ccoef · rr · 2^{-cL} · e^{2ξG} · band_c + e^{ξG} · r e^{ξ(X_c+G)} refB · Yb` with
`Yb = Y_g + 2 Y_m + 1`, `δ₀ = r e^{ξ(X+G)} refB / 3`, `X ≤ X_c + G`, `band ≤ band_c`. -/
theorem r7_rhs_convert {ξ X Xc G r refB rr Cg Cm cg cm c L : ℝ} (hξ : 0 < ξ) (hr : 0 < r)
    (hrefB : 0 < refB) (hrr : 0 ≤ rr) (hCg : 0 ≤ Cg) (hCm : 0 ≤ Cm) (hL : 0 ≤ L)
    (hc : c ≤ cg) (hcm : c ≤ cm) (hX : X ≤ Xc + G)
    {band bandc Yg Ym B0 B1 : ℝ≥0∞} (hband : band ≤ bandc) (hbandc : bandc ≠ ⊤)
    (hYg : Yg ≠ ⊤) (hYm : Ym ≠ ⊤)
    (hB : ∀ B ∈ ({B0, B1} : Set ℝ≥0∞), B ≤ ENNReal.ofReal (3 * Cm * rr * Real.exp (-(cm * Real.log 2) * L)) *
        ENNReal.ofReal (Real.exp (ξ * (X + G))) * (ENNReal.ofReal (Real.exp (ξ * (X - G))))⁻¹ * band +
      ENNReal.ofReal r * (ENNReal.ofReal (Real.exp (ξ * (X + G))) * (ENNReal.ofReal refB * Ym)) +
      ENNReal.ofReal (r * Real.exp (ξ * (X + G)) * refB / 3)) :
    (ENNReal.ofReal (3 * Cg * rr * Real.exp (-(cg * Real.log 2) * L)) *
        ENNReal.ofReal (Real.exp (ξ * (X + G))) * (ENNReal.ofReal (Real.exp (ξ * (X - G))))⁻¹ * band +
      (ENNReal.ofReal r * (ENNReal.ofReal (Real.exp (ξ * (X + G))) * (ENNReal.ofReal refB * Yg)) +
        ENNReal.ofReal (r * Real.exp (ξ * (X + G)) * refB / 3)) + (B0 + B1)).toReal ≤
      (3 * Cg + 6 * Cm) * rr * (2 : ℝ) ^ (-c * L) * Real.exp (2 * ξ * G) * bandc.toReal +
        Real.exp (ξ * G) * (ENNReal.ofReal r * (ENNReal.ofReal (Real.exp (ξ * (Xc + G))) *
          (ENNReal.ofReal refB * (Yg + 2 * Ym + 1)))).toReal := by
  -- the exponential factor
  have hE : ENNReal.ofReal (Real.exp (ξ * (X + G))) * (ENNReal.ofReal (Real.exp (ξ * (X - G))))⁻¹ =
      ENNReal.ofReal (Real.exp (2 * ξ * G)) := by
    rw [← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub]
    congr 2; ring
  have h2pow : ∀ c' : ℝ, Real.exp (-(c' * Real.log 2) * L) = (2 : ℝ) ^ (-c' * L) := by
    intro c'
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  have hmono : ∀ c' : ℝ, c ≤ c' → (2 : ℝ) ^ (-c' * L) ≤ (2 : ℝ) ^ (-c * L) := by
    intro c' hc'
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith
  set e2 := Real.exp (2 * ξ * G) with he2
  set eP := Real.exp (ξ * (X + G)) with heP
  have he20 : 0 ≤ e2 := (Real.exp_pos _).le
  have heP0 : 0 ≤ eP := (Real.exp_pos _).le
  set κ : ℝ := r * eP * refB with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hcore : ∀ Y : ℝ≥0∞, ENNReal.ofReal r * (ENNReal.ofReal eP * (ENNReal.ofReal refB * Y)) =
      ENNReal.ofReal κ * Y := by
    intro Y
    rw [hκ, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hr.le]
    ring
  have hδ : ENNReal.ofReal (r * eP * refB / 3) = ENNReal.ofReal κ * 3⁻¹ := by
    rw [hκ, div_eq_mul_inv, ENNReal.ofReal_mul hκ0]
    congr 1
    rw [ENNReal.ofReal_inv_of_pos (by norm_num)]
    simp
  -- the ENNReal bound
  set aG := 3 * Cg * rr * (2 : ℝ) ^ (-cg * L) with haG
  set aM := 3 * Cm * rr * (2 : ℝ) ^ (-cm * L) with haM
  have haG0 : 0 ≤ aG := by positivity
  have haM0 : 0 ≤ aM := by positivity
  have hBb : ∀ B ∈ ({B0, B1} : Set ℝ≥0∞),
      B ≤ ENNReal.ofReal (aM * e2) * band + ENNReal.ofReal κ * Ym + ENNReal.ofReal κ * 3⁻¹ := by
    intro B hBmem
    have h := hB B hBmem
    rw [h2pow, mul_assoc (ENNReal.ofReal _) (ENNReal.ofReal _), hE, ← ENNReal.ofReal_mul haM0,
      hcore, hδ] at h
    exact h
  have hsum : ENNReal.ofReal (3 * Cg * rr * Real.exp (-(cg * Real.log 2) * L)) *
        ENNReal.ofReal eP * (ENNReal.ofReal (Real.exp (ξ * (X - G))))⁻¹ * band +
      (ENNReal.ofReal r * (ENNReal.ofReal eP * (ENNReal.ofReal refB * Yg)) +
        ENNReal.ofReal (r * eP * refB / 3)) + (B0 + B1) ≤
      ENNReal.ofReal ((aG + 2 * aM) * e2) * bandc + ENNReal.ofReal κ * (Yg + 2 * Ym + 1) := by
    rw [h2pow, mul_assoc (ENNReal.ofReal _) (ENNReal.ofReal _), hE, ← ENNReal.ofReal_mul haG0,
      hcore, hδ]
    have hB0 := hBb B0 (by simp)
    have hB1 := hBb B1 (by simp)
    calc ENNReal.ofReal (aG * e2) * band + (ENNReal.ofReal κ * Yg + ENNReal.ofReal κ * 3⁻¹) + (B0 + B1)
        ≤ ENNReal.ofReal (aG * e2) * band + (ENNReal.ofReal κ * Yg + ENNReal.ofReal κ * 3⁻¹) +
          ((ENNReal.ofReal (aM * e2) * band + ENNReal.ofReal κ * Ym + ENNReal.ofReal κ * 3⁻¹) +
           (ENNReal.ofReal (aM * e2) * band + ENNReal.ofReal κ * Ym + ENNReal.ofReal κ * 3⁻¹)) :=
          add_le_add le_rfl (add_le_add hB0 hB1)
      _ = (ENNReal.ofReal (aG * e2) + 2 * ENNReal.ofReal (aM * e2)) * band +
          ENNReal.ofReal κ * (Yg + 2 * Ym + 3 * 3⁻¹) := by ring
      _ ≤ ENNReal.ofReal ((aG + 2 * aM) * e2) * bandc + ENNReal.ofReal κ * (Yg + 2 * Ym + 1) := by
          gcongr
          · rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            exact le_of_eq (congrArg ENNReal.ofReal (by ring))
          · exact le_of_eq (ENNReal.mul_inv_cancel (by norm_num) (by norm_num))
  -- the right side in real terms
  have hfin1 : ENNReal.ofReal ((aG + 2 * aM) * e2) * bandc ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hbandc
  have hYb : Yg + 2 * Ym + 1 ≠ ⊤ := by
    refine ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hYg, ENNReal.mul_ne_top (by norm_num) hYm⟩,
      ENNReal.one_ne_top⟩
  have hfin2 : ENNReal.ofReal κ * (Yg + 2 * Ym + 1) ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hYb
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) hsum).trans ?_
  rw [ENNReal.toReal_add hfin1 hfin2, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  apply add_le_add
  · have h1 : aG + 2 * aM ≤ (3 * Cg + 6 * Cm) * rr * (2 : ℝ) ^ (-c * L) := by
      have hg := hmono cg hc
      have hm := hmono cm hcm
      rw [haG, haM]
      have : 0 ≤ 3 * Cg * rr := by positivity
      have : 0 ≤ 3 * Cm * rr := by positivity
      nlinarith
    have h2 : 0 ≤ bandc.toReal := ENNReal.toReal_nonneg
    calc (aG + 2 * aM) * e2 * bandc.toReal ≤ ((3 * Cg + 6 * Cm) * rr * (2 : ℝ) ^ (-c * L)) * e2 *
          bandc.toReal := by gcongr
      _ = _ := by ring
  · -- the core term
    have hκle : κ ≤ Real.exp (ξ * G) * (r * Real.exp (ξ * (Xc + G)) * refB) := by
      have : eP ≤ Real.exp (ξ * G) * Real.exp (ξ * (Xc + G)) := by
        rw [← Real.exp_add, heP]
        exact Real.exp_le_exp.mpr (by nlinarith)
      rw [hκ]
      calc r * eP * refB ≤ r * (Real.exp (ξ * G) * Real.exp (ξ * (Xc + G))) * refB := by gcongr
        _ = _ := by ring
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hκ0]
    have hR : (ENNReal.ofReal r * (ENNReal.ofReal (Real.exp (ξ * (Xc + G))) *
          (ENNReal.ofReal refB * (Yg + 2 * Ym + 1)))).toReal =
        r * Real.exp (ξ * (Xc + G)) * refB * (Yg + 2 * Ym + 1).toReal := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hr.le,
        ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal hrefB.le]
      ring
    rw [hR]
    have h0 : 0 ≤ (Yg + 2 * Ym + 1).toReal := ENNReal.toReal_nonneg
    calc κ * (Yg + 2 * Ym + 1).toReal ≤ (Real.exp (ξ * G) * (r * Real.exp (ξ * (Xc + G)) * refB)) *
          (Yg + 2 * Ym + 1).toReal := mul_le_mul_of_nonneg_right hκle h0
      _ = _ := by ring

end PositiveQMetric

#print axioms PositiveQMetric.r7_xlog_mono
#print axioms PositiveQMetric.r7_dpen_le_ddMaj
#print axioms PositiveQMetric.r7_rhs_convert
