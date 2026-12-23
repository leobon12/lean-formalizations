import NonposCharge.Proofs.S07LowArm

/-!
# Proposition 7.6 (`prop:lowevent`): a cheap crossing of a slab gives a target
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLQGMetric.DGZ
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.S07Low

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The bound of `U^𝗐` in Step 5. -/
def markBd (K : NoiseKernel d) (ξ δ η ε₁ Λ : ℝ) (m k₀ : ℕ) : ℝ :=
  2 * (ε₁ * m + |alphaPar K ξ| * k₀ + (Real.log (levA d ξ δ η Λ m) + 4) / ξ) + δ * m

/-- Steps 3-5: a target from a cheap path which crosses a slab. -/
theorem exists_target (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) (S : Setup K P) {δ η Λ ε₁ : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hη' : η ≤ 1 / 200) (hΛ : 1 ≤ Λ) (hε₁ : 0 < ε₁) {m N k₀ : ℕ} (hm : 4 ≤ m) {ω : Ω} (hg : IsGood S ξ δ ε₁ m N k₀ ω)
    (hdef : S.a ξ ((m + N : ℕ) : ℝ≥0) ≤ Λ * S.envC ξ η (m + N)) {Q : ℝ → Space d} {q q' : Space d} (hQ : HigherDimLFPP.IsPcwC1Path Q q q')
    (hQ2 : MapsTo Q (Icc 0 1) (cbox 0 2)) (hlen : weightedLength ξ (S.sharp ((m + N : ℕ) : ℝ≥0) ω) Q ≤ ENNReal.ofReal (3 * S.a ξ ((m + N : ℕ) : ℝ≥0)))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (hfar : Q b ∉ obox (Q a) (1 / 16 + (2 : ℝ) ^ (-(m : ℝ)))) :
    ∃ w : Target d m, (∃ s ∈ Icc a b, ∀ i, |w.center i - Q s i| ≤ (2 : ℝ) ^ (-(m : ℝ)) / 16) ∧
      ∀ u ∈ cbox (0 : Space d) ((2 : ℝ) ^ (-(m : ℝ)) / 16), ∀ κ : ℝ, 0 ≤ κ →
        w.mark (alphaPar K ξ) κ (shiftLevels u (S.levels ω)) (m + N) ((fun x => x - u) '' (Q '' Icc 0 1)) ≤ markBd K ξ δ η ε₁ Λ m k₀ := by
  have hr : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℝ)) := Real.rpow_pos_of_pos two_pos _
  have hr1 : (2 : ℝ) ^ (-(m : ℝ)) ≤ 1 / 16 := by
    refine (Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg (show (4 : ℝ) ≤ m by exact_mod_cast hm))).trans ?_
    rw [Real.rpow_neg two_pos.le]; norm_num
  set r : ℝ := (2 : ℝ) ^ (-(m : ℝ)) with hrdef
  set an := S.a ξ ((m + N : ℕ) : ℝ≥0) with han
  have han0 : 0 < an := S.a_pos hξ _
  have hδm : 0 ≤ δ * m := by positivity
  set F : Space d → ℝ := fun x => S.H 0 m x ω with hFdef
  have hF : Continuous F := S.continuous_H m.cast_nonneg ω
  have hsub01 : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha hb
  have h24 : ∀ x ∈ cbox (0 : Space d) 2, ∀ y ∈ cbox x (2 * r), y ∈ cbox (0 : Space d) 4 := fun x hx y hy i => by
    have h1 := hx i; have h2 := hy i
    simp only [PiLp.zero_apply, sub_zero] at h1 ⊢
    have h3 := abs_sub_abs_le_abs_sub (y i) (x i)
    linarith
  have hself : ∀ x : Space d, x ∈ cbox x (2 * r) := fun x i => by rw [sub_self, abs_zero]; linarith
  -- Step 3
  obtain ⟨s, hs, s', hs', hss, hsph, hmaps, hshort⟩ := exists_short_arm hξ hF hab.le (hQ.continuousOn.mono hsub01)
    (V := cbox 0 3) (fun i => (hQ2 (hsub01 (left_mem_Icc.2 hab.le)) i).trans (by norm_num)) (r := r) (ϱ := 1 / 16) (κ := δ * m) hr (by norm_num) hfar
    (fun t ht y hy => by
      have h1 := hg.osc y (h24 _ (hQ2 (hsub01 ht)) y fun i => (hy i).trans (by linarith)) (Q t) (h24 _ (hQ2 (hsub01 ht)) _ (hself _)) fun i => (hy i).trans (by linarith)
      linarith [(abs_le.1 h1).2])
    (w := lenDensity ξ (S.sharp ((m + N : ℕ) : ℝ≥0) ω) Q) (L := 3 * an) (Λ := (2 : ℝ) ^ (-((chi K ξ + δ) * m))) (by positivity) (Real.rpow_pos_of_pos two_pos _)
    ((lintegral_mono_set (Ioc_subset_Icc_self.trans hsub01)).trans hlen) hg.esc
  have hs01 := hsub01 hs
  have hs'01 := hsub01 hs'
  -- the target
  obtain ⟨p, hp⟩ := exists_mem_cbox_half (by positivity : 0 < r / 8) (Q s)
  set z := latPt (r / 8) p with hz
  have hp' : ∀ i, |z i - Q s i| ≤ r / 16 := fun i => by rw [abs_sub_comm]; exact (hp i).trans (by linarith)
  have hz52 : z ∈ cbox (0 : Space d) (5 / 2) := fun i => by
    have h1 := hQ2 hs01 i
    simp only [PiLp.zero_apply, sub_zero] at h1 ⊢
    have h3 := abs_sub_abs_le_abs_sub (z i) (Q s i)
    linarith [hp' i]
  obtain ⟨i, hi⟩ := (mem_lsph_iff.1 hsph).2
  obtain ⟨σb, hσb⟩ : ∃ σb : Bool, sgn σb * (Q s' i - Q s i) = r := by
    rcases abs_eq hr.le |>.1 hi with h | h
    · exact ⟨true, by simp [sgn, h]⟩
    · exact ⟨false, by simp [sgn, h]⟩
  set w : Target d m := ⟨p, i, σb, hz52⟩ with hw
  have hwc : w.center = z := rfl
  refine ⟨w, ⟨s, hs, hp'⟩, fun u hu κ hκ => ?_⟩
  -- the rescaled arm
  set R₀ := HigherDimLFPP.subPath Q s s' with hR₀
  have hR₀p : HigherDimLFPP.IsPcwC1Path R₀ (Q s) (Q s') := hQ.subPath hs01.1 hss.le hs'01.2
  have hR₀m : ∀ v ∈ Icc (0 : ℝ) 1, (s' - s) * v + s ∈ Icc s s' := fun v hv => ⟨by nlinarith [hv.1], by nlinarith [hv.2]⟩
  have hR₀r : ∀ v ∈ Icc (0 : ℝ) 1, R₀ v ∈ cbox (Q s) r := fun v hv => hmaps (hR₀m v hv)
  have hR₀z : ∀ v ∈ Icc (0 : ℝ) 1, ∀ j, |R₀ v j - z j| ≤ 17 / 16 * r := fun v hv j => by
    have h1 := abs_le.1 (hR₀r v hv j); have h2 := abs_le.1 (hp' j)
    exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  have hR₀2 : ∀ v ∈ Icc (0 : ℝ) 1, R₀ v ∈ cbox (0 : Space d) 4 := fun v hv =>
    h24 _ (hQ2 hs01) _ fun j => (hR₀r v hv j).trans (by linarith)
  have hz4 : z ∈ cbox (0 : Space d) 4 := h24 _ (hQ2 hs01) _ fun j => (hp' j).trans (by linarith)
  set R : ℝ → Space d := fun v => r⁻¹ • (R₀ v - z) with hR
  have hRp := isPcwC1Path_resc hR₀p z r⁻¹
  have hRinv : ∀ v, z + r • R v = R₀ v := fun v => by rw [hR]; simp only; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
  have hsplitN : ∀ v, hatH S m p N ω (R v) = S.H 0 (m + N : ℕ) (R₀ v) ω - F (R₀ v) := fun v => by
    rw [hatH, ← hrdef, ← hz, hRinv, hg.split N le_rfl]; ring
  have hlenR : weightedLength ξ (hatH S m p N ω) R ≤
      ENNReal.ofReal (6 * Real.sqrt d * an * Real.exp (3 * ξ * δ * m) * (2 : ℝ) ^ ((chi K ξ + δ) * m)) := by
    have h1 := weightedLength_resc_le (f := S.sharp ((m + N : ℕ) : ℝ≥0) ω) (g := hatH S m p N ω) hξ z hr (Q := R₀) (M := δ * m - F z) fun v hv => by
      have h2 := hg.osc z hz4 (R₀ v) (hR₀2 v hv) fun j => by rw [abs_sub_comm]; exact (hR₀z v hv j).trans (by linarith)
      have h3 := hsplitN v
      rw [hR] at h3
      rw [h3, S.sharp_apply]
      have h4 := (abs_le.1 h2).2
      simp only [NNReal.coe_natCast]
      linarith
    refine h1.trans ((mul_le_mul' le_rfl (weightedLength_subPath_le ξ _ Q hss)).trans ?_)
    rw [← restrict_Ioc_eq_restrict_Icc]
    set I := ∫⁻ t in Ioc s s', lenDensity ξ (S.sharp ((m + N : ℕ) : ℝ≥0) ω) Q t with hI
    have hΛ0 : (0 : ℝ) < (2 : ℝ) ^ ((chi K ξ + δ) * m) := Real.rpow_pos_of_pos two_pos _
    have hI' : I ≤ ENNReal.ofReal ((2 : ℝ) ^ ((chi K ξ + δ) * m) * (2 * (3 * an) * (Real.sqrt d * r * Real.exp (ξ * (F (Q s) + δ * m))))) := by
      have h2 : ENNReal.ofReal ((2 : ℝ) ^ ((chi K ξ + δ) * m)) * ENNReal.ofReal ((2 : ℝ) ^ (-((chi K ξ + δ) * m))) = 1 := by
        rw [← ENNReal.ofReal_mul hΛ0.le, ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one]
      calc I = ENNReal.ofReal ((2 : ℝ) ^ ((chi K ξ + δ) * m)) * (ENNReal.ofReal ((2 : ℝ) ^ (-((chi K ξ + δ) * m))) * I) := by rw [← mul_assoc, h2, one_mul]
        _ ≤ _ := by
          rw [ENNReal.ofReal_mul hΛ0.le, ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * (3 * an))]
          exact mul_le_mul' le_rfl hshort
    refine (mul_le_mul' le_rfl hI').trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : Real.exp (ξ * (δ * m - F z)) * Real.exp (ξ * (F (Q s) + δ * m)) ≤ Real.exp (3 * ξ * δ * m) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h4 := (abs_le.1 (hg.osc (Q s) (h24 _ (hQ2 hs01) _ (hself _)) z hz4 fun j => by rw [abs_sub_comm]; exact (hp' j).trans (by linarith))).2
      have h5 := mul_le_mul_of_nonneg_left h4 hξ.le
      change ξ * (F (Q s) - F z) ≤ _ at h5
      nlinarith
    calc _ = 6 * Real.sqrt d * an * (Real.exp (ξ * (δ * m - F z)) * Real.exp (ξ * (F (Q s) + δ * m))) * (2 : ℝ) ^ ((chi K ξ + δ) * m) * (r⁻¹ * r) := by ring
      _ = 6 * Real.sqrt d * an * (Real.exp (ξ * (δ * m - F z)) * Real.exp (ξ * (F (Q s) + δ * m))) * (2 : ℝ) ^ ((chi K ξ + δ) * m) := by
          rw [inv_mul_cancel₀ hr.ne', mul_one]
      _ ≤ _ := by gcongr
  -- the section
  set φ : Space d → ℝ := fun v => sgn σb * v i with hφ
  have hφR : ∀ v, φ (R v) = sgn σb * (R₀ v i - z i) / r := fun v => by
    simp only [hφ, hR, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; field_simp
  have hσz : |sgn σb * (Q s i - z i)| ≤ r / 16 := by rw [abs_mul, abs_sgn, one_mul, abs_sub_comm]; exact hp' i
  obtain ⟨x, hxm, hx⟩ := exists_section (φ := φ) (by fun_prop) (fun v v' c h => by
      rw [hφ]; simp only; rw [← mul_sub, abs_mul, abs_sgn, one_mul]; exact h i) hRp.continuousOn (ϱ := 1 / 16) (a := 1 / 8) (b := 7 / 8) (by norm_num) (by norm_num)
    (by
      change φ (R 0) ≤ _
      rw [hφR, hR₀p.source, div_le_iff₀ hr]; linarith [(abs_le.1 hσz).2])
    (by
      change _ ≤ φ (R 1)
      rw [hφR, hR₀p.target, le_div_iff₀ hr]
      have : sgn σb * (Q s' i - z i) = sgn σb * (Q s' i - Q s i) + sgn σb * (Q s i - z i) := by ring
      rw [this, hσb]; linarith [(abs_le.1 hσz).1])
  have hxR : ∀ τ ∈ Icc (1 / 8 : ℝ) (7 / 8), ∃ v ∈ Icc (0 : ℝ) 1, z + r • x τ = R₀ v ∧ x τ ∈ cbox (0 : Space d) (17 / 16) := fun τ hτ => by
    obtain ⟨v, hv, hvx⟩ := hx.mem τ hτ
    refine ⟨v, hv, by rw [← hvx]; exact hRinv v, fun j => ?_⟩
    rw [← hvx]
    simp only [PiLp.zero_apply, sub_zero, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    rw [abs_mul, abs_inv, abs_of_pos hr, inv_mul_le_iff₀ hr]
    linarith [hR₀z v hv j]
  have hx2 : ∀ τ ∈ Icc (1 / 8 : ℝ) (7 / 8), x τ ∈ cbox (0 : Space d) 2 := fun τ hτ j => by
    obtain ⟨-, -, -, h⟩ := hxR τ hτ
    exact (h j).trans (by norm_num)
  -- Step 4
  set sl : ℕ → ℝ → ℝ := fun l τ => hatH S m p l ω (x τ) - alphaPar K ξ * l * Real.log 2 with hsl
  have hlog2 : 0 < Real.log 2 ∧ Real.log 2 ≤ 1 := ⟨Real.log_pos one_lt_two, by have := Real.log_two_lt_d9; linarith⟩
  have hbar := lintegral_max_le hξ (one_le_levA (d := d) hξ hδ hη hΛ m) (c₀ := ε₁ * m + |alphaPar K ξ| * k₀) (by positivity) (N := N) (k₀ := k₀) (s := sl)
    (fun l _ => ((continuous_hatH S m p l ω).measurable.comp hxm).sub_const _)
    (fun l hl hlN τ hτ => by
      have h1 := (abs_le.1 (hg.small p hz52 l hl hlN _ (hx2 τ hτ))).2
      have h2 : -(alphaPar K ξ * l * Real.log 2) ≤ |alphaPar K ξ| * k₀ := by
        have h3 : (l : ℝ) ≤ k₀ := by exact_mod_cast hl.le
        have h4 : (l : ℝ) * Real.log 2 ≤ k₀ := (mul_le_of_le_one_right l.cast_nonneg hlog2.2).trans h3
        calc _ = -alphaPar K ξ * (l * Real.log 2) := by ring
          _ ≤ |alphaPar K ξ| * (l * Real.log 2) := mul_le_mul_of_nonneg_right (neg_le_abs _) (mul_nonneg l.cast_nonneg hlog2.1.le)
          _ ≤ _ := mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
      simp only [hsl]; linarith)
    (fun k hk hkN => level_bar hd hξ hq S hη' hΛ hkN hdef ((hg.level p hz52 φ R _ _ x hRp hx hx2 k hk hkN).trans (mul_le_mul' le_rfl hlenR)))
  -- Step 5
  refine mark_le_of_section w hκ (S.levels ω) (m + N) hu (x := x) hδm (B := ε₁ * m + |alphaPar K ξ| * k₀ + (Real.log (levA d ξ δ η Λ m) + 4) / ξ) ?_ (fun τ hτ => ?_) hbar
  · have := Real.log_nonneg (one_le_levA (d := d) hξ hδ hη hΛ m)
    positivity
  obtain ⟨v, hv, hvx, hx17⟩ := hxR τ hτ
  rw [hwc, ← hrdef]
  refine ⟨by rw [hvx]; exact ⟨_, ⟨(hR₀m v hv).1.trans' hs01.1, (hR₀m v hv).2.trans hs'01.2⟩, rfl⟩, hx17, hx.eq τ hτ, ?_⟩
  have hu' : ∀ j, |u j| ≤ r / 16 := fun j => by simpa using hu j
  have hzu : z + u ∈ cbox (0 : Space d) 4 := h24 _ (hQ2 hs01) _ fun j => by
    have h1 := abs_le.1 (hp' j); have h2 := abs_le.1 (hu' j)
    simp only [PiLp.add_apply]
    exact abs_le.2 ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
  have hosc := (abs_le.1 (hg.osc (R₀ v) (hR₀2 v hv) (z + u) hzu fun j => by
    have h1 := abs_le.1 (hR₀z v hv j); have h2 := abs_le.1 (hu' j)
    simp only [PiLp.add_apply]
    exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩)).2
  refine Finset.sup'_le _ _ fun l hl => ?_
  have hlN : l ≤ N := by have := Finset.mem_range.1 hl; omega
  have hle := Finset.le_sup' (fun l => max 0 (sl l τ)) (Finset.mem_range.2 (Nat.lt_succ_of_le hlN))
  have hterm : shiftLevels u (S.levels ω) (m + l) (z + r • x τ - u) - shiftLevels u (S.levels ω) m w.center - alphaPar K ξ * l * Real.log 2 ≤ sl l τ + δ * m := by
    have h1 := hg.split l hlN (z + r • x τ)
    simp only [shiftLevels, Setup.levels, sub_add_cancel, hwc, hsl, hatH]
    rw [← hrdef, ← hz, h1, hvx]
    linarith
  refine max_le ((le_max_left 0 (sl l τ)).trans hle |>.trans (by linarith)) (hterm.trans ?_)
  have := (le_max_right 0 (sl l τ)).trans hle
  linarith

end NonposCharge.Proofs.S07Low
