import ConformalDimension.Marks.Mark
import ConformalDimension.Field.ProjP

/-!
# Lemma B6.1: the smooth radial component (4.3) and its bound by `Ξ` (packet PB7)

For a path `w` of linear growth and `‖x‖ ≥ 2` (outside the kernel range, `k(e^{-r}x) = 0` for `r ≤ 0`):
* (a) `R_s(x) := P(w)(e^s x) − w(s) = P(w(s+·) − w(s))(x) = ∫_0^∞ ∂_r[k(e^{-r}x)] (w(s+r) − w(s)) dr`
  (PB5's (3.3): `projP_exp_smul_sub`, `projP_sub_eq_integral_Ioi`);
* (b) `|R_s(x)| ≤ C_k ‖x‖² ∫_0^∞ e^{−2r} |w(s+r) − w(s)| dr ≤ C_k ‖x‖² (1 − e^{−1})⁻¹ Ξ_s`, where
  `Ξ_s = Σ_{l ≥ 0} e^{−l} osc_{[s+l, s+l+1]} w` (`markXi`, an `ℝ≥0∞`-valued series; it is PB8's `radialXi`/`xiE`
  with `winOsc` in place of `oscR`, equal for `α ≤ β`);
* (c) shift: `R_{s+v}(x) = R_s(e^v x) − (w(s+v) − w(s))`.
On the mark region `‖x‖ ≤ 3ρe⁴` this gives `|R_s(x)| ≤ C_R Ξ_s` with `C_R = markRadialConst` (`abs_radial_le_markXi`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal

namespace ConformalDimension.Marks

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open ConformalDimension.Field (projP kdot kk LinGrowth)

variable {d : ℕ}

/-! ### Window oscillations and `Ξ` -/

/-- `osc_{[α, β]} w = sup_{s, s' ∈ [α, β]} |w s − w s'|`. -/
def winOsc (w : C(ℝ, ℝ)) (α β : ℝ) : ℝ :=
  sSup ((fun p : ℝ × ℝ => |w p.1 - w p.2|) '' (Icc α β ×ˢ Icc α β))

theorem bddAbove_winOsc (w : C(ℝ, ℝ)) (α β : ℝ) :
    BddAbove ((fun p : ℝ × ℝ => |w p.1 - w p.2|) '' (Icc α β ×ˢ Icc α β)) :=
  (isCompact_Icc.prod isCompact_Icc).bddAbove_image
    ((continuous_abs.comp ((w.continuous.comp continuous_fst).sub (w.continuous.comp continuous_snd))).continuousOn)

theorem abs_sub_le_winOsc (w : C(ℝ, ℝ)) {α β s s' : ℝ} (hs : s ∈ Icc α β) (hs' : s' ∈ Icc α β) :
    |w s - w s'| ≤ winOsc w α β :=
  le_csSup (bddAbove_winOsc w α β) ⟨(s, s'), ⟨hs, hs'⟩, rfl⟩

theorem winOsc_nonneg (w : C(ℝ, ℝ)) (α β : ℝ) : 0 ≤ winOsc w α β := by
  rcases (Icc α β).eq_empty_or_nonempty with h | ⟨s, hs⟩
  · rw [winOsc, h, empty_prod, image_empty, Real.sSup_empty]
  · exact (abs_nonneg _).trans (abs_sub_le_winOsc w hs hs)

/-- `Ξ_s = Σ_{l ≥ 0} e^{−l} osc_{[s+l, s+l+1]} w` (in `[0, ∞]`). -/
def markXi (w : C(ℝ, ℝ)) (s : ℝ) : ℝ≥0∞ :=
  ∑' l : ℕ, ENNReal.ofReal (Real.exp (-(l : ℝ)) * winOsc w (s + l) (s + l + 1))

/-- Telescoping over unit windows. -/
theorem abs_sub_le_sum_winOsc (w : C(ℝ, ℝ)) (s : ℝ) (l : ℕ) :
    ∀ r ∈ Icc (0 : ℝ) (l + 1), |w (s + r) - w s| ≤ ∑ m ∈ Finset.range (l + 1), winOsc w (s + m) (s + m + 1) := by
  induction l with
  | zero =>
    intro r hr
    simp only [Finset.range_one, Finset.sum_singleton, CharP.cast_eq_zero, add_zero, zero_add] at hr ⊢
    exact abs_sub_le_winOsc w ⟨by linarith [hr.1], by linarith [hr.2]⟩ ⟨le_rfl, by linarith⟩
  | succ l ih =>
    intro r hr
    rw [Finset.sum_range_succ]
    by_cases hrl : r ≤ l + 1
    · exact (ih r ⟨hr.1, hrl⟩).trans (le_add_of_nonneg_right (winOsc_nonneg _ _ _))
    · push Not at hrl
      have h1 := ih (l + 1) ⟨by positivity, le_rfl⟩
      have h2 : |w (s + r) - w (s + (l + 1))| ≤ winOsc w (s + ↑(l + 1)) (s + ↑(l + 1) + 1) := by
        push_cast
        refine abs_sub_le_winOsc w ⟨by linarith, ?_⟩ ⟨le_rfl, by linarith⟩
        have := hr.2; push_cast at this; linarith
      calc |w (s + r) - w s| ≤ |w (s + r) - w (s + (l + 1))| + |w (s + (l + 1)) - w s| := abs_sub_le _ _ _
        _ ≤ _ := by linarith

/-- `∫_0^∞ e^{−2r} |w(s+r) − w(s)| dr ≤ (1 − e^{−1})⁻¹ Ξ_s` (in `[0, ∞]`). -/
theorem lintegral_exp_mul_abs_sub_le (w : C(ℝ, ℝ)) (s : ℝ) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-2 * r) * |w (s + r) - w s|) ≤
      ENNReal.ofReal (1 - Real.exp (-1))⁻¹ * markXi w s := by
  set o : ℕ → ℝ := fun m => winOsc w (s + m) (s + m + 1) with ho
  have ho0 : ∀ m, 0 ≤ o m := fun m => winOsc_nonneg _ _ _
  -- split into unit intervals
  have hcover : Ioi (0 : ℝ) ⊆ ⋃ l : ℕ, Ico (l : ℝ) (l + 1) := by
    intro r hr
    refine mem_iUnion.2 ⟨⌊r⌋₊, ?_, ?_⟩
    · exact Nat.floor_le (le_of_lt hr)
    · exact Nat.lt_floor_add_one r
  have hpiece : ∀ l : ℕ, ∫⁻ r in Ico (l : ℝ) (l + 1), ENNReal.ofReal (Real.exp (-2 * r) * |w (s + r) - w s|) ≤
      ENNReal.ofReal (Real.exp (-2 * l) * ∑ m ∈ Finset.range (l + 1), o m) := by
    intro l
    calc ∫⁻ r in Ico (l : ℝ) (l + 1), ENNReal.ofReal (Real.exp (-2 * r) * |w (s + r) - w s|)
        ≤ ∫⁻ _ in Ico (l : ℝ) (l + 1), ENNReal.ofReal (Real.exp (-2 * l) * ∑ m ∈ Finset.range (l + 1), o m) := by
          refine setLIntegral_mono measurable_const fun r hr => ENNReal.ofReal_le_ofReal ?_
          have hr0 : (0 : ℝ) ≤ r := le_trans (Nat.cast_nonneg l) hr.1
          refine mul_le_mul (Real.exp_le_exp.2 (by linarith [hr.1])) (abs_sub_le_sum_winOsc w s l r ⟨hr0, hr.2.le⟩)
            (abs_nonneg _) (Real.exp_pos _).le
      _ = ENNReal.ofReal (Real.exp (-2 * l) * ∑ m ∈ Finset.range (l + 1), o m) := by
          rw [setLIntegral_const, Real.volume_Ico, show (l : ℝ) + 1 - l = 1 by ring, ENNReal.ofReal_one, mul_one]
  calc ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-2 * r) * |w (s + r) - w s|)
      ≤ ∫⁻ r in ⋃ l : ℕ, Ico (l : ℝ) (l + 1), ENNReal.ofReal (Real.exp (-2 * r) * |w (s + r) - w s|) :=
        lintegral_mono_set hcover
    _ ≤ ∑' l : ℕ, ∫⁻ r in Ico (l : ℝ) (l + 1), ENNReal.ofReal (Real.exp (-2 * r) * |w (s + r) - w s|) :=
        lintegral_iUnion_le _ _
    _ ≤ ∑' l : ℕ, ENNReal.ofReal (Real.exp (-2 * l) * ∑ m ∈ Finset.range (l + 1), o m) :=
        ENNReal.tsum_le_tsum hpiece
    _ = ∑' l : ℕ, ∑' m : ℕ, (if m ≤ l then ENNReal.ofReal (Real.exp (-2 * l) * o m) else 0) := by
        refine tsum_congr fun l => ?_
        rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun m _ => mul_nonneg (Real.exp_pos _).le (ho0 m))]
        rw [tsum_eq_sum (s := Finset.range (l + 1)) (fun m hm => by
          rw [Finset.mem_range, not_lt] at hm; rw [ite_eq_right (by omega)])]
        exact Finset.sum_congr rfl fun m hm => by rw [ite_eq_left (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))]
    _ = ∑' m : ℕ, ∑' l : ℕ, (if m ≤ l then ENNReal.ofReal (Real.exp (-2 * l) * o m) else 0) := ENNReal.tsum_comm
    _ ≤ ∑' m : ℕ, ENNReal.ofReal (1 - Real.exp (-1))⁻¹ * ENNReal.ofReal (Real.exp (-(m : ℝ)) * o m) := by
        refine ENNReal.tsum_le_tsum fun m => ?_
        have hgeo : ∑' l : ℕ, ENNReal.ofReal (Real.exp (-1)) ^ l = ENNReal.ofReal (1 - Real.exp (-1))⁻¹ := by
          have h1 : Real.exp (-1) < 1 := by rw [Real.exp_lt_one_iff]; norm_num
          rw [ENNReal.tsum_geometric, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_pos _).le,
            ENNReal.ofReal_inv_of_pos (by linarith)]
        calc ∑' l : ℕ, (if m ≤ l then ENNReal.ofReal (Real.exp (-2 * l) * o m) else 0)
            ≤ ∑' l : ℕ, ENNReal.ofReal (Real.exp (-(m : ℝ)) * o m) * ENNReal.ofReal (Real.exp (-1)) ^ l := by
              refine ENNReal.tsum_le_tsum fun l => ?_
              split_ifs with hml
              · rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul, ← ENNReal.ofReal_mul
                  (mul_nonneg (Real.exp_pos _).le (ho0 m))]
                refine ENNReal.ofReal_le_ofReal ?_
                rw [mul_right_comm, ← Real.exp_add]
                refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (ho0 m)
                have : (m : ℝ) ≤ l := by exact_mod_cast hml
                linarith
              · exact zero_le
          _ = ENNReal.ofReal (Real.exp (-(m : ℝ)) * o m) * ENNReal.ofReal (1 - Real.exp (-1))⁻¹ := by
              rw [ENNReal.tsum_mul_left, hgeo]
          _ = _ := mul_comm _ _
    _ = ENNReal.ofReal (1 - Real.exp (-1))⁻¹ * markXi w s := by rw [markXi, ENNReal.tsum_mul_left]

/-! ### The smooth radial component -/

/-- The constant `C_k` of `|∂_t k(e^{-t} x)| ≤ C_k (e^{-t}‖x‖)²`. -/
def kdotC (d : ℕ) : ℝ := (Field.exists_abs_kdot_le (d := d)).choose

theorem kdotC_nonneg : 0 ≤ kdotC d := (Field.exists_abs_kdot_le (d := d)).choose_spec.1

theorem abs_kdot_le (x : Rd d) (t : ℝ) : |kdot x t| ≤ kdotC d * (Real.exp (-t) * ‖x‖) ^ 2 :=
  ((Field.exists_abs_kdot_le (d := d)).choose_spec.2 x t).1

theorem kk_exp_neg_smul_eq_zero {x : Rd d} (hx : 2 ≤ ‖x‖) : ∀ r ≤ 0, kk d (Real.exp (-r) • x) = 0 := by
  intro r hr
  refine Field.kk_eq_zero ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have : 1 ≤ Real.exp (-r) := Real.one_le_exp (by linarith)
  nlinarith [norm_nonneg x]

/-- **B6.1(a).** For `‖x‖ ≥ 2`: `R_s(x) = P(w(s+·) − w(s))(x) = ∫_0^∞ ∂_r[k(e^{-r}x)] (w(s+r) − w(s)) dr`. -/
theorem radial_eq_integral {w : C(ℝ, ℝ)} (hw : LinGrowth w) (s : ℝ) {x : Rd d} (hx : 2 ≤ ‖x‖) :
    projP (fun t => w (s + t) - w s) x = ∫ r in Ioi 0, kdot x r * (w (s + r) - w s) := by
  have h := Field.projP_sub_eq_integral_Ioi (hw.comp_add s)
    ((w.continuous.comp (continuous_const.add continuous_id)).measurable.sub measurable_const)
    (kk_exp_neg_smul_eq_zero hx)
  simp only [add_zero, sub_self, sub_zero] at h
  exact h

/-- **(3.3)** for the environment path: `P(w)(e^s x) − w(s) = R_s(x)` (`x ≠ 0`). -/
theorem radial_eq_shift {w : C(ℝ, ℝ)} (hw : LinGrowth w) (s : ℝ) {x : Rd d} (hx : x ≠ 0) :
    projP w (Real.exp s • x) - w s = projP (fun t => w (s + t) - w s) x :=
  Field.projP_exp_smul_sub hw w.continuous.measurable hx s

/-- **B6.1(c).** `R_{s+v}(x) = R_s(e^v x) − (w(s+v) − w(s))` (`x ≠ 0`). -/
theorem radial_shift_add {w : C(ℝ, ℝ)} (hw : LinGrowth w) (s v : ℝ) {x : Rd d} (hx : x ≠ 0) :
    projP (fun t => w (s + v + t) - w (s + v)) x =
      projP (fun t => w (s + t) - w s) (Real.exp v • x) - (w (s + v) - w s) := by
  have h := Field.projP_exp_smul_sub (hw.comp_add s)
    ((w.continuous.comp (continuous_const.add continuous_id)).measurable.sub measurable_const) hx v
  rw [h]
  congr 1
  funext t
  simp only [add_assoc]
  ring

/-- **B6.1(b), first inequality.** `|R_s(x)| ≤ C_k ‖x‖² ∫_0^∞ e^{−2r} |w(s+r) − w(s)| dr` for `‖x‖ ≥ 2`. -/
theorem ofReal_abs_radial_le {w : C(ℝ, ℝ)} (hw : LinGrowth w) (s : ℝ) {x : Rd d} (hx : 2 ≤ ‖x‖) :
    ENNReal.ofReal |projP (fun t => w (s + t) - w s) x| ≤
      ENNReal.ofReal (kdotC d * ‖x‖ ^ 2) *
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-2 * r) * |w (s + r) - w s|) := by
  rw [radial_eq_integral hw s hx, ← lintegral_const_mul _ (by fun_prop)]
  refine (ENNReal.ofReal_le_ofReal (abs_integral_le_integral_abs (μ := volume.restrict (Ioi (0 : ℝ))))).trans ?_
  have hm : AEStronglyMeasurable (fun r => |kdot x r * (w (s + r) - w s)|) (volume.restrict (Ioi (0 : ℝ))) :=
    ((((Field.continuous_kdot (d := d)).comp (continuous_const.prodMk continuous_id)).mul
      ((w.continuous.comp (continuous_const.add continuous_id)).sub continuous_const)).abs).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => abs_nonneg _) hm]
  refine ENNReal.ofReal_toReal_le.trans ?_
  refine lintegral_mono fun r => ?_
  rw [← ENNReal.ofReal_mul (by have := kdotC_nonneg (d := d); positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [abs_mul]
  calc |kdot x r| * |w (s + r) - w s| ≤ kdotC d * (Real.exp (-r) * ‖x‖) ^ 2 * |w (s + r) - w s| :=
        mul_le_mul_of_nonneg_right (abs_kdot_le x r) (abs_nonneg _)
    _ = kdotC d * ‖x‖ ^ 2 * (Real.exp (-2 * r) * |w (s + r) - w s|) := by
        rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf

/-- **B6.1(b).** `|R_s(x)| ≤ C_k ‖x‖² (1 − e^{−1})⁻¹ Ξ_s` for `‖x‖ ≥ 2`. -/
theorem ofReal_abs_radial_le_markXi {w : C(ℝ, ℝ)} (hw : LinGrowth w) (s : ℝ) {x : Rd d} (hx : 2 ≤ ‖x‖) :
    ENNReal.ofReal |projP (fun t => w (s + t) - w s) x| ≤
      ENNReal.ofReal (kdotC d * ‖x‖ ^ 2 * (1 - Real.exp (-1))⁻¹) * markXi w s := by
  have h1 : Real.exp (-1) < 1 := by rw [Real.exp_lt_one_iff]; norm_num
  refine (ofReal_abs_radial_le hw s hx).trans ?_
  have hk : 0 ≤ kdotC d * ‖x‖ ^ 2 := by have := kdotC_nonneg (d := d); positivity
  rw [ENNReal.ofReal_mul (p := kdotC d * ‖x‖ ^ 2) hk, mul_assoc]
  exact mul_le_mul_right (lintegral_exp_mul_abs_sub_le w s) _

end ConformalDimension.Marks
