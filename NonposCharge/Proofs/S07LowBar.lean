import NonposCharge.Checks.S07
import NonposCharge.Proofs.S06InsArm

/-!
# Proposition 7.6 (`prop:lowevent`): the barrier on a section

The mean of the maximum over the levels, from bounds of exponential integrals, and the bound of `U^𝗐` of a translated graph by the mean over a rescaled section.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.S07Low

variable {d : ℕ}

/-- `Σ_{k ≥ k₀} 2^{-k/2} ≤ 4`. -/
theorem sum_half_le (k₀ N : ℕ) : ∑ k ∈ Finset.Icc k₀ N, (2 : ℝ) ^ (-((k : ℝ) / 2)) ≤ 4 := by
  set q : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ)) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos two_pos _
  have hq2 : q ^ 2 = 1 / 2 := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
    norm_num
  have hq1 : q ≤ 3 / 4 := by nlinarith
  have h1 : ∀ k : ℕ, (2 : ℝ) ^ (-((k : ℝ) / 2)) = q ^ k := fun k => by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
    congr 1; ring
  simp_rw [h1]
  have hs := summable_geometric_of_lt_one hq0.le (by linarith : q < 1)
  refine (hs.sum_le_tsum _ fun k _ => (pow_pos hq0 k).le).trans ?_
  rw [tsum_geometric_of_lt_one hq0.le (by linarith), inv_le_comm₀ (by linarith) (by norm_num)]
  linarith

/-- The maximum of `[s_k]_+` over the levels, bounded pointwise. -/
theorem max_le_sum {ξ : ℝ} (hξ : 0 < ξ) {A c₀ : ℝ} (hA : 1 ≤ A) (hc : 0 ≤ c₀) {N k₀ : ℕ} {s : ℕ → ℝ} (hs : ∀ l < k₀, l ≤ N → s l ≤ c₀) :
    (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun l => max 0 (s l)) ≤
      c₀ + Real.log A / ξ + ∑ k ∈ Finset.Icc k₀ N, (A * ξ)⁻¹ * Real.exp (ξ * s k) := by
  have hl := Real.log_nonneg hA
  have hA0 : 0 < A := by linarith
  have hnn : ∀ k ∈ Finset.Icc k₀ N, 0 ≤ (A * ξ)⁻¹ * Real.exp (ξ * s k) := fun k _ => by positivity
  have hS := Finset.sum_nonneg hnn
  have hl' : 0 ≤ Real.log A / ξ := by positivity
  refine Finset.sup'_le _ _ fun l hlN => max_le (by linarith) ?_
  have hlN' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hlN)
  rcases lt_or_ge l k₀ with h | h
  · linarith [hs l h hlN']
  · have h1 := Finset.single_le_sum hnn (Finset.mem_Icc.2 ⟨h, hlN'⟩)
    have h2 : ξ * s l - Real.log A ≤ A⁻¹ * Real.exp (ξ * s l) := by
      have h3 := Real.add_one_le_exp (ξ * s l - Real.log A)
      rw [Real.exp_sub, Real.exp_log hA0, div_eq_inv_mul] at h3
      linarith
    have h4 : s l ≤ Real.log A / ξ + (A * ξ)⁻¹ * Real.exp (ξ * s l) := by
      have h5 : (A * ξ)⁻¹ * Real.exp (ξ * s l) = A⁻¹ * Real.exp (ξ * s l) / ξ := by rw [mul_inv]; field_simp
      rw [h5, ← add_div, le_div_iff₀ hξ]
      linarith
    linarith

/-- The mean of the maximum over the levels along a section. -/
theorem lintegral_max_le {ξ : ℝ} (hξ : 0 < ξ) {A c₀ : ℝ} (hA : 1 ≤ A) (hc : 0 ≤ c₀) {N k₀ : ℕ} {s : ℕ → ℝ → ℝ}
    (hm : ∀ l ≤ N, Measurable (s l)) (hs : ∀ l < k₀, l ≤ N → ∀ τ ∈ Icc (1 / 8 : ℝ) (7 / 8), s l τ ≤ c₀)
    (hk : ∀ k, k₀ ≤ k → k ≤ N → ∫⁻ τ in Icc (1 / 8 : ℝ) (7 / 8), ENNReal.ofReal (Real.exp (ξ * s k τ)) ≤ ENNReal.ofReal (A * (2 : ℝ) ^ (-((k : ℝ) / 2)))) :
    ∫⁻ τ in Icc (1 / 8 : ℝ) (7 / 8), ENNReal.ofReal ((Finset.range (N + 1)).sup' Finset.nonempty_range_add_one fun l => max 0 (s l τ)) ≤
      ENNReal.ofReal (c₀ + (Real.log A + 4) / ξ) := by
  have hl := Real.log_nonneg hA
  have hA0 : 0 < A := by linarith
  have hl' : 0 ≤ Real.log A / ξ := by positivity
  have hi : 0 ≤ (A * ξ)⁻¹ := by positivity
  calc _ ≤ ∫⁻ τ in Icc (1 / 8 : ℝ) (7 / 8), (ENNReal.ofReal (c₀ + Real.log A / ξ) +
          ∑ k ∈ Finset.Icc k₀ N, ENNReal.ofReal ((A * ξ)⁻¹) * ENNReal.ofReal (Real.exp (ξ * s k τ))) := by
        refine setLIntegral_mono' measurableSet_Icc fun τ hτ => ?_
        refine (ENNReal.ofReal_le_ofReal (max_le_sum hξ hA hc fun l h1 h2 => hs l h1 h2 τ hτ)).trans ?_
        rw [ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun k _ => by positivity), ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity]
        gcongr with k _
        rw [ENNReal.ofReal_mul hi]
    _ = (∫⁻ _ in Icc (1 / 8 : ℝ) (7 / 8), ENNReal.ofReal (c₀ + Real.log A / ξ)) +
          ∑ k ∈ Finset.Icc k₀ N, ENNReal.ofReal ((A * ξ)⁻¹) * ∫⁻ τ in Icc (1 / 8 : ℝ) (7 / 8), ENNReal.ofReal (Real.exp (ξ * s k τ)) := by
        rw [lintegral_add_left measurable_const, lintegral_finsetSum]
        · congr 1
          exact Finset.sum_congr rfl fun k _ => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        · intro k hk
          have := hm k (Finset.mem_Icc.1 hk).2
          fun_prop
    _ ≤ ENNReal.ofReal (c₀ + Real.log A / ξ) + ∑ k ∈ Finset.Icc k₀ N, ENNReal.ofReal ((A * ξ)⁻¹) * ENNReal.ofReal (A * (2 : ℝ) ^ (-((k : ℝ) / 2))) := by
        refine add_le_add ?_ (Finset.sum_le_sum fun k h => mul_le_mul' le_rfl (hk k (Finset.mem_Icc.1 h).1 (Finset.mem_Icc.1 h).2))
        rw [setLIntegral_const, Real.volume_Icc]
        exact mul_le_of_le_one_right' (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num))
    _ = ENNReal.ofReal (c₀ + Real.log A / ξ + ∑ k ∈ Finset.Icc k₀ N, ξ⁻¹ * (2 : ℝ) ^ (-((k : ℝ) / 2))) := by
        rw [ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun k _ => by positivity), ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← ENNReal.ofReal_mul hi]
        congr 1
        field_simp
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Finset.mul_sum, add_div, ← add_assoc]
        have := mul_le_mul_of_nonneg_left (sum_half_le k₀ N) (inv_pos.2 hξ).le
        rw [show 4 / ξ = ξ⁻¹ * 4 by ring]
        linarith

/-- The sign of the side on which `I` lies. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

theorem sgn_sq (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp [sgn]

theorem abs_sgn (b : Bool) : |sgn b| = 1 := by cases b <;> simp [sgn]

/-- Step 5: `U^𝗐(G-u)(τ_uW)` from the barrier along a section `x` of a rescaled arm. -/
theorem mark_le_of_section {m : ℕ} (w : Target d m) {α κ : ℝ} (hκ : 0 ≤ κ) (f : ℕ → Space d → ℝ) (n : ℕ) {G : Set (Space d)} {u : Space d}
    (hu : u ∈ cbox (0 : Space d) ((2 : ℝ) ^ (-(m : ℝ)) / 16)) {x : ℝ → Space d} {Y : ℝ → ℝ} {e B : ℝ} (he : 0 ≤ e) (hB : 0 ≤ B)
    (hx : ∀ τ ∈ Icc (1 / 8 : ℝ) (7 / 8), w.center + (2 : ℝ) ^ (-(m : ℝ)) • x τ ∈ G ∧ x τ ∈ cbox (0 : Space d) (17 / 16) ∧ sgn w.right * x τ w.dir = τ ∧
      w.barrier α (shiftLevels u f) n (w.center + (2 : ℝ) ^ (-(m : ℝ)) • x τ - u) ≤ Y τ + e)
    (hY : ∫⁻ τ in Icc (1 / 8 : ℝ) (7 / 8), ENNReal.ofReal (Y τ) ≤ ENNReal.ofReal B) :
    w.mark α κ (shiftLevels u f) n ((fun x => x - u) '' G) ≤ 2 * B + e := by
  have hr : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℝ)) := Real.rpow_pos_of_pos two_pos _
  have hIlen := w.hi_sub_lo
  have hlohi := w.lo_lt_hi
  have hσ := sgn_sq w.right
  have hσa := abs_sgn w.right
  have hlo : ∀ τ ∈ Icc w.lo w.hi, (1 / 4 : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) ≤ sgn w.right * (τ - w.center w.dir) ∧
      sgn w.right * (τ - w.center w.dir) ≤ 3 / 4 * (2 : ℝ) ^ (-(m : ℝ)) := fun τ hτ => by
    have h1 := hτ.1
    have h2 := hτ.2
    unfold Target.lo at h1
    unfold Target.hi at h2
    unfold sgn
    cases hb : w.right <;> simp only [hb, ite_true, Bool.false_eq_true, ite_false] at h1 h2 ⊢ <;> constructor <;> linarith
  set r : ℝ := (2 : ℝ) ^ (-(m : ℝ)) with hrdef
  set σ := sgn w.right with hσdef
  set ψ : ℝ → ℝ := fun τ => σ * (τ + u w.dir - w.center w.dir) / r with hψ
  have hui : |u w.dir| ≤ r / 16 := by simpa using hu w.dir
  have hσu : |σ * u w.dir| ≤ r / 16 := by rw [abs_mul, hσa, one_mul]; exact hui
  have hψJ : MapsTo ψ (Icc w.lo w.hi) (Icc (1 / 8) (7 / 8)) := fun τ hτ => by
    have h1 := hlo τ hτ
    have h2 := abs_le.1 hσu
    have h3 : σ * (τ + u w.dir - w.center w.dir) = σ * (τ - w.center w.dir) + σ * u w.dir := by ring
    refine ⟨?_, ?_⟩
    · rw [hψ]; simp only; rw [h3, le_div_iff₀ hr]; linarith [h1.1, h2.1]
    · rw [hψ]; simp only; rw [h3, div_le_iff₀ hr]; linarith [h1.2, h2.2]
  have hpt : ∀ τ ∈ Icc w.lo w.hi, ENNReal.ofReal (sInf (insert κ (w.barrier α (shiftLevels u f) n '' {y | y ∈ (fun x => x - u) '' G ∩ w.win ∧ y w.dir = τ}))) ≤
      ENNReal.ofReal (Y (ψ τ)) + ENNReal.ofReal e := fun τ hτ => by
    obtain ⟨h1, h2, h3, h4⟩ := hx (ψ τ) (hψJ hτ)
    refine (ENNReal.ofReal_le_ofReal (le_trans (csInf_le ⟨0, ?_⟩ (mem_insert_of_mem _ (mem_image_of_mem _ ?_))) h4)).trans ENNReal.ofReal_add_le
    · rintro _ (rfl | ⟨y, -, rfl⟩)
      · exact hκ
      · exact w.barrier_nonneg _ _ _ _
    · refine ⟨⟨⟨_, h1, rfl⟩, fun i => ?_⟩, ?_⟩
      · have h5 := abs_le.1 (h2 i)
        have h6 := abs_le.1 (hu i)
        simp only [PiLp.zero_apply, sub_zero] at h5 h6
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [abs_lt]
        constructor <;> nlinarith [h5.1, h5.2, h6.1, h6.2]
      · simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have h5 : x (ψ τ) w.dir = σ * ψ τ := by
          linear_combination (-(x (ψ τ) w.dir)) * hσ + σ * h3
        rw [h5, hψ]
        simp only
        rw [show σ * (σ * (τ + u w.dir - w.center w.dir) / r) = (σ * σ) * (τ + u w.dir - w.center w.dir) / r by ring, hσ]
        field_simp
        ring
  have hchange : ∫⁻ τ in Icc w.lo w.hi, ENNReal.ofReal (Y (ψ τ)) ≤ ENNReal.ofReal r * ENNReal.ofReal B := by
    have hd : ∀ τ ∈ Icc w.lo w.hi, HasDerivWithinAt ψ (σ / r) (Icc w.lo w.hi) τ := fun τ _ => by
      have := ((((hasDerivAt_id τ).add_const (u w.dir)).sub_const (w.center w.dir)).const_mul σ).div_const r
      simpa using this.hasDerivWithinAt
    have hσ0 : σ ≠ 0 := fun h => by rw [h] at hσ; simp at hσ
    have hinj : InjOn ψ (Icc w.lo w.hi) := fun a _ b _ h => by
      have h1 : σ * (a + u w.dir - w.center w.dir) = σ * (b + u w.dir - w.center w.dir) := by
        have := (div_left_inj' hr.ne').1 h; exact this
      have := mul_left_cancel₀ hσ0 h1
      linarith
    have h1 := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Icc hd hinj fun τ => ENNReal.ofReal (Y τ)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h1
    have h2 : ENNReal.ofReal r * ENNReal.ofReal |σ / r| = 1 := by
      rw [← ENNReal.ofReal_mul hr.le, abs_div, hσa, abs_of_pos hr, mul_one_div_cancel hr.ne', ENNReal.ofReal_one]
    calc _ = ENNReal.ofReal r * (ENNReal.ofReal |σ / r| * ∫⁻ τ in Icc w.lo w.hi, ENNReal.ofReal (Y (ψ τ))) := by rw [← mul_assoc, h2, one_mul]
      _ = ENNReal.ofReal r * ∫⁻ τ in ψ '' Icc w.lo w.hi, ENNReal.ofReal (Y τ) := by rw [← h1]
      _ ≤ _ := by gcongr; exact (lintegral_mono_set hψJ.image_subset).trans hY
  rw [Target.mark, div_le_iff₀ (by linarith)]
  refine ENNReal.toReal_le_of_le_ofReal (by rw [hIlen]; positivity) ?_
  calc _ ≤ ∫⁻ τ in Icc w.lo w.hi, (ENNReal.ofReal (Y (ψ τ)) + ENNReal.ofReal e) := setLIntegral_mono' measurableSet_Icc hpt
    _ = (∫⁻ τ in Icc w.lo w.hi, ENNReal.ofReal (Y (ψ τ))) + ENNReal.ofReal e * ENNReal.ofReal (w.hi - w.lo) := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Icc]
    _ ≤ ENNReal.ofReal r * ENNReal.ofReal B + ENNReal.ofReal e * ENNReal.ofReal (w.hi - w.lo) := by gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_mul he, ← ENNReal.ofReal_add (by positivity) (by rw [hIlen]; positivity), hIlen]
        congr 1; ring

end NonposCharge.Proofs.S07Low
