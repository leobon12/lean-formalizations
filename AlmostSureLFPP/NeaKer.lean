import AlmostSureLFPP.NeaDec

/-!
# J12(b), part 5: the two families

`dbl ϱ k = w_k ∗ w_k` with the truncated Gaussian `w_k = trn ϱ k`; its transform is a square. `low ϱ k = ϱ_{2^{-k}} ∗ dbl ϱ k` and `hig ϱ f k = (1-1/(k+1)) dbl ϱ k + f/(k+1)`. Both differ from the heat kernel `gam` by at most `M E4/(k+1)` (`exists_low`, `exists_hig`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric

namespace AlmostSureLFPP.Nea

/-- `1/(k+1)` -/
def rk (k : ℕ) : ℝ := ((k : ℝ) + 1)⁻¹
theorem rk_pos (k : ℕ) : 0 < rk k := by unfold rk; positivity
theorem rk_le (k : ℕ) : rk k ≤ 1 := inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])

/-! ### `w ∗ w` -/

def dbl (ϱ : Mollifier 2) (k : ℕ) : Mollifier 2 := cnv (trn ϱ k) (trn ϱ k)

theorem ct_dbl (ϱ : Mollifier 2) (k : ℕ) (t : Space 2) : 0 ≤ ct (dbl ϱ k).1 t := by rw [dbl, ct_cnv]; exact mul_self_nonneg _

theorem exists_dbl (ϱ : Mollifier 2) : ∃ M : ℝ, 0 < M ∧ ∀ (k : ℕ) (x : Space 2), |(dbl ϱ k).1 x - gam x| ≤ M * rk k * E4 x := by
  obtain ⟨M, hM, h⟩ := exists_trn ϱ
  have hG := G₀_pos
  have hK := K₀_nonneg
  refine ⟨M * (M + G₀) * K₀ + G₀ * M * K₀ + 1, by positivity, fun k x => ?_⟩
  have hr := rk_pos k
  have hd : Dec (fun x => (trn ϱ k).1 x - gau x) (M * rk k) := h k
  have hd0 : 0 ≤ M * rk k := by positivity
  have hw : Dec (trn ϱ k).1 (M + G₀) := fun y => by
    have h1 := (hd y).trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hM.le (rk_le k)) (mul_pos (E4_pos y) (E4_pos y)).le)
    have h2 := dec_gau y
    have h3 := abs_add_le ((trn ϱ k).1 y - gau y) (gau y)
    rw [sub_add_cancel] at h3
    simp only [] at h1
    rw [add_mul]; linarith
  have cw := mol_cont (trn ϱ k)
  have cd : Continuous fun x => (trn ϱ k).1 x - gau x := cw.sub continuous_gau
  have hW : 0 ≤ M + G₀ := by positivity
  have i1 := hd.integrable hw hd0 hW cd cw x
  have i2 := dec_gau.integrable hd hG.le hd0 continuous_gau cd x
  have i3 := hw.integrable hw hW hW cw cw x
  have i4 := dec_gau.integrable dec_gau hG.le hG.le continuous_gau continuous_gau x
  have e : (dbl ϱ k).1 x - gam x = ∫ y, (((trn ϱ k).1 y - gau y) * (trn ϱ k).1 (x - y) + gau y * ((trn ϱ k).1 (x - y) - gau (x - y))) := by
    rw [dbl, cnv_apply, ← cf_gau, cf, ← integral_sub i3 i4]
    exact integral_congr_ae (Eventually.of_forall fun y => by ring)
  rw [e]
  have hb := norm_integral_le_of_norm_le (integrable_E4.const_mul (M * rk k * (M + G₀) * E4 x + G₀ * (M * rk k) * E4 x)) (f := fun y => ((trn ϱ k).1 y - gau y) * (trn ϱ k).1 (x - y) + gau y * ((trn ϱ k).1 (x - y) - gau (x - y))) (Eventually.of_forall fun y => by
    refine (abs_add_le _ _).trans ((add_le_add (hd.mul_le hw hd0 hW x y) (dec_gau.mul_le hd hG.le hd0 x y)).trans (le_of_eq ?_))
    ring)
  rw [integral_const_mul] at hb
  refine hb.trans ?_
  have hE := mul_pos hr (E4_pos x)
  change (M * rk k * (M + G₀) * E4 x + G₀ * (M * rk k) * E4 x) * K₀ ≤ _
  nlinarith

/-! ### smoothing at a small scale -/

theorem gam_sub_le (x y : Space 2) : |gam (x - y) - gam x| ≤ ‖y‖ * (2 * ‖x‖ + ‖y‖) * (gam (x - y) + gam x) := by
  have key : ∀ a b : ℝ, |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| * (Real.exp (-a) + Real.exp (-b)) := by
    have h : ∀ a b : ℝ, a ≤ b → |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| * (Real.exp (-a) + Real.exp (-b)) := fun a b hab => by
      have h1 := Real.exp_le_exp.2 (neg_le_neg hab)
      have h2 := Real.add_one_le_exp (-(b - a))
      have h3 : Real.exp (-b) = Real.exp (-a) * Real.exp (-(b - a)) := by rw [← Real.exp_add]; congr 1; ring
      have h4 := Real.exp_pos (-a)
      have h5 := Real.exp_pos (-b)
      rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left h2 h4.le, mul_nonneg (sub_nonneg.2 hab) h5.le]
    intro a b
    rcases le_total a b with hab | hab
    · exact h a b hab
    · rw [abs_sub_comm, abs_sub_comm a b, add_comm]; exact h b a hab
  have h1 := key (‖x - y‖ ^ 2) (‖x‖ ^ 2)
  have h2 : |‖x - y‖ ^ 2 - ‖x‖ ^ 2| ≤ ‖y‖ * (2 * ‖x‖ + ‖y‖) := by
    have h3 : |‖x - y‖ - ‖x‖| ≤ ‖y‖ := by simpa using abs_norm_sub_norm_le (x - y) x
    have h4 := norm_sub_le x y
    rw [show ‖x - y‖ ^ 2 - ‖x‖ ^ 2 = (‖x - y‖ - ‖x‖) * (‖x - y‖ + ‖x‖) by ring, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖x - y‖ + ‖x‖)]
    exact mul_le_mul h3 (by linarith) (by positivity) (norm_nonneg _)
  have h5 := h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  have hp : (0 : ℝ) ≤ Real.pi⁻¹ := by positivity
  simp only [gam]
  rw [← mul_sub, ← mul_add, abs_mul, abs_of_nonneg hp, mul_left_comm]
  exact mul_le_mul_of_nonneg_left h5 hp

def G₁ : ℝ := 120 * Real.exp 2
theorem G₁_pos : 0 < G₁ := by unfold G₁; positivity

theorem gam_le_E4 (x : Space 2) : gam x ≤ G₁ * E4 x := by
  refine (gam_le x).trans (mul_le_mul_of_nonneg_left ?_ G₁_pos.le)
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith [norm_nonneg x]) (by norm_num))

/-- a translation by a small vector, against `E4` -/
theorem gam_sub_le_E4 {ρ δ : ℝ} (hδ : δ ≤ 1) (hρ : 0 ≤ ρ) (x y : Space 2) (hy : ‖y‖ ≤ ρ * δ) (hδ0 : 0 ≤ δ) : |gam (x - y) - gam x| ≤ 2 * ρ * (1 + ρ) * G₁ * ((1 + ρ) ^ 5 + 1) * δ * E4 x := by
  have hG := G₁_pos
  have hx := norm_nonneg x
  have hy0 := norm_nonneg y
  have hyρ : ‖y‖ ≤ ρ := hy.trans (mul_le_of_le_one_right hρ hδ)
  set b := ((1 + ‖x‖) ^ 5)⁻¹ with hb
  have hb0 : 0 < b := by positivity
  have h1 : gam x ≤ G₁ * b := gam_le x
  have h2 : gam (x - y) ≤ G₁ * ((1 + ρ) ^ 5 * b) := by
    refine (gam_le (x - y)).trans (mul_le_mul_of_nonneg_left ?_ hG.le)
    rw [hb, ← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity), ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ((one_add_le x y).trans ?_) 5
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h3 : ‖y‖ * (2 * ‖x‖ + ‖y‖) ≤ ρ * δ * (2 * (1 + ρ) * (1 + ‖x‖)) := mul_le_mul hy (by nlinarith) (by positivity) (by positivity)
  have h4 : gam (x - y) + gam x ≤ G₁ * ((1 + ρ) ^ 5 + 1) * b := by linarith
  refine (gam_sub_le x y).trans ((mul_le_mul h3 h4 (add_pos (gam_pos _) (gam_pos _)).le (by positivity)).trans (le_of_eq ?_))
  rw [hb, E4]; field_simp

theorem two_pow_inv_le (k : ℕ) : ((2 : ℝ) ^ k)⁻¹ ≤ rk k := by
  refine inv_anti₀ (by positivity) ?_
  have h := Nat.lt_two_pow_self (n := k)
  exact_mod_cast h

def tw (k : ℕ) : Scale := ⟨((2 : ℝ) ^ k)⁻¹, by positivity⟩

/-- **the family below `ϱ`** -/
def low (ϱ : Mollifier 2) (k : ℕ) : Mollifier 2 := cnv (scl ϱ (tw k)) (dbl ϱ k)

theorem ct_low (ϱ : Mollifier 2) (k : ℕ) (t : Space 2) : |ct (low ϱ k).1 ((2 : ℝ) ^ k • t)| ≤ |ct ϱ.1 t| := by
  rw [low, ct_cnv, ct_scl, smul_smul, show (tw k).1 * (2 : ℝ) ^ k = 1 from inv_mul_cancel₀ (by positivity), one_smul, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_ct_le _ _)

theorem exists_low (ϱ : Mollifier 2) : ∃ M : ℝ, 0 < M ∧ ∀ (k : ℕ) (x : Space 2), |(low ϱ k).1 x - gam x| ≤ M * rk k * E4 x := by
  obtain ⟨M, hM, h⟩ := exists_dbl ϱ
  obtain ⟨ρ, hρ, hs⟩ := exists_sup ϱ
  have hG := G₁_pos
  refine ⟨M * (1 + ρ) ^ 4 + 2 * ρ * (1 + ρ) * G₁ * ((1 + ρ) ^ 5 + 1), by positivity, fun k x => ?_⟩
  have hr := rk_pos k
  have hE := E4_pos x
  set C := (M * (1 + ρ) ^ 4 + 2 * ρ * (1 + ρ) * G₁ * ((1 + ρ) ^ 5 + 1)) * rk k * E4 x with hC
  set p := scl ϱ (tw k)
  have hp : Sup p (ρ * (tw k).1) := hs.scl _
  have ht : (tw k).1 ≤ rk k := two_pow_inv_le k
  have ht0 : 0 ≤ (tw k).1 := (tw k).2.le
  have hc : Continuous fun y => (dbl ϱ k).1 (x - y) := (mol_cont _).comp (continuous_const.sub continuous_id)
  have e : (low ϱ k).1 x - gam x = ∫ y, p.1 y * ((dbl ϱ k).1 (x - y) - gam x) := by
    have h1 := integral_sub (mol_int_mul p hc) (mol_int_mul p (continuous_const (y := gam x)))
    rw [integral_mul_const, p.2.2.2, one_mul] at h1
    rw [low, cnv_apply, ← h1]
    exact integral_congr_ae (Eventually.of_forall fun y => by ring)
  have hb := norm_integral_le_of_norm_le (mol_int_mul p (continuous_const (y := C))) (f := fun y => p.1 y * ((dbl ϱ k).1 (x - y) - gam x)) (Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (p.2.1 y)]
    by_cases hy : ρ * (tw k).1 < ‖y‖
    · rw [hp y hy, zero_mul, zero_mul]
    push Not at hy
    refine mul_le_mul_of_nonneg_left ?_ (p.2.1 y)
    have hyρ : ‖y‖ ≤ ρ := hy.trans (mul_le_of_le_one_right hρ (ht.trans (rk_le k)))
    have h1 : |(dbl ϱ k).1 (x - y) - gam (x - y)| ≤ M * rk k * ((1 + ρ) ^ 4 * E4 x) := (h k (x - y)).trans (mul_le_mul_of_nonneg_left ((E4_sub_le x y).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) 4) hE.le)) (by positivity))
    have h2 := gam_sub_le_E4 (rk_le k) hρ x y (hy.trans (mul_le_mul_of_nonneg_left ht hρ)) hr.le
    have h3 := abs_add_le ((dbl ϱ k).1 (x - y) - gam (x - y)) (gam (x - y) - gam x)
    rw [sub_add_sub_cancel] at h3
    refine h3.trans ((add_le_add h1 h2).trans (le_of_eq ?_))
    rw [hC]; ring)
  rw [integral_mul_const, p.2.2.2, one_mul] at hb
  rw [e]; exact hb

/-! ### mixtures -/

/-- `(1-l) f + l g` -/
def mix (f g : Mollifier 2) (l : ℝ) (h0 : 0 ≤ l) (h1 : l ≤ 1) : Mollifier 2 :=
  ⟨⟨fun x => (1 - l) * f.1 x + l * g.1 x, (contDiff_const.mul f.1.contDiff).add (contDiff_const.mul g.1.contDiff), f.1.hasCompactSupport.mul_left.add g.1.hasCompactSupport.mul_left, subset_univ _⟩,
    fun x => add_nonneg (mul_nonneg (by linarith) (f.2.1 x)) (mul_nonneg h0 (g.2.1 x)), fun x y h => by
      change (1 - l) * f.1 x + l * g.1 x = (1 - l) * f.1 y + l * g.1 y
      rw [f.2.2.1 x y h, g.2.2.1 x y h], by
      change ∫ x, ((1 - l) * f.1 x + l * g.1 x) = 1
      rw [integral_add ((mol_int f).const_mul _) ((mol_int g).const_mul _), integral_const_mul, integral_const_mul, f.2.2.2, g.2.2.2]; ring⟩

theorem mix_apply (f g : Mollifier 2) (l : ℝ) (h0 : 0 ≤ l) (h1 : l ≤ 1) (x : Space 2) : (mix f g l h0 h1).1 x = (1 - l) * f.1 x + l * g.1 x := rfl

theorem ct_mix (f g : Mollifier 2) (l : ℝ) (h0 : 0 ≤ l) (h1 : l ≤ 1) (t : Space 2) : ct (mix f g l h0 h1).1 t = (1 - l) * ct f.1 t + l * ct g.1 t := by
  rw [ct, ct, ct, ← integral_const_mul, ← integral_const_mul, ← integral_add ((mol_int_mul f (cont_cos t)).const_mul _) ((mol_int_mul g (cont_cos t)).const_mul _)]
  exact integral_congr_ae (Eventually.of_forall fun x => by simp only [mix_apply]; ring)

/-- **the family above `ϱ`** (`f` = the fat kernel of J9) -/
def hig (ϱ f : Mollifier 2) (k : ℕ) : Mollifier 2 := mix (dbl ϱ k) f (rk k) (rk_pos k).le (rk_le k)

theorem ct_hig (ϱ f : Mollifier 2) (k : ℕ) (t : Space 2) : rk k * ct f.1 t ≤ ct (hig ϱ f k).1 t := by
  rw [hig, ct_mix]
  linarith [mul_nonneg (sub_nonneg.2 (rk_le k)) (ct_dbl ϱ k t)]

theorem exists_hig (ϱ f : Mollifier 2) : ∃ M : ℝ, 0 < M ∧ ∀ (k : ℕ) (x : Space 2), |(hig ϱ f k).1 x - gam x| ≤ M * rk k * E4 x := by
  obtain ⟨M, hM, h⟩ := exists_dbl ϱ
  obtain ⟨B, hB, hf⟩ := exists_dec f
  have hG := G₁_pos
  refine ⟨M + (B + G₁), by positivity, fun k x => ?_⟩
  have hr := rk_pos k
  have hr1 := rk_le k
  have hE := E4_pos x
  have h1 := h k x
  have h2 : |f.1 x - gam x| ≤ (B + G₁) * E4 x := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_pos (gam_pos x), add_mul]
    exact add_le_add (hf.le hB x) (gam_le_E4 x)
  have e : (hig ϱ f k).1 x - gam x = (1 - rk k) * ((dbl ϱ k).1 x - gam x) + rk k * (f.1 x - gam x) := by rw [hig, mix_apply]; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hr1), abs_of_pos hr]
  have h3 : (1 - rk k) * |(dbl ϱ k).1 x - gam x| ≤ M * rk k * E4 x := (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans h1
  have h4 := mul_le_mul_of_nonneg_left h2 hr.le
  linarith

/-! ### supports -/

theorem exists_dbl_sup (ϱ : Mollifier 2) : ∃ R : ℝ, 0 < R ∧ ∀ k : ℕ, Sup (dbl ϱ k) (R * ((k : ℝ) + 1)) := by
  obtain ⟨ρ, hρ, hs⟩ := exists_sup ϱ
  exact ⟨2 * (2 + ρ), by positivity, fun k => ((trn_sup hρ hs k).cnv (trn_sup hρ hs k)).mono (le_of_eq (by ring))⟩

theorem low_supp (ϱ : Mollifier 2) : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, tsupport (low ϱ k).1 ⊆ Metric.closedBall 0 (C * ((k : ℝ) + 1)) := by
  obtain ⟨ρ, hρ, hs⟩ := exists_sup ϱ
  obtain ⟨R, hR, h⟩ := exists_dbl_sup ϱ
  refine ⟨ρ + R, by positivity, fun k => (((hs.scl (tw k)).cnv (h k)).mono ?_).tsupport⟩
  have h1 : ρ * (tw k).1 ≤ ρ := mul_le_of_le_one_right hρ ((two_pow_inv_le k).trans (rk_le k))
  nlinarith [mul_nonneg hρ (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

theorem hig_supp (ϱ f : Mollifier 2) : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, tsupport (hig ϱ f k).1 ⊆ Metric.closedBall 0 (C * ((k : ℝ) + 1)) := by
  obtain ⟨ρ, hρ, hs⟩ := exists_sup f
  obtain ⟨R, hR, h⟩ := exists_dbl_sup ϱ
  refine ⟨ρ + R, by positivity, fun k => Sup.tsupport fun x hx => ?_⟩
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 := mul_nonneg hρ hk
  have h2 := mul_nonneg hR.le hk
  rw [hig, mix_apply, h k x (by nlinarith), hs x (by nlinarith)]; ring

end AlmostSureLFPP.Nea
