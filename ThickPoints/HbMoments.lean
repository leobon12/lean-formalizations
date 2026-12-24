import ThickPoints.HbProfile

/-!
# H1: the moments `∫ ⟪e,x⟫^k s^{-q} e^{-a/s} dx`, `s = 1 - |x|²`, by integration by parts

`mom_step` (exact), `mom_two_step` (an inequality: two more powers of `⟪e,x⟫` and of `1/s` cost a factor `(k+1+q²)/a`), `mom_zero_step` (`∫ s^{-q-2} e^{-2d/s} ≤ 2^{q+2} ∫ e^{-2d/s} + (1+q²) ∫ s^{-q} e^{-2d/s}`).
-/

open MeasureTheory PositiveQMetric

namespace ThickPoints.Hb

variable {d : ℕ}

/-- `∫ ⟪e,x⟫^k s^{-q} e^{-a/s} dx`. -/
noncomputable def mom (a : ℝ) (q k : ℕ) (e : Space d) : ℝ := ∫ x : Space d, inner ℝ e x ^ k * bump a q x

lemma integrable_mul_bump {a : ℝ} (ha : 0 < a) (q : ℕ) {g : Space d → ℝ} (hg : Continuous g) :
    Integrable (fun x => g x * bump a q x) :=
  (hg.mul (bump_continuous ha q)).integrable_of_hasCompactSupport (bump_hasCompactSupport ha q).mul_left

lemma continuous_ip (e : Space d) (k : ℕ) : Continuous fun x : Space d => inner ℝ e x ^ k :=
  (continuous_const.inner continuous_id).pow k

lemma ip_hasFDerivAt (e x : Space d) : HasFDerivAt (fun y : Space d => inner ℝ e y) (innerSL ℝ e) x :=
  (innerSL ℝ e).hasFDerivAt

lemma ip_sq_le {e x : Space d} (he : ‖e‖ = 1) (hx : ‖x‖ ≤ 1) : inner ℝ e x ^ 2 ≤ 1 := by
  have h := abs_real_inner_le_norm e x
  rw [he, one_mul] at h
  exact (sq_le_one_iff_abs_le_one _).2 (h.trans hx)

/-- A bound on the unit ball suffices, since `bump` is zero outside. -/
lemma mul_bump_le {a : ℝ} (ha : 0 < a) (q : ℕ) {g h : ℝ} {x : Space d} (H : ‖x‖ ≤ 1 → g ≤ h) : g * bump a q x ≤ h * bump a q x := by
  rcases le_or_gt ‖x‖ 1 with hx | hx
  · exact mul_le_mul_of_nonneg_right (H hx) (bump_nonneg ha q x)
  · rw [bump_eq_zero ha q hx.le, mul_zero, mul_zero]

/-- **Integration by parts in the direction `e`.** -/
lemma mom_step {a : ℝ} (ha : 0 < a) (q k : ℕ) {e : Space d} (he : ‖e‖ = 1) :
    2 * a * mom a (q + 2) (k + 2) e = (k + 1) * mom a q k e + 2 * q * mom a (q + 1) (k + 2) e := by
  have hd1 : ∀ x : Space d, HasFDerivAt (fun y : Space d => inner ℝ e y ^ (k + 1)) (((k + 1 : ℕ) * inner ℝ e x ^ k : ℝ) • innerSL ℝ e) x := fun x => by
    simpa using (ip_hasFDerivAt e x).pow (k + 1)
  have hf : ∀ x : Space d, fderiv ℝ (fun y : Space d => inner ℝ e y ^ (k + 1)) x e = (k + 1) * inner ℝ e x ^ k := fun x => by
    rw [(hd1 x).fderiv]
    simp [he]
  have e1 : ∀ x : Space d, inner ℝ e x ^ (k + 1) * fderiv ℝ (bump a q) x e
      = 2 * q * (inner ℝ e x ^ (k + 2) * bump a (q + 1) x) - 2 * a * (inner ℝ e x ^ (k + 2) * bump a (q + 2) x) := fun x => by
    rw [bump_fderiv ha]; ring
  have e2 : ∀ x : Space d, fderiv ℝ (fun y : Space d => inner ℝ e y ^ (k + 1)) x e * bump a q x = (k + 1) * (inner ℝ e x ^ k * bump a q x) := fun x => by
    rw [hf]; ring
  have i1 := (integrable_mul_bump ha (q + 1) (continuous_ip e (k + 2))).const_mul (2 * q : ℝ)
  have i2 := (integrable_mul_bump ha (q + 2) (continuous_ip e (k + 2))).const_mul (2 * a)
  have i3 := (integrable_mul_bump ha q (continuous_ip e k)).const_mul (k + 1 : ℝ)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure (Space d)))
    (f := fun y : Space d => inner ℝ e y ^ (k + 1)) (g := bump a q) (v := e)
    (by simpa only [e2] using i3) ((i1.sub i2).congr (.of_forall fun x => (e1 x).symm)) (integrable_mul_bump ha q (continuous_ip e (k + 1)))
    (fun x _ => (hd1 x).differentiableAt) (fun x _ => (bump_hasFDerivAt ha q x).differentiableAt)
  simp only [e1, e2] at h
  rw [integral_sub i1 i2, integral_const_mul, integral_const_mul, integral_const_mul] at h
  simp only [mom]
  linarith

lemma mom_nonneg {a : ℝ} (ha : 0 < a) (q : ℕ) {k : ℕ} (hk : Even k) (e : Space d) : 0 ≤ mom a q k e :=
  integral_nonneg fun x => mul_nonneg (hk.pow_nonneg _) (bump_nonneg ha q x)

/-- **Two more powers of `⟪e,x⟫` and of `1/s` cost a factor `(k+1+q²)/a`.** -/
lemma mom_two_step {a : ℝ} (ha : 1 ≤ a) (q : ℕ) {k : ℕ} (hk : Even k) {e : Space d} (he : ‖e‖ = 1) :
    a * mom a (q + 2) (k + 2) e ≤ (k + 1 + q ^ 2) * mom a q k e := by
  have ha' : 0 < a := by linarith
  have hk2 : Even (k + 2) := hk.add even_two
  have i := fun j => integrable_mul_bump ha' j (continuous_ip e (k + 2))
  have h1 : 2 * q * mom a (q + 1) (k + 2) e ≤ a * mom a (q + 2) (k + 2) e + q ^ 2 / a * mom a q (k + 2) e := by
    simp only [mom]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_add ((i _).const_mul _) ((i _).const_mul _)]
    refine integral_mono ((i _).const_mul _) (((i _).const_mul _).add ((i _).const_mul _)) fun x => ?_
    have := mul_le_mul_of_nonneg_left (prof_young ha' q (1 - ‖x‖ ^ 2)) (hk2.pow_nonneg (inner ℝ e x))
    simp only [bump]
    linarith
  have h2 : mom a q (k + 2) e ≤ mom a q k e := by
    refine integral_mono (i q) (integrable_mul_bump ha' q (continuous_ip e k)) fun x => mul_bump_le ha' q fun hx => ?_
    rw [pow_add]
    exact mul_le_of_le_one_right (hk.pow_nonneg _) (ip_sq_le he hx)
  have h3 : (q : ℝ) ^ 2 / a * mom a q (k + 2) e ≤ q ^ 2 * mom a q k e :=
    mul_le_mul (div_le_self (by positivity) ha) h2 (mom_nonneg ha' q hk2 e) (by positivity)
  have h4 := mom_step ha' q k he
  linarith

lemma mom_zero (a : ℝ) (q : ℕ) (e : Space d) : mom a q 0 e = ∫ x : Space d, bump a q x := by simp [mom]

/-- **The integrals without `⟪e,x⟫`**, for `a = 2d`. -/
lemma mom_zero_step (hd : 1 ≤ d) (q : ℕ) :
    ∫ x : Space d, bump (2 * d) (q + 2) x ≤ 2 ^ (q + 2) * (∫ x : Space d, bump (2 * d) 0 x) + (1 + q ^ 2) * ∫ x : Space d, bump (2 * d) q x := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set a : ℝ := 2 * d with ha_def
  have ha : 0 < a := by positivity
  have j : ∀ j, Integrable (fun x : Space d => bump a j x) := fun j => by simpa using integrable_mul_bump ha j (continuous_const (y := (1 : ℝ)))
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hb : ∀ i, ‖b i‖ = 1 := fun i => b.orthonormal.1 i
  have h1 : ∀ x : Space d, bump a (q + 2) x ≤ 2 ^ (q + 2) * bump a 0 x + 2 * ∑ i, inner ℝ (b i) x ^ 2 * bump a (q + 2) x := fun x => by
    have hs : ∑ i, inner ℝ (b i) x ^ 2 * bump a (q + 2) x = ‖x‖ ^ 2 * bump a (q + 2) x := by
      rw [← Finset.sum_mul]
      congr 1
      simpa [sq_abs] using b.sum_sq_norm_inner_right x
    rw [hs]
    have n0 := bump_nonneg ha 0 x
    have n1 := bump_nonneg ha (q + 2) x
    rcases le_or_gt (1 / 2) (‖x‖ ^ 2) with hx | hx
    · nlinarith [mul_nonneg (pow_nonneg (zero_le_two (α := ℝ)) (q + 2)) n0]
    · have : bump a (q + 2) x ≤ 2 ^ (q + 2) * bump a 0 x := by
        simp only [bump, prof, pow_zero, one_mul]
        refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.2 (by linarith)) ?_ _) (expNegInvGlue.nonneg _)
        rw [inv_le_comm₀ (by linarith) two_pos]
        linarith
      nlinarith [mul_nonneg (sq_nonneg ‖x‖) n1]
  have i2 : ∀ i, Integrable (fun x : Space d => inner ℝ (b i) x ^ 2 * bump a (q + 2) x) := fun i => integrable_mul_bump ha _ (continuous_ip (b i) 2)
  have h2 : ∫ x : Space d, bump a (q + 2) x ≤ 2 ^ (q + 2) * (∫ x : Space d, bump a 0 x) + 2 * ∑ i, mom a (q + 2) 2 (b i) := by
    simp only [mom]
    rw [← integral_finsetSum _ fun i _ => i2 i, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((j 0).const_mul _) ((integrable_finsetSum _ fun i _ => i2 i).const_mul 2)]
    exact integral_mono (j _) (((j 0).const_mul _).add ((integrable_finsetSum _ fun i _ => i2 i).const_mul 2)) h1
  have h3 : a * ∑ i, mom a (q + 2) 2 (b i) ≤ d * ((1 + q ^ 2) * ∫ x : Space d, bump a q x) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_card_nsmul _ _ ((1 + q ^ 2) * ∫ x : Space d, bump a q x) fun i _ => ?_).trans (by simp)
    have := mom_two_step (a := a) (by linarith) q (k := 0) (by simp) (hb i)
    rw [mom_zero] at this
    simpa using this
  have h4 : 2 * ∑ i, mom a (q + 2) 2 (b i) ≤ (1 + q ^ 2) * ∫ x : Space d, bump a q x := by
    refine le_of_mul_le_mul_left (a := (d : ℝ)) ?_ (by linarith)
    calc (d : ℝ) * (2 * ∑ i, mom a (q + 2) 2 (b i)) = a * ∑ i, mom a (q + 2) 2 (b i) := by rw [ha_def]; ring
      _ ≤ _ := h3
  linarith

/-- The constants which H1 needs, in units of `M = ∫ e^{-2d/s}`. -/
lemma mom_bounds (hd : 1 ≤ d) {e : Space d} (he : ‖e‖ = 1) :
    (∫ x : Space d, bump (2 * d) 4 x ≤ 41 * ∫ x : Space d, bump (2 * d) 0 x) ∧
    (∫ x : Space d, bump (2 * d) 6 x ≤ 761 * ∫ x : Space d, bump (2 * d) 0 x) ∧
    (2 * d * mom (2 * d) 4 2 e ≤ 25 * ∫ x : Space d, bump (2 * d) 0 x) ∧
    ((2 * d) ^ 2 * mom (2 * d) 8 4 e ≤ 27183 * ∫ x : Space d, bump (2 * d) 0 x) ∧
    (∫ x : Space d, bump (2 * d) 0 x ≤ 4 * d * mom (2 * d) 4 2 e) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have ha : (1 : ℝ) ≤ 2 * d := by linarith
  have ha' : (0 : ℝ) < 2 * d := by linarith
  have b2 := mom_zero_step hd 0
  have b4 := mom_zero_step hd 2
  have b6 := mom_zero_step hd 4
  have c4 := mom_two_step ha 2 (k := 0) (by simp) he
  have c6 := mom_two_step ha 4 (k := 0) (by simp) he
  have c8 := mom_two_step ha 6 (k := 2) (by simp) he
  have s0 := mom_step ha' 0 0 he
  rw [mom_zero] at c4 c6 s0
  norm_num at b2 b4 b6 c4 c6 c8 s0
  have m : mom (2 * d) 2 2 e ≤ mom (2 * d) 4 2 e :=
    integral_mono (integrable_mul_bump ha' _ (continuous_ip e 2)) (integrable_mul_bump ha' _ (continuous_ip e 2)) fun x =>
      mul_le_mul_of_nonneg_left (prof_mono ha' (by norm_num) (by nlinarith [sq_nonneg ‖x‖])) (sq_nonneg _)
  refine ⟨by linarith, by linarith, by linarith, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left c8 ha'.le
    nlinarith
  · nlinarith

end ThickPoints.Hb
