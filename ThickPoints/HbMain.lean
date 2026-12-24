import ThickPoints.HbMoments

/-!
# H1: the kernel `K = c e^{-d/(1-|x|²)}` on the unit ball

`main_StH1 : StH1`. The kernel is explicit (`kerH1 d`), the constant is `472800`, and the lower bound is `d`, not only `d/4` (`kerH1_first`).
`integral_dK_sq_eq`: for every radial kernel `∫ (∂_e K)²` is the same for all unit vectors `e` (hypothesis `S₁` of H2).
-/

open MeasureTheory PositiveQMetric

namespace ThickPoints.Hb

variable {d : ℕ}

/-- `∫ e^{-2d/(1-|x|²)} dx` over the unit ball. -/
noncomputable def massH1 (d : ℕ) : ℝ := ∫ x : Space d, bump (2 * d) 0 x

/-- **The kernel of H1**: `K(x) = c e^{-d/(1-|x|²)}` for `|x| < 1`, `0` for `|x| ≥ 1`, `c` normalizing. -/
noncomputable def kerH1 (d : ℕ) (x : Space d) : ℝ := (√(massH1 d))⁻¹ * bump d 0 x

lemma massH1_pos (hd : 1 ≤ d) : 0 < massH1 d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have ha : (0 : ℝ) < 2 * d := by positivity
  refine (bump_continuous ha 0).integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0) (bump_hasCompactSupport ha 0) (bump_nonneg ha 0) ?_
  exact (prof_pos 0 ha (by simp)).ne'

lemma sq_const (hd : 1 ≤ d) : (√(massH1 d))⁻¹ ^ 2 = (massH1 d)⁻¹ := by
  rw [inv_pow, Real.sq_sqrt (massH1_pos hd).le]

lemma kerH1_isLFPPKernel (hd : 1 ≤ d) : HigherDimLFPP.IsLFPPKernel (kerH1 d) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨contDiff_const.mul (bump_contDiff hd' 0), fun x => mul_nonneg (by positivity) (bump_nonneg hd' 0 x), (bump_hasCompactSupport hd' 0).mul_left, ?_, ?_⟩
  · intro z w h
    simp only [kerH1, bump, h]
  · have h : ∀ x : Space d, kerH1 d x ^ 2 = (massH1 d)⁻¹ * bump (2 * d) 0 x := fun x => by
      rw [kerH1, mul_pow, sq_const hd, sq (bump _ _ _), bump_mul hd']
    simp only [h]
    rw [integral_const_mul]
    exact inv_mul_cancel₀ (massH1_pos hd).ne'

lemma kerH1_eq_zero (hd : 1 ≤ d) {x : Space d} (hx : 1 ≤ ‖x‖) : kerH1 d x = 0 := by
  rw [kerH1, bump_eq_zero (by exact_mod_cast hd) 0 hx, mul_zero]

/-- `∂_e K = -2d c ⟪e,x⟫ s^{-2} e^{-d/s}`. -/
lemma dK_kerH1 (hd : 1 ≤ d) (e : Space d) : dK (kerH1 d) e = fun x => (√(massH1 d))⁻¹ * (-2 * d) * (inner ℝ e x * bump d 2 x) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  funext x
  have h := ((bump_hasFDerivAt hd' 0 x).const_mul (√(massH1 d))⁻¹).fderiv
  have h' : dK (kerH1 d) e x = (√(massH1 d))⁻¹ * fderiv ℝ (bump d 0) x e := by
    rw [(bump_hasFDerivAt hd' 0 x).fderiv]
    exact congrArg (fun L : Space d →L[ℝ] ℝ => L e) h
  rw [h', bump_fderiv hd']
  push_cast
  ring

/-- `∂_v ∂_e K`. -/
lemma dK_dK_kerH1 (hd : 1 ≤ d) (v e x : Space d) : dK (dK (kerH1 d) e) v x =
    (√(massH1 d))⁻¹ * (-2 * d) * (inner ℝ e v * bump d 2 x - 2 * inner ℝ e x * inner ℝ v x * (d * bump d 4 x - 2 * bump d 3 x)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h := (((ip_hasFDerivAt e x).mul (bump_hasFDerivAt hd' 2 x)).const_mul ((√(massH1 d))⁻¹ * (-2 * d))).fderiv
  have h2 : (bump d 2 : Space d → ℝ) x = bump d 2 x := rfl
  rw [dK_kerH1 hd]
  refine (congrArg (fun L : Space d →L[ℝ] ℝ => L v) h).trans ?_
  have h3 := bump_fderiv hd' 2 x v
  rw [(bump_hasFDerivAt hd' 2 x).fderiv] at h3
  simp only [smul_apply, add_apply, smul_eq_mul, innerSL_apply_apply] at h3 ⊢
  rw [h3]
  push_cast
  ring

/-- **First derivatives: `d ≤ ∫ (∂_e K)² ≤ 50 d`.** -/
theorem kerH1_first (hd : 1 ≤ d) {e : Space d} (he : ‖e‖ = 1) : (d : ℝ) ≤ ∫ x, dK (kerH1 d) e x ^ 2 ∧ ∫ x, dK (kerH1 d) e x ^ 2 ≤ 50 * d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hM := massH1_pos hd
  have h : ∫ x, dK (kerH1 d) e x ^ 2 = (massH1 d)⁻¹ * (4 * d ^ 2 * mom (2 * d) 4 2 e) := by
    rw [mom, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [dK_kerH1 hd]
    have q4 : bump (2 * d) 4 x = bump d 2 x ^ 2 := by rw [sq, bump_mul hd']
    rw [mul_pow, mul_pow, sq_const hd, q4]
    ring
  obtain ⟨-, -, h1, -, h2⟩ := mom_bounds hd he
  change _ ≤ 25 * massH1 d at h1
  change massH1 d ≤ _ at h2
  rw [h, inv_mul_eq_div, le_div_iff₀ hM, div_le_iff₀ hM]
  constructor <;> nlinarith

/-- **Second derivatives: `∫ (∂_v ∂_e K)² ≤ 472800 d²`.** -/
theorem kerH1_second (hd : 1 ≤ d) {v e : Space d} (hv : ‖v‖ = 1) (he : ‖e‖ = 1) : ∫ x, dK (dK (kerH1 d) e) v x ^ 2 ≤ 472800 * (d : ℝ) ^ 2 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have ha : (0 : ℝ) < 2 * d := by positivity
  have hM := massH1_pos hd
  have j : ∀ j, Integrable (fun x : Space d => bump (2 * d) j x) := fun j => by simpa using integrable_mul_bump ha j (continuous_const (y := (1 : ℝ)))
  have i := fun w : Space d => integrable_mul_bump ha 8 (continuous_ip w 4)
  have hve : inner ℝ e v ^ 2 ≤ 1 := ip_sq_le he hv.le
  have hp : ∀ x : Space d, dK (dK (kerH1 d) e) v x ^ 2 ≤ (massH1 d)⁻¹ *
      (12 * d ^ 2 * bump (2 * d) 4 x + 192 * d ^ 2 * bump (2 * d) 6 x + 24 * d ^ 4 * (inner ℝ e x ^ 4 * bump (2 * d) 8 x) + 24 * d ^ 4 * (inner ℝ v x ^ 4 * bump (2 * d) 8 x)) := fun x => by
    rw [dK_dK_kerH1 hd, mul_pow, mul_pow, sq_const hd, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hM).le
    have q4 : bump (2 * d) 4 x = bump d 2 x ^ 2 := by rw [sq, bump_mul hd']
    have q6 : bump (2 * d) 6 x = bump d 3 x ^ 2 := by rw [sq, bump_mul hd']
    have q8 : bump (2 * d) 8 x = bump d 4 x ^ 2 := by rw [sq, bump_mul hd']
    have t1 : inner ℝ e v ^ 2 * bump (2 * d) 4 x ≤ 1 * bump (2 * d) 4 x := mul_bump_le ha 4 fun _ => hve
    have t2 : inner ℝ e x ^ 2 * inner ℝ v x ^ 2 * bump (2 * d) 6 x ≤ 1 * bump (2 * d) 6 x :=
      mul_bump_le ha 6 fun hx => (mul_le_mul (ip_sq_le he hx) (ip_sq_le hv hx) (sq_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have t3 : 2 * (inner ℝ e x ^ 2 * inner ℝ v x ^ 2) * bump (2 * d) 8 x ≤ (inner ℝ e x ^ 4 + inner ℝ v x ^ 4) * bump (2 * d) 8 x :=
      mul_bump_le ha 8 fun _ => by nlinarith [sq_nonneg (inner ℝ e x ^ 2 - inner ℝ v x ^ 2)]
    rw [q4] at t1 ⊢
    rw [q6] at t2 ⊢
    rw [q8] at t3 ⊢
    set A := inner ℝ e v * bump d 2 x
    set B := 2 * inner ℝ e x * inner ℝ v x * bump d 3 x
    set D := inner ℝ e x * inner ℝ v x * bump d 4 x
    have eq : inner ℝ e v * bump d 2 x - 2 * inner ℝ e x * inner ℝ v x * (d * bump d 4 x - 2 * bump d 3 x) = A - 2 * d * D + 2 * B := by ring
    have three : (A - 2 * d * D + 2 * B) ^ 2 ≤ 3 * (A ^ 2 + 4 * d ^ 2 * D ^ 2 + 4 * B ^ 2) := by
      nlinarith [sq_nonneg (A + 2 * d * D), sq_nonneg (A - 2 * B), sq_nonneg (2 * d * D + 2 * B)]
    have a1 : A ^ 2 ≤ bump d 2 x ^ 2 := by simpa [A, mul_pow] using t1
    have a2 : B ^ 2 ≤ 4 * bump d 3 x ^ 2 := by simp only [B, mul_pow]; linarith
    have a3 : D ^ 2 ≤ (inner ℝ e x ^ 4 + inner ℝ v x ^ 4) * bump d 4 x ^ 2 / 2 := by simp only [D, mul_pow]; linarith
    rw [eq]
    calc (-2 * (d : ℝ)) ^ 2 * (A - 2 * d * D + 2 * B) ^ 2 ≤ (-2 * (d : ℝ)) ^ 2 * (3 * (A ^ 2 + 4 * d ^ 2 * D ^ 2 + 4 * B ^ 2)) := by gcongr
      _ ≤ (-2 * (d : ℝ)) ^ 2 * (3 * (bump d 2 x ^ 2 + 4 * d ^ 2 * ((inner ℝ e x ^ 4 + inner ℝ v x ^ 4) * bump d 4 x ^ 2 / 2) + 4 * (4 * bump d 3 x ^ 2))) := by gcongr
      _ = _ := by ring
  have k1 := (j 4).const_mul (12 * (d : ℝ) ^ 2)
  have k2 := (j 6).const_mul (192 * (d : ℝ) ^ 2)
  have k3 := (i e).const_mul (24 * (d : ℝ) ^ 4)
  have k4 := (i v).const_mul (24 * (d : ℝ) ^ 4)
  have hI := integral_mono_of_nonneg (.of_forall fun x => sq_nonneg _) ((((k1.add k2).add k3).add k4).const_mul (massH1 d)⁻¹) (.of_forall hp)
  refine hI.trans ?_
  have e1 := integral_add ((k1.add k2).add k3) k4
  have e2 := integral_add (k1.add k2) k3
  have e3 := integral_add k1 k2
  simp only [Pi.add_apply] at e1 e2 e3
  rw [integral_const_mul]
  simp only [Pi.add_apply]
  rw [e1, e2, e3, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, inv_mul_eq_div, div_le_iff₀ hM]
  obtain ⟨m4, m6, -, m8, -⟩ := mom_bounds hd he
  obtain ⟨-, -, -, m8', -⟩ := mom_bounds hd hv
  change _ ≤ 41 * massH1 d at m4
  change _ ≤ 761 * massH1 d at m6
  change _ ≤ 27183 * massH1 d at m8 m8'
  change _ + _ + 24 * (d : ℝ) ^ 4 * mom (2 * d) 8 4 e + 24 * (d : ℝ) ^ 4 * mom (2 * d) 8 4 v ≤ _
  have p2 : (0 : ℝ) ≤ d ^ 2 := by positivity
  have n4 := mul_le_mul_of_nonneg_left m4 p2
  have n6 := mul_le_mul_of_nonneg_left m6 p2
  have n8 := mul_le_mul_of_nonneg_left m8 p2
  have n8' := mul_le_mul_of_nonneg_left m8' p2
  linarith

/-- **H1.** -/
theorem main_StH1 : StH1 := by
  refine ⟨472800, by norm_num, fun d hd => ⟨kerH1 d, kerH1_isLFPPKernel hd, fun x hx => kerH1_eq_zero hd hx.le, fun e he => ?_, fun v e hv he => kerH1_second hd hv he⟩⟩
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨h1, h2⟩ := kerH1_first hd he
  exact ⟨by linarith, by linarith⟩

/-- **For a radial function `∫ (∂_e K)²` depends on `‖e‖` only** (the number `S₁` of H2). -/
theorem integral_dK_sq_eq {K : Space d → ℝ} (hK : ∀ x y, ‖x‖ = ‖y‖ → K x = K y) {e e' : Space d} (h : ‖e‖ = ‖e'‖) :
    ∫ x, dK K e x ^ 2 = ∫ x, dK K e' x ^ 2 := by
  let O : Space d ≃ₗᵢ[ℝ] Space d := (ℝ ∙ (e - e'))ᗮ.reflection
  have hO : O e = e' := Submodule.reflection_sub h
  have hKO : K ∘ O = K := funext fun x => hK _ _ (O.norm_map x)
  have h1 : ∀ x, dK K e x = dK K e' (O x) := fun x => by
    have h2 := O.toContinuousLinearEquiv.comp_right_fderiv (f := K) (x := x)
    have h3 := congrArg (fun L : Space d →L[ℝ] ℝ => L e) h2
    have h4 : fderiv ℝ (K ∘ O) x e = fderiv ℝ K (O x) (O e) := h3
    rw [hKO, hO] at h4
    exact h4
  simp only [h1]
  exact O.measurePreserving.integral_comp O.toHomeomorph.measurableEmbedding fun y => dK K e' y ^ 2

end ThickPoints.Hb
