import AllChargeCovariance.ChaDefs

/-!
# The charts `ψ_p`: zoom identity, and closeness to the identity for `16|x| ≤ |p|`

* `psi_zoom`: `ψ_p(z + r x) = ψ_p(z) + r λ_p(z) R_p R_{z-p} ψ_{p'}(x)`, `p' = (p - z)/r`. It holds for every `x`.
* `norm_psi_sub_le`: `|ψ_p(x) - x| ≤ 4|x|²/|p|`; `abs_log_lamP_le`: `|log λ_p(x)| ≤ 6|x|/|p|`; `norm_fderiv_psi_sub_le`: `|Dψ_p(x) - id| ≤ 14|x|/|p|`.
-/

set_option autoImplicit false
noncomputable section
open TopologicalSpace Set

namespace AllChargeCovariance.Cha

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem refl_smul {c : ℝ} (hc : c ≠ 0) (p : E) : refl (c • p) = refl p := by
  unfold refl
  have h : (ℝ ∙ c • p) = ℝ ∙ p := Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc) p
  simp only [h]

theorem refl_apply {p : E} (hp : p ≠ 0) (v : E) : refl p v = v - (2 * (inner ℝ p v / ‖p‖ ^ 2)) • p := by
  have h : ‖p‖ ^ 2 ≠ 0 := by simpa using hp
  rw [refl, Submodule.reflection_orthogonal_apply, Submodule.reflection_apply, Submodule.starProjection_singleton]
  rw [neg_sub, two_smul, ← add_smul, ← two_mul]
  rfl

/-- **The zoom identity.** -/
theorem psi_zoom {p z : E} (hz : z ≠ p) {r : ℝ} (hr : r ≠ 0) (x : E) :
    psi p (z + r • x) = psi p z + (r * lamP p z) • refl p (refl (z - p) (psi (r⁻¹ • (p - z)) x)) := by
  have hv : z - p ≠ 0 := sub_ne_zero.2 hz
  set v := z - p with hvdef
  have hn : ‖v‖ ^ 2 ≠ 0 := by simpa using hv
  have hp' : r⁻¹ • (p - z) = (-r⁻¹) • v := by rw [hvdef, neg_smul, ← smul_neg, neg_sub]
  have h1 : refl v (psi (r⁻¹ • (p - z)) x) = (‖v‖ ^ 2 * r⁻¹) • inv0 (v + r • x) + r⁻¹ • -v := by
    rw [psi, hp', refl_smul (neg_ne_zero.2 (inv_ne_zero hr)), map_sub, map_smul, refl_refl, map_smul, refl_self, norm_smul, sub_eq_add_neg, ← smul_neg]
    rw [show x - (-r⁻¹) • v = r⁻¹ • (v + r • x) by rw [smul_add, smul_smul, inv_mul_cancel₀ hr, one_smul, neg_smul, sub_neg_eq_add, add_comm],
      inv0_smul (inv_ne_zero hr), smul_smul]
    simp only [norm_neg, Real.norm_eq_abs, mul_pow, sq_abs, inv_inv, smul_neg, neg_smul, neg_neg]
    rw [show (r⁻¹ ^ 2 * ‖v‖ ^ 2) * r = ‖v‖ ^ 2 * r⁻¹ by field_simp]
  have h2 : z + r • x - p = v + r • x := by rw [hvdef]; abel
  rw [h1, psi, psi, h2, ← hvdef, map_add, map_smul, map_smul, map_neg, smul_add, smul_smul, smul_smul, lamP, ← hvdef]
  rw [show r * (‖p‖ ^ 2 / ‖v‖ ^ 2) * (‖v‖ ^ 2 * r⁻¹) = ‖p‖ ^ 2 by field_simp, show r * (‖p‖ ^ 2 / ‖v‖ ^ 2) * r⁻¹ = ‖p‖ ^ 2 * (‖v‖ ^ 2)⁻¹ by field_simp]
  have h3 : ‖p‖ ^ 2 • refl p (inv0 v) = (‖p‖ ^ 2 * (‖v‖ ^ 2)⁻¹) • refl p v := by rw [inv0, map_smul, smul_smul]
  rw [h3, smul_neg]
  abel

/-- `ψ_p(x) - x = λ_p(x) ((2t - s) x - s p)`, `t = ⟨p,x⟩/|p|²`, `s = |x|²/|p|²`. -/
theorem psi_sub_self {p x : E} (hp : p ≠ 0) (hx : x ≠ p) :
    psi p x - x = lamP p x • ((2 * (inner ℝ p x / ‖p‖ ^ 2) - ‖x‖ ^ 2 / ‖p‖ ^ 2) • x - (‖x‖ ^ 2 / ‖p‖ ^ 2) • p) := by
  have h : ‖p‖ ^ 2 ≠ 0 := by simpa using hp
  have h' : ‖x - p‖ ^ 2 ≠ 0 := by simpa using sub_ne_zero.2 hx
  have hsq : ‖x - p‖ ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ p x + ‖p‖ ^ 2 := by rw [norm_sub_sq_real, real_inner_comm]
  have hin : inner ℝ p (x - p) = inner ℝ p x - ‖p‖ ^ 2 := by rw [inner_sub_right, real_inner_self_eq_norm_sq]
  have h1 : lamP p x * (‖x‖ ^ 2 - 2 * inner ℝ p x + ‖p‖ ^ 2) = ‖p‖ ^ 2 := by rw [← hsq, lamP, div_mul_cancel₀ _ h']
  rw [psi, inv0, map_smul, smul_smul, ← div_eq_mul_inv, ← lamP, refl_apply hp, hin]
  set l := lamP p x
  set t := inner ℝ p x
  set P := ‖p‖ ^ 2
  set X := ‖x‖ ^ 2
  have h2 : l * (X / P) - 2 * l * (t / P) + l = 1 := by field_simp; linear_combination h1
  have e : l • (x - p - (2 * ((t - P) / P)) • p) - p - x - l • ((2 * (t / P) - X / P) • x - (X / P) • p) =
      (l * (X / P) - 2 * l * (t / P) + l - 1) • (x + p) := by
    rw [show (t - P) / P = t / P - 1 by field_simp]
    module
  rw [h2, sub_self, zero_smul] at e
  exact sub_eq_zero.1 e

section Near
variable {p x : E}

omit [InnerProductSpace ℝ E] in
theorem near_ne (hp : p ≠ 0) (h : 16 * ‖x‖ ≤ ‖p‖) : x ≠ p := by
  rintro rfl; have := norm_pos_iff.2 hp; linarith

omit [InnerProductSpace ℝ E] in
theorem near_norm (h : 16 * ‖x‖ ≤ ‖p‖) : 15 / 16 * ‖p‖ ≤ ‖x - p‖ := by
  have := norm_sub_norm_le p x; rw [norm_sub_rev] at this; linarith

omit [InnerProductSpace ℝ E] in
theorem lamP_le (hp : p ≠ 0) (h : 16 * ‖x‖ ≤ ‖p‖) : lamP p x ≤ 8 / 7 := by
  have h0 := norm_pos_iff.2 hp
  have h1 := near_norm h
  have h2 : 0 < ‖x - p‖ := by linarith
  rw [lamP, div_le_iff₀ (by positivity)]
  nlinarith

theorem abs_t_le (hp : p ≠ 0) : |inner ℝ p x / ‖p‖ ^ 2| ≤ ‖x‖ / ‖p‖ := by
  have h0 := norm_pos_iff.2 hp
  rw [abs_div, abs_of_nonneg (sq_nonneg ‖p‖), div_le_div_iff₀ (by positivity) h0]
  nlinarith [abs_real_inner_le_norm p x]

/-- `|ψ_p(x) - x| ≤ 4|x|²/|p|`. -/
theorem norm_psi_sub_le (hp : p ≠ 0) (h : 16 * ‖x‖ ≤ ‖p‖) : ‖psi p x - x‖ ≤ 4 * ‖x‖ ^ 2 / ‖p‖ := by
  have h0 := norm_pos_iff.2 hp
  have hl := lamP_le hp h
  have hl0 := (lamP_pos hp (near_ne hp h)).le
  have ht := abs_t_le (x := x) hp
  set e := ‖x‖ / ‖p‖ with he
  have he0 : 0 ≤ e := by positivity
  have he1 : e ≤ 1 / 16 := by rw [he, div_le_iff₀ h0]; linarith
  have hs : ‖x‖ ^ 2 / ‖p‖ ^ 2 = e ^ 2 := by rw [he, div_pow]
  rw [psi_sub_self hp (near_ne hp h), norm_smul, Real.norm_eq_abs, abs_of_nonneg hl0, hs]
  have hxe : ‖x‖ = e * ‖p‖ := by rw [he, div_mul_cancel₀ _ h0.ne']
  have h1 : ‖(2 * (inner ℝ p x / ‖p‖ ^ 2) - e ^ 2) • x - e ^ 2 • p‖ ≤ (2 * e + e ^ 2) * ‖x‖ + e ^ 2 * ‖p‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg e)]
    gcongr
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_two, abs_of_nonneg (sq_nonneg e)]
    linarith
  have h2 : 4 * ‖x‖ ^ 2 / ‖p‖ = 4 * e ^ 2 * ‖p‖ := by rw [hxe]; field_simp
  rw [h2]
  calc _ ≤ 8 / 7 * ((2 * e + e ^ 2) * ‖x‖ + e ^ 2 * ‖p‖) := mul_le_mul hl h1 (norm_nonneg _) (by norm_num)
    _ = 8 / 7 * (3 + e) * e ^ 2 * ‖p‖ := by rw [hxe]; ring
    _ ≤ 4 * e ^ 2 * ‖p‖ := by gcongr; linarith

omit [InnerProductSpace ℝ E] in
theorem abs_lamP_sub_one_le (hp : p ≠ 0) (h : 16 * ‖x‖ ≤ ‖p‖) : |lamP p x - 1| ≤ 4 * (‖x‖ / ‖p‖) := by
  have h0 := norm_pos_iff.2 hp
  have h1 := near_norm h
  have h2 : 0 < ‖x - p‖ := by linarith
  have h3 : |‖p‖ - ‖x - p‖| ≤ ‖x‖ := by
    have := abs_norm_sub_norm_le p (p - x); rwa [sub_sub_cancel, norm_sub_rev p x] at this
  have h4 : ‖x - p‖ ≤ 17 / 16 * ‖p‖ := by have := (abs_le.1 h3).1; linarith
  have e1 : lamP p x - 1 = (‖p‖ - ‖x - p‖) * (‖p‖ + ‖x - p‖) / ‖x - p‖ ^ 2 := by rw [lamP]; field_simp; ring
  rw [e1, abs_div, abs_mul, abs_of_nonneg (sq_nonneg ‖x - p‖), abs_of_nonneg (by positivity : 0 ≤ ‖p‖ + ‖x - p‖), div_le_iff₀ (by positivity)]
  have h5 : |‖p‖ - ‖x - p‖| * (‖p‖ + ‖x - p‖) ≤ ‖x‖ * (33 / 16 * ‖p‖) := mul_le_mul h3 (by linarith) (by positivity) (norm_nonneg _)
  refine h5.trans ?_
  have h6 : (15 / 16 * ‖p‖) ^ 2 ≤ ‖x - p‖ ^ 2 := by gcongr
  calc ‖x‖ * (33 / 16 * ‖p‖) ≤ 4 * (‖x‖ / ‖p‖) * (15 / 16 * ‖p‖) ^ 2 := by
        rw [show 4 * (‖x‖ / ‖p‖) * (15 / 16 * ‖p‖) ^ 2 = ‖x‖ * (225 / 64 * ‖p‖) by field_simp; ring]
        nlinarith [mul_nonneg (norm_nonneg x) h0.le]
    _ ≤ _ := by gcongr

/-- `|log λ_p(x)| ≤ 6|x|/|p|`. -/
theorem abs_log_lamP_le (hp : p ≠ 0) (h : 16 * ‖x‖ ≤ ‖p‖) : |Real.log (lamP p x)| ≤ 6 * (‖x‖ / ‖p‖) := by
  have h0 := norm_pos_iff.2 hp
  have hl0 := lamP_pos hp (near_ne hp h)
  have h1 := abs_lamP_sub_one_le hp h
  set e := ‖x‖ / ‖p‖ with he
  have he0 : 0 ≤ e := by positivity
  have he1 : e ≤ 1 / 16 := by rw [he, div_le_iff₀ h0]; linarith
  obtain ⟨h2, h3⟩ := abs_le.1 h1
  have h4 := Real.log_le_sub_one_of_pos hl0
  have h5 := Real.one_sub_inv_le_log_of_pos hl0
  refine abs_le.2 ⟨?_, by linarith⟩
  refine le_trans ?_ h5
  have h6 : (lamP p x)⁻¹ ≤ 1 + 6 * e := by
    rw [inv_le_iff_one_le_mul₀ hl0]
    nlinarith
  linarith

theorem norm_refl_sub_le {a b : E} (ha : a ≠ 0) (hb : b ≠ 0) (v : E) : ‖refl a v - refl b v‖ ≤ 8 * (‖a - b‖ / ‖a‖) * ‖v‖ := by
  have ha0 := norm_pos_iff.2 ha; have hb0 := norm_pos_iff.2 hb
  set u := ‖a‖⁻¹ • a with hu
  set w := ‖b‖⁻¹ • b with hw
  have hu1 : ‖u‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) ha
  have hw1 : ‖w‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hb
  have hdiff : ‖u - w‖ ≤ 2 * (‖a - b‖ / ‖a‖) := by
    have e : u - w = ‖a‖⁻¹ • (a - b) + (‖a‖⁻¹ - ‖b‖⁻¹) • b := by rw [hu, hw]; module
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_inv, norm_norm, Real.norm_eq_abs]
    have e2 : |‖a‖⁻¹ - ‖b‖⁻¹| * ‖b‖ = |‖b‖ - ‖a‖| / ‖a‖ := by
      rw [show ‖a‖⁻¹ - ‖b‖⁻¹ = (‖b‖ - ‖a‖) / (‖a‖ * ‖b‖) by field_simp, abs_div, abs_of_pos (mul_pos ha0 hb0)]
      field_simp
    rw [e2]
    have h3 : |‖b‖ - ‖a‖| ≤ ‖a - b‖ := by rw [norm_sub_rev]; exact abs_norm_sub_norm_le b a
    have h4 : |‖b‖ - ‖a‖| / ‖a‖ ≤ ‖a - b‖ / ‖a‖ := by gcongr
    have h5 : ‖a‖⁻¹ * ‖a - b‖ = ‖a - b‖ / ‖a‖ := by rw [div_eq_inv_mul]
    linarith
  have h1 : ∀ {c : E}, c ≠ 0 → refl c v = v - (2 * inner ℝ (‖c‖⁻¹ • c) v) • (‖c‖⁻¹ • c) := fun {c} hc => by
    have := norm_pos_iff.2 hc
    rw [refl_apply hc, inner_smul_left, smul_smul]
    congr 2
    simp only [conj_trivial]
    field_simp
  rw [h1 ha, h1 hb, ← hu, ← hw]
  have e : v - (2 * inner ℝ u v) • u - (v - (2 * inner ℝ w v) • w) = -((2 * inner ℝ (u - w) v) • u + (2 * inner ℝ w v) • (u - w)) := by
    rw [inner_sub_left]; module
  rw [e, norm_neg]
  clear_value u w
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_two, hu1]
  have k1 := abs_real_inner_le_norm (u - w) v
  have k2 := abs_real_inner_le_norm w v
  rw [hw1, one_mul] at k2
  have k3 : |inner ℝ w v| * ‖u - w‖ ≤ ‖v‖ * ‖u - w‖ := by gcongr
  have k4 : ‖u - w‖ * ‖v‖ ≤ 2 * (‖a - b‖ / ‖a‖) * ‖v‖ := by gcongr
  nlinarith

/-- `|Dψ_p(x) - id| ≤ 14|x|/|p|`. -/
theorem norm_fderiv_psi_sub_le (hp : p ≠ 0) (h : 16 * ‖x‖ ≤ ‖p‖) : ‖fderiv ℝ (psi p) x - ContinuousLinearMap.id ℝ E‖ ≤ 14 * (‖x‖ / ‖p‖) := by
  have hx := near_ne hp h
  rw [(hasFDerivAt_psi hx).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  change ‖lamP p x • refl p (refl (x - p) v) - v‖ ≤ _
  have e : lamP p x • refl p (refl (x - p) v) - v = (lamP p x - 1) • refl p (refl (x - p) v) + refl p (refl (x - p) v - refl p v) := by
    rw [map_sub, refl_refl]; module
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, Real.norm_eq_abs]
  have h1 := abs_lamP_sub_one_le hp h
  have h2 : ‖refl (x - p) v - refl p v‖ ≤ 8 * (‖x‖ / ‖p‖) * ‖v‖ := by
    have k := norm_refl_sub_le hp (b := p - x) (sub_ne_zero.2 hx.symm) v
    rw [sub_sub_cancel] at k
    rw [norm_sub_rev, ← refl_neg (x - p), neg_sub]
    exact k
  have h3 : |lamP p x - 1| * ‖v‖ ≤ 4 * (‖x‖ / ‖p‖) * ‖v‖ := by gcongr
  have : 0 ≤ ‖x‖ / ‖p‖ * ‖v‖ := by positivity
  nlinarith

end Near
end AllChargeCovariance.Cha
