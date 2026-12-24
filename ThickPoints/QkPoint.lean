import ThickPoints.QkJac
import ThickPoints.QkKernel

/-!
# Step M13: the pointwise estimates

`dif Ψ s y z = |det DΨ(y)|^{1/2} K((Ψz-Ψy)/s) - K((z-y)/s)`, `1/S < s < 1`, `|ver z| ≤ 1`:
* `dif_zero`: it vanishes for `|z-y| > 2`;
* `exists_dif_bound`: it is `O(β)`, and `O(β)`-Lipschitz in `z`;
* `exists_dif_even`: `dif(v,t) + dif(v,-t) = O(β√β)` for `z = (u,0)`.
-/

set_option autoImplicit false
noncomputable section
open Set Metric
open PositiveQMetric
open scoped RealInnerProductSpace

namespace ThickPoints.Qk
open RT8

variable {m : ℕ} {Ψ : Space (m + 1) → Space (m + 1)} {β S : ℝ}

/-- The difference of the evaluation vector and the flat vector, without the weight in `s`. -/
def dif (Ψ : Space (m + 1) → Space (m + 1)) (s : ℝ) (y z : Space (m + 1)) : ℝ := jac Ψ y * kern (m + 1) (s⁻¹ • (Ψ z - Ψ y)) - kern (m + 1) (s⁻¹ • (z - y))

theorem dif_eq (Ψ : Space (m + 1) → Space (m + 1)) (s : ℝ) (y z : Space (m + 1)) :
    dif Ψ s y z = jac Ψ y * kap (m + 1) (s⁻¹ ^ 2 * ‖Ψ z - Ψ y‖ ^ 2) - kap (m + 1) (s⁻¹ ^ 2 * ‖z - y‖ ^ 2) := by rw [dif, kern_smul, kern_smul]

theorem scale_mem (hS : 0 < S) {s : ℝ} (hs : s ∈ Ioo S⁻¹ 1) : 1 ≤ s⁻¹ ^ 2 ∧ s⁻¹ ^ 2 ≤ S ^ 2 := by
  have h0 : 0 < s := (inv_pos.2 hS).trans hs.1
  exact ⟨one_le_pow₀ ((one_le_inv₀ h0).2 hs.2.le), pow_le_pow_left₀ (inv_nonneg.2 h0.le) ((inv_le_comm₀ h0 hS).2 hs.1.le) 2⟩

theorem one_le_scale {i r : ℝ} (hi : 1 ≤ i) (hr : 1 ≤ r) : 1 ≤ i * r ^ 2 := one_le_mul_of_one_le_of_one_le hi (one_le_pow₀ hr)

theorem ver_of_near {y z : Space (m + 1)} (hz : |ver m z| ≤ 1) (h : ‖z - y‖ ≤ 2) : |ver m y| ≤ 3 := by
  have h3 := (abs_ver_le (z - y)).trans h
  rw [map_sub, abs_sub_comm] at h3
  have := abs_sub_abs_le_abs_sub (ver m y) (ver m z); linarith

theorem dif_zero (h : Near Ψ β) (h0 : 0 ≤ β) (h1 : β ≤ 1 / 100) (hS : 0 < S) {s : ℝ} (hs : s ∈ Ioo S⁻¹ 1) {y z : Space (m + 1)} (hz : |ver m z| ≤ 1) (hyz : 2 < ‖z - y‖) : dif Ψ s y z = 0 := by
  have hi := (scale_mem hS hs).1
  rw [dif_eq, kap_eq_zero (one_le_scale hi (far h h0 h1 hz hyz).le), kap_eq_zero (one_le_scale hi (by linarith)), mul_zero, sub_zero]

/-- The derivative in `z` of the difference. -/
theorem hasFDerivAt_dif (h : Near Ψ β) (s : ℝ) (y z : Space (m + 1)) : HasFDerivAt (dif Ψ s y)
    ((jac Ψ y * (kap1 (m + 1) (s⁻¹ ^ 2 * ‖Ψ z - Ψ y‖ ^ 2) * (s⁻¹ ^ 2 * 2))) • (innerSL ℝ (Ψ z - Ψ y)).comp (fderiv ℝ Ψ z) - (kap1 (m + 1) (s⁻¹ ^ 2 * ‖z - y‖ ^ 2) * (s⁻¹ ^ 2 * 2)) • innerSL ℝ (z - y)) z := by
  have e : dif Ψ s y = fun z => jac Ψ y * kap (m + 1) (s⁻¹ ^ 2 * ‖Ψ z - Ψ y‖ ^ 2) - kap (m + 1) (s⁻¹ ^ 2 * ‖z - y‖ ^ 2) := funext fun z => dif_eq Ψ s y z
  rw [e]
  have h1 : HasFDerivAt (fun z => ‖Ψ z - Ψ y‖ ^ 2) (2 • (innerSL ℝ (Ψ z - Ψ y)).comp (fderiv ℝ Ψ z)) z := ((h.diff z).hasFDerivAt.sub_const (Ψ y)).norm_sq
  have h2 : HasFDerivAt (fun z : Space (m + 1) => ‖z - y‖ ^ 2) (2 • (innerSL ℝ (z - y)).comp (ContinuousLinearMap.id ℝ _)) z := ((hasFDerivAt_id z).sub_const y).norm_sq
  have h3 := ((hasDerivAt_kap (d := m + 1) _).comp_hasFDerivAt z (h1.const_mul (s⁻¹ ^ 2))).const_mul (jac Ψ y)
  have h4 := (hasDerivAt_kap (d := m + 1) _).comp_hasFDerivAt z (h2.const_mul (s⁻¹ ^ 2))
  refine (h3.sub h4).congr_fderiv ?_
  ext x
  simp only [_root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_eq_mul, nsmul_eq_mul]
  push_cast; ring

theorem exists_dif_bound (m : ℕ) (S : ℝ) (hS : 1 < S) : ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ δ ≤ 1 / 100 ∧ ∀ (Ψ : Space (m + 1) → Space (m + 1)) (β : ℝ), 0 < β → β ≤ δ → Near Ψ β →
    ∀ s ∈ Ioo S⁻¹ 1, ∀ y z, |ver m z| ≤ 1 → |dif Ψ s y z| ≤ C * β ∧ ∀ z', |ver m z'| ≤ 1 → |dif Ψ s y z - dif Ψ s y z'| ≤ C * β * ‖z - z'‖ := by
  obtain ⟨J, δ, hJ, hδ, hδ1, H⟩ := exists_jac m
  have hc : 0 < Qg.cK (m + 1) := Qg.cK_pos
  set c := Qg.cK (m + 1)
  have hS0 : 0 < S := one_pos.trans hS
  have S2 : 0 ≤ S ^ 2 := sq_nonneg S
  refine ⟨J * c + 6000 * c * S ^ 2 + (2 * S ^ 2) * (24 * J * c + 1200 * c + 90000 * c * S ^ 2), δ, by positivity, hδ, hδ1, fun Ψ β h0 hle h s hs y => ?_⟩
  have h1 : β ≤ 1 / 100 := hle.trans hδ1
  have hj := (H Ψ β h0 hle h).1 y
  obtain ⟨i1, i2⟩ := scale_mem hS0 hs
  have p1 : 0 ≤ c * S ^ 2 * β := by positivity
  have p2 : 0 ≤ J * c * β := by positivity
  have p3 : 0 ≤ S ^ 2 * (J * c * β) := by positivity
  have p4 : 0 ≤ S ^ 2 * (c * β) := by positivity
  have p5 : 0 ≤ S ^ 2 * (c * S ^ 2 * β) := by positivity
  set i := s⁻¹ ^ 2 with hi
  have i0 : 0 ≤ i := by linarith
  have hq : ∀ z, |ver m z| ≤ 1 → ‖z - y‖ ≤ 2 → |i * ‖Ψ z - Ψ y‖ ^ 2 - i * ‖z - y‖ ^ 2| ≤ S ^ 2 * (1000 * β) := fun z hz hyz => by
    rw [← mul_sub, abs_mul, abs_of_nonneg i0]
    exact mul_le_mul i2 (sq_diff h h0.le h1 (by linarith [ver_of_near hz hyz]) (by linarith) (by linarith)) (abs_nonneg _) S2
  intro z hz
  constructor
  · rcases lt_or_ge 2 ‖z - y‖ with hyz | hyz
    · rw [dif_zero h h0.le h1 hS0 hs hz hyz, abs_zero]; positivity
    · have h2 := hq z hz hyz
      have h3 := abs_kap_sub_le (d := m + 1) (mul_nonneg i0 (sq_nonneg ‖z - y‖)) (mul_nonneg i0 (sq_nonneg ‖Ψ z - Ψ y‖))
      have h4 := abs_kap_le (d := m + 1) (mul_nonneg i0 (sq_nonneg ‖Ψ z - Ψ y‖))
      rw [dif_eq]
      set k := kap (m + 1) (i * ‖Ψ z - Ψ y‖ ^ 2)
      set k0 := kap (m + 1) (i * ‖z - y‖ ^ 2)
      have e : jac Ψ y * k - k0 = (jac Ψ y - 1) * k + (k - k0) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      have h5 : |(jac Ψ y - 1) * k| ≤ J * β * c := by rw [abs_mul]; exact mul_le_mul (hj (ver_of_near hz hyz)) h4 (abs_nonneg _) (by positivity)
      have h6 : |k - k0| ≤ 6 * c * (S ^ 2 * (1000 * β)) := h3.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      linarith
  · intro z' hz'
    refine (convex_strip (m := m) 1).norm_image_sub_le_of_norm_hasFDerivWithin_le (fun x _ => (hasFDerivAt_dif h s y x).hasFDerivWithinAt) (fun x hx => ?_) hz' hz
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    simp only [_root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, innerSL_apply_apply, Real.norm_eq_abs, ← hi]
    have hw := norm_nonneg w
    rcases lt_or_ge 2 ‖x - y‖ with hyz | hyz
    · rw [kap1_eq_zero (one_le_scale i1 (far h h0.le h1 hx hyz).le), kap1_eq_zero (one_le_scale i1 (by linarith))]
      simp only [zero_mul, mul_zero, sub_zero, abs_zero]; positivity
    · have h2 := hq x hx hyz
      have h3 := abs_kap1_sub_le (d := m + 1) (mul_nonneg i0 (sq_nonneg ‖x - y‖)) (mul_nonneg i0 (sq_nonneg ‖Ψ x - Ψ y‖))
      have h4 := abs_kap1_le (d := m + 1) (mul_nonneg i0 (sq_nonneg ‖Ψ x - Ψ y‖))
      have h5 := inner_diff h h0.le h1 (by linarith [ver_of_near hx hyz]) (by linarith [mem_ofPred_eq ▸ hx]) (show ‖x - y‖ ≤ 3 by linarith) w
      have h6 : |⟪x - y, w⟫| ≤ 2 * ‖w‖ := (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hyz hw)
      have hj' := hj (ver_of_near hx hyz)
      set k := kap1 (m + 1) (i * ‖Ψ x - Ψ y‖ ^ 2)
      set k0 := kap1 (m + 1) (i * ‖x - y‖ ^ 2)
      set P := ⟪Ψ x - Ψ y, fderiv ℝ Ψ x w⟫
      set P0 := ⟪x - y, w⟫
      have h7 : |P| ≤ 4 * ‖w‖ := by
        have h8 : 200 * β * ‖w‖ ≤ 2 * ‖w‖ := mul_le_mul_of_nonneg_right (by linarith) hw
        have := abs_sub_abs_le_abs_sub P P0
        linarith
      have h8 : |k - k0| ≤ 30 * c * (S ^ 2 * (1000 * β)) := h3.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      have t1 : |(jac Ψ y - 1) * k * P| ≤ J * β * (6 * c) * (4 * ‖w‖) := by
        rw [abs_mul, abs_mul]; exact mul_le_mul (mul_le_mul hj' h4 (abs_nonneg _) (by positivity)) h7 (abs_nonneg _) (by positivity)
      have t2 : |k * (P - P0)| ≤ 6 * c * (200 * β * ‖w‖) := by rw [abs_mul]; exact mul_le_mul h4 h5 (abs_nonneg _) (by positivity)
      have t3 : |(k - k0) * P0| ≤ 30 * c * (S ^ 2 * (1000 * β)) * (2 * ‖w‖) := by rw [abs_mul]; exact mul_le_mul h8 h6 (abs_nonneg _) (by positivity)
      have e : jac Ψ y * (k * (i * 2)) * P - k0 * (i * 2) * P0 = (i * 2) * ((jac Ψ y - 1) * k * P + k * (P - P0) + (k - k0) * P0) := by ring
      rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ i * 2)]
      have t4 : |(jac Ψ y - 1) * k * P + k * (P - P0) + (k - k0) * P0| ≤ (24 * J * c + 1200 * c + 60000 * c * S ^ 2) * β * ‖w‖ :=
        (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans (by linarith))
      refine (mul_le_mul (by linarith : i * 2 ≤ 2 * S ^ 2) t4 (abs_nonneg _) (by positivity)).trans ?_
      rw [← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by nlinarith) hw

theorem exists_dif_even (m : ℕ) (S : ℝ) (hS : 1 < S) : ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ δ ≤ 1 / 100 ∧ ∀ (Ψ : Space (m + 1) → Space (m + 1)) (β : ℝ), 0 < β → β ≤ δ → Near Ψ β →
    ∀ s ∈ Ioo S⁻¹ 1, ∀ (u v : Space m) (t : ℝ), |dif Ψ s (pt v t) (pt u 0) + dif Ψ s (pt v (-t)) (pt u 0)| ≤ C * (β * √β) := by
  obtain ⟨J, δ, hJ, hδ, hδ1, H⟩ := exists_jac m
  have hc : 0 < Qg.cK (m + 1) := Qg.cK_pos
  set c := Qg.cK (m + 1)
  have hS0 : 0 < S := one_pos.trans hS
  have S2 : 0 ≤ S ^ 2 := sq_nonneg S
  refine ⟨J * c + 12000 * J * c * S ^ 2 + 12000 * c * S ^ 2 + 60000000 * c * (S ^ 2) ^ 2, δ, by positivity, hδ, hδ1, fun Ψ β h0 hle h s hs u v t => ?_⟩
  have h1 : β ≤ 1 / 100 := hle.trans hδ1
  obtain ⟨i1, i2⟩ := scale_mem hS0 hs
  have hbs : β ^ 2 ≤ β * √β := by
    rw [sq]; exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (by nlinarith)) h0.le
  have v0 : |ver m (pt u 0)| ≤ 1 := by simp
  have n1 : ‖pt u 0 - pt v t‖ ^ 2 = ‖u - v‖ ^ 2 + t ^ 2 := by rw [pt_sub_pt, norm_pt_sq]; ring
  have n2 : ‖pt u 0 - pt v (-t)‖ ^ 2 = ‖u - v‖ ^ 2 + t ^ 2 := by rw [pt_sub_pt, norm_pt_sq]; ring
  have n3 : ‖pt u 0 - pt v (-t)‖ = ‖pt u 0 - pt v t‖ := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (n2.trans n1.symm)
  rcases lt_or_ge 2 ‖pt u 0 - pt v t‖ with hy | hy
  · rw [dif_zero h h0.le h1 hS0 hs v0 hy, dif_zero h h0.le h1 hS0 hs v0 (by rwa [n3]), add_zero, abs_zero]; positivity
  have hy' : ‖pt u 0 - pt v (-t)‖ ≤ 2 := by rwa [n3]
  have ht : |t| ≤ 3 := by have := ver_of_near v0 hy; rwa [ver_pt] at this
  have ht' : |-t| ≤ 3 := by rwa [abs_neg]
  have huv : ‖u - v‖ ≤ 3 := by
    have := (norm_hor_le (pt u 0 - pt v t)).trans hy
    rw [pt_sub_pt, hor_pt] at this; linarith
  have j1 := (H Ψ β h0 hle h).1 (pt v t) (by rwa [ver_pt])
  have j2 := (H Ψ β h0 hle h).1 (pt v (-t)) (by rwa [ver_pt])
  have j3 := (H Ψ β h0 hle h).2 v t ht
  have d1 := sq_diff h h0.le h1 (y := pt v t) (z := pt u 0) (by rw [ver_pt]; linarith) (by linarith) (by linarith)
  have d2 := sq_diff h h0.le h1 (y := pt v (-t)) (z := pt u 0) (by rw [ver_pt]; linarith) (by linarith) (by linarith)
  have d3 := sq_even h h0.le h1 huv ht
  rw [dif_eq, dif_eq, n1, n2]
  rw [n1] at d1
  rw [n2] at d2
  set i := s⁻¹ ^ 2
  have i0 : 0 ≤ i := by linarith
  set r := ‖u - v‖ ^ 2 + t ^ 2
  have hr : 0 ≤ r := by positivity
  set a := ‖Ψ (pt u 0) - Ψ (pt v t)‖ ^ 2
  set b := ‖Ψ (pt u 0) - Ψ (pt v (-t))‖ ^ 2
  have a0 : 0 ≤ i * a := mul_nonneg i0 (sq_nonneg _)
  have b0 : 0 ≤ i * b := mul_nonneg i0 (sq_nonneg _)
  have r0 : 0 ≤ i * r := mul_nonneg i0 hr
  have e1 : |i * a - i * r| ≤ S ^ 2 * (1000 * β) := by rw [← mul_sub, abs_mul, abs_of_nonneg i0]; exact mul_le_mul i2 d1 (abs_nonneg _) S2
  have e2 : |i * b - i * r| ≤ S ^ 2 * (1000 * β) := by rw [← mul_sub, abs_mul, abs_of_nonneg i0]; exact mul_le_mul i2 d2 (abs_nonneg _) S2
  have e3 : |i * a + i * b - 2 * (i * r)| ≤ S ^ 2 * (2000 * β ^ 2) := by
    have : i * a + i * b - 2 * (i * r) = i * (a + b - 2 * r) := by ring
    rw [this, abs_mul, abs_of_nonneg i0]; exact mul_le_mul i2 d3 (abs_nonneg _) S2
  have f1 := abs_kap_sub_le (d := m + 1) r0 a0
  have f2 := abs_kap_sub_le (d := m + 1) r0 b0
  have f3 := kap_taylor (d := m + 1) r0 a0
  have f4 := kap_taylor (d := m + 1) r0 b0
  have f5 := abs_kap1_le (d := m + 1) r0
  have f6 := abs_kap_le (d := m + 1) r0
  set ka := kap (m + 1) (i * a)
  set kb := kap (m + 1) (i * b)
  set k := kap (m + 1) (i * r)
  set k' := kap1 (m + 1) (i * r)
  set ja := jac Ψ (pt v t)
  set jb := jac Ψ (pt v (-t))
  have g1 : |ka - k| ≤ 6 * c * (S ^ 2 * (1000 * β)) := f1.trans (mul_le_mul_of_nonneg_left e1 (by positivity))
  have g2 : |kb - k| ≤ 6 * c * (S ^ 2 * (1000 * β)) := f2.trans (mul_le_mul_of_nonneg_left e2 (by positivity))
  have g3 : |ka - k - k' * (i * a - i * r)| ≤ 30 * c * (S ^ 2 * (1000 * β)) ^ 2 := f3.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) e1 2) (by positivity))
  have g4 : |kb - k - k' * (i * b - i * r)| ≤ 30 * c * (S ^ 2 * (1000 * β)) ^ 2 := f4.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) e2 2) (by positivity))
  have t1 : |(ja + jb - 2) * k| ≤ J * (β * √β) * c := by rw [abs_mul]; exact mul_le_mul j3 f6 (abs_nonneg _) (by positivity)
  have t2 : |(ja - 1) * (ka - k)| ≤ J * β * (6 * c * (S ^ 2 * (1000 * β))) := by rw [abs_mul]; exact mul_le_mul j1 g1 (abs_nonneg _) (by positivity)
  have t3 : |(jb - 1) * (kb - k)| ≤ J * β * (6 * c * (S ^ 2 * (1000 * β))) := by rw [abs_mul]; exact mul_le_mul j2 g2 (abs_nonneg _) (by positivity)
  have t4 : |k' * (i * a + i * b - 2 * (i * r))| ≤ 6 * c * (S ^ 2 * (2000 * β ^ 2)) := by rw [abs_mul]; exact mul_le_mul f5 e3 (abs_nonneg _) (by positivity)
  have e : ja * ka - k + (jb * kb - k) = (ja + jb - 2) * k + (ja - 1) * (ka - k) + (jb - 1) * (kb - k) + k' * (i * a + i * b - 2 * (i * r))
      + (ka - k - k' * (i * a - i * r)) + (kb - k - k' * (i * b - i * r)) := by ring
  have w1 : J * c * S ^ 2 * β ^ 2 ≤ J * c * S ^ 2 * (β * √β) := mul_le_mul_of_nonneg_left hbs (by positivity)
  have w2 : c * S ^ 2 * β ^ 2 ≤ c * S ^ 2 * (β * √β) := mul_le_mul_of_nonneg_left hbs (by positivity)
  have w3 : c * (S ^ 2) ^ 2 * β ^ 2 ≤ c * (S ^ 2) ^ 2 * (β * √β) := mul_le_mul_of_nonneg_left hbs (by positivity)
  rw [e]
  rw [abs_le] at t1 t2 t3 t4 g3 g4 ⊢
  constructor <;> linarith

end ThickPoints.Qk
