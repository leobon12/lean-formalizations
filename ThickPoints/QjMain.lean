import ThickPoints.QjTools

/-! # Step M10, part 2: the backward induction for `z_l(u) = Φ_l(lam⁻¹ z_(l+1)(lam u))` and the theorem `main_M10`. -/

set_option autoImplicit false
noncomputable section
open Filter Topology Set
open PositiveQMetric
open scoped RealInnerProductSpace

namespace ThickPoints.Qj
open ThickPoints.RT8

variable {m : ℕ}

/-- (a), one surface: `S^l X(v) = Ψ_l(z_l(lam^l v))`. -/
theorem zBack_surface {S lam : ℝ} (hlam : lam ≠ 0) {Ψ Φ : ℕ → Space (m + 1) → Space (m + 1)} (h0 : Ψ 0 = id)
    (hs : ∀ l, Ψ (l + 1) = next S lam (Ψ l) (Φ l)) (n : ℕ) (v : Space m) :
    ∀ l ≤ n, S ^ l • zBack Φ lam n 0 v = Ψ l (zBack Φ lam (n - l) l (lam ^ l • v))
  | 0, _ => by simp [h0]
  | l + 1, hl => by
    have ih := zBack_surface hlam h0 hs n v l (by omega)
    rw [pow_succ', mul_smul, ih, hs l, next, show n - l = (n - (l + 1)) + 1 by omega, zBack, smul_smul lam, ← pow_succ']

section Back
variable {D S lam η : ℝ} {Φ : ℕ → Space (m + 1) → Space (m + 1)}

/-- The numbers of the induction. -/
structure Num (D S lam η : ℝ) : Prop where
  D1 : 1 ≤ D
  η0 : 0 ≤ η
  small : 8 * D * η ≤ 1
  S1 : 64 * D ≤ S
  lam1 : S ≤ lam

namespace Num

theorem S64 (h : Num D S lam η) : 64 ≤ S := by linarith [h.D1, h.S1]
theorem lam0 (h : Num D S lam η) : 0 < lam := by linarith [h.S64, h.lam1]
theorem inv_le (h : Num D S lam η) : lam⁻¹ ≤ 64⁻¹ := inv_anti₀ (by norm_num) (h.S64.trans h.lam1)
theorem D_inv_le (h : Num D S lam η) : D * lam⁻¹ ≤ 64⁻¹ := by
  rw [← div_eq_mul_inv, div_le_iff₀ h.lam0]; linarith [h.S1, h.lam1]

end Num

theorem ver_smul_abs (hlam : 0 < lam) (y : Space (m + 1)) : |ver m (lam⁻¹ • y)| = lam⁻¹ * |ver m y| := by
  rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hlam)]

theorem hor_smul_sub (hlam : 0 < lam) (y : Space (m + 1)) (u : Space m) : ‖hor m (lam⁻¹ • y) - u‖ = lam⁻¹ * ‖hor m y - lam • u‖ := by
  have : hor m (lam⁻¹ • y) - u = lam⁻¹ • (hor m y - lam • u) := by rw [map_smul, smul_sub, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]
  rw [this, norm_smul, Real.norm_of_nonneg (inv_pos.2 hlam).le]

/-- (b): the size of the displacement. -/
theorem back_size (hN : Num D S lam η) (hΦ : ∀ l, Step D η (Φ l)) :
    ∀ k l u, |ver m (zBack Φ lam k l u)| ≤ 2 * D * η ∧ ‖hor m (zBack Φ lam k l u) - u‖ ≤ 2 * D * η ^ 2
  | 0, l, u => by
    have := hN.D1; have := hN.η0
    simp only [zBack, ver_pt, hor_pt, abs_zero, sub_self, norm_zero]
    constructor <;> positivity
  | k + 1, l, u => by
    obtain ⟨h1, h2⟩ := back_size hN hΦ k (l + 1) (lam • u)
    have hD := hN.D1; have hη := hN.η0; have hl := hN.lam0; have hi := hN.inv_le; have hDi := hN.D_inv_le
    have hi0 : 0 < lam⁻¹ := inv_pos.2 hl
    have hDη : 0 ≤ D * η := by positivity
    set y := zBack Φ lam k (l + 1) (lam • u)
    have hv : |ver m (lam⁻¹ • y)| ≤ 32⁻¹ * η := by
      rw [ver_smul_abs hl]
      nlinarith [mul_le_mul_of_nonneg_left h1 hi0.le, mul_le_mul_of_nonneg_right hDi hη]
    have hη1 : η ≤ 1 := by nlinarith [hN.small]
    have hv1 : |ver m (lam⁻¹ • y)| ≤ 1 := by linarith
    have hh : ‖hor m (lam⁻¹ • y) - u‖ ≤ 32⁻¹ * η ^ 2 := by
      rw [hor_smul_sub hl]
      nlinarith [mul_le_mul_of_nonneg_left h2 hi0.le, mul_le_mul_of_nonneg_right hDi (sq_nonneg η)]
    have s1 := (hΦ l).ver _ hv1
    have s2 := (hΦ l).hor _ hv1
    have hz : zBack Φ lam (k + 1) l u = Φ l (lam⁻¹ • y) := rfl
    rw [hz]
    constructor
    · have := abs_add_le (ver m (Φ l (lam⁻¹ • y)) - ver m (lam⁻¹ • y)) (ver m (lam⁻¹ • y))
      rw [sub_add_cancel] at this
      nlinarith
    · have := norm_add_le (hor m (Φ l (lam⁻¹ • y)) - hor m (lam⁻¹ • y)) (hor m (lam⁻¹ • y) - u)
      rw [sub_add_sub_cancel] at this
      nlinarith [mul_le_mul_of_nonneg_left hv hDη, mul_le_mul_of_nonneg_right hD (sq_nonneg η)]

/-- The point `lam⁻¹ z_(l+1)(lam u)` stays in the slab. -/
theorem back_slab (hN : Num D S lam η) (hΦ : ∀ l, Step D η (Φ l)) (k l : ℕ) (u : Space m) : |ver m (lam⁻¹ • zBack Φ lam k l u)| ≤ 1 := by
  rw [ver_smul_abs hN.lam0]
  have h1 := (back_size hN hΦ k l u).1
  have := hN.small; have := hN.inv_le
  nlinarith [mul_le_mul this (h1.trans (by linarith : 2 * D * η ≤ 1)) (abs_nonneg _) (by norm_num)]

/-- (d): Lipschitz constant. -/
theorem back_lip (hN : Num D S lam η) (hΦ : ∀ l, Step D η (Φ l)) :
    ∀ k l v v', ‖zBack Φ lam k l v - zBack Φ lam k l v'‖ ≤ 2 ^ k * ‖v - v'‖
  | 0, l, v, v' => by simpa [zBack] using norm_pt_zero_sub v v'
  | k + 1, l, v, v' => by
    have ih := back_lip hN hΦ k (l + 1) (lam • v) (lam • v')
    have hl := hN.lam0
    set y := zBack Φ lam k (l + 1) (lam • v) with hy
    set y' := zBack Φ lam k (l + 1) (lam • v') with hy'
    have hd : ‖lam⁻¹ • y - lam⁻¹ • y'‖ ≤ 2 ^ k * ‖v - v'‖ := by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_pos.2 hl).le, inv_mul_le_iff₀ hl]
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hl.le] at ih
      linarith
    have s := (hΦ l).lip _ _ (back_slab hN hΦ k (l + 1) (lam • v)) (back_slab hN hΦ k (l + 1) (lam • v'))
    rw [← hy, ← hy'] at s
    have hDη : D * η ≤ 1 := by nlinarith [hN.small, hN.D1, hN.η0]
    have e : zBack Φ lam (k + 1) l v - zBack Φ lam (k + 1) l v'
        = ((Φ l (lam⁻¹ • y) - lam⁻¹ • y) - (Φ l (lam⁻¹ • y') - lam⁻¹ • y')) + (lam⁻¹ • y - lam⁻¹ • y') := by
      change Φ l (lam⁻¹ • y) - Φ l (lam⁻¹ • y') = _
      abel
    rw [e, pow_succ]
    refine (norm_add_le _ _).trans ?_
    nlinarith [mul_le_mul_of_nonneg_right hDη (norm_nonneg (lam⁻¹ • y - lam⁻¹ • y'))]

/-- The displacement is small. -/
theorem back_disp (hN : Num D S lam η) (hΦ : ∀ l, Step D η (Φ l)) (k l : ℕ) (u : Space m) : ‖zBack Φ lam k l u - pt u 0‖ ≤ 4 * D * η := by
  obtain ⟨h1, h2⟩ := back_size hN hΦ k l u
  refine (norm_le_split _).trans ?_
  rw [map_sub, map_sub, hor_pt, ver_pt, sub_zero]
  have := hN.small; have := hN.D1; have := hN.η0
  nlinarith [mul_nonneg (by linarith : 0 ≤ D) this]

/-- (c): Hölder constant of the displacement. -/
theorem back_holder (hN : Num D S lam η) (hΦ : ∀ l, Step D η (Φ l)) :
    ∀ k l u u', ‖(zBack Φ lam k l u - pt u 0) - (zBack Φ lam k l u' - pt u' 0)‖ ≤ 8 * D * η * √‖u - u'‖
  | 0, l, u, u' => by
    have := hN.D1; have := hN.η0
    simp only [zBack, sub_self, norm_zero]; positivity
  | k + 1, l, u, u' => by
    have hD := hN.D1; have hη := hN.η0; have hl := hN.lam0
    have hDη : 0 ≤ D * η := by positivity
    rcases le_total 1 ‖u - u'‖ with h | h
    · have h1 := back_disp hN hΦ (k + 1) l u
      have h2 := back_disp hN hΦ (k + 1) l u'
      have h3 : 1 ≤ √‖u - u'‖ := Real.one_le_sqrt.2 h
      refine (norm_sub_le _ _).trans ?_
      nlinarith
    · have ih := back_holder hN hΦ k (l + 1) (lam • u) (lam • u')
      set y := zBack Φ lam k (l + 1) (lam • u) with hy
      set y' := zBack Φ lam k (l + 1) (lam • u') with hy'
      set r := √‖u - u'‖ with hr
      have hr0 : 0 ≤ r := Real.sqrt_nonneg _
      have hrr : ‖u - u'‖ ≤ r := by
        have h1 : r ^ 2 = ‖u - u'‖ := Real.sq_sqrt (norm_nonneg _)
        have h2 : r ≤ 1 := Real.sqrt_le_one.2 h
        nlinarith
      have hsl : lam⁻¹ * √lam ≤ 8⁻¹ := by
        have h8 : 8 ≤ √lam := Real.le_sqrt_of_sq_le (by linarith [hN.S64, hN.lam1])
        rw [inv_mul_le_iff₀ hl]
        nlinarith [Real.sq_sqrt hl.le]
      have hb : ‖(lam⁻¹ • y - pt u 0) - (lam⁻¹ • y' - pt u' 0)‖ ≤ D * η * r := by
        have e : (lam⁻¹ • y - pt u 0) - (lam⁻¹ • y' - pt u' 0) = lam⁻¹ • ((y - pt (lam • u) 0) - (y' - pt (lam • u') 0)) := by
          rw [smul_sub, smul_sub, smul_sub, smul_pt_zero hl.ne', smul_pt_zero hl.ne']
        rw [e, norm_smul, Real.norm_of_nonneg (inv_pos.2 hl).le]
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg hl.le, Real.sqrt_mul hl.le, ← hr] at ih
        calc _ ≤ lam⁻¹ * (8 * D * η * (√lam * r)) := mul_le_mul_of_nonneg_left ih (inv_pos.2 hl).le
          _ = (lam⁻¹ * √lam) * (8 * (D * η * r)) := by ring
          _ ≤ 8⁻¹ * (8 * (D * η * r)) := mul_le_mul_of_nonneg_right hsl (by positivity)
          _ = _ := by ring
      have s := (hΦ l).lip _ _ (back_slab hN hΦ k (l + 1) (lam • u)) (back_slab hN hΦ k (l + 1) (lam • u'))
      rw [← hy, ← hy'] at s
      have hd : ‖lam⁻¹ • y - lam⁻¹ • y'‖ ≤ 2 * r := by
        have e : lam⁻¹ • y - lam⁻¹ • y' = ((lam⁻¹ • y - pt u 0) - (lam⁻¹ • y' - pt u' 0)) + (pt u 0 - pt u' 0) := by abel
        rw [e]
        refine (norm_add_le _ _).trans ?_
        have h1 := norm_pt_zero_sub u u'
        have h2 : D * η * r ≤ 1 * r := mul_le_mul_of_nonneg_right (by nlinarith [hN.small]) hr0
        linarith
      have e : (zBack Φ lam (k + 1) l u - pt u 0) - (zBack Φ lam (k + 1) l u' - pt u' 0)
          = ((Φ l (lam⁻¹ • y) - lam⁻¹ • y) - (Φ l (lam⁻¹ • y') - lam⁻¹ • y')) + ((lam⁻¹ • y - pt u 0) - (lam⁻¹ • y' - pt u' 0)) := by
        change (Φ l (lam⁻¹ • y) - pt u 0) - (Φ l (lam⁻¹ • y') - pt u' 0) = _
        abel
      rw [e]
      refine (norm_add_le _ _).trans ?_
      nlinarith [mul_le_mul_of_nonneg_left hd hDη, mul_nonneg hDη hr0]

/-- The height before the next correction: after `j` steps with vertical motion at most `θ` it is at most `2θ + 2Dη/S^j`. -/
theorem back_height (hN : Num D S lam η) (hΦ : ∀ l, Step D η (Φ l)) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∀ j k l, (∀ i < j, ∀ y, |ver m y| ≤ 1 → |ver m (Φ (l + i) y) - ver m y| ≤ θ) → ∀ u, |ver m (zBack Φ lam k l u)| ≤ 2 * θ + 2 * D * η / S ^ j
  | 0, k, l, _, u => by
    have := (back_size hN hΦ k l u).1
    simp only [pow_zero, div_one]; linarith
  | j + 1, 0, l, _, u => by
    have := hN.D1; have := hN.η0; have := hN.S64
    simp only [zBack, ver_pt, abs_zero]; positivity
  | j + 1, k + 1, l, h, u => by
    have ih := back_height hN hΦ hθ j k (l + 1) (fun i hi y hy => by
      have := h (i + 1) (by omega) y hy
      rwa [show l + (i + 1) = l + 1 + i by omega] at this) (lam • u)
    have hs := h 0 (by omega) _ (back_slab hN hΦ k (l + 1) (lam • u))
    have hS := hN.S64; have hD := hN.D1; have hη := hN.η0
    set y := zBack Φ lam k (l + 1) (lam • u)
    have hv : |ver m (lam⁻¹ • y)| ≤ S⁻¹ * (2 * θ + 2 * D * η / S ^ j) := by
      rw [ver_smul_abs hN.lam0]
      exact mul_le_mul (inv_anti₀ (by linarith) hN.lam1) ih (abs_nonneg _) (by positivity)
    have hi : S⁻¹ ≤ 64⁻¹ := inv_anti₀ (by norm_num) hS
    have e : S⁻¹ * (2 * θ + 2 * D * η / S ^ j) = S⁻¹ * (2 * θ) + 2 * D * η / S ^ (j + 1) := by
      rw [mul_add, pow_succ]; congr 1; field_simp
    have := abs_add_le (ver m (Φ (l + 0) (lam⁻¹ • y)) - ver m (lam⁻¹ • y)) (ver m (lam⁻¹ • y))
    rw [sub_add_cancel] at this
    change |ver m (Φ l (lam⁻¹ • y))| ≤ _
    rw [add_zero] at this hs
    nlinarith [mul_le_mul_of_nonneg_right hi (by linarith : 0 ≤ 2 * θ)]

end Back

/-- Every motion of a `Surf` is a small motion. -/
theorem surf_step {C S lam θ η CY : ℝ} {K g : ℕ} {Y : ℕ → Space m → ℝ} {Ψ Φ : ℕ → Space (m + 1) → Space (m + 1)} (hC : 1 ≤ C) (hθ : 0 < θ)
    (hη1 : η ≤ 1) (hY : Admissible CY Y) (hCY : CY * θ ≤ η) (hη : 0 ≤ η) (h : Surf S lam θ η C K g Y Ψ Φ) (l : ℕ) : Step (8 * C) η (Φ l) := by
  have hC0 : 0 ≤ C := by linarith
  have z1 : 0 ≤ C * η := by positivity
  have z2 : 0 ≤ C * η ^ 2 := by positivity
  by_cases hr : IsReveal K g l
  · rw [h.reveal l hr]
    refine step_move hC0 hη hη1 ⟨ck_mono (ck_smul hθ.le (hY l).1) ?_, ck_const_zero z2, ck_const_zero z2, ck_const_zero z2⟩
    nlinarith
  · by_cases hc : IsCorr K l
    · obtain ⟨w, τ, γ, κ, hb, e⟩ := h.corr l hc
      rw [e]; exact step_move hC0 hη hη1 hb
    · rw [h.idle l hr hc, ← move_zero]
      exact step_move hC0 hη hη1 ⟨ck_const_zero z1, ck_const_zero z2, ck_const_zero z2, ck_const_zero z2⟩

/-- The vertical motion at a reveal. -/
theorem ver_reveal (θ : ℝ) (Y : Space m → ℝ) {y : Space (m + 1)} (hy : |ver m y| ≤ 1) :
    ver m (move (fun u => θ * Y u) 0 0 0 y) = ver m y + θ * Y (hor m y) := by
  rw [ver_move _ _ _ _ hy]; simp

/-- At steps which are no corrections the vertical motion is at most `θ`. -/
theorem surf_vert {C S lam θ η CY : ℝ} {K g : ℕ} {Y : ℕ → Space m → ℝ} {Ψ Φ : ℕ → Space (m + 1) → Space (m + 1)} (hθ : 0 < θ) (hY : Admissible CY Y)
    (h : Surf S lam θ η C K g Y Ψ Φ) {l : ℕ} (hc : ¬ IsCorr K l) (y : Space (m + 1)) (hy : |ver m y| ≤ 1) : |ver m (Φ l y) - ver m y| ≤ θ := by
  by_cases hr : IsReveal K g l
  · rw [h.reveal l hr, ver_reveal θ (Y l) hy, add_sub_cancel_left, abs_mul, abs_of_pos hθ]
    exact mul_le_of_le_one_right hθ.le ((hY l).2 _)
  · rw [h.idle l hr hc]; simpa using hθ.le

/-- After a reveal there are `g` steps without a correction. -/
theorem no_corr {K g l i : ℕ} (hr : IsReveal K g l) (hi : i < g) : ¬ IsCorr K (l + 1 + i) := by
  unfold IsReveal at hr
  unfold IsCorr
  have h1 : (l + 1 + i) % K = l % K + (1 + i) := by
    rw [add_assoc, Nat.add_mod, Nat.mod_eq_of_lt (show 1 + i < K by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- M10 with explicit constants `C₁ = 64 C`, `S₁ = 512 C`; no upper bound of `lam`, no condition `1 ≤ m`. -/
theorem M10_explicit {C S lam θ η CY : ℝ} {K g : ℕ} {Y : ℕ → Space m → ℝ} {Ψ Φ : ℕ → Space (m + 1) → Space (m + 1)} (n : ℕ) (hC : 1 ≤ C)
    (hS : 512 * C ≤ S) (hSl : S ≤ lam) (hθ : 0 < θ) (hCY1 : 1 ≤ CY) (hCY : CY * θ ≤ η) (hsm : 64 * C * CY * η ≤ 1) (hg : 64 * C * η ≤ S ^ g * θ)
    (hY : Admissible CY Y) (h : Surf S lam θ η C K g Y Ψ Φ) :
    (∀ v v', ‖zBack Φ lam n 0 v - zBack Φ lam n 0 v'‖ ≤ 2 ^ n * ‖v - v'‖) ∧
      ∀ l ≤ n, (∀ v, S ^ l • zBack Φ lam n 0 v = Ψ l (zBack Φ lam (n - l) l (lam ^ l • v))) ∧ (∀ u, Small (64 * C) η (zBack Φ lam (n - l) l u - pt u 0)) ∧
        (∀ u u', ‖(zBack Φ lam (n - l) l u - pt u 0) - (zBack Φ lam (n - l) l u' - pt u' 0)‖ ≤ 64 * C * η * √‖u - u'‖) ∧
        (l < n → IsReveal K g l → ∀ u, |ver m (zBack Φ lam (n - l) l u) - θ * Y l u| ≤ θ / 8) := by
  have hθη : θ ≤ η := by nlinarith
  have hη : 0 ≤ η := hθ.le.trans hθη
  have hCη : 0 ≤ C * η := by positivity
  have hsm' : 64 * C * η ≤ 1 := by nlinarith
  have hη1 : η ≤ 1 := by nlinarith
  have hN : Num (8 * C) S lam η := ⟨by linarith, hη, by linarith, by linarith, hSl⟩
  have hΦ : ∀ l, Step (8 * C) η (Φ l) := surf_step hC hθ hη1 hY hCY hη h
  refine ⟨back_lip hN hΦ n 0, fun l hl => ⟨fun v => zBack_surface hN.lam0.ne' h.zero h.succ n v l hl, fun u => ?_, fun u u' => ?_, fun hln hr u => ?_⟩⟩
  · obtain ⟨h1, h2⟩ := back_size hN hΦ (n - l) l u
    constructor
    · rw [map_sub, ver_pt, sub_zero]; linarith
    · rw [map_sub, hor_pt]; nlinarith [mul_nonneg hCη hη]
  · exact (back_holder hN hΦ (n - l) l u u').trans_eq (by ring)
  · obtain ⟨k, hk⟩ : ∃ k, n - l = k + 1 := ⟨n - l - 1, by omega⟩
    rw [hk]
    set y := zBack Φ lam k (l + 1) (lam • u) with hy
    have hsl : |ver m (lam⁻¹ • y)| ≤ 1 := back_slab hN hΦ k (l + 1) (lam • u)
    change |ver m (Φ l (lam⁻¹ • y)) - θ * Y l u| ≤ θ / 8
    rw [h.reveal l hr, ver_reveal θ (Y l) hsl]
    have hi := hN.inv_le
    have hi0 : 0 < lam⁻¹ := inv_pos.2 hN.lam0
    have hSg : 0 < S ^ g := pow_pos (by linarith) g
    have b1 : |ver m y| ≤ 3 * θ := by
      have h1 := back_height hN hΦ hθ.le g k (l + 1) (fun i hi => surf_vert hθ hY h (no_corr hr hi)) (lam • u)
      have h2 : 2 * (8 * C) * η / S ^ g ≤ θ := by
        rw [div_le_iff₀ hSg]; nlinarith
      linarith
    have b2 : |ver m (lam⁻¹ • y)| ≤ 64⁻¹ * (3 * θ) := by
      rw [ver_smul_abs hN.lam0]; exact mul_le_mul hi b1 (abs_nonneg _) (by norm_num)
    have b3 : |Y l (hor m (lam⁻¹ • y)) - Y l u| ≤ 64⁻¹ := by
      rw [← Real.norm_eq_abs]
      refine (ck_lip (by norm_num) (hY l).1 _ _).trans ?_
      rw [hor_smul_sub hN.lam0]
      have h2 := (back_size hN hΦ k (l + 1) (lam • u)).2
      have h3 : CY * ‖hor m y - lam • u‖ ≤ 1 := by
        have : CY * (2 * (8 * C) * η ^ 2) ≤ 1 := by
          have e : CY * (2 * (8 * C) * η ^ 2) = 4⁻¹ * (64 * C * CY * η) * η := by ring
          rw [e]; nlinarith
        exact (mul_le_mul_of_nonneg_left h2 (by linarith)).trans this
      nlinarith [mul_le_mul hi h3 (by positivity) (by norm_num)]
    have e : ver m (lam⁻¹ • y) + θ * Y l (hor m (lam⁻¹ • y)) - θ * Y l u = ver m (lam⁻¹ • y) + θ * (Y l (hor m (lam⁻¹ • y)) - Y l u) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hθ]
    nlinarith [mul_le_mul_of_nonneg_left b3 hθ.le]

/-- Step M10. -/
theorem main_M10 : RT8.StM10 := by
  intro m C _ hC
  refine ⟨64 * C, 512 * C, by linarith, by linarith, ?_⟩
  intro S lam θ η CY K g n Y Ψ Φ hS hSl _ hθ hCY1 hCY hsm _ hg hY h
  exact M10_explicit n hC hS hSl hθ hCY1 hCY hsm hg hY h

end ThickPoints.Qj
