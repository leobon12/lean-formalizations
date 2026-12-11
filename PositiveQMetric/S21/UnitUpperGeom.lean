import PositiveQMetric.S21.UnitUpper

/-!
# SV-21.9: the upper unit range with geometric nested annuli

`s21_unit_upper_of_occupation` for the geometric radii `3r·λ^{N-k}` (`λ = outerRatio`):
if both endpoints are at cubical distance `≥ 3r·λ^{N+1}` from the label site and at
least `m` of the `N` annuli carry the canonical all-arm event, then
`a·s_r(z) ≤ q^m L`, `q = ε/(C−α+ε)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open S15

theorem s21_not_mem_obox_of_le {d : ℕ} {z y : Space d} {s : ℝ} (hs : 0 < s)
    (h : s ≤ cubicalRadius (y - z)) : y ∉ HigherDimLFPP.DGZ.obox z s := by
  intro hy
  have hlt : cubicalRadius (y - z) < s := by
    unfold cubicalRadius
    rw [pi_norm_lt_iff hs]
    intro i
    have := hy i
    simpa [Real.norm_eq_abs] using this
  linarith

/-- **Upper unit range with geometric nested annuli.** -/
theorem s21_unit_upper_geometric {d : ℕ} (D E : ExtMetric (Space d))
    (K : Set (Space d)) (P : ℝ → K) {L C α ε lam τ r a sz : ℝ}
    (hC : 0 < C) (hα : α < C) (hε : 0 ≤ ε) (hlam : 1 ≤ lam) (hr : 0 < r)
    (hCE : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y))
    (hP : D.IsCurve (fun t => (P t : Space d)) 0 L)
    (hunit : HasUnitSpeedOn (D.pt ∘ fun t => (P t : Space d)) (Icc 0 L))
    (hambient : ContinuousOn (fun t => (P t : Space d)) (Icc 0 L))
    (hτ : τ ∈ Icc 0 L)
    (hgood : τ ∉ s21_badTimes E K P L
      (fun _ hx _ hy => s21_subarc_internal_ne_top D E K P hC hCE hP hunit hx hy) C α)
    (z : Space d) (hτin : cubicalRadius ((P τ : Space d) - z) ≤ r / 2) (N : ℕ)
    (good : ℕ → Bool) (buffer : ℕ → Set (Space d))
    (hsuccess : ∀ k, good k → AllArmAnnulus E
      (HigherDimLFPP.DGZ.cbox z (3 * r * lam ^ ((N : ℤ) - k)))
      (HigherDimLFPP.DGZ.obox z (lam * (3 * r * lam ^ ((N : ℤ) - k)))) (buffer k) K (ε / C))
    (hfar0 : 3 * r * lam ^ (N + 1) ≤ cubicalRadius ((P 0 : Space d) - z))
    (hfarL : 3 * r * lam ^ (N + 1) ≤ cubicalRadius ((P L : Space d) - z))
    (hcross : ∀ x y : Space d, cubicalRadius (x - z) ≤ r / 2 → 3 * r ≤ cubicalRadius (y - z) →
      ENNReal.ofReal (a * sz) ≤ D (x, y))
    (m : ℕ) (hm : m ≤ ((Finset.range N).filter (fun k => good k)).card) :
    a * sz ≤ (ε / (C - α + ε)) ^ m * L := by
  have hlam0 : 0 < lam := lt_of_lt_of_le one_pos hlam
  set radius : ℕ → ℝ := fun k => 3 * r * lam ^ ((N : ℤ) - k) with hradius
  have hrad0 : ∀ k, 0 < radius k := fun k => by
    simp only [hradius]; exact mul_pos (by positivity) (zpow_pos hlam0 _)
  have hnested : ∀ k, lam * radius (k + 1) ≤ radius k := by
    intro k
    simp only [hradius]
    have : lam * lam ^ ((N : ℤ) - ((k + 1 : ℕ) : ℤ)) = lam ^ ((N : ℤ) - k) := by
      rw [← zpow_one_add₀ hlam0.ne']; congr 1; push_cast; ring
    calc lam * (3 * r * lam ^ ((N : ℤ) - ((k + 1 : ℕ) : ℤ)))
        = 3 * r * (lam * lam ^ ((N : ℤ) - ((k + 1 : ℕ) : ℤ))) := by ring
      _ = 3 * r * lam ^ ((N : ℤ) - k) := by rw [this]
      _ ≤ _ := le_rfl
  have hle0 : ∀ k, lam * radius k ≤ 3 * r * lam ^ (N + 1) := by
    intro k
    simp only [hradius]
    have h1 : lam ^ ((N : ℤ) - k) ≤ lam ^ (N : ℤ) :=
      zpow_le_zpow_right₀ hlam (by omega)
    have h2 : lam * lam ^ (N : ℤ) = lam ^ (N + 1) := by
      rw [zpow_natCast, pow_succ, mul_comm]
    calc lam * (3 * r * lam ^ ((N : ℤ) - k)) = 3 * r * (lam * lam ^ ((N : ℤ) - k)) := by ring
      _ ≤ 3 * r * (lam * lam ^ (N : ℤ)) := by gcongr
      _ = 3 * r * lam ^ (N + 1) := by rw [h2]
  have hendpoints : ∀ k, (P 0 : Space d) ∉ HigherDimLFPP.DGZ.obox z (lam * radius k) ∧
      (P L : Space d) ∉ HigherDimLFPP.DGZ.obox z (lam * radius k) := fun k =>
    ⟨s21_not_mem_obox_of_le (mul_pos hlam0 (hrad0 k)) ((hle0 k).trans hfar0),
      s21_not_mem_obox_of_le (mul_pos hlam0 (hrad0 k)) ((hle0 k).trans hfarL)⟩
  have hinner : radius (0 + N) = 3 * r := by
    simp only [hradius, zero_add, sub_self, zpow_zero, mul_one]
  have h := s21_unit_upper_of_occupation D E K P hC hα hε hlam hr hCE hP hunit hambient hτ hgood
    z hτin radius (fun k => (hrad0 k).le) hnested good buffer
    (fun k hk => by simpa [hradius] using hsuccess k hk) hendpoints 0 N hinner hcross
  simp only [zero_add] at h
  have hq0 : 0 ≤ ε / (C - α + ε) := div_nonneg hε (by linarith)
  have hq1 : ε / (C - α + ε) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have hL : 0 ≤ L := hP.1
  refine h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq0 hq1 hm) hL)

end PositiveQMetric

#print axioms PositiveQMetric.s21_unit_upper_geometric

namespace PositiveQMetric

/-- **The power gain of a success fraction `≥ 1/2`**: with `N = ⌊log_λ X⌋₊ − 1` nested
annuli (so `λ^{N+1} ≤ X`) and `m ≥ N/2` successes, `q^m ≤ q⁻¹ X^{-θ}`,
`θ = log q⁻¹ / (2 log λ)`. -/
theorem s21_pow_le_of_count {q lam X : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (hlam : 1 < lam)
    (hX : lam ≤ X) (m : ℕ)
    (hm : (((⌊Real.logb lam X⌋₊ - 1 : ℕ) : ℝ)) / 2 ≤ m) :
    q ^ m ≤ q⁻¹ * X ^ (-(Real.log q⁻¹ / (2 * Real.log lam))) := by
  have hl : 0 < Real.log lam := Real.log_pos hlam
  have hX0 : 0 < X := lt_of_lt_of_le (by linarith) hX
  set x := Real.logb lam X with hx
  have hx1 : 1 ≤ x := by
    rw [hx, Real.le_logb_iff_rpow_le hlam hX0, Real.rpow_one]; exact hX
  have hfl1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx1)
  have hN : x - 2 ≤ (((⌊x⌋₊ - 1 : ℕ) : ℝ)) := by
    rw [Nat.cast_sub hfl1]
    have := Nat.lt_floor_add_one x
    push_cast; linarith
  have hlq : Real.log q ≤ 0 := Real.log_nonpos hq0.le hq1
  have hlqi : Real.log q⁻¹ = -Real.log q := Real.log_inv q
  -- `q^m = exp(m log q) ≤ exp(((x-2)/2) log q)`
  have h1 : q ^ m = Real.exp (m * Real.log q) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq0, mul_comm]
  have h2 : (m : ℝ) * Real.log q ≤ (x - 2) / 2 * Real.log q := by
    apply mul_le_mul_of_nonpos_right _ hlq
    linarith
  have h3 : (x - 2) / 2 * Real.log q =
      Real.log q⁻¹ + (-(Real.log q⁻¹ / (2 * Real.log lam))) * Real.log X := by
    rw [hx, Real.logb, hlqi]
    field_simp
    ring
  rw [h1]
  calc Real.exp (m * Real.log q) ≤ Real.exp ((x - 2) / 2 * Real.log q) := Real.exp_le_exp.mpr h2
    _ = Real.exp (Real.log q⁻¹) * Real.exp ((-(Real.log q⁻¹ / (2 * Real.log lam))) * Real.log X) := by
        rw [h3, Real.exp_add]
    _ = q⁻¹ * X ^ (-(Real.log q⁻¹ / (2 * Real.log lam))) := by
        rw [Real.exp_log (inv_pos.mpr hq0), Real.rpow_def_of_pos hX0, mul_comm (Real.log X)]

end PositiveQMetric

#print axioms PositiveQMetric.s21_pow_le_of_count

namespace PositiveQMetric

open S15

/-- **SV-21.9's upper unit range** (deterministic, on the canonical all-arm events):
if both endpoints are at cubical distance `≥ ρ'` from the label site, `3rλ ≤ ρ'`, and at least
half of the `N = ⌊log_λ(ρ'/3r)⌋₊ − 1` geometric annuli between `3r` and `ρ'/λ` carry the
all-arm event, then `a·s_r(z) ≤ L q⁻¹ (ρ'/3r)^{-θ}`, `q = ε/(C−α+ε)`,
`θ = log q⁻¹/(2 log λ)`. -/
theorem s21_unit_upper_power {d : ℕ} (D E : ExtMetric (Space d))
    (K : Set (Space d)) (P : ℝ → K) {L C α ε lam τ r a sz ρ' : ℝ}
    (hC : 0 < C) (hα : α < C) (hε : 0 < ε) (hlam : 1 < lam) (hr : 0 < r)
    (hCE : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y))
    (hP : D.IsCurve (fun t => (P t : Space d)) 0 L)
    (hunit : HasUnitSpeedOn (D.pt ∘ fun t => (P t : Space d)) (Icc 0 L))
    (hambient : ContinuousOn (fun t => (P t : Space d)) (Icc 0 L))
    (hτ : τ ∈ Icc 0 L)
    (hgood : τ ∉ s21_badTimes E K P L
      (fun _ hx _ hy => s21_subarc_internal_ne_top D E K P hC hCE hP hunit hx hy) C α)
    (z : Space d) (hτin : cubicalRadius ((P τ : Space d) - z) ≤ r / 2)
    (hρ' : 3 * r * lam ≤ ρ')
    (hfar0 : ρ' ≤ cubicalRadius ((P 0 : Space d) - z))
    (hfarL : ρ' ≤ cubicalRadius ((P L : Space d) - z))
    (good : ℕ → Bool) (buffer : ℕ → Set (Space d))
    (hsuccess : ∀ k, good k → AllArmAnnulus E
      (HigherDimLFPP.DGZ.cbox z (3 * r * lam ^ (((⌊Real.logb lam (ρ' / (3 * r))⌋₊ - 1 : ℕ) : ℤ) - k)))
      (HigherDimLFPP.DGZ.obox z (lam * (3 * r *
        lam ^ (((⌊Real.logb lam (ρ' / (3 * r))⌋₊ - 1 : ℕ) : ℤ) - k)))) (buffer k) K (ε / C))
    (hcross : ∀ x y : Space d, cubicalRadius (x - z) ≤ r / 2 → 3 * r ≤ cubicalRadius (y - z) →
      ENNReal.ofReal (a * sz) ≤ D (x, y))
    (hdens : (((⌊Real.logb lam (ρ' / (3 * r))⌋₊ - 1 : ℕ) : ℝ)) / 2 ≤
      (((Finset.range (⌊Real.logb lam (ρ' / (3 * r))⌋₊ - 1)).filter (fun k => good k)).card : ℝ)) :
    a * sz ≤ L * ((ε / (C - α + ε))⁻¹ *
      (ρ' / (3 * r)) ^ (-(Real.log (ε / (C - α + ε))⁻¹ / (2 * Real.log lam)))) := by
  set X := ρ' / (3 * r) with hX
  set N := ⌊Real.logb lam X⌋₊ - 1 with hN
  have hlam0 : 0 < lam := by linarith
  have hXl : lam ≤ X := by rw [hX, le_div_iff₀ (by positivity)]; linarith
  have hX0 : 0 < X := lt_of_lt_of_le hlam0 hXl
  have hx1 : 1 ≤ Real.logb lam X := by
    rw [Real.le_logb_iff_rpow_le hlam hX0, Real.rpow_one]; exact hXl
  have hfl1 : 1 ≤ ⌊Real.logb lam X⌋₊ := Nat.le_floor (by exact_mod_cast hx1)
  have hN1 : N + 1 = ⌊Real.logb lam X⌋₊ := by rw [hN]; omega
  have hpowX : lam ^ (N + 1) ≤ X := by
    rw [hN1, ← Real.rpow_natCast]
    calc lam ^ ((⌊Real.logb lam X⌋₊ : ℕ) : ℝ) ≤ lam ^ (Real.logb lam X) :=
          Real.rpow_le_rpow_of_exponent_le hlam.le (Nat.floor_le (by linarith))
      _ = X := Real.rpow_logb hlam0 (by linarith) hX0
  have hfar : 3 * r * lam ^ (N + 1) ≤ ρ' := by
    have := mul_le_mul_of_nonneg_left hpowX (by positivity : (0 : ℝ) ≤ 3 * r)
    rwa [hX, mul_div_cancel₀ _ (by positivity)] at this
  set m := ((Finset.range N).filter (fun k => good k)).card with hm
  have h := s21_unit_upper_geometric D E K P hC hα hε.le hlam.le hr hCE hP hunit hambient hτ hgood
    z hτin N good buffer hsuccess (hfar.trans hfar0) (hfar.trans hfarL) hcross m le_rfl
  have hq0 : 0 < ε / (C - α + ε) := div_pos hε (by linarith)
  have hq1 : ε / (C - α + ε) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hpow := s21_pow_le_of_count hq0 hq1 hlam hXl m hdens
  have hL : 0 ≤ L := hP.1
  calc a * sz ≤ (ε / (C - α + ε)) ^ m * L := h
    _ ≤ ((ε / (C - α + ε))⁻¹ * X ^ (-(Real.log (ε / (C - α + ε))⁻¹ / (2 * Real.log lam)))) * L :=
        mul_le_mul_of_nonneg_right hpow hL
    _ = _ := by ring

end PositiveQMetric

#print axioms PositiveQMetric.s21_unit_upper_power

namespace PositiveQMetric

/-- The competitor's own-region crossing bound from the canonical one and `E ≤ C·D`. -/
theorem s21_cross_of_canonical {d : ℕ} (D E : ExtMetric (Space d)) {C a sz r : ℝ} (z : Space d)
    (hC : 0 < C) (hCE : ∀ x y, E (x, y) ≤ ENNReal.ofReal C * D (x, y))
    (hcrossE : ∀ x y : Space d, cubicalRadius (x - z) ≤ r / 2 → 3 * r ≤ cubicalRadius (y - z) →
      ENNReal.ofReal (a * sz) ≤ E (x, y)) :
    ∀ x y : Space d, cubicalRadius (x - z) ≤ r / 2 → 3 * r ≤ cubicalRadius (y - z) →
      ENNReal.ofReal (a / C * sz) ≤ D (x, y) := by
  intro x y hx hy
  have h1 := (hcrossE x y hx hy).trans (hCE x y)
  have hCpos : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.mpr hC).ne'
  have hCtop : ENNReal.ofReal C ≠ ⊤ := ENNReal.ofReal_ne_top
  calc ENNReal.ofReal (a / C * sz) = ENNReal.ofReal (a * sz) / ENNReal.ofReal C := by
        rw [← ENNReal.ofReal_div_of_pos hC]; congr 1; field_simp
    _ ≤ ENNReal.ofReal C * D (x, y) / ENNReal.ofReal C := ENNReal.div_le_div_right h1 _
    _ = D (x, y) := by rw [mul_comm, ENNReal.mul_div_cancel_right hCpos hCtop]

end PositiveQMetric

#print axioms PositiveQMetric.s21_cross_of_canonical

namespace PositiveQMetric

/-- **The upper end of the bin range**: from `a·s ≤ L q⁻¹ (ρ'/3r)^{-θ}` with
`L ≤ A_H S`, `ρ₁ ≤ ρ'` and `r ≤ ε`: `s ≤ (A_H/(a q)) (3/ρ₁)^θ ε^θ S`. -/
theorem s21_upper_ratio_bound {a s L AH S q ρ' ρ₁ r ε θ : ℝ} (ha : 0 < a) (hq : 0 < q)
    (hθ : 0 ≤ θ) (hρ₁ : 0 < ρ₁) (hρ' : ρ₁ ≤ ρ') (hr : 0 < r) (hrε : r ≤ ε)
    (hL : L ≤ AH * S) (hL0 : 0 ≤ L)
    (h : a * s ≤ L * (q⁻¹ * (ρ' / (3 * r)) ^ (-θ))) :
    s ≤ AH / (a * q) * (3 / ρ₁) ^ θ * ε ^ θ * S := by
  have hρ'0 : 0 < ρ' := lt_of_lt_of_le hρ₁ hρ'
  have hε0 : 0 < ε := lt_of_lt_of_le hr hrε
  have hX : (ρ' / (3 * r)) ^ (-θ) ≤ (3 / ρ₁) ^ θ * ε ^ θ := by
    rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div,
      ← Real.mul_rpow (by positivity) (by positivity)]
    apply Real.rpow_le_rpow (by positivity) _ hθ
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hρ₁]
    have : 3 * r * ρ₁ ≤ 3 * ε * ρ' := by nlinarith
    linarith
  have hS0 : 0 ≤ AH * S := hL0.trans hL
  have h2 : a * s ≤ AH * S * (q⁻¹ * ((3 / ρ₁) ^ θ * ε ^ θ)) := by
    refine h.trans ?_
    apply mul_le_mul hL _ (by positivity) hS0
    exact mul_le_mul_of_nonneg_left hX (by positivity)
  rw [← mul_le_mul_iff_of_pos_left ha]
  calc a * s ≤ AH * S * (q⁻¹ * ((3 / ρ₁) ^ θ * ε ^ θ)) := h2
    _ = a * (AH / (a * q) * (3 / ρ₁) ^ θ * ε ^ θ * S) := by
        field_simp

/-- Constants are absorbed by half the exponent for small `ε`. -/
theorem s21_eps_pow_absorb {θ K₀ : ℝ} (hθ : 0 < θ) (hK₀ : 0 ≤ K₀) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → K₀ * ε ^ θ ≤ ε ^ (θ / 2) := by
  refine ⟨((K₀ + 1)⁻¹) ^ (2 / θ), Real.rpow_pos_of_pos (by positivity) _, fun ε hε hεε => ?_⟩
  have hhalf : ε ^ θ = ε ^ (θ / 2) * ε ^ (θ / 2) := by
    rw [← Real.rpow_add hε]; ring_nf
  have hsmall : ε ^ (θ / 2) ≤ (K₀ + 1)⁻¹ := by
    have h1 : ε ^ (θ / 2) ≤ (((K₀ + 1)⁻¹) ^ (2 / θ)) ^ (θ / 2) :=
      Real.rpow_le_rpow hε.le hεε.le (by positivity)
    rwa [← Real.rpow_mul (by positivity), show 2 / θ * (θ / 2) = 1 by field_simp,
      Real.rpow_one] at h1
  have hpos : 0 ≤ ε ^ (θ / 2) := by positivity
  rw [hhalf]
  calc K₀ * (ε ^ (θ / 2) * ε ^ (θ / 2)) = (K₀ * ε ^ (θ / 2)) * ε ^ (θ / 2) := by ring
    _ ≤ 1 * ε ^ (θ / 2) := by
        apply mul_le_mul_of_nonneg_right _ hpos
        calc K₀ * ε ^ (θ / 2) ≤ K₀ * (K₀ + 1)⁻¹ := mul_le_mul_of_nonneg_left hsmall hK₀
          _ ≤ 1 := by rw [mul_inv_le_iff₀ (by positivity)]; linarith
    _ = ε ^ (θ / 2) := one_mul _

end PositiveQMetric

#print axioms PositiveQMetric.s21_upper_ratio_bound
#print axioms PositiveQMetric.s21_eps_pow_absorb
