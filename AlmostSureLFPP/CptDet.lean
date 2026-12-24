import AlmostSureLFPP.SkelC6

/-!
# Step C8, first file: certificates and lower bounds are carried over to comparable metrics

`N` is a natural number `≥ 1`.
* `label_le`: `F₁ ≤ c F₂` and `κ₂ ≤ c' κ₁` at the level `b` give `F̂₁ ≤ c c' F̂₂` for the rescaled metrics.
* `cert_transfer`: if `(η,F,F)` is `L`-certified and `F ≤ N X`, `F ≤ N Y`, `Y ≤ N F`, then `(η,X,Y)` is `(LN+L+N)`-certified. (Inequalities between the metrics are inequalities between lengths, so between internal distances.)
* `lower_le`: the same for the lower bound in (S6).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology PositiveQMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Cpt
variable {d : ℕ}

/-- `E ≤ c F` at all pairs of points -/
def Le (E : ExtMetric (Space d)) (c : ℝ) (F : ExtMetric (Space d)) : Prop := ∀ x y : Space d, E (x, y) ≤ ENNReal.ofReal c * F (x, y)

theorem Le.trans {E F G : ExtMetric (Space d)} {c c' : ℝ} (h : Le E c F) (h' : Le F c' G) (hc : 0 ≤ c) : Le E (c * c') G := fun x y => by
  rw [ENNReal.ofReal_mul hc, mul_assoc]
  exact (h x y).trans (mul_le_mul_right (h' x y) _)

theorem Le.mono {E F : ExtMetric (Space d)} {c c' : ℝ} (h : Le E c F) (hc : c ≤ c') : Le E c' F := fun x y =>
  (h x y).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hc) _)

theorem label_le {ξ : ℝ} {κ₁ κ₂ : ℕ → PosReal} {F₁ F₂ : ExtMetric (Space d)} {c c' : ℝ} (hc' : 0 ≤ c') (h : Le F₁ c F₂) (f : ℕ → Space d → ℝ) (z : Space d) (b : ℕ)
    (hκ : (κ₂ b : ℝ) ≤ c' * κ₁ b) : Le (labelMet ξ κ₁ f F₁ z b) (c' * c) (labelMet ξ κ₂ f F₂ z b) := fun x y => by
  rw [labelMet_apply, labelMet_apply]
  have p1 : (0 : ℝ) < κ₁ b := (κ₁ b).2
  have p2 : (0 : ℝ) < κ₂ b := (κ₂ b).2
  have p3 : (0 : ℝ) < (2 : ℝ) ^ (-(b : ℝ)) := Real.rpow_pos_of_pos two_pos _
  have p4 := Real.exp_pos (ξ * f b z)
  have h1 : ((2 : ℝ) ^ (-(b : ℝ)) * κ₁ b * Real.exp (ξ * f b z))⁻¹ ≤ c' * ((2 : ℝ) ^ (-(b : ℝ)) * κ₂ b * Real.exp (ξ * f b z))⁻¹ := by
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc (2 : ℝ) ^ (-(b : ℝ)) * κ₂ b * Real.exp (ξ * f b z) ≤ (2 : ℝ) ^ (-(b : ℝ)) * (c' * κ₁ b) * Real.exp (ξ * f b z) := by gcongr
      _ = _ := by ring
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal h1) (h _ _)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul hc', ENNReal.ofReal_mul hc']
  ring

theorem intDist_le {E F : ExtMetric (Space d)} {N : ℕ} (hN : 1 ≤ N) (h : Le E N F) (U : Set (Space d)) (x y : Space d) : NonposCharge.intDist E U x y ≤ N * NonposCharge.intDist F U x y := by
  have h1 := S10Cmp.intDist_le_mul (c := (N : ℝ)) (by exact_mod_cast hN) h U x y
  rwa [ENNReal.ofReal_natCast] at h1

theorem intSetDist_le {E F : ExtMetric (Space d)} {N : ℕ} (hN : 1 ≤ N) (h : Le E N F) (U A B : Set (Space d)) : intSetDist E U A B ≤ N * intSetDist F U A B := by
  have h0 : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  simp only [intSetDist, ENNReal.mul_iInf_of_ne h0 (ENNReal.natCast_ne_top N)]
  exact iInf₂_mono fun x _ => iInf₂_mono fun y _ => intDist_le hN h U x y

theorem lower_le {N : ℕ} (hN : 1 ≤ N) {A u : ℝ} (hA : 0 < A) (hu : 0 ≤ u) {X : ℝ≥0∞} (h : ENNReal.ofReal (A⁻¹ * u) ≤ N * X) {A' : ℝ} (hA' : A * N ≤ A') : ENNReal.ofReal (A'⁻¹ * u) ≤ X := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h0 : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have h1 : ENNReal.ofReal (A'⁻¹ * u) ≤ (N : ℝ≥0∞)⁻¹ * ENNReal.ofReal (A⁻¹ * u) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hN', ← ENNReal.ofReal_mul (inv_pos.2 hN').le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc A'⁻¹ * u ≤ (A * N)⁻¹ * u := mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hA') hu
      _ = _ := by rw [mul_inv]; ring
  refine h1.trans ((mul_le_mul_right h _).trans_eq ?_)
  rw [← mul_assoc, ENNReal.inv_mul_cancel h0 (ENNReal.natCast_ne_top N), one_mul]

theorem two_pow_ge (N : ℕ) : (N : ℝ) ≤ (2 : ℝ) ^ (N : ℝ) := by
  rw [Real.rpow_natCast]; exact_mod_cast Nat.lt_two_pow_self.le

theorem coarse_le {L N l : ℕ} (hl : 1 ≤ l) : (N : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ ((L : ℝ) * l)) ≤ ENNReal.ofReal ((2 : ℝ) ^ (((L * N + L + N : ℕ) : ℝ) * l)) := by
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have h2 : (0 : ℝ) ≤ N := N.cast_nonneg
  have h3 : (0 : ℝ) ≤ L := L.cast_nonneg
  calc (N : ℝ) * (2 : ℝ) ^ ((L : ℝ) * l) ≤ (2 : ℝ) ^ (N : ℝ) * (2 : ℝ) ^ ((L : ℝ) * l) := mul_le_mul_of_nonneg_right (two_pow_ge N) (Real.rpow_nonneg zero_le_two _)
    _ = (2 : ℝ) ^ ((N : ℝ) + (L : ℝ) * l) := (Real.rpow_add two_pos _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; nlinarith [mul_nonneg (mul_nonneg h3 h2) (zero_le_one.trans h1)])

theorem cert_transfer {ξ q : ℝ} {L N : ℕ} (hN : 1 ≤ N) {n : ℕ∞} {η : ℕ → Space d → ℝ} {F X Y : ExtMetric (Space d)} (h : Certified ξ q L n η F F) (hX : Le F N X) (hY : Le F N Y) (hY' : Le Y N F) :
    Certified ξ q (L * N + L + N) n η X Y := by
  have hL := h.one_le
  have hLL : L ≤ L * N + L + N := by omega
  have hLN : (L : ℝ≥0∞) * N ≤ ((L * N + L + N : ℕ) : ℝ≥0∞) := by exact_mod_cast (by omega : L * N ≤ L * N + L + N)
  have up : ∀ (a g : ℝ≥0∞) (l : ℕ), 1 ≤ l → a ≤ ENNReal.ofReal ((2 : ℝ) ^ ((L : ℝ) * l)) + L * g → N * a ≤ ENNReal.ofReal ((2 : ℝ) ^ (((L * N + L + N : ℕ) : ℝ) * l)) + ((L * N + L + N : ℕ) : ℝ≥0∞) * g := fun a g l hl ha => by
    refine (mul_le_mul_right ha _).trans ?_
    rw [mul_add]
    refine add_le_add (coarse_le hl) ?_
    rw [← mul_assoc, mul_comm (N : ℝ≥0∞)]
    exact mul_le_mul_left hLN _
  have up' : ∀ (a g : ℝ≥0∞), a ≤ L * g → N * a ≤ ((L * N + L + N : ℕ) : ℝ≥0∞) * g := fun a g ha => by
    refine (mul_le_mul_right ha _).trans ?_
    rw [← mul_assoc, mul_comm (N : ℝ≥0∞)]
    exact mul_le_mul_left hLN _
  refine ⟨by omega, (h.mono hLL).bound, fun l hl hn Z hZ x hx y hy hxy => ?_, fun l hl hn T hT hT' hs x hx y hy => ?_, fun l j hl hlj hj r v hr hv x hx y hy => ?_, fun l hl hn T hT hT' hs x hx y hy => ?_⟩
  · have h1 := h.lower l (hLL.trans hl) hn F (Or.inl rfl) x hx y hy hxy
    refine lower_le hN (by exact_mod_cast hL) (Sys14.uFun_nonneg _ _ _ _ _) (h1.trans ?_) (by push_cast; nlinarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L), (Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
    rcases hZ with rfl | rfl
    · exact intDist_le hN hX _ _ _
    · exact intDist_le hN hY _ _ _
  · exact (intDist_le hN hY' _ _ _).trans (up _ _ l (by omega) (h.connect l (hLL.trans hl) hn T hT hT' hs x hx y hy))
  · obtain ⟨x', hx', y', hy', h1, h2, h3⟩ := h.cubes l j (hLL.trans hl) hlj hj r v hr hv x hx y hy
    exact ⟨x', hx', y', hy', (intDist_le hN hY' _ _ _).trans (up' _ _ h1), (intDist_le hN hY' _ _ _).trans (up' _ _ h2), (intDist_le hN hY' _ _ _).trans (up _ _ l (by omega) h3)⟩
  · refine (intSetDist_le hN hY' _ _ _).trans ((mul_le_mul_right (h.coarse l (hLL.trans hl) hn T hT hT' hs x hx y hy) _).trans (coarse_le (by omega)))

end AlmostSureLFPP.Cpt
