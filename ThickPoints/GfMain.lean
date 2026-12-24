import ThickPoints.GfDefs

/-!
# Step G7: the proof

One step (`step_bound`): with `β = |B_k(x_k)|`, `‖x_n - x_k‖ ≤ 2Cεℓ_k w`, `‖x_n - x_{k+1}‖ ≤ 2Cεℓ_k u`, `β ≤ w`, the `k`-th term is at least
`ε ((c/2) β² - 2C² β u - 12 C⁴ ε₁ w²)`. The weights `w_k = Σ_{i ≥ k} R^{k-i} β_i` are used only through `w_k = β_k + w_{k+1}/R`.
-/

set_option autoImplicit false

namespace ThickPoints.Gf

universe u
open Finset PositiveQMetric

section Step
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {C c A ε₁ ε ℓ : ℝ} {B D : E → ℝ} {V : E → E} {Λ : E →L[ℝ] ℝ} {a a' : E}

/-- The displacement of one step, first form. -/
theorem move_le (h : StepData C c A ε ℓ B D V Λ a a') (hε : 0 < ε) (hℓ : 0 < ℓ) : ‖a' - a‖ ≤ C * ε * ℓ * |B a'| := by
  have h1 : a' - a = (ε * ℓ * B a') • V a' := by
    nth_rewrite 1 [h.move]; abel
  rw [h1, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos hε hℓ)]
  have := mul_le_mul_of_nonneg_left (h.V_bound a') (by positivity : 0 ≤ ε * ℓ * |B a'|)
  linarith

theorem B_change (h : StepData C c A ε ℓ B D V Λ a a') (hC : 0 < C) (hA : 0 < A) (hε : 0 < ε) (hℓ : 0 < ℓ) (hεA : ε * A = ε₁) :
    |B a' - B a| ≤ C ^ 2 * ε₁ * |B a'| := by
  have h1 := h.B_lip a' a
  have h2 := mul_le_mul_of_nonneg_left (move_le h hε hℓ) (by positivity : 0 ≤ C * A / ℓ)
  have h3 : C * A / ℓ * (C * ε * ℓ * |B a'|) = C ^ 2 * ε₁ * |B a'| := by
    rw [← hεA]; field_simp
  linarith

theorem B_new_le (h : StepData C c A ε ℓ B D V Λ a a') (hC : 0 < C) (hA : 0 < A) (hε : 0 < ε) (hℓ : 0 < ℓ) (hεA : ε * A = ε₁)
    (hs : 4 * C ^ 2 * ε₁ ≤ 1) : |B a'| ≤ 2 * |B a| := by
  have h1 := B_change h hC hA hε hℓ hεA
  have h2 := abs_sub_abs_le_abs_sub (B a') (B a)
  nlinarith [abs_nonneg (B a')]

theorem move_le' (h : StepData C c A ε ℓ B D V Λ a a') (hC : 0 < C) (hA : 0 < A) (hε : 0 < ε) (hℓ : 0 < ℓ) (hεA : ε * A = ε₁)
    (hs : 4 * C ^ 2 * ε₁ ≤ 1) : ‖a' - a‖ ≤ 2 * C * ε * ℓ * |B a| := by
  have h1 := move_le h hε hℓ
  have h2 := mul_le_mul_of_nonneg_left (B_new_le h hC hA hε hℓ hεA hs) (by positivity : 0 ≤ C * ε * ℓ)
  linarith

/-- `B(a) B(a') ≥ B(a)²/2`. -/
theorem B_mul (h : StepData C c A ε ℓ B D V Λ a a') (hC : 0 < C) (hA : 0 < A) (hε : 0 < ε) (hℓ : 0 < ℓ) (hεA : ε * A = ε₁)
    (hs : 4 * C ^ 2 * ε₁ ≤ 1) : B a ^ 2 / 2 ≤ B a * B a' := by
  have h1 := B_change h hC hA hε hℓ hεA
  have h2 := B_new_le h hC hA hε hℓ hεA hs
  have h3 : |B a' - B a| ≤ |B a| / 2 := by nlinarith [abs_nonneg (B a')]
  have h4 := neg_abs_le (B a * (B a' - B a))
  rw [abs_mul] at h4
  have h5 := mul_le_mul_of_nonneg_left h3 (abs_nonneg (B a))
  have h6 := abs_mul_abs_self (B a)
  nlinarith

/-- The gain of the step itself: `B(a) Λ(a' - a) ≥ ε ((c/2) B(a)² - 4C⁴ε₁ B(a)²)`. -/
theorem gain_step (h : StepData C c A ε ℓ B D V Λ a a') (hC : 0 < C) (hc : 0 < c) (hA : 0 < A) (hε : 0 < ε) (hℓ : 0 < ℓ) (hεA : ε * A = ε₁)
    (hs : 4 * C ^ 2 * ε₁ ≤ 1) : ε * (c / 2 * B a ^ 2 - 4 * C ^ 4 * ε₁ * B a ^ 2) ≤ B a * Λ (a' - a) := by
  have h1 : a' - a = (ε * ℓ * B a') • V a' := by
    nth_rewrite 1 [h.move]; abel
  have hm := move_le' h hC hA hε hℓ hεA hs
  have h2 : |Λ (V a' - V a)| ≤ 2 * C ^ 3 * ε * |B a| / ℓ := by
    have e1 := Λ.le_opNorm (V a' - V a)
    rw [Real.norm_eq_abs] at e1
    have e2 : ‖Λ‖ * ‖V a' - V a‖ ≤ C / ℓ * (C / ℓ * (2 * C * ε * ℓ * |B a|)) :=
      mul_le_mul h.Λ_bound ((h.V_lip a' a).trans (mul_le_mul_of_nonneg_left hm (by positivity))) (norm_nonneg _) (by positivity)
    have e3 : C / ℓ * (C / ℓ * (2 * C * ε * ℓ * |B a|)) = 2 * C ^ 3 * ε * |B a| / ℓ := by field_simp
    linarith
  have hb := B_mul h hC hA hε hℓ hεA hs
  have hb0 : 0 ≤ B a * B a' := le_trans (by positivity) hb
  have hb2 : B a * B a' ≤ 2 * B a ^ 2 := by
    have e1 := B_new_le h hC hA hε hℓ hεA hs
    have e2 := mul_le_mul_of_nonneg_left e1 (abs_nonneg (B a))
    have e3 := le_abs_self (B a * B a')
    rw [abs_mul] at e3
    have e4 := abs_mul_abs_self (B a)
    nlinarith
  have hεB : ε * |B a| ≤ C * ε₁ := by
    have := mul_le_mul_of_nonneg_left (h.B_bound a) hε.le
    calc ε * |B a| ≤ ε * (C * A) := this
      _ = C * ε₁ := by rw [← hεA]; ring
  have h3 : (c - 2 * C ^ 4 * ε₁) / ℓ ≤ Λ (V a') := by
    have e1 : Λ (V a') = Λ (V a) + Λ (V a' - V a) := by rw [← map_add]; congr 1; abel
    have e2 := neg_abs_le (Λ (V a' - V a))
    have e3 : 2 * C ^ 3 * ε * |B a| / ℓ ≤ 2 * C ^ 4 * ε₁ / ℓ := by
      apply div_le_div_of_nonneg_right _ hℓ.le
      have := mul_le_mul_of_nonneg_left hεB (by positivity : 0 ≤ 2 * C ^ 3)
      linarith
    have e4 := h.gain
    rw [e1, sub_div]; linarith
  have h4 : B a * Λ (a' - a) = ε * (B a * B a') * (ℓ * Λ (V a')) := by
    rw [h1, map_smul, smul_eq_mul]; ring
  have h5 : c - 2 * C ^ 4 * ε₁ ≤ ℓ * Λ (V a') := by
    rw [div_le_iff₀ hℓ] at h3; linarith
  rw [h4, mul_assoc ε (B a * B a')]
  refine mul_le_mul_of_nonneg_left ?_ hε.le
  have hε₁ : 0 < ε₁ := hεA ▸ mul_pos hε hA
  have h6 := mul_le_mul_of_nonneg_left h5 hb0
  have h7 := mul_le_mul_of_nonneg_left hb hc.le
  have h8 := mul_le_mul_of_nonneg_left hb2 (by positivity : 0 ≤ 2 * C ^ 4 * ε₁)
  linarith

/-- **One term of the sum.** `z` is the last point `x_n`. -/
theorem step_bound (h : StepData C c A ε ℓ B D V Λ a a') (hC : 0 < C) (hc : 0 < c) (hA : 0 < A) (hε : 0 < ε) (hℓ : 0 < ℓ) (hεA : ε * A = ε₁)
    (hs : 4 * C ^ 2 * ε₁ ≤ 1) {z : E} {w v : ℝ} (hw : |B a| ≤ w) (hz : ‖z - a‖ ≤ 2 * C * ε * ℓ * w) (hz' : ‖z - a'‖ ≤ 2 * C * ε * ℓ * v) :
    ε * (c / 2 * B a ^ 2 - 2 * C ^ 2 * (|B a| * v) - 12 * C ^ 4 * ε₁ * w ^ 2) ≤ B z * D z := by
  have hε₁ : 0 < ε₁ := hεA ▸ mul_pos hε hA
  have hw0 : 0 ≤ w := (abs_nonneg _).trans hw
  have g1 := gain_step h hC hc hA hε hℓ hεA hs
  -- the later motion, linear part
  have g2 : -(2 * C ^ 2 * ε * (|B a| * v)) ≤ B a * Λ (z - a') := by
    have e1 := Λ.le_opNorm (z - a')
    rw [Real.norm_eq_abs] at e1
    have e2 : ‖Λ‖ * ‖z - a'‖ ≤ C / ℓ * (2 * C * ε * ℓ * v) := mul_le_mul h.Λ_bound hz' (norm_nonneg _) (by positivity)
    have e3 : C / ℓ * (2 * C * ε * ℓ * v) = 2 * C ^ 2 * ε * v := by field_simp
    have e4 := neg_abs_le (B a * Λ (z - a'))
    rw [abs_mul] at e4
    have e5 := mul_le_mul_of_nonneg_left (e1.trans (e2.trans e3.le)) (abs_nonneg (B a))
    linarith
  -- the quadratic error
  have hsq : ‖z - a‖ ^ 2 ≤ (2 * C * ε * ℓ * w) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
  have g3 : -(4 * C ^ 4 * ε₁ * ε * w ^ 2) ≤ B a * (D z - Λ (z - a)) := by
    have e1 : |D z - Λ (z - a)| ≤ 4 * C ^ 3 * ε ^ 2 * w ^ 2 := by
      refine (h.D_taylor z).trans ?_
      rw [div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hsq hC.le
      linarith
    have e2 := neg_abs_le (B a * (D z - Λ (z - a)))
    rw [abs_mul] at e2
    have e3 := mul_le_mul (h.B_bound a) e1 (abs_nonneg _) (by positivity)
    have e4 : C * A * (4 * C ^ 3 * ε ^ 2 * w ^ 2) = 4 * C ^ 4 * ε₁ * ε * w ^ 2 := by rw [← hεA]; ring
    linarith
  -- the change of the coefficient
  have g4 : -(4 * C ^ 4 * ε₁ * ε * w ^ 2) ≤ (B z - B a) * D z := by
    have e1 : |B z - B a| ≤ 2 * C ^ 2 * ε₁ * w := by
      refine (h.B_lip z a).trans ((mul_le_mul_of_nonneg_left hz (by positivity)).trans (le_of_eq ?_))
      rw [← hεA]; field_simp
    have e2 : |D z| ≤ 2 * C ^ 2 * ε * w := by
      have := h.D_lip z a
      rw [h.D_zero, sub_zero] at this
      refine this.trans ((mul_le_mul_of_nonneg_left hz (by positivity)).trans (le_of_eq ?_))
      field_simp
    have e3 := neg_abs_le ((B z - B a) * D z)
    rw [abs_mul] at e3
    have e4 := mul_le_mul e1 e2 (abs_nonneg _) (by positivity)
    linarith
  have g5 : Λ (z - a) = Λ (z - a') + Λ (a' - a) := by rw [← map_add]; congr 1; abel
  have g6 : B a ^ 2 ≤ w ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hw 2
  have g7 := mul_le_mul_of_nonneg_left g6 (by positivity : 0 ≤ 4 * C ^ 4 * ε₁ * ε)
  have g8 : B z * D z = B a * Λ (a' - a) + B a * Λ (z - a') + B a * (D z - Λ (z - a)) + (B z - B a) * D z := by rw [g5]; ring
  rw [g8]
  linarith

end Step

/-- `w β R n k` is `Σ_{i=k}^{n-1} R^{k-i} β_i`, by its recursion: the sum over the last `n - k` indices. -/
theorem exists_weights (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k) (R : ℝ) (hR : 0 < R) (n : ℕ) :
    ∃ w : ℕ → ℝ, w n = 0 ∧ (∀ k, 0 ≤ w k) ∧ ∀ k < n, w k = β k + w (k + 1) / R := by
  refine ⟨fun k => ∑ i ∈ Ico k n, R ^ k * (R ^ i)⁻¹ * β i, by simp, fun k => sum_nonneg fun i _ => mul_nonneg (by positivity) (hβ i), fun k hk => ?_⟩
  simp only
  rw [sum_eq_sum_Ico_succ_bot hk, sum_div]
  congr 1
  · field_simp
  · refine sum_congr rfl fun i _ => ?_
    rw [pow_succ]; field_simp

/-- `Σ w_k² ≤ 4 Σ β_k²` and `Σ β_k w_{k+1} ≤ (5/2) Σ β_k²`. -/
theorem weights_sum {β w : ℕ → ℝ} {R : ℝ} {n : ℕ} (hR : 2 ≤ R) (hn : w n = 0) (hw : ∀ k, 0 ≤ w k) (hrec : ∀ k < n, w k = β k + w (k + 1) / R) :
    ∑ k ∈ range n, w k ^ 2 ≤ 4 * ∑ k ∈ range n, β k ^ 2 ∧ ∑ k ∈ range n, β k * w (k + 1) ≤ 5 / 2 * ∑ k ∈ range n, β k ^ 2 := by
  have hshift : ∑ k ∈ range n, w (k + 1) ^ 2 ≤ ∑ k ∈ range n, w k ^ 2 := by
    have e1 := sum_range_succ (fun k => w k ^ 2) n
    have e2 := sum_range_succ' (fun k => w k ^ 2) n
    simp only [hn] at e1
    nlinarith [sq_nonneg (w 0)]
  have h1 : ∑ k ∈ range n, w k ^ 2 ≤ ∑ k ∈ range n, (2 * β k ^ 2 + w (k + 1) ^ 2 / 2) := by
    refine sum_le_sum fun k hk => ?_
    have e0 : w (k + 1) / R ≤ w (k + 1) / 2 := div_le_div_of_nonneg_left (hw _) two_pos hR
    have e1 : (w (k + 1) / R) ^ 2 ≤ (w (k + 1) / 2) ^ 2 := pow_le_pow_left₀ (div_nonneg (hw _) (by linarith)) e0 2
    rw [hrec k (mem_range.1 hk)]
    nlinarith [sq_nonneg (β k - w (k + 1) / R)]
  rw [sum_add_distrib, ← mul_sum, ← sum_div] at h1
  have h2 : ∑ k ∈ range n, w k ^ 2 ≤ 4 * ∑ k ∈ range n, β k ^ 2 := by linarith
  refine ⟨h2, ?_⟩
  have h3 : ∑ k ∈ range n, β k * w (k + 1) ≤ ∑ k ∈ range n, (β k ^ 2 / 2 + w (k + 1) ^ 2 / 2) :=
    sum_le_sum fun k _ => by nlinarith [sq_nonneg (β k - w (k + 1))]
  rw [sum_add_distrib, ← sum_div, ← sum_div] at h3
  linarith

/-- **G7 with explicit constants**, for every `C > 0`: it is enough that `R ≥ 2`, `40 C² ≤ c R`, `4 C² ε₁ ≤ 1`, `384 C⁴ ε₁ ≤ c`; `ε` and `A > 0` with `ε A = ε₁`. -/
theorem gain_explicit {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {C c A ε₁ ε R : ℝ} (hC : 0 < C) (hc : 0 < c) (hA : 0 < A) (hε : 0 < ε) (hεA : ε * A = ε₁)
    (hR : 2 ≤ R) (hRc : 40 * C ^ 2 ≤ c * R) (hs : 4 * C ^ 2 * ε₁ ≤ 1) (hs' : 384 * C ^ 4 * ε₁ ≤ c)
    {n : ℕ} {x : ℕ → E} {B D : ℕ → E → ℝ} {V : ℕ → E → E} {Λ : ℕ → E →L[ℝ] ℝ}
    (h : ∀ k < n, StepData C c A ε ((R ^ k)⁻¹) (B k) (D k) (V k) (Λ k) (x k) (x (k + 1))) :
    c / 4 * ε * ∑ k ∈ range n, B k (x k) ^ 2 ≤ ∑ k ∈ range n, B k (x n) * D k (x n) := by
  have hR0 : 0 < R := by linarith
  have hε₁ : 0 < ε₁ := hεA ▸ mul_pos hε hA
  obtain ⟨w, hwn, hw0, hrec⟩ := exists_weights (fun k => |B k (x k)|) (fun _ => abs_nonneg _) R hR0 n
  obtain ⟨hS1, hS2⟩ := weights_sum hR hwn hw0 hrec
  simp only [sq_abs] at hS1 hS2
  -- distance to the last point
  have hdist : ∀ k ≤ n, ‖x n - x k‖ ≤ 2 * C * ε * (R ^ k)⁻¹ * w k := by
    intro k hk
    induction hk using Nat.decreasingInduction with
    | self => simp [hwn]
    | of_succ k hk ih =>
      have e1 := move_le' (h k hk) hC hA hε (by positivity) hεA hs
      have e2 : ‖x n - x k‖ ≤ ‖x n - x (k + 1)‖ + ‖x (k + 1) - x k‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      have e3 : 2 * C * ε * (R ^ (k + 1))⁻¹ * w (k + 1) = 2 * C * ε * (R ^ k)⁻¹ * (w (k + 1) / R) := by
        rw [pow_succ]; field_simp
      rw [hrec k hk, mul_add]
      linarith
  have hterm : ∀ k ∈ range n, ε * (c / 2 * B k (x k) ^ 2 - 2 * C ^ 2 / R * (|B k (x k)| * w (k + 1)) - 12 * C ^ 4 * ε₁ * w k ^ 2) ≤ B k (x n) * D k (x n) := by
    intro k hk
    have hk := mem_range.1 hk
    have e3 : 2 * C * ε * (R ^ (k + 1))⁻¹ * w (k + 1) = 2 * C * ε * (R ^ k)⁻¹ * (w (k + 1) / R) := by
      rw [pow_succ]; field_simp
    have := step_bound (h k hk) hC hc hA hε (by positivity) hεA hs (z := x n) (w := w k) (v := w (k + 1) / R)
      (by rw [hrec k hk]; exact le_add_of_nonneg_right (div_nonneg (hw0 _) hR0.le)) (hdist k hk.le) (e3 ▸ hdist (k + 1) hk)
    refine le_trans (le_of_eq ?_) this
    ring
  refine le_trans ?_ (sum_le_sum hterm)
  rw [← mul_sum, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
  set S := ∑ k ∈ range n, B k (x k) ^ 2 with hS
  have hS0 : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  have k1 := mul_le_mul_of_nonneg_left hS2 (by positivity : 0 ≤ 2 * C ^ 2 / R)
  have k2 := mul_le_mul_of_nonneg_left hS1 (by positivity : 0 ≤ 12 * C ^ 4 * ε₁)
  have k3 : 2 * C ^ 2 / R ≤ c / 20 := by rw [div_le_iff₀ hR0]; linarith
  have k4 := mul_le_mul_of_nonneg_right k3 hS0
  have k5 := mul_le_mul_of_nonneg_right hs' hS0
  have k6 : c / 4 * S ≤ c / 2 * S - 2 * C ^ 2 / R * ∑ k ∈ range n, |B k (x k)| * w (k + 1) - 12 * C ^ 4 * ε₁ * ∑ k ∈ range n, w k ^ 2 := by linarith
  have k7 := mul_le_mul_of_nonneg_left k6 hε.le
  linarith

/-- G7 in every normed space. -/
theorem main_G7General : StG7General.{u} := by
  intro C c hC hc
  have hC0 : 0 < C := by linarith
  refine ⟨2 + 40 * C ^ 2 / c, min (1 / (4 * C ^ 2)) (c / (384 * C ^ 4)), le_add_of_nonneg_right (by positivity), by positivity, ?_⟩
  intro R ε₁ A hR hε₁ hle hA E _ _ n x B D V Λ h
  have hA0 : 0 < A := by linarith
  have h1 := hle.trans (min_le_left _ _)
  have h2 := hle.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at h1 h2
  have h3 : 0 ≤ 40 * C ^ 2 / c := by positivity
  have h4 : 40 * C ^ 2 / c ≤ R := by linarith
  rw [div_le_iff₀ hc] at h4
  exact gain_explicit hC0 hc hA0 (div_pos hε₁ hA0) (div_mul_cancel₀ _ hA0.ne') (by linarith) (by linarith) (by linarith) (by linarith) h

/-- **G7**, the statement of `GfDefs.lean`. -/
theorem main_G7 : StG7 := by
  intro C c hC hc
  obtain ⟨R₁, ε', hR₁, hε', H⟩ := main_G7General.{0} C c hC hc
  refine ⟨R₁, ε', hR₁, hε', ?_⟩
  intro d R ε₁ A n x B D V hR hε₁ hle hA h
  have h' : ∀ k, ∃ Λ : Space d →L[ℝ] ℝ, k < n → StepData C c A (ε₁ / A) ((R ^ k)⁻¹) (B k) (D k) (V k) Λ (x k) (x (k + 1)) := by
    intro k
    by_cases hk : k < n
    · obtain ⟨h1, h2, h3, h4, h5, ⟨h6, Λ, h7, h8, h9⟩, h10⟩ := h k hk
      rw [inv_pow] at *
      exact ⟨Λ, fun _ => ⟨h1, fun y z => (h2 y z).trans_eq (by ring), h3, fun y z => (h4 y z).trans_eq (by ring), fun y z => (h5 y z).trans_eq (by ring), h6, h7, h8, h9, h10⟩⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose Λ hΛ using h'
  exact H R ε₁ A hR hε₁ hle hA (Space d) n x B D V Λ hΛ

end ThickPoints.Gf
