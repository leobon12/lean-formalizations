import ThickPoints.QiStep

/-!
# M9, the invariant of a cycle

`Inv … r Ψ`: the state before the step with number `r` of a cycle of length `K`. `Inv.quiet`: reveals and idle steps lead from `r` to `r+1`;
`Inv.corr`: the correction leads from `K-1` to `0`. Here `h = C_Y θ` and `α = 4mη²/(K-1)`.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology Set
open PositiveQMetric

namespace ThickPoints.Qi

open RT8

variable {m : ℕ}

/-- The conclusion of M7 for the constant `C`, in the form of `step_of_M7`. -/
def Step (m : ℕ) (W C : ℝ) : Prop :=
  ∀ (ω S lam H e e' b : ℝ) (w : Space m → ℝ) (τ γ : Space m → Space m) (κ : Space m → ℝ) (Ψ : Space (m + 1) → Space (m + 1)),
    0 < ω → C * ω ≤ 1 → 8 ≤ S → S ≤ lam → lam ≤ 2 * S → H ≤ 1 → e ≤ 1 → e' ≤ 1 → b ≤ 1 → MoveBound w τ γ κ W ω → Frame Ψ H e e' b →
      (∃ e₁, Frame (next S lam Ψ (move w τ γ κ)) ((4 * H + C * ω) / S) e₁ ((2 * e' + C * (ω * H + ω ^ 2 + ω * e)) / S) ((b + C * ω * H) / S)) ∧
      ∀ u, ‖(lam / S) ^ 2 • metric (next S lam Ψ (move w τ γ κ)) (lam • u) - metric Ψ u - delta w τ γ κ u‖ ≤ C * (ω * H + ω * e + ω ^ 2 * e' + ω ^ 3)

/-- The error of one quiet step which does not decay in the cycle. -/
def qq (C h η α : ℝ) (K : ℕ) : ℝ := 4 * h ^ 2 + C * h ^ 2 + C * (C + 2) * η ^ 3 + K * α ^ 2

/-- What the parameters must satisfy. -/
structure Par (m : ℕ) (C S lam h η α : ℝ) (K : ℕ) : Prop where
  C1 : 1 ≤ C
  Cm : 4 * (m : ℝ) + 1 ≤ C
  SC : 16 * C ≤ S
  lam1 : S ≤ lam
  lam2 : lam ≤ 2 * S
  beta : (lam / S) ^ 2 = 1 + α
  h0 : 0 < h
  hη : h ≤ η
  α0 : 0 ≤ α
  αK : ((K : ℝ) - 1) * α = 4 * m * η ^ 2
  K2 : 2 ≤ K
  small : 4 * C * η ≤ 1
  quiet : 2 * C * h * η + K * qq C h η α K ≤ η ^ 2 / 2
  corr : C * (((1 / 2 : ℝ) ^ (K - 1) * η + h) * η + (C + 2) * η ^ 3) + α ≤ 3 * η ^ 2 / 8

/-- The state before the step `r` of a cycle. -/
def Inv (C h η α : ℝ) (K r : ℕ) (Ψ : Space (m + 1) → Space (m + 1)) : Prop :=
  Frame Ψ ((1 / 2 : ℝ) ^ r * η + h) (C * η ^ 2) (η ^ 2) (C * η ^ 2) ∧
    ∀ u, ‖metric Ψ u - (1 - r * α) • (1 : Space (m + 1) →L[ℝ] Space (m + 1))‖ ≤ η ^ 2 / 2 + 2 * C * h * η * (1 - (1 / 2 : ℝ) ^ r) + r * qq C h η α K

variable {W C S lam h η α : ℝ} {K : ℕ}

theorem Par.η0 (p : Par m C S lam h η α K) : 0 < η := p.h0.trans_le p.hη

theorem Par.η1 (p : Par m C S lam h η α K) : η ≤ 1 / 4 := by nlinarith [p.η0, p.C1, p.small]

theorem Par.S8 (p : Par m C S lam h η α K) : 8 ≤ S := by linarith [p.C1, p.SC]

theorem Par.qq0 (p : Par m C S lam h η α K) : 0 ≤ qq C h η α K := by
  have := p.C1; have := p.η0; unfold qq; positivity

theorem half_pow_le (r : ℕ) : (1 / 2 : ℝ) ^ r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

/-- One step with a motion of size `ω ≤ η`. -/
theorem Par.next (p : Par m C S lam h η α K) (hst : Step m W C) {ω H : ℝ} {w : Space m → ℝ} {τ γ : Space m → Space m} {κ : Space m → ℝ}
    {Ψ : Space (m + 1) → Space (m + 1)} (hω : 0 < ω) (hωη : ω ≤ η) (hH : H ≤ 2 * η) (hM : MoveBound w τ γ κ W ω)
    (hF : Frame Ψ H (C * η ^ 2) (η ^ 2) (C * η ^ 2)) {H' c c' y z B : ℝ} (hH' : 4 * H + C * ω ≤ H' * S)
    (hy : ∀ u, ‖metric Ψ u + delta w τ γ κ u - c • (1 : Space (m + 1) →L[ℝ] Space (m + 1))‖ ≤ y) (hz : |c - (1 + α) * c'| ≤ z)
    (hB : C * (ω * H + (C + 2) * η ^ 3) + y + z ≤ B) (hc' : B + |c' - 1| ≤ C * η ^ 2) :
    Frame (next S lam Ψ (move w τ γ κ)) H' (C * η ^ 2) (η ^ 2) (C * η ^ 2) ∧
      ∀ u, ‖metric (RT8.next S lam Ψ (move w τ γ κ)) u - c' • (1 : Space (m + 1) →L[ℝ] Space (m + 1))‖ ≤ B := by
  have hη := p.η0
  have hη1 := p.η1
  have hC := p.C1
  have hS8 := p.S8
  have hS : 0 < S := by linarith
  have hl : 0 < lam := hS.trans_le p.lam1
  have H0 : 0 ≤ H := (norm_nonneg _).trans (hF.d2 0 (by simp))
  have hCη : C * η ≤ 1 / 4 := by linarith [p.small]
  have hC0 : 0 ≤ C := by linarith
  have hηη : 0 ≤ η ^ 2 := by positivity
  have hη2 : η ^ 2 ≤ 1 := pow_le_one₀ hη.le (by linarith)
  have hCη2 : C * η ^ 2 ≤ 1 := by nlinarith
  have hωH : ω * H ≤ η * (2 * η) := by gcongr
  have hω2 : ω ^ 2 ≤ η ^ 2 := by gcongr
  have hωe : ω * (C * η ^ 2) ≤ η ^ 2 := by
    calc ω * (C * η ^ 2) ≤ η * (C * η ^ 2) := by gcongr
      _ = (C * η) * η ^ 2 := by ring
      _ ≤ 1 * η ^ 2 := by gcongr; linarith
      _ = η ^ 2 := one_mul _
  obtain ⟨⟨e₁, hF₁⟩, hG⟩ := hst ω S lam H (C * η ^ 2) (η ^ 2) (C * η ^ 2) w τ γ κ Ψ hω (by nlinarith) hS8 p.lam1 p.lam2 (by linarith) hCη2 hη2 hCη2 hM hF
  have hmet : ∀ u, ‖metric (RT8.next S lam Ψ (move w τ γ κ)) u - c' • (1 : Space (m + 1) →L[ℝ] Space (m + 1))‖ ≤ B := by
    intro u
    have h1 := hG (lam⁻¹ • u)
    rw [smul_inv_smul₀ hl.ne', p.beta] at h1
    have h2 : C * (ω * H + ω * (C * η ^ 2) + ω ^ 2 * η ^ 2 + ω ^ 3) ≤ C * (ω * H + (C + 2) * η ^ 3) := by
      have a1 : ω * (C * η ^ 2) ≤ C * η ^ 3 := by
        calc ω * (C * η ^ 2) ≤ η * (C * η ^ 2) := by gcongr
          _ = C * η ^ 3 := by ring
      have a2 : ω ^ 2 * η ^ 2 ≤ η ^ 3 := by
        calc ω ^ 2 * η ^ 2 ≤ η ^ 2 * η ^ 2 := by gcongr
          _ = η * η ^ 3 := by ring
          _ ≤ 1 * η ^ 3 := by gcongr; linarith
          _ = η ^ 3 := one_mul _
      have a3 : ω ^ 3 ≤ η ^ 3 := by gcongr
      exact mul_le_mul_of_nonneg_left (by linarith) hC0
    exact (norm_new_metric_le (by linarith [p.α0]) (h1.trans h2) (hy _) hz).trans hB
  refine ⟨Frame.mono hF₁ ?_ (fun u => ?_) ?_ ?_, hmet⟩
  · rwa [div_le_iff₀ hS]
  · have e : metric (RT8.next S lam Ψ (move w τ γ κ)) u - 1 = (metric (RT8.next S lam Ψ (move w τ γ κ)) u - c' • (1 : Space (m + 1) →L[ℝ] Space (m + 1))) +
        (c' - 1) • (1 : Space (m + 1) →L[ℝ] Space (m + 1)) := by module
    rw [e]
    refine (norm_add_le _ _).trans (le_trans (add_le_add (hmet u) ?_) hc')
    rw [norm_smul, Real.norm_eq_abs]
    calc _ ≤ |c' - 1| * 1 := by gcongr; exact ContinuousLinearMap.norm_id_le
      _ = _ := mul_one _
  · rw [div_le_iff₀ hS]
    have : C * (ω * H + ω ^ 2 + ω * (C * η ^ 2)) ≤ C * (4 * η ^ 2) := by gcongr; linarith
    nlinarith [p.SC]
  · rw [div_le_iff₀ hS]
    have : C * (ω * H) ≤ C * (η * (2 * η)) := by gcongr
    nlinarith [mul_nonneg hC0 hηη]

/-- The bound of the invariant stays below `η²`. -/
theorem Par.inv_le (p : Par m C S lam h η α K) {r : ℕ} (hr : r ≤ K) :
    η ^ 2 / 2 + 2 * C * h * η * (1 - (1 / 2 : ℝ) ^ r) + r * qq C h η α K ≤ η ^ 2 := by
  have h1 : 2 * C * h * η * (1 - (1 / 2 : ℝ) ^ r) ≤ 2 * C * h * η * 1 := by
    have := p.C1; have := p.h0; have := p.η0
    gcongr; linarith [show (0 : ℝ) ≤ (1 / 2) ^ r by positivity]
  have h2 : (r : ℝ) * qq C h η α K ≤ K * qq C h η α K := by
    have := p.qq0; gcongr
  linarith [p.quiet]

theorem Par.rα_le (p : Par m C S lam h η α K) {r : ℕ} (hr : r + 1 ≤ K) : (r : ℝ) * α ≤ 4 * m * η ^ 2 := by
  rw [← p.αK]
  have : (r : ℝ) + 1 ≤ K := by exact_mod_cast hr
  have := p.α0
  gcongr; linarith

theorem Inv.H_le (p : Par m C S lam h η α K) (r : ℕ) : (1 / 2 : ℝ) ^ r * η + h ≤ 2 * η := by
  nlinarith [half_pow_le r, p.η0, p.hη]

/-- Reveals and idle steps. -/
theorem Inv.quiet (p : Par m C S lam h η α K) (hst : Step m W C) {r : ℕ} (hr : r + 2 ≤ K) {Ψ : Space (m + 1) → Space (m + 1)} (hI : Inv C h η α K r Ψ)
    {w : Space m → ℝ} (hM : MoveBound w 0 0 0 W h) (hw : ∀ u, ‖gradient w u‖ ≤ h) : Inv C h η α K (r + 1) (next S lam Ψ (move w 0 0 0)) := by
  have hη := p.η0
  have hC := p.C1
  have hh := p.h0
  have hP : (0 : ℝ) < (1 / 2) ^ r := by positivity
  have hrK : ((r : ℝ) + 1) ≤ K := by exact_mod_cast (by omega : r + 1 ≤ K)
  have hB1 := p.inv_le (r := r + 1) (by omega)
  have hα1 := p.rα_le (r := r + 1) (by omega)
  have hα0 : (0 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) * α := mul_nonneg (Nat.cast_nonneg _) p.α0
  refine p.next hst p.h0 p.hη (Inv.H_le p r) hM hI.1 (c := 1 - r * α)
    (y := η ^ 2 / 2 + 2 * C * h * η * (1 - (1 / 2 : ℝ) ^ r) + r * qq C h η α K + 4 * h ^ 2) (z := K * α ^ 2) ?_ (fun u => ?_) ?_ ?_ ?_
  · rw [pow_succ]
    have h1 : 8 * ((1 / 2 : ℝ) ^ r * η) ≤ S * ((1 / 2 : ℝ) ^ r * η) := by gcongr; exact p.S8
    have h2 : 16 * C * h ≤ S * h := by gcongr; exact p.SC
    nlinarith [p.S8]
  · have e : metric Ψ u + delta w 0 0 0 u - (1 - r * α) • (1 : Space (m + 1) →L[ℝ] Space (m + 1)) =
        (metric Ψ u - (1 - r * α) • (1 : Space (m + 1) →L[ℝ] Space (m + 1))) + delta w 0 0 0 u := by abel
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add (hI.2 u) (norm_delta_quiet_le (hw u)))
  · have e : (1 - r * α) - (1 + α) * (1 - ((r + 1 : ℕ) : ℝ) * α) = (r + 1) * α ^ 2 := by push_cast; ring
    rw [e, abs_of_nonneg (by positivity)]
    gcongr
  · refine le_of_eq ?_
    rw [pow_succ]; push_cast; unfold qq; ring
  · rw [show (1 - ((r + 1 : ℕ) : ℝ) * α) - 1 = -(((r + 1 : ℕ) : ℝ) * α) by ring, abs_neg, abs_of_nonneg hα0]
    nlinarith [p.Cm, sq_nonneg η]

/-- Before the correction the metric satisfies the hypotheses of M8. -/
theorem Inv.before_corr (p : Par m C S lam h η α K) {Ψ : Space (m + 1) → Space (m + 1)} (hI : Inv C h η α K (K - 1) Ψ) (u : Space m) :
    ‖metric Ψ u - (1 - 4 * m * η ^ 2 : ℝ) • (1 : Space (m + 1) →L[ℝ] Space (m + 1))‖ ≤ η ^ 2 := by
  have h1 := (hI.2 u).trans (p.inv_le (Nat.sub_le K 1))
  have hK := p.K2
  rwa [Nat.cast_sub (by omega), Nat.cast_one, p.αK] at h1

/-- The correction. -/
theorem Inv.corr (p : Par m C S lam h η α K) (hst : Step m W C) {Ψ : Space (m + 1) → Space (m + 1)} (hI : Inv C h η α K (K - 1) Ψ)
    {w : Space m → ℝ} {τ γ : Space m → Space m} {κ : Space m → ℝ} (hM : MoveBound w τ γ κ W η)
    (hw : ∀ u, ‖metric Ψ u - 1 + delta w τ γ κ u‖ ≤ η ^ 2 / 8) : Inv C h η α K 0 (next S lam Ψ (move w τ γ κ)) := by
  have hη := p.η0
  have hC := p.C1
  refine p.next hst p.η0 le_rfl (Inv.H_le p (K - 1)) hM hI.1 (c := 1) (y := η ^ 2 / 8) (z := α) ?_ (fun u => ?_) ?_ ?_ ?_
  · have h1 := Inv.H_le p (K - 1)
    have h2 : 16 * C * η ≤ S * η := by gcongr; exact p.SC
    rw [pow_zero, one_mul]
    nlinarith [mul_pos p.h0 (by linarith [p.S8] : 0 < S)]
  · rw [one_smul, add_sub_right_comm]; exact hw u
  · simp [abs_of_nonneg p.α0]
  · have h1 := p.corr
    simp only [pow_zero, sub_self, mul_zero, Nat.cast_zero, zero_mul, add_zero]
    linarith [mul_comm η ((1 / 2 : ℝ) ^ (K - 1) * η + h)]
  · simp only [pow_zero, sub_self, mul_zero, Nat.cast_zero, zero_mul, add_zero, sub_zero, abs_zero]
    nlinarith

theorem Inv.start (p : Par m C S lam h η α K) : Inv C h η α K 0 (id : Space (m + 1) → Space (m + 1)) := by
  have hη := p.η0
  have hC := p.C1
  have hh := p.h0
  refine ⟨frame_id (by positivity) (by positivity) (by positivity) (by positivity), fun u => ?_⟩
  rw [metric_id]
  simp only [Nat.cast_zero, zero_mul, sub_zero, one_smul, sub_self, norm_zero, pow_zero, mul_zero, add_zero]
  positivity

end ThickPoints.Qi
