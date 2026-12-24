import ChargeContinuity.P6Geo
import ChargeContinuity.P6Ind

/-!
# `StP6`, part 4: the conclusion for one realization

`Ev2`, `Ev4`, `Ev5` are the events of `StP2`, `StP4`, `StP5` (their texts); `det` is `StP6` on the intersection of these events, with the depths `m_i = QN·Lg^i`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory PositiveQMetric StrongConfluence
open NonposCharge (intDist)
open ChargeContinuity.Skel
open scoped ENNReal NNReal

namespace ChargeContinuity.P6

variable {d : ℕ}

/-- the event of `StP2` at the depth `n` -/
def Ev2 (D E : ExtMetric (Space d)) (φ : PinDensity (Space d)) (g : Distr d) (qs C₀ c₀ ρ : ℝ) (Φ : ℝ → ℝ) (n : ℕ) : Prop :=
  ∀ (P : ℝ → Space d) (u v : ℝ) (V : Set (Space d)) (w : Space d → ℝ) (δ H k₀ : ℝ),
    IsPath D P u v → MapsTo P (Icc u v) (Metric.closedBall 0 ρ) → Metric.cthickening (Real.exp (-(c₀ * δ * n))) (P '' Icc u v) ⊆ V →
    0 < δ → δ ≤ 1 → 0 ≤ H → 0 ≤ k₀ → H + k₀ + Φ (1 / δ) ≤ c₀ * δ * n → RegPt φ g qs δ H k₀ (P u) → RegPt φ g qs δ H k₀ (P v) →
    (∀ x ∈ Metric.cthickening (Real.exp (-(c₀ * δ * n))) (P '' Icc u v), 0 < w x ∧ |Real.log (w x)| ≤ c₀ * δ * n) →
    (∀ x ∈ Metric.cthickening (Real.exp (-(c₀ * δ * n))) (P '' Icc u v), ∀ y ∈ Metric.cthickening (Real.exp (-(c₀ * δ * n))) (P '' Icc u v), ‖x - y‖ ≤ Real.exp (-(c₀ * δ * n)) →
      |Real.log (w x) - Real.log (w y)| ≤ Real.exp (c₀ * δ * n) * ‖x - y‖) →
    wlen D w P u v ≤ ENNReal.ofReal (Real.exp (c₀ * δ * n)) →
      wdist E w V (P u) (P v) ≤ ENNReal.ofReal C₀ * wlen D w P u v + ENNReal.ofReal (Real.exp (-(c₀ * δ * n)))

/-- the event of `StP4` -/
def Ev4 (D : ExtMetric (Space d)) (φ : PinDensity (Space d)) (g : Distr d) (qt qs : ℝ) (U Kc : Set (Space d)) (w : Space d → ℝ) (δ₀ C₁₀ : ℝ) (N : ℕ) : Prop :=
  ∀ (P : ℝ → Space d) (u v : ℝ), IsMin D w U P u v → P u ∈ Kc → P v ∈ Kc → wdist D w U (P u) (P v) ≤ ENNReal.ofReal (Real.exp N) → 4 * Real.exp (-N) < ‖P u - P v‖ →
    (∀ q ∈ Icc u v, Real.exp (-(C₁₀ * N)) ≤ Metric.infDist (P q) Uᶜ) ∧
    ∀ u' v', IsTrim P u v (Real.exp (-N)) u' v' → ∀ q ∈ Icc u' v', RegPt φ g qt δ₀ 0 (C₁₀ * N) (P q) ∧ RegPt φ g qs δ₀ 0 (C₁₀ * N) (P q)

/-- the event of `StP5` at the depth `m` -/
def Ev5 (D E : ExtMetric (Space d)) (U Kc : Set (Space d)) (w : Space d → ℝ) (A cS C₁₃ b' ε : ℝ) (N m : ℕ) : Prop :=
  ∀ (P : ℝ → Space d) (u v u' v' : ℝ), IsMin D w U P u v → P u ∈ Kc → P v ∈ Kc → wdist D w U (P u) (P v) ≤ ENNReal.ofReal (Real.exp N) →
    4 * Real.exp (-N) < ‖P u - P v‖ → IsTrim P u v (Real.exp (-N)) u' v' → ∀ q e, u' ≤ q → q ≤ e → e ≤ v' → 4 * A⁻¹ ^ m < ‖P q - P e‖ →
      ∃ q₁ s₁ s₂, q ≤ s₁ ∧ s₁ ≤ s₂ ∧ s₂ ≤ q₁ ∧ q₁ ≤ e ∧ ENNReal.ofReal (Real.exp (-(C₁₃ * m))) ≤ wlen D w P q q₁ ∧
        ENNReal.ofReal cS * wlen D w P q q₁ ≤ wlen D w P s₁ s₂ ∧
        wdist E w U (P s₁) (P s₂) ≤ ENNReal.ofReal (b' + ε / 6) * wlen D w P s₁ s₂

/-- the requirements on the fixed numbers; `F2 = Φ_{P2}(1/δ₀)`, `FL = Φ_{D1}(1/δ₀)` -/
structure Num (W δ₀ C₁₀ c₂ F2 CL FL c₁ κ C₁₃ : ℝ) (Lg Q : ℕ) : Prop where
  W_ge : 1 ≤ W
  δ_pos : 0 < δ₀
  δ_le : δ₀ ≤ 1
  C₁₀_pos : 0 < C₁₀
  CL_pos : 0 < CL
  F2_pos : 0 ≤ F2
  FL_pos : 0 ≤ FL
  c₁_le : c₁ ≤ 1
  κ_pos : 0 < κ
  κ_two : κ ≤ c₂ * δ₀
  κ_loc : κ ≤ c₁ * δ₀ / 2
  Lg_one : 1 ≤ Lg
  Lg_ge : C₁₃ + 1 ≤ κ * Lg
  Q_one : 1 ≤ Q
  Q_two : W * (3 + C₁₀) + C₁₀ + F2 + 1 ≤ κ * Q
  Q_near : CL * (1 + C₁₀) + FL + 2 ≤ Q
  Q_ball : 2 * C₁₀ + 8 ≤ Q
  Q_cost : W * (2 + C₁₀) + 2 * CL + 2 ≤ κ * Q

theorem det {D E : ExtMetric (Space d)} {φ : PinDensity (Space d)} {g : Distr d} {qt qs : ℝ} {U Kc : Set (Space d)} {w : Space d → ℝ} {p ρ m₀ b₁ c₁ W δ₀ C₁₀ c₂ C₂ CL κ A cS C₁₃ b' ε : ℝ} {Pl : Set (Space d)} {Φ₂ ΦL : ℝ → ℝ} {Lg Q N J : ℕ}
    (hc : Num W δ₀ C₁₀ c₂ (Φ₂ (1 / δ₀)) CL (ΦL (1 / δ₀)) c₁ κ C₁₃ Lg Q) (hDs : A6.Std D U w p Pl m₀ b₁) (hEs : A6.Std E U w p Pl m₀ b₁) (hKc : Kc ⊆ U) (hUρ : U ⊆ Metric.closedBall 0 ρ)
    (hW : ∀ T : ℝ, 0 ≤ T → ∀ x : Space d, Real.exp (-T) ≤ A6.clr U x → 1 ≤ w x ∧ Real.log (w x) ≤ W * (1 + T) ∧ ∀ y, ‖x - y‖ ≤ A6.clr U x / 2 → |Real.log (w x) - Real.log (w y)| ≤ W * Real.exp T * ‖x - y‖)
    (hA : 2 ≤ A) (hb' : 1 ≤ b') (hε : 0 < ε) (hC₂ : 0 ≤ C₂) (hcS : 0 < cS) (hcS1 : cS < 1) (hN : 1 ≤ N) (hNε : Real.exp (-(N : ℝ)) ≤ cS * ε / 12) (hJ : C₂ * (1 - cS / 2) ^ J ≤ ε / 6)
    (hL : LocP E φ g qs b₁ c₁ ρ CL N ΦL) (h2 : Ev2 D E φ g qs C₂ c₂ ρ Φ₂ (Q * N * Lg ^ J)) (h4 : Ev4 D φ g qt qs U Kc w δ₀ C₁₀ N) (h5 : ∀ i < J, Ev5 D E U Kc w A cS C₁₃ b' ε N (Q * N * Lg ^ i)) :
    ∀ x ∈ Kc, ∀ y ∈ Kc, wdist D w U x y ≤ ENNReal.ofReal (Real.exp N) → ∃ x' ∈ U, ∃ y' ∈ U, ‖x - x'‖ + ‖y - y'‖ ≤ 4 * Real.exp (-N) ∧
      wdist E w U x' y' ≤ ENNReal.ofReal (b' + ε) * wdist D w U x y + ENNReal.ofReal (Real.exp (-(κ * N))) := by
  intro x hx y hy hxy
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hκ := hc.κ_pos
  have hW1 := hc.W_ge
  rcases le_or_gt ‖x - y‖ (4 * Real.exp (-N)) with hnear | hfar
  · refine ⟨x, hKc hx, x, hKc hx, by rw [sub_self, norm_zero, zero_add, norm_sub_rev]; exact hnear, ?_⟩
    rw [A6.wdist_self E w (hKc hx)]; exact bot_le
  obtain ⟨P, hP, rfl, rfl⟩ := hDs.exists_minimizer (hxy.trans_lt ENNReal.ofReal_lt_top)
  set ℓ := (wdist D w U (P 0) (P 1)).toReal
  have hPm : IsMin D w U P 0 1 := ⟨hP.toIsPath, hP.mapsTo, by rw [hP.total]; exact ENNReal.ofReal_toReal (hxy.trans_lt ENNReal.ofReal_lt_top).ne⟩
  have hcont : ContinuousOn P (Icc 0 1) := NonposCharge.Proofs.isCurve_continuousOn hDs.reg hP.toIsPath.curve
  obtain ⟨u', v', ht⟩ := exists_trim zero_le_one hcont (Real.exp_pos (-(N : ℝ))).le
  obtain ⟨hclr, hreg⟩ := h4 P 0 1 hPm hx hy hxy hfar
  have hreg := hreg u' v' ht
  -- the depths
  have hdep : ∀ i : ℕ, (Q : ℝ) * N ≤ ((Q * N * Lg ^ i : ℕ) : ℝ) := fun i => by
    push_cast
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by exact_mod_cast hc.Lg_one))
  have hC10 := hc.C₁₀_pos
  have hk₀ : 0 ≤ C₁₀ * N := by positivity
  have hI : ∀ {q}, u' ≤ q → q ≤ v' → q ∈ Icc (0 : ℝ) 1 := fun h1 h2 => ⟨ht.left.trans h1, h2.trans ht.right⟩
  -- a lower bound which is linear in `N` goes to every depth
  have hlin : ∀ (i : ℕ) (α β r : ℝ), 0 ≤ β → 0 ≤ r → α + β ≤ r * Q → α * N + β ≤ r * ((Q * N * Lg ^ i : ℕ) : ℝ) := fun i α β r hβ hr h => by
    calc α * N + β ≤ (α + β) * N := by nlinarith
      _ ≤ r * Q * N := by gcongr
      _ = r * (Q * N) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hdep i) hr
  have key := amplify (C₀ := C₂) (b' := b') (ε := ε) (cS := cS) (κ := κ) (C₁₃ := C₁₃) (M := Q * N) (Lg := Lg) (J := J) (ρ := fun i => 4 * A⁻¹ ^ (Q * N * Lg ^ i)) hDs.reg hEs hP ht.left ht.right hb' hε hC₂ hcS hcS1 hc.Lg_ge hc.Lg_one ?_ ?_ ?_ ?_ J le_rfl u' v' le_rfl ht.le le_rfl
  · refine ⟨P u', hP.mapsTo (hI le_rfl ht.le), P v', hP.mapsTo (hI ht.le le_rfl), ?_, key.trans (add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) ?_) (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)))⟩
    · have h1 := ht.near_left
      have h2 := ht.near_right
      rw [norm_sub_rev] at h1 h2
      linarith [Real.exp_pos (-(N : ℝ))]
    · exact (A6.wlen_sub_le hDs.reg hDs.cont hDs.wpos hP.toIsPath hP.mapsTo ht.left ht.le ht.right).trans hPm.eq.le
    · have h1 : (1 : ℝ) ≤ Q := by exact_mod_cast hc.Q_one
      have h2 : (N : ℝ) ≤ Q * N := le_mul_of_one_le_left (by linarith) h1
      exact neg_le_neg (mul_le_mul_of_nonneg_left (h2.trans (hdep _)) hκ.le)
  · refine le_trans (Real.exp_le_exp.2 (neg_le_neg ?_)) hNε
    exact_mod_cast Nat.le_mul_of_pos_left N (by have := hc.Q_one; omega)
  · -- `StP2` at the finest depth
    intro q e hq hqe he
    set n := Q * N * Lg ^ J
    have hsub : Icc q e ⊆ Icc 0 1 := Icc_subset_Icc (ht.left.trans hq) (he.trans ht.right)
    have h1 : κ * (n : ℝ) ≤ c₂ * δ₀ * n := mul_le_mul_of_nonneg_right hc.κ_two (Nat.cast_nonneg _)
    have h3 := hlin J (W * (3 + C₁₀) + C₁₀ + 1) (Φ₂ (1 / δ₀)) κ hc.F2_pos hκ.le (by linarith [hc.Q_two])
    have h6 : 0 ≤ W * C₁₀ * N := by positivity
    have h7 : 0 ≤ W * N := by positivity
    have hT := tube_ok (T := C₁₀ * N) (s := c₂ * δ₀ * n) (isCompact_Icc.image_of_continuousOn (hcont.mono hsub)) hW1 hW hk₀ (by nlinarith [hc.F2_pos]) (by
      rintro _ ⟨r, hr, rfl⟩; exact hclr r (hsub hr))
    refine (h2 P q e U w δ₀ 0 (C₁₀ * N) (A7.isPath_sub hP.toIsPath (ht.left.trans hq) hqe (he.trans ht.right)) (fun r hr => hUρ (hP.mapsTo (hsub hr))) hT.1 hc.δ_pos hc.δ_le le_rfl hk₀ ?_ (hreg q ⟨hq, hqe.trans he⟩).2 (hreg e ⟨hq.trans hqe, he⟩).2
      hT.2.1 hT.2.2 ?_).trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg h1))))
    · nlinarith
    · refine ((A6.wlen_sub_le hDs.reg hDs.cont hDs.wpos hP.toIsPath hP.mapsTo (ht.left.trans hq) hqe (he.trans ht.right)).trans hPm.eq.le).trans (hxy.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)))
      nlinarith [hc.F2_pos]
  · -- the join
    intro i _ q e hq hqe he hqe'
    have hCL := hc.CL_pos
    have hWC : 0 ≤ W * C₁₀ := by positivity
    refine near_of_join (T := C₁₀ * N) (k₀ := C₁₀ * N) hL hUρ hW hc.δ_pos hc.δ_le hk₀ hk₀ hA hc.c₁_le ?_ ?_ ?_ ?_ (hclr q (hI hq (hqe.trans he))) (hP.mapsTo (hI (hq.trans hqe) he)) (hreg q ⟨hq, hqe.trans he⟩).2 (hreg e ⟨hq.trans hqe, he⟩).2 hqe'
    · have := hlin i (CL * (1 + C₁₀)) (ΦL (1 / δ₀) + 2) 1 (by linarith [hc.FL_pos]) zero_le_one (by linarith [hc.Q_near])
      linarith
    · have := hlin i 0 2 1 two_pos.le zero_le_one (by linarith [hc.Q_ball])
      have h1 : (2 : ℝ) ≤ ((Q * N * Lg ^ i : ℕ) : ℝ) := by linarith
      exact_mod_cast h1
    · have := hlin i (2 * C₁₀) 8 1 (by norm_num) zero_le_one (by linarith [hc.Q_ball])
      linarith
    · have h1 := hlin i (W * C₁₀) (W * 2 + 2 * CL + 2) κ (by positivity) hκ.le (by linarith [hc.Q_cost])
      have h2 : κ * ((Q * N * Lg ^ i : ℕ) : ℝ) ≤ c₁ * δ₀ / 2 * ((Q * N * Lg ^ i : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hc.κ_loc (Nat.cast_nonneg _)
      linarith
  · exact fun i hi q e hq hqe he h => h5 i hi P 0 1 u' v' hPm hx hy hxy hfar ht q e hq hqe he h

end ChargeContinuity.P6
