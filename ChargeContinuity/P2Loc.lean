import ChargeContinuity.SkelD
import ChargeContinuity.A2Mean

/-!
# `StP2`: the local estimates of `StD1` for both work fields at once, and the ratio of the units (5.1)

* `Loc`: the parts of `LocEv` (`StD1`) which `StP2` uses. The averages are those with the pin `pinA` itself: at the dyadic radii `2^{-k}` they are the numbers `m_{z,r}` in the units `s_t(z,r)`.
* `loc`: `StD1` with one set of constants for both work fields.
* `unitS_ratio`: (5.1), `s_s(z,2^{-m}) ≤ e · s_t(z,2^{-m})` if `|t-s| m` is small.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist)
open ChargeContinuity.Skel
open ChargeContinuity.A1 (InT)
open scoped ENNReal

namespace ChargeContinuity.P2
variable {d : ℕ}

/-- the part of the local estimates of `StD1` which is used -/
structure Loc (M : ExtMetric (Space d)) (φ : PinDensity (Space d)) (g : Distr d) (χ : ℝ → ℝ) (t b₁ c₁ ρ C N : ℝ) (Φ : ℝ → ℝ) : Prop where
  low : ∀ x ∈ Metric.closedBall (0 : Space d) ρ, ∀ y ∈ Metric.closedBall (0 : Space d) ρ, ENNReal.ofReal (Real.exp (-(C * N)) * min ‖x - y‖ 1 ^ b₁) ≤ M (x, y)
  avg : ∀ k : ℕ, N ≤ k → ∀ x ∈ Metric.closedBall (0 : Space d) ρ, |smoothAvg (pinA d) g k x| ≤ C * k
  join : ∀ δ H k₀ : ℝ, 0 < δ → δ ≤ 1 → 0 ≤ k₀ → ∀ k : ℕ, C * (N + k₀) + Φ (1 / δ) ≤ k → ∀ x ∈ Metric.closedBall (0 : Space d) ρ, ∀ y ∈ Metric.closedBall (0 : Space d) ρ,
    RegPt φ g (chg χ t) δ H k₀ x → RegPt φ g (chg χ t) δ H k₀ y → ‖x - y‖ ≤ msh k →
      intDist M (Metric.ball x (5 * msh k)) x y ≤ ENNReal.ofReal (C * Real.exp (t * H - c₁ * δ * k))
  reach : ∀ δ H k₀ : ℝ, 0 < δ → δ ≤ 1 → 0 ≤ k₀ → ∀ k : ℕ, C * (N + k₀) + Φ (1 / δ) ≤ k → ∀ x ∈ Metric.closedBall (0 : Space d) ρ, RegPt φ g (chg χ t) δ H k₀ x →
    ∃ y, msh k ≤ ‖y - x‖ ∧ intDist M (Metric.ball x (5 * msh k)) x y ≤ ENNReal.ofReal (C * Real.exp (t * H - c₁ * δ * k))

theorem Loc.of_locEv {M : ExtMetric (Space d)} {φ : PinDensity (Space d)} {g : Distr d} {χ : ℝ → ℝ} {t b₁ c₁ ρ L w₀ N C C' C'' : ℝ} {Φ Φ' Φ'' : ℝ → ℝ} (h : LocEv M φ g χ t b₁ c₁ ρ L w₀ C N Φ) (h' : LocEv M (pinA d) g χ t b₁ c₁ ρ L w₀ C' N Φ')
    (hN : 0 ≤ N) (hC : C ≤ C'') (hC' : C' ≤ C'') (hΦ : ∀ x, 1 ≤ x → Φ x ≤ Φ'' x) : Loc M φ g χ t b₁ c₁ ρ C'' N Φ'' := by
  have hk : ∀ {δ k₀ : ℝ} {k : ℕ}, 0 < δ → δ ≤ 1 → 0 ≤ k₀ → C'' * (N + k₀) + Φ'' (1 / δ) ≤ k → C * (N + k₀) + Φ (1 / δ) ≤ k := fun {δ k₀ k} hδ hδ1 hk₀ h1 =>
    (add_le_add (mul_le_mul_of_nonneg_right hC (by positivity)) (hΦ _ ((one_le_div hδ).2 hδ1))).trans h1
  refine ⟨fun x hx y hy => le_trans (ENNReal.ofReal_le_ofReal ?_) (h.low x hx y hy), fun k hk x hx => (h'.avg k hk x hx).trans (by gcongr), fun δ H k₀ hδ hδ1 hk₀ k h1 x hx y hy hrx hry hxy => ?_, fun δ H k₀ hδ hδ1 hk₀ k h1 x hx hrx => ?_⟩
  · have h2 : 0 ≤ min ‖x - y‖ 1 ^ b₁ := Real.rpow_nonneg (le_min (norm_nonneg _) zero_le_one) _
    gcongr
  · exact (h.join δ H k₀ hδ hδ1 hk₀ k (hk hδ hδ1 hk₀ h1) x hx y hy hrx hry hxy).trans (by gcongr)
  · obtain ⟨y, hy, h2⟩ := h.reach δ H k₀ hδ hδ1 hk₀ k (hk hδ hδ1 hk₀ h1) x hx hrx
    exact ⟨y, hy, h2.trans (by gcongr)⟩

/-- **`StD1` for both work fields**, with one set of constants -/
theorem loc [NeZero d] (hD1 : StD1 d) (K : NoiseKernel d) : ∃ p₀ p₁ : ℝ, 0 < p₀ ∧ 0 < p₁ ∧ ∀ a b Λ : ℝ, ∃ b₁ c₁ : ℝ, 0 < b₁ ∧ 0 < c₁ ∧ c₁ ≤ 1 ∧
    ∀ (χ : ℝ → ℝ) (D : ℝ → Distr d → LSCMetric (Space d)) (β θ R : ℝ), IsWork K χ D a b β θ R p₀ p₁ → (∀ t ∈ Icc a b, |χ t| ≤ Λ) → ∀ (φ : PinDensity (Space d)) (ρ : ℝ), 0 < ρ →
      ∃ (C c : ℝ) (Φ : ℝ → ℝ), 0 < C ∧ 0 < c ∧ InT Φ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (g : Ω → Distr d), IsWorkField S g → ∀ t ∈ Icc a b, ∀ N : ℝ, 1 ≤ N →
        Off P (C * Real.exp (-(c * N))) fun ω => Loc (D t (g ω)).toExtMetric φ (g ω) χ t b₁ c₁ ρ C N Φ := by
  obtain ⟨p₀, p₁, hp₀, hp₁, h⟩ := hD1 K
  refine ⟨p₀, p₁, hp₀, hp₁, fun a b Λ => ?_⟩
  obtain ⟨b₁, c₁, hb₁, hc₁, hc₁', h⟩ := h a b Λ
  refine ⟨b₁, c₁, hb₁, hc₁, hc₁', fun χ D β θ R hW hΛ φ ρ hρ => ?_⟩
  have h1 := fun (ν : Nm d) (φ' : PinDensity (Space d)) => h χ D β θ R hW hΛ ν φ' ρ 0 1 hρ le_rfl one_pos
  choose C c Φ hC hc hΦ h1 using h1
  set ν₀ : Nm d := .sph
  set ν₁ : Nm d := .pin (pinA d)
  refine ⟨C ν₀ φ + C ν₀ (pinA d) + (C ν₁ φ + C ν₁ (pinA d)), min (min (c ν₀ φ) (c ν₀ (pinA d))) (min (c ν₁ φ) (c ν₁ (pinA d))), fun x => Φ ν₀ φ x + Φ ν₁ φ x, by have := hC ν₀ φ; have := hC ν₀ (pinA d); have := hC ν₁ φ; have := hC ν₁ (pinA d); positivity,
    lt_min (lt_min (hc _ _) (hc _ _)) (lt_min (hc _ _) (hc _ _)), (hΦ _ _).add (hΦ _ _), fun {Ω _ P} S g hg t ht N hN => ?_⟩
  have h00 := hC ν₀ φ
  have h01 := hC ν₀ (pinA d)
  have h10 := hC ν₁ φ
  have h11 := hC ν₁ (pinA d)
  have key : ∀ (ν : Nm d) (C' c' : ℝ) (Φ' : ℝ → ℝ), C ν φ + C ν (pinA d) ≤ C' → c' ≤ c ν φ → c' ≤ c ν (pinA d) → (∀ x, 1 ≤ x → Φ ν φ x ≤ Φ' x) →
      Off P (C' * Real.exp (-(c' * N))) fun ω => Loc (D t (nf S ν ω)).toExtMetric φ (nf S ν ω) χ t b₁ c₁ ρ C' N Φ' := fun ν C' c' Φ' h2 h3 h4 h5 => by
    have hc1 := hC ν φ
    have hc2 := hC ν (pinA d)
    refine (((h1 ν φ S t ht N hN).and (h1 ν (pinA d) S t ht N hN) (by positivity) (by positivity)).mono fun ω h6 => Loc.of_locEv h6.1 h6.2 (by linarith) (by linarith) (by linarith) h5).le ?_
    have e1 : Real.exp (-(c ν φ * N)) ≤ Real.exp (-(c' * N)) := by gcongr
    have e2 : Real.exp (-(c ν (pinA d) * N)) ≤ Real.exp (-(c' * N)) := by gcongr
    calc _ ≤ C ν φ * Real.exp (-(c' * N)) + C ν (pinA d) * Real.exp (-(c' * N)) := by gcongr
      _ = (C ν φ + C ν (pinA d)) * Real.exp (-(c' * N)) := by ring
      _ ≤ _ := by gcongr
  obtain ⟨ν, hν, rfl⟩ := hg.exists_nf
  rcases hν with rfl | rfl
  · exact key ν₀ _ _ _ (by linarith) ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_left _ _).trans (min_le_right _ _)) fun x hx => by linarith [(hΦ ν₁ φ).pos hx]
  · exact key ν₁ _ _ _ (by linarith) ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _)) fun x hx => by linarith [(hΦ ν₀ φ).pos hx]

/-! ### The units -/

/-- at the radius `2^{-k}` the number `m_{z,r}` is the average `h_k(z)` with the density `η` -/
theorem pinM_msh (hd : 0 < d) (η : PinDensity (Space d)) (g : Distr d) (z : Space d) (k : ℕ) : pinM η g z (msh k) = smoothAvg η g k z := by
  rw [smoothAvg, Can.similar_eq hd]; rfl

/-- **(5.1)**: `|log s_s/s_t| ≤ |t-s| m (q log 2 + C) ≤ 1` at the radius `2^{-m}` -/
theorem unitS_ratio (hd : 0 < d) {χ : ℝ → ℝ} {g : Distr d} {z : Space d} {s t q C : ℝ} {m : ℕ} (hχ : |χ t - χ s| ≤ q * |t - s|) (hm : |smoothAvg (pinA d) g m z| ≤ C * m) (h : |t - s| * (m * (q + C)) ≤ 1) :
    unitS (pinA d) χ s g z (msh m) ≤ Real.exp 1 * unitS (pinA d) χ t g z (msh m) := by
  have hl : Real.log (msh m) = -(m * Real.log 2) := by rw [msh, Real.log_pow, Real.log_inv]; ring
  rw [unitS, unitS, pinM_msh hd, Real.rpow_def_of_pos (msh_pos m), Real.rpow_def_of_pos (msh_pos m), hl, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hl0 : 0 ≤ Real.log 2 := by positivity
  have hl1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  set A := smoothAvg (pinA d) g m z
  have h1 : (χ t - χ s) * (m * Real.log 2) ≤ q * |t - s| * m := by
    calc (χ t - χ s) * (m * Real.log 2) ≤ |χ t - χ s| * (m * Real.log 2) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |χ t - χ s| * m := by gcongr; exact mul_le_of_le_one_right hm0 hl1
      _ ≤ _ := by gcongr
  have h2 : (s - t) * A ≤ |t - s| * (C * m) := by
    calc (s - t) * A ≤ |(s - t) * A| := le_abs_self _
      _ = |t - s| * |A| := by rw [abs_mul, abs_sub_comm]
      _ ≤ _ := by gcongr
  nlinarith

end ChargeContinuity.P2
