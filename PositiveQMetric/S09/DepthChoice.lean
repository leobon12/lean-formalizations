import GaussianLQG.Uniform.Holder.Lp
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# SV-09.21: fixed surgery depths

The numerical parameter choice in the proof of Proposition 9.3, after
(9.15), paper text lines 1957–1960. First fix the ratio `D = A / B`,
then choose its magnitude `B`. All choices precede the cutoffs, target
depth, penalty parameter and tail parameter.

The square-root absorption reuses
`GaussianLQG.Uniform.Holder.exp_sqrt_le`. The variance is only a real
parameter below the three-term bound (9.15); no network estimate is
postulated here.
-/

noncomputable section

namespace PositiveQMetric

/-- The noncircular numerical choice in SV-09.21. -/
theorem exists_concentration_depth_coefficients {a₁ a₂ C₁ C₂ C₃ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hC₁ : 0 ≤ C₁)
    (C₀ L₀ : ℕ) :
    ∃ D B A : ℝ, 1 < D ∧ 0 < B ∧ A = D * B ∧
      a₁ * D > C₁ ∧
      4 ≤ a₁ * A - C₁ * B - C₂ * Real.sqrt (A + 1) ∧
      4 ≤ a₂ * B - C₃ * Real.sqrt (A + 1) ∧
      6 ≤ (A - 1) * Real.log 2 ∧
      (C₀ : ℝ) + 2 ≤ A ∧ (L₀ : ℝ) ≤ B := by
  let D : ℝ := 2 + (C₁ + 1) / a₁
  have hD : 1 < D := by
    have : 0 < (C₁ + 1) / a₁ := by positivity
    dsimp [D]
    linarith
  have hDpos : 0 < D := by linarith
  have hmargin : 1 ≤ a₁ * D - C₁ := by
    dsimp [D]
    rw [mul_add, mul_div_cancel₀ _ ha₁.ne']
    linarith
  let q₁ : ℝ := 1 / D
  let q₂ : ℝ := a₂ / D
  have hq₁ : 0 < q₁ := by dsimp [q₁]; positivity
  have hq₂ : 0 < q₂ := by dsimp [q₂]; positivity
  have hq₁D : q₁ * D = 1 := by dsimp [q₁]; field_simp
  have hq₂D : q₂ * D = a₂ := by dsimp [q₂]; field_simp
  let b₁ : ℝ := 2 * (4 + q₁ / 2 + C₂ ^ 2 / (2 * q₁))
  let b₂ : ℝ := 2 * (4 + q₂ / 2 + C₃ ^ 2 / (2 * q₂)) / a₂
  let b₃ : ℝ := (1 + 6 / Real.log 2) / D
  let b₄ : ℝ := ((C₀ : ℝ) + 2) / D
  let B : ℝ := max 1 (max b₁ (max b₂ (max b₃ (max b₄ (L₀ : ℝ)))))
  have hB1 : 1 ≤ B := le_max_left _ _
  have hb₁ : b₁ ≤ B := le_max_of_le_right (le_max_left _ _)
  have hb₂ : b₂ ≤ B := le_max_of_le_right
    (le_max_of_le_right (le_max_left _ _))
  have hb₃ : b₃ ≤ B := le_max_of_le_right
    (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  have hb₄ : b₄ ≤ B := le_max_of_le_right
    (le_max_of_le_right (le_max_of_le_right
      (le_max_of_le_right (le_max_left _ _))))
  have hBL₀ : (L₀ : ℝ) ≤ B := le_max_of_le_right
    (le_max_of_le_right (le_max_of_le_right
      (le_max_of_le_right (le_max_right _ _))))
  have hB : 0 < B := by linarith
  have hx : 0 ≤ D * B + 1 := by positivity
  have hroot₁ := GaussianLQG.Uniform.Holder.exp_sqrt_le hq₁ C₂ hx
  have hroot₂ := GaussianLQG.Uniform.Holder.exp_sqrt_le hq₂ C₃ hx
  have hmul₁ : q₁ * (D * B + 1) = B + q₁ := by
    nlinarith only [congrArg (fun z => z * B) hq₁D]
  have hmul₂ : q₂ * (D * B + 1) = a₂ * B + q₂ := by
    nlinarith only [congrArg (fun z => z * B) hq₂D]
  have hhalf₁ : q₁ / 2 * (D * B + 1) = (B + q₁) / 2 := by
    linarith only [hmul₁]
  have hhalf₂ : q₂ / 2 * (D * B + 1) = (a₂ * B + q₂) / 2 := by
    linarith only [hmul₂]
  simp only [neg_mul, hmul₁, hhalf₁] at hroot₁
  simp only [neg_mul, hmul₂, hhalf₂] at hroot₂
  have hfirst : 4 ≤ a₁ * (D * B) - C₁ * B - C₂ * Real.sqrt (D * B + 1) := by
    have hmarB := mul_le_mul_of_nonneg_right hmargin hB.le
    dsimp [b₁] at hb₁
    linarith only [hmarB, hroot₁, hb₁]
  have hsecond : 4 ≤ a₂ * B - C₃ * Real.sqrt (D * B + 1) := by
    have hb := (div_le_iff₀ ha₂).mp hb₂
    linarith only [hb, hroot₂]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hthird : 6 ≤ (D * B - 1) * Real.log 2 := by
    have hb := (div_le_iff₀ hDpos).mp hb₃
    have := mul_le_mul_of_nonneg_right hb hlog.le
    rw [add_mul, one_mul, div_mul_cancel₀ _ hlog.ne'] at this
    linarith only [this]
  have hfourth : (C₀ : ℝ) + 2 ≤ D * B := by
    exact (div_le_iff₀ hDpos).mp hb₄ |>.trans_eq (mul_comm B D)
  exact ⟨D, B, D * B, hD, hB, rfl, by linarith,
    hfirst, hsecond, hthird, hfourth, hBL₀⟩

/-- The three terms of (9.15) after fixing admissible coefficients.
The real variables `k,l` permit direct use with the natural ceilings. -/
theorem concentration_depth_numeric_bound {a₁ a₂ C₁ C₂ C₃ A B : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hA : 0 < A) (hB : 0 < B)
    (hp₁ : 4 ≤ a₁ * A - C₁ * B - C₂ * Real.sqrt (A + 1))
    (hp₂ : 4 ≤ a₂ * B - C₃ * Real.sqrt (A + 1))
    (hp₃ : 6 ≤ (A - 1) * Real.log 2)
    {s lam u m k l : ℝ} (hu : 1 ≤ u) (hs : 1 ≤ s) (hsu : s ≤ u)
    (hlam : lam ^ 2 ≤ u) (hm : m ≤ u)
    (hk₀ : A * u ≤ k) (hk₁ : k ≤ A * u + 1)
    (hl₀ : B * u ≤ l) (hl₁ : l ≤ B * u + 1) :
    Real.exp (2 * (s - 1)) *
        Real.exp (C₁ * l - a₁ * k + C₂ * Real.sqrt k) +
      Real.exp (2 * (s - 1)) *
        Real.exp (-a₂ * l + C₃ * Real.sqrt k) +
      lam ^ 2 * (2 : ℝ) ^ (m - k) * (k + s + l + 1) ^ 2 ≤
        (Real.exp C₁ + 1 + 6 * (A + B + 4) ^ 2) * Real.exp (-u) := by
  have hu₀ : 0 ≤ u := by linarith only [hu]
  have hk : 0 ≤ k := (by positivity : 0 ≤ A * u).trans hk₀
  have hl : 0 ≤ l := (by positivity : 0 ≤ B * u).trans hl₀
  have hroot : Real.sqrt k ≤ Real.sqrt (A + 1) * u := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ A + 1)]
      have hu₂ : u ≤ u ^ 2 := by nlinarith only [hu]
      have hmult := mul_le_mul_of_nonneg_left hu₂ (by positivity : 0 ≤ A + 1)
      nlinarith only [hk₁, hu, hmult]
  have hfirstexp :
      2 * (s - 1) + (C₁ * l - a₁ * k + C₂ * Real.sqrt k) ≤ C₁ - 2 * u := by
    have hp := mul_le_mul_of_nonneg_right hp₁ hu₀
    have hcl := mul_le_mul_of_nonneg_left hl₁ hC₁
    have hak := mul_le_mul_of_nonneg_left hk₀ ha₁.le
    have hcr := mul_le_mul_of_nonneg_left hroot hC₂
    linarith only [hp, hcl, hak, hcr, hsu]
  have hsecondexp :
      2 * (s - 1) + (-a₂ * l + C₃ * Real.sqrt k) ≤ -2 * u := by
    have hp := mul_le_mul_of_nonneg_right hp₂ hu₀
    have hal := mul_le_mul_of_nonneg_left hl₀ ha₂.le
    have hcr := mul_le_mul_of_nonneg_left hroot hC₃
    linarith only [hp, hal, hcr, hsu]
  have hfirst : Real.exp (2 * (s - 1)) *
      Real.exp (C₁ * l - a₁ * k + C₂ * Real.sqrt k) ≤
        Real.exp C₁ * Real.exp (-u) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [hfirstexp, hu₀]
  have hsecond : Real.exp (2 * (s - 1)) *
      Real.exp (-a₂ * l + C₃ * Real.sqrt k) ≤ Real.exp (-u) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [hsecondexp, hu₀]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpower : (2 : ℝ) ^ (m - k) ≤ Real.exp (-6 * u) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    apply Real.exp_le_exp.mpr
    have hmk := mul_le_mul_of_nonneg_left
      (show m - k ≤ -(A - 1) * u by linarith only [hm, hk₀]) hlog.le
    have hp := mul_le_mul_of_nonneg_right hp₃ hu₀
    nlinarith only [hmk, hp]
  have hsum : k + s + l + 1 ≤ (A + B + 4) * u := by
    linarith only [hk₁, hl₁, hsu, hu]
  have hsum₀ : 0 ≤ k + s + l + 1 := by linarith only [hk, hl, hs]
  have hsquare : (k + s + l + 1) ^ 2 ≤ ((A + B + 4) * u) ^ 2 := by
    exact (sq_le_sq₀ hsum₀ (by positivity)).mpr hsum
  have hpoly : u ^ 3 ≤ 6 * Real.exp u := by
    have hp := Real.pow_div_factorial_le_exp u hu₀ 3
    norm_num only [Nat.factorial_succ, Nat.factorial_zero, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one, mul_one] at hp
    linarith only [hp]
  have hthird : lam ^ 2 * (2 : ℝ) ^ (m - k) * (k + s + l + 1) ^ 2 ≤
      (6 * (A + B + 4) ^ 2) * Real.exp (-u) := by
    calc
      _ ≤ u * Real.exp (-6 * u) * ((A + B + 4) * u) ^ 2 := by
        gcongr
      _ = (A + B + 4) ^ 2 * Real.exp (-6 * u) * u ^ 3 := by ring
      _ ≤ (A + B + 4) ^ 2 * Real.exp (-6 * u) * (6 * Real.exp u) := by
        exact mul_le_mul_of_nonneg_left hpoly (by positivity)
      _ = (6 * (A + B + 4) ^ 2) * Real.exp (-5 * u) := by
        rw [show -5 * u = -6 * u + u by ring, Real.exp_add]
        ring
      _ ≤ (6 * (A + B + 4) ^ 2) * Real.exp (-u) := by
        gcongr
        linarith only [hu₀]
  nlinarith only [hfirst, hsecond, hthird]

/-- SV-09.21 with every numerical constant fixed before `s,lam,t,n,m`.
The factor `exp (2 * (s-1))` is exactly `Rₙ²` when `s = 1 + log Rₙ`.
The real parameter `V` can therefore be the variance bounded in (9.15).
The choices work with `c = 1` and `κ₀ = 1/2`. -/
theorem exists_fixed_concentration_depths {a₁ a₂ C₁ C₂ C₃ Cᵥ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hCᵥ : 0 ≤ Cᵥ)
    (C₀ L₀ : ℕ) :
    ∃ A B C c κ₀ : ℝ,
      0 < A ∧ 0 < B ∧ 0 < C ∧ 0 < c ∧ 0 < κ₀ ∧ κ₀ ≤ 1 / 2 ∧
      4 ≤ a₁ * A - C₁ * B - C₂ * Real.sqrt (A + 1) ∧
      4 ≤ a₂ * B - C₃ * Real.sqrt (A + 1) ∧
      6 ≤ (A - 1) * Real.log 2 ∧ (C₀ : ℝ) + 2 ≤ A ∧ (L₀ : ℝ) ≤ B ∧
      ∀ (s lam t : ℝ) (n m : ℕ),
        1 ≤ s → 1 ≤ lam → 1 ≤ t → (m : ℝ) ≤ κ₀ * s →
        let u := s + lam ^ 2 + t
        let K := ⌈A * u⌉₊
        let L := ⌈B * u⌉₊
        L₀ ≤ L ∧ m + C₀ ≤ K ∧
        ∀ V : ℝ, K ≤ n →
          V ≤ Cᵥ *
            (Real.exp (2 * (s - 1)) *
                Real.exp (C₁ * L - a₁ * K + C₂ * Real.sqrt K) +
              Real.exp (2 * (s - 1)) *
                Real.exp (-a₂ * L + C₃ * Real.sqrt K) +
              lam ^ 2 * (2 : ℝ) ^ ((m : ℝ) - K) *
                ((K : ℝ) + s + L + 1) ^ 2) →
          V ≤ C * Real.exp (-c * u) := by
  obtain ⟨D, B, A, hD, hB, hAB, hDa, hp₁, hp₂, hp₃, hAC₀, hBL₀⟩ :=
    exists_concentration_depth_coefficients ha₁ ha₂ hC₁ C₀ L₀
  have hA : 0 < A := by
    have : (0 : ℝ) ≤ C₀ := by positivity
    linarith only [hAC₀, this]
  let J : ℝ := Real.exp C₁ + 1 + 6 * (A + B + 4) ^ 2
  have hJ : 0 < J := by dsimp [J]; positivity
  refine ⟨A, B, (Cᵥ + 1) * J, 1, 1 / 2,
    hA, hB, by positivity, by norm_num, by norm_num, le_rfl,
    hp₁, hp₂, hp₃, hAC₀, hBL₀, ?_⟩
  intro s lam t n m hs hlam ht hm
  let u : ℝ := s + lam ^ 2 + t
  let K : ℕ := ⌈A * u⌉₊
  let L : ℕ := ⌈B * u⌉₊
  have hu : 1 ≤ u := by dsimp [u]; nlinarith only [hs, ht, sq_nonneg lam]
  have hu₀ : 0 ≤ u := by linarith only [hu]
  have hsu : s ≤ u := by dsimp [u]; linarith only [ht, sq_nonneg lam]
  have hlamu : lam ^ 2 ≤ u := by dsimp [u]; linarith only [hs, ht]
  have hmu : (m : ℝ) ≤ u := by
    have hms : (m : ℝ) ≤ s := by linarith only [hm, hs]
    exact hms.trans hsu
  have hk₀ : A * u ≤ (K : ℝ) := Nat.le_ceil _
  have hk₁ : (K : ℝ) ≤ A * u + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hl₀ : B * u ≤ (L : ℝ) := Nat.le_ceil _
  have hl₁ : (L : ℝ) ≤ B * u + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hL : L₀ ≤ L := by
    have hBu : B ≤ B * u := by nlinarith only [hu, hB]
    have : (L₀ : ℝ) ≤ L := hBL₀.trans (hBu.trans hl₀)
    exact_mod_cast this
  have hK : m + C₀ ≤ K := by
    have hp := mul_le_mul_of_nonneg_right hAC₀ hu₀
    have hC₀u := mul_le_mul_of_nonneg_left hu (show (0 : ℝ) ≤ C₀ by positivity)
    have : (m : ℝ) + C₀ ≤ (K : ℝ) := by
      linarith only [hp, hC₀u, hmu, hk₀, hu₀]
    exact_mod_cast this
  change L₀ ≤ L ∧ m + C₀ ≤ K ∧ _
  refine ⟨hL, hK, ?_⟩
  intro V _hKn hV
  have hnum := concentration_depth_numeric_bound ha₁ ha₂ hC₁ hC₂ hC₃ hA hB
    hp₁ hp₂ hp₃ hu hs hsu hlamu hmu hk₀ hk₁ hl₀ hl₁
  have hv := hV.trans (mul_le_mul_of_nonneg_left hnum hCᵥ)
  have hnonneg : 0 ≤ J * Real.exp (-u) := by positivity
  change V ≤ (Cᵥ + 1) * J * Real.exp (-1 * u)
  rw [neg_one_mul]
  change V ≤ (Cᵥ + 1) * J * Real.exp (-u)
  change V ≤ Cᵥ * (J * Real.exp (-u)) at hv
  nlinarith only [hv, hnonneg]

end PositiveQMetric

#print axioms PositiveQMetric.exists_concentration_depth_coefficients
#print axioms PositiveQMetric.concentration_depth_numeric_bound
#print axioms PositiveQMetric.exists_fixed_concentration_depths
