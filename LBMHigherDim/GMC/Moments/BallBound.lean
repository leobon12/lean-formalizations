import LBMHigherDim.GMC.Moments.Limit
import GMCTilings.GMC.Grid

/-!
# Ball bounds for the GMC (blueprint L1, Lemma A.2, `n = ∞`; `GMC-6`)

For a GMC limit `μ` of a log-correlated family with parameter `β ∈ (0, 2d)`, almost surely, for every
`a < a_β := d + β/2 − √(2dβ)` and every `R > 0`, there is `C` with `μ(B(x,r)) ≤ C r^a` for all `x ∈ B̄(0,R)`, `r ∈ (0,1]`
(`IsGMCLimitOf.ae_ballBound`). Proof: the real moment of order `q_* = √(2d/β)` (Thm L1.17, Prop L1.18), Markov, a
union over the dyadic grids of GMCTilings (`GMCTilings.exists_grid`) and Borel–Cantelli; then a deterministic
assembly over scales.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {d : ℕ} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d) → ℝ}
  {C : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}

/-- **The a.s. ball bound with a fixed exponent** `a ≥ 0`, when some moment `q` has `ξ(q) − qa − d > 0`. -/
theorem IsGMCLimitOf.ae_ballBound_of_moment {μ : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsGMCLimitOf P X β μ) (hX : IsLogCorrFamily P X C β) (hlf : ∀ ω, IsLocallyFiniteMeasure (μ ω))
    {q a : ℝ} (hq : 1 ≤ q) (hqβ : β * q < 2 * d) (ha : 0 ≤ a) (hη : 0 < xiExp d β q - q * a - d) (R : ℕ) :
    ∀ᵐ ω ∂P, ∃ Cω : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ R → ∀ r, 0 < r → r ≤ 1 →
      μ ω (ball x r) ≤ ENNReal.ofReal (Cω * r ^ a) := by
  have hP := (hX.field 1 one_pos le_rfl).isProbabilityMeasure
  have hq0 : 0 < q := by linarith
  obtain ⟨K, hK0, hK⟩ := hμ.exists_lintegral_ball_rpow_le hX hlf hq hqβ ((R : ℝ) + 1)
  set τ : ℕ → ℝ := fun m => (1 / 2 : ℝ) ^ (m + 1)
  set ρ : ℕ → ℝ := fun m => (1 / 2 : ℝ) ^ m
  have hτ0 : ∀ m, 0 < τ m := fun m => by positivity
  have hτ1 : ∀ m, τ m ≤ 1 := fun m => pow_le_one₀ (by norm_num) (by norm_num)
  have hρ0 : ∀ m, 0 < ρ m := fun m => by positivity
  have hρ1 : ∀ m, ρ m ≤ 1 := fun m => pow_le_one₀ (by norm_num) (by norm_num)
  have hρτ : ∀ m, ρ m = 2 * τ m := fun m => by simp only [ρ, τ, pow_succ]; ring
  have hgrid := fun m => GMCTilings.exists_grid d (hτ0 m) (hτ1 m) (Nat.cast_nonneg R)
  choose S hScard hSnorm hScover using hgrid
  -- the bad events
  set A : ℕ → Set Ω := fun m => ⋃ l ∈ S m, {ω | ENNReal.ofReal (ρ m ^ a) < μ ω (ball l (ρ m))}
  set η := xiExp d β q - q * a - d
  set Cst := GMCTilings.cGrid d R * 2 ^ d * K
  have hcG : 0 ≤ GMCTilings.cGrid d R := by unfold GMCTilings.cGrid; positivity
  have hA : ∀ m, P (A m) ≤ ENNReal.ofReal (Cst * ((1 / 2 : ℝ) ^ η) ^ m) := by
    intro m
    refine (measure_biUnion_finset_le (S m) _).trans ?_
    have hl : ∀ l ∈ S m, P {ω | ENNReal.ofReal (ρ m ^ a) < μ ω (ball l (ρ m))} ≤
        ENNReal.ofReal (K * ρ m ^ (xiExp d β q - q * a)) := by
      intro l hl
      have hlR : ‖l‖ ≤ (R : ℝ) + 1 := (hSnorm m l hl).trans (by linarith [hτ1 m])
      obtain ⟨hm, hmom⟩ := hK l hlR (ρ m) (hρ0 m) (hρ1 m)
      have hε0 : ENNReal.ofReal (ρ m ^ a) ^ q ≠ 0 := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le]; simp; positivity
      have hεtop : ENNReal.ofReal (ρ m ^ a) ^ q ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.ofReal_ne_top
      calc P {ω | ENNReal.ofReal (ρ m ^ a) < μ ω (ball l (ρ m))}
          ≤ P {ω | ENNReal.ofReal (ρ m ^ a) ^ q ≤ μ ω (ball l (ρ m)) ^ q} :=
            measure_mono fun ω h => ENNReal.rpow_le_rpow (le_of_lt h) hq0.le
        _ ≤ (∫⁻ ω, μ ω (ball l (ρ m)) ^ q ∂P) / ENNReal.ofReal (ρ m ^ a) ^ q :=
            meas_ge_le_lintegral_div (hm.pow_const q) hε0 hεtop
        _ ≤ ENNReal.ofReal (K * ρ m ^ xiExp d β q) / ENNReal.ofReal (ρ m ^ a) ^ q := by gcongr
        _ = ENNReal.ofReal (K * ρ m ^ (xiExp d β q - q * a)) := by
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le, ← ENNReal.ofReal_div_of_pos (by positivity)]
            congr 1
            rw [← Real.rpow_mul (hρ0 m).le, mul_div_assoc, ← Real.rpow_sub (hρ0 m), mul_comm a q]
    calc ∑ l ∈ S m, P {ω | ENNReal.ofReal (ρ m ^ a) < μ ω (ball l (ρ m))}
        ≤ ∑ _l ∈ S m, ENNReal.ofReal (K * ρ m ^ (xiExp d β q - q * a)) := Finset.sum_le_sum hl
      _ = ENNReal.ofReal ((S m).card * (K * ρ m ^ (xiExp d β q - q * a))) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (GMCTilings.cGrid d R * (τ m)⁻¹ ^ d * (K * ρ m ^ (xiExp d β q - q * a))) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hScard m) (by positivity))
      _ = ENNReal.ofReal (Cst * ((1 / 2 : ℝ) ^ η) ^ m) := by
          congr 1
          have e1 : (τ m)⁻¹ ^ d = 2 ^ d * ((1 / 2 : ℝ) ^ m) ^ (-(d : ℝ)) := by
            rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
            have hτ' : (τ m)⁻¹ = 2 * ((1 / 2 : ℝ) ^ m)⁻¹ := by
              simp only [τ, pow_succ, mul_inv]; norm_num; ring
            rw [hτ', mul_pow, inv_pow]
          have e2 : ((1 / 2 : ℝ) ^ η) ^ m = ((1 / 2 : ℝ) ^ m) ^ η := by
            rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
              ← Real.rpow_mul (by norm_num), mul_comm]
          rw [e1, e2]
          simp only [Cst, η, ρ]
          have := Real.rpow_add (show (0 : ℝ) < (1 / 2) ^ m by positivity) (-(d : ℝ)) (xiExp d β q - q * a)
          rw [show xiExp d β q - q * a - d = -(d : ℝ) + (xiExp d β q - q * a) by ring, this]
          ring
  have hη' : (1 / 2 : ℝ) ^ η < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hη
  have hCst : 0 ≤ Cst := by positivity
  have hsum : ∑' m, P (A m) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hA)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity)
      ((summable_geometric_of_lt_one (by positivity) hη').mul_left Cst)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 hω
  have hsmall : ∀ m, m₀ ≤ m → ∀ l ∈ S m, μ ω (ball l (ρ m)) ≤ ENNReal.ofReal (ρ m ^ a) := fun m hm l hl => by
    have := hm₀ m hm
    simp only [A, mem_iUnion, mem_ofPred_eq, not_exists, not_lt] at this
    exact this l hl
  set T := μ ω (ball 0 ((R : ℝ) + 1))
  have hT : T ≠ ⊤ := measure_ball_lt_top.ne
  have hτa : 0 < τ m₀ ^ a := by positivity
  refine ⟨max (4 ^ a) (T.toReal / τ m₀ ^ a), fun x hx r hr hr1 => ?_⟩
  rcases le_or_gt r (τ m₀) with hrs | hrl
  · obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one hr hr1 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have hnm : m₀ + 1 < n + 1 := by
      have : (1 / 2 : ℝ) ^ (n + 1) < (1 / 2) ^ (m₀ + 1) := lt_of_lt_of_le hn1 hrs
      exact (pow_lt_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)).1 this
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hm : m₀ ≤ m := by omega
    obtain ⟨l, hl, hxl⟩ := hScover m x hx
    have hsub : ball x r ⊆ ball l (ρ m) := by
      intro y hy
      rw [mem_ball] at hy ⊢
      have h1 : dist x l ≤ τ m := by rw [dist_eq_norm]; exact hxl
      have h2 : r ≤ τ m := hn2
      calc dist y l ≤ dist y x + dist x l := dist_triangle _ _ _
        _ < r + τ m := by linarith
        _ ≤ ρ m := by rw [hρτ m]; linarith
    refine (measure_mono hsub).trans ((hsmall m hm l hl).trans (ENNReal.ofReal_le_ofReal ?_))
    have hρr : ρ m ≤ 4 * r := by
      have : ρ m = 4 * (1 / 2 : ℝ) ^ (m + 1 + 1) := by simp only [ρ, pow_succ]; ring
      rw [this]; linarith
    calc ρ m ^ a ≤ (4 * r) ^ a := Real.rpow_le_rpow (hρ0 m).le hρr ha
      _ = 4 ^ a * r ^ a := Real.mul_rpow (by norm_num) hr.le
      _ ≤ max (4 ^ a) (T.toReal / τ m₀ ^ a) * r ^ a :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hsub : ball x r ⊆ ball 0 ((R : ℝ) + 1) := by
      intro y hy
      rw [mem_ball] at hy ⊢
      rw [dist_zero_right]
      calc ‖y‖ ≤ ‖x‖ + dist y x := by rw [dist_eq_norm]; linarith [norm_sub_norm_le y x]
        _ < R + 1 := by linarith
    refine (measure_mono hsub).trans ?_
    show T ≤ _
    conv_lhs => rw [← ENNReal.ofReal_toReal hT]
    refine ENNReal.ofReal_le_ofReal ?_
    have hra : τ m₀ ^ a ≤ r ^ a := Real.rpow_le_rpow (hτ0 m₀).le hrl.le ha
    calc T.toReal = T.toReal / τ m₀ ^ a * τ m₀ ^ a := by field_simp
      _ ≤ T.toReal / τ m₀ ^ a * r ^ a := mul_le_mul_of_nonneg_left hra (by positivity)
      _ ≤ max (4 ^ a) (T.toReal / τ m₀ ^ a) * r ^ a :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- `q_* = √(2d/β)` and `ξ(q_*) − d = q_* a_β` (blueprint L1, (eq:L1qstar)). -/
theorem xiExp_qstar {β : ℝ} (hβ : 0 < β) (hd : 0 < d) :
    xiExp d β (Real.sqrt (2 * d / β)) - d =
      Real.sqrt (2 * d / β) * (d + β / 2 - Real.sqrt (2 * d * β)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hsq : Real.sqrt (2 * d / β) ^ 2 = 2 * d / β := Real.sq_sqrt (by positivity)
  have hprod : Real.sqrt (2 * d / β) * Real.sqrt (2 * d * β) = 2 * d := by
    rw [← Real.sqrt_mul (by positivity), show 2 * d / β * (2 * d * β) = (2 * d) ^ 2 by field_simp]
    exact Real.sqrt_sq (by positivity)
  unfold xiExp
  rw [hsq, mul_sub, hprod]
  field_simp
  ring

/-- **Lemma A.2 for the GMC (`n = ∞`; GMC-6)**: almost surely, for every `a < a_β = d + β/2 − √(2dβ)` and every `R > 0`
there is `C` with `μ(B(x,r)) ≤ C r^a` for all `x ∈ B̄(0,R)`, `r ∈ (0,1]`. -/
theorem IsGMCLimitOf.ae_ballBound {μ : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsGMCLimitOf P X β μ) (hX : IsLogCorrFamily P X C β) (hlf : ∀ ω, IsLocallyFiniteMeasure (μ ω))
    (hβ : 0 < β) (hβd : β < 2 * d) :
    ∀ᵐ ω ∂P, ∀ a : ℝ, a < d + β / 2 - Real.sqrt (2 * d * β) → ∀ R : ℝ, 0 < R → ∃ Cω : ℝ,
      ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R, ∀ r ∈ Ioc (0 : ℝ) 1,
        μ ω (ball x r) ≤ ENNReal.ofReal (Cω * r ^ a) := by
  have hd : 0 < d := by
    by_contra h; push Not at h; have : d = 0 := by omega
    subst this; simp at hβd; linarith
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set aβ := d + β / 2 - Real.sqrt (2 * d * β)
  have haβ : 0 < aβ := by
    have : Real.sqrt (2 * d * β) < d + β / 2 := by
      rw [Real.sqrt_lt' (by positivity)]
      nlinarith [sq_pos_of_pos (show (0 : ℝ) < d - β / 2 by linarith)]
    simp only [aβ]; linarith
  set q := Real.sqrt (2 * d / β)
  have hq1 : 1 ≤ q := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by rw [le_div_iff₀ hβ]; linarith)
  have hqβ : β * q < 2 * d := by
    have h1 : β * q = Real.sqrt (2 * d * β) := by
      rw [show β = Real.sqrt (β ^ 2) by rw [Real.sqrt_sq hβ.le]]
      rw [← Real.sqrt_mul (by positivity), Real.sqrt_sq hβ.le]
      congr 1; field_simp
    rw [h1, Real.sqrt_lt' (by positivity)]
    nlinarith
  have hxi := xiExp_qstar hβ hd
  set ak : ℕ → ℝ := fun k => aβ * ((k + 1) / (k + 2))
  have hak0 : ∀ k, 0 ≤ ak k := fun k => by positivity
  have hakη : ∀ k, 0 < xiExp d β q - q * ak k - d := fun k => by
    have : xiExp d β q - q * ak k - d = q * (aβ - ak k) := by rw [sub_right_comm, hxi]; ring
    rw [this]
    refine mul_pos (by linarith) ?_
    simp only [ak]
    have : ((k : ℝ) + 1) / (k + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
    nlinarith
  have hall : ∀ᵐ ω ∂P, ∀ k R : ℕ, ∃ Cω : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ R → ∀ r, 0 < r → r ≤ 1 →
      μ ω (ball x r) ≤ ENNReal.ofReal (Cω * r ^ ak k) := by
    rw [ae_all_iff]; intro k; rw [ae_all_iff]; intro R
    exact hμ.ae_ballBound_of_moment hX hlf hq1 hqβ (hak0 k) (hakη k) R
  filter_upwards [hall] with ω hω a ha R hR
  obtain ⟨k, hk⟩ : ∃ k : ℕ, a ≤ ak k := by
    obtain ⟨k, hk⟩ := exists_nat_gt (aβ / (aβ - a))
    refine ⟨k, ?_⟩
    simp only [ak]
    have hpos : 0 < aβ - a := by linarith
    have h1 : aβ / (k + 2) ≤ aβ - a := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hpos] at hk; nlinarith
    have : aβ * ((k + 1) / (k + 2)) = aβ - aβ / (k + 2) := by field_simp; ring
    rw [this]; linarith
  obtain ⟨Cω, hC⟩ := hω k ⌈R⌉₊
  refine ⟨max Cω 0, fun x hx r hr => ?_⟩
  have hxR : ‖x‖ ≤ ⌈R⌉₊ := by
    have := mem_closedBall.1 hx; rw [dist_zero_right] at this; exact this.trans (Nat.le_ceil R)
  refine (hC x hxR r hr.1 hr.2).trans (ENNReal.ofReal_le_ofReal ?_)
  calc Cω * r ^ ak k ≤ max Cω 0 * r ^ ak k := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity [hr.1])
    _ ≤ max Cω 0 * r ^ a := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2 hk) (le_max_right _ _)

end LBMHigherDim
