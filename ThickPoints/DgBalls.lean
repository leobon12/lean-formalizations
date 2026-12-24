import ThickPoints.DgDefs
import GMCTilings.GMC.Grid

/-!
# D8: small balls of a random measure from a moment bound

`ae_ae_eventually_ball_le`: the step D8 for a probability (or any) space in any universe; `main_D8 : StD8`.
Proof: for a `2^{-n-1}`-net `G_n` of `B(0,R)`, the balls `B(c,2^{-n})`, `c ∈ G_n`, of mass more than
`2^{-(n+1)s}` have total mass at most `2^{(n+1)sp} ∑ μ(B(c,2^{-n}))^{1+p}`, with summable means; Borel–Cantelli
for `μ_ω`.
-/

open Set MeasureTheory Filter Topology Metric
open scoped ENNReal

namespace ThickPoints.Dg

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A mass `a > t` is at most `t^{-p} a^{1+p}`. -/
theorem le_rpow_neg_mul_rpow {a : ℝ≥0∞} {t p : ℝ} (ht : 0 < t) (hp : 0 < p) (h : ENNReal.ofReal t < a) :
    a ≤ ENNReal.ofReal (t ^ (-p)) * a ^ (1 + p) := by
  have ha : a ≠ 0 := (zero_le.trans_lt h).ne'
  have h1 : 1 ≤ ENNReal.ofReal (t ^ (-p)) * a ^ p := by
    calc (1 : ℝ≥0∞) = ENNReal.ofReal (t ^ (-p)) * ENNReal.ofReal (t ^ p) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add ht]; simp
      _ ≤ _ := by
          rw [← ENNReal.ofReal_rpow_of_pos ht (p := p)]
          gcongr
  calc a = a * 1 := (mul_one a).symm
    _ ≤ a * (ENNReal.ofReal (t ^ (-p)) * a ^ p) := by gcongr
    _ = _ := by
        rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one hp.le, ENNReal.rpow_one]; ring

/-- The union of the balls of a net which carry too much mass. -/
def bad (ν : Measure (Sp d)) (G : Finset (Sp d)) (ρ t : ℝ) : Set (Sp d) :=
  ⋃ c ∈ {c ∈ (G : Set (Sp d)) | ENNReal.ofReal t < ν (ball c ρ)}, ball c ρ

theorem measure_bad_le (ν : Measure (Sp d)) (G : Finset (Sp d)) (ρ : ℝ) {t p : ℝ} (ht : 0 < t) (hp : 0 < p) :
    ν (bad ν G ρ t) ≤ ∑ c ∈ G, ENNReal.ofReal (t ^ (-p)) * ν (ball c ρ) ^ (1 + p) := by
  classical
  have e : bad ν G ρ t = ⋃ c ∈ G.filter fun c => ENNReal.ofReal t < ν (ball c ρ), ball c ρ := by
    simp [bad]
  rw [e]
  calc _ ≤ ∑ c ∈ G.filter fun c => ENNReal.ofReal t < ν (ball c ρ), ν (ball c ρ) := measure_biUnion_finset_le _ _
    _ ≤ ∑ c ∈ G.filter fun c => ENNReal.ofReal t < ν (ball c ρ), ENNReal.ofReal (t ^ (-p)) * ν (ball c ρ) ^ (1 + p) :=
        Finset.sum_le_sum fun c hc => le_rpow_neg_mul_rpow ht hp (Finset.mem_filter.1 hc).2
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- The estimate in the ball `B(0,R)`. -/
theorem ae_ae_ball_le_of_norm_le (μ : Ω → Measure (Sp d)) {p s ξ : ℝ} (hp : 0 < p) (hξ : d + p * s < ξ) (R : ℕ)
    {K : ℝ} (hK : ∀ z : Sp d, ‖z‖ ≤ R + 1 → ∀ r, 0 < r → r ≤ 1 → AEMeasurable (fun ω => μ ω (ball z r)) P ∧
      ∫⁻ ω, μ ω (ball z r) ^ (1 + p) ∂P ≤ ENNReal.ofReal (K * r ^ ξ)) :
    ∀ᵐ ω ∂P, ∀ᵐ x ∂(μ ω), ‖x‖ ≤ R → ∀ᶠ n : ℕ in atTop,
      μ ω (ball x ((1 / 2 : ℝ) ^ (n + 1))) ≤ ENNReal.ofReal (((1 / 2 : ℝ) ^ (n + 1)) ^ s) := by
  have hh : ∀ n : ℕ, (0 : ℝ) < (1 / 2) ^ n := fun n => by positivity
  have hh1 : ∀ n : ℕ, ((1 : ℝ) / 2) ^ n ≤ 1 := fun n => pow_le_one₀ (by norm_num) (by norm_num)
  choose G hGc hGn hG using fun n : ℕ => GMCTilings.exists_grid d (hh (n + 1)) (hh1 (n + 1)) (Nat.cast_nonneg (α := ℝ) R)
  set t : ℕ → ℝ := fun n => ((1 / 2 : ℝ) ^ (n + 1)) ^ s with ht
  have ht0 : ∀ n, 0 < t n := fun n => Real.rpow_pos_of_pos (hh _) _
  set F : ℕ → Ω → ℝ≥0∞ := fun n ω =>
    ∑ c ∈ G n, ENNReal.ofReal (t n ^ (-p)) * μ ω (ball c ((1 / 2 : ℝ) ^ n)) ^ (1 + p) with hF
  have hc : ∀ n, ∀ c ∈ G n, ‖c‖ ≤ R + 1 := fun n c hcG => (hGn n c hcG).trans (by linarith [hh1 (n + 1)])
  have hFm : ∀ n, AEMeasurable (F n) P := fun n => by
    refine Finset.aemeasurable_fun_sum _ fun c hcG => ?_
    exact ((hK c (hc n c hcG) _ (hh n) (hh1 n)).1.pow_const _).const_mul _
  set C := GMCTilings.cGrid d R with hC
  have hC0 : 0 ≤ C := by rw [hC, GMCTilings.cGrid]; positivity
  set θ : ℝ := (1 / 2 : ℝ) ^ (ξ - d - p * s) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  set A : ℝ := C * |K| * (1 / 2 : ℝ) ^ (-(d : ℝ) - p * s) with hA
  have hFi : ∀ n, ∫⁻ ω, F n ω ∂P ≤ ENNReal.ofReal (A * θ ^ n) := by
    intro n
    have h1 : ∫⁻ ω, F n ω ∂P ≤ ∑ c ∈ G n, ENNReal.ofReal (t n ^ (-p)) * ENNReal.ofReal (|K| * ((1 / 2 : ℝ) ^ n) ^ ξ) := by
      rw [hF, lintegral_finsetSum' _ fun c hcG => ((hK c (hc n c hcG) _ (hh n) (hh1 n)).1.pow_const _).const_mul _]
      refine Finset.sum_le_sum fun c hcG => ?_
      have h2 := hK c (hc n c hcG) _ (hh n) (hh1 n)
      rw [lintegral_const_mul'' _ (h2.1.pow_const _)]
      gcongr
      refine h2.2.trans (ENNReal.ofReal_le_ofReal ?_)
      gcongr
      exact le_abs_self K
    refine h1.trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity [ht0 n]),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : (((1 / 2 : ℝ) ^ (n + 1))⁻¹) ^ d * (t n ^ (-p) * (|K| * ((1 / 2 : ℝ) ^ n) ^ ξ)) =
        |K| * (1 / 2 : ℝ) ^ (-(d : ℝ) - p * s) * θ ^ n := by
      have h0 : (0 : ℝ) < 1 / 2 := by norm_num
      have a1 : (((1 / 2 : ℝ) ^ (n + 1))⁻¹) ^ d = (1 / 2 : ℝ) ^ (-((n + 1 : ℝ) * d)) := by
        rw [Real.rpow_neg h0.le, inv_pow, ← pow_mul, ← Real.rpow_natCast]; push_cast; rfl
      have a2 : t n ^ (-p) = (1 / 2 : ℝ) ^ ((n + 1 : ℝ) * s * (-p)) := by
        rw [ht]; simp only
        rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le, ← Real.rpow_mul h0.le]; push_cast; rfl
      have a3 : ((1 / 2 : ℝ) ^ n) ^ ξ = (1 / 2 : ℝ) ^ ((n : ℝ) * ξ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]
      have a4 : θ ^ n = (1 / 2 : ℝ) ^ ((ξ - d - p * s) * n) := by
        rw [hθ, ← Real.rpow_natCast, ← Real.rpow_mul h0.le]
      rw [a1, a2, a3, a4, mul_assoc |K|, ← Real.rpow_add h0,
        show ∀ a b c : ℝ, a * (b * (|K| * c)) = |K| * (a * b * c) from fun a b c => by ring,
        ← Real.rpow_add h0, ← Real.rpow_add h0]
      congr 2; ring
    calc ((G n).card : ℝ) * (t n ^ (-p) * (|K| * ((1 / 2 : ℝ) ^ n) ^ ξ))
        ≤ (C * (((1 / 2 : ℝ) ^ (n + 1))⁻¹) ^ d) * (t n ^ (-p) * (|K| * ((1 / 2 : ℝ) ^ n) ^ ξ)) :=
          mul_le_mul_of_nonneg_right (hGc n) (by have := ht0 n; positivity)
      _ = A * θ ^ n := by rw [mul_assoc, e1, hA]; ring
  have hsum : ∫⁻ ω, ∑' n, F n ω ∂P ≠ ⊤ := by
    rw [lintegral_tsum hFm]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hFi)
    exact ((summable_geometric_of_lt_one hθ0.le hθ1).mul_left A).tsum_ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hFm) hsum] with ω hω
  have hbc : μ ω (limsup (fun n => bad (μ ω) (G n) ((1 / 2 : ℝ) ^ n) (t n)) atTop) = 0 :=
    measure_limsup_atTop_eq_zero
      (ne_top_of_le_ne_top hω.ne (ENNReal.tsum_le_tsum fun n => measure_bad_le _ _ _ (ht0 n) hp))
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hbc] with x hx hxR
  rw [mem_limsup_iff_frequently_mem, not_frequently] at hx
  filter_upwards [hx] with n hn
  obtain ⟨c, hcG, hxc⟩ := hG n x hxR
  have hd1 : dist x c ≤ (1 / 2 : ℝ) ^ (n + 1) := by rwa [dist_eq_norm]
  have h2 : (1 / 2 : ℝ) ^ (n + 1) + (1 / 2 : ℝ) ^ (n + 1) = (1 / 2) ^ n := by ring
  have hsub : ball x ((1 / 2 : ℝ) ^ (n + 1)) ⊆ ball c ((1 / 2 : ℝ) ^ n) :=
    ball_subset_ball' (by linarith)
  refine (measure_mono hsub).trans (not_lt.1 fun hlt => hn ?_)
  exact mem_biUnion (x := c) ⟨hcG, hlt⟩ (mem_ball.2 (by linarith [hh (n + 1)]))

/-- **D8, any measure space in any universe.** -/
theorem ae_ae_eventually_ball_le (μ : Ω → Measure (Sp d)) {p s ξ : ℝ} (hp : 0 < p) (hξ : d + p * s < ξ)
    (hK : ∀ R : ℝ, ∃ K : ℝ, ∀ z : Sp d, ‖z‖ ≤ R → ∀ r, 0 < r → r ≤ 1 →
      AEMeasurable (fun ω => μ ω (ball z r)) P ∧
        ∫⁻ ω, μ ω (ball z r) ^ (1 + p) ∂P ≤ ENNReal.ofReal (K * r ^ ξ)) :
    ∀ᵐ ω ∂P, ∀ᵐ x ∂(μ ω), ∀ᶠ n : ℕ in atTop,
      μ ω (ball x ((1 / 2 : ℝ) ^ n)) ≤ ENNReal.ofReal (((1 / 2 : ℝ) ^ n) ^ s) := by
  have h : ∀ᵐ ω ∂P, ∀ R : ℕ, ∀ᵐ x ∂(μ ω), ‖x‖ ≤ R → ∀ᶠ n : ℕ in atTop,
      μ ω (ball x ((1 / 2 : ℝ) ^ (n + 1))) ≤ ENNReal.ofReal (((1 / 2 : ℝ) ^ (n + 1)) ^ s) := by
    rw [ae_all_iff]
    intro R
    obtain ⟨K, hK'⟩ := hK (R + 1)
    exact ae_ae_ball_le_of_norm_le μ hp hξ R hK'
  filter_upwards [h] with ω hω
  filter_upwards [ae_all_iff.2 hω] with x hx
  obtain ⟨R, hR⟩ := exists_nat_ge ‖x‖
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hx R hR)
  refine eventually_atTop.2 ⟨N + 1, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact hN m (by omega)

/-- **The step D8.** -/
theorem main_D8 : StD8 := fun _ _ _ _ μ _ _ _ hp hξ hK => ae_ae_eventually_ball_le μ hp hξ hK

end ThickPoints.Dg
