import ThickPoints.LdDefs
import PositiveQMetric.S09.BridgedInputs
import HigherDimLFPP.Lower.Lemma53WN

/-!
# L3b: the coarse field near a fixed point. Proof

The supremum of `|H_k|` over the ball of radius `R 2^{-k}` about `x` is `o(k)` almost surely: exponential moments of `±H_k(x)` and of the oscillation, and Borel–Cantelli over `k` alone. The claim for all `k ≤ n` at once
follows for every single outcome: the finitely many small `k` have bounded suprema.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric NonposCharge
open HigherDimLQGMetric.DGZ (IsDyadicRealization)

namespace ThickPoints.Ld

/-- Exponential moments and Borel–Cantelli. -/
theorem ae_eventually_le_of_exp_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {b : ℕ → ℝ} {u δ : ℝ}
    (hu : 0 < u) (hi : ∀ k, Integrable (fun ω => Real.exp (u * X k ω)) P) (hb : ∀ k, ∫ ω, Real.exp (u * X k ω) ∂P ≤ b k)
    (hs : Summable fun k : ℕ => Real.exp (-u * (δ * k)) * b k) : ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in atTop, X k ω ≤ δ * k := by
  have h1 : ∀ k : ℕ, P {ω | δ * k ≤ X k ω} ≤ ENNReal.ofReal (Real.exp (-u * (δ * k)) * b k) := fun k => by
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal ((measure_ge_le_exp_mul_mgf (δ * k) hu.le (hi k)).trans (mul_le_mul_of_nonneg_left (hb k) (Real.exp_pos _).le))
  have h2 : ∑' k : ℕ, P {ω | δ * k ≤ X k ω} ≠ ⊤ := ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum h1)
  filter_upwards [ae_eventually_notMem h2] with ω hω
  filter_upwards [hω] with k hk
  exact (not_le.1 hk).le

section
variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} {H : ℕ → Space d → Ω → ℝ}

omit [NeZero d] in
/-- `E e^{c H_k(x)} = e^{c² k log 2 / 2}`. -/
theorem exp_moment_point (hH : IsDyadicRealization K.1 P W H) (x : Space d) (c : ℝ) (k : ℕ) :
    Integrable (fun ω => Real.exp (c * H k x ω)) P ∧ ∫ ω, Real.exp (c * H k x ω) ∂P = Real.exp (c ^ 2 * (k * Real.log 2) / 2) := by
  have hc : (fun ω => Real.exp (c * W (HigherDimLFPP.bandVec K.1 ((2 : ℝ)⁻¹ ^ k) 1 x) ω)) =ᵐ[P] fun ω => Real.exp (c * H k x ω) := by
    filter_upwards [(hH.band k).ae_eq x] with ω h
    rw [h]
  refine ⟨(HigherDimLFPP.Lower.integrable_exp_W hH.whiteNoise _ c).congr hc, ?_⟩
  rw [← integral_congr_ae hc, HigherDimLFPP.Lower.integral_exp_W hH.whiteNoise,
    HigherDimLFPP.norm_bandVec_sq K.2 (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)), one_div, inv_pow, inv_inv, Real.log_pow]

/-- `|H_k(x)| ≤ δ k` for all large `k`. -/
theorem ae_point (hH : IsDyadicRealization K.1 P W H) (x : Space d) {δ : ℝ} (hδ : 0 < δ) : ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in atTop, |H k x ω| ≤ δ * k := by
  have := hH.whiteNoise.isProbabilityMeasure
  have hs : Summable fun k : ℕ => Real.exp (-δ * (δ * k)) * Real.exp (δ ^ 2 * (k * Real.log 2) / 2) := by
    have hl : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    refine (Real.summable_exp_nat_mul_iff.2 (show -(δ ^ 2 * (1 - Real.log 2 / 2)) < 0 from neg_lt_zero.2 (mul_pos (by positivity) (by linarith)))).congr fun k => ?_
    rw [← Real.exp_add]; congr 1; ring
  have h1 := ae_eventually_le_of_exp_moment (X := fun k ω => H k x ω) hδ (fun k => (exp_moment_point hH x δ k).1) (fun k => (exp_moment_point hH x δ k).2.le) hs
  have h2 := ae_eventually_le_of_exp_moment (X := fun k ω => -H k x ω) (b := fun k => Real.exp (δ ^ 2 * (k * Real.log 2) / 2)) hδ
    (fun k => by simpa only [mul_neg, neg_mul] using (exp_moment_point hH x (-δ) k).1)
    (fun k => by simpa only [mul_neg, neg_mul, neg_sq] using (exp_moment_point hH x (-δ) k).2.le) hs
  filter_upwards [h1, h2] with ω h1 h2
  filter_upwards [h1, h2] with k h1 h2
  exact abs_le.2 ⟨by linarith, h1⟩

/-- The oscillation of `H_k` on the cube of radius `R 2^{-k}` about `x` is at most `δ k` for all large `k`. -/
theorem ae_osc (hH : IsDyadicRealization K.1 P W H) (x : Space d) {R : ℝ} (hR : 0 ≤ R) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, ∀ᶠ k : ℕ in atTop, coarseBufferOsc (H k) x 0 R k ω ≤ δ * k := by
  have := hH.whiteNoise.isProbabilityMeasure
  obtain ⟨A, hA, hm⟩ := sharp_coarse_osc_exp_moment K.2 hR le_rfl one_pos
  have hB : ∀ k : ℕ, HigherDimLFPP.IsBandVersion P W K.1 ((2 : ℝ) ^ (-(k : ℝ))) 1 (H k) := fun k => by
    simpa only [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, inv_pow] using hH.band k
  refine ae_eventually_le_of_exp_moment one_pos (fun k => (hm hH.whiteNoise k (hB k) x).1) (fun k => (hm hH.whiteNoise k (hB k) x).2) ?_
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    ((Real.summable_exp_nat_mul_iff.2 (show -(δ / 2) < 0 by linarith)).mul_left (A * Real.exp (A ^ 2 / (2 * δ))))
  have hq : A * √(k : ℝ) ≤ δ / 2 * k + A ^ 2 / (2 * δ) := by
    have h1 : 0 ≤ (δ * √(k : ℝ) - A) ^ 2 / (2 * δ) := by positivity
    have h2 : (δ * √(k : ℝ) - A) ^ 2 / (2 * δ) = δ / 2 * (√(k : ℝ)) ^ 2 + A ^ 2 / (2 * δ) - A * √(k : ℝ) := by field_simp; ring
    rw [h2, Real.sq_sqrt k.cast_nonneg] at h1
    linarith
  calc Real.exp (-1 * (δ * k)) * (A * Real.exp (A * √(k : ℝ))) ≤ Real.exp (-1 * (δ * k)) * (A * Real.exp (δ / 2 * k + A ^ 2 / (2 * δ))) := by gcongr
    _ = A * Real.exp (A ^ 2 / (2 * δ)) * Real.exp (k * -(δ / 2)) := by
      rw [mul_left_comm, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring

omit [NeZero d] in
/-- The supremum in `coarseBufferOsc` is a bound: `|H_k(z) - H_k(x)|` for `‖z - x‖ ≤ R 2^{-k}`. -/
theorem abs_sub_le_osc (hH : IsDyadicRealization K.1 P W H) (x : Space d) {R : ℝ} (hR : 0 ≤ R) (k : ℕ) (ω : Ω) {z : Space d}
    (hz : ‖z - x‖ ≤ R * (2 : ℝ) ^ (-(k : ℝ))) : |H k z ω - H k x ω| ≤ coarseBufferOsc (H k) x 0 R k ω := by
  set r := R * (2 : ℝ) ^ (-(k : ℝ)) with hr
  have hr0 : 0 ≤ r := by positivity
  obtain ⟨B, hB⟩ := (HigherDimLFPP.Osc.isCompact_box x r).exists_bound_of_continuousOn ((hH.band k).continuous ω).continuousOn
  have hx : ∀ p : Space d, p ∈ HigherDimLFPP.Osc.box x 0 → p = x := fun p hp => by
    ext i; exact sub_eq_zero.1 (abs_nonpos_iff.1 (hp i))
  refine le_ciSup (f := fun p : {p : Space d × Space d × Space d // p.1 ∈ HigherDimLFPP.Osc.box x 0 ∧ p.2.1 ∈ HigherDimLFPP.Osc.box p.1 r ∧
    p.2.2 ∈ HigherDimLFPP.Osc.box p.1 r} => |H k p.1.2.1 ω - H k p.1.2.2 ω|) ⟨B + B, ?_⟩ ⟨(x, z, x), fun i => by simp, fun i => ?_, fun i => by simpa using hr0⟩
  · rintro _ ⟨⟨⟨p, v, w⟩, h1, h2, h3⟩, rfl⟩
    obtain rfl := hx p h1
    exact (abs_sub _ _).trans (add_le_add (hB _ h2) (hB _ h3))
  · exact (PiLp.norm_apply_le (z - x) i).trans hz

/-- **The supremum of `|H_k|` over the ball of radius `R 2^{-k}` about `x` is `o(k)`**, almost surely, for all `R` and `δ` on one event; for every dyadic family of bands of a smooth kernel. -/
theorem ae_small (hH : IsDyadicRealization K.1 P W H) (x : Space d) :
    ∀ᵐ ω ∂P, ∀ R δ : ℝ, 0 < δ → ∀ᶠ k : ℕ in atTop, ∀ z : Space d, ‖z - x‖ ≤ R * (2 : ℝ) ^ (-(k : ℝ)) → |H k z ω| ≤ δ * k := by
  have h : ∀ᵐ ω ∂P, ∀ N m : ℕ, ∀ᶠ k : ℕ in atTop, |H k x ω| ≤ 1 / ((m : ℝ) + 1) / 2 * k ∧ coarseBufferOsc (H k) x 0 N k ω ≤ 1 / ((m : ℝ) + 1) / 2 * k := by
    refine ae_all_iff.2 fun N => ae_all_iff.2 fun m => ?_
    filter_upwards [ae_point hH x (δ := 1 / ((m : ℝ) + 1) / 2) (by positivity), ae_osc hH x N.cast_nonneg (δ := 1 / ((m : ℝ) + 1) / 2) (by positivity)] with ω h1 h2
    exact h1.and h2
  filter_upwards [h] with ω h R δ hδ
  obtain ⟨N, hN⟩ := exists_nat_ge R
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  filter_upwards [h N m] with k hk z hz
  have h1 := abs_sub_le_osc hH x N.cast_nonneg k ω (hz.trans (mul_le_mul_of_nonneg_right hN (by positivity)))
  have h2 : |H k z ω| ≤ |H k z ω - H k x ω| + |H k x ω| := by simpa using abs_add_le (H k z ω - H k x ω) (H k x ω)
  have h3 := mul_le_mul_of_nonneg_right hm.le (k.cast_nonneg (α := ℝ))
  linarith [hk.1, hk.2]

/-- **L3b for every dyadic family of bands**, with all `R` on one event. -/
theorem ae_coarse (hH : IsDyadicRealization K.1 P W H) (x : Space d) :
    ∀ᵐ ω ∂P, ∀ R δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, k ≤ n → ∀ z : Space d, ‖z - x‖ ≤ R * (2 : ℝ) ^ (-(k : ℝ)) → |H k z ω| ≤ δ * n := by
  filter_upwards [ae_small hH x] with ω h R δ hδ
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (h R δ hδ)
  have hb : ∀ k : ℕ, ∃ B : ℝ, ∀ z : Space d, ‖z - x‖ ≤ R * (2 : ℝ) ^ (-(k : ℝ)) → |H k z ω| ≤ B := fun k => by
    obtain ⟨B, hB⟩ := (isCompact_closedBall x (R * (2 : ℝ) ^ (-(k : ℝ)))).exists_bound_of_continuousOn ((hH.band k).continuous ω).continuousOn
    exact ⟨B, fun z hz => hB z (mem_closedBall_iff_norm.2 hz)⟩
  choose B hB using hb
  have hlarge : ∀ᶠ n : ℕ in atTop, ∀ k ∈ Finset.range k₀, B k ≤ δ * n :=
    (Finset.eventually_all _).2 fun k _ => (tendsto_natCast_atTop_atTop.const_mul_atTop hδ).eventually_ge_atTop (B k)
  filter_upwards [hlarge] with n hn k hkn z hz
  rcases lt_or_ge k k₀ with hk | hk
  · exact (hB k z hz).trans (hn k (Finset.mem_range.2 hk))
  · exact (hk₀ k hk z hz).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hkn) hδ.le)

/-- L3b with all `R` on one event. -/
theorem ae_coarse_setup (S : Setup K P) (x : Space d) :
    ∀ᵐ ω ∂P, ∀ R δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, k ≤ n → ∀ z : Space d, ‖z - x‖ ≤ R * (2 : ℝ) ^ (-(k : ℝ)) → |S.H 0 k z ω| ≤ δ * n :=
  ae_coarse S.isDyadicRealization x

/-- L3b with the radii written `(1/2)^k`. -/
theorem ae_coarse_setup_pow (S : Setup K P) (x : Space d) :
    ∀ᵐ ω ∂P, ∀ R δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, k ≤ n → ∀ z : Space d, ‖z - x‖ ≤ R * (2 : ℝ)⁻¹ ^ k → |S.H 0 k z ω| ≤ δ * n := by
  simpa only [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, inv_pow] using ae_coarse_setup S x

end

/-- **L3b.** -/
theorem main_L3b : StL3b := fun _ _ _ _ S x R => (ae_coarse_setup_pow S x).mono fun _ h => h R

end ThickPoints.Ld
