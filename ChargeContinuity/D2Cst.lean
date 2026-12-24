import ChargeContinuity.D2Num
import ChargeContinuity.SkelD
import ChargeContinuity.StatementCheckAssignment

/-!
# `StD2`, part 6: the constants, the change of the pin

* `nums`: the six numerical conditions of `few_bad` hold for `k ≥ Φ(1/ε)`.
* `chg_close`: `q(t)` is continuous on `[a,b]`, from (2.5).
* `exists_shift`: `nf S ν` is `h` plus a number.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open PositiveQMetric StrongConfluence
open NonposCharge (Setup)
open ChargeContinuity.Skel
open ChargeContinuity.A1 (InT)

namespace ChargeContinuity.D2

theorem nums {a Λ R θ A : ℝ} (ha : 0 < a) (hΛ : 0 ≤ Λ) (hR : 1 ≤ R) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hA : 0 ≤ A) : ∃ Φ : ℝ → ℝ, InT Φ ∧ ∀ (ε : ℝ) (k : ℕ), 0 < ε → ε ≤ 1 → Φ (1 / ε) ≤ k →
    144 * A ≤ k ∧ Real.log R + (1 + Λ) * (4 * pp k + 2) ≤ a * ε * k / 8 ∧ -Real.log θ ≤ a * ε * k / 8 ∧ 3 * (Λ / a + 2) ≤ ε * k / 2 ∧ 6 ≤ a * ε * k ∧ 4 * (pp k : ℝ) + 2 ≤ k := by
  have r1 : 0 ≤ Real.log R := Real.log_nonneg hR
  have r2 : 0 ≤ -Real.log θ := neg_nonneg.2 (Real.log_nonpos hθ.le hθ1)
  have a1 : 0 ≤ 144 * A := by positivity
  have a2 : 0 ≤ 8 / a * (Real.log R + (1 + Λ) * 20) := by positivity
  have a3 : 0 ≤ 8 / a * -Real.log θ := by positivity
  have a4 : 0 ≤ 6 * (Λ / a + 2) := by positivity
  have a5 : 0 ≤ 6 / a := by positivity
  obtain ⟨Φ, hΦ, h⟩ := thr (M := 144 * A + 8 / a * (Real.log R + (1 + Λ) * 20) + 8 / a * -Real.log θ + 6 * (Λ / a + 2) + 6 / a + 20) (by positivity)
  refine ⟨Φ, hΦ, fun ε k h0 h1 hk => ?_⟩
  have h := h ε k h0 h1 hk
  have hl := log_nn k
  have hp := pp_log k
  set g := Real.log ((k : ℝ) + 2)
  have key : ∀ G : ℝ, 0 ≤ G → G ≤ 144 * A + 8 / a * (Real.log R + (1 + Λ) * 20) + 8 / a * -Real.log θ + 6 * (Λ / a + 2) + 6 / a + 20 → G * (1 + g) ≤ ε * k ∧ G ≤ ε * k := fun G hG hG' => by
    have h2 := mul_le_mul_of_nonneg_right hG' (by linarith : 0 ≤ 1 + g)
    exact ⟨h2.trans h, (le_mul_of_one_le_right hG (by linarith)).trans (h2.trans h)⟩
  have hεk : ε * k ≤ k := mul_le_of_le_one_left (Nat.cast_nonneg k) h1
  have ea : ∀ u v : ℝ, 8 / a * u ≤ v → u ≤ a * v / 8 := fun u v huv => by
    have := mul_le_mul_of_nonneg_left huv ha.le
    rw [show a * (8 / a * u) = 8 * u by field_simp] at this; linarith
  refine ⟨(key _ a1 (by linarith)).2.trans hεk, ?_, ?_, ?_, ?_, ?_⟩
  · have h2 := ea ((Real.log R + (1 + Λ) * 20) * (1 + g)) (ε * k) (by rw [← mul_assoc]; exact (key _ a2 (by linarith)).1)
    rw [mul_assoc a]
    refine le_trans ?_ h2
    have h3 : (1 + Λ) * (4 * pp k + 2) ≤ (1 + Λ) * (20 * g) := mul_le_mul_of_nonneg_left hp (by linarith)
    have h4 : 0 ≤ Real.log R * g := mul_nonneg r1 (by linarith)
    linarith
  · rw [mul_assoc a]; exact ea _ _ (key _ a3 (by linarith)).2
  · linarith [(key _ a4 (by linarith)).2]
  · have h2 := (key _ a5 (by linarith)).2
    rw [div_le_iff₀ ha] at h2; linarith
  · linarith [(key 20 (by norm_num) (by linarith)).1]

theorem chg_close {χ : ℝ → ℝ} {a b Λ L δ : ℝ} (ha : 0 < a) (hΛ : ∀ t ∈ Icc a b, |χ t| ≤ Λ) (hL : ∀ s t : ℝ, 0 < s → 0 < t → |χ t - χ s| ≤ L * |t - s|) (hL0 : 0 ≤ L) (hΛ0 : 0 ≤ Λ) (hδ : 0 < δ) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, |s - t| ≤ c₂ → |chg χ s - chg χ t| ≤ δ := by
  have hM : 0 < L / a + Λ / a ^ 2 + 1 := by positivity
  refine ⟨δ / (L / a + Λ / a ^ 2 + 1), by positivity, fun t ht s hs h => ?_⟩
  have ht0 := ha.trans_le ht.1
  have hs0 := ha.trans_le hs.1
  have e : chg χ s - chg χ t = (χ s - χ t) / s + χ t * (t - s) / (s * t) := by rw [chg, chg]; field_simp; ring
  have h1 : |(χ s - χ t) / s| ≤ L / a * |s - t| := by
    rw [abs_div, abs_of_pos hs0]
    calc |χ s - χ t| / s ≤ L * |s - t| / a := div_le_div₀ (by positivity) (hL t s ht0 hs0) ha hs.1
      _ = _ := by ring
  have h2 : |χ t * (t - s) / (s * t)| ≤ Λ / a ^ 2 * |s - t| := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos hs0 ht0), abs_sub_comm t s]
    calc |χ t| * |s - t| / (s * t) ≤ Λ * |s - t| / a ^ 2 := by
          refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (hΛ t ht) (abs_nonneg _)) (by positivity) ?_
          rw [sq]; exact mul_le_mul hs.1 ht.1 ha.le hs0.le
      _ = _ := by ring
  rw [le_div_iff₀ hM] at h
  rw [e]
  have h3 := abs_add_le ((χ s - χ t) / s) (χ t * (t - s) / (s * t))
  have h4 := abs_nonneg (s - t)
  linarith

variable {d : ℕ}

theorem exists_shift [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (ν : Nm d) (φ : PinDensity (Space d)) (ω : Ω) : ∃ m : ℝ, ∀ (k : ℕ) (x : Space d), smoothAvg φ (nf S ν ω) k x = smoothAvg φ (S.h ω) k x + m := by
  cases ν with
  | sph => exact ⟨0, fun k x => (add_zero _).symm⟩
  | pin η =>
    refine ⟨-(S.h ω η.toFun), fun k x => ?_⟩
    have e : nf S (.pin η) ω = addF (S.h ω) fun _ => -(S.h ω η.toFun) := by
      change Lfp.repin η (HigherDimLQGMetric.affineComp 1 0 (S.h ω)) = _
      rw [show HigherDimLQGMetric.affineComp 1 0 (S.h ω) = S.h ω from HigherDimLQGMetric.affineComp_one_zero _]; rfl
    rw [e]; exact ST.smoothAvg_addConst (NeZero.pos d) φ _ _ k x

/-- a weaker property has fewer bad levels -/
theorem badLev_mono {ϑ : Space d → ℝ} {y : Space d} {k : ℕ} {Q Q' : Space d → Prop} (h : ∀ v ∈ Metric.ball y (msh k), Q v → Q' v) : badLev ϑ y k Q' ⊆ badLev ϑ y k Q :=
  fun _ hσ => ⟨hσ.1, fun ⟨v, h1, h2, h3⟩ => hσ.2 ⟨v, h1, h2, h v h1 h3⟩⟩

end ChargeContinuity.D2
