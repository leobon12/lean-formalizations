import ChargeContinuity.A2Avg
import StrongConfluence.NrmTransfer

/-!
# `StA2`, (e) for `X`: the difference of `X(z + rO·)` and the pinned field

For a radial density `φ`: `X(z + rO·) = (h(z + rO·) - m_{z,r}) + corr`, `corr(x) = m_{z,r} - G(z + rO x)` continuous (`similarO_Hfine`), and `sup_F |corr|` has a Gaussian tail, uniformly in
`r ∈ [A⁻¹, A]`, `|z| ≤ A` and all linear isometries `O` (`corr_tail`). The first summand has the law `Nrm.law φ` (`isPinnedField_pinO`). The case `z = 0`, `r = 1`, `O = id` is `X` itself. Used in `StC11` and `Q2b`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric AllChargeCovariance StrongConfluence
open NonposCharge (Setup)
open HigherDimLQGMetric (affineComp ofCont)
open scoped Distributions ENNReal NNReal

namespace ChargeContinuity.A2

variable {d : ℕ}

/-- for a radial density the average does not see the frame -/
theorem similarO_radial (hd : 0 < d) {φ : PinDensity (Space d)} (hφ : ∀ x y : Space d, ‖x‖ = ‖y‖ → φ.toFun x = φ.toFun y) {r : ℝ} (hr : 0 < r) (O : Space d ≃ₗᵢ[ℝ] Space d) (z : Space d) (g : Distr d) :
    similarO hr O z g φ.toFun = mean φ hr z g := by
  rw [similarO_rot hd, mean, Can.similar_eq hd, Plane.rot_apply]
  congr 1; ext y
  rw [Plane.push_apply]
  exact hφ _ _ (O.symm.norm_map y)

variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- the continuous difference `m_{z,r}(h) - G(z + rO x)` -/
def corr (φ : PinDensity (Space d)) (S : Setup K P) {r : ℝ} (hr : 0 < r) (O : Space d ≃ₗᵢ[ℝ] Space d) (z : Space d) (ω : Ω) : C(Space d, ℝ) :=
  ⟨fun x => mean φ hr z (S.h ω) - S.G ω (z + r • O x), by fun_prop⟩

/-- **`X(z + rO·)` is the pinned field plus a continuous function**, for every `ω` -/
theorem similarO_Hfine {φ : PinDensity (Space d)} (hφ : ∀ x y : Space d, ‖x‖ = ‖y‖ → φ.toFun x = φ.toFun y) (S : Setup K P) {r : ℝ} (hr : 0 < r) (O : Space d ≃ₗᵢ[ℝ] Space d) (z : Space d) (ω : Ω) :
    similarO hr O z (S.Hfine ω) = addF (pinO φ hr O z (S.h ω)) (corr φ S hr O z ω) := by
  have hd := NeZero.pos d
  let f : C(Space d, ℝ) := ⟨fun x => S.G ω (z + r • O x), by fun_prop⟩
  have h1 : similarO hr O z (S.h ω) = similarO hr O z (S.Hfine ω) + ofCont f := by
    rw [similarO_rot hd, similarO_rot hd, h_eq, Nrm.affineComp_addF hr, Plane.rot_addF O.measurePreserving _ (by fun_prop)]
    rfl
  have h2 : pinO φ hr O z (S.h ω) = similarO hr O z (S.Hfine ω) + ofCont f + ofCont (ContinuousMap.const _ (-mean φ hr z (S.h ω))) := by
    rw [pinO, similarO_radial hd hφ, h1]; rfl
  have h3 : f + ContinuousMap.const _ (-mean φ hr z (S.h ω)) + corr φ S hr O z ω = 0 := by
    ext x
    change S.G ω (z + r • O x) + -mean φ hr z (S.h ω) + (mean φ hr z (S.h ω) - S.G ω (z + r • O x)) = 0
    ring
  change _ = pinO φ hr O z (S.h ω) + ofCont (corr φ S hr O z ω)
  rw [h2, add_assoc, add_assoc, ← HigherDimLQGMetric.ofCont_add, ← HigherDimLQGMetric.ofCont_add, ← add_assoc, h3, HigherDimLQGMetric.ofCont_zero, add_zero]

variable (K) in
/-- **The tail of the difference**, uniform in `z, r, O` -/
theorem corr_tail (hd : 2 ≤ d) (φ : PinDensity (Space d)) {F : Set (Space d)} (hF : Bornology.IsBounded F) {A : ℝ} (hA : 1 ≤ A) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {r : ℝ} (hr : 0 < r) (O : Space d ≃ₗᵢ[ℝ] Space d) (z : Space d), A⁻¹ ≤ r → r ≤ A → ‖z‖ ≤ A → ∀ u : ℝ, 0 ≤ u →
      P {ω | ∃ x ∈ F, u < |corr φ S hr O z ω x|} ≤ ENNReal.ofReal (C * Real.exp (-c * u ^ 2)) := by
  obtain ⟨N, -, hN⟩ := Gbd.exists_cbox_of_isBounded hF
  obtain ⟨c₁, hc₁, h₁⟩ := mean_sub_tail (by omega) φ φ (A ^ 2)
  obtain ⟨c₂, C₂, hc₂, hC₂, h₂⟩ := avg_sub_tail K hd φ (Bornology.isBounded_singleton (x := (0 : Space d)))
  obtain ⟨c₃, C₃, hc₃, hC₃, h₃⟩ := G_tail K hd (Metric.isBounded_closedBall (x := (0 : Space d)) (r := A + A * N))
  refine ⟨min (c₁ / 9) (min (c₂ / 9) (c₃ / 9)), 2 + (C₂ + C₃), by positivity, by positivity, fun {Ω _ P} S {r} hr O z h1 h2 h3 u hu => ?_⟩
  have hA0 : 0 < A := by linarith
  have hu3 : 0 ≤ u / 3 := by positivity
  have hs := isSpherePinnedField_h hd S
  have : IsProbabilityMeasure P := S.whiteNoise.isProbabilityMeasure
  have hAr : 1 ≤ A * r := by rwa [inv_le_iff_one_le_mul₀' hA0] at h1
  have p₁ := h₁ (P := P) hs.field hr one_pos z 0 (by nlinarith) (by nlinarith) (by rw [sub_zero]; nlinarith) _ hu3
  have p₂ := h₂ S 0 _ hu3
  have p₃ := h₃ S _ hu3
  rw [show -c₁ * (u / 3) ^ 2 = 0 - c₁ / 9 * u ^ 2 by ring] at p₁
  rw [show C₂ * ((0 : ℕ) : ℝ) - c₂ * (u / 3) ^ 2 = 0 - c₂ / 9 * u ^ 2 by push_cast; ring] at p₂
  rw [show -c₃ * (u / 3) ^ 2 = 0 - c₃ / 9 * u ^ 2 by ring] at p₃
  have p₂₃ := two_tails hC₂ hC₃ (sq_nonneg u) (measure_union_le _ _) p₂ p₃
  refine (two_tails two_pos (by positivity) (sq_nonneg u) ((measure_mono ?_).trans (measure_union_le _ _)) p₁ p₂₃).trans (le_of_eq (by congr 3; ring))
  rintro ω ⟨x, hx, hlt⟩
  by_contra hn
  have hn' : ¬ (_ ∨ _ ∨ _) := hn
  simp only [mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at hn'
  obtain ⟨b1, b2, b3⟩ := hn'
  have x2 := b2 0 rfl
  have e : smoothAvg φ (S.h ω) 0 0 = mean φ one_pos 0 (S.h ω) := by
    rw [smoothAvg_eq_mean, mean_eq (NeZero.pos d), mean_eq (NeZero.pos d), pow_zero]
  rw [e, Nat.cast_zero, S.band_self, sub_zero] at x2
  have x3 := b3 (z + r • O x) (by
    rw [mem_closedBall_zero_iff]
    refine (norm_add_le _ _).trans (add_le_add h3 ?_)
    rw [norm_smul, Real.norm_of_nonneg hr.le, O.norm_map]
    exact mul_le_mul h2 (hN x hx) (norm_nonneg _) hA0.le)
  change u < |mean φ hr z (S.h ω) - S.G ω (z + r • O x)| at hlt
  have x1 := abs_le.1 b1
  have x2 := abs_le.1 x2
  have x3 := abs_le.1 x3
  exact hlt.not_ge (abs_le.2 ⟨by linarith, by linarith⟩)

end ChargeContinuity.A2
