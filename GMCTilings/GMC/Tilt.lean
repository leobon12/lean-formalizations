import GMCTilings.GMC.Limit

/-!
# The Cameron–Martin formula at the mollified field (T3, proof of Lemma 4.D)

For a measurable function `Φ` of the pairings: `E[Φ(h) D_δ(z)] = n_δ(z) E[Φ(h + β covBil(·, m_δ^z))]`, and its two-point form.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace GMCTilings

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d}

/-- The Cameron–Martin formula for one direction `m`. -/
theorem IsCovField.lintegral_tilt (hh : IsCovField h P) (β : ℝ) (m : TestRd d) {Φ : (TestRd d → ℝ) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ ω, Φ (fun φ => h ω φ) * ENNReal.ofReal (Real.exp (β * h ω m - β ^ 2 * covBil m m / 2)) ∂P =
      ∫⁻ ω, Φ (fun φ => h ω φ + β * covBil φ m) ∂P := by
  by_cases hβ : β = 0
  · subst hβ
    simp
  have hcov : ∀ φ : TestRd d, QuantumZipper.CameronMartin.covK (fun (φ : TestRd d) (ω : Ω) => h ω φ) P φ m = covBil φ m :=
    fun φ => hh.cov φ m
  have hsh : ∀ φ : TestRd d, QuantumZipper.CameronMartin.covShift (fun (φ : TestRd d) (ω : Ω) => h ω φ) P (Finsupp.single m β) φ =
      β * covBil φ m := fun φ => by
    simp only [QuantumZipper.CameronMartin.covShift, Finsupp.support_single _ hβ, Finset.sum_singleton,
      Finsupp.single_eq_same, hcov]
  have hdens : ∀ ω, QuantumZipper.CameronMartin.tiltDensity (fun (φ : TestRd d) (ω : Ω) => h ω φ) P (Finsupp.single m β) ω =
      Real.exp (β * h ω m - β ^ 2 * covBil m m / 2) := fun ω => by
    simp only [QuantumZipper.CameronMartin.tiltDensity, QuantumZipper.CameronMartin.comb, QuantumZipper.CameronMartin.covNorm,
      Finsupp.support_single _ hβ, Finset.sum_singleton, Finsupp.single_eq_same, hsh]
    congr 2
    ring
  have ht := QuantumZipper.PalmNorm.lintegral_mul_tiltDensity hh.gaussian (fun φ => hh.measurable_apply φ) (fun φ => hh.centered φ)
    (Finsupp.single m β) Φ hΦ
  simp only [hdens, hsh] at ht
  exact ht

/-- `n_δ = const · exp(β² Var/2)`. -/
theorem nnK_eq (hd : 1 ≤ d) (β : ℝ) {δ : ℝ} (hδ : 0 < δ) (z : Rd d) :
    nnK β δ z = gmcConst d β * δ ^ (β ^ 2 / 2) * Real.exp (β ^ 2 * covBil (mollTest δ z) (mollTest δ z) / 2) := by
  rw [covBil_mollTest_self hd hδ]
  unfold gmcConst nnK
  rw [Real.rpow_def_of_pos hδ, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- `E[Φ(h) D_δ(z)] = n_δ(z) E[Φ(h + β covBil(·, m_δ^z))]`. -/
theorem IsCovField.lintegral_mul_gmcDens (hd : 1 ≤ d) (hh : IsCovField h P) (β : ℝ) {δ : ℝ} (hδ : 0 < δ) (z : Rd d)
    {Φ : (TestRd d → ℝ) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ ω, Φ (fun φ => h ω φ) * ENNReal.ofReal (gmcDens β (h ω) δ z) ∂P =
      ENNReal.ofReal (nnK β δ z) * ∫⁻ ω, Φ (fun φ => h ω φ + β * covBil φ (mollTest δ z)) ∂P := by
  have hn : 0 ≤ nnK β δ z := (Real.exp_pos _).le
  rw [← hh.lintegral_tilt β (mollTest δ z) hΦ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ω => ?_
  have e : gmcDens β (h ω) δ z = nnK β δ z *
      Real.exp (β * h ω (mollTest δ z) - β ^ 2 * covBil (mollTest δ z) (mollTest δ z) / 2) := by
    rw [nnK_eq hd β hδ z]
    unfold gmcDens mollField
    rw [mul_assoc (gmcConst d β * _), ← Real.exp_add]
    congr 2
    ring
  rw [e, ENNReal.ofReal_mul hn]
  ring

/-- `exp(aK) = const² · exp(β² Var(m_v + m_w)/2)`. -/
theorem IsCovField.exp_aK_eq (hd : 1 ≤ d) (hh : IsCovField h P) (β : ℝ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (v w : Rd d) :
    Real.exp (aK β s t v w) = gmcConst d β * s ^ (β ^ 2 / 2) * (gmcConst d β * t ^ (β ^ 2 / 2)) *
      Real.exp (β ^ 2 * covBil (mollTest s v + mollTest t w) (mollTest s v + mollTest t w) / 2) := by
  rw [hh.covBil_add_add, covBil_mollTest_self hd hs, covBil_mollTest_self hd ht, covBil_mollTest hs ht]
  unfold gmcConst aK
  rw [Real.rpow_def_of_pos hs, Real.rpow_def_of_pos ht, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- The two-point form: `E[Φ(h) D_s(v) D_t(w)] = e^{aK} E[Φ(h + β covBil(·, m_s^v) + β covBil(·, m_t^w))]`. -/
theorem IsCovField.lintegral_mul_gmcDens_mul (hd : 1 ≤ d) (hh : IsCovField h P) (β : ℝ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (v w : Rd d)
    {Φ : (TestRd d → ℝ) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ ω, Φ (fun φ => h ω φ) * ENNReal.ofReal (gmcDens β (h ω) s v * gmcDens β (h ω) t w) ∂P =
      ENNReal.ofReal (Real.exp (aK β s t v w)) *
        ∫⁻ ω, Φ (fun φ => h ω φ + (β * covBil φ (mollTest s v) + β * covBil φ (mollTest t w))) ∂P := by
  have hsh : ∀ φ : TestRd d, β * covBil φ (mollTest s v) + β * covBil φ (mollTest t w) = β * covBil φ (mollTest s v + mollTest t w) := by
    intro φ
    rw [hh.covBil_comm φ (mollTest s v + mollTest t w), hh.covBil_add_left, hh.covBil_comm (mollTest s v) φ,
      hh.covBil_comm (mollTest t w) φ]
    ring
  simp_rw [hsh]
  rw [← hh.lintegral_tilt β (mollTest s v + mollTest t w) hΦ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ω => ?_
  set m := mollTest s v + mollTest t w with hm
  have e : gmcDens β (h ω) s v * gmcDens β (h ω) t w = Real.exp (aK β s t v w) *
      Real.exp (β * h ω m - β ^ 2 * covBil m m / 2) := by
    rw [hh.exp_aK_eq hd β hs ht v w, ← hm]
    unfold gmcDens mollField
    have e1 : h ω m = h ω (mollTest s v) + h ω (mollTest t w) := by rw [hm, map_add]
    have e2 : Real.exp (β * h ω (mollTest s v)) * Real.exp (β * h ω (mollTest t w)) =
        Real.exp (β ^ 2 * covBil m m / 2) * Real.exp (β * h ω m - β ^ 2 * covBil m m / 2) := by
      rw [← Real.exp_add, ← Real.exp_add, e1]
      congr 1
      ring
    calc _ = gmcConst d β * s ^ (β ^ 2 / 2) * (gmcConst d β * t ^ (β ^ 2 / 2)) *
          (Real.exp (β * h ω (mollTest s v)) * Real.exp (β * h ω (mollTest t w))) := by ring
      _ = _ := by rw [e2]; ring
  rw [e, ENNReal.ofReal_mul (Real.exp_pos _).le]
  ring

end GMCTilings
