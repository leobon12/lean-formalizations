import PositiveQMetric.S13.B_16

/-!
# SV-14.2: canonical inverse Euclidean Hölder control

Lemma 13.3's standing input for a canonical metric, paper §13.2 text lines
2857–2877 (PDF p. 54), proved as in Lemma 13.2 (lines 2846–2853) from:
the transferred canonical inverse crossing moments of Theorem 11.1 (§12,
SV-13.3), here in the raw-profile unit `c_r e^{ξ h_r(z)}` at scales `r ≤ 1`;
the profile bound (13.2) at `η = 1`; the Gaussian sphere-average moments of
Lemma 2.5 (MinkowskiContent's `lintegral_ofReal_sNorm_rpow_le`); and the
length/continuity geometry of Proposition 12.7.

The canonical metric `M` is a random metric on the probability space, not a
function of the field: field determination is Proposition 13.10, which comes
later. The proof reuses the S13 (SV-13.16) dyadic union bound
`S13.ae_dyadic_crossing_lower` and the deterministic
`S13.compact_inverseHolder_of_dyadic_crossings`; the first-moment step is the
S13 Cauchy–Schwarz argument restricted to the scales `r ≤ 1` that it uses,
with the exponent `ξQ+1` coming from the profile slack.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric.S14

open PositiveQMetric.S13

/-- The raw-profile normalizing unit `c_r exp(ξ h_r(z))`. -/
def profileUnit {d : ℕ} (c : ℝ → ℝ) (ξ : ℝ) (h : Distribution d) (r : Scale)
    (z : Space d) : ℝ :=
  c r.1 * Real.exp (ξ * HigherDimLQGMetric.sphereAvg h r.1 z)

/-- (13.2) at `η = 1` against the unit scale: `r^(ξQ+1) ≤ (C/c₁) c_r` for `r ≤ 1`. -/
theorem power_le_profile {c : ℝ → ℝ} {ξ Q C : ℝ} (hC : 0 < C) (hc1 : 0 < c 1)
    (hprofile : ∀ s r : ℝ, 0 < s → s ≤ r → C⁻¹ * (s / r) ^ (ξ * Q + 1) ≤ c s / c r)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    r ^ (ξ * Q + 1) ≤ (C / c 1) * c r := by
  have h := hprofile r 1 hr hr1
  rw [div_one, le_div_iff₀ hc1] at h
  have : (C / c 1) * c r = C * (c r / c 1) := by ring
  rw [this]
  have h' : C⁻¹ * r ^ (ξ * Q + 1) ≤ c r / c 1 := by rw [le_div_iff₀ hc1]; exact h
  calc r ^ (ξ * Q + 1) = C * (C⁻¹ * r ^ (ξ * Q + 1)) := by field_simp
    _ ≤ C * (c r / c 1) := mul_le_mul_of_nonneg_left h' hC.le

/-- The first unnormalized inverse crossing moment for a canonical metric at
scales `r ≤ 1`, from its second inverse moment in raw-profile units. The two
factors in Cauchy–Schwarz may be dependent. -/
theorem canonical_inverse_crossing_firstMoment {d : ℕ} (hd : 2 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (M : Ω → ExtMetric (Space d)) (h : Ω → Distribution d)
    (hh : HigherDimLQGMetric.IsNormalizedLGF h P)
    (ξ Q : ℝ) (hξ : 0 < ξ) (c : ℝ → ℝ) (hc : ∀ r, 0 < r → 0 < c r)
    {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hprofile : ∀ s r : ℝ, 0 < s → s ≤ r → C₀⁻¹ * (s / r) ^ (ξ * Q + 1) ≤ c s / c r)
    (hm : ∀ (r : Scale) (z : Space d),
      AEMeasurable (fun ω => cross (M ω) z r.1 (2 * r.1)) P)
    {C : ℝ≥0∞} (hC : C < ⊤)
    (hsecond : ∀ (r : Scale), r.1 ≤ 1 → ∀ (z : Space d),
      ∫⁻ ω, (ENNReal.ofReal (profileUnit c ξ (h ω) r z) /
        cross (M ω) z r.1 (2 * r.1)) ^ (2 : ℝ) ∂P ≤ C)
    (R : ℝ) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ r : Scale, r.1 ≤ 1 →
      ∀ z : Space d, ‖z‖ ≤ R →
        ∫⁻ ω, (cross (M ω) z r.1 (2 * r.1))⁻¹ ∂P ≤
          B * ENNReal.ofReal (r.1 ^ (-((ξ * Q + 1) + ξ ^ 2))) := by
  set Q' : ℝ := Q + ξ⁻¹ with hQ'
  have hξQ' : ξ * Q' = ξ * Q + 1 := by rw [hQ']; field_simp
  have hc1 := hc 1 one_pos
  set k : ℝ := C₀ / c 1 with hk
  have hk0 : 0 < k := div_pos hC₀ hc1
  let A := Real.exp (2 * ξ ^ 2 *
    (2 * HigherDimLQGMetric.sphEnergy d + 2 * Real.log (max R 0 + 2)))
  have hA : 0 < A := Real.exp_pos _
  let C' : ℝ≥0∞ := ENNReal.ofReal k ^ (2 : ℝ) * C
  have hC' : C' < ⊤ := ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top) hC
  refine ⟨C' ^ (1 / 2 : ℝ) * ENNReal.ofReal A ^ (1 / 2 : ℝ),
    ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hC'.ne)
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top), ?_⟩
  intro r hr z hz
  let S : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (HigherDimLQGMetric.sNorm ξ Q' (h ω) r.1 z)
  let U : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (profileUnit c ξ (h ω) r z)
  let X : Ω → ℝ≥0∞ := fun ω => cross (M ω) z r.1 (2 * r.1)
  have hS0 (ω) : S ω ≠ 0 := (ENNReal.ofReal_pos.mpr
    (HigherDimLQGMetric.sNorm_pos ξ Q' (h ω) r.2 z)).ne'
  have hSt (ω) : S ω ≠ ⊤ := ENNReal.ofReal_ne_top
  have hSm : AEMeasurable S P :=
    (ENNReal.measurable_ofReal.comp
      (MinkowskiContent.Moments.measurable_sNorm hh.1.measurable ξ Q' r.1 z)).aemeasurable
  have hSU (ω) : S ω ≤ ENNReal.ofReal k * U ω := by
    rw [← ENNReal.ofReal_mul hk0.le]
    apply ENNReal.ofReal_le_ofReal
    simp only [HigherDimLQGMetric.sNorm, profileUnit, hξQ']
    have hp := power_le_profile hC₀ hc1 hprofile r.2 hr
    have he : 0 < Real.exp (ξ * HigherDimLQGMetric.sphereAvg (h ω) r.1 z) := Real.exp_pos _
    calc r.1 ^ (ξ * Q + 1) * Real.exp (ξ * HigherDimLQGMetric.sphereAvg (h ω) r.1 z)
        ≤ (k * c r.1) * Real.exp (ξ * HigherDimLQGMetric.sphereAvg (h ω) r.1 z) :=
          mul_le_mul_of_nonneg_right hp he.le
      _ = _ := by ring
  have hsec' : (∫⁻ ω, (S ω / X ω) ^ (2 : ℝ) ∂P) ≤ C' := by
    calc (∫⁻ ω, (S ω / X ω) ^ (2 : ℝ) ∂P)
        ≤ ∫⁻ ω, ENNReal.ofReal k ^ (2 : ℝ) * (U ω / X ω) ^ (2 : ℝ) ∂P := by
          apply lintegral_mono
          intro ω
          show (S ω / X ω) ^ (2 : ℝ) ≤ ENNReal.ofReal k ^ (2 : ℝ) * (U ω / X ω) ^ (2 : ℝ)
          rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
          apply ENNReal.rpow_le_rpow _ (by norm_num)
          rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ← mul_assoc,
            mul_comm (ENNReal.ofReal k) _, mul_assoc]
          exact mul_le_mul' le_rfl (by simpa only [mul_comm] using hSU ω)
      _ = ENNReal.ofReal k ^ (2 : ℝ) * ∫⁻ ω, (U ω / X ω) ^ (2 : ℝ) ∂P :=
          lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
            ENNReal.ofReal_ne_top)
      _ ≤ C' := mul_le_mul' le_rfl (hsecond r hr z)
  have hprod (ω) : (X ω)⁻¹ = (S ω / X ω) * (S ω)⁻¹ := by
    rw [div_eq_mul_inv, mul_assoc, mul_comm ((X ω)⁻¹), ← mul_assoc,
      ENNReal.mul_inv_cancel (hS0 ω) (hSt ω), one_mul]
  have hG : (∫⁻ ω, ((S ω)⁻¹) ^ (2 : ℝ) ∂P) ≤
      ENNReal.ofReal A * ENNReal.ofReal (r.1 ^ (-2 * (ξ * Q' + ξ ^ 2))) := by
    have hsphere := MinkowskiContent.Moments.lintegral_ofReal_sNorm_rpow_le
      hd hh ξ Q' r.2 hr z (-2)
    have he : (-2 : ℝ) * ξ * Q' - (-2 * ξ) ^ 2 / 2 = -2 * (ξ * Q' + ξ ^ 2) := by ring
    have hconst : Real.exp ((-2 * ξ) ^ 2 / 2 * MinkowskiContent.Moments.sphK d z) ≤ A := by
      dsimp [A, MinkowskiContent.Moments.sphK]
      apply Real.exp_le_exp.mpr
      have hlog : Real.log (‖z‖ + 2) ≤ Real.log (max R 0 + 2) :=
        Real.log_le_log (by positivity) (by linarith [le_max_left R 0])
      nlinarith [sq_nonneg ξ]
    calc
      (∫⁻ ω, ((S ω)⁻¹) ^ (2 : ℝ) ∂P) = ∫⁻ ω, S ω ^ (-2 : ℝ) ∂P := by
        simp only [ENNReal.inv_rpow, ENNReal.rpow_neg]
      _ ≤ ENNReal.ofReal (Real.exp ((-2 * ξ) ^ 2 / 2 *
          MinkowskiContent.Moments.sphK d z) * r.1 ^ (-2 * (ξ * Q' + ξ ^ 2))) := by
        simpa only [S, he] using hsphere
      _ ≤ ENNReal.ofReal (A * r.1 ^ (-2 * (ξ * Q' + ξ ^ 2))) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hconst
          (Real.rpow_nonneg r.2.le _))
      _ = _ := ENNReal.ofReal_mul hA.le
  have hHolder := ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two
    (hSm.div (hm r z)) hSm.inv
  calc
    (∫⁻ ω, (X ω)⁻¹ ∂P) = ∫⁻ ω, (S ω / X ω) * (S ω)⁻¹ ∂P := by
      exact lintegral_congr fun ω => hprod ω
    _ ≤ (∫⁻ ω, (S ω / X ω) ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) *
        (∫⁻ ω, ((S ω)⁻¹) ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) := hHolder
    _ ≤ C' ^ (1 / 2 : ℝ) *
        (ENNReal.ofReal A * ENNReal.ofReal (r.1 ^ (-2 * (ξ * Q' + ξ ^ 2)))) ^ (1 / 2 : ℝ) := by
      exact mul_le_mul' (ENNReal.rpow_le_rpow hsec' (by norm_num))
        (ENNReal.rpow_le_rpow hG (by norm_num))
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg (ENNReal.ofReal A) _ (by norm_num),
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos r.2 _),
        ← Real.rpow_mul r.2.le]
      have he : -2 * (ξ * Q' + ξ ^ 2) * (1 / 2 : ℝ) = -((ξ * Q + 1) + ξ ^ 2) := by
        rw [hξQ']; ring
      rw [he]
      exact (mul_assoc _ _ _).symm

/-- SV-14.2 (`canonical_inverse_holder`): a deterministic exponent `a > 0`
such that, almost surely, for every compact set `K` there is a finite random
`C_K > 0` with `‖u-v‖ ≤ C_K M(u,v)^a` on `K` (trivial at infinite distance).
One event works for every compact set. The conclusion is exactly the
SV-13.16 contract `S13.SV13_16Input`, now for a canonical metric; the
exponent depends only on `d, ξ, Q`. -/
theorem canonical_inverse_holder {d : ℕ} (hd : 3 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (M : Ω → LSCMetric (Space d)) (h : Ω → Distribution d)
    (hh : HigherDimLQGMetric.IsNormalizedLGF h P)
    (ξ Q : ℝ) (hξ : 0 < ξ) (hQ : 0 < Q) (c : ℝ → ℝ) (hc : ∀ r, 0 < r → 0 < c r)
    {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hprofile : ∀ s r : ℝ, 0 < s → s ≤ r → C₀⁻¹ * (s / r) ^ (ξ * Q + 1) ≤ c s / c r)
    (hm : ∀ (r : Scale) (z : Space d),
      AEMeasurable (fun ω => cross (M ω).toExtMetric z r.1 (2 * r.1)) P)
    (hinv : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (r : Scale), r.1 ≤ 1 → ∀ (z : Space d),
      ∫⁻ ω, (ENNReal.ofReal (profileUnit c ξ (h ω) r z) /
        cross (M ω).toExtMetric z r.1 (2 * r.1)) ^ (2 : ℝ) ∂P ≤ C)
    (hL : ∀ᵐ ω ∂P, (M ω).toExtMetric.IsLength)
    (hcont : ∀ᵐ ω ∂P, ∀ {γ : ℝ → Space d}, (M ω).toExtMetric.IsCurve γ 0 1 →
      (M ω).toExtMetric.len γ 0 1 < ⊤ → ContinuousOn γ (Icc 0 1)) :
    SV13_16Input P M := by
  obtain ⟨C, hC, hsecond⟩ := hinv
  let t := (ξ * Q + 1) + ξ ^ 2
  have hβ : 0 < t + d + 2 := by dsimp [t]; positivity
  have hcube (m : ℕ) : ∀ᵐ ω ∂P, ∃ C : ℝ, 0 < C ∧
      ∀ x ∈ HigherDimLFPP.DGZ.cbox 0 m, ∀ y ∈ HigherDimLFPP.DGZ.cbox 0 m,
        ENNReal.ofReal ‖x - y‖ ≤ ENNReal.ofReal C * M ω (x, y) ^ (t + d + 2)⁻¹ := by
    obtain ⟨B, hB, hfirst⟩ := canonical_inverse_crossing_firstMoment (by omega : 2 ≤ d)
      P (fun ω => (M ω).toExtMetric) h hh ξ Q hξ c hc hC₀ hprofile hm hC hsecond
      (Real.sqrt d * m)
    have hgrid := ae_dyadic_crossing_lower (m := m) P
      (fun ω => (M ω).toExtMetric) t
      (fun n v => hm ⟨(2 : ℝ)⁻¹ ^ n, by positivity⟩
        (HigherDimLFPP.DGZ.latPt ((2 : ℝ)⁻¹ ^ n / 4) v)) hB
      (fun n v hv => hfirst ⟨(2 : ℝ)⁻¹ ^ n, by positivity⟩
          (pow_le_one₀ (by norm_num) (by norm_num)) _ (dyadicGrid_norm_le hv))
    filter_upwards [hgrid, hL, hcont] with ω hgood hlength hgeometry
    exact compact_inverseHolder_of_dyadic_crossings (M ω) hlength
      (fun hP hfinite => hgeometry hP hfinite) hβ hgood
  refine ⟨(t + d + 2)⁻¹, inv_pos.mpr hβ, ?_⟩
  filter_upwards [ae_all_iff.mpr hcube] with ω hω
  intro K hK
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : Space d) |>.mp hK.isBounded
  obtain ⟨m, hmR⟩ := exists_nat_gt R
  obtain ⟨C, hC, hbound⟩ := hω m
  have hsub : K ⊆ HigherDimLFPP.DGZ.cbox 0 m := by
    intro x hx i
    have hnorm : ‖x‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hR hx
    simpa only [PiLp.zero_apply, sub_zero] using
      ((HigherDimLFPP.DGZ.abs_apply_le_norm x i).trans (hnorm.trans hmR.le))
  exact ⟨C, hC, fun x hx y hy => hbound x (hsub hx) y (hsub hy)⟩

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.canonical_inverse_crossing_firstMoment
#print axioms PositiveQMetric.S14.canonical_inverse_holder
