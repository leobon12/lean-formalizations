import PositiveQMetric.S14.LowerCharges
import PositiveQMetric.S14.CoreInputs
import PositiveQMetric.S14.Core

/-!
# SV-14.13: the unconditional moment envelope (13.7)

Lemma 13.7, display (13.7), paper text lines 3111–3124 (PDF p. 58). The core
envelope `Z_L = C 2^{dL} (cᴱ_(r2^-L)/cᴱ_r) exp(ξ sup_(V') [G_(r2^-L) - h_r(z)])`
(`coreEnvelope`) is defined on every outcome. For each `p > 0`,

  `E[Z_L^p] ≤ exp(C_p (L+1))`, uniformly in `z, r`.

Proof: `sup_(V')(G - h_r(z)) ≤ sup_(V')|G - G(z)| + (G(z) - h_r(z))`; the
product of the two exponentials is at most half the sum of their squares
(Cauchy–Schwarz in AM-GM form, no independence). The compact coarse increment
supremum has the proved exponential moment `full_coarse_increment_sup_exp_moment`
(Lemma 2.5 / (2.13), SV-14.12 packet), whose chaining mean is linear in
`L+1` by `sup_mean_le_envelope`; the scalar coarse/sphere-average increment is
the named Gaussian input `CoarseSphereAverageIncrementInput` (SV-01.9/SV-02.3,
variance `O(1 + log(r/s))`). The profile ratio is `O(2^L)` by (13.2) at
`η = 1`, and the mesh factor is `2^{dL}`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal

namespace PositiveQMetric.S14

/-- AM-GM form of Cauchy–Schwarz for two exponentials. -/
theorem exp_mul_add_le_half (u s y : ℝ) :
    Real.exp (u * (s + y)) ≤ (Real.exp ((2 * u) * s) + Real.exp ((2 * u) * y)) / 2 := by
  have ha : Real.exp ((2 * u) * s) = Real.exp (u * s) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hb : Real.exp ((2 * u) * y) = Real.exp (u * y) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [ha, hb, mul_add, Real.exp_add]
  nlinarith [sq_nonneg (Real.exp (u * s) - Real.exp (u * y))]

/-- The supremum of `G - h` over a closed ball is at most the increment
supremum plus the centered scalar. -/
theorem sup_sub_le_increment_add {d : ℕ} (G : Space d → ℝ) (hG : Continuous G)
    (z : Space d) (ρ h : ℝ) (hρ : 0 ≤ ρ) :
    (⨆ x : Metric.closedBall z ρ, (G x - h)) ≤
      (⨆ x : Metric.closedBall z ρ, |G x - G z|) + (G z - h) := by
  have hz : z ∈ Metric.closedBall z ρ := Metric.mem_closedBall_self hρ
  have : Nonempty (Metric.closedBall z ρ) := ⟨⟨z, hz⟩⟩
  have hbdd : BddAbove (range fun x : Metric.closedBall z ρ => |G x - G z|) := by
    have hc : IsCompact (Metric.closedBall z ρ) := isCompact_closedBall z ρ
    obtain ⟨B, hB⟩ := (hc.image (by fun_prop : Continuous fun x => |G x - G z|)).bddAbove
    refine ⟨B, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact hB ⟨x, x.2, rfl⟩
  apply ciSup_le
  intro x
  have h1 : G x - G z ≤ |G x - G z| := le_abs_self _
  have h2 := le_ciSup hbdd x
  linarith

/-- The explicit Gaussian chaining bound of `full_coarse_increment_sup_exp_moment`
is `exp(O(L+1))` at the scale pair `(r 2^-L, κ r)`. -/
theorem coarse_increment_bound_linear (d : ℕ) (Lc Lb κ u : ℝ) (hLc : 0 < Lc) (hLb : 0 < Lb)
    (hκ : 1 ≤ κ) (hu : 0 < u) :
    ∃ c : ℝ, ∀ (L : ℕ),
      let V := Real.log κ + ((L : ℝ) + 1) * Real.log 2
      let a := (2⁻¹ : ℝ) ^ L
      let M := 2 * HigherDimLFPP.SupB.supMean d Lb V (d * Real.log (2 * κ / a + 1)) +
        HigherDimLFPP.Osc.blockConst d Lc 1 + 1
      let T := 9 * (V + Lc)
      (1 + 2 * u) * Real.exp (u * (M + 2 * T + 1) + T * (u + 1) ^ 2 / 2) ≤
        Real.exp (c * ((L : ℝ) + 1)) := by
  set A : ℝ := Real.log κ + Real.log 2 with hA
  set B : ℝ := (d : ℝ) * (Real.log (2 * κ + 1) + Real.log 2) with hB
  have hlk : 0 ≤ Real.log κ := Real.log_nonneg hκ
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by
    have : 0 ≤ Real.log (2 * κ + 1) := Real.log_nonneg (by linarith)
    positivity
  set Cs : ℝ := 2 * Real.sqrt (1 + B) * Real.sqrt (A / 2) +
    HigherDimLFPP.Osc.blockConst d Lb (Real.sqrt d) +
    2 * Real.sqrt (1 + B) * Real.sqrt (Real.pi ^ 2 * ((Real.sqrt d) ^ 2 * Lb) / 8) with hCs
  have hbc := HigherDimLFPP.Osc.blockConst_nonneg d (L := Lc) (zero_le_one)
  have hCs0 : 0 ≤ Cs := by
    have := HigherDimLFPP.Osc.blockConst_nonneg d (L := Lb) (Real.sqrt_nonneg (d : ℝ))
    positivity
  set bc := HigherDimLFPP.Osc.blockConst d Lc 1
  set m₀ : ℝ := 2 * Cs + bc + 1 with hm₀
  set T₀ : ℝ := 9 * (A + Lc) with hT₀
  refine ⟨2 * u + u * (m₀ + 2 * T₀ + 1) + T₀ * (u + 1) ^ 2 / 2, fun L => ?_⟩
  intro V a M T
  set t : ℝ := (L : ℝ) + 1 with ht
  have ht1 : 1 ≤ t := by rw [ht]; linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
  have hV : V ≤ A * t := by
    change Real.log κ + t * Real.log 2 ≤ (Real.log κ + Real.log 2) * t
    nlinarith
  have ha : 0 < a := by positivity
  have hq : (d : ℝ) * Real.log (2 * κ / a + 1) ≤ B * t := by
    have hinv : 1 / a = (2 : ℝ) ^ L := by simp [a]
    have hpos : 0 < 2 * κ / a + 1 := by positivity
    have hle : 2 * κ / a + 1 ≤ (2 * κ + 1) * (2 : ℝ) ^ L := by
      rw [div_eq_mul_one_div, hinv]
      have h2L : 1 ≤ (2 : ℝ) ^ L := one_le_pow₀ (by norm_num)
      nlinarith
    have hlog : Real.log (2 * κ / a + 1) ≤ Real.log (2 * κ + 1) + (L : ℝ) * Real.log 2 := by
      calc Real.log (2 * κ / a + 1) ≤ Real.log ((2 * κ + 1) * (2 : ℝ) ^ L) :=
            Real.log_le_log hpos hle
        _ = Real.log (2 * κ + 1) + (L : ℝ) * Real.log 2 := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hl : 0 ≤ Real.log (2 * κ + 1) := Real.log_nonneg (by linarith)
    have : Real.log (2 * κ + 1) + (L : ℝ) * Real.log 2 ≤
        (Real.log (2 * κ + 1) + Real.log 2) * t := by
      rw [ht]; nlinarith
    calc (d : ℝ) * Real.log (2 * κ / a + 1)
        ≤ (d : ℝ) * ((Real.log (2 * κ + 1) + Real.log 2) * t) :=
          mul_le_mul_of_nonneg_left (hlog.trans this) (Nat.cast_nonneg d)
      _ = B * t := by rw [hB]; ring
  have hsup := sup_mean_le_envelope d Lb A B t V ((d : ℝ) * Real.log (2 * κ / a + 1))
    hA0 hB0 ht1 hV hq
  have hM : M ≤ m₀ * t := by
    change 2 * HigherDimLFPP.SupB.supMean d Lb V (d * Real.log (2 * κ / a + 1)) + bc + 1 ≤ _
    rw [hm₀]
    have hbc' : bc ≤ bc * t := le_mul_of_one_le_right hbc ht1
    nlinarith
  have hT : T ≤ T₀ * t := by
    change 9 * (V + Lc) ≤ 9 * (A + Lc) * t
    nlinarith
  have hT0 : 0 ≤ T := by
    change 0 ≤ 9 * (V + Lc)
    have : 0 ≤ V := by positivity
    positivity
  have h1 : 1 + 2 * u ≤ Real.exp (2 * u * t) := by
    have := Real.add_one_le_exp (2 * u * t)
    nlinarith
  have hexp : u * (M + 2 * T + 1) + T * (u + 1) ^ 2 / 2 ≤
      (u * (m₀ + 2 * T₀ + 1) + T₀ * (u + 1) ^ 2 / 2) * t := by
    have hu2 : 0 ≤ (u + 1) ^ 2 := sq_nonneg _
    have e1 : u * (M + 2 * T + 1) ≤ u * (m₀ * t + 2 * (T₀ * t) + t) :=
      mul_le_mul_of_nonneg_left (by linarith) hu.le
    have e2 : T * (u + 1) ^ 2 / 2 ≤ T₀ * t * (u + 1) ^ 2 / 2 := by
      have := mul_le_mul_of_nonneg_right hT hu2
      linarith
    calc u * (M + 2 * T + 1) + T * (u + 1) ^ 2 / 2
        ≤ u * (m₀ * t + 2 * (T₀ * t) + t) + T₀ * t * (u + 1) ^ 2 / 2 := add_le_add e1 e2
      _ = (u * (m₀ + 2 * T₀ + 1) + T₀ * (u + 1) ^ 2 / 2) * t := by ring
  calc (1 + 2 * u) * Real.exp (u * (M + 2 * T + 1) + T * (u + 1) ^ 2 / 2)
      ≤ Real.exp (2 * u * t) *
          Real.exp ((u * (m₀ + 2 * T₀ + 1) + T₀ * (u + 1) ^ 2 / 2) * t) :=
        mul_le_mul h1 (Real.exp_le_exp.mpr hexp) (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp ((2 * u + u * (m₀ + 2 * T₀ + 1) + T₀ * (u + 1) ^ 2 / 2) * t) := by
        rw [← Real.exp_add]; congr 1; ring

/-- The core supremum `sup_(V')[G_(r2^-L) - h_r(z)]` has exponential moments
`exp(O(L+1))`, uniformly in `z` and `r`. Here `V'` is the closed Euclidean ball
of radius `κ r` about `z`. -/
theorem core_sup_moment {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d) (H : Ω → Distribution d)
    (hsph : CoarseSphereAverageIncrementInput P W K H)
    {κ : ℝ} (hκ : 1 ≤ κ) {u₀ : ℝ} (hu₀ : 0 < u₀) :
    ∃ c : ℝ, ∀ (L : ℕ) (r : Scale) (z : Space d) (G : Space d → Ω → ℝ),
      (∀ ω, Continuous fun x => G x ω) → (∀ x, Measurable (G x)) →
      (∀ x, G x =ᵐ[P] W (KernelBand.wnsPt K (r.1 * (2⁻¹ : ℝ) ^ L) x)) →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (u₀ * ⨆ x : Metric.closedBall z (κ * r.1),
          (G x ω - HigherDimLQGMetric.sphereAvg (H ω) r.1 z))) ∂P ≤
        ENNReal.ofReal (Real.exp (c * ((L : ℝ) + 1))) := by
  obtain ⟨Lc, Lb, hLc, hLb, hfull⟩ := full_coarse_increment_sup_exp_moment hW K
  obtain ⟨c1, hc1⟩ := coarse_increment_bound_linear d Lc Lb κ (2 * u₀) hLc hLb hκ
    (by positivity)
  obtain ⟨Cs, hCs, hsphb⟩ := hsph
  refine ⟨max c1 (Cs * (2 * u₀) ^ 2), fun L r z G hGc hGm hGa => ?_⟩
  set t : ℝ := (L : ℝ) + 1 with ht
  have ht1 : 1 ≤ t := by rw [ht]; linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
  let a : Scale := ⟨r.1 * (2⁻¹ : ℝ) ^ L, by have := r.2; positivity⟩
  let b : Scale := ⟨κ * r.1, by have := r.2; positivity⟩
  have hp2 : (2⁻¹ : ℝ) ^ L ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hab : a.1 ≤ b.1 := by
    change r.1 * (2⁻¹ : ℝ) ^ L ≤ κ * r.1
    have := r.2
    nlinarith
  have har : a.1 ≤ r.1 := by
    change r.1 * (2⁻¹ : ℝ) ^ L ≤ r.1
    have := r.2
    nlinarith
  set V : ℝ := Real.log κ + t * Real.log 2 with hVdef
  have hlk : 0 ≤ Real.log κ := Real.log_nonneg hκ
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hV : 0 < V := by positivity
  have h22 : (2⁻¹ : ℝ) ^ L * (2 : ℝ) ^ L = 1 := by rw [← mul_pow]; norm_num
  have hba : b.1 / a.1 = κ * (2 : ℝ) ^ L := by
    change κ * r.1 / (r.1 * (2⁻¹ : ℝ) ^ L) = κ * (2 : ℝ) ^ L
    have := r.2
    rw [div_eq_iff (by positivity)]
    calc κ * r.1 = κ * r.1 * ((2⁻¹ : ℝ) ^ L * (2 : ℝ) ^ L) := by rw [h22, mul_one]
      _ = κ * (2 : ℝ) ^ L * (r.1 * (2⁻¹ : ℝ) ^ L) := by ring
  have hlogV : Real.log (b.1 / a.1) ≤ V := by
    rw [hba, Real.log_mul (by positivity) (by positivity), Real.log_pow, hVdef, ht]
    nlinarith
  obtain ⟨hint1, hbd1⟩ := hfull a b hab z G hGc hGm hGa (2 * u₀) V (by positivity) hV hlogV
  have hba2 : 2 * b.1 / a.1 + 1 = 2 * κ / (2⁻¹ : ℝ) ^ L + 1 := by
    change 2 * (κ * r.1) / (r.1 * (2⁻¹ : ℝ) ^ L) + 1 = _
    have := r.2
    congr 1
    rw [div_eq_div_iff (by positivity) (by positivity)]
    ring
  have hc1L := hc1 L
  simp only [hba2] at hbd1
  have hfirst : ∫ ω, Real.exp ((2 * u₀) * ⨆ x : Metric.closedBall z b.1, |G x ω - G z ω|) ∂P ≤
      Real.exp (max c1 (Cs * (2 * u₀) ^ 2) * t) :=
    hbd1.trans (hc1L.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (by linarith))))
  obtain ⟨hint2, hbd2⟩ := hsphb a r har z G hGc hGm hGa (2 * u₀) (by positivity)
  have hra : r.1 / a.1 = (2 : ℝ) ^ L := by
    change r.1 / (r.1 * (2⁻¹ : ℝ) ^ L) = _
    have := r.2
    rw [div_eq_iff (by positivity)]
    calc r.1 = r.1 * ((2⁻¹ : ℝ) ^ L * (2 : ℝ) ^ L) := by rw [h22, mul_one]
      _ = (2 : ℝ) ^ L * (r.1 * (2⁻¹ : ℝ) ^ L) := by ring
  have hsecond : ∫ ω, Real.exp ((2 * u₀) * (G z ω - HigherDimLQGMetric.sphereAvg (H ω) r.1 z)) ∂P ≤
      Real.exp (max c1 (Cs * (2 * u₀) ^ 2) * t) := by
    refine hbd2.trans (Real.exp_le_exp.mpr ?_)
    rw [hra, Real.log_pow]
    have h1 : 1 + (L : ℝ) * Real.log 2 ≤ t := by
      have : Real.log 2 < 1 := by
        have := Real.log_two_lt_d9; linarith
      rw [ht]; nlinarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
    have hCs0 : 0 ≤ Cs * (2 * u₀) ^ 2 := by positivity
    calc Cs * (2 * u₀) ^ 2 * (1 + (L : ℝ) * Real.log 2) ≤ Cs * (2 * u₀) ^ 2 * t :=
          mul_le_mul_of_nonneg_left h1 hCs0
      _ ≤ max c1 (Cs * (2 * u₀) ^ 2) * t :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
  -- pointwise AM-GM bound
  set e1 : Ω → ℝ := fun ω =>
    Real.exp ((2 * u₀) * ⨆ x : Metric.closedBall z b.1, |G x ω - G z ω|)
  set e2 : Ω → ℝ := fun ω =>
    Real.exp ((2 * u₀) * (G z ω - HigherDimLQGMetric.sphereAvg (H ω) r.1 z))
  have hpt : ∀ ω, Real.exp (u₀ * ⨆ x : Metric.closedBall z (κ * r.1),
      (G x ω - HigherDimLQGMetric.sphereAvg (H ω) r.1 z)) ≤ (e1 ω + e2 ω) / 2 := by
    intro ω
    have hsup := sup_sub_le_increment_add (fun x => G x ω) (hGc ω) z (κ * r.1)
      (HigherDimLQGMetric.sphereAvg (H ω) r.1 z) (by have := r.2; positivity)
    calc Real.exp (u₀ * ⨆ x : Metric.closedBall z (κ * r.1),
          (G x ω - HigherDimLQGMetric.sphereAvg (H ω) r.1 z))
        ≤ Real.exp (u₀ * ((⨆ x : Metric.closedBall z (κ * r.1), |G x ω - G z ω|) +
            (G z ω - HigherDimLQGMetric.sphereAvg (H ω) r.1 z))) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsup hu₀.le)
      _ ≤ (e1 ω + e2 ω) / 2 := exp_mul_add_le_half _ _ _
  have hsum : Integrable (fun ω => (e1 ω + e2 ω) / 2) P := (hint1.add hint2).div_const 2
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (u₀ * ⨆ x : Metric.closedBall z (κ * r.1),
          (G x ω - HigherDimLQGMetric.sphereAvg (H ω) r.1 z))) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal ((e1 ω + e2 ω) / 2) ∂P :=
        lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (hpt ω)
    _ = ENNReal.ofReal (∫ ω, (e1 ω + e2 ω) / 2 ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal hsum
          (Eventually.of_forall fun ω => by positivity)).symm
    _ ≤ ENNReal.ofReal (Real.exp (max c1 (Cs * (2 * u₀) ^ 2) * t)) := by
        apply ENNReal.ofReal_le_ofReal
        rw [integral_div, integral_add hint1 hint2]
        linarith [hfirst, hsecond]

/-- The same Gaussian bound for the upper envelope `sup|G - G(z)| + (G(z) - h_r(z))`
of the core supremum, together with almost-everywhere measurability of the
compact increment supremum (needed for Markov's inequality). -/
theorem core_increment_sum_moment {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d) (H : Ω → Distribution d)
    (hsph : CoarseSphereAverageIncrementInput P W K H)
    {κ : ℝ} (hκ : 1 ≤ κ) {u₀ : ℝ} (hu₀ : 0 < u₀) :
    ∃ c : ℝ, ∀ (L : ℕ) (r : Scale) (z : Space d) (G : Space d → Ω → ℝ),
      (∀ ω, Continuous fun x => G x ω) → (∀ x, Measurable (G x)) →
      (∀ x, G x =ᵐ[P] W (KernelBand.wnsPt K (r.1 * (2⁻¹ : ℝ) ^ L) x)) →
      AEMeasurable (fun ω => ⨆ x : Metric.closedBall z (κ * r.1), |G x ω - G z ω|) P ∧
      ∫⁻ ω, ENNReal.ofReal (Real.exp (u₀ * ((⨆ x : Metric.closedBall z (κ * r.1),
          |G x ω - G z ω|) + (G z ω - HigherDimLQGMetric.sphereAvg (H ω) r.1 z)))) ∂P ≤
        ENNReal.ofReal (Real.exp (c * ((L : ℝ) + 1))) := by
  obtain ⟨Lc, Lb, hLc, hLb, hfull⟩ := full_coarse_increment_sup_exp_moment hW K
  obtain ⟨c1, hc1⟩ := coarse_increment_bound_linear d Lc Lb κ (2 * u₀) hLc hLb hκ
    (by positivity)
  obtain ⟨Cs, hCs, hsphb⟩ := hsph
  refine ⟨max c1 (Cs * (2 * u₀) ^ 2), fun L r z G hGc hGm hGa => ?_⟩
  set t : ℝ := (L : ℝ) + 1 with ht
  have ht1 : 1 ≤ t := by rw [ht]; linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
  let a : Scale := ⟨r.1 * (2⁻¹ : ℝ) ^ L, by have := r.2; positivity⟩
  let b : Scale := ⟨κ * r.1, by have := r.2; positivity⟩
  have hp2 : (2⁻¹ : ℝ) ^ L ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hab : a.1 ≤ b.1 := by
    change r.1 * (2⁻¹ : ℝ) ^ L ≤ κ * r.1
    have := r.2
    nlinarith
  have har : a.1 ≤ r.1 := by
    change r.1 * (2⁻¹ : ℝ) ^ L ≤ r.1
    have := r.2
    nlinarith
  set V : ℝ := Real.log κ + t * Real.log 2 with hVdef
  have hlk : 0 ≤ Real.log κ := Real.log_nonneg hκ
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hV : 0 < V := by positivity
  have h22 : (2⁻¹ : ℝ) ^ L * (2 : ℝ) ^ L = 1 := by rw [← mul_pow]; norm_num
  have hba : b.1 / a.1 = κ * (2 : ℝ) ^ L := by
    change κ * r.1 / (r.1 * (2⁻¹ : ℝ) ^ L) = κ * (2 : ℝ) ^ L
    have := r.2
    rw [div_eq_iff (by positivity)]
    calc κ * r.1 = κ * r.1 * ((2⁻¹ : ℝ) ^ L * (2 : ℝ) ^ L) := by rw [h22, mul_one]
      _ = κ * (2 : ℝ) ^ L * (r.1 * (2⁻¹ : ℝ) ^ L) := by ring
  have hlogV : Real.log (b.1 / a.1) ≤ V := by
    rw [hba, Real.log_mul (by positivity) (by positivity), Real.log_pow, hVdef, ht]
    nlinarith
  obtain ⟨hint1, hbd1⟩ := hfull a b hab z G hGc hGm hGa (2 * u₀) V (by positivity) hV hlogV
  have hba2 : 2 * b.1 / a.1 + 1 = 2 * κ / (2⁻¹ : ℝ) ^ L + 1 := by
    change 2 * (κ * r.1) / (r.1 * (2⁻¹ : ℝ) ^ L) + 1 = _
    have := r.2
    congr 1
    rw [div_eq_div_iff (by positivity) (by positivity)]
    ring
  have hc1L := hc1 L
  simp only [hba2] at hbd1
  have hfirst : ∫ ω, Real.exp ((2 * u₀) * ⨆ x : Metric.closedBall z b.1, |G x ω - G z ω|) ∂P ≤
      Real.exp (max c1 (Cs * (2 * u₀) ^ 2) * t) :=
    hbd1.trans (hc1L.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (by linarith))))
  obtain ⟨hint2, hbd2⟩ := hsphb a r har z G hGc hGm hGa (2 * u₀) (by positivity)
  have hra : r.1 / a.1 = (2 : ℝ) ^ L := by
    change r.1 / (r.1 * (2⁻¹ : ℝ) ^ L) = _
    have := r.2
    rw [div_eq_iff (by positivity)]
    calc r.1 = r.1 * ((2⁻¹ : ℝ) ^ L * (2 : ℝ) ^ L) := by rw [h22, mul_one]
      _ = (2 : ℝ) ^ L * (r.1 * (2⁻¹ : ℝ) ^ L) := by ring
  have hsecond : ∫ ω, Real.exp ((2 * u₀) * (G z ω - HigherDimLQGMetric.sphereAvg (H ω) r.1 z)) ∂P ≤
      Real.exp (max c1 (Cs * (2 * u₀) ^ 2) * t) := by
    refine hbd2.trans (Real.exp_le_exp.mpr ?_)
    rw [hra, Real.log_pow]
    have h1 : 1 + (L : ℝ) * Real.log 2 ≤ t := by
      have : Real.log 2 < 1 := by
        have := Real.log_two_lt_d9; linarith
      rw [ht]; nlinarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
    have hCs0 : 0 ≤ Cs * (2 * u₀) ^ 2 := by positivity
    calc Cs * (2 * u₀) ^ 2 * (1 + (L : ℝ) * Real.log 2) ≤ Cs * (2 * u₀) ^ 2 * t :=
          mul_le_mul_of_nonneg_left h1 hCs0
      _ ≤ max c1 (Cs * (2 * u₀) ^ 2) * t :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
  set e1 : Ω → ℝ := fun ω =>
    Real.exp ((2 * u₀) * ⨆ x : Metric.closedBall z b.1, |G x ω - G z ω|)
  set e2 : Ω → ℝ := fun ω =>
    Real.exp ((2 * u₀) * (G z ω - HigherDimLQGMetric.sphereAvg (H ω) r.1 z))
  have hmeasS : AEMeasurable (fun ω => ⨆ x : Metric.closedBall z (κ * r.1), |G x ω - G z ω|) P := by
    have hm1 : AEMeasurable e1 P := hint1.aestronglyMeasurable.aemeasurable
    have hm2 := (Real.measurable_log.comp_aemeasurable hm1).div_const (2 * u₀)
    refine hm2.congr (Eventually.of_forall fun ω => ?_)
    simp only [Function.comp, e1, Real.log_exp]
    rw [mul_div_cancel_left₀ _ (by positivity : (2 * u₀) ≠ 0)]
  have hsum : Integrable (fun ω => (e1 ω + e2 ω) / 2) P := (hint1.add hint2).div_const 2
  refine ⟨hmeasS, ?_⟩
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (u₀ * ((⨆ x : Metric.closedBall z (κ * r.1),
          |G x ω - G z ω|) + (G z ω - HigherDimLQGMetric.sphereAvg (H ω) r.1 z)))) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal ((e1 ω + e2 ω) / 2) ∂P :=
        lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (exp_mul_add_le_half _ _ _)
    _ = ENNReal.ofReal (∫ ω, (e1 ω + e2 ω) / 2 ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal hsum
          (Eventually.of_forall fun ω => by positivity)).symm
    _ ≤ ENNReal.ofReal (Real.exp (max c1 (Cs * (2 * u₀) ^ 2) * t)) := by
        apply ENNReal.ofReal_le_ofReal
        rw [integral_div, integral_add hint1 hint2]
        linarith [hfirst, hsecond]

/-- (13.7) (`mesh_core_with_moments`, moment clause): the unconditional core
envelope `Z_L = coreEnvelope C d L cᴱ_(r2^-L) cᴱ_r ξ S`, with `S` the compact
supremum of `G_(r2^-L) - h_r(z)`, satisfies `E[Z_L^p] ≤ exp(C_p (L+1))` for every
real `p > 0`, uniformly in `z, r`. The profile enters only through (13.2) at
`η = 1`. -/
theorem core_envelope_moment {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d) (H : Ω → Distribution d)
    (hsph : CoarseSphereAverageIncrementInput P W K H)
    {κ : ℝ} (hκ : 1 ≤ κ) {ξ Q C C₀ : ℝ} (hξ : 0 < ξ) (hQ : 0 < Q) (hC : 0 < C) (hC₀ : 0 < C₀)
    (c : ℝ → ℝ) (hc : ∀ r, 0 < r → 0 < c r)
    (hprof : ∀ s r : ℝ, 0 < s → s ≤ r → c s / c r ≤ C₀ * (s / r) ^ (ξ * Q - 1))
    (p : ℝ) (hp : 0 < p) :
    ∃ Cp : ℝ, ∀ (L : ℕ) (r : Scale) (z : Space d) (G : Space d → Ω → ℝ),
      (∀ ω, Continuous fun x => G x ω) → (∀ x, Measurable (G x)) →
      (∀ x, G x =ᵐ[P] W (KernelBand.wnsPt K (r.1 * (2⁻¹ : ℝ) ^ L) x)) →
      ∫⁻ ω, ENNReal.ofReal ((coreEnvelope C d L (c (r.1 * (2⁻¹ : ℝ) ^ L)) (c r.1) ξ
          (⨆ x : Metric.closedBall z (κ * r.1),
            (G x ω - HigherDimLQGMetric.sphereAvg (H ω) r.1 z))) ^ p) ∂P ≤
        ENNReal.ofReal (Real.exp (Cp * ((L : ℝ) + 1))) := by
  obtain ⟨c₀, hc₀⟩ := core_sup_moment hW K H hsph hκ (u₀ := p * ξ) (by positivity)
  set k : ℝ := p * (|Real.log (C * C₀)| + ((d : ℝ) + 1) * Real.log 2) with hk
  refine ⟨k + c₀, fun L r z G hGc hGm hGa => ?_⟩
  set t : ℝ := (L : ℝ) + 1 with ht
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have ht1 : 1 ≤ t := by rw [ht]; linarith
  set s : ℝ := r.1 * (2⁻¹ : ℝ) ^ L with hs
  have hr := r.2
  have hspos : 0 < s := by positivity
  have hsr : s ≤ r.1 := by
    have : (2⁻¹ : ℝ) ^ L ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [hs]; nlinarith
  -- the deterministic prefactor
  set F : ℝ := C * (2 : ℝ) ^ (d * L) * (c s / c r.1) with hF
  have hcs := hc s hspos
  have hcr := hc r.1 hr
  have hFpos : 0 < F := by positivity
  have hratio : c s / c r.1 ≤ C₀ * (2 : ℝ) ^ L := by
    refine (hprof s r.1 hspos hsr).trans (mul_le_mul_of_nonneg_left ?_ hC₀.le)
    have hsr' : s / r.1 = (2⁻¹ : ℝ) ^ L := by rw [hs, div_eq_iff hr.ne']; ring
    rw [hsr']
    have hx : 0 < (2⁻¹ : ℝ) ^ L := by positivity
    have hx1 : (2⁻¹ : ℝ) ^ L ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    calc ((2⁻¹ : ℝ) ^ L) ^ (ξ * Q - 1) ≤ ((2⁻¹ : ℝ) ^ L) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hx hx1 (by nlinarith)
      _ = (2 : ℝ) ^ L := by rw [Real.rpow_neg_one, ← inv_pow, inv_inv]
  have hFle : F ≤ C * C₀ * (2 : ℝ) ^ ((d + 1) * L) := by
    rw [hF]
    calc C * (2 : ℝ) ^ (d * L) * (c s / c r.1) ≤ C * (2 : ℝ) ^ (d * L) * (C₀ * (2 : ℝ) ^ L) :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = C * C₀ * (2 : ℝ) ^ ((d + 1) * L) := by rw [add_mul, one_mul, pow_add]; ring
  have hFp : F ^ p ≤ Real.exp (k * t) := by
    have h1 : F ^ p ≤ (C * C₀ * (2 : ℝ) ^ ((d + 1) * L)) ^ p :=
      Real.rpow_le_rpow hFpos.le hFle hp.le
    refine h1.trans ?_
    have hpos : 0 < C * C₀ * (2 : ℝ) ^ ((d + 1) * L) := by positivity
    rw [Real.rpow_def_of_pos hpos, Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    apply Real.exp_le_exp.mpr
    have hab : Real.log (C * C₀) ≤ |Real.log (C * C₀)| := le_abs_self _
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have habs : 0 ≤ |Real.log (C * C₀)| := abs_nonneg _
    have hLt : (L : ℝ) ≤ t := by rw [ht]; linarith
    have e1 : p * Real.log (C * C₀) ≤ p * |Real.log (C * C₀)| * t := by
      have := mul_le_mul_of_nonneg_left hab hp.le
      have h2 : p * |Real.log (C * C₀)| ≤ p * |Real.log (C * C₀)| * t :=
        le_mul_of_one_le_right (by positivity) ht1
      linarith
    have e2 : p * (((d : ℝ) + 1) * L * Real.log 2) ≤ p * (((d : ℝ) + 1) * Real.log 2) * t := by
      have h0 : 0 ≤ p * (((d : ℝ) + 1) * Real.log 2) := by positivity
      have := mul_le_mul_of_nonneg_left hLt h0
      linarith
    calc (Real.log (C * C₀) + (((d + 1) * L : ℕ) : ℝ) * Real.log 2) * p
        = p * Real.log (C * C₀) + p * (((d : ℝ) + 1) * L * Real.log 2) := by push_cast; ring
      _ ≤ p * |Real.log (C * C₀)| * t + p * (((d : ℝ) + 1) * Real.log 2) * t := add_le_add e1 e2
      _ = k * t := by rw [hk]; ring
  -- pointwise factorization
  have hpt : ∀ ω, (coreEnvelope C d L (c s) (c r.1) ξ
      (⨆ x : Metric.closedBall z (κ * r.1),
        (G x ω - HigherDimLQGMetric.sphereAvg (H ω) r.1 z))) ^ p =
      F ^ p * Real.exp (p * ξ * ⨆ x : Metric.closedBall z (κ * r.1),
        (G x ω - HigherDimLQGMetric.sphereAvg (H ω) r.1 z)) := by
    intro ω
    rw [coreEnvelope, Real.mul_rpow hFpos.le (Real.exp_pos _).le, ← Real.exp_mul]
    congr 2
    ring
  have hmom := hc₀ L r z G hGc hGm hGa
  calc ∫⁻ ω, ENNReal.ofReal ((coreEnvelope C d L (c s) (c r.1) ξ
          (⨆ x : Metric.closedBall z (κ * r.1),
            (G x ω - HigherDimLQGMetric.sphereAvg (H ω) r.1 z))) ^ p) ∂P
      = ∫⁻ ω, ENNReal.ofReal (F ^ p) * ENNReal.ofReal (Real.exp (p * ξ *
          ⨆ x : Metric.closedBall z (κ * r.1),
            (G x ω - HigherDimLQGMetric.sphereAvg (H ω) r.1 z))) ∂P := by
        refine lintegral_congr fun ω => ?_
        rw [hpt, ENNReal.ofReal_mul (by positivity)]
    _ = ENNReal.ofReal (F ^ p) * ∫⁻ ω, ENNReal.ofReal (Real.exp (p * ξ *
          ⨆ x : Metric.closedBall z (κ * r.1),
            (G x ω - HigherDimLQGMetric.sphereAvg (H ω) r.1 z))) ∂P :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.exp (k * t)) * ENNReal.ofReal (Real.exp (c₀ * t)) :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal hFp) hmom
    _ = ENNReal.ofReal (Real.exp ((k + c₀) * t)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_mul]

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.exp_mul_add_le_half
#print axioms PositiveQMetric.S14.sup_sub_le_increment_add
#print axioms PositiveQMetric.S14.coarse_increment_bound_linear
#print axioms PositiveQMetric.S14.core_sup_moment
#print axioms PositiveQMetric.S14.core_envelope_moment
#print axioms PositiveQMetric.S14.core_increment_sum_moment
