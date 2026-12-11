import LBMHigherDim.GMC.Moments.BallBound

/-!
# Uniform ball bounds in probability (blueprint L1, Lemma L1.20; GMC-6 uniformly in the regularization)

`prob_exists_ball_gt_le`: if a random measure `ν` satisfies `E ν(B(z,ρ))^q ≤ K ρ^{ξ}` for `‖z‖ ≤ R + 1`, `ρ ∈ (0,1]`, and
`η = ξ − qa − d > 0`, `a ≥ 0`, then for every `Cb > 0`
`P(∃ x ∈ B̄(0,R), r ∈ (0,1] : ν(B(x,r)) > Cb r^a) ≤ K' Cb^{−q}` with `K'` depending only on `d, R, K, q, a, η`.
Applied with the moment bound of Prop L1.18 (uniform in `ε`), this is Lemma L1.20 for every regularization level at once.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}

/-- **The probability bound behind Lemma L1.20** (radii `r ∈ (0, 1/2]`). -/
theorem prob_exists_ball_gt_le {R : ℕ} {q a ξ K : ℝ} (hq : 0 < q) (ha : 0 ≤ a) (hK : 0 ≤ K)
    (hη : 0 < ξ - q * a - d) :
    ∃ K' : ℝ, 0 ≤ K' ∧ ∀ ν : Ω → Measure (EuclideanSpace ℝ (Fin d)),
      (∀ z : EuclideanSpace ℝ (Fin d), ‖z‖ ≤ (R : ℝ) + 1 → ∀ ρ, 0 < ρ → ρ ≤ 1 →
        AEMeasurable (fun ω => ν ω (ball z ρ)) P ∧ ∫⁻ ω, ν ω (ball z ρ) ^ q ∂P ≤ ENNReal.ofReal (K * ρ ^ ξ)) →
      ∀ Cb : ℝ, 0 < Cb →
        P {ω | ∃ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ R ∧ ∃ r, 0 < r ∧ r ≤ 1 / 2 ∧
          ENNReal.ofReal (Cb * r ^ a) < ν ω (ball x r)} ≤ ENNReal.ofReal (K' * Cb ^ (-q)) := by
  set τ : ℕ → ℝ := fun m => (1 / 2 : ℝ) ^ (m + 2)
  set ρ : ℕ → ℝ := fun m => (1 / 2 : ℝ) ^ m
  have hτ0 : ∀ m, 0 < τ m := fun m => by positivity
  have hτ1 : ∀ m, τ m ≤ 1 := fun m => pow_le_one₀ (by norm_num) (by norm_num)
  have hρ0 : ∀ m, 0 < ρ m := fun m => by positivity
  have hρ1 : ∀ m, ρ m ≤ 1 := fun m => pow_le_one₀ (by norm_num) (by norm_num)
  have hgrid := fun m => GMCTilings.exists_grid d (hτ0 m) (hτ1 m) (Nat.cast_nonneg R)
  choose S hScard hSnorm hScover using hgrid
  set η := ξ - q * a - d
  have hcG : 0 ≤ GMCTilings.cGrid d R := by unfold GMCTilings.cGrid; positivity
  set B := GMCTilings.cGrid d R * 4 ^ d * K * (4 : ℝ) ^ (a * q)
  have hη' : (1 / 2 : ℝ) ^ η < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hη
  have hG : Summable fun m : ℕ => ((1 / 2 : ℝ) ^ η) ^ m := summable_geometric_of_lt_one (by positivity) hη'
  set G := ∑' m : ℕ, ((1 / 2 : ℝ) ^ η) ^ m
  have hG0 : 0 ≤ G := tsum_nonneg fun m => by positivity
  refine ⟨B * G, mul_nonneg (by positivity) hG0, fun ν hν Cb hCb => ?_⟩
  set A : ℕ → Set Ω := fun m => ⋃ l ∈ S m,
    {ω | ENNReal.ofReal (Cb * (4 : ℝ)⁻¹ ^ a * ρ m ^ a) < ν ω (ball l (ρ m))}
  have hsub : {ω | ∃ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ R ∧ ∃ r, 0 < r ∧ r ≤ 1 / 2 ∧
      ENNReal.ofReal (Cb * r ^ a) < ν ω (ball x r)} ⊆ ⋃ m, A m := by
    rintro ω ⟨x, hx, r, hr, hr1, hlt⟩
    obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one hr (by linarith) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num)
    have hn : 1 ≤ n := by
      by_contra h; push Not at h
      have : n = 0 := by omega
      subst this; norm_num at hn1; linarith
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨l, hl, hxl⟩ := hScover m x hx
    refine mem_iUnion.2 ⟨m, mem_iUnion₂.2 ⟨l, hl, ?_⟩⟩
    have hsubb : ball x r ⊆ ball l (ρ m) := by
      intro y hy
      rw [mem_ball] at hy ⊢
      have h1 : dist x l ≤ τ m := by rw [dist_eq_norm]; exact hxl
      have h2 : r + τ m < ρ m := by
        have : ρ m = 4 * τ m := by simp only [ρ, τ, pow_succ]; ring
        have h3 : r ≤ 2 * τ m := by simp only [τ, pow_succ] at hn2 ⊢; linarith
        rw [this]; linarith [hτ0 m]
      calc dist y l ≤ dist y x + dist x l := dist_triangle _ _ _
        _ < ρ m := by linarith
    have hρr : ρ m ≤ 4 * r := by
      have : ρ m = 4 * (1 / 2 : ℝ) ^ (m + 1 + 1) := by simp only [ρ, pow_succ]; ring
      rw [this]; linarith
    have hpow : Cb * (4 : ℝ)⁻¹ ^ a * ρ m ^ a ≤ Cb * r ^ a := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hCb.le
      rw [← Real.mul_rpow (by norm_num) (hρ0 m).le]
      exact Real.rpow_le_rpow (by positivity) (by linarith) ha
    exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hpow) (lt_of_lt_of_le hlt (measure_mono hsubb))
  have hA : ∀ m, P (A m) ≤ ENNReal.ofReal (B * Cb ^ (-q) * ((1 / 2 : ℝ) ^ η) ^ m) := by
    intro m
    refine (measure_biUnion_finset_le (S m) _).trans ?_
    set cm := Cb * (4 : ℝ)⁻¹ ^ a * ρ m ^ a
    have hcm : 0 < cm := by positivity
    have hl : ∀ l ∈ S m, P {ω | ENNReal.ofReal cm < ν ω (ball l (ρ m))} ≤
        ENNReal.ofReal (K * ρ m ^ ξ / cm ^ q) := by
      intro l hl
      have hlR : ‖l‖ ≤ (R : ℝ) + 1 := (hSnorm m l hl).trans (by linarith [hτ1 m])
      obtain ⟨hm, hmom⟩ := hν l hlR (ρ m) (hρ0 m) (hρ1 m)
      have hε0 : ENNReal.ofReal cm ^ q ≠ 0 := by
        rw [ENNReal.ofReal_rpow_of_nonneg hcm.le hq.le]; simp; positivity
      have hεtop : ENNReal.ofReal cm ^ q ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top
      calc P {ω | ENNReal.ofReal cm < ν ω (ball l (ρ m))}
          ≤ P {ω | ENNReal.ofReal cm ^ q ≤ ν ω (ball l (ρ m)) ^ q} :=
            measure_mono fun ω h => ENNReal.rpow_le_rpow (le_of_lt h) hq.le
        _ ≤ (∫⁻ ω, ν ω (ball l (ρ m)) ^ q ∂P) / ENNReal.ofReal cm ^ q :=
            meas_ge_le_lintegral_div (hm.pow_const q) hε0 hεtop
        _ ≤ ENNReal.ofReal (K * ρ m ^ ξ) / ENNReal.ofReal cm ^ q := by gcongr
        _ = ENNReal.ofReal (K * ρ m ^ ξ / cm ^ q) := by
            rw [ENNReal.ofReal_rpow_of_nonneg hcm.le hq.le, ← ENNReal.ofReal_div_of_pos (by positivity)]
    calc ∑ l ∈ S m, P {ω | ENNReal.ofReal cm < ν ω (ball l (ρ m))}
        ≤ ∑ _l ∈ S m, ENNReal.ofReal (K * ρ m ^ ξ / cm ^ q) := Finset.sum_le_sum hl
      _ = ENNReal.ofReal ((S m).card * (K * ρ m ^ ξ / cm ^ q)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (GMCTilings.cGrid d R * (τ m)⁻¹ ^ d * (K * ρ m ^ ξ / cm ^ q)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hScard m) (by positivity))
      _ = ENNReal.ofReal (B * Cb ^ (-q) * ((1 / 2 : ℝ) ^ η) ^ m) := by
          congr 1
          have e1 : (τ m)⁻¹ ^ d = 4 ^ d * ((1 / 2 : ℝ) ^ m) ^ (-(d : ℝ)) := by
            rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
            have hτ' : (τ m)⁻¹ = 4 * ((1 / 2 : ℝ) ^ m)⁻¹ := by
              simp only [τ, pow_succ, mul_inv]; norm_num; ring
            rw [hτ', mul_pow, inv_pow]
          have e2 : ((1 / 2 : ℝ) ^ η) ^ m = ((1 / 2 : ℝ) ^ m) ^ η := by
            rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
              ← Real.rpow_mul (by norm_num), mul_comm]
          have e3 : cm ^ q = Cb ^ q * (4 : ℝ) ^ (-(a * q)) * ((1 / 2 : ℝ) ^ m) ^ (a * q) := by
            simp only [cm, ρ]
            rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity), Real.inv_rpow (by norm_num),
              Real.rpow_neg (by norm_num)]
          rw [e1, e2, e3]
          simp only [B, η, ρ]
          have hpos : (0 : ℝ) < (1 / 2) ^ m := by positivity
          rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity) (a * q)]
          rw [show ξ - q * a - d = -(d : ℝ) + ξ - a * q by ring, Real.rpow_sub hpos, Real.rpow_add hpos]
          field_simp
          rw [Real.rpow_neg hpos.le, Real.rpow_neg hCb.le]
          field_simp
  have hsum : ∑' m, ENNReal.ofReal (B * Cb ^ (-q) * ((1 / 2 : ℝ) ^ η) ^ m) =
      ENNReal.ofReal (B * G * Cb ^ (-q)) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) (hG.mul_left _), tsum_mul_left]
    congr 1; ring
  calc P {ω | ∃ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ R ∧ ∃ r, 0 < r ∧ r ≤ 1 / 2 ∧
        ENNReal.ofReal (Cb * r ^ a) < ν ω (ball x r)} ≤ P (⋃ m, A m) := measure_mono hsub
    _ ≤ ∑' m, P (A m) := measure_iUnion_le _
    _ ≤ ∑' m, ENNReal.ofReal (B * Cb ^ (-q) * ((1 / 2 : ℝ) ^ η) ^ m) := ENNReal.tsum_le_tsum hA
    _ = ENNReal.ofReal (B * G * Cb ^ (-q)) := hsum

variable {X : ℝ → Ω → EuclideanSpace ℝ (Fin d) → ℝ}
  {C : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}

/-- The regularized measure `μ_ε(dx) = ε^{β/2} e^{X_ε(x)} dx` (blueprint L1, Lemma L1.20: `ε^{γ²/2} e^{γ h_ε} dx`). -/
noncomputable def regMeasure (X : ℝ → Ω → EuclideanSpace ℝ (Fin d) → ℝ) (β ε : ℝ) (ω : Ω) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity fun x => ENNReal.ofReal (ε ^ (β / 2) * Real.exp (X ε ω x))

/-- The moment bound of Prop L1.18 for the regularized measures, uniformly in `ε ∈ (0,1]`. -/
theorem IsLogCorrFamily.exists_lintegral_regMeasure_ball_rpow_le (hX : IsLogCorrFamily P X C β) {q : ℝ}
    (hq : 1 ≤ q) (hqβ : β * q < 2 * d) (R : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ε, 0 < ε → ε ≤ 1 → ∀ z : EuclideanSpace ℝ (Fin d), ‖z‖ ≤ R → ∀ r, 0 < r → r ≤ 1 →
      AEMeasurable (fun ω => regMeasure X β ε ω (ball z r)) P ∧
        ∫⁻ ω, regMeasure X β ε ω (ball z r) ^ q ∂P ≤ ENNReal.ofReal (K * r ^ xiExp d β q) := by
  obtain ⟨K₁, hK₁, hball⟩ := hX.exists_lintegral_chaosMass_ball_rpow_le hq hqβ R
  obtain ⟨c, hc, hw⟩ := hX.rpow_mul_exp_le (R + 1)
  have hq0 : 0 ≤ q := by linarith
  refine ⟨Real.exp (q * c / 2) * K₁, by positivity, fun ε hε hε1 z hz r hr hr1 => ⟨?_, ?_⟩⟩
  · have hm : Measurable fun p : Ω × EuclideanSpace ℝ (Fin d) =>
        (ball z r).indicator (fun x => ENNReal.ofReal (ε ^ (β / 2) * Real.exp (X ε p.1 x))) p.2 := by
      refine Measurable.indicator ?_ (measurableSet_ball.preimage measurable_snd)
      exact ENNReal.measurable_ofReal.comp (measurable_const.mul
        (Real.measurable_exp.comp (hX.field ε hε hε1).measurable))
    have : (fun ω => regMeasure X β ε ω (ball z r)) = fun ω => ∫⁻ x,
        (ball z r).indicator (fun x => ENNReal.ofReal (ε ^ (β / 2) * Real.exp (X ε ω x))) x := by
      funext ω; rw [regMeasure, withDensity_apply _ measurableSet_ball, lintegral_indicator measurableSet_ball]
    rw [this]; exact hm.lintegral_prod_right'.aemeasurable
  · have hle : ∀ ω, regMeasure X β ε ω (ball z r) ≤ ENNReal.ofReal (Real.exp (c / 2)) *
        chaosMass (volume.restrict (ball z r)) (C ε) (X ε ω) := fun ω => by
      rw [regMeasure, withDensity_apply _ measurableSet_ball]
      unfold chaosMass chaosMassAt
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' measurableSet_ball fun x hx => ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal (hw ε hε hε1 ω x ?_)
      have := mem_ball.1 hx; rw [dist_eq_norm] at this; linarith [norm_sub_norm_le x z]
    calc ∫⁻ ω, regMeasure X β ε ω (ball z r) ^ q ∂P
        ≤ ∫⁻ ω, (ENNReal.ofReal (Real.exp (c / 2)) * chaosMass (volume.restrict (ball z r)) (C ε) (X ε ω)) ^ q ∂P :=
          lintegral_mono fun ω => ENNReal.rpow_le_rpow (hle ω) hq0
      _ = ENNReal.ofReal (Real.exp (c / 2)) ^ q *
            ∫⁻ ω, chaosMass (volume.restrict (ball z r)) (C ε) (X ε ω) ^ q ∂P := by
          simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq0]
          exact lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq0 ENNReal.ofReal_ne_top)
      _ ≤ ENNReal.ofReal (Real.exp (c / 2)) ^ q * ENNReal.ofReal (K₁ * r ^ xiExp d β q) :=
          mul_le_mul_of_nonneg_left (hball z hz r hr hr1 ε hε hε1) zero_le
      _ = ENNReal.ofReal (Real.exp (q * c / 2) * K₁ * r ^ xiExp d β q) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hq0, ← Real.exp_mul,
            ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
          ring_nf

/-- **Lemma L1.20** (GMC-6 uniformly in the regularization): for `a < a_β` and `R`, there are `q > 0` and `K'` with
`P(∃ x ∈ B̄(0,R), r ∈ (0,1/2] : μ_ε(B(x,r)) > 𝖢 r^a) ≤ K' 𝖢^{−q}` for every `ε ∈ (0,1]` and every `𝖢 > 0`, and the same
for the GMC limit `μ`. -/
theorem IsGMCLimitOf.uniformBallBound {μ : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsGMCLimitOf P X β μ) (hX : IsLogCorrFamily P X C β) (hlf : ∀ ω, IsLocallyFiniteMeasure (μ ω))
    (hβ : 0 < β) (hβd : β < 2 * d) {a : ℝ} (ha : a < d + β / 2 - Real.sqrt (2 * d * β)) (R : ℕ) :
    ∃ q K' : ℝ, 0 < q ∧ 0 ≤ K' ∧ ∀ Cb : ℝ, 0 < Cb →
      (∀ ε, 0 < ε → ε ≤ 1 → P {ω | ∃ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ R ∧ ∃ r, 0 < r ∧ r ≤ 1 / 2 ∧
          ENNReal.ofReal (Cb * r ^ a) < regMeasure X β ε ω (ball x r)} ≤ ENNReal.ofReal (K' * Cb ^ (-q))) ∧
      P {ω | ∃ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ R ∧ ∃ r, 0 < r ∧ r ≤ 1 / 2 ∧
          ENNReal.ofReal (Cb * r ^ a) < μ ω (ball x r)} ≤ ENNReal.ofReal (K' * Cb ^ (-q)) := by
  have hd : 0 < d := by
    by_contra h; push Not at h; have : d = 0 := by omega
    subst this; simp at hβd; linarith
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
  set aplus := max a 0
  have haplus : aplus < aβ := max_lt ha haβ
  have hη : 0 < xiExp d β q - q * aplus - d := by
    have : xiExp d β q - q * aplus - d = q * (aβ - aplus) := by
      rw [sub_right_comm, xiExp_qstar hβ hd]; ring
    rw [this]; exact mul_pos (by linarith) (by linarith)
  obtain ⟨K₁, hK₁, hreg⟩ := hX.exists_lintegral_regMeasure_ball_rpow_le hq1 hqβ ((R : ℝ) + 1)
  obtain ⟨K₂, hK₂, hlim⟩ := hμ.exists_lintegral_ball_rpow_le hX hlf hq1 hqβ ((R : ℝ) + 1)
  obtain ⟨K', hK', hprob⟩ := prob_exists_ball_gt_le (P := P) (R := R) (by linarith : 0 < q) (le_max_right a 0)
    (add_nonneg hK₁ hK₂) hη
  have hmono : ∀ (ν : Ω → Measure (EuclideanSpace ℝ (Fin d))) (Cb : ℝ), 0 < Cb →
      {ω | ∃ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ R ∧ ∃ r, 0 < r ∧ r ≤ 1 / 2 ∧
        ENNReal.ofReal (Cb * r ^ a) < ν ω (ball x r)} ⊆
      {ω | ∃ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ R ∧ ∃ r, 0 < r ∧ r ≤ 1 / 2 ∧
        ENNReal.ofReal (Cb * r ^ aplus) < ν ω (ball x r)} := by
    rintro ν Cb hCb ω ⟨x, hx, r, hr, hr1, hlt⟩
    refine ⟨x, hx, r, hr, hr1, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hlt⟩
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr (by linarith) (le_max_left _ _)) hCb.le
  have hK12 : ∀ ρ : ℝ, 0 < ρ → K₁ * ρ ^ xiExp d β q ≤ (K₁ + K₂) * ρ ^ xiExp d β q := fun ρ hρ =>
    mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hρ.le _)
  have hK21 : ∀ ρ : ℝ, 0 < ρ → K₂ * ρ ^ xiExp d β q ≤ (K₁ + K₂) * ρ ^ xiExp d β q := fun ρ hρ =>
    mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hρ.le _)
  refine ⟨q, K', by linarith, hK', fun Cb hCb => ⟨fun ε hε hε1 => ?_, ?_⟩⟩
  · refine (measure_mono (hmono _ Cb hCb)).trans (hprob _ (fun z hz ρ hρ hρ1 => ?_) Cb hCb)
    obtain ⟨h1, h2⟩ := hreg ε hε hε1 z hz ρ hρ hρ1
    exact ⟨h1, h2.trans (ENNReal.ofReal_le_ofReal (hK12 ρ hρ))⟩
  · refine (measure_mono (hmono _ Cb hCb)).trans (hprob _ (fun z hz ρ hρ hρ1 => ?_) Cb hCb)
    obtain ⟨h1, h2⟩ := hlim z hz ρ hρ hρ1
    exact ⟨h1, h2.trans (ENNReal.ofReal_le_ofReal (hK21 ρ hρ))⟩

end LBMHigherDim
