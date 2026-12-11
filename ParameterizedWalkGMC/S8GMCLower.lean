import LBMHigherDim.GMC.Moments.LowerBound
import GMCTilings.Voronoi.SepCover

/-!
# Uniform lower ball bounds for the γ-GMC (packet PW2-G, Proposition 8.10)

The proof of Proposition 8.10 of the revised paper uses "two-sided ball-mass bounds on a neighborhood of `V̄`" ([BRG25]
Remark 1.2). The upper bound is LBMHigherDim's `lbm_a1`; this file proves the lower bound, uniformly in the centre:

* `ae_canonGMC_ball_grid_ge`: for finite sets of bounded centres `F n` with `#F n ≤ A 2^{dn}`, almost surely, for all large
  `n` and all `c ∈ F n`, `Ψ_α(h)(B(c, 2^{−n})) ≥ (2^{−n})^{d + α²/2 + ε}`, when `ε² ≥ 8α²(d + 1)`. This is LBMHigherDim's
  `ae_canonGMC_ball_dyadic_ge` (one centre per scale) with a union bound over the grid: the scaling relation of the GMC
  (`ae_canonGMC_image_sim`), the law invariance of the rescaled field (`lintegral_canonGMC_simNorm`), the negative moments
  `E Ψ_α(h)(B(0,1))^{−p} < ∞` (`negMomentGMC`), the Gaussian tail of the sphere average (`measure_le_exp_sphereAvg_le`) and
  Borel–Cantelli; the per-centre failure probability is `O(2^{−n ε²/(8α²)})`, summable against `2^{dn}` centres.
* `ae_canonGMC_ball_ge_uniform`: almost surely, for every `R`, there is `c > 0` with
  `Ψ_α(h)(B(z, r)) ≥ c r^{ℓ}` for all `z ∈ B̄(0, R)` and `r ∈ (0, 1]`, `ℓ = lowerExponent d α = d + α²/2 + 3α(d + 1)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace ParameterizedWalkGMC

open BouRabeeGwynne HigherDimLQGMetric LBMHigherDim
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- `2^d · 2^{−e} < 1` for `e > d`, in the form used for the union bound. -/
theorem two_pow_mul_half_rpow_lt_one {e : ℝ} (he : (d : ℝ) < e) : (2 : ℝ) ^ d * (1 / 2 : ℝ) ^ e < 1 := by
  have h1 : (1 / 2 : ℝ) ^ e = (2 : ℝ) ^ (-e) := by
    rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]
  rw [h1, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)

section Grid

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}

/-- **The dyadic lower bound uniformly over a grid of centres**: almost surely, for all large `n` and all `c ∈ F n`,
`Ψ_α(h)(B(c, 2^{−n})) ≥ (2^{−n})^{d + α²/2 + ε}`, for finite sets `F n` of centres of norm `≤ B` with `#F n ≤ A 2^{dn}` and
`ε² ≥ 8α²(d + 1)`. -/
theorem ae_canonGMC_ball_grid_ge (hd : 2 ≤ d) {α : ℝ} (hα : 0 < α) (hα' : α < Real.sqrt (2 * d))
    (hh : IsNormalizedLGF h P) (F : ℕ → Finset (Rd d)) {B : ℝ} (hB : ∀ n, ∀ c ∈ F n, ‖c‖ ≤ B) {A : ℝ}
    (hA : ∀ n, ((F n).card : ℝ) ≤ A * ((2 : ℝ) ^ d) ^ n) {ε : ℝ} (hε : 0 < ε)
    (hεd : 8 * α ^ 2 * ((d : ℝ) + 1) ≤ ε ^ 2) :
    ∀ᵐ ω ∂P, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ c ∈ F n,
      ENNReal.ofReal (((1 / 2 : ℝ) ^ n) ^ ((d : ℝ) + α ^ 2 / 2 + ε)) ≤ canonGMC α (h ω) (ball c ((1 / 2 : ℝ) ^ n)) := by
  have hα2 : α ^ 2 < 2 * d := by
    have h3 : α ^ 2 < Real.sqrt (2 * (d : ℝ)) ^ 2 := by gcongr
    rwa [Real.sq_sqrt (by positivity)] at h3
  have hL1 : (d : ℝ) ≤ α ^ 2 → CanonL1PhaseInput.{0} d α := fun _ => canonL1PhaseInput hd hα hα2
  have hin : CanonIsGMCOfInput.{0} d α := canonIsGMCOfInput_of_subcritical hd hL1
  set a : ℝ := (d : ℝ) + α ^ 2 / 2 with ha
  set t : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n with ht
  have ht0 : ∀ n, 0 < t n := fun n => by positivity
  have ht1 : ∀ n, t n ≤ 1 := fun n => pow_le_one₀ (by norm_num) (by norm_num)
  set U := LinearIsometryEquiv.refl ℝ (Rd d)
  set Z : ℕ → Rd d → Ω → ℝ≥0∞ := fun n c ω => canonGMC α (simNorm (t n) U c (h ω)) (ball 0 1) with hZdef
  have hscale : ∀ᵐ ω ∂P, ∀ n, ∀ c : F n, canonGMC α (h ω) (ball (c : Rd d) (t n)) =
      ENNReal.ofReal (t n ^ a * Real.exp (α * sphereAvg (h ω) (t n) (c : Rd d))) * Z n c ω := by
    rw [ae_all_iff]; intro n
    rw [ae_all_iff]; intro c
    filter_upwards [ae_canonGMC_image_sim hin hd hh (ht0 n) U (c : Rd d)] with ω hω
    have := hω (ball 0 1) measurableSet_ball
    rwa [image_dilation_ball_one (c : Rd d) (ht0 n)] at this
  set p : ℝ := ε / (2 * α ^ 2) with hpdef
  have hp : 0 < p := by positivity
  have hK : ∫⁻ ω, canonGMC α (h ω) (ball 0 1) ^ (-p) ∂P < ⊤ :=
    negMomentGMC hd hα.ne' hL1 P h hh p hp 0 1 one_pos
  set K := ∫⁻ ω, canonGMC α (h ω) (ball 0 1) ^ (-p) ∂P with hKdef
  have hZ : ∀ n c, ∫⁻ ω, Z n c ω ^ (-p) ∂P = K := fun n c => by
    simp only [hZdef]
    exact lintegral_canonGMC_simNorm hd hh α (ht0 n) U c (F := fun ν => ν (ball 0 1) ^ (-p))
      ((Measure.measurable_coe measurableSet_ball).pow_const _)
  have hZm : ∀ n c, AEMeasurable (fun ω => Z n c ω ^ (-p)) P := fun n c =>
    (((Measure.measurable_coe measurableSet_ball).comp ((measurable_canonGMC' α).comp
      ((measurable_simNorm _ U c).comp hh.1.measurable))).pow_const _).aemeasurable
  set T : ℕ → ℝ := fun n => t n ^ (-(ε / 2)) with hTdef
  have hT0 : ∀ n, 0 < T n := fun n => Real.rpow_pos_of_pos (ht0 n) _
  set V : ℝ := 2 ^ d + 2 * (2 ^ d + Real.log (|B| + 2)) + |sphEnergy d| with hVdef
  set e : ℝ := p * (ε / 2) - (p * α) ^ 2 / 2 with hedef
  have he' : e = ε ^ 2 / (8 * α ^ 2) := by simp only [hedef, hpdef]; field_simp; ring
  have hed : (d : ℝ) < e := by
    rw [he', lt_div_iff₀ (by positivity)]
    nlinarith
  have hpe : (d : ℝ) < p * (ε / 2) := by
    have : p * (ε / 2) = 2 * e := by rw [he', hpdef]; field_simp; ring
    rw [this]
    have := hed
    have hd0 : (0 : ℝ) ≤ d := by positivity
    linarith
  set Bad1 : ℕ → Rd d → Set Ω := fun n c =>
    {ω | Z n c ω ≤ ENNReal.ofReal (T n)⁻¹} ∪ {ω | T n ≤ Real.exp (-α * sphereAvg (h ω) (t n) c)} with hBaddef
  have hTinv : ∀ n, (T n)⁻¹ = t n ^ (ε / 2) := fun n => by
    rw [hTdef]; simp only; rw [Real.rpow_neg (ht0 n).le, inv_inv]
  have hBad1 : ∀ n, ∀ c ∈ F n, P (Bad1 n c) ≤ K * ENNReal.ofReal (((1 / 2 : ℝ) ^ (p * (ε / 2))) ^ n) +
      ENNReal.ofReal (Real.exp (V * ((p * α) ^ 2 / 2)) * ((1 / 2 : ℝ) ^ e) ^ n) := by
    intro n c hc
    refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
    · have hsub : {ω | Z n c ω ≤ ENNReal.ofReal (T n)⁻¹} ⊆ {ω | ENNReal.ofReal (T n ^ p) ≤ Z n c ω ^ (-p)} := by
        intro ω hω
        simp only [mem_ofPred_eq] at hω ⊢
        have h1 := ennreal_rpow_neg_anti hω hp.le
        have h2 : ENNReal.ofReal (T n)⁻¹ ^ (-p) = ENNReal.ofReal (T n ^ p) := by
          rw [ENNReal.ofReal_rpow_of_pos (inv_pos.2 (hT0 n)), Real.rpow_neg (inv_pos.2 (hT0 n)).le,
            Real.inv_rpow (hT0 n).le, inv_inv]
        rwa [h2] at h1
      have hTp : 0 < T n ^ p := Real.rpow_pos_of_pos (hT0 n) p
      refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div (hZm n c) (by simpa using hTp)
        ENNReal.ofReal_ne_top).trans (le_of_eq ?_))
      rw [hZ n c, div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos hTp]
      congr 2
      rw [← Real.inv_rpow (hT0 n).le, hTinv n, ← Real.rpow_mul (ht0 n).le, ht]
      simp only
      rw [pow_rpow_comm]; congr 2; ring
    · refine (measure_le_exp_sphereAvg_le hd hh (ht0 n) (ht1 n) c (-α) (hT0 n) hp).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have hVn : 2 ^ d + 2 * (2 ^ d + Real.log (‖c‖ + 2)) + |sphEnergy d| ≤ V := by
        have hcB : ‖c‖ ≤ |B| := (hB n c hc).trans (le_abs_self B)
        have := Real.log_le_log (by positivity) (by linarith : ‖c‖ + 2 ≤ |B| + 2)
        simp only [hVdef]; linarith
      have e1 : Real.exp ((-Real.log (t n) + (2 ^ d + 2 * (2 ^ d + Real.log (‖c‖ + 2)) + |sphEnergy d|)) *
          (p * -α) ^ 2 / 2) = Real.exp ((-Real.log (t n) + (2 ^ d + 2 * (2 ^ d + Real.log (‖c‖ + 2)) +
            |sphEnergy d|)) * ((p * α) ^ 2 / 2)) := by congr 1; ring
      rw [e1, hTdef]
      simp only
      rw [exp_div_rpow_eq (ht0 n), ht]
      simp only
      rw [pow_rpow_comm]
      have hs : 0 ≤ (p * α) ^ 2 / 2 := by positivity
      gcongr
  -- the union over the grid
  set θ₁ : ℝ := (2 : ℝ) ^ d * (1 / 2 : ℝ) ^ (p * (ε / 2)) with hθ₁
  set θ₂ : ℝ := (2 : ℝ) ^ d * (1 / 2 : ℝ) ^ e with hθ₂
  set E : ℝ := Real.exp (V * ((p * α) ^ 2 / 2)) with hE
  have hθ₁1 : θ₁ < 1 := two_pow_mul_half_rpow_lt_one hpe
  have hθ₂1 : θ₂ < 1 := two_pow_mul_half_rpow_lt_one hed
  have hθ₁0 : 0 ≤ θ₁ := by positivity
  have hθ₂0 : 0 ≤ θ₂ := by positivity
  have hA0 : ∀ n, 0 ≤ A * ((2 : ℝ) ^ d) ^ n := fun n => (Nat.cast_nonneg _).trans (hA n)
  set Bad : ℕ → Set Ω := fun n => ⋃ c ∈ F n, Bad1 n c with hBad
  have hBadn : ∀ n, P (Bad n) ≤ ENNReal.ofReal (|A|) * K * ENNReal.ofReal (θ₁ ^ n) +
      ENNReal.ofReal (|A| * E * θ₂ ^ n) := by
    intro n
    refine (measure_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum fun c hc => hBad1 n c hc).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((F n).card : ℝ≥0∞) ≤ ENNReal.ofReal (|A| * ((2 : ℝ) ^ d) ^ n) := by
      rw [← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal ((hA n).trans ?_)
      gcongr
      exact le_abs_self A
    have hθ₁n : ((2 : ℝ) ^ d) ^ n * ((1 / 2 : ℝ) ^ (p * (ε / 2))) ^ n = θ₁ ^ n := by rw [hθ₁, mul_pow]
    have hθ₂n : ((2 : ℝ) ^ d) ^ n * ((1 / 2 : ℝ) ^ e) ^ n = θ₂ ^ n := by rw [hθ₂, mul_pow]
    calc ((F n).card : ℝ≥0∞) * (K * ENNReal.ofReal (((1 / 2 : ℝ) ^ (p * (ε / 2))) ^ n) +
          ENNReal.ofReal (E * ((1 / 2 : ℝ) ^ e) ^ n))
        ≤ ENNReal.ofReal (|A| * ((2 : ℝ) ^ d) ^ n) * (K * ENNReal.ofReal (((1 / 2 : ℝ) ^ (p * (ε / 2))) ^ n) +
          ENNReal.ofReal (E * ((1 / 2 : ℝ) ^ e) ^ n)) := by gcongr
      _ = ENNReal.ofReal (|A|) * K * ENNReal.ofReal (θ₁ ^ n) + ENNReal.ofReal (|A| * E * θ₂ ^ n) := by
        rw [mul_add, ← hθ₁n, ← hθ₂n, ENNReal.ofReal_mul (abs_nonneg A)]
        have h1 : ENNReal.ofReal (((2 : ℝ) ^ d) ^ n * ((1 / 2 : ℝ) ^ (p * (ε / 2))) ^ n) =
            ENNReal.ofReal (((2 : ℝ) ^ d) ^ n) * ENNReal.ofReal (((1 / 2 : ℝ) ^ (p * (ε / 2))) ^ n) :=
          ENNReal.ofReal_mul (by positivity)
        have h2 : ENNReal.ofReal (|A| * E * (((2 : ℝ) ^ d) ^ n * ((1 / 2 : ℝ) ^ e) ^ n)) =
            ENNReal.ofReal (|A|) * ENNReal.ofReal (((2 : ℝ) ^ d) ^ n) * ENNReal.ofReal (E * ((1 / 2 : ℝ) ^ e) ^ n) := by
          rw [← ENNReal.ofReal_mul (abs_nonneg A), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
        rw [h1, h2]
        ring
  have hsum : ∑' n, P (Bad n) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hBadn)
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
      (summable_geometric_of_lt_one hθ₁0 hθ₁1),
      ← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
      ((summable_geometric_of_lt_one hθ₂0 hθ₂1).mul_left _)]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK.ne)
      ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
  filter_upwards [ae_eventually_notMem hsum, hscale] with ω hω hsc
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hω
  refine ⟨n₀, fun n hn c hc => ?_⟩
  have hnot : ω ∉ Bad1 n c := fun hmem => hn₀ n hn (mem_biUnion hc hmem)
  simp only [hBaddef, mem_union, mem_ofPred_eq, not_or, not_le] at hnot
  obtain ⟨hZn, hEn⟩ := hnot
  have hsc' := hsc n ⟨c, hc⟩
  simp only at hsc'
  rw [hsc']
  have hexp : (T n)⁻¹ < Real.exp (α * sphereAvg (h ω) (t n) c) := by
    have e2 : Real.exp (α * sphereAvg (h ω) (t n) c) = (Real.exp (-α * sphereAvg (h ω) (t n) c))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [e2]
    exact inv_strictAnti₀ (Real.exp_pos _) hEn
  have hTi0 : 0 < (T n)⁻¹ := inv_pos.2 (hT0 n)
  have hta : 0 < t n ^ a := Real.rpow_pos_of_pos (ht0 n) a
  calc ENNReal.ofReal (((1 / 2 : ℝ) ^ n) ^ ((d : ℝ) + α ^ 2 / 2 + ε))
      = ENNReal.ofReal (t n ^ a * (T n)⁻¹) * ENNReal.ofReal (T n)⁻¹ := by
        rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, hTinv n, ← Real.rpow_add (ht0 n),
          ← Real.rpow_add (ht0 n)]
        congr 2; ring
    _ ≤ ENNReal.ofReal (t n ^ a * Real.exp (α * sphereAvg (h ω) (t n) c)) * Z n c ω := by
        gcongr

end Grid

/-- The exponent of the uniform lower bound: `ℓ = d + α²/2 + 3α(d + 1)`. -/
noncomputable def lowerExponent (d : ℕ) (α : ℝ) : ℝ := (d : ℝ) + α ^ 2 / 2 + 3 * α * ((d : ℝ) + 1)

theorem lowerExponent_pos {α : ℝ} (hα : 0 < α) : 0 < lowerExponent d α := by
  unfold lowerExponent
  have : (0 : ℝ) ≤ d := by positivity
  have : 0 < 3 * α * ((d : ℝ) + 1) := by positivity
  nlinarith

section Uniform

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}

/-- The uniform lower bound on `B̄(0, R)` for a natural radius `R`. -/
theorem ae_canonGMC_ball_ge_nat (hd : 2 ≤ d) {α : ℝ} (hα : 0 < α) (hα' : α < Real.sqrt (2 * d))
    (hh : IsNormalizedLGF h P) (R : ℕ) :
    ∀ᵐ ω ∂P, ∃ c : ℝ, 0 < c ∧ ∀ z ∈ closedBall (0 : Rd d) R, ∀ r : ℝ, 0 < r → r ≤ 1 →
      ENNReal.ofReal (c * r ^ lowerExponent d α) ≤ canonGMC α (h ω) (ball z r) := by
  -- the nets
  have hnet : ∀ n : ℕ, ∃ T : Finset (Rd d), (T : Set (Rd d)) ⊆ closedBall 0 (R : ℝ) ∧
      (T.card : ℝ) ≤ (2 * ((R : ℝ) + 1) / (1 / 2 : ℝ) ^ n) ^ d ∧
      ∀ y ∈ closedBall (0 : Rd d) (R : ℝ), ∃ z ∈ T, dist y z ≤ (1 / 2 : ℝ) ^ n := fun n =>
    GMCTilings.Voronoi.exists_net (by positivity) (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  choose F hFsub hFcard hFnet using hnet
  set ε : ℝ := 3 * α * ((d : ℝ) + 1) with hεdef
  have hε : 0 < ε := by positivity
  have hεd : 8 * α ^ 2 * ((d : ℝ) + 1) ≤ ε ^ 2 := by
    have h1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by have : (0 : ℝ) ≤ d := by positivity
                                          linarith
    have h2 : 0 ≤ α ^ 2 * ((d : ℝ) + 1) := by positivity
    rw [hεdef]
    nlinarith
  have hcard : ∀ n, ((F n).card : ℝ) ≤ (2 * ((R : ℝ) + 1)) ^ d * ((2 : ℝ) ^ d) ^ n := by
    intro n
    refine (hFcard n).trans (le_of_eq ?_)
    rw [div_pow, ← pow_mul, ← pow_mul, one_div, inv_pow, div_eq_mul_inv, inv_inv, mul_comm n d, pow_mul]
  have hB : ∀ n, ∀ c ∈ F n, ‖c‖ ≤ (R : ℝ) := fun n c hc => by
    have := hFsub n hc
    rwa [mem_closedBall, dist_zero_right] at this
  filter_upwards [ae_canonGMC_ball_grid_ge hd hα hα' hh F hB hcard hε hεd] with ω hω
  obtain ⟨n₀, hn₀⟩ := hω
  set ℓ := lowerExponent d α with hℓ
  have hℓeq : ℓ = (d : ℝ) + α ^ 2 / 2 + ε := by rw [hℓ, lowerExponent, hεdef]
  have hℓ0 : 0 < ℓ := lowerExponent_pos hα
  refine ⟨((1 / 2 : ℝ) ^ n₀ / 4) ^ ℓ, by positivity, fun z hz r hr hr1 => ?_⟩
  obtain ⟨m, hm1, hm2⟩ := exists_dyadic_scale hr hr1
  set n := max n₀ (m + 2) with hn
  obtain ⟨c, hcF, hzc⟩ := hFnet n z hz
  have hsub : ball c ((1 / 2 : ℝ) ^ n) ⊆ ball z r := by
    intro y hy
    rw [mem_ball] at hy ⊢
    have h1 : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ (m + 2) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right _ _)
    have h2 : (1 / 2 : ℝ) ^ (m + 2) = (1 / 2 : ℝ) ^ (m + 1) / 2 := by rw [pow_succ]; ring
    calc dist y z ≤ dist y c + dist c z := dist_triangle _ _ _
      _ < (1 / 2 : ℝ) ^ n + (1 / 2 : ℝ) ^ n := by rw [dist_comm c z]; linarith
      _ ≤ (1 / 2 : ℝ) ^ (m + 1) := by linarith
      _ < r := hm1
  refine le_trans ?_ ((hn₀ n (le_max_left _ _) c hcF).trans (measure_mono hsub))
  rw [← hℓeq]
  refine ENNReal.ofReal_le_ofReal ?_
  have hr0 : 0 ≤ r ^ ℓ := Real.rpow_nonneg hr.le ℓ
  have hrl1 : r ^ ℓ ≤ 1 := Real.rpow_le_one hr.le hr1 hℓ0.le
  rcases le_total n₀ (m + 2) with hcase | hcase
  · -- `n = m + 2`: `2^{−n} ≥ r/4`
    have hnm : n = m + 2 := max_eq_right hcase
    rw [hnm]
    have h4 : r / 4 ≤ (1 / 2 : ℝ) ^ (m + 2) := by
      have : (1 / 2 : ℝ) ^ (m + 2) = (1 / 2 : ℝ) ^ m / 4 := by rw [pow_add]; ring
      rw [this]; linarith
    have h5 : ((1 / 2 : ℝ) ^ n₀ / 4) ^ ℓ ≤ (1 / 4 : ℝ) ^ ℓ := by
      refine Real.rpow_le_rpow (by positivity) ?_ hℓ0.le
      have : (1 / 2 : ℝ) ^ n₀ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    calc ((1 / 2 : ℝ) ^ n₀ / 4) ^ ℓ * r ^ ℓ ≤ (1 / 4 : ℝ) ^ ℓ * r ^ ℓ := mul_le_mul_of_nonneg_right h5 hr0
      _ = (r / 4) ^ ℓ := by rw [← Real.mul_rpow (by norm_num) hr.le]; ring_nf
      _ ≤ ((1 / 2 : ℝ) ^ (m + 2)) ^ ℓ := Real.rpow_le_rpow (by positivity) h4 hℓ0.le
  · -- `n = n₀`
    have hnm : n = n₀ := max_eq_left hcase
    rw [hnm]
    have h5 : ((1 / 2 : ℝ) ^ n₀ / 4) ^ ℓ ≤ ((1 / 2 : ℝ) ^ n₀) ^ ℓ := by
      refine Real.rpow_le_rpow (by positivity) ?_ hℓ0.le
      have : 0 ≤ (1 / 2 : ℝ) ^ n₀ := by positivity
      linarith
    calc ((1 / 2 : ℝ) ^ n₀ / 4) ^ ℓ * r ^ ℓ ≤ ((1 / 2 : ℝ) ^ n₀ / 4) ^ ℓ * 1 :=
          mul_le_mul_of_nonneg_left hrl1 (by positivity)
      _ ≤ ((1 / 2 : ℝ) ^ n₀) ^ ℓ := by rw [mul_one]; exact h5

/-- **The uniform lower ball bound of the γ-GMC** ([BRG25] Remark 1.2, the lower half): almost surely, for every `R`, there
is `c > 0` with `Ψ_α(h)(B(z, r)) ≥ c r^{ℓ}` for all `z ∈ B̄(0, R)` and `r ∈ (0, 1]`, `ℓ = lowerExponent d α`. -/
theorem ae_canonGMC_ball_ge_uniform (hd : 2 ≤ d) {α : ℝ} (hα : 0 < α) (hα' : α < Real.sqrt (2 * d))
    (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, ∀ R : ℝ, ∃ c : ℝ, 0 < c ∧ ∀ z ∈ closedBall (0 : Rd d) R, ∀ r : ℝ, 0 < r → r ≤ 1 →
      ENNReal.ofReal (c * r ^ lowerExponent d α) ≤ canonGMC α (h ω) (ball z r) := by
  filter_upwards [ae_all_iff.2 fun R : ℕ => ae_canonGMC_ball_ge_nat hd hα hα' hh R] with ω hω R
  obtain ⟨N, hN⟩ := exists_nat_ge R
  obtain ⟨c, hc, hb⟩ := hω N
  exact ⟨c, hc, fun z hz r hr hr1 => hb z (closedBall_subset_closedBall hN hz) r hr hr1⟩

end Uniform

end ParameterizedWalkGMC
