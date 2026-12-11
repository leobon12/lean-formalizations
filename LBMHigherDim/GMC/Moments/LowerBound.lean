import LBMHigherDim.GMC.Moments.LogBall
import LBMHigherDim.GMC.Moments.PointBound

/-!
# Lemma A.1 (b): the lower ball bound at a point (blueprint L1, Lemma A.1 (b), Corollary L1B.6; GMC-7)

`gmcLowerBoundAt : GMCLowerBoundAt d α` (MOM2's statement in `Remaining2.lean`) for `0 < α < √(2d)`.

* `ae_canonGMC_ball_dyadic_ge`: a.s. `Ψ_α(h)(B(c_n, 2^{−n})) ≥ (2^{−n})^{d + α²/2 + ε}` for all large `n`, for bounded
  centres `c_n` (Proposition 3.10 at the scale `2^{−n}`, the law invariance of `h^ϕ`, the negative moments
  `E µ(B(0,1))^{−p} < ∞` (Theorem L1B.5, `negMomentGMC`), the Gaussian lower tail of `h_{2^{−n}}(c_n)`, Borel–Cantelli);
* the blueprint's balls `B(x_n, 2^{−n−2})`, `x_n = x + (3/4) 2^{−n} e₁`, inside the annulus `2^{−n−1} ≤ |y − x| ≤ 2^{−n}`, where
  `|y − x|^{−αβ} ≥ 2^{−|αβ|} (2^{−n})^{−αβ}`, for every sign of `β`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

section Dyadic

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}

/-- **The dyadic lower bound at bounded moving centres**: a.s. `Ψ_α(h)(B(c_n, 2^{−n})) ≥ (2^{−n})^{d + α²/2 + ε}` for all
large `n`. -/
theorem ae_canonGMC_ball_dyadic_ge (hd : 2 ≤ d) {α : ℝ} (hα : 0 < α) (hα' : α < Real.sqrt (2 * d))
    (hh : IsNormalizedLGF h P) (c : ℕ → Rd d) {B : ℝ} (hB : ∀ n, ‖c n‖ ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ENNReal.ofReal (((1 / 2 : ℝ) ^ n) ^ ((d : ℝ) + α ^ 2 / 2 + ε)) ≤
      canonGMC α (h ω) (ball (c n) ((1 / 2 : ℝ) ^ n)) := by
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
  set Z : ℕ → Ω → ℝ≥0∞ := fun n ω => canonGMC α (simNorm (t n) U (c n) (h ω)) (ball 0 1) with hZdef
  have hscale : ∀ᵐ ω ∂P, ∀ n, canonGMC α (h ω) (ball (c n) (t n)) =
      ENNReal.ofReal (t n ^ a * Real.exp (α * sphereAvg (h ω) (t n) (c n))) * Z n ω := by
    rw [ae_all_iff]; intro n
    filter_upwards [ae_canonGMC_image_sim hin hd hh (ht0 n) U (c n)] with ω hω
    have := hω (ball 0 1) measurableSet_ball
    rwa [image_dilation_ball_one (c n) (ht0 n)] at this
  set p : ℝ := ε / (2 * α ^ 2) with hpdef
  have hp : 0 < p := by positivity
  have hK : ∫⁻ ω, canonGMC α (h ω) (ball 0 1) ^ (-p) ∂P < ⊤ :=
    negMomentGMC hd hα.ne' hL1 P h hh p hp 0 1 one_pos
  set K := ∫⁻ ω, canonGMC α (h ω) (ball 0 1) ^ (-p) ∂P with hKdef
  have hZ : ∀ n, ∫⁻ ω, Z n ω ^ (-p) ∂P = K := fun n => by
    simp only [hZdef]
    exact lintegral_canonGMC_simNorm hd hh α (ht0 n) U (c n) (F := fun ν => ν (ball 0 1) ^ (-p))
      ((Measure.measurable_coe measurableSet_ball).pow_const _)
  have hZm : ∀ n, AEMeasurable (fun ω => Z n ω ^ (-p)) P := fun n =>
    (((Measure.measurable_coe measurableSet_ball).comp ((measurable_canonGMC' α).comp
      ((measurable_simNorm _ U (c n)).comp hh.1.measurable))).pow_const _).aemeasurable
  set T : ℕ → ℝ := fun n => t n ^ (-(ε / 2)) with hTdef
  have hT0 : ∀ n, 0 < T n := fun n => Real.rpow_pos_of_pos (ht0 n) _
  set V : ℝ := 2 ^ d + 2 * (2 ^ d + Real.log (B + 2)) + |sphEnergy d| with hVdef
  set e : ℝ := p * (ε / 2) - (p * α) ^ 2 / 2 with hedef
  have he : 0 < e := by
    have : e = ε ^ 2 / (8 * α ^ 2) := by simp only [hedef, hpdef]; field_simp; ring
    rw [this]; positivity
  set Bad : ℕ → Set Ω := fun n =>
    {ω | Z n ω ≤ ENNReal.ofReal (T n)⁻¹} ∪ {ω | T n ≤ Real.exp (-α * sphereAvg (h ω) (t n) (c n))} with hBaddef
  have hTinv : ∀ n, (T n)⁻¹ = t n ^ (ε / 2) := fun n => by
    rw [hTdef]; simp only; rw [Real.rpow_neg (ht0 n).le, inv_inv]
  have hBad : ∀ n, P (Bad n) ≤ K * ENNReal.ofReal (((1 / 2 : ℝ) ^ (p * (ε / 2))) ^ n) +
      ENNReal.ofReal (Real.exp (V * ((p * α) ^ 2 / 2)) * ((1 / 2 : ℝ) ^ e) ^ n) := by
    intro n
    refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
    · have hsub : {ω | Z n ω ≤ ENNReal.ofReal (T n)⁻¹} ⊆ {ω | ENNReal.ofReal (T n ^ p) ≤ Z n ω ^ (-p)} := by
        intro ω hω
        simp only [mem_setOf_eq] at hω ⊢
        have h1 := ennreal_rpow_neg_anti hω hp.le
        have h2 : ENNReal.ofReal (T n)⁻¹ ^ (-p) = ENNReal.ofReal (T n ^ p) := by
          rw [ENNReal.ofReal_rpow_of_pos (inv_pos.2 (hT0 n)), Real.rpow_neg (inv_pos.2 (hT0 n)).le,
            Real.inv_rpow (hT0 n).le, inv_inv]
        rwa [h2] at h1
      have hTp : 0 < T n ^ p := Real.rpow_pos_of_pos (hT0 n) p
      refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div (hZm n) (by simpa using hTp)
        ENNReal.ofReal_ne_top).trans (le_of_eq ?_))
      rw [hZ n, div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos hTp]
      congr 2
      rw [← Real.inv_rpow (hT0 n).le, hTinv n, ← Real.rpow_mul (ht0 n).le, ht]
      simp only
      rw [pow_rpow_comm]; congr 2; ring
    · refine (measure_le_exp_sphereAvg_le hd hh (ht0 n) (ht1 n) (c n) (-α) (hT0 n) hp).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have hVn : 2 ^ d + 2 * (2 ^ d + Real.log (‖c n‖ + 2)) + |sphEnergy d| ≤ V := by
        have := Real.log_le_log (by positivity) (by linarith [hB n] : ‖c n‖ + 2 ≤ B + 2)
        simp only [hVdef]; linarith
      have e1 : Real.exp ((-Real.log (t n) + (2 ^ d + 2 * (2 ^ d + Real.log (‖c n‖ + 2)) + |sphEnergy d|)) *
          (p * -α) ^ 2 / 2) = Real.exp ((-Real.log (t n) + (2 ^ d + 2 * (2 ^ d + Real.log (‖c n‖ + 2)) +
            |sphEnergy d|)) * ((p * α) ^ 2 / 2)) := by congr 1; ring
      rw [e1, hTdef]
      simp only
      rw [exp_div_rpow_eq (ht0 n), ht]
      simp only
      rw [pow_rpow_comm]
      have hs : 0 ≤ (p * α) ^ 2 / 2 := by positivity
      gcongr
  have hθ1 : (1 / 2 : ℝ) ^ (p * (ε / 2)) < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have hθ2 : (1 / 2 : ℝ) ^ e < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) he
  have hsum : ∑' n, P (Bad n) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hBad)
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
      (summable_geometric_of_lt_one (by positivity) hθ1),
      ← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
      ((summable_geometric_of_lt_one (by positivity) hθ2).mul_left _)]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hK.ne ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
  filter_upwards [ae_eventually_notMem hsum, hscale] with ω hω hsc
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hω
  refine ⟨n₀, fun n hn => ?_⟩
  have hnot := hn₀ n hn
  simp only [hBaddef, mem_union, mem_setOf_eq, not_or, not_le] at hnot
  obtain ⟨hZn, hEn⟩ := hnot
  rw [hsc n]
  have hexp : (T n)⁻¹ < Real.exp (α * sphereAvg (h ω) (t n) (c n)) := by
    have e2 : Real.exp (α * sphereAvg (h ω) (t n) (c n)) = (Real.exp (-α * sphereAvg (h ω) (t n) (c n)))⁻¹ := by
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
    _ ≤ ENNReal.ofReal (t n ^ a * Real.exp (α * sphereAvg (h ω) (t n) (c n))) * Z n ω := by
        gcongr

end Dyadic

/-! ### Lemma A.1 (b) -/

theorem exists_pos_forall_lt_le {q : ℕ → ℝ} (hq : ∀ j, 0 < q j) (N : ℕ) : ∃ L > 0, ∀ j < N, L ≤ q j := by
  induction N with
  | zero => exact ⟨1, one_pos, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ N ih =>
    obtain ⟨L, hL, hLq⟩ := ih
    refine ⟨min L (q N), lt_min hL (hq N), fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
    · exact (min_le_left _ _).trans (hLq j h)
    · rw [h]; exact min_le_right _ _

theorem exists_dyadic_scale {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) : ∃ m : ℕ, (1 / 2 : ℝ) ^ (m + 1) < r ∧ r ≤ (1 / 2) ^ m := by
  have hex : ∃ n : ℕ, (1 / 2 : ℝ) ^ n < r := exists_pow_lt_of_lt_one hr (by norm_num)
  have hs := Nat.find_spec hex
  rcases hN : Nat.find hex with _ | m
  · rw [hN] at hs; simp at hs; linarith
  · rw [hN] at hs
    exact ⟨m, hs, le_of_not_gt (Nat.find_min hex (by omega))⟩

/-- `|y − x|^{−a} ≥ 2^{−|a|} ρ^{−a}` on the annulus `ρ/2 ≤ |y − x| ≤ ρ`. -/
theorem logDensAt_annulus_ge {a ρ : ℝ} (hρ : 0 < ρ) {x y : Rd d} (h1 : ρ / 2 ≤ ‖y - x‖) (h2 : ‖y - x‖ ≤ ρ) :
    ENNReal.ofReal ((2 : ℝ) ^ (-|a|) * ρ ^ (-a)) ≤
      ({x}ᶜ : Set (Rd d)).indicator (fun y => ENNReal.ofReal (‖y - x‖ ^ (-a))) y := by
  have hyx : y ≠ x := by
    intro h; rw [h, sub_self, norm_zero] at h1; linarith
  rw [indicator_of_mem (by simpa using hyx)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hn : 0 < ‖y - x‖ := by linarith
  rcases le_or_gt 0 a with ha | ha
  · rw [abs_of_nonneg ha]
    calc (2 : ℝ) ^ (-a) * ρ ^ (-a) ≤ 1 * ρ ^ (-a) := by
          gcongr; exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
      _ ≤ ‖y - x‖ ^ (-a) := by rw [one_mul]; exact Real.rpow_le_rpow_of_nonpos hn h2 (by linarith)
  · rw [abs_of_neg ha, neg_neg]
    calc (2 : ℝ) ^ a * ρ ^ (-a) = (ρ / 2) ^ (-a) := by
          rw [Real.div_rpow hρ.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul,
            mul_comm]
      _ ≤ ‖y - x‖ ^ (-a) := Real.rpow_le_rpow (by positivity) h1 (by linarith)

/-- **Lemma A.1 (b)** (blueprint L1, Lemma A.1 (b), Corollary L1B.6; GMC-7): MOM2's `GMCLowerBoundAt d α` for
`0 < α < √(2d)`. No input. -/
theorem gmcLowerBoundAt (hd : 2 ≤ d) {α : ℝ} (hα : 0 < α) (hα' : α < Real.sqrt (2 * d)) : GMCLowerBoundAt d α := by
  intro Ω _ P _ h hh β hβ x
  have hα2 : α ^ 2 < 2 * d := by
    have h3 : α ^ 2 < Real.sqrt (2 * (d : ℝ)) ^ 2 := by gcongr
    rwa [Real.sq_sqrt (by positivity)] at h3
  have hL1 : (d : ℝ) ≤ α ^ 2 → CanonL1PhaseInput.{0} d α := fun _ => canonL1PhaseInput hd hα hα2
  set e₁ : Rd d := EuclideanSpace.single (⟨0, by omega⟩ : Fin d) 1 with he₁
  have he₁n : ‖e₁‖ = 1 := by simp [he₁]
  set c : ℕ → Rd d := fun k => x + (3 * (1 / 2 : ℝ) ^ k) • e₁ with hc
  have hcB : ∀ k, ‖c k‖ ≤ ‖x‖ + 3 := fun k => by
    have h1 : ‖(3 * (1 / 2 : ℝ) ^ k) • e₁‖ ≤ 3 := by
      rw [norm_smul, he₁n, mul_one, Real.norm_of_nonneg (by positivity)]
      have : ((1 : ℝ) / 2) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    calc ‖c k‖ ≤ ‖x‖ + ‖(3 * (1 / 2 : ℝ) ^ k) • e₁‖ := norm_add_le _ _
      _ ≤ ‖x‖ + 3 := by linarith
  set a : ℝ := (d : ℝ) + α ^ 2 / 2 with ha
  have haβ : 0 < a - α * β := by
    have : a = α * gmcQ d α := by simp only [ha, gmcQ]; field_simp
    rw [this, ← mul_sub]; exact mul_pos hα (by linarith)
  have hdy : ∀ᵐ ω ∂P, ∀ m : ℕ, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      ENNReal.ofReal (((1 / 2 : ℝ) ^ n) ^ (a + 1 / ((m : ℝ) + 1))) ≤ canonGMC α (h ω) (ball (c n) ((1 / 2 : ℝ) ^ n)) :=
    ae_all_iff.2 fun m => ae_canonGMC_ball_dyadic_ge hd hα hα' hh c hcB (by positivity)
  have hpos : ∀ᵐ ω ∂P, ∀ k : ℕ, canonGMC α (h ω) (ball (c k) ((1 / 2 : ℝ) ^ k)) ≠ 0 := by
    rw [ae_all_iff]; intro k
    have hK := negMomentGMC hd hα.ne' hL1 P h hh 1 one_pos (c k) ((1 / 2 : ℝ) ^ k) (by positivity)
    have hm : AEMeasurable (fun ω => canonGMC α (h ω) (ball (c k) ((1 / 2 : ℝ) ^ k)) ^ (-(1 : ℝ))) P :=
      (((Measure.measurable_coe measurableSet_ball).comp ((measurable_canonGMC' α).comp hh.1.measurable)).pow_const
        _).aemeasurable
    filter_upwards [ae_lt_top' hm hK.ne] with ω hω hz
    rw [hz, ENNReal.zero_rpow_of_neg (by norm_num)] at hω
    exact absurd hω (lt_irrefl _)
  filter_upwards [hdy, hpos] with ω hω hp ε' hε'
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε'
  obtain ⟨n₀, hn₀⟩ := hω m
  set ε : ℝ := 1 / ((m : ℝ) + 1) with hε_def
  have hε : 0 < ε := by positivity
  set μ := canonGMC α (h ω) with hμ
  have hlf : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_canonGMC hd α (h ω)
  have hfin : ∀ k : ℕ, μ (ball (c k) ((1 / 2 : ℝ) ^ k)) ≠ ⊤ := fun k =>
    ((measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall _ _).measure_lt_top).ne
  -- the annulus balls
  have hgeom : ∀ j : ℕ, ∀ y ∈ ball (c (j + 2)) ((1 / 2 : ℝ) ^ (j + 2)),
      (1 / 2 : ℝ) ^ j / 2 ≤ ‖y - x‖ ∧ ‖y - x‖ < (1 / 2 : ℝ) ^ j := by
    intro j y hy
    rw [mem_ball, dist_eq_norm] at hy
    have hcx : ‖c (j + 2) - x‖ = 3 * (1 / 2 : ℝ) ^ (j + 2) := by
      simp only [hc, add_sub_cancel_left, norm_smul, he₁n, mul_one]
      exact Real.norm_of_nonneg (by positivity)
    have h1 : ‖y - x‖ ≤ ‖y - c (j + 2)‖ + ‖c (j + 2) - x‖ := by
      have := norm_add_le (y - c (j + 2)) (c (j + 2) - x); rwa [sub_add_sub_cancel] at this
    have h2 : ‖c (j + 2) - x‖ - ‖y - c (j + 2)‖ ≤ ‖y - x‖ := by
      have := norm_sub_norm_le (c (j + 2) - x) (c (j + 2) - y)
      rw [sub_sub_sub_cancel_left, norm_sub_rev (c (j + 2)) y] at this
      exact this
    have e4 : (1 / 2 : ℝ) ^ (j + 2) = (1 / 2) ^ j / 4 := by rw [pow_add]; ring
    rw [e4] at hy hcx
    constructor <;> linarith
  have hlow : ∀ j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-|α * β|) * ((1 / 2 : ℝ) ^ j) ^ (-(α * β))) *
      μ (ball (c (j + 2)) ((1 / 2 : ℝ) ^ (j + 2))) ≤ gmcLog α β x (h ω) (ball x ((1 / 2 : ℝ) ^ j)) := by
    intro j
    have hsub : ball (c (j + 2)) ((1 / 2 : ℝ) ^ (j + 2)) ⊆ ball x ((1 / 2 : ℝ) ^ j) := fun y hy => by
      rw [mem_ball, dist_eq_norm]; exact (hgeom j y hy).2
    refine le_trans ?_ (measure_mono hsub)
    unfold gmcLog
    rw [withDensity_apply _ measurableSet_ball, ← setLIntegral_const]
    exact setLIntegral_mono' measurableSet_ball fun y hy =>
      logDensAt_annulus_ge (by positivity) (hgeom j y hy).1 (hgeom j y hy).2.le
  -- the finitely many small scales
  set q : ℕ → ℝ := fun j => (2 : ℝ) ^ (-|α * β|) * ((1 / 2 : ℝ) ^ j) ^ (-(α * β)) *
    (μ (ball (c (j + 2)) ((1 / 2 : ℝ) ^ (j + 2)))).toReal with hq
  have hqpos : ∀ j, 0 < q j := fun j => by
    have h1 : 0 < (μ (ball (c (j + 2)) ((1 / 2 : ℝ) ^ (j + 2)))).toReal :=
      ENNReal.toReal_pos (hp (j + 2)) (hfin (j + 2))
    positivity
  obtain ⟨L, hL, hLq⟩ := exists_pos_forall_lt_le hqpos n₀
  set E : ℝ := a - α * β + ε' with hE
  have hE0 : 0 < E := by linarith
  set K : ℝ := (2 : ℝ) ^ (-|α * β|) * (1 / 4 : ℝ) ^ (a + ε) * (1 / 2 : ℝ) ^ (a - α * β + ε) with hK
  have hK0 : 0 < K := by positivity
  refine ⟨min L K, lt_min hL hK0, fun r hr => ?_⟩
  obtain ⟨j, hj1, hj2⟩ := exists_dyadic_scale hr.1 hr.2
  have hr0 := hr.1
  have hr1 := hr.2
  have hrE : r ^ E ≤ 1 := Real.rpow_le_one hr0.le hr1 hE0.le
  have hball : gmcLog α β x (h ω) (ball x ((1 / 2 : ℝ) ^ (j + 1))) ≤ gmcLog α β x (h ω) (ball x r) :=
    measure_mono (ball_subset_ball hj1.le)
  refine le_trans ?_ hball
  refine le_trans ?_ (hlow (j + 1))
  rcases lt_or_ge (j + 1) n₀ with hjn | hjn
  · -- small scales: `L ≤ q (j+1)`
    have h1 := hLq (j + 1) hjn
    calc ENNReal.ofReal (min L K * r ^ E) ≤ ENNReal.ofReal (q (j + 1)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc min L K * r ^ E ≤ L * 1 := mul_le_mul (min_le_left _ _) hrE (by positivity) hL.le
            _ ≤ q (j + 1) := by rw [mul_one]; exact h1
      _ = _ := by
          rw [hq]
          simp only
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (hfin _)]
  · -- large scales: the dyadic lower bound
    have hdy := hn₀ (j + 1 + 2) (by omega)
    set ρ : ℝ := (1 / 2 : ℝ) ^ (j + 1) with hρ
    have hρ0 : 0 < ρ := by positivity
    have hρr : r / 2 ≤ ρ := by rw [hρ, pow_succ]; linarith
    have e1 : ((1 / 2 : ℝ) ^ (j + 1 + 2)) = ρ / 4 := by rw [hρ, pow_add]; ring
    have hdy' : ENNReal.ofReal ((ρ / 4) ^ (a + ε)) ≤ μ (ball (c (j + 1 + 2)) ((1 / 2 : ℝ) ^ (j + 1 + 2))) := by
      rw [← e1]; exact hdy
    have hcalc : min L K * r ^ E ≤ (2 : ℝ) ^ (-|α * β|) * ρ ^ (-(α * β)) * (ρ / 4) ^ (a + ε) := by
      have h2 : (ρ / 4) ^ (a + ε) = (1 / 4 : ℝ) ^ (a + ε) * ρ ^ (a + ε) := by
        rw [div_eq_mul_inv, Real.mul_rpow hρ0.le (by norm_num), mul_comm]; norm_num
      have h3 : ρ ^ (-(α * β)) * ρ ^ (a + ε) = ρ ^ (a - α * β + ε) := by
        rw [← Real.rpow_add hρ0]; congr 1; ring
      have h4 : (r / 2) ^ (a - α * β + ε) ≤ ρ ^ (a - α * β + ε) :=
        Real.rpow_le_rpow (by positivity) hρr (by linarith)
      have h5 : (r / 2) ^ (a - α * β + ε) = (1 / 2 : ℝ) ^ (a - α * β + ε) * r ^ (a - α * β + ε) := by
        rw [div_eq_mul_inv, Real.mul_rpow hr0.le (by norm_num), mul_comm]; norm_num
      have h6 : r ^ E ≤ r ^ (a - α * β + ε) := rpow_le_rpow_of_le_one hr0 hr1 (by simp only [hE]; linarith)
      calc min L K * r ^ E ≤ K * r ^ (a - α * β + ε) :=
            mul_le_mul (min_le_right _ _) h6 (by positivity) hK0.le
        _ = (2 : ℝ) ^ (-|α * β|) * (1 / 4 : ℝ) ^ (a + ε) * (r / 2) ^ (a - α * β + ε) := by rw [h5, hK]; ring
        _ ≤ (2 : ℝ) ^ (-|α * β|) * (1 / 4 : ℝ) ^ (a + ε) * ρ ^ (a - α * β + ε) := by gcongr
        _ = (2 : ℝ) ^ (-|α * β|) * ρ ^ (-(α * β)) * (ρ / 4) ^ (a + ε) := by rw [h2, ← h3]; ring
    calc ENNReal.ofReal (min L K * r ^ E)
        ≤ ENNReal.ofReal ((2 : ℝ) ^ (-|α * β|) * ρ ^ (-(α * β))) * ENNReal.ofReal ((ρ / 4) ^ (a + ε)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; exact ENNReal.ofReal_le_ofReal hcalc
      _ ≤ _ := by gcongr

end LBMHigherDim
