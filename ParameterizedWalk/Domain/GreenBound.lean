import ParameterizedWalk.Domain.C2Domain
import ParameterizedWalk.Brownian.BallGreenFunction
import ParameterizedWalk.Analysis.BallGreenBound

/-!
# The boundary bound of the Green function on (EB) and `C²` domains (Paper Lemma 9.2)

Paper Lemma 9.2 (revised version, PDF p. 55): for a bounded `C²` domain `U`,
`G_U(x,y) ≲ |x - y|^{1-d} d(x, ∂U)`. The paper cites [GW82, Thm 3.3(ii)] (`d ≥ 3`) and [CZ95, Thm 6.23]
(`d = 2`); here it is proved, by the self-contained route of blueprint W5, Lemma 9.2:

* `ballGreenCorrector_le_exitPotential` (**Kelvin barrier**): if `B_r(q)` does not meet the bounded open set `U`,
  then `E_x[Γ(B_T - y)] ≥ Γ_d(b̃(x,y))` for `x, y ∈ U`, where `b̃² = |x - y|² + (|x-q|² - r²)(|y-q|² - r²)/r²`
  (`ballReflectionSq q r x y`): `z ↦ Γ_d(b̃(z,y))` is harmonic off the Kelvin image `y* ∈ B_r(q)`, so Dynkin's
  formula gives `E_x[Γ_d(b̃(B_T,y))] = Γ_d(b̃(x,y))`, and `b̃(z,y) ≥ |z - y|` on `∂U`. Hence
  `G_U(x,y) ≤ Γ(x - y) - Γ_d(b̃(x,y))` (`domainGreen_le_ballGreen_of_disjoint`), with `G_U = domainGreen U`;
* `domainGreen_le_of_hasExteriorBalls`: under (EB) with radius `r`, the three-case estimate (`s ≤ a`; `s > a`,
  `d ≥ 3`; `s > a`, `d = 2`, with `a = |x - y|`, `s = d(x, ∂U)`) gives
  `G_U(x,y) ≤ C |x - y|^{1-d} d(x, ∂U)` with `C = C(d, r, diam U)`;
* `domainGreen_le_of_isBoundedC2Domain`: the same for bounded `C²` domains (they satisfy (EB),
  `IsBoundedC2Domain.exists_hasExteriorBalls`).
-/

open MeasureTheory Metric Filter Set InnerProductSpace Laplacian
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-- `b̃² ≥ |z - y|²` when `z, y` are outside `B_r(q)`. -/
theorem norm_sub_sq_le_ballReflectionSq_of_outside {q z y : Euc d} {r : ℝ} (hr : 0 < r)
    (hz : r ≤ ‖z - q‖) (hy : r ≤ ‖y - q‖) : ‖z - y‖ ^ 2 ≤ ballReflectionSq q r z y := by
  unfold ballReflectionSq
  have h1 : r ^ 2 - ‖z - q‖ ^ 2 ≤ 0 := by nlinarith
  have h2 : r ^ 2 - ‖y - q‖ ^ 2 ≤ 0 := by nlinarith
  have : 0 ≤ (r ^ 2 - ‖z - q‖ ^ 2) * (r ^ 2 - ‖y - q‖ ^ 2) / r ^ 2 :=
    div_nonneg (mul_nonneg_of_nonpos_of_nonpos h1 h2) (by positivity)
  linarith

/-- **The Kelvin barrier** (blueprint W5, proof of Lemma 9.2): if the ball `B_r(q)` does not meet the bounded open
set `U`, then `Γ_d(b̃(x,y)) ≤ E_x[Γ(B_T - y)] = H_U(x,y)` for `x, y ∈ U`. -/
theorem ballGreenCorrector_le_exitPotential (hd : 2 ≤ d) {U : Set (Euc d)} (hU : IsOpen U)
    (hb : Bornology.IsBounded U) {q : Euc d} {r : ℝ} (hr : 0 < r) (hdisj : Disjoint (ball q r) U)
    {x y : Euc d} (hx : x ∈ U) (hy : y ∈ U) :
    ballGreenCorrector d q r x y ≤ exitPotential U x y := by
  have hd1 : 1 ≤ d := by omega
  have := nontrivial_euc hd1
  have hyq : r < ‖y - q‖ := lt_norm_sub_of_disjoint_ball hU hr hdisj hy
  have hyq' : y ≠ q := by
    intro h; rw [h, sub_self, norm_zero] at hyq; linarith
  set ys := kelvinReflection q r y with hys
  have hys_ball : ys ∈ ball q r := by
    rw [mem_ball, dist_eq_norm, hys, norm_kelvinReflection_sub hyq', div_lt_iff₀ (by linarith)]
    nlinarith
  set c : ℝ := ‖y - q‖ ^ 2 / r ^ 2 with hc
  have hc0 : 0 < c := by
    have : 0 < ‖y - q‖ := by linarith
    positivity
  set V : Set (Euc d) := {z | 0 < c * ‖z - ys‖ ^ 2 + 0} with hV
  have hVo : IsOpen V := isOpen_quad_pos c 0 ys
  have hclV : closure U ⊆ V := by
    intro z hz
    have hzq : r ≤ ‖z - q‖ := le_norm_sub_of_disjoint_ball hdisj hz
    have hzys : z ≠ ys := by
      intro h
      have : ‖z - q‖ < r := by rw [h]; rwa [mem_ball, dist_eq_norm] at hys_ball
      linarith
    have : 0 < ‖z - ys‖ := norm_pos_iff.2 (sub_ne_zero.2 hzys)
    show 0 < c * ‖z - ys‖ ^ 2 + 0
    positivity
  set φ : Euc d → ℝ := fun z => newtonProfile d (c * ‖z - ys‖ ^ 2 + 0) with hφ
  have hharm : IsHarmonicOn φ V := isHarmonicOn_newtonProfile_comp hd c ys
  have hφeq : ∀ z, φ z = ballGreenCorrector d q r z y := by
    intro z
    simp only [hφ, ballGreenCorrector, ballReflectionSq_eq_kelvin hr.ne' hyq' z, add_zero, hc, hys]
  -- Dynkin's formula for the harmonic barrier
  have hmain := dynkin_formula_exit_top hd1 hU hb hVo hclV hharm.1 hx
  have hzero : (fun ω => timeIntegral (fun u => Δ φ (startAt x ω u))
      (pathExitTime U (startAt x ω)).toNNReal) =ᵐ[euclideanWienerLaw d] fun _ => 0 := by
    filter_upwards [ae_forall_le_exit_mem_closure hU hx, ae_pathExitTime_ne_top hd1 hb x] with ω hω hfin
    have : timeIntegral (fun u => Δ φ (startAt x ω u)) (pathExitTime U (startAt x ω)).toNNReal =
        timeIntegral (fun _ => (0 : ℝ)) (pathExitTime U (startAt x ω)).toNNReal := by
      refine timeIntegral_congr fun u hu => hharm.2 _ (hclV (hω u ?_))
      exact (ENNReal.coe_le_coe.mpr hu).trans_eq (ENNReal.coe_toNNReal hfin)
    rw [this, timeIntegral_const, zero_mul]
  rw [integral_congr_ae hzero, integral_zero, add_zero] at hmain
  -- integrability of both sides along the exit position
  have hK : IsCompact (frontier U) :=
    hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hfrV : frontier U ⊆ V := frontier_subset_closure.trans hclV
  obtain ⟨Cφ, hCφ⟩ := hK.exists_bound_of_continuousOn (hharm.1.continuousOn.mono hfrV)
  have hexit := ae_startAt_exit_mem_frontier hd1 hU hb hx
  have hmexit := measurable_exit_position hU x (d := d)
  have hφm : Measurable φ :=
    measurable_newtonProfile.comp ((measurable_const.mul
      ((continuous_norm.measurable.comp (measurable_id.sub_const ys)).pow_const 2)).add_const 0)
  have hφi : Integrable (fun ω => φ (startAt x ω (pathExitTime U (startAt x ω)).toNNReal))
      (euclideanWienerLaw d) := by
    refine Integrable.of_bound (C := Cφ) (hφm.comp hmexit).aestronglyMeasurable ?_
    filter_upwards [hexit] with ω hω
    exact hCφ _ hω
  -- the kernel `Γ(· - y)` along the exit position
  obtain ⟨κ, hκ0, hκ⟩ : ∃ κ > 0, ∀ u ∈ frontier U, κ ≤ ‖u - y‖ := by
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU y hy
    refine ⟨ε, hε, fun u hu => ?_⟩
    have huU : u ∉ U := by rw [hU.frontier_eq] at hu; exact hu.2
    by_contra hlt
    rw [not_le] at hlt
    exact huU (hεU (by rw [mem_ball, dist_eq_norm]; exact hlt))
  obtain ⟨Dm, -, hDm⟩ := exists_norm_exit_sub_le hb {y} (Bornology.isBounded_singleton)
  have hΓi : Integrable (fun ω => fundamentalSolution d
      (startAt x ω (pathExitTime U (startAt x ω)).toNNReal - y)) (euclideanWienerLaw d) := by
    obtain ⟨C, hC⟩ : ∃ C, ∀ v : Euc d, κ ≤ ‖v‖ → ‖v‖ ≤ Dm → |fundamentalSolution d v| ≤ C := by
      have hcpt : IsCompact {v : Euc d | κ ≤ ‖v‖ ∧ ‖v‖ ≤ Dm} :=
        (isCompact_closedBall (0 : Euc d) Dm).of_isClosed_subset
          ((isClosed_le continuous_const continuous_norm).inter
            (isClosed_le continuous_norm continuous_const))
          (fun v hv => by rw [mem_closedBall, dist_zero_right]; exact hv.2)
      have hcont : ContinuousOn (fundamentalSolution d) {v : Euc d | κ ≤ ‖v‖ ∧ ‖v‖ ≤ Dm} := by
        intro v hv
        have hv0 : v ≠ 0 := by
          rintro rfl
          have := hv.1
          rw [norm_zero] at this
          linarith
        exact (hasFDerivAt_fundamentalSolution hd hv0).continuousAt.continuousWithinAt
      obtain ⟨C, hC⟩ := hcpt.exists_bound_of_continuousOn hcont
      exact ⟨C, fun v h1 h2 => by simpa [Real.norm_eq_abs] using hC v ⟨h1, h2⟩⟩
    exact integrable_kernel_exit hd1 hU hb hx measurable_fundamentalSolution hκ
      (fun u hu => hDm u hu y rfl) hC
  -- comparison on the boundary
  have hcmp : (fun ω => φ (startAt x ω (pathExitTime U (startAt x ω)).toNNReal)) ≤ᵐ[euclideanWienerLaw d]
      fun ω => fundamentalSolution d (startAt x ω (pathExitTime U (startAt x ω)).toNNReal - y) := by
    filter_upwards [hexit] with ω hω
    set u := startAt x ω (pathExitTime U (startAt x ω)).toNNReal
    have huq : r ≤ ‖u - q‖ := le_norm_sub_of_disjoint_ball hdisj (frontier_subset_closure hω)
    have huy : 0 < ‖u - y‖ := hκ0.trans_le (hκ u hω)
    have hle := norm_sub_sq_le_ballReflectionSq_of_outside hr huq hyq.le
    rw [hφeq u, ballGreenCorrector, fundamentalSolution]
    exact (strictAntiOn_newtonProfile hd).antitoneOn (show ‖u - y‖ ^ 2 ∈ Ioi 0 from mem_Ioi.2 (by positivity))
      (show ballReflectionSq q r u y ∈ Ioi 0 from mem_Ioi.2 (lt_of_lt_of_le (by positivity) hle)) hle
  have := integral_mono_ae hφi hΓi hcmp
  rw [hmain] at this
  rw [← hφeq x]
  exact this

/-- `G_U(x,y) ≤ Γ(x - y) - Γ_d(b̃(x,y))` for any ball `B_r(q)` not meeting `U` (`ballGreen d q r x y` is the
right-hand side). -/
theorem domainGreen_le_ballGreen_of_disjoint (hd : 2 ≤ d) {U : Set (Euc d)} (hU : IsOpen U)
    (hb : Bornology.IsBounded U) {q : Euc d} {r : ℝ} (hr : 0 < r) (hdisj : Disjoint (ball q r) U)
    {x y : Euc d} (hx : x ∈ U) (hy : y ∈ U) : domainGreen U x y ≤ ballGreen d q r x y := by
  have := ballGreenCorrector_le_exitPotential hd hU hb hr hdisj hx hy
  simp only [domainGreen, ballGreen]
  linarith

/-- `log(1 + t²) ≤ 2t` for `t ≥ 0`. -/
theorem log_one_add_sq_le {t : ℝ} (ht : 0 ≤ t) : Real.log (1 + t ^ 2) ≤ 2 * t := by
  have h1 : 1 + t ^ 2 ≤ (1 + t) ^ 2 := by nlinarith
  have h2 : Real.log (1 + t ^ 2) ≤ Real.log ((1 + t) ^ 2) :=
    Real.log_le_log (by positivity) h1
  rw [Real.log_pow] at h2
  have h3 : Real.log (1 + t) ≤ t := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + t by linarith)
    linarith
  push_cast at h2
  linarith

/-- `a / (a^d σ) = a^{1-d}/σ` for `a > 0`. -/
theorem div_pow_mul_eq_rpow {a σ : ℝ} (ha : 0 < a) (d : ℕ) :
    a / (a ^ d * σ) = a ^ (1 - (d : ℝ)) / σ := by
  rw [Real.rpow_sub ha, Real.rpow_one, Real.rpow_natCast]
  field_simp

/-- Case `s ≤ a` of Lemma 9.2: if `a² ≤ b² ≤ a² + K a s`, then `F(a²) - F(b²) ≤ K s a^{1-d}/σ_d`. -/
theorem newtonProfile_sub_le_case_near (hd : 2 ≤ d) {a s K b2 : ℝ} (ha : 0 < a)
    (hab2 : a ^ 2 ≤ b2) (hb2 : b2 - a ^ 2 ≤ K * a * s) :
    newtonProfile d (a ^ 2) - newtonProfile d b2 ≤ K * s * (a ^ (1 - (d : ℝ)) / unitSphereArea d) := by
  have hσ := unitSphereArea_pos (d := d) (by omega)
  set b := Real.sqrt b2 with hbdef
  have hb2' : b ^ 2 = b2 := Real.sq_sqrt (le_trans (sq_nonneg a) hab2)
  have hab : a ≤ b := by rw [← Real.sqrt_sq ha.le]; exact Real.sqrt_le_sqrt hab2
  have hmv := newtonProfile_sq_sub_le hd ha hab
  rw [hb2', div_pow_mul_eq_rpow ha d] at hmv
  have hba : b - a ≤ K * s := by
    have h1 : (b - a) * (b + a) = b2 - a ^ 2 := by rw [← hb2']; ring
    have h2 : (b - a) * a ≤ (b - a) * (b + a) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h3 : (b - a) * a ≤ K * s * a := by
      calc (b - a) * a ≤ b2 - a ^ 2 := h2.trans h1.le
        _ ≤ K * a * s := hb2
        _ = K * s * a := by ring
    exact le_of_mul_le_mul_right h3 ha
  exact hmv.trans (mul_le_mul_of_nonneg_right hba (by positivity))

/-- Case `s > a`, `d = 2` of Lemma 9.2: if `a² ≤ b² ≤ a² + κ² s²`, then `F(a²) - F(b²) ≤ κ s a^{-1}/σ_2`. -/
theorem newtonProfile_two_sub_le_case_far {a s κ b2 : ℝ} (ha : 0 < a) (hs : 0 ≤ s) (hκ : 0 ≤ κ)
    (hab2 : a ^ 2 ≤ b2) (hb2 : b2 - a ^ 2 ≤ κ ^ 2 * s ^ 2) :
    newtonProfile 2 (a ^ 2) - newtonProfile 2 b2 ≤ κ * s * (a⁻¹ / unitSphereArea 2) := by
  have hσ2 := unitSphereArea_pos (d := 2) (by norm_num)
  have hb2pos : 0 < b2 := lt_of_lt_of_le (by positivity) hab2
  have hdiff : newtonProfile 2 (a ^ 2) - newtonProfile 2 b2 =
      Real.log (b2 / a ^ 2) / (2 * unitSphereArea 2) := by
    rw [newtonProfile_two, Real.log_div hb2pos.ne' (by positivity)]
    ring
  have hratio : b2 / a ^ 2 ≤ 1 + (κ * s / a) ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : (1 + (κ * s / a) ^ 2) * a ^ 2 = a ^ 2 + κ ^ 2 * s ^ 2 := by field_simp
    rw [this]
    linarith
  have hlog : Real.log (b2 / a ^ 2) ≤ 2 * (κ * s / a) :=
    (Real.log_le_log (by positivity) hratio).trans (log_one_add_sq_le (by positivity))
  rw [hdiff]
  calc Real.log (b2 / a ^ 2) / (2 * unitSphereArea 2) ≤ 2 * (κ * s / a) / (2 * unitSphereArea 2) :=
        div_le_div_of_nonneg_right hlog (by positivity)
    _ = κ * s * (a⁻¹ / unitSphereArea 2) := by field_simp

/-- Case `s > a`, `d ≥ 3` of Lemma 9.2: `F(a²) - F(b²) ≤ F(a²) ≤ s a^{1-d}/σ_d` (as `F > 0`). -/
theorem newtonProfile_sub_le_case_far (hd3 : 3 ≤ d) {a s b2 : ℝ} (ha : 0 < a) (hsa : a < s)
    (hab2 : a ^ 2 ≤ b2) :
    newtonProfile d (a ^ 2) - newtonProfile d b2 ≤ s * (a ^ (1 - (d : ℝ)) / unitSphereArea d) := by
  have hσ := unitSphereArea_pos (d := d) (by omega)
  have hb2pos : 0 < b2 := lt_of_lt_of_le (by positivity) hab2
  have hpos := newtonProfile_pos hd3 hb2pos
  have hd2 : d ≠ 2 := by omega
  have hval : newtonProfile d (a ^ 2) = a ^ (2 - (d : ℝ)) / (((d : ℝ) - 2) * unitSphereArea d) := by
    rw [newtonProfile_of_ne_two hd2]
    simp only
    congr 1
    rw [← Real.rpow_natCast a 2, ← Real.rpow_mul ha.le]
    congr 1
    push_cast
    ring
  have hd3' : (1 : ℝ) ≤ (d : ℝ) - 2 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd3
    linarith
  have h2d : a ^ (2 - (d : ℝ)) = a * a ^ (1 - (d : ℝ)) := by
    rw [show (2 : ℝ) - d = 1 + (1 - d) by ring, Real.rpow_add ha, Real.rpow_one]
  have hrpow : 0 < a ^ (1 - (d : ℝ)) := Real.rpow_pos_of_pos ha _
  calc newtonProfile d (a ^ 2) - newtonProfile d b2 ≤ newtonProfile d (a ^ 2) := by linarith
    _ = a ^ (2 - (d : ℝ)) / (((d : ℝ) - 2) * unitSphereArea d) := hval
    _ ≤ a ^ (2 - (d : ℝ)) / unitSphereArea d := by
        refine div_le_div_of_nonneg_left (by positivity) hσ ?_
        nlinarith
    _ = a * (a ^ (1 - (d : ℝ)) / unitSphereArea d) := by rw [h2d]; ring
    _ ≤ s * (a ^ (1 - (d : ℝ)) / unitSphereArea d) :=
        mul_le_mul_of_nonneg_right hsa.le (by positivity)

/-- The algebraic bound `τ m / r² ≤ K₁ · a s` (case `s ≤ a`), `K₁ = 4 (D + 2r)(D + r)/r²`. -/
theorem tau_mul_m_le_near {τ m a s r D : ℝ} (hr : 0 < r) (hD : 0 ≤ D) (hs : 0 ≤ s) (hsa : s ≤ a)
    (hm0 : 0 ≤ m) (hτ : τ ≤ s * (D + 2 * r)) (hm : m ≤ (a + s) * (2 * D + 2 * r)) :
    τ * m / r ^ 2 ≤ 4 * (D + 2 * r) * (D + r) / r ^ 2 * a * s := by
  have h1 : m ≤ 2 * a * (2 * D + 2 * r) := by nlinarith
  have h2 : τ * m ≤ s * (D + 2 * r) * (2 * a * (2 * D + 2 * r)) :=
    mul_le_mul hτ h1 hm0 (by positivity)
  have : 4 * (D + 2 * r) * (D + r) / r ^ 2 * a * s = 4 * (D + 2 * r) * (D + r) * a * s / r ^ 2 := by
    ring
  rw [this]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  nlinarith

/-- The algebraic bound `τ m / r² ≤ K₁ s²` (case `s > a`). -/
theorem tau_mul_m_le_far {τ m a s r D : ℝ} (hr : 0 < r) (hD : 0 ≤ D) (ha : 0 ≤ a) (hsa : a < s)
    (hm0 : 0 ≤ m) (hτ : τ ≤ s * (D + 2 * r)) (hm : m ≤ (a + s) * (2 * D + 2 * r)) :
    τ * m / r ^ 2 ≤ 4 * (D + 2 * r) * (D + r) / r ^ 2 * s ^ 2 := by
  have hs : 0 ≤ s := ha.trans hsa.le
  have h1 : m ≤ 2 * s * (2 * D + 2 * r) := by nlinarith
  have h2 : τ * m ≤ s * (D + 2 * r) * (2 * s * (2 * D + 2 * r)) :=
    mul_le_mul hτ h1 hm0 (by positivity)
  have : 4 * (D + 2 * r) * (D + r) / r ^ 2 * s ^ 2 = 4 * (D + 2 * r) * (D + r) * s ^ 2 / r ^ 2 := by
    ring
  rw [this]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  nlinarith

/-- **Paper Lemma 9.2 under (EB)** (blueprint W5 Lemma 9.2): if the bounded open set `U` satisfies the uniform
exterior ball condition with radius `r`, then `G_U(x,y) ≤ C |x - y|^{1-d} d(x, ∂U)` for `x ≠ y` in `U`, with
`C = C(d, r, diam U)`. -/
theorem domainGreen_le_of_hasExteriorBalls (hd : 2 ≤ d) {U : Set (Euc d)} (hU : IsOpen U)
    (hb : Bornology.IsBounded U) {r : ℝ} (hEB : HasExteriorBalls U r) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
      domainGreen U x y ≤ C * ‖x - y‖ ^ (1 - (d : ℝ)) * infDist x (frontier U) := by
  have hd1 : 1 ≤ d := by omega
  have := nontrivial_euc hd1
  have hr := hEB.pos
  have hσ := unitSphereArea_pos (d := d) hd1
  set D := diam U with hDdef
  have hD0 : 0 ≤ D := diam_nonneg
  set K₁ : ℝ := 4 * (D + 2 * r) * (D + r) / r ^ 2 with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  set κ := Real.sqrt K₁ with hκ
  have hκ0 : 0 ≤ κ := Real.sqrt_nonneg _
  have hκsq : κ ^ 2 = K₁ := Real.sq_sqrt hK₁0
  refine ⟨(K₁ + 1 + κ) / unitSphereArea d, by positivity, fun x hx y hy hxy => ?_⟩
  -- the nearest boundary point and its exterior ball
  have hK : IsCompact (frontier U) :=
    hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hne : (frontier U).Nonempty := by
    rw [nonempty_frontier_iff]
    refine ⟨⟨x, hx⟩, fun h => ?_⟩
    rw [h] at hb
    exact (NormedSpace.unbounded_univ ℝ (Euc d)) hb
  obtain ⟨p, hp, hpx⟩ := hK.exists_infDist_eq_dist hne x
  obtain ⟨q, hpq, hdisj⟩ := hEB.2 p hp
  set s := infDist x (frontier U) with hsdef
  set a := ‖x - y‖ with hadef
  have ha : 0 < a := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have hs0 : 0 ≤ s := infDist_nonneg
  have hsxp : ‖x - p‖ = s := by rw [hpx, dist_eq_norm]
  have hpq' : ‖p - q‖ = r := by rw [← dist_eq_norm]; exact hpq
  -- distances
  have hxq : r < ‖x - q‖ := lt_norm_sub_of_disjoint_ball hU hr hdisj hx
  have hyq : r < ‖y - q‖ := lt_norm_sub_of_disjoint_ball hU hr hdisj hy
  have hxq2 : ‖x - q‖ ≤ s + r := by
    calc ‖x - q‖ = ‖(x - p) + (p - q)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖x - p‖ + ‖p - q‖ := norm_add_le _ _
      _ = s + r := by rw [hsxp, hpq']
  have hyq2 : ‖y - q‖ ≤ a + s + r := by
    calc ‖y - q‖ = ‖(y - x) + (x - q)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖y - x‖ + ‖x - q‖ := norm_add_le _ _
      _ ≤ a + (s + r) := by rw [norm_sub_rev]; linarith
      _ = a + s + r := by ring
  have hsD : s ≤ D := by
    rw [← hsxp, ← dist_eq_norm, hDdef, ← diam_closure]
    exact dist_le_diam_of_mem hb.closure (subset_closure hx) (frontier_subset_closure hp)
  have haD : a ≤ D := by
    rw [hadef, ← dist_eq_norm]; exact dist_le_diam_of_mem hb hx hy
  set τ := ‖x - q‖ ^ 2 - r ^ 2 with hτ
  set m := ‖y - q‖ ^ 2 - r ^ 2 with hm
  have hτ0 : 0 ≤ τ := by nlinarith
  have hm0 : 0 ≤ m := by nlinarith
  have hτle : τ ≤ s * (D + 2 * r) := by nlinarith
  have hmle : m ≤ (a + s) * (2 * D + 2 * r) := by nlinarith
  -- the barrier bound
  have hbar := domainGreen_le_ballGreen_of_disjoint hd hU hb hr hdisj hx hy
  set b2 := ballReflectionSq q r x y with hb2
  have hb2eq : b2 - a ^ 2 = τ * m / r ^ 2 := by
    rw [hb2, ballReflectionSq, hadef, hτ, hm]; ring
  have hab2 : a ^ 2 ≤ b2 := by
    have : 0 ≤ τ * m / r ^ 2 := by positivity
    linarith
  have hG : ballGreen d q r x y = newtonProfile d (a ^ 2) - newtonProfile d b2 := rfl
  rw [hG] at hbar
  have hrpow : 0 < a ^ (1 - (d : ℝ)) := Real.rpow_pos_of_pos ha _
  have hgoal : ∀ c : ℝ, 0 ≤ c → c ≤ K₁ + 1 + κ →
      c * s * (a ^ (1 - (d : ℝ)) / unitSphereArea d) ≤
        (K₁ + 1 + κ) / unitSphereArea d * a ^ (1 - (d : ℝ)) * s := by
    intro c hc0 hc
    have : (K₁ + 1 + κ) / unitSphereArea d * a ^ (1 - (d : ℝ)) * s =
        (K₁ + 1 + κ) * s * (a ^ (1 - (d : ℝ)) / unitSphereArea d) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hs0) (by positivity)
  refine hbar.trans ?_
  by_cases hsa : s ≤ a
  · have h1 := newtonProfile_sub_le_case_near hd ha hab2
      (hb2eq.trans_le (tau_mul_m_le_near hr hD0 hs0 hsa hm0 hτle hmle))
    exact h1.trans (hgoal K₁ hK₁0 (by linarith))
  · rw [not_le] at hsa
    have hfar := tau_mul_m_le_far hr hD0 ha.le hsa hm0 hτle hmle
    rcases Nat.lt_or_ge d 3 with hd3 | hd3
    · have hd2 : d = 2 := by omega
      subst hd2
      have h1 := newtonProfile_two_sub_le_case_far ha hs0 hκ0 hab2
        (hb2eq.trans_le (hfar.trans_eq (by rw [hκsq])))
      have hrp : a ^ (1 - ((2 : ℕ) : ℝ)) = a⁻¹ := by
        rw [show (1 : ℝ) - ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
      rw [← hrp] at h1
      exact h1.trans (hgoal κ hκ0 (by linarith))
    · have h1 := newtonProfile_sub_le_case_far hd3 ha hsa hab2
      have := hgoal 1 zero_le_one (by linarith)
      rw [one_mul] at this
      exact h1.trans this

/-- **Paper Lemma 9.2** (Green function bound on a bounded `C²` domain): `G_U(x,y) ≤ C |x - y|^{1-d} d(x, ∂U)`
for `x ≠ y` in `U`, `C = C(d, U)`. -/
theorem domainGreen_le_of_isBoundedC2Domain (hd : 2 ≤ d) {U : Set (Euc d)} (hU : IsBoundedC2Domain U) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
      domainGreen U x y ≤ C * ‖x - y‖ ^ (1 - (d : ℝ)) * infDist x (frontier U) := by
  obtain ⟨r, hr⟩ := hU.exists_hasExteriorBalls
  exact domainGreen_le_of_hasExteriorBalls hd hU.toIsBoundedDomain.isOpen
    hU.toIsBoundedDomain.isBounded hr

end ParameterizedWalk
