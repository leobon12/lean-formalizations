import MinkowskiContent.Occupation.Potential

/-!
# The sampled resolvent identity and `P_ℓ F_T = F_T − q_T` (blueprint C.11.2, S3)

Source: [MC] §11, proof of Theorem 11.2 ("They satisfy `PF_T = F_T − q_T` and `Ph_δ = h_δ`"); blueprint `blueprint/C.md`
**C.11.2 S3** (K2 (b), H).

* `lintegral_resolvent` (`[0, ∞]`) and `integral_resolvent` (real): the resolvent identity of the sampled Green function,
  `∫_0^∞ e^{−δ²ℓ/2} p⁺_ℓ(y,u) G_{δ,ℓ}(u,z) du = G_{δ,ℓ}(y,z) − e^{−δ²ℓ/2} p⁺_ℓ(y,z)` (Chapman–Kolmogorov K2 (b), MC-1a,
  termwise);
* `killedOpR_gFun`: **`P_ℓ g_T = g_T − q_T` on `(0, ∞)`** (`P_ℓ` the killed drifted semigroup with discount, MC-2's
  `killedOpR`), from the resolvent identity, Fubini, and `P_ℓ h_δ = h_δ` (H);
* `lintegral_potential_eq_tsum`: `∫_0^∞ f(z) e^{Q(z−y)} G_{δ,ℓ}(y,z) dz = Σ_{k ≥ 1} (P_{kℓ} f)(y)` for `f ≥ 0` (used for
  the tail of the martingale, S4d).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warn.classDefReducibility false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open MinkowskiContent.Killed (harmonicH killedDens killedDriftDens resolventR sampledGreenOne sampledGreen
  killedDens_nonneg integrableOn_killedDens_mul_killedDens integral_killedDens_mul_killedDens)
open MinkowskiContent.Filtration
open MinkowskiContent.Chaos (IsParam)

namespace MinkowskiContent.Occupation

/-- The one-step killed kernel `K(y,u) = e^{−δ²ℓ/2} p⁺_ℓ(y,u)`. -/
def stepKer (δ ℓ y u : ℝ) : ℝ := Real.exp (-(δ ^ 2 * ℓ / 2)) * killedDens ℓ y u

theorem stepKer_nonneg (δ ℓ : ℝ) {y u : ℝ} (hy : 0 ≤ y) (hu : 0 ≤ u) : 0 ≤ stepKer δ ℓ y u :=
  mul_nonneg (Real.exp_pos _).le (killedDens_nonneg _ hy hu)

theorem measurable_killedDens_left (t z : ℝ) : Measurable fun u => killedDens t u z :=
  MinkowskiContent.Killed.measurable_killedDens_uncurry.comp
    (measurable_const.prodMk (measurable_id.prodMk measurable_const))

theorem measurable_stepKer (δ ℓ y : ℝ) : Measurable (stepKer δ ℓ y) :=
  measurable_const.mul (MinkowskiContent.Killed.measurable_killedDens ℓ y)

theorem summable_sampledGreenOne {δ ℓ : ℝ} (hδ : 0 < δ) (hℓ : 0 < ℓ) {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    Summable fun n : ℕ => Real.exp (-(δ ^ 2 * ((n + 1) * ℓ) / 2)) * killedDens ((n + 1) * ℓ) y z := by
  have h := (MinkowskiContent.Killed.summable_and_sampledGreen_le hδ hℓ le_rfl hy hz).1
  have e : ∀ n : ℕ, ((n : ℝ) + 1) * ℓ = ℓ + n * ℓ := fun n => by ring
  simp_rw [e]
  exact h

theorem ofReal_sampledGreenOne {δ ℓ : ℝ} (hδ : 0 < δ) (hℓ : 0 < ℓ) {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    ENNReal.ofReal (sampledGreenOne δ ℓ y z) =
      ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(δ ^ 2 * ((n + 1) * ℓ) / 2)) * killedDens ((n + 1) * ℓ) y z) :=
  ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg (Real.exp_pos _).le (killedDens_nonneg _ hy hz))
    (summable_sampledGreenOne hδ hℓ hy hz)

/-- One term of the resolvent identity: `∫_0^∞ K(y,u) e^{−δ²(n+1)ℓ/2} p⁺_{(n+1)ℓ}(u,z) du =
e^{−δ²(n+2)ℓ/2} p⁺_{(n+2)ℓ}(y,z)` (K2 (b)). -/
theorem lintegral_stepKer_mul_term {δ ℓ : ℝ} (hℓ : 0 < ℓ) {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) (n : ℕ) :
    ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (stepKer δ ℓ y u) *
        ENNReal.ofReal (Real.exp (-(δ ^ 2 * ((n + 1) * ℓ) / 2)) * killedDens ((n + 1) * ℓ) u z) =
      ENNReal.ofReal (Real.exp (-(δ ^ 2 * ((((n + 1 : ℕ) : ℝ) + 1) * ℓ) / 2)) *
        killedDens ((((n + 1 : ℕ) : ℝ) + 1) * ℓ) y z) := by
  have hn : 0 < ((n : ℝ) + 1) * ℓ := by positivity
  have hi := (integrableOn_killedDens_mul_killedDens hℓ hn y z).const_mul
    (Real.exp (-(δ ^ 2 * ℓ / 2)) * Real.exp (-(δ ^ 2 * ((n + 1) * ℓ) / 2)))
  have e1 : ∀ u ∈ Ioi (0 : ℝ), ENNReal.ofReal (stepKer δ ℓ y u) *
      ENNReal.ofReal (Real.exp (-(δ ^ 2 * ((n + 1) * ℓ) / 2)) * killedDens ((n + 1) * ℓ) u z) =
      ENNReal.ofReal (Real.exp (-(δ ^ 2 * ℓ / 2)) * Real.exp (-(δ ^ 2 * ((n + 1) * ℓ) / 2)) *
        (killedDens ℓ y u * killedDens ((n + 1) * ℓ) u z)) := by
    intro u hu
    rw [← ENNReal.ofReal_mul (stepKer_nonneg δ ℓ hy (le_of_lt hu)), stepKer]
    congr 1; ring
  rw [setLIntegral_congr_fun measurableSet_Ioi e1, ← ofReal_integral_eq_lintegral_ofReal hi
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => mul_nonneg (by positivity)
      (mul_nonneg (killedDens_nonneg _ hy (le_of_lt hu)) (killedDens_nonneg _ (le_of_lt hu) hz)))),
    integral_const_mul, integral_killedDens_mul_killedDens hℓ hn]
  congr 1
  rw [mul_comm (Real.exp _) (Real.exp _), ← Real.exp_add]
  push_cast
  congr 2
  · ring
  · ring

/-- **The resolvent identity** (`[0, ∞]` form): for `y, z ≥ 0`,
`∫_0^∞ K(y,u) G_{δ,ℓ}(u,z) du + K(y,z) = G_{δ,ℓ}(y,z)`, `K = e^{−δ²ℓ/2} p⁺_ℓ`. -/
theorem lintegral_resolvent {δ ℓ : ℝ} (hδ : 0 < δ) (hℓ : 0 < ℓ) {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (stepKer δ ℓ y u) * ENNReal.ofReal (sampledGreenOne δ ℓ u z)) +
        ENNReal.ofReal (stepKer δ ℓ y z) = ENNReal.ofReal (sampledGreenOne δ ℓ y z) := by
  rw [setLIntegral_congr_fun measurableSet_Ioi fun u hu => by
    rw [ofReal_sampledGreenOne hδ hℓ (le_of_lt hu) hz]]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [lintegral_tsum (f := fun (n : ℕ) u => ENNReal.ofReal (stepKer δ ℓ y u) *
      ENNReal.ofReal (Real.exp (-(δ ^ 2 * ((n + 1) * ℓ) / 2)) * killedDens ((n + 1) * ℓ) u z))
    fun n => ((measurable_stepKer δ ℓ y).ennreal_ofReal.mul
      ((measurable_killedDens_left _ z).const_mul _).ennreal_ofReal).aemeasurable]
  simp_rw [lintegral_stepKer_mul_term hℓ hy hz]
  rw [ofReal_sampledGreenOne hδ hℓ hy hz]
  conv_rhs => rw [tsum_eq_zero_add' ENNReal.summable]
  rw [add_comm]
  congr 1
  simp [stepKer]

theorem measurable_sampledGreenOne_left (δ ℓ z : ℝ) : Measurable fun u => sampledGreenOne δ ℓ u z := by
  unfold sampledGreenOne
  exact Measurable.tsum fun n => measurable_const.mul (measurable_killedDens_left _ z)

theorem measurable_sampledGreenOne_right (δ ℓ y : ℝ) : Measurable fun z => sampledGreenOne δ ℓ y z := by
  unfold sampledGreenOne
  exact Measurable.tsum fun n => measurable_const.mul (MinkowskiContent.Killed.measurable_killedDens _ y)

/-- **The resolvent identity** (real form): for `y, z ≥ 0`, `u ↦ K(y,u) G_{δ,ℓ}(u,z)` is integrable on `(0, ∞)` and
`∫_0^∞ K(y,u) G_{δ,ℓ}(u,z) du = G_{δ,ℓ}(y,z) − K(y,z)`. -/
theorem integral_resolvent {δ ℓ : ℝ} (hδ : 0 < δ) (hℓ : 0 < ℓ) {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    IntegrableOn (fun u => stepKer δ ℓ y u * sampledGreenOne δ ℓ u z) (Ioi 0) ∧
      ∫ u in Ioi (0 : ℝ), stepKer δ ℓ y u * sampledGreenOne δ ℓ u z =
        sampledGreenOne δ ℓ y z - stepKer δ ℓ y z := by
  have h := lintegral_resolvent hδ hℓ hy hz
  have hK0 := stepKer_nonneg δ ℓ hy hz
  have hG0 := sampledGreenOne_nonneg δ ℓ hy hz
  have hnn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ stepKer δ ℓ y u * sampledGreenOne δ ℓ u z := fun u hu =>
    mul_nonneg (stepKer_nonneg δ ℓ hy (le_of_lt hu)) (sampledGreenOne_nonneg δ ℓ (le_of_lt hu) hz)
  have e1 : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (stepKer δ ℓ y u * sampledGreenOne δ ℓ u z) =
      ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (stepKer δ ℓ y u) * ENNReal.ofReal (sampledGreenOne δ ℓ u z) :=
    setLIntegral_congr_fun measurableSet_Ioi fun u hu => ENNReal.ofReal_mul (stepKer_nonneg δ ℓ hy (le_of_lt hu))
  have hfin : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (stepKer δ ℓ y u * sampledGreenOne δ ℓ u z) =
      ENNReal.ofReal (sampledGreenOne δ ℓ y z - stepKer δ ℓ y z) := by
    rw [e1, ENNReal.ofReal_sub _ hK0]
    exact ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top h
  have hle : stepKer δ ℓ y z ≤ sampledGreenOne δ ℓ y z := by
    have : ENNReal.ofReal (stepKer δ ℓ y z) ≤ ENNReal.ofReal (sampledGreenOne δ ℓ y z) := h ▸ le_add_self
    exact (ENNReal.ofReal_le_ofReal_iff hG0).1 this
  have hm : Measurable fun u => stepKer δ ℓ y u * sampledGreenOne δ ℓ u z :=
    (measurable_stepKer δ ℓ y).mul (measurable_sampledGreenOne_left δ ℓ z)
  have hint : IntegrableOn (fun u => stepKer δ ℓ y u * sampledGreenOne δ ℓ u z) (Ioi 0) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hnn)), hfin]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hnn))
    hm.aestronglyMeasurable, hfin, ENNReal.toReal_ofReal (sub_nonneg.2 hle)]

/-- The kernel of `P_ℓ` in terms of the step kernel: `e^{dℓ} p^{Q,+}_ℓ(y,u) = e^{Q(u−y)} K(y,u)`. -/
theorem exp_mul_killedDriftDens_eq_stepKer {d : ℕ} {γ δ Q : ℝ} (hp : IsParam d γ δ Q) (ℓ y u : ℝ) :
    Real.exp (d * ℓ) * killedDriftDens Q ℓ y u = Real.exp (Q * (u - y)) * stepKer δ ℓ y u :=
  MinkowskiContent.Killed.exp_mul_killedDriftDens_eq hp.sq_sub ℓ y u

/-- `u ↦ e^{dℓ} p^{Q,+}_ℓ(y,u)` is integrable on `(0, ∞)` (total mass `≤ e^{dℓ}`). -/
theorem integrableOn_kernel (d : ℕ) (Q : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) {y : ℝ} (hy : 0 ≤ y) : IntegrableOn (fun u => Real.exp (d * ℓ) * killedDriftDens Q ℓ y u) (Ioi 0) := by
  have h := killedOp_eq_lintegral_kernel d Q y hℓ (f := fun _ => (1 : ℝ≥0∞)) measurable_const
  simp only [one_mul] at h
  have hle : killedOp d Q ℓ (fun _ => (1 : ℝ≥0∞)) y ≤ ENNReal.ofReal (Real.exp (d * ℓ)) := by
    rw [killedOp]
    refine mul_le_of_le_one_right' ?_
    simp only [lintegral_const, one_mul]
    rw [Measure.restrict_apply_univ]
    exact prob_le_one
  have hnn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ Real.exp (d * ℓ) * killedDriftDens Q ℓ y u := fun u hu =>
    mul_nonneg (Real.exp_pos _).le (MinkowskiContent.Killed.killedDriftDens_nonneg _ _ hy (le_of_lt hu))
  refine ⟨(measurable_const.mul (MinkowskiContent.Killed.measurable_killedDriftDens Q ℓ y)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hnn)), ← h]
  exact hle.trans_lt ENNReal.ofReal_lt_top

section Step

variable {d : ℕ} {γ δ Q ℓ η A T : ℝ} {q : ℝ → ℝ}

/-- **The one-step identity of the potential** (blueprint C.11.2 S3, "`P_ℓ F_T = F_T − q_T`" with `F_T = q_T + Φ`):
for `y ≥ 0`, `∫_0^∞ e^{dℓ}p^{Q,+}_ℓ(y,z) q(z) dz + ∫_0^∞ e^{dℓ}p^{Q,+}_ℓ(y,u) Φ(u) du = Φ(y)`
(the resolvent identity and Fubini). -/
theorem integral_kernel_add_potFun (hp : IsParam d γ δ Q) (hℓ : 0 < ℓ) (hη : 0 < η) (hqm : Measurable q)
    (hq : ∀ z, Real.exp (γ * z) * |q z| ≤ A * Real.exp (-(η * |z - T|))) {y : ℝ} (hy : 0 ≤ y) :
    (∫ z in Ioi 0, Real.exp (d * ℓ) * killedDriftDens Q ℓ y z * q z) +
        ∫ u in Ioi 0, Real.exp (d * ℓ) * killedDriftDens Q ℓ y u * potFun δ Q ℓ q u = potFun δ Q ℓ q y := by
  have hδ := hp.δ_pos
  have hQ := hp.Q_eq
  have hA : 0 ≤ A := by
    have := (mul_nonneg (Real.exp_pos (γ * 0)).le (abs_nonneg (q 0))).trans (hq 0)
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  set μ := volume.restrict (Ioi (0 : ℝ)) with hμ
  -- the double integrand
  set H : ℝ × ℝ → ℝ := fun p => Real.exp (d * ℓ) * killedDriftDens Q ℓ y p.1 *
    (q p.2 * (Real.exp (Q * (p.2 - p.1)) * sampledGreenOne δ ℓ p.1 p.2)) with hH
  have hHm : Measurable H :=
    (measurable_const.mul ((MinkowskiContent.Killed.measurable_killedDriftDens Q ℓ y).comp measurable_fst)).mul
      (measurable_potFun_integrand δ Q ℓ hqm)
  -- the section in `u` for fixed `z > 0`
  have hsec : ∀ z, 0 < z → ∀ u, 0 < u → H (u, z) =
      q z * Real.exp (Q * (z - y)) * (stepKer δ ℓ y u * sampledGreenOne δ ℓ u z) := by
    intro z _ u _
    simp only [hH]
    rw [exp_mul_killedDriftDens_eq_stepKer hp ℓ y u]
    have : Real.exp (Q * (u - y)) * Real.exp (Q * (z - u)) = Real.exp (Q * (z - y)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [← this]; ring
  have hsecI : ∀ z, 0 < z → Integrable (fun u => H (u, z)) μ ∧
      ∫ u, H (u, z) ∂μ = q z * Real.exp (Q * (z - y)) * (sampledGreenOne δ ℓ y z - stepKer δ ℓ y z) := by
    intro z hz
    obtain ⟨hi, he⟩ := integral_resolvent hδ hℓ hy hz.le
    have hcongr : (fun u => H (u, z)) =ᵐ[μ] fun u =>
        q z * Real.exp (Q * (z - y)) * (stepKer δ ℓ y u * sampledGreenOne δ ℓ u z) :=
      (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => hsec z hz u hu)
    refine ⟨(hi.const_mul _).congr hcongr.symm, ?_⟩
    rw [integral_congr_ae hcongr, integral_const_mul, he]
  -- the norm of the section
  have hsecN : ∀ z, 0 < z → ∫ u, ‖H (u, z)‖ ∂μ =
      |q z| * Real.exp (Q * (z - y)) * (sampledGreenOne δ ℓ y z - stepKer δ ℓ y z) := by
    intro z hz
    obtain ⟨hi, he⟩ := integral_resolvent hδ hℓ hy hz.le
    have hcongr : (fun u => ‖H (u, z)‖) =ᵐ[μ] fun u =>
        |q z| * Real.exp (Q * (z - y)) * (stepKer δ ℓ y u * sampledGreenOne δ ℓ u z) := by
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => ?_)
      simp only
      rw [hsec z hz u hu, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_nonneg (mul_nonneg (stepKer_nonneg δ ℓ hy (le_of_lt hu))
          (sampledGreenOne_nonneg δ ℓ (le_of_lt hu) hz.le))]
    rw [integral_congr_ae hcongr, integral_const_mul, he]
  -- integrability on the product
  have hHi : Integrable H (μ.prod μ) := by
    refine (integrable_prod_iff' hHm.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · exact (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun z hz => (hsecI z hz).1)
    · have hbd : ∀ z ∈ Ioi (0 : ℝ), ‖∫ u, ‖H (u, z)‖ ∂μ‖ ≤
          2 * c1Const δ ℓ * harmonicH γ δ y * (A * Real.exp (-(η * |z - T|))) := by
        intro z hz
        rw [hsecN z hz, Real.norm_eq_abs]
        have hK0 := stepKer_nonneg δ ℓ hy (le_of_lt hz)
        have hG := sampledGreenOne_nonneg δ ℓ hy (le_of_lt hz)
        have hle : stepKer δ ℓ y z ≤ sampledGreenOne δ ℓ y z := by
          have := (integral_resolvent hδ hℓ hy (le_of_lt hz)).2
          have h0 : 0 ≤ ∫ u in Ioi (0 : ℝ), stepKer δ ℓ y u * sampledGreenOne δ ℓ u z :=
            setIntegral_nonneg measurableSet_Ioi fun u hu =>
              mul_nonneg (stepKer_nonneg δ ℓ hy (le_of_lt hu)) (sampledGreenOne_nonneg δ ℓ (le_of_lt hu) (le_of_lt hz))
          linarith
        rw [abs_of_nonneg (by positivity)]
        have h1 := abs_potFun_integrand_le hδ hQ hℓ hq hy (le_of_lt hz) (q := q) (A := A)
        rw [abs_mul, abs_of_nonneg (exp_mul_sampledGreenOne_nonneg δ Q ℓ hy (le_of_lt hz))] at h1
        calc |q z| * Real.exp (Q * (z - y)) * (sampledGreenOne δ ℓ y z - stepKer δ ℓ y z)
            ≤ |q z| * Real.exp (Q * (z - y)) * sampledGreenOne δ ℓ y z := by
              gcongr; linarith
          _ = |q z| * (Real.exp (Q * (z - y)) * sampledGreenOne δ ℓ y z) := by ring
          _ ≤ _ := h1
      have hmaj' : Integrable (fun z => 2 * c1Const δ ℓ * harmonicH γ δ y * (A * Real.exp (-(η * |z - T|)))) μ :=
        ((integrable_exp_neg_abs_sub hη T).const_mul A).const_mul _ |>.integrableOn
      exact hmaj'.mono' (hHm.norm.stronglyMeasurable.integral_prod_left' (μ := μ)).aestronglyMeasurable
        ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hbd))
  -- Fubini
  have hswap := integral_integral_swap (μ := μ) (ν := μ) (f := fun u z => H (u, z)) hHi
  have hL : ∫ u, Real.exp (d * ℓ) * killedDriftDens Q ℓ y u * potFun δ Q ℓ q u ∂μ = ∫ u, ∫ z, H (u, z) ∂μ ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [hH, potFun]
    rw [← integral_const_mul]
  have hR : ∫ z, ∫ u, H (u, z) ∂μ ∂μ =
      ∫ z, q z * Real.exp (Q * (z - y)) * (sampledGreenOne δ ℓ y z - stepKer δ ℓ y z) ∂μ :=
    integral_congr_ae ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun z hz => (hsecI z hz).2))
  -- the first term
  have hK : ∫ z, Real.exp (d * ℓ) * killedDriftDens Q ℓ y z * q z ∂μ =
      ∫ z, q z * Real.exp (Q * (z - y)) * stepKer δ ℓ y z ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    rw [exp_mul_killedDriftDens_eq_stepKer hp ℓ y z]; ring
  -- domination of the two `z`-integrands by `2C₁ h_δ(y) A e^{−η|z−T|}`
  have hdom : ∀ z ∈ Ioi (0 : ℝ), ∀ c, 0 ≤ c → c ≤ sampledGreenOne δ ℓ y z →
      ‖q z * Real.exp (Q * (z - y)) * c‖ ≤ 2 * c1Const δ ℓ * harmonicH γ δ y * (A * Real.exp (-(η * |z - T|))) := by
    intro z hz c hc0 hcG
    have h1 := abs_potFun_integrand_le hδ hQ hℓ hq hy (le_of_lt hz) (q := q) (A := A)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hc0]
    refine le_trans ?_ h1
    rw [abs_mul, abs_of_nonneg (exp_mul_sampledGreenOne_nonneg δ Q ℓ hy (le_of_lt hz))]
    calc |q z| * Real.exp (Q * (z - y)) * c ≤ |q z| * Real.exp (Q * (z - y)) * sampledGreenOne δ ℓ y z := by
          gcongr
      _ = |q z| * (Real.exp (Q * (z - y)) * sampledGreenOne δ ℓ y z) := by ring
  have hmaj : Integrable (fun z => 2 * c1Const δ ℓ * harmonicH γ δ y * (A * Real.exp (-(η * |z - T|)))) μ :=
    ((integrable_exp_neg_abs_sub hη T).const_mul A).const_mul _ |>.integrableOn
  have hKG : ∀ z ∈ Ioi (0 : ℝ), stepKer δ ℓ y z ≤ sampledGreenOne δ ℓ y z := by
    intro z hz
    have := (integral_resolvent hδ hℓ hy (le_of_lt hz)).2
    have h0 : 0 ≤ ∫ u in Ioi (0 : ℝ), stepKer δ ℓ y u * sampledGreenOne δ ℓ u z :=
      setIntegral_nonneg measurableSet_Ioi fun u hu =>
        mul_nonneg (stepKer_nonneg δ ℓ hy (le_of_lt hu)) (sampledGreenOne_nonneg δ ℓ (le_of_lt hu) (le_of_lt hz))
    linarith
  have hqe : Measurable fun z => q z * Real.exp (Q * (z - y)) :=
    hqm.mul (Real.measurable_exp.comp (measurable_const.mul (measurable_id.sub_const y)))
  have hi1 : Integrable (fun z => q z * Real.exp (Q * (z - y)) * stepKer δ ℓ y z) μ :=
    hmaj.mono' (hqe.mul (measurable_stepKer δ ℓ y)).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun z hz =>
        hdom z hz _ (stepKer_nonneg δ ℓ hy (le_of_lt hz)) (hKG z hz)))
  have hi2 : Integrable (fun z => q z * Real.exp (Q * (z - y)) *
      (sampledGreenOne δ ℓ y z - stepKer δ ℓ y z)) μ :=
    hmaj.mono' (hqe.mul ((measurable_sampledGreenOne_right δ ℓ y).sub
        (measurable_stepKer δ ℓ y))).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun z hz =>
        hdom z hz _ (sub_nonneg.2 (hKG z hz)) (sub_le_self _ (stepKer_nonneg δ ℓ hy (le_of_lt hz)))))
  rw [hK, hL, hswap, hR, ← integral_add hi1 hi2, potFun]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  ring

end Step

/-- **`P_ℓ g_T = g_T − q_T` on `(0, ∞)`** (blueprint C.11.2 S3: `P_ℓ F_T = F_T − q_T` and `P_ℓ h_δ = h_δ`), for the bounded
version `g_T = 1{y>0}(q_T + Φ − c_m h_δ)`. -/
theorem killedOpR_gFun {d : ℕ} {γ δ Q ℓ η A : ℝ} (hp : IsParam d γ δ Q) (hℓ : 0 < ℓ) (hη : 0 < η) {m : ℝ → ℝ}
    (hm : Measurable m) (hmA : ∀ u, |m u| ≤ A * Real.exp (-(γ * u) - η * |u|)) (T : ℝ) {y : ℝ} (hy : 0 < y) :
    killedOpR d Q ℓ (gFun γ δ Q ℓ T m) y = gFun γ δ Q ℓ T m y - qFun γ T m y := by
  have hγ := hp.γ_pos
  have hδ := hp.δ_pos
  have hQ := hp.Q_eq
  have hA := nonneg_of_envelope hmA
  set μ := volume.restrict (Ioi (0 : ℝ)) with hμ
  set q := qFun γ T m with hqdef
  set Φ := potFun δ Q ℓ q with hΦ
  set c := mConst γ ℓ m with hc
  set K' : ℝ → ℝ := fun z => Real.exp (d * ℓ) * killedDriftDens Q ℓ y z with hK'
  have hqm : Measurable q := measurable_qFun γ T hm
  have hq := exp_mul_abs_qFun_le (T := T) hmA
  have hK'i : Integrable K' μ := integrableOn_kernel d Q hℓ hy.le
  have hi1 : Integrable (fun z => K' z * q z) μ :=
    hK'i.mul_bdd (c := A) hqm.aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact abs_qFun_le_const hγ.le hη.le hmA z)
  have hΦb : ∀ z ∈ Ioi (0 : ℝ), ‖Φ z‖ ≤ 4 * c1Const δ ℓ / η * A * (1 / (2 * δ)) := by
    intro z hz
    rw [Real.norm_eq_abs]
    refine (abs_potFun_le hδ hQ hℓ hη hq (le_of_lt hz)).trans (mul_le_mul_of_nonneg_left ?_ ?_)
    · refine (MinkowskiContent.Killed.harmonicH_le_exp_div γ hδ z).trans (div_le_div_of_nonneg_right ?_
        (by positivity))
      rw [Real.exp_le_one_iff]; nlinarith [mem_Ioi.1 hz]
    · have := c1Const_nonneg δ hℓ; positivity
  have hi2 : Integrable (fun z => K' z * Φ z) μ :=
    hK'i.mul_bdd (measurable_potFun δ Q ℓ hqm).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hΦb))
  have hi3 : Integrable (fun z => harmonicH γ δ z * K' z) μ :=
    MinkowskiContent.Killed.integrableOn_harmonicH_mul_killedDriftDens hδ hQ hp.hd hℓ y
  have hcongr : ∀ z ∈ Ioi (0 : ℝ), Real.exp (d * ℓ) * killedDriftDens Q ℓ y z * gFun γ δ Q ℓ T m z =
      K' z * q z + K' z * Φ z - c * (harmonicH γ δ z * K' z) := by
    intro z hz
    rw [gFun_of_pos γ δ Q ℓ T m hz]
    simp only [hK']
    ring
  have e1 : ∫ z in Ioi 0, (K' z * q z + K' z * Φ z - c * (harmonicH γ δ z * K' z)) =
      (∫ z in Ioi 0, (K' z * q z + K' z * Φ z)) - ∫ z in Ioi 0, c * (harmonicH γ δ z * K' z) :=
    integral_sub (hi1.add hi2) (hi3.const_mul c)
  have e2 : ∫ z in Ioi 0, (K' z * q z + K' z * Φ z) = (∫ z in Ioi 0, K' z * q z) + ∫ z in Ioi 0, K' z * Φ z :=
    integral_add hi1 hi2
  have e3 : ∫ z in Ioi 0, c * (harmonicH γ δ z * K' z) = c * harmonicH γ δ y := by
    rw [integral_const_mul, MinkowskiContent.Killed.integral_harmonicH_mul_killedDriftDens hδ hQ hp.hd hℓ y]
  have h := integral_kernel_add_potFun hp hℓ hη hqm hq hy.le (T := T) (A := A)
  rw [killedOpR_eq_integral_kernel d Q hy.le hℓ (measurable_gFun γ δ Q ℓ T hm), setIntegral_congr_fun
    measurableSet_Ioi hcongr, e1, e2, e3, gFun_of_pos γ δ Q ℓ T m hy]
  simp only [hK'] at h ⊢
  linarith [h]

/-- **The potential as a sum over generations** (`[0, ∞]` form): for `y ≥ 0` and Borel `f ≥ 0`,
`∫_0^∞ f(z) e^{Q(z−y)} G_{δ,ℓ}(y,z) dz = Σ_{k ≥ 0} (P_{(k+1)ℓ} f)(y)`. -/
theorem lintegral_potential_eq_tsum {d : ℕ} {γ δ Q : ℝ} (hp : IsParam d γ δ Q) {ℓ : ℝ} (hℓ : 0 < ℓ) {y : ℝ}
    (hy : 0 ≤ y) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z in Ioi 0, f z * ENNReal.ofReal (Real.exp (Q * (z - y)) * sampledGreenOne δ ℓ y z) =
      ∑' k : ℕ, killedOp d Q ((k + 1) * ℓ) f y := by
  have hδ := hp.δ_pos
  have hk : ∀ k : ℕ, 0 < ((k : ℝ) + 1) * ℓ := fun k => by positivity
  simp_rw [killedOp_eq_lintegral_kernel d Q y (hk _) hf]
  rw [← lintegral_tsum (f := fun (k : ℕ) z => f z * ENNReal.ofReal (Real.exp (d * ((k + 1) * ℓ)) *
      killedDriftDens Q ((k + 1) * ℓ) y z)) fun k => (hf.mul ((MinkowskiContent.Killed.measurable_killedDriftDens
        Q _ y).const_mul _).ennreal_ofReal).aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
  rw [ENNReal.tsum_mul_left]
  congr 1
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ofReal_sampledGreenOne hδ hℓ hy (le_of_lt hz),
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [exp_mul_killedDriftDens_eq_stepKer hp, ENNReal.ofReal_mul (Real.exp_pos _).le, stepKer,
    ENNReal.ofReal_mul (Real.exp_pos (Q * (z - y))).le,
    ENNReal.ofReal_mul (Real.exp_pos (-(δ ^ 2 * ((k + 1) * ℓ) / 2))).le]

end MinkowskiContent.Occupation
