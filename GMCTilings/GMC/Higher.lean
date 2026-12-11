import GMCTilings.GMC.Limit

/-!
# Lemma 3.A(a): integer moments of ball masses

`E[μ^δ(U)^k] ≤ C ϱ^{kd - β² k(k-1)/2}` for `U = B̄(z, ϱ)`, uniformly in `δ`, by integrating out one point at a time. The proof differs from T1's: the recursion
`F_{k+1}(x₁..x_j) = ∫_U F_k(v, x₁..x_j) dv` needs only `(k-1) β² < d`, where T1 asks `β² k(k-1)/2 < d`, and it avoids integrals over `(ℝ^d)^k`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal

namespace GMCTilings

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d}

/-- `ψ = ∑ᵢ ρ_δ(xᵢ - ·)`. -/
noncomputable def psiSum (δ : ℝ) {j : ℕ} (x : Fin j → Rd d) : TestRd d := ∑ i, mollTest δ (x i)

theorem apply_psiSum (g : DistRd d) (δ : ℝ) {j : ℕ} (x : Fin j → Rd d) : g (psiSum δ x) = ∑ i, g (mollTest δ (x i)) := by
  unfold psiSum
  rw [map_sum]

theorem psiSum_cons (δ : ℝ) {j : ℕ} (v : Rd d) (x : Fin j → Rd d) :
    psiSum δ (Fin.cons v x : Fin (j + 1) → Rd d) = mollTest δ v + psiSum δ x := by
  unfold psiSum
  rw [Fin.sum_univ_succ]
  simp

theorem IsCovField.covBil_psiSum_right (hh : IsCovField h P) (φ : TestRd d) (δ : ℝ) {j : ℕ} (x : Fin j → Rd d) :
    covBil φ (psiSum δ x) = ∑ i, covBil φ (mollTest δ (x i)) := by
  have := hh.isProb
  simp_rw [← hh.cov]
  have e : (fun ω => h ω (psiSum δ x)) = fun ω => ∑ i, h ω (mollTest δ (x i)) := by
    funext ω
    exact apply_psiSum _ _ _
  rw [e]
  exact covariance_fun_sum_right (fun i => hh.memLp_apply _) (hh.memLp_apply φ)

/-- `exp(∑ tᵢ) ≤ 1 + ∑ exp(j tᵢ)`. -/
theorem exp_sum_le_one_add {j : ℕ} (t : Fin j → ℝ) :
    Real.exp (∑ i, t i) ≤ 1 + ∑ i, Real.exp ((j : ℝ) * t i) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · have hne : (Finset.univ : Finset (Fin j)).Nonempty := ⟨⟨0, hj⟩, Finset.mem_univ _⟩
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ t hne
    have h1 : ∑ i, t i ≤ (j : ℝ) * t i₀ := by
      calc ∑ i, t i ≤ ∑ _i : Fin j, t i₀ := Finset.sum_le_sum fun i hi => hi₀ i hi
        _ = _ := by simp
    have h2 : Real.exp ((j : ℝ) * t i₀) ≤ ∑ i, Real.exp ((j : ℝ) * t i) :=
      Finset.single_le_sum (f := fun i => Real.exp ((j : ℝ) * t i)) (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ i₀)
    have := Real.exp_le_exp.2 h1
    linarith

/-- The constant of the covariance of two mollifiers: `Cov ≤ -log|x-y| + c` on bounded sets. -/
noncomputable def cCov (d : ℕ) (R : ℝ) : ℝ :=
  cPotUp d + Real.log 2 + 2 * (2 ^ d + Real.log (R + 2)) + |kappaSphere d|

/-- **Lemma 4.0(a), upper bound for the full covariance.** -/
theorem covBil_mollTest_le (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {R : ℝ} {x y : Rd d} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R)
    (hxy : x ≠ y) : covBil (mollTest δ x) (mollTest δ y) ≤ -Real.log ‖x - y‖ + cCov d R := by
  have hd1 : 1 ≤ d := by omega
  have hr : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  rw [covBil_mollTest hδ hδ]
  have h1 := logCovRd_mollTest_le hd1 hδ x y
  have h2 := abs_le.1 (abs_sphA_mollTest_le hd hδ hδ1 x)
  have h3 := abs_le.1 (abs_sphA_mollTest_le hd hδ hδ1 y)
  have hxl : Real.log (‖x‖ + 2) ≤ Real.log (R + 2) := Real.log_le_log (by positivity) (by linarith)
  have hyl : Real.log (‖y‖ + 2) ≤ Real.log (R + 2) := Real.log_le_log (by positivity) (by linarith)
  have h4 : Real.log ‖x - y‖ ≤ Real.log (max ‖x - y‖ δ) := Real.log_le_log hr (le_max_left _ _)
  have h5 := le_abs_self (kappaSphere d)
  unfold cCov
  linarith [h2.1, h3.1]

/-- The mass at scale `δ`. -/
theorem gmcApprox_apply (β : ℝ) (g : DistRd d) (δ : ℝ) {U : Set (Rd d)} (hU : MeasurableSet U) :
    gmcApprox β g δ U = ∫⁻ v in U, ENNReal.ofReal (gmcDens β g δ v) := by
  rw [gmcApprox_eq, withDensity_apply _ hU]

theorem IsCovField.measurable_mass (hh : IsCovField h P) (β : ℝ) {δ : ℝ} (hδ : 0 < δ) {U : Set (Rd d)} (hU : MeasurableSet U) :
    Measurable fun ω => gmcApprox β (h ω) δ U := by
  simp_rw [gmcApprox_apply β _ δ hU]
  exact ((hh.measurable_gmcDens β hδ).ennreal_ofReal).lintegral_prod_right'

/-- The recursion of the moments: integrating out one point. -/
theorem IsCovField.lintegral_mass_succ (hh : IsCovField h P) (β : ℝ) {δ : ℝ} (hδ : 0 < δ) {U : Set (Rd d)} (hU : MeasurableSet U)
    (k : ℕ) {j : ℕ} (x : Fin j → Rd d) :
    ∫⁻ ω, gmcApprox β (h ω) δ U ^ (k + 1) * ENNReal.ofReal (Real.exp (β * h ω (psiSum δ x))) ∂P =
      ∫⁻ v in U, ENNReal.ofReal (gmcConst d β * δ ^ (β ^ 2 / 2)) *
        ∫⁻ ω, gmcApprox β (h ω) δ U ^ k *
          ENNReal.ofReal (Real.exp (β * h ω (psiSum δ (Fin.cons v x : Fin (j + 1) → Rd d)))) ∂P := by
  have := hh.isProb
  have hc0 : 0 ≤ gmcConst d β * δ ^ (β ^ 2 / 2) := by
    have := gmcConst_pos d β
    positivity
  have hmM := hh.measurable_mass β hδ hU
  have hmE : Measurable fun ω => ENNReal.ofReal (Real.exp (β * h ω (psiSum δ x))) :=
    (((hh.measurable_apply _).const_mul β).exp).ennreal_ofReal
  have hmD := (hh.measurable_gmcDens β hδ).ennreal_ofReal
  -- the integrand as a double integral
  have e1 : ∀ ω, gmcApprox β (h ω) δ U ^ (k + 1) * ENNReal.ofReal (Real.exp (β * h ω (psiSum δ x))) =
      ∫⁻ v in U, gmcApprox β (h ω) δ U ^ k * ENNReal.ofReal (Real.exp (β * h ω (psiSum δ x))) *
        ENNReal.ofReal (gmcDens β (h ω) δ v) := by
    intro ω
    have hD : AEMeasurable (fun v => ENNReal.ofReal (gmcDens β (h ω) δ v)) (volume.restrict U) :=
      (continuous_gmcDens β _ hδ).measurable.ennreal_ofReal.aemeasurable
    rw [lintegral_const_mul'' _ hD, ← gmcApprox_apply β _ δ hU, pow_succ]
    ring
  simp_rw [e1]
  have hjoint : AEMeasurable (Function.uncurry fun ω v => gmcApprox β (h ω) δ U ^ k *
      ENNReal.ofReal (Real.exp (β * h ω (psiSum δ x))) * ENNReal.ofReal (gmcDens β (h ω) δ v))
      (P.prod (volume.restrict U)) := by
    refine Measurable.aemeasurable ?_
    exact (((hmM.comp measurable_fst).pow_const k).mul (hmE.comp measurable_fst)).mul hmD
  rw [lintegral_lintegral_swap hjoint]
  refine lintegral_congr fun v => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ω => ?_
  have e2 : ENNReal.ofReal (Real.exp (β * h ω (psiSum δ x))) * ENNReal.ofReal (gmcDens β (h ω) δ v) =
      ENNReal.ofReal (gmcConst d β * δ ^ (β ^ 2 / 2)) *
        ENNReal.ofReal (Real.exp (β * h ω (psiSum δ (Fin.cons v x : Fin (j + 1) → Rd d)))) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul hc0]
    congr 1
    rw [psiSum_cons, map_add, mul_add, Real.exp_add]
    unfold gmcDens mollField
    ring
  rw [mul_assoc, e2]
  ring

/-- The constant of one step of the recursion. -/
noncomputable def cStep (d : ℕ) (β R : ℝ) (j : ℕ) : ℝ :=
  Real.exp (β ^ 2 * kappaSphere d + β ^ 2 * (2 ^ d + Real.log (R + 2))) *
    (vd d + (j : ℝ) * Real.exp ((j : ℝ) * β ^ 2 * cCov d R) * 2 ^ d * cBall d ((j : ℝ) * β ^ 2))

theorem cStep_nonneg (d : ℕ) (β R : ℝ) (j : ℕ) : 0 ≤ cStep d β R j := by
  have := vd_nonneg d
  have := cBall_nonneg d ((j : ℝ) * β ^ 2)
  unfold cStep
  positivity

/-- The product of the constants. -/
noncomputable def kK (d : ℕ) (β R : ℝ) : ℕ → ℕ → ℝ
  | _, 0 => 1
  | j, k + 1 => cStep d β R j * kK d β R (j + 1) k

theorem kK_nonneg (d : ℕ) (β R : ℝ) (k : ℕ) : ∀ j, 0 ≤ kK d β R j k := by
  induction k with
  | zero => intro j; simp [kK]
  | succ k ih =>
    intro j
    simp only [kK]
    exact mul_nonneg (cStep_nonneg d β R j) (ih _)

/-- The exponent of the recursion, for `j` frozen points. -/
noncomputable def eE (d : ℕ) (β : ℝ) (j k : ℕ) : ℝ := (k : ℝ) * d - β ^ 2 * ((j : ℝ) * k + (k : ℝ) * ((k : ℝ) - 1) / 2)

theorem eE_succ (d : ℕ) (β : ℝ) (j k : ℕ) : eE d β j (k + 1) = ((d : ℝ) - (j : ℝ) * β ^ 2) + eE d β (j + 1) k := by
  unfold eE
  push_cast
  ring

/-- One step of the integral. -/
theorem integral_step_le (hd : 2 ≤ d) {β R ϱ : ℝ} {z : Rd d} (hϱ : 0 < ϱ) (hϱ1 : ϱ ≤ 1) {j : ℕ} (hj : (j : ℝ) * β ^ 2 < d)
    (x : Fin j → Rd d) (hx : ∀ i, x i ∈ closedBall z ϱ) :
    (IntegrableOn (fun v : Rd d => 1 + ∑ i, Real.exp ((j : ℝ) * β ^ 2 * cCov d R) * rz ((j : ℝ) * β ^ 2) (v - x i)) (closedBall z ϱ)) ∧
    ∫ v in closedBall z ϱ, (1 + ∑ i, Real.exp ((j : ℝ) * β ^ 2 * cCov d R) * rz ((j : ℝ) * β ^ 2) (v - x i)) ≤
      (vd d + (j : ℝ) * Real.exp ((j : ℝ) * β ^ 2 * cCov d R) * 2 ^ d * cBall d ((j : ℝ) * β ^ 2)) *
        ϱ ^ ((d : ℝ) - (j : ℝ) * β ^ 2) := by
  have hd1 : 1 ≤ d := by omega
  set κ := (j : ℝ) * β ^ 2 with hκ
  have hκ0 : 0 ≤ κ := by positivity
  set E := Real.exp (κ * cCov d R) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hp : 0 ≤ (d : ℝ) - κ := by linarith
  have hbi : ∀ i, IntegrableOn (fun v => rz κ (v - x i)) (closedBall z ϱ) ∧
      ∫ v in closedBall z ϱ, rz κ (v - x i) ≤ (2 * ϱ) ^ ((d : ℝ) - κ) * cBall d κ := fun i =>
    integral_ball_rz_sub_le hd1 hj hϱ (by
      have := hx i
      rwa [mem_closedBall, dist_eq_norm] at this)
  have hone : IntegrableOn (fun _ : Rd d => (1 : ℝ)) (closedBall z ϱ) :=
    integrableOn_const (hs := (isCompact_closedBall z ϱ).measure_lt_top.ne)
  have hsum : IntegrableOn (fun v => ∑ i, E * rz κ (v - x i)) (closedBall z ϱ) :=
    integrable_finsetSum _ fun i _ => (hbi i).1.const_mul E
  refine ⟨hone.add hsum, ?_⟩
  have hvol : ∫ _v in closedBall z ϱ, (1 : ℝ) = ϱ ^ d * vd d := by
    rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Measure.addHaar_closedBall _ _ hϱ.le, finrank_rd,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    rfl
  rw [integral_add hone hsum, hvol, integral_finsetSum _ fun i _ => (hbi i).1.const_mul E]
  have hpow1 : ϱ ^ d ≤ ϱ ^ ((d : ℝ) - κ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hϱ hϱ1 (by linarith)
  have h2 : (2 * ϱ) ^ ((d : ℝ) - κ) ≤ 2 ^ d * ϱ ^ ((d : ℝ) - κ) := by
    rw [Real.mul_rpow (by norm_num) hϱ.le]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hϱ.le _)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hcB := cBall_nonneg d κ
  have h3 : ∑ i : Fin j, ∫ v in closedBall z ϱ, E * rz κ (v - x i) ≤
      (j : ℝ) * (E * (2 ^ d * ϱ ^ ((d : ℝ) - κ) * cBall d κ)) := by
    calc ∑ i : Fin j, ∫ v in closedBall z ϱ, E * rz κ (v - x i) ≤ ∑ _i : Fin j, E * (2 ^ d * ϱ ^ ((d : ℝ) - κ) * cBall d κ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [integral_const_mul]
          refine mul_le_mul_of_nonneg_left ((hbi i).2.trans ?_) hE0.le
          exact mul_le_mul_of_nonneg_right h2 hcB
      _ = _ := by simp
  have hv := vd_nonneg d
  calc ϱ ^ d * vd d + ∑ i : Fin j, ∫ v in closedBall z ϱ, E * rz κ (v - x i)
      ≤ ϱ ^ ((d : ℝ) - κ) * vd d + (j : ℝ) * (E * (2 ^ d * ϱ ^ ((d : ℝ) - κ) * cBall d κ)) :=
        add_le_add (mul_le_mul_of_nonneg_right hpow1 hv) h3
    _ = _ := by ring

/-- **The moments at scale `δ`, with frozen points.** -/
theorem IsCovField.lintegral_mass_pow_le_aux (hd : 2 ≤ d) (hh : IsCovField h P) (β : ℝ) {R ϱ : ℝ} {z : Rd d} (hϱ : 0 < ϱ)
    (hϱ1 : ϱ ≤ 1) (hzR : closedBall z ϱ ⊆ closedBall 0 R) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (k : ℕ) :
    ∀ (j : ℕ) (x : Fin j → Rd d), (∀ i, x i ∈ closedBall z ϱ) → ((j : ℝ) + k) * β ^ 2 < d →
      ∫⁻ ω, gmcApprox β (h ω) δ (closedBall z ϱ) ^ k * ENNReal.ofReal (Real.exp (β * h ω (psiSum δ x))) ∂P ≤
        ENNReal.ofReal (Real.exp (β ^ 2 * covBil (psiSum δ x) (psiSum δ x) / 2) * (kK d β R j k * ϱ ^ eE d β j k)) := by
  have hd1 : 1 ≤ d := by omega
  have := hh.isProb
  have hU : MeasurableSet (closedBall z ϱ) := measurableSet_closedBall
  have hβ0 : 0 ≤ β ^ 2 := sq_nonneg β
  induction k with
  | zero =>
    intro j x _ _
    simp only [pow_zero, one_mul]
    rw [← ofReal_integral_eq_lintegral_ofReal (hh.integrable_exp_apply _ β) (ae_of_all _ fun _ => (Real.exp_pos _).le),
      hh.integral_exp_apply]
    simp [kK, eE]
  | succ k ih =>
    intro j x hx hjk
    have hjk' : ((j + 1 : ℕ) : ℝ) + k = (j : ℝ) + (k + 1 : ℕ) := by
      push_cast
      ring
    rw [hh.lintegral_mass_succ β hδ hU]
    set ψ := psiSum δ x with hψ
    set κ := (j : ℝ) * β ^ 2 with hκ
    have hjd : κ < d := by
      have : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * β ^ 2 := by positivity
      have e : ((j : ℝ) + (k + 1 : ℕ)) * β ^ 2 = κ + ((k + 1 : ℕ) : ℝ) * β ^ 2 := by rw [hκ]; ring
      rw [e] at hjk
      linarith
    set G := kK d β R (j + 1) k * ϱ ^ eE d β (j + 1) k with hG
    have hG0 : 0 ≤ G := mul_nonneg (kK_nonneg _ _ _ _ _) (Real.rpow_nonneg hϱ.le _)
    set Cn := Real.exp (β ^ 2 * kappaSphere d + β ^ 2 * (2 ^ d + Real.log (R + 2))) with hCn
    set E := Real.exp (κ * cCov d R) with hE
    set A := Real.exp (β ^ 2 * covBil ψ ψ / 2) * Cn * G with hA
    have hA0 : 0 ≤ A := by positivity
    have hc0 : 0 ≤ gmcConst d β * δ ^ (β ^ 2 / 2) := by
      have := gmcConst_pos d β
      positivity
    -- the integrand
    have hle : ∀ᵐ v ∂(volume.restrict (closedBall z ϱ)), ENNReal.ofReal (gmcConst d β * δ ^ (β ^ 2 / 2)) *
        ∫⁻ ω, gmcApprox β (h ω) δ (closedBall z ϱ) ^ k *
          ENNReal.ofReal (Real.exp (β * h ω (psiSum δ (Fin.cons v x : Fin (j + 1) → Rd d)))) ∂P ≤
        ENNReal.ofReal (A * (1 + ∑ i, E * rz κ (v - x i))) := by
      have hne : ∀ᵐ v : Rd d, ∀ i, v ≠ x i := ae_all_iff.2 fun i => ae_ne_point hd1 (x i)
      filter_upwards [ae_restrict_mem hU, ae_restrict_of_ae hne] with v hv hvne
      have hxc : ∀ i, (Fin.cons v x : Fin (j + 1) → Rd d) i ∈ closedBall z ϱ := by
        intro i
        refine Fin.cases ?_ (fun i => ?_) i
        · simpa using hv
        · simpa using hx i
      have h1 := ih (j + 1) (Fin.cons v x) hxc (by rw [hjk']; exact hjk)
      rw [psiSum_cons] at h1
      rw [psiSum_cons]
      refine (mul_le_mul_right h1 _).trans ?_
      rw [← ENNReal.ofReal_mul hc0]
      refine ENNReal.ofReal_le_ofReal ?_
      -- algebra of the exponent
      have hcov : covBil (mollTest δ v + ψ) (mollTest δ v + ψ) =
          covBil (mollTest δ v) (mollTest δ v) + 2 * ∑ i, covBil (mollTest δ v) (mollTest δ (x i)) + covBil ψ ψ := by
        rw [hh.covBil_add_add, hψ, hh.covBil_psiSum_right]
      have hnn : gmcConst d β * δ ^ (β ^ 2 / 2) * Real.exp (β ^ 2 * covBil (mollTest δ v) (mollTest δ v) / 2) = nnK β δ v := by
        rw [covBil_mollTest_self hd1 hδ]
        unfold gmcConst nnK
        rw [Real.rpow_def_of_pos hδ, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      have hexp : gmcConst d β * δ ^ (β ^ 2 / 2) * (Real.exp (β ^ 2 * covBil (mollTest δ v + ψ) (mollTest δ v + ψ) / 2) * G) =
          nnK β δ v * Real.exp (∑ i, β ^ 2 * covBil (mollTest δ v) (mollTest δ (x i))) *
            (Real.exp (β ^ 2 * covBil ψ ψ / 2) * G) := by
        have e5 : β ^ 2 * (covBil (mollTest δ v) (mollTest δ v) + 2 * ∑ i, covBil (mollTest δ v) (mollTest δ (x i)) + covBil ψ ψ) / 2 =
            β ^ 2 * covBil (mollTest δ v) (mollTest δ v) / 2 + β ^ 2 * ∑ i, covBil (mollTest δ v) (mollTest δ (x i)) +
              β ^ 2 * covBil ψ ψ / 2 := by ring
        rw [← Finset.mul_sum, ← hnn, hcov, e5, Real.exp_add, Real.exp_add]
        ring
      rw [hexp]
      have hvR : ‖v‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hzR hv
      have hn := nnK_le hd β hδ hδ1 hvR
      have hsum := exp_sum_le_one_add (fun i => β ^ 2 * covBil (mollTest δ v) (mollTest δ (x i)))
      have hterm : ∀ i, Real.exp ((j : ℝ) * (β ^ 2 * covBil (mollTest δ v) (mollTest δ (x i)))) ≤ E * rz κ (v - x i) := by
        intro i
        have hxiR : ‖x i‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hzR (hx i)
        have hc := covBil_mollTest_le hd hδ hδ1 hvR hxiR (hvne i)
        have hr : 0 < ‖v - x i‖ := norm_pos_iff.2 (sub_ne_zero.2 (hvne i))
        have hκ0 : 0 ≤ κ := by positivity
        have h3 : (j : ℝ) * (β ^ 2 * covBil (mollTest δ v) (mollTest δ (x i))) ≤ κ * cCov d R + Real.log ‖v - x i‖ * (-κ) := by
          have := mul_le_mul_of_nonneg_left hc hκ0
          rw [hκ] at this ⊢
          nlinarith
        refine (Real.exp_le_exp.2 h3).trans (le_of_eq ?_)
        rw [Real.exp_add]
        unfold rz
        rw [Real.rpow_def_of_pos hr]
      have hsum2 : Real.exp (∑ i, β ^ 2 * covBil (mollTest δ v) (mollTest δ (x i))) ≤ 1 + ∑ i, E * rz κ (v - x i) :=
        hsum.trans (add_le_add_right (Finset.sum_le_sum fun i _ => hterm i) _)
      have hI0 : 0 ≤ 1 + ∑ i, E * rz κ (v - x i) := (Real.exp_pos _).le.trans hsum2
      calc nnK β δ v * Real.exp (∑ i, β ^ 2 * covBil (mollTest δ v) (mollTest δ (x i))) *
            (Real.exp (β ^ 2 * covBil ψ ψ / 2) * G)
          ≤ Cn * (1 + ∑ i, E * rz κ (v - x i)) * (Real.exp (β ^ 2 * covBil ψ ψ / 2) * G) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hn hsum2 (Real.exp_pos _).le (Real.exp_pos _).le) (by positivity)
        _ = _ := by
            rw [hA]
            ring
    refine (lintegral_mono_ae hle).trans ?_
    obtain ⟨hint, hval⟩ := integral_step_le (β := β) (R := R) hd hϱ hϱ1 hjd x hx
    have hI : Integrable (fun v => A * (1 + ∑ i, E * rz κ (v - x i))) (volume.restrict (closedBall z ϱ)) :=
      hint.integrable.const_mul A
    rw [← ofReal_integral_eq_lintegral_ofReal hI (by
      filter_upwards with v
      have : 0 ≤ ∑ i, E * rz κ (v - x i) := Finset.sum_nonneg fun i _ => mul_nonneg (Real.exp_pos _).le (rz_nonneg _ _)
      positivity), integral_const_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (mul_le_mul_of_nonneg_left hval hA0).trans (le_of_eq ?_)
    have e : ϱ ^ eE d β j (k + 1) = ϱ ^ ((d : ℝ) - κ) * ϱ ^ eE d β (j + 1) k := by rw [eE_succ, Real.rpow_add hϱ]
    have hcS : cStep d β R j = Cn * (vd d + (j : ℝ) * E * 2 ^ d * cBall d κ) := rfl
    simp only [kK]
    rw [e, hcS, hA, hG]
    ring

/-- `covBil 0 0 = 0`. -/
theorem IsCovField.covBil_zero (hh : IsCovField h P) : covBil (0 : TestRd d) 0 = 0 := by
  have := hh.isProb
  rw [← hh.cov]
  simp only [map_zero]
  exact covariance_const_left 0

/-- **Lemma 3.A(a) at scale `δ`.** -/
theorem IsCovField.lintegral_mass_pow_le (hd : 2 ≤ d) (hh : IsCovField h P) (β : ℝ) {R ϱ : ℝ} {z : Rd d} (hϱ : 0 < ϱ)
    (hϱ1 : ϱ ≤ 1) (hzR : closedBall z ϱ ⊆ closedBall 0 R) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {k : ℕ} (hk : (k : ℝ) * β ^ 2 < d) :
    ∫⁻ ω, gmcApprox β (h ω) δ (closedBall z ϱ) ^ k ∂P ≤ ENNReal.ofReal (kK d β R 0 k * ϱ ^ eE d β 0 k) := by
  have h1 := hh.lintegral_mass_pow_le_aux hd β hϱ hϱ1 hzR hδ hδ1 k 0 Fin.elim0 (fun i => i.elim0) (by simpa using hk)
  have e : psiSum δ (Fin.elim0 : Fin 0 → Rd d) = 0 := by
    unfold psiSum
    simp
  rw [e, hh.covBil_zero] at h1
  simpa using h1

/-- **Lemma 3.A(a):** `E[μ_{H,β}(B̄(z,r))^k] ≤ C (2r)^{kd - β² k(k-1)/2}`, for `k β² < d`. -/
theorem IsCovField.lintegral_gmc_closedBall_pow_le (hd : 3 ≤ d) (hh : IsCovField h P) {β : ℝ} (hβ : β ^ 2 + 2 < d) {R r : ℝ}
    {z : Rd d} (hr : 0 < r) (hr1 : 2 * r ≤ 1) (hzR : closedBall z (2 * r) ⊆ closedBall 0 R) {k : ℕ} (hk : (k : ℝ) * β ^ 2 < d) :
    ∫⁻ ω, gmc β (h ω) (closedBall z r) ^ k ∂P ≤ ENNReal.ofReal (kK d β R 0 k * (2 * r) ^ eE d β 0 k) := by
  have hd2 : 2 ≤ d := by omega
  have := hh.isProb
  obtain ⟨χ, hχ, hχc, hχU, hχ1, hχr⟩ := exists_cutoff (U := ball z (2 * r)) (K := closedBall z r) isOpen_ball
    (isCompact_closedBall z r) (closedBall_subset_ball (by linarith))
  have hex := hh.ae_exists_isGMCLimit hd hβ
  -- the mass at scale `δ` dominates `μ^δ(χ)`
  have hdom : ∀ δ, 0 < δ → ∀ g : DistRd d, ENNReal.ofReal (gmcInt β g δ χ) ≤ gmcApprox β g δ (closedBall z (2 * r)) := by
    intro δ hδ g
    unfold gmcInt
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_mul_gmcDens β g hδ hχ hχc)
      (ae_of_all _ fun x => mul_nonneg (hχr x).1 (gmcDens_pos β g hδ x).le), gmcApprox_apply β g δ measurableSet_closedBall,
      ← lintegral_indicator measurableSet_closedBall]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ closedBall z (2 * r)
    · rw [indicator_of_mem hx]
      refine ENNReal.ofReal_le_ofReal ?_
      have hD := gmcDens_pos β g hδ x
      have := (hχr x).2
      nlinarith
    · have hxs : x ∉ tsupport χ := fun h' => hx (ball_subset_closedBall (hχU h'))
      rw [image_eq_zero_of_notMem_tsupport hxs]
      simp
  -- Fatou
  set Y : ℝ → Ω → ℝ := fun δ ω => gmcInt β (h ω) δ χ ^ k with hY
  have hYm : ∀ δ, 0 < δ → Measurable (Y δ) := fun δ hδ =>
    ((measurable_gmcInt β hδ χ hχ.measurable).comp hh.measurable).pow_const k
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun δ => Y δ ω) (𝓝[>] 0) (𝓝 ((∫ x, χ x ∂(gmc β (h ω))) ^ k)) := by
    filter_upwards [hex] with ω hω
    exact ((tendsto_gmcInt_iff β _ χ _).1 ((gmc_isGMCLimit hω).2 χ hχ hχc)).pow k
  have hb : ∀ δ, 0 < δ → δ ≤ 1 → ∫⁻ ω, ENNReal.ofReal (Y δ ω) ∂P ≤ ENNReal.ofReal (kK d β R 0 k * (2 * r) ^ eE d β 0 k) := by
    intro δ hδ hδ1
    refine le_trans (lintegral_mono fun ω => ?_) (hh.lintegral_mass_pow_le hd2 β (by positivity) hr1 hzR hδ hδ1 hk)
    simp only [hY]
    rw [ENNReal.ofReal_pow (gmcInt_nonneg β _ hδ fun x => (hχr x).1)]
    exact pow_le_pow_left₀ bot_le (hdom δ hδ _) k
  have h1 := lintegral_ofReal_limit_le hYm hlim hb
  refine le_trans (lintegral_mono fun ω => ?_) h1
  have := isLocallyFiniteMeasure_gmc β (h ω)
  have hi : Integrable χ (gmc β (h ω)) := hχ.integrable_of_hasCompactSupport hχc
  have h0 : 0 ≤ ∫ x, χ x ∂(gmc β (h ω)) := integral_nonneg fun x => (hχr x).1
  rw [ENNReal.ofReal_pow h0]
  refine pow_le_pow_left₀ bot_le ?_ k
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => (hχr x).1),
    ← lintegral_indicator_one measurableSet_closedBall]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ closedBall z r
  · rw [indicator_of_mem hx, hχ1 x hx]
    simp
  · rw [indicator_of_notMem hx]
    exact bot_le

end GMCTilings
