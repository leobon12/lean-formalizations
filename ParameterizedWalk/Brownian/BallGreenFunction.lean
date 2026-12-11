import ParameterizedWalk.Brownian.OccupationMeasure

/-!
# The explicit Green function of a ball is the occupation density of `B`

Blueprint W5, Convention 9.0(d), (G1), Lemma 9.9.A; request Q59. Proof by testing against the explicit kernels `Γ^ε`, with
`-ΔΓ^ε = ψ_ε`, which avoids the (unavailable) `C²` regularity of Green potentials.

* `integral_regularizedLaplacian_occupationMeasure`: `∫ ψ_ε(u - y) m(du) = Γ^ε(x - y) - E_x[Γ^ε(B_T - y)]`, any bounded
  open set;
* `integral_fundamentalSolution_exit_ball`: `E_x[Γ(B_T - y)] = H_B(x,y)` (Kakutani for the Kelvin corrector);
* `integral_occupationMeasure_ball`: `∫ φ dm = ∫_B G_B(x,y) φ(y) dy`, for `φ` continuous with compact support in `B`;
* `occupationMeasure_ball`, `isGreenFunction_ball`: **the frozen `IsGreenFunction` holds for the explicit `G_B`**.
-/

open MeasureTheory ProbabilityTheory Filter Set InnerProductSpace Laplacian Metric
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-! ### The kernel `ψ_ε` -/

lemma regularizedLaplacian_sub_comm (ε : ℝ) (u y : Euc d) :
    regularizedLaplacian d ε (u - y) = regularizedLaplacian d ε (y - u) := by
  simp only [regularizedLaplacian, norm_sub_rev]

lemma continuous_regularizedLaplacian {ε : ℝ} (hε : ε ≠ 0) :
    Continuous (regularizedLaplacian d ε) := by
  unfold regularizedLaplacian
  refine continuous_const.mul (Continuous.rpow_const (by fun_prop) fun x => Or.inl ?_)
  have : 0 < ε ^ 2 := by positivity
  positivity

lemma regularizedLaplacian_nonneg (hd : 1 ≤ d) {ε : ℝ} (hε : ε ≠ 0) (x : Euc d) :
    0 ≤ regularizedLaplacian d ε x :=
  (regularizedLaplacian_pos hd hε x).le

lemma regularizedLaplacian_le (hd : 1 ≤ d) {ε : ℝ} (hε : ε ≠ 0) (x : Euc d) :
    regularizedLaplacian d ε x ≤ regularizedLaplacian d ε 0 := by
  have hσ := unitSphereArea_pos hd
  unfold regularizedLaplacian
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hε2 : 0 < ε ^ 2 := by positivity
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Real.rpow_le_rpow_of_nonpos (by simpa using hε2) ?_ (by linarith)
  simp only [norm_zero]
  nlinarith [norm_nonneg x, sq_nonneg ‖x‖]

/-- `∫ ψ_ε(y - u) φ(y) dy` is bounded by the bound of `φ`. -/
lemma abs_integral_regularizedLaplacian_mul_le (hd : 1 ≤ d) {ε : ℝ} (hε : ε ≠ 0) {φ : Euc d → ℝ} {M : ℝ}
    (hM : ∀ y, |φ y| ≤ M) (u : Euc d) :
    |∫ y, regularizedLaplacian d ε (y - u) * φ y| ≤ M := by
  have hψ : Integrable fun y => regularizedLaplacian d ε (y - u) :=
    (integrable_regularizedLaplacian hd hε).comp_sub_right u
  have hmass : ∫ y, regularizedLaplacian d ε (y - u) = 1 := by
    rw [integral_sub_right_eq_self (regularizedLaplacian d ε) u, integral_regularizedLaplacian hd hε]
  calc |∫ y, regularizedLaplacian d ε (y - u) * φ y|
      ≤ ∫ y, ‖regularizedLaplacian d ε (y - u) * φ y‖ := by
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_integral_norm _
    _ ≤ ∫ y, regularizedLaplacian d ε (y - u) * M := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun y => norm_nonneg _) (hψ.mul_const M)
          (Eventually.of_forall fun y => ?_)
        simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (regularizedLaplacian_nonneg hd hε _)]
        exact mul_le_mul_of_nonneg_left (hM y) (regularizedLaplacian_nonneg hd hε _)
    _ = M := by rw [integral_mul_const, hmass, one_mul]

/-- Dynkin's formula for the kernel `Γ^ε`: `∫ ψ_ε(u - y) m(du) = Γ^ε(x - y) - E_x[Γ^ε(B_T - y)]`. -/
theorem integral_regularizedLaplacian_occupationMeasure (hd : 2 ≤ d) {W : Set (Euc d)} (hW : IsOpen W)
    (hb : Bornology.IsBounded W) {ε : ℝ} (hε : ε ≠ 0) {x : Euc d} (hx : x ∈ W) (y : Euc d) :
    ∫ u, regularizedLaplacian d ε (u - y) ∂occupationMeasure W x =
      regularizedFundamental d ε (x - y) -
        ∫ ω, regularizedFundamental d ε (startAt x ω (pathExitTime W (startAt x ω)).toNNReal - y)
          ∂euclideanWienerLaw d := by
  have hd1 : 1 ≤ d := by omega
  have hc : Continuous fun u => regularizedLaplacian d ε (u - y) :=
    (continuous_regularizedLaplacian hε).comp (continuous_id.sub continuous_const)
  have hφ : ContDiff ℝ 2 fun u => regularizedFundamental d ε (u - y) :=
    contDiff_regularizedFundamental_sub hd hε y
  have hmain := dynkin_formula_exit_top hd1 hW hb isOpen_univ (subset_univ _) hφ.contDiffOn hx
  rw [integral_occupationMeasure hd1 hW hb hc (fun u => regularizedLaplacian_nonneg hd1 hε _)
    (fun u => regularizedLaplacian_le hd1 hε _) x]
  have hrew : ∀ ω : BrownianPath d, timeIntegral (fun u => Δ (fun u => regularizedFundamental d ε (u - y))
      (startAt x ω u)) (pathExitTime W (startAt x ω)).toNNReal =
      - timeIntegral (fun u => regularizedLaplacian d ε (startAt x ω u - y))
        (pathExitTime W (startAt x ω)).toNNReal := by
    intro ω
    simp only [laplacian_regularizedFundamental_sub hd hε, timeIntegral, intervalIntegral.integral_neg]
  simp only [hrew, integral_neg] at hmain
  linarith

/-! ### The corrector: Kakutani's formula on a ball -/

/-- The corrector `x ↦ H_B(x,y)`, `y ∈ B`, is harmonic near the closed ball. -/
lemma exists_isOpen_isHarmonicOn_ballGreenCorrector (hd : 2 ≤ d) {q y : Euc d} {R : ℝ} (hR : 0 < R)
    (hy : y ∈ ball q R) :
    ∃ V : Set (Euc d), IsOpen V ∧ closedBall q R ⊆ V ∧
      IsHarmonicOn (fun x => ballGreenCorrector d q R x y) V := by
  by_cases hyq : y = q
  · subst hyq
    have hconst : (fun x => ballGreenCorrector d y R x y) = fun _ => newtonProfile d (R ^ 2) := by
      funext x
      simp [ballGreenCorrector, ballReflectionSq_center y hR.ne']
    refine ⟨univ, isOpen_univ, subset_univ _, ?_⟩
    rw [hconst]
    refine ⟨contDiffOn_const, fun x _ => ?_⟩
    simp [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, iteratedFDeriv_const_of_ne]
  · have heq : (fun x => ballGreenCorrector d q R x y) = fun x => newtonProfile d
        (‖y - q‖ ^ 2 / R ^ 2 * ‖x - kelvinReflection q R y‖ ^ 2 + 0) := by
      funext x
      simp [ballGreenCorrector, ballReflectionSq_eq_kelvin hR.ne' hyq]
    refine ⟨_, isOpen_quad_pos (‖y - q‖ ^ 2 / R ^ 2) 0 (kelvinReflection q R y), ?_, ?_⟩
    · intro x hx
      have hy' := ball_subset_closedBall hy
      have hpos : 0 < ballReflectionSq q R x y := by
        by_cases hxy : x = y
        · subst hxy
          exact ballReflectionSq_pos hR hy hy
        · unfold ballReflectionSq
          have h1 := sq_sub_norm_sq_nonneg hR.le hx
          have h2 := sq_sub_norm_sq_nonneg hR.le hy'
          have h3 : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
          have h4 : 0 ≤ (R ^ 2 - ‖x - q‖ ^ 2) * (R ^ 2 - ‖y - q‖ ^ 2) / R ^ 2 := by positivity
          positivity
      rw [ballReflectionSq_eq_kelvin hR.ne' hyq] at hpos
      simpa using hpos
    · rw [heq]
      exact isHarmonicOn_newtonProfile_comp hd _ _

/-- `E_x[Γ(B_T - y)] = H_B(x,y)`, for `x, y` in the ball (Convention 9.0(d), (G1)). -/
theorem integral_fundamentalSolution_exit_ball (hd : 2 ≤ d) {q x y : Euc d} {R : ℝ} (hR : 0 < R)
    (hx : x ∈ ball q R) (hy : y ∈ ball q R) :
    ∫ ω, fundamentalSolution d (startAt x ω (pathExitTime (ball q R) (startAt x ω)).toNNReal - y)
      ∂euclideanWienerLaw d = ballGreenCorrector d q R x y := by
  have hd1 : 1 ≤ d := by omega
  have := nontrivial_euc hd1
  obtain ⟨V, hV, hsub, hharm⟩ := exists_isOpen_isHarmonicOn_ballGreenCorrector hd hR hy
  have hcl : closure (ball q R) ⊆ V := by rwa [closure_ball q hR.ne']
  have hmain := dynkin_formula_exit_top hd1 isOpen_ball isBounded_ball hV hcl hharm.1 hx
  have hzero : (fun ω => timeIntegral (fun u => Δ (fun x => ballGreenCorrector d q R x y) (startAt x ω u))
      (pathExitTime (ball q R) (startAt x ω)).toNNReal) =ᵐ[euclideanWienerLaw d] fun _ => 0 := by
    filter_upwards [ae_forall_le_exit_mem_closure isOpen_ball hx,
      ae_pathExitTime_ne_top hd1 (isBounded_ball (x := q) (r := R)) x] with ω hω hfin
    have : timeIntegral (fun u => Δ (fun x => ballGreenCorrector d q R x y) (startAt x ω u))
        (pathExitTime (ball q R) (startAt x ω)).toNNReal =
        timeIntegral (fun _ => (0 : ℝ)) (pathExitTime (ball q R) (startAt x ω)).toNNReal := by
      refine timeIntegral_congr fun u hu => hharm.2 _ (hcl (hω u ?_))
      exact (ENNReal.coe_le_coe.mpr hu).trans_eq (ENNReal.coe_toNNReal hfin)
    rw [this, timeIntegral_const, zero_mul]
  rw [integral_congr_ae hzero, integral_zero, add_zero] at hmain
  rw [← hmain]
  refine integral_congr_ae ?_
  filter_upwards [ae_startAt_exit_mem_frontier hd1 isOpen_ball (isBounded_ball (x := q) (r := R)) hx]
    with ω hω
  rw [frontier_ball q hR.ne'] at hω
  simp only [ballGreenCorrector, ballReflectionSq_of_mem_sphere hω, fundamentalSolution]

/-! ### The occupation identity on a ball -/

/-- `|Γ^ε(v) - Γ(v)| ≤ ε κ/(κ^d σ_d)` away from the pole: `‖v‖ ≥ κ`. -/
lemma abs_regularizedFundamental_sub_le (hd : 2 ≤ d) {κ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε) {v : Euc d}
    (hv : κ ≤ ‖v‖) :
    |regularizedFundamental d ε v - fundamentalSolution d v| ≤
      ε * (κ / (κ ^ d * unitSphereArea d)) := by
  have hσ := unitSphereArea_pos (d := d) (by omega)
  set a := ‖v‖ with ha
  have ha0 : 0 < a := hκ.trans_le hv
  set b := Real.sqrt (a ^ 2 + ε ^ 2) with hb
  have hb2 : b ^ 2 = a ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
  have hab : a ≤ b := Real.le_sqrt_of_sq_le (by nlinarith)
  have hba : b - a ≤ ε := by
    have h : b ≤ a + ε := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    linarith
  have h1 := newtonProfile_sq_sub_le hd ha0 hab
  have hanti : newtonProfile d (b ^ 2) ≤ newtonProfile d (a ^ 2) :=
    (strictAntiOn_newtonProfile hd).antitoneOn (show a ^ 2 ∈ Ioi 0 from pow_pos ha0 2)
      (show b ^ 2 ∈ Ioi 0 from pow_pos (ha0.trans_le hab) 2) (by nlinarith)
  have e1 : ∀ s : ℝ, 0 < s → s / (s ^ d * unitSphereArea d) = ((s ^ (d - 1))⁻¹) / unitSphereArea d := by
    intro s hs
    have : s ^ d = s ^ (d - 1) * s := by rw [← pow_succ]; congr 1; omega
    rw [this]; field_simp
  have h2 : a / (a ^ d * unitSphereArea d) ≤ κ / (κ ^ d * unitSphereArea d) := by
    rw [e1 a ha0, e1 κ hκ]
    refine div_le_div_of_nonneg_right ?_ hσ.le
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hκ.le hv _)
  have h3 : 0 ≤ a / (a ^ d * unitSphereArea d) := by positivity
  have hval : regularizedFundamental d ε v - fundamentalSolution d v =
      newtonProfile d (b ^ 2) - newtonProfile d (a ^ 2) := by
    simp only [regularizedFundamental, fundamentalSolution, hb2, ha]
  rw [hval, abs_sub_comm, abs_of_nonneg (by linarith)]
  calc newtonProfile d (a ^ 2) - newtonProfile d (b ^ 2)
      ≤ (b - a) * (a / (a ^ d * unitSphereArea d)) := h1
    _ ≤ ε * (κ / (κ ^ d * unitSphereArea d)) := by
        have hba0 : 0 ≤ b - a := by linarith
        exact mul_le_mul hba h2 h3 hε.le

section Domain

variable {W : Set (Euc d)} {x : Euc d}

lemma notMem_of_mem_frontier (hW : IsOpen W) {u : Euc d} (hu : u ∈ frontier W) : u ∉ W := by
  rw [hW.frontier_eq] at hu
  exact hu.2

/-- Measurability of the exit position. -/
lemma measurable_exit_position (hW : IsOpen W) (x : Euc d) :
    Measurable fun ω : BrownianPath d => startAt x ω (pathExitTime W (startAt x ω)).toNNReal :=
  (measurable_startAt_stopping (isStoppingTime_pathExitTime hW x) x).mono
    (isStoppingTime_pathExitTime hW x).measurableSpace_le le_rfl

/-- A kernel bounded on the relevant annulus is integrable along the exit position. -/
lemma integrable_kernel_exit (hd : 1 ≤ d) (hW : IsOpen W) (hb : Bornology.IsBounded W) (hx : x ∈ W)
    {k : Euc d → ℝ} (hk : Measurable k) {C κ D : ℝ} {y : Euc d} (hκ : ∀ u ∈ frontier W, κ ≤ ‖u - y‖)
    (hD : ∀ u ∈ frontier W, ‖u - y‖ ≤ D) (hC : ∀ v, κ ≤ ‖v‖ → ‖v‖ ≤ D → |k v| ≤ C) :
    Integrable (fun ω => k (startAt x ω (pathExitTime W (startAt x ω)).toNNReal - y))
      (euclideanWienerLaw d) := by
  refine Integrable.of_bound (C := C)
    ((hk.comp ((measurable_exit_position hW x).sub_const y)).aestronglyMeasurable) ?_
  filter_upwards [ae_startAt_exit_mem_frontier hd hW hb hx] with ω hω
  rw [Real.norm_eq_abs]
  exact hC _ (hκ _ hω) (hD _ hω)

/-- `H_W(x,y) = E_x[Γ(B_{τ_W} - y)]` (Convention 9.0(d)). -/
noncomputable def exitPotential (W : Set (Euc d)) (x y : Euc d) : ℝ :=
  ∫ ω, fundamentalSolution d (startAt x ω (pathExitTime W (startAt x ω)).toNNReal - y)
    ∂euclideanWienerLaw d

/-- The Green function `G_W(x,y) = Γ(x - y) - E_x[Γ(B_{τ_W} - y)]` of a bounded open set (Convention 9.0(d)). -/
noncomputable def domainGreen (W : Set (Euc d)) (x y : Euc d) : ℝ :=
  fundamentalSolution d (x - y) - exitPotential W x y

/-- The diameter-type bound of the exit position. -/
lemma exists_norm_exit_sub_le (hb : Bornology.IsBounded W) (K : Set (Euc d))
    (hK : Bornology.IsBounded K) : ∃ D : ℝ, 0 < D ∧ ∀ u ∈ frontier W, ∀ y ∈ K, ‖u - y‖ ≤ D := by
  obtain ⟨C₁, hC₁⟩ := hb.closure.exists_norm_le
  obtain ⟨C₂, hC₂⟩ := hK.exists_norm_le
  refine ⟨|C₁| + |C₂| + 1, by positivity, fun u hu y hy => ?_⟩
  have h1 := hC₁ u (frontier_subset_closure hu)
  have h2 := hC₂ y hy
  have h3 := norm_sub_le u y
  have := le_abs_self C₁
  have := le_abs_self C₂
  linarith

/-- `y ↦ H_W(x,y)` is continuous on `W`. -/
theorem continuousOn_exitPotential (hd : 2 ≤ d) (hW : IsOpen W) (hb : Bornology.IsBounded W) (hx : x ∈ W) :
    ContinuousOn (exitPotential (d := d) W x) W := by
  have hd1 : 1 ≤ d := by omega
  intro y₀ hy₀
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hW y₀ hy₀
  obtain ⟨D, hD0, hD⟩ := exists_norm_exit_sub_le hb (ball y₀ (δ / 2)) isBounded_ball
  have hsep : ∀ y ∈ ball y₀ (δ / 2), ∀ u ∈ frontier W, δ / 2 ≤ ‖u - y‖ := by
    intro y hy u hu
    have huW : u ∉ W := notMem_of_mem_frontier hW hu
    by_contra hlt
    have hmem : u ∈ ball y₀ δ := by
      rw [mem_ball, dist_eq_norm]
      rw [mem_ball, dist_eq_norm] at hy
      have := norm_sub_le_norm_sub_add_norm_sub u y y₀
      linarith [not_le.mp hlt]
    exact huW (hball hmem)
  set bd : ℝ := |newtonProfile d ((δ / 2) ^ 2)| + |newtonProfile d (D ^ 2)| with hbd
  refine continuousWithinAt_of_dominated (bound := fun _ => bd) ?_ ?_ (integrable_const _) ?_
  · exact Eventually.of_forall fun y => (measurable_fundamentalSolution.comp
      ((measurable_exit_position hW x).sub_const y)).aestronglyMeasurable
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds y₀ (half_pos hδ))] with y hy
    filter_upwards [ae_startAt_exit_mem_frontier hd1 hW hb hx] with ω hω
    rw [Real.norm_eq_abs]
    refine abs_newtonProfile_add_le hd (pow_pos (half_pos hδ) 2) ?_ ?_
    · exact pow_le_pow_left₀ (half_pos hδ).le (hsep y hy _ hω) 2
    · exact pow_le_pow_left₀ (norm_nonneg _) (hD _ hω y hy) 2
  · filter_upwards [ae_startAt_exit_mem_frontier hd1 hW hb hx] with ω hω
    have hne : startAt x ω (pathExitTime W (startAt x ω)).toNNReal - y₀ ≠ 0 := by
      intro h0
      rw [sub_eq_zero] at h0
      exact notMem_of_mem_frontier hW hω (h0 ▸ hy₀)
    have hpos : 0 < ‖startAt x ω (pathExitTime W (startAt x ω)).toNNReal - y₀‖ ^ 2 := by
      have := norm_pos_iff.2 hne
      positivity
    have : ContinuousAt (fun y => newtonProfile d
        (‖startAt x ω (pathExitTime W (startAt x ω)).toNNReal - y‖ ^ 2)) y₀ :=
      ContinuousAt.comp (g := newtonProfile d) (continuousAt_newtonProfile hd hpos) (by fun_prop)
    exact this.continuousWithinAt

theorem integrable_exitPotential_mul (hd : 2 ≤ d) (hW : IsOpen W) (hb : Bornology.IsBounded W) (hx : x ∈ W)
    {φ : Euc d → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) (hsub : tsupport φ ⊆ W) :
    Integrable fun y => exitPotential W x y * φ y := by
  have hcont : Continuous fun y => exitPotential W x y * φ y := by
    refine ContinuousOn.continuous_of_tsupport_subset (s := W) ?_ hW ?_
    · exact (continuousOn_exitPotential hd hW hb hx).mul hφ.continuousOn
    · exact (tsupport_mul_subset_right (f := exitPotential (d := d) W x)).trans hsub
  exact hcont.integrable_of_hasCompactSupport hc.mul_left

/-- **Occupation identity**: for a bounded open set `W`, `x ∈ W`, and `φ` continuous with compact support in `W`,
`∫ φ dm = ∫ (Γ(x - y) - E_x[Γ(B_τ - y)]) φ(y) dy`. -/
theorem integral_occupationMeasure_mul (hd : 2 ≤ d) (hW : IsOpen W) (hb : Bornology.IsBounded W)
    (hx : x ∈ W) {φ : Euc d → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) (hsub : tsupport φ ⊆ W) :
    ∫ u, φ u ∂occupationMeasure W x = ∫ y, domainGreen W x y * φ y := by
  have hd1 : 1 ≤ d := by omega
  have := nontrivial_euc hd1
  have hfin : IsFiniteMeasure (occupationMeasure W x) := isFiniteMeasure_occupationMeasure hd1 hW hb x
  set m := occupationMeasure W x with hm
  obtain ⟨M, hM⟩ : ∃ M, ∀ y, |φ y| ≤ M := by
    obtain ⟨M, hM⟩ := hφ.bounded_above_of_compact_support hc
    exact ⟨M, fun y => by simpa using hM y⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  obtain ⟨R₀, hR₀⟩ := hc.isCompact.isBounded.subset_ball (0 : Euc d)
  have hsupp : ∀ y, φ y ≠ 0 → y ∈ ball (0 : Euc d) R₀ := fun y hy => hR₀ (subset_tsupport φ hy)
  have hdens : IsBoundedDensity φ M R₀ := ⟨hφ.measurable, hM, hsupp⟩
  have hφi : Integrable φ := hφ.integrable_of_hasCompactSupport hc
  obtain ⟨κ, hκ, hthick⟩ := hc.isCompact.exists_thickening_subset_open hW hsub
  have hsep : ∀ y ∈ tsupport φ, ∀ u ∈ frontier W, κ ≤ ‖u - y‖ := by
    intro y hy u hu
    by_contra hlt
    have hin : u ∈ thickening κ (tsupport φ) :=
      mem_thickening_iff.2 ⟨y, hy, by rwa [dist_eq_norm, ← not_le]⟩
    exact notMem_of_mem_frontier hW hu (hthick hin)
  obtain ⟨D, hD0, hD⟩ := exists_norm_exit_sub_le hb (tsupport φ) hc.isCompact.isBounded
  -- the mollified left side
  have h1 : Tendsto (fun ε => ∫ u, (∫ y, regularizedLaplacian d ε (y - u) * φ y) ∂m) (𝓝[>] 0)
      (𝓝 (∫ u, φ u ∂m)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => M) ?_ ?_
      (integrable_const M) (Eventually.of_forall fun u =>
        tendsto_integral_regularizedLaplacian_mul hd1 hφ hM u)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hcont : Continuous (Function.uncurry fun (u y : Euc d) => regularizedLaplacian d ε (y - u) * φ y) :=
        ((continuous_regularizedLaplacian (ne_of_gt hε)).comp (continuous_snd.sub continuous_fst)).mul
          (hφ.comp continuous_snd)
      exact hcont.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs]
        exact abs_integral_regularizedLaplacian_mul_le hd1 (ne_of_gt hε) hM u
  -- Dynkin for the kernels, and Fubini
  set T : BrownianPath d → Euc d := fun ω =>
    startAt x ω (pathExitTime W (startAt x ω)).toNNReal with hT
  set H : ℝ → Euc d → ℝ := fun ε y => ∫ ω, regularizedFundamental d ε (T ω - y) ∂euclideanWienerLaw d
    with hH
  have hker : ∀ ε : ℝ, ε ≠ 0 → ∀ y, ∫ u, regularizedLaplacian d ε (u - y) ∂m =
      regularizedFundamental d ε (x - y) - H ε y := fun ε hε y =>
    integral_regularizedLaplacian_occupationMeasure hd hW hb hε hx y
  have hDc : ∀ ε : ℝ, ε ≠ 0 → Continuous fun y => ∫ u, regularizedLaplacian d ε (u - y) ∂m := by
    intro ε hε
    refine continuous_of_dominated (bound := fun _ => regularizedLaplacian d ε 0) ?_ ?_
      (integrable_const _) ?_
    · exact fun y => ((continuous_regularizedLaplacian hε).comp
        (continuous_id.sub continuous_const)).aestronglyMeasurable
    · exact fun y => Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_of_nonneg (regularizedLaplacian_nonneg hd1 hε _)]
        exact regularizedLaplacian_le hd1 hε _
    · exact Eventually.of_forall fun u => (continuous_regularizedLaplacian hε).comp
        (continuous_const.sub continuous_id)
  have hΓc : ∀ ε : ℝ, ε ≠ 0 → Continuous fun y => regularizedFundamental d ε (x - y) := fun ε hε =>
    (continuous_regularizedFundamental hd hε).comp (continuous_const.sub continuous_id)
  have hHc : ∀ ε : ℝ, ε ≠ 0 → Continuous (H ε) := by
    intro ε hε
    have : H ε = fun y => regularizedFundamental d ε (x - y) -
        ∫ u, regularizedLaplacian d ε (u - y) ∂m := by
      funext y
      rw [hker ε hε y]
      ring
    rw [this]
    exact (hΓc ε hε).sub (hDc ε hε)
  have h2 : ∀ ε : ℝ, ε ≠ 0 → ∫ u, (∫ y, regularizedLaplacian d ε (y - u) * φ y) ∂m =
      (∫ y, regularizedFundamental d ε (x - y) * φ y) - ∫ y, H ε y * φ y := by
    intro ε hε
    have hint : Integrable (Function.uncurry fun (u y : Euc d) => regularizedLaplacian d ε (y - u) * φ y)
        (m.prod volume) := by
      have hcont : Continuous (Function.uncurry fun (u y : Euc d) => regularizedLaplacian d ε (y - u) * φ y) :=
        ((continuous_regularizedLaplacian hε).comp (continuous_snd.sub continuous_fst)).mul
          (hφ.comp continuous_snd)
      refine Integrable.mono' ((hφi.norm.const_mul (regularizedLaplacian d ε 0)).comp_snd m)
        hcont.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
      simp only [Function.uncurry, norm_mul, Real.norm_eq_abs,
        abs_of_nonneg (regularizedLaplacian_nonneg hd1 hε _)]
      exact mul_le_mul_of_nonneg_right (regularizedLaplacian_le hd1 hε _) (abs_nonneg _)
    rw [integral_integral_swap hint]
    have hstep : ∀ y, ∫ u, regularizedLaplacian d ε (y - u) * φ y ∂m =
        (regularizedFundamental d ε (x - y) - H ε y) * φ y := by
      intro y
      rw [integral_mul_const, ← hker ε hε y]
      simp only [regularizedLaplacian_sub_comm ε y]
    simp only [hstep, sub_mul]
    exact integral_sub (((hΓc ε hε).mul hφ).integrable_of_hasCompactSupport hc.mul_left)
      (((hHc ε hε).mul hφ).integrable_of_hasCompactSupport hc.mul_left)
  have h3 : Tendsto (fun ε => ∫ y, regularizedFundamental d ε (x - y) * φ y) (𝓝[>] 0)
      (𝓝 (∫ y, fundamentalSolution d (x - y) * φ y)) := by
    have := tendsto_integral_regularizedFundamental_mul hd hφ.aestronglyMeasurable hM hsupp x
    simp_rw [regularizedFundamental_sub_comm _ _ x, fundamentalSolution_sub_comm _ x] at this
    exact this
  have hcorr : Integrable fun y => exitPotential W x y * φ y :=
    integrable_exitPotential_mul hd hW hb hx hφ hc hsub
  have h4 : Tendsto (fun ε => ∫ y, H ε y * φ y) (𝓝[>] 0)
      (𝓝 (∫ y, exitPotential W x y * φ y)) := by
    set L : ℝ := κ / (κ ^ d * unitSphereArea d) with hL
    have hσ := unitSphereArea_pos hd1
    have hL0 : 0 ≤ L := by positivity
    have hdiff : ∀ ε : ℝ, 0 < ε → ∀ y, φ y ≠ 0 →
        |H ε y - exitPotential W x y| ≤ ε * L := by
      intro ε hε y hy
      have hyK : y ∈ tsupport φ := subset_tsupport φ hy
      have i1 : Integrable (fun ω => regularizedFundamental d ε (T ω - y)) (euclideanWienerLaw d) := by
        refine integrable_kernel_exit hd1 hW hb hx (measurable_regularizedFundamental ε)
          (C := |newtonProfile d (κ ^ 2)| + |newtonProfile d (D ^ 2 + ε ^ 2)|) (hsep y hyK)
          (fun u hu => hD u hu y hyK) ?_
        intro v h1 h2
        refine abs_newtonProfile_add_le hd (pow_pos hκ 2) ?_ ?_
        · have := pow_le_pow_left₀ hκ.le h1 2
          nlinarith [sq_nonneg ε]
        · have : ‖v‖ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (norm_nonneg v) h2 2
          linarith
      have i2 : Integrable (fun ω => fundamentalSolution d (T ω - y)) (euclideanWienerLaw d) := by
        refine integrable_kernel_exit hd1 hW hb hx measurable_fundamentalSolution
          (C := |newtonProfile d (κ ^ 2)| + |newtonProfile d (D ^ 2)|) (hsep y hyK)
          (fun u hu => hD u hu y hyK) ?_
        intro v h1 h2
        refine abs_newtonProfile_add_le hd (pow_pos hκ 2) ?_ ?_
        · exact pow_le_pow_left₀ hκ.le h1 2
        · exact pow_le_pow_left₀ (norm_nonneg v) h2 2
      rw [exitPotential, hH]
      simp only
      rw [← integral_sub i1 i2, ← Real.norm_eq_abs]
      have hb' : ∀ᵐ ω ∂euclideanWienerLaw d,
          ‖regularizedFundamental d ε (T ω - y) - fundamentalSolution d (T ω - y)‖ ≤ ε * L := by
        filter_upwards [ae_startAt_exit_mem_frontier hd1 hW hb hx] with ω hω
        rw [Real.norm_eq_abs]
        exact abs_regularizedFundamental_sub_le hd hκ hε (hsep y hyK _ hω)
      simpa using norm_integral_le_of_norm_le_const hb'
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim0 : Tendsto (fun ε : ℝ => ε * (L * ∫ y, |φ y|)) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun ε : ℝ => ε * (L * ∫ y, |φ y|)) (𝓝 0) (𝓝 (0 * (L * ∫ y, |φ y|))) :=
        tendsto_id.mul_const _
      rw [zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim0
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : (0 : ℝ) < ε := hε
    have i3 : Integrable fun y => H ε y * φ y :=
      ((hHc ε hε0.ne').mul hφ).integrable_of_hasCompactSupport hc.mul_left
    rw [← integral_sub i3 hcorr]
    have hb' : ∀ y, ‖H ε y * φ y - exitPotential W x y * φ y‖ ≤ ε * L * |φ y| := by
      intro y
      by_cases hy : φ y = 0
      · simp [hy]
      · rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hdiff ε hε0 y hy) (abs_nonneg _)
    have := norm_integral_le_of_norm_le (hφi.norm.const_mul (ε * L))
      (Eventually.of_forall hb')
    simp only [Real.norm_eq_abs, integral_const_mul] at this ⊢
    calc _ ≤ _ := this
      _ = ε * (L * ∫ y, |φ y|) := by ring
  have hlim := tendsto_nhds_unique_of_eventuallyEq h1 (h3.sub h4) (by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact h2 ε (ne_of_gt hε))
  rw [hlim, ← integral_sub (integrable_fundamentalSolution_mul hd hdens x) hcorr]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [domainGreen]
  ring

theorem integrable_domainGreen_mul (hd : 2 ≤ d) (hW : IsOpen W) (hb : Bornology.IsBounded W) (hx : x ∈ W)
    {φ : Euc d → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) (hsub : tsupport φ ⊆ W) :
    Integrable fun y => domainGreen W x y * φ y := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ y, |φ y| ≤ M := by
    obtain ⟨M, hM⟩ := hφ.bounded_above_of_compact_support hc
    exact ⟨M, fun y => by simpa using hM y⟩
  obtain ⟨R₀, hR₀⟩ := hc.isCompact.isBounded.subset_ball (0 : Euc d)
  have hdens : IsBoundedDensity φ M R₀ := ⟨hφ.measurable, hM, fun y hy => hR₀ (subset_tsupport φ hy)⟩
  refine ((integrable_fundamentalSolution_mul hd hdens x).sub
    (integrable_exitPotential_mul hd hW hb hx hφ hc hsub)).congr (Eventually.of_forall fun y => ?_)
  simp only [Pi.sub_apply, domainGreen]
  ring

theorem continuousOn_domainGreen (hd : 2 ≤ d) (hW : IsOpen W) (hb : Bornology.IsBounded W) (hx : x ∈ W) :
    ContinuousOn (domainGreen (d := d) W x) (W \ {x}) := by
  refine ContinuousOn.sub ?_ ((continuousOn_exitPotential hd hW hb hx).mono sdiff_subset)
  intro y hy
  have hyx : x - y ≠ 0 := sub_ne_zero.2 (Ne.symm hy.2)
  have hpos : 0 < ‖x - y‖ ^ 2 := by have := norm_pos_iff.2 hyx; positivity
  have : ContinuousAt (fun y => newtonProfile d (‖x - y‖ ^ 2)) y :=
    ContinuousAt.comp (f := fun y : Euc d => ‖x - y‖ ^ 2) (g := newtonProfile d)
      (continuousAt_newtonProfile hd hpos) (by fun_prop)
  exact this.continuousWithinAt

theorem measurable_exitPotential (hW : IsOpen W) (x : Euc d) : Measurable (exitPotential (d := d) W x) := by
  have hm : Measurable (Function.uncurry fun (y : Euc d) (ω : BrownianPath d) =>
      fundamentalSolution d (startAt x ω (pathExitTime W (startAt x ω)).toNNReal - y)) :=
    measurable_fundamentalSolution.comp (((measurable_exit_position hW x).comp measurable_snd).sub measurable_fst)
  exact (hm.stronglyMeasurable.integral_prod_right).measurable

theorem measurable_domainGreen (hW : IsOpen W) (x : Euc d) : Measurable (domainGreen (d := d) W x) :=
  (measurable_fundamentalSolution.comp (measurable_const.sub measurable_id)).sub
    (measurable_exitPotential hW x)

/-- `G_W ≥ 0` off the pole (Convention 9.0(d), (G3)): the occupation measure is nonnegative. -/
theorem domainGreen_nonneg (hd : 2 ≤ d) (hW : IsOpen W) (hb : Bornology.IsBounded W) (hx : x ∈ W)
    {y₀ : Euc d} (hy₀ : y₀ ∈ W) (hne : y₀ ≠ x) : 0 ≤ domainGreen W x y₀ := by
  by_contra hneg
  rw [not_le] at hneg
  have hO : IsOpen (W \ {x}) := hW.sdiff isClosed_singleton
  have hc := continuousOn_domainGreen hd hW hb hx
  have hev : ∀ᶠ y in 𝓝 y₀, domainGreen W x y < 0 :=
    (hc.continuousAt (hO.mem_nhds ⟨hy₀, hne⟩)).eventually_lt continuousAt_const hneg
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hev.and (hO.mem_nhds ⟨hy₀, hne⟩))
  set φ : Euc d → ℝ := fun y => max 0 (r / 2 - ‖y - y₀‖) with hφdef
  have hφc : Continuous φ := by fun_prop
  have hφsupp : tsupport φ ⊆ closedBall y₀ (r / 2) := by
    refine closure_minimal ?_ isClosed_closedBall
    intro y hy
    rw [mem_closedBall, dist_eq_norm]
    by_contra hlt
    exact hy (max_eq_left (by linarith [not_le.mp hlt]))
  have hsubB : tsupport φ ⊆ ball y₀ r := hφsupp.trans (closedBall_subset_ball (half_lt_self hr))
  have hφcs : HasCompactSupport φ :=
    (isCompact_closedBall y₀ (r / 2)).of_isClosed_subset (isClosed_tsupport _) hφsupp
  have hsubW : tsupport φ ⊆ W := fun y hy => (hball y (hsubB hy)).2.1
  have hφnn : ∀ y, 0 ≤ φ y := fun y => le_max_left _ _
  have hmain := integral_occupationMeasure_mul hd hW hb hx hφc hφcs hsubW
  have hLHS : 0 ≤ ∫ u, φ u ∂occupationMeasure W x := integral_nonneg hφnn
  have hcont : Continuous fun y => -(domainGreen W x y * φ y) := by
    refine ContinuousOn.continuous_of_tsupport_subset (s := W \ {x}) ?_ hO ?_
    · exact ((continuousOn_domainGreen hd hW hb hx).mul hφc.continuousOn).neg
    · have h1 : tsupport (fun y => -(domainGreen W x y * φ y)) ⊆ tsupport φ := by
        refine closure_minimal ?_ (isClosed_tsupport _)
        intro y hy
        exact subset_tsupport φ fun hzero => hy (by simp [hzero])
      exact fun y hy => (hball y (hsubB (h1 hy))).2
  have hpos : 0 < ∫ y, -(domainGreen W x y * φ y) := by
    refine hcont.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := y₀) ?_ ?_ ?_
    · refine HasCompactSupport.intro (isCompact_closedBall y₀ (r / 2)) fun y hy => ?_
      have : φ y = 0 := image_eq_zero_of_notMem_tsupport fun h => hy (hφsupp h)
      simp [this]
    · intro y
      by_cases hy : φ y = 0
      · simp [hy]
      · have hyB := hsubB (subset_tsupport φ hy)
        have := (hball y hyB).1
        have h2 := hφnn y
        simp only [Pi.zero_apply]
        nlinarith
    · have hφ0 : φ y₀ = r / 2 := by
        simp only [hφdef, sub_self, norm_zero, sub_zero]
        exact max_eq_right (half_pos hr).le
      show -(domainGreen W x y₀ * φ y₀) ≠ 0
      rw [hφ0]
      have := half_pos hr
      exact ne_of_gt (by nlinarith)
  rw [integral_neg] at hpos
  linarith

lemma ae_ne_restrict [Nontrivial (Euc d)] (x : Euc d) (W : Set (Euc d)) :
    ∀ᵐ y ∂volume.restrict W, y ≠ x :=
  ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (measure_singleton x))

/-- The occupation measure of a bounded open set has density `G_W(x, ·)` on `W`. -/
theorem occupationMeasure_eq_withDensity (hd : 2 ≤ d) (hW : IsOpen W) (hb : Bornology.IsBounded W)
    (hx : x ∈ W) :
    occupationMeasure W x =
      (volume.restrict W).withDensity fun y => ENNReal.ofReal (domainGreen W x y) := by
  have hd1 : 1 ≤ d := by omega
  have := nontrivial_euc hd1
  have hfin : IsFiniteMeasure (occupationMeasure W x) := isFiniteMeasure_occupationMeasure hd1 hW hb x
  have hGm := measurable_domainGreen (d := d) hW x
  refine measure_eq_of_compactSupport hW hb (occupationMeasure_compl hW x) ?_ ?_
  · rw [withDensity_apply _ hW.measurableSet.compl, Measure.restrict_restrict hW.measurableSet.compl]
    simp
  · intro φ hφ hnn hc hsub
    obtain ⟨M, hM⟩ := hφ.bounded_above_of_compact_support hc
    have hmain := integral_occupationMeasure_mul hd hW hb hx hφ hc hsub
    rw [lintegral_withDensity_eq_lintegral_mul _ hGm.ennreal_ofReal hφ.measurable.ennreal_ofReal]
    have hpt : ((fun y => ENNReal.ofReal (domainGreen W x y)) * fun y => ENNReal.ofReal (φ y))
        =ᵐ[volume.restrict W] fun y => ENNReal.ofReal (domainGreen W x y * φ y) := by
      filter_upwards [ae_ne_restrict x W, ae_restrict_mem hW.measurableSet] with y hy hyB
      rw [ENNReal.ofReal_mul (domainGreen_nonneg hd hW hb hx hyB hy)]
      rfl
    rw [lintegral_congr_ae hpt]
    have hφm : Integrable φ (occupationMeasure W x) := by
      refine Integrable.of_bound (C := M) hφ.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
      simpa using hM y
    have hGi : Integrable (fun y => domainGreen W x y * φ y) (volume.restrict W) :=
      (integrable_domainGreen_mul hd hW hb hx hφ hc hsub).restrict
    have hGφ : 0 ≤ᵐ[volume.restrict W] fun y => domainGreen W x y * φ y := by
      filter_upwards [ae_ne_restrict x W, ae_restrict_mem hW.measurableSet] with y hy hyB
      exact mul_nonneg (domainGreen_nonneg hd hW hb hx hyB hy) (hnn y)
    have hset : ∫ y in W, domainGreen W x y * φ y = ∫ y, domainGreen W x y * φ y := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
      have : φ y = 0 := image_eq_zero_of_notMem_tsupport fun h => hy (hsub h)
      rw [this, mul_zero]
    rw [← ofReal_integral_eq_lintegral_ofReal hφm (Eventually.of_forall hnn),
      ← ofReal_integral_eq_lintegral_ofReal hGi hGφ, hmain, hset]

/-- **Existence of Green functions** (request Q59): every bounded open set has a Green function in the frozen sense,
namely `G_W(x,y) = Γ(x - y) - E_x[Γ(B_{τ_W} - y)]` (Convention 9.0(d); no regularity of the boundary is needed). -/
theorem isGreenFunction_domainGreen (hd : 2 ≤ d) (hW : IsOpen W) (hb : Bornology.IsBounded W) :
    IsGreenFunction W fun x y => ENNReal.ofReal (domainGreen W x y) := by
  intro x hx
  refine ⟨ENNReal.continuous_ofReal.comp_continuousOn (continuousOn_domainGreen hd hW hb hx), fun g hg => ?_⟩
  rw [← lintegral_occupationMeasure hW x hg, occupationMeasure_eq_withDensity hd hW hb hx,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_domainGreen hW x).ennreal_ofReal hg]
  rfl

/-- `O.indicator f` is measurable if `f` is continuous on the open set `O`. -/
lemma measurable_indicator_of_continuousOn {O : Set (Euc d)} (hO : IsOpen O) {f : Euc d → ℝ≥0∞}
    (hf : ContinuousOn f O) : Measurable (O.indicator f) := by
  classical
  have := hf.measurable_piecewise (continuousOn_const (c := (0 : ℝ≥0∞))) hO.measurableSet
  rwa [show O.piecewise f (fun _ => (0 : ℝ≥0∞)) = O.indicator f by
    funext y; by_cases hy : y ∈ O <;> simp [hy]] at this

/-- **Uniqueness of the Green function**: any Green function of `W` in the frozen sense is `G_W` off the pole. -/
theorem IsGreenFunction.eq_ofReal_domainGreen (hd : 2 ≤ d) (hW : IsOpen W) (hb : Bornology.IsBounded W)
    {G : Euc d → Euc d → ℝ≥0∞} (hG : IsGreenFunction W G) (hx : x ∈ W) {y : Euc d} (hy : y ∈ W) (hyx : y ≠ x) :
    G x y = ENNReal.ofReal (domainGreen W x y) := by
  have hd1 : 1 ≤ d := by omega
  have := nontrivial_euc hd1
  set O : Set (Euc d) := W \ {x} with hO
  have hOo : IsOpen O := hW.sdiff isClosed_singleton
  obtain ⟨hc₁, hocc₁⟩ := hG x hx
  obtain ⟨hc₂, hocc₂⟩ := isGreenFunction_domainGreen hd hW hb x hx
  have hm₁ := measurable_indicator_of_continuousOn hOo hc₁
  have hm₂ := measurable_indicator_of_continuousOn hOo hc₂
  have hae₁ : O.indicator (G x) =ᵐ[volume.restrict W] G x := by
    filter_upwards [ae_ne_restrict x W, ae_restrict_mem hW.measurableSet] with z hz hzW
    rw [indicator_of_mem (show z ∈ O from ⟨hzW, hz⟩)]
  have hae₂ : O.indicator (fun z => ENNReal.ofReal (domainGreen W x z)) =ᵐ[volume.restrict W]
      fun z => ENNReal.ofReal (domainGreen W x z) := by
    filter_upwards [ae_ne_restrict x W, ae_restrict_mem hW.measurableSet] with z hz hzW
    rw [indicator_of_mem (show z ∈ O from ⟨hzW, hz⟩)]
  have hseq : O.indicator (G x) =ᵐ[volume.restrict W]
      O.indicator (fun z => ENNReal.ofReal (domainGreen W x z)) := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hm₁ hm₂ fun s hs _ => ?_
    have h₁ := hocc₁ (s.indicator 1) (measurable_one.indicator hs)
    have h₂ := hocc₂ (s.indicator 1) (measurable_one.indicator hs)
    rw [h₁] at h₂
    rw [← lintegral_indicator hs, ← lintegral_indicator hs]
    calc ∫⁻ z, s.indicator (O.indicator (G x)) z ∂volume.restrict W
        = ∫⁻ z, G x z * s.indicator 1 z ∂volume.restrict W := by
          refine lintegral_congr_ae ?_
          filter_upwards [hae₁] with z hz
          by_cases hzs : z ∈ s <;> simp [hzs, hz]
      _ = ∫⁻ z, ENNReal.ofReal (domainGreen W x z) * s.indicator 1 z ∂volume.restrict W := h₂
      _ = _ := by
          refine lintegral_congr_ae ?_
          filter_upwards [hae₂] with z hz
          by_cases hzs : z ∈ s <;> simp [hzs, hz]
  have hseq' : O.indicator (G x) =ᵐ[volume.restrict O]
      O.indicator (fun z => ENNReal.ofReal (domainGreen W x z)) :=
    ae_restrict_of_ae_restrict_of_subset sdiff_subset hseq
  have heq := Measure.eqOn_open_of_ae_eq hseq' hOo
    (hc₁.congr fun z hz => indicator_of_mem hz _) (hc₂.congr fun z hz => indicator_of_mem hz _)
  have hyO : y ∈ O := ⟨hy, hyx⟩
  have := heq hyO
  rwa [indicator_of_mem hyO, indicator_of_mem hyO] at this

/-- Domain monotonicity of the occupation measure. -/
theorem lintegral_occupationMeasure_le_of_subset {W' : Set (Euc d)} (hW' : IsOpen W') (hW : IsOpen W)
    (hsub : W' ⊆ W) (x : Euc d) {h : Euc d → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ y, h y ∂occupationMeasure W' x ≤ ∫⁻ y, W'.indicator h y ∂occupationMeasure W x := by
  rw [lintegral_occupationMeasure hW' x hh, lintegral_occupationMeasure hW x (hh.indicator hW'.measurableSet),
    brownianLIntegral, brownianLIntegral]
  refine lintegral_mono fun ω => ?_
  rw [occupationIntegral, occupationIntegral]
  refine lintegral_mono fun t => ?_
  by_cases ht : (t.toNNReal : ℝ≥0∞) < pathExitTime W' (startAt x ω)
  · have h1 : (startAt x ω t.toNNReal) ∈ W' := mem_of_lt_pathExitTime ht
    have h2 : (t.toNNReal : ℝ≥0∞) < pathExitTime W (startAt x ω) :=
      ht.trans_le (pathExitTime_le_of_subset hsub _)
    rw [indicator_of_mem (show t ∈ _ from ht), indicator_of_mem (show t ∈ _ from h2), indicator_of_mem h1]
  · rw [indicator_of_notMem (show t ∉ _ from ht)]
    exact zero_le

end Domain

section Ball

variable {q x : Euc d} {R : ℝ}

/-- **Occupation identity on a ball**: `∫ φ dm = ∫_B G_B(x,y) φ(y) dy` for `φ` continuous with compact support in `B`. -/
theorem integral_occupationMeasure_ball (hd : 2 ≤ d) (hR : 0 < R) (hx : x ∈ ball q R) {φ : Euc d → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) (hsub : tsupport φ ⊆ ball q R) :
    ∫ u, φ u ∂occupationMeasure (ball q R) x = ∫ y in ball q R, ballGreen d q R x y * φ y := by
  rw [integral_occupationMeasure_mul hd isOpen_ball isBounded_ball hx hφ hc hsub,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ ball q R
    · simp only [domainGreen, exitPotential, integral_fundamentalSolution_exit_ball hd hR hx hy, ballGreen]
    · have : φ y = 0 := image_eq_zero_of_notMem_tsupport fun h => hy (hsub h)
      simp [this]
  · intro y hy
    have : φ y = 0 := image_eq_zero_of_notMem_tsupport fun h => hy (hsub h)
    rw [this, mul_zero]

/-- `y ↦ G_B(x,y)` is continuous on `B ∖ {x}`. -/
theorem continuousOn_ballGreen (hd : 2 ≤ d) (hR : 0 < R) (hx : x ∈ ball q R) :
    ContinuousOn (fun y => ballGreen d q R x y) (ball q R \ {x}) := by
  refine ContinuousOn.sub ?_ ?_
  · intro y hy
    have hyx : x - y ≠ 0 := sub_ne_zero.2 (Ne.symm hy.2)
    have hpos : 0 < ‖x - y‖ ^ 2 := by have := norm_pos_iff.2 hyx; positivity
    have : ContinuousAt (fun y => newtonProfile d (‖x - y‖ ^ 2)) y :=
      ContinuousAt.comp (f := fun y : Euc d => ‖x - y‖ ^ 2) (g := newtonProfile d)
        (continuousAt_newtonProfile hd hpos) (by fun_prop)
    exact this.continuousWithinAt
  · intro y hy
    have hpos := ballReflectionSq_pos hR hx hy.1
    have : ContinuousAt (fun y => newtonProfile d (ballReflectionSq q R x y)) y :=
      ContinuousAt.comp (f := fun y : Euc d => ballReflectionSq q R x y) (g := newtonProfile d)
        (continuousAt_newtonProfile hd hpos) (continuous_ballReflectionSq_right q R x).continuousAt
    exact this.continuousWithinAt

theorem measurable_ballGreen_right (q : Euc d) (R : ℝ) (x : Euc d) :
    Measurable fun y => ballGreen d q R x y :=
  (measurable_fundamentalSolution.comp (measurable_const.sub measurable_id)).sub
    (measurable_ballGreenCorrector_right q R x)

/-- The occupation measure of a ball has density `G_B(x, ·)` on the ball. -/
theorem occupationMeasure_ball (hd : 2 ≤ d) (hR : 0 < R) (hx : x ∈ ball q R) :
    occupationMeasure (ball q R) x =
      (volume.restrict (ball q R)).withDensity fun y => ENNReal.ofReal (ballGreen d q R x y) := by
  rw [occupationMeasure_eq_withDensity hd isOpen_ball isBounded_ball hx]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
  simp only [domainGreen, exitPotential, integral_fundamentalSolution_exit_ball hd hR hx hy, ballGreen]

/-- **`IsGreenFunction` for the explicit Green function of a ball** (requests Q59; Convention 9.0(d)). -/
theorem isGreenFunction_ball (hd : 2 ≤ d) (hR : 0 < R) :
    IsGreenFunction (ball q R) fun x y => ENNReal.ofReal (ballGreen d q R x y) := by
  intro x hx
  refine ⟨ENNReal.continuous_ofReal.comp_continuousOn (continuousOn_ballGreen hd hR hx), fun g hg => ?_⟩
  rw [← lintegral_occupationMeasure isOpen_ball x hg, occupationMeasure_ball hd hR hx,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_ballGreen_right q R x).ennreal_ofReal hg]
  rfl

end Ball

end ParameterizedWalk
