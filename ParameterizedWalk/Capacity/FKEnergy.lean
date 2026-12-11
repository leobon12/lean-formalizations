import ParameterizedWalk.Capacity.CapacityBall
import ParameterizedWalk.Capacity.FineSupportNull

/-!
# Feynman–Kac functions as Green potentials, and their energies (packet PW2-C1, module C10a)

On a ball `B = B_R(q)` with `B̄ ⊆ D`, for `µ` with the decay condition and the boundary datum `g ≡ 1` on `B̄`:

* `one_sub_feynmanKacValue_eq`: `1 - u_λ = G_B[λ u_λ µ]` on `B` (`fkRiesz` is the Riesz measure `λ u_λ µ`);
* `hasDecayBound_fkRiesz`: the Riesz measures have the decay bound (with `δ' = max δ 1/2 > 0`);
* `fkEnergy λ = ∫_B |∇G_B σ_λ|²` and, when `µ` is carried by `B̄_r(q)`, `r < R`:
  `fkEnergy_eq` (`= ∫ G_Bσ_λ dσ_λ`) and **`integral_norm_gradient_sub_sq_le`**:
  `∫_B |∇(G_Bσ_λ' - G_Bσ_λ)|² ≤ fkEnergy λ' - fkEnergy λ` for `λ ≤ λ'` (the energies are increasing).
-/

open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped ENNReal NNReal Topology InnerProductSpace

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-- The decay condition is monotone in the exponent. -/
theorem decayCondition_mono_delta' (hd : 1 ≤ d) {D : Set (Euc d)} {μ : Measure (Euc d)} {δ δ' C : ℝ}
    (h : DecayCondition D μ δ C) (hδ : δ ≤ δ') (hδ' : δ' < 1) : DecayCondition D μ δ' C := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨h0, _, hC, hμ⟩ := h
  refine ⟨h0.trans hδ, hδ', hC, fun z hz r hr hr1 => (hμ z hz r hr hr1).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  exact Real.rpow_le_rpow_of_exponent_ge' hr hr1.le (by linarith) (by linarith)

/-- The Riesz measure `λ u_λ µ` of `1 - u_λ` (`u_λ = feynmanKacValue (measurePCAF µ D) λ g B`). -/
noncomputable def fkRiesz (μ : Measure (Euc d)) (D : Set (Euc d)) (lam : ℝ) (g : Euc d → ℝ) (q : Euc d) (R : ℝ) :
    Measure (Euc d) :=
  μ.withDensity fun y => ENNReal.ofReal (lam * feynmanKacValue (measurePCAF μ D) lam g (ball q R) y)

/-- The Dirichlet energy `∫_B |∇G_B σ_λ|²` of `1 - u_λ`. -/
noncomputable def fkEnergy (μ : Measure (Euc d)) (D : Set (Euc d)) (lam : ℝ) (g : Euc d → ℝ) (q : Euc d) (R : ℝ) : ℝ :=
  ∫ x in ball q R, ‖gradient (measureBallGreenPotential d q R (fkRiesz μ D lam g q R)) x‖ ^ 2

section FK

variable {μ : Measure (Euc d)} {D : Set (Euc d)} {δ C lam : ℝ} {q : Euc d} {R r : ℝ} {g : Euc d → ℝ}

theorem integral_exit_eq_one (hd : 1 ≤ d) (hR : 0 < R) (hg1 : ∀ y ∈ closedBall q R, g y = 1) {x : Euc d}
    (hx : x ∈ closedBall q R) :
    ∫ ω, g (startAt x ω (pathExitTime (ball q R) (startAt x ω)).toNNReal) ∂euclideanWienerLaw d = 1 := by
  have : (fun ω => g (startAt x ω (pathExitTime (ball q R) (startAt x ω)).toNNReal)) =ᵐ[euclideanWienerLaw d]
      fun _ => (1 : ℝ) := by
    filter_upwards [ae_exit_mem_closedBall hd hR hx] with ω hω
    exact hg1 _ hω
  rw [integral_congr_ae this]
  simp

variable (hd : 2 ≤ d) (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hμ : μ Dᶜ = 0) (h : DecayCondition D μ δ C)
  (hR : 0 < R) (hBD : closedBall q R ⊆ D) (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g)
  (hg1 : ∀ y ∈ closedBall q R, g y = 1)
include hd hD hDb hμ h hR hBD hg hgc hg1

/-- **`1 - u_λ = G_B[λ u_λ µ]` on `B`.** -/
theorem one_sub_feynmanKacValue_eq (hlam : 0 ≤ lam) {x : Euc d} (hx : x ∈ ball q R) :
    1 - feynmanKacValue (measurePCAF μ D) lam g (ball q R) x =
      measureBallGreenPotential d q R (fkRiesz μ D lam g q R) x := by
  have hd1 : 1 ≤ d := by omega
  have hadd := feynmanKacValue_add_eq hd hD hDb hμ h hlam hR hBD hg hgc hx
  rw [integral_exit_eq_one hd1 hR hg1 (ball_subset_closedBall hx)] at hadd
  set u := feynmanKacValue (measurePCAF μ D) lam g (ball q R)
  have huc : Continuous u := continuous_feynmanKacValue hd hD hDb hμ h hlam hR hBD hg hgc
  have hu01 : ∀ y ∈ ball q R, 0 ≤ u y ∧ u y ≤ 1 := fun y hy =>
    feynmanKacValue_mem_Icc hd1 hR hg1 hlam (ball_subset_closedBall hy) _
  unfold measureBallGreenPotential fkRiesz
  have hfm : Measurable fun y => ENNReal.ofReal (lam * u y) := (measurable_const.mul huc.measurable).ennreal_ofReal
  rw [restrict_withDensity measurableSet_ball, integral_withDensity_eq_integral_toReal_smul hfm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hcongr : ∫ y in ball q R, (ENNReal.ofReal (lam * u y)).toReal • ballGreen d q R x y ∂μ =
      lam * ∫ y in ball q R, ballGreen d q R x y * u y ∂μ := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_ball fun y hy => ?_
    rw [ENNReal.toReal_ofReal (mul_nonneg hlam (hu01 y hy).1), smul_eq_mul]
    ring
  rw [hcongr]
  linarith

omit hD hDb hμ hg hgc in
/-- The Riesz measures have the decay bound on the ball. -/
theorem hasDecayBound_fkRiesz (hlam : 0 ≤ lam) :
    HasDecayBound ((fkRiesz μ D lam g q R).restrict (ball q R)) (max δ (1 / 2))
      (lam * (2 ^ ((d : ℝ) - max δ (1 / 2)) * max C (μ (ball q R)).toReal)) := by
  have hd1 : 1 ≤ d := by omega
  have h' := decayCondition_mono_delta' hd1 h (le_max_left δ (1 / 2)) (max_lt h.2.1 (by norm_num))
  have hB := HasDecayBound.of_decayCondition h' hd1 (ball_subset_closedBall.trans hBD) isBounded_ball
  unfold fkRiesz
  rw [restrict_withDensity measurableSet_ball]
  refine hB.withDensity_restrict hlam fun y hy => ENNReal.ofReal_le_ofReal ?_
  have := feynmanKacValue_mem_Icc hd1 hR hg1 hlam (ball_subset_closedBall hy) (measurePCAF μ D)
  nlinarith

omit hd hD hDb hμ h hR hBD hg hgc hg1 in
/-- The Riesz measure is carried by `B̄_r(q)` when `µ` is. -/
theorem fkRiesz_compl (hμr : μ (closedBall q r)ᶜ = 0) : fkRiesz μ D lam g q R (closedBall q r)ᶜ = 0 :=
  withDensity_absolutelyContinuous _ _ hμr

/-- The Feynman–Kac values decrease in `λ`. -/
theorem feynmanKacValue_anti {lam lam' : ℝ} (hlam : 0 ≤ lam) (hll : lam ≤ lam') {x : Euc d}
    (hx : x ∈ closedBall q R) :
    feynmanKacValue (measurePCAF μ D) lam' g (ball q R) x ≤ feynmanKacValue (measurePCAF μ D) lam g (ball q R) x := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨hfin, -⟩ := h.setup hd1 hDb hμ
  rw [feynmanKacValue_eq_integral_exp hd1 hR hg1 hx, feynmanKacValue_eq_integral_exp hd1 hR hg1 hx]
  have hAX : AEMeasurable (fun ω => measurePCAF μ D (startAt x ω) (pathExitTime (ball q R) (startAt x ω)).toNNReal)
      (euclideanWienerLaw d) := by
    have hcA : ∀ᵐ ω ∂euclideanWienerLaw d, Continuous (measurePCAF μ D (startAt x ω)) := by
      filter_upwards [(isRevuzPCAF_measurePCAF_of_decayCondition hd hD hDb hμ h).pathwise x (hBD hx)] with ω hω
        using hω.2.2.1
    exact aemeasurable_comp_time (measurable_measurePCAF hd1 hD) hcA
      (isStoppingTime_pathExitTime isOpen_ball x).measurable'.ennreal_toNNReal
  have hint : ∀ c : ℝ, 0 ≤ c → Integrable (fun ω => Real.exp (-(c * (measurePCAF μ D (startAt x ω)
      (pathExitTime (ball q R) (startAt x ω)).toNNReal : ℝ)))) (euclideanWienerLaw d) := by
    intro c hc
    refine Integrable.of_bound (C := 1) (Real.measurable_exp.comp_aemeasurable
      ((hAX.coe_nnreal_real.const_mul c).neg)).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
    exact mul_nonneg hc (NNReal.coe_nonneg _)
  refine integral_mono (hint lam' (hlam.trans hll)) (hint lam hlam) fun ω => ?_
  refine Real.exp_le_exp.2 (neg_le_neg ?_)
  exact mul_le_mul_of_nonneg_right hll (NNReal.coe_nonneg _)

end FK

/-! ### The energies -/

section Energy

variable {μ : Measure (Euc d)} {D : Set (Euc d)} {δ C : ℝ} {q : Euc d} {R r : ℝ} {g : Euc d → ℝ}
variable (hd : 2 ≤ d) (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hμ : μ Dᶜ = 0) (h : DecayCondition D μ δ C)
  (hR : 0 < R) (hBD : closedBall q R ⊆ D) (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g)
  (hg1 : ∀ y ∈ closedBall q R, g y = 1) (hrR : r < R) (hμr : μ (closedBall q r)ᶜ = 0)
include hd hD hDb hμ h hR hBD hg hgc hg1 hrR hμr

omit hD hDb hμ hg hgc in
theorem isFiniteMeasure_fkRiesz {lam : ℝ} (hlam : 0 ≤ lam) : IsFiniteMeasure (fkRiesz μ D lam g q R) := by
  have hB := hasDecayBound_fkRiesz hd h hR hBD hg1 hlam
  have hball : fkRiesz μ D lam g q R (ball q R)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.2 (closedBall_subset_ball hrR)) (fkRiesz_compl hμr)
  refine ⟨?_⟩
  calc fkRiesz μ D lam g q R univ ≤ fkRiesz μ D lam g q R (ball q R) + fkRiesz μ D lam g q R (ball q R)ᶜ :=
        measure_univ_le_add_compl _
    _ = (fkRiesz μ D lam g q R).restrict (ball q R) (ball q R) := by
        rw [hball, add_zero, Measure.restrict_apply_self]
    _ < ⊤ := hB.measure_lt_top_of_isBounded isBounded_ball

omit hrR in
theorem fkRiesz_decay_pos : 0 < max δ (1 / 2) ∧ max δ (1 / 2) < 1 :=
  ⟨lt_max_of_lt_right (by norm_num), max_lt h.2.1 (by norm_num)⟩

/-- `1 - u_λ = G_Bσ_λ` lies in `[0,1]` on `B̄`, hence is integrable for the Riesz measures. -/
theorem integrable_measureBallGreenPotential_fkRiesz {lam lam' : ℝ} (hlam : 0 ≤ lam) (hlam' : 0 ≤ lam') :
    Integrable (measureBallGreenPotential d q R (fkRiesz μ D lam' g q R)) (fkRiesz μ D lam g q R) := by
  have := isFiniteMeasure_fkRiesz hd h hR hBD hg1 hrR hμr hlam
  have hB' := hasDecayBound_fkRiesz hd h hR hBD hg1 hlam'
  have hpos := fkRiesz_decay_pos hd hD hDb hμ h hR hBD hg hgc hg1 hμr
  have hcont := continuousOn_measureBallGreenPotential hd hR hpos.1 hpos.2
    (by positivity : (0 : ℝ) ≤ lam' * (2 ^ ((d : ℝ) - max δ (1 / 2)) * max C (μ (ball q R)).toReal)) hB'
  have hsub : closedBall q r ⊆ closedBall q R := closedBall_subset_closedBall hrR.le
  have hon : IntegrableOn (measureBallGreenPotential d q R (fkRiesz μ D lam' g q R)) (closedBall q r)
      (fkRiesz μ D lam g q R) := (hcont.mono hsub).integrableOn_compact (isCompact_closedBall q r)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem] at hon
  rw [ae_iff]
  exact fkRiesz_compl hμr

/-- **The energy identity** `fkEnergy λ = ∫ G_Bσ_λ dσ_λ`, and the mutual energies. -/
theorem integral_inner_fk {lam lam' : ℝ} (hlam : 0 ≤ lam) (hlam' : 0 ≤ lam') :
    ∫ x in ball q R, ⟪gradient (measureBallGreenPotential d q R (fkRiesz μ D lam g q R)) x,
      gradient (measureBallGreenPotential d q R (fkRiesz μ D lam' g q R)) x⟫_ℝ =
      ∫ x, measureBallGreenPotential d q R (fkRiesz μ D lam' g q R) x ∂(fkRiesz μ D lam g q R) := by
  have := isFiniteMeasure_fkRiesz hd h hR hBD hg1 hrR hμr hlam
  have hpos := fkRiesz_decay_pos hd hD hDb hμ h hR hBD hg hgc hg1 hμr
  set A₀ := 2 ^ ((d : ℝ) - max δ (1 / 2)) * max C (μ (ball q R)).toReal
  have hA₀ : 0 ≤ A₀ := mul_nonneg (by positivity) ((h.2.2.1.le).trans (le_max_left _ _))
  have hB := (hasDecayBound_fkRiesz hd h hR hBD hg1 hlam).mono_const
    (show lam * A₀ ≤ max lam lam' * A₀ from mul_le_mul_of_nonneg_right (le_max_left _ _) hA₀)
  have hB' := (hasDecayBound_fkRiesz hd h hR hBD hg1 hlam').mono_const
    (show lam' * A₀ ≤ max lam lam' * A₀ from mul_le_mul_of_nonneg_right (le_max_right _ _) hA₀)
  exact integral_inner_gradient_measureBallGreenPotential hd hR hpos.1 hpos.2
    (mul_nonneg (le_max_of_le_left hlam) hA₀) hB hB' hrR (fkRiesz_compl hμr) (fkRiesz_compl hμr)

/-- **Energies of the Feynman–Kac functions form an increasing Cauchy-type family**: for `λ ≤ λ'`,
`∫_B |∇(G_Bσ_λ' - G_Bσ_λ)|² ≤ E(λ') - E(λ)`. -/
theorem integral_norm_gradient_sub_sq_le {lam lam' : ℝ} (hlam : 0 ≤ lam) (hll : lam ≤ lam') :
    ∫ x in ball q R, ‖gradient (measureBallGreenPotential d q R (fkRiesz μ D lam' g q R)) x -
      gradient (measureBallGreenPotential d q R (fkRiesz μ D lam g q R)) x‖ ^ 2 ≤
        fkEnergy μ D lam' g q R - fkEnergy μ D lam g q R := by
  have hlam' : 0 ≤ lam' := hlam.trans hll
  set V := measureBallGreenPotential d q R (fkRiesz μ D lam g q R)
  set V' := measureBallGreenPotential d q R (fkRiesz μ D lam' g q R)
  have hpos := fkRiesz_decay_pos hd hD hDb hμ h hR hBD hg hgc hg1 hμr
  -- bounded continuous gradients on `B`
  have hgradV : ∀ {l : ℝ}, 0 ≤ l → ∃ M, 0 ≤ M ∧ ∀ x ∈ ball q R,
      ‖gradient (measureBallGreenPotential d q R (fkRiesz μ D l g q R)) x‖ ≤ M := fun {l} hl =>
    exists_norm_gradient_measureBallGreenPotential_le hd hR hpos.1 hpos.2
      (by positivity : (0 : ℝ) ≤ l * (2 ^ ((d : ℝ) - max δ (1 / 2)) * max C (μ (ball q R)).toReal))
      (hasDecayBound_fkRiesz hd h hR hBD hg1 hl) hrR (fkRiesz_compl hμr)
  have hcV : ∀ {l : ℝ}, 0 ≤ l →
      ContinuousOn (gradient (measureBallGreenPotential d q R (fkRiesz μ D l g q R))) (ball q R) := fun {l} hl =>
    (InnerProductSpace.toDual ℝ (Euc d)).symm.continuous.comp_continuousOn
      ((isC1HolderOn_measureBallGreenPotential hd hR hpos.1 hpos.2
        (by positivity : (0 : ℝ) ≤ l * (2 ^ ((d : ℝ) - max δ (1 / 2)) * max C (μ (ball q R)).toReal))
        (hasDecayBound_fkRiesz hd h hR hBD hg1 hl)).1.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)
  obtain ⟨M, hM0, hM⟩ := hgradV hlam
  obtain ⟨M', hM'0, hM'⟩ := hgradV hlam'
  have : IsFiniteMeasure (volume.restrict (ball q R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hintB : ∀ {F : Euc d → ℝ} {K : ℝ}, ContinuousOn F (ball q R) → (∀ x ∈ ball q R, |F x| ≤ K) →
      IntegrableOn F (ball q R) := by
    intro F K hF hK
    refine Integrable.of_bound (C := K) (hF.aestronglyMeasurable isOpen_ball.measurableSet) ?_
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
    rw [Real.norm_eq_abs]; exact hK x hx
  have hi1 : IntegrableOn (fun x => ‖gradient V' x‖ ^ 2) (ball q R) :=
    hintB ((hcV hlam').norm.pow 2) fun x hx => by
      rw [abs_of_nonneg (by positivity)]; exact pow_le_pow_left₀ (norm_nonneg _) (hM' x hx) 2
  have hi2 : IntegrableOn (fun x => 2 * ⟪gradient V' x, gradient V x⟫_ℝ) (ball q R) :=
    hintB (continuousOn_const.mul ((hcV hlam').inner (hcV hlam))) fun x hx => by
      rw [abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hM' x hx) (hM x hx) (norm_nonneg _) hM'0)) (by norm_num)
  have hi3 : IntegrableOn (fun x => ‖gradient V x‖ ^ 2) (ball q R) :=
    hintB ((hcV hlam).norm.pow 2) fun x hx => by
      rw [abs_of_nonneg (by positivity)]; exact pow_le_pow_left₀ (norm_nonneg _) (hM x hx) 2
  have hexp : ∫ x in ball q R, ‖gradient V' x - gradient V x‖ ^ 2 =
      fkEnergy μ D lam' g q R - 2 * (∫ x in ball q R, ⟪gradient V x, gradient V' x⟫_ℝ) + fkEnergy μ D lam g q R := by
    have hpt : ∀ x, ‖gradient V' x - gradient V x‖ ^ 2 =
        ‖gradient V' x‖ ^ 2 - 2 * ⟪gradient V' x, gradient V x⟫_ℝ + ‖gradient V x‖ ^ 2 := fun x =>
      norm_sub_sq_real _ _
    simp only [hpt]
    have hi12 : IntegrableOn (fun x => ‖gradient V' x‖ ^ 2 - 2 * ⟪gradient V' x, gradient V x⟫_ℝ) (ball q R) :=
      hi1.sub hi2
    rw [integral_add hi12 hi3, integral_sub hi1 hi2, integral_const_mul]
    simp only [fkEnergy, V, V']
    congr 2
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    exact real_inner_comm _ _
  -- the mutual energy dominates the smaller energy
  have hmut := integral_inner_fk hd hD hDb hμ h hR hBD hg hgc hg1 hrR hμr hlam hlam'
  have hself := integral_inner_fk hd hD hDb hμ h hR hBD hg hgc hg1 hrR hμr hlam hlam
  have hEeq : fkEnergy μ D lam g q R = ∫ x, V x ∂(fkRiesz μ D lam g q R) := by
    rw [← hself]
    simp only [fkEnergy, V, real_inner_self_eq_norm_sq]
  have hge : ∫ x, V x ∂(fkRiesz μ D lam g q R) ≤ ∫ x, V' x ∂(fkRiesz μ D lam g q R) := by
    refine integral_mono_ae (integrable_measureBallGreenPotential_fkRiesz hd hD hDb hμ h hR hBD hg hgc hg1 hrR hμr
      hlam hlam) (integrable_measureBallGreenPotential_fkRiesz hd hD hDb hμ h hR hBD hg hgc hg1 hrR hμr hlam hlam') ?_
    have hae : ∀ᵐ x ∂(fkRiesz μ D lam g q R), x ∈ closedBall q r := by
      rw [ae_iff]; exact fkRiesz_compl hμr
    filter_upwards [hae] with x hx
    have hxB : x ∈ ball q R := closedBall_subset_ball hrR hx
    show measureBallGreenPotential d q R (fkRiesz μ D lam g q R) x ≤
      measureBallGreenPotential d q R (fkRiesz μ D lam' g q R) x
    rw [← one_sub_feynmanKacValue_eq hd hD hDb hμ h hR hBD hg hgc hg1 hlam hxB,
      ← one_sub_feynmanKacValue_eq hd hD hDb hμ h hR hBD hg hgc hg1 hlam' hxB]
    have := feynmanKacValue_anti hd hD hDb hμ h hR hBD hg hgc hg1 hlam hll (ball_subset_closedBall hxB)
    linarith
  rw [hexp, hmut]
  linarith

end Energy

end ParameterizedWalk
