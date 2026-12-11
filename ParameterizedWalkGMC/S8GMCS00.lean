import ParameterizedWalk.Capacity.Basic
import ParameterizedWalk.Capacity.BallEnergy
import ParameterizedWalk.Analysis.BallGreenBound
import ParameterizedWalk.Analysis.DecayIntegral
import ParameterizedWalk.Brownian.BallGreenFunction
import ParameterizedWalk.Brownian.PCAFUniqueness

/-!
# The class `S₀₀` of [FOT11] for speed-2 Brownian motion killed outside `D` (packet PW2-G, Remark 1.5 (i))

Remark 1.5 of the revised paper: "(1.15) implies that `µ ∈ S₀₀` (finite measures of finite energy integral with bounded
1-potential) in the language of [FOT11]". [FOT11] §2.2: for a regular Dirichlet form `(E, F)` on `L²(X; m)`, a positive Radon
measure `µ` is *of finite energy integral* (`µ ∈ S₀`) if `∫ |v| dµ ≤ C √E₁(v, v)` for `v ∈ F ∩ C₀(X)`; its *1-potential*
`U₁µ ∈ F` is defined by `E₁(U₁µ, v) = ∫ ṽ dµ`; `S₀₀ = {µ ∈ S₀ : µ(X) < ∞, ‖U₁µ‖_∞ < ∞}`. Here `X = D`, `m = λ_D`, `E` is the
form of speed-2 Brownian motion killed on leaving `D` (generator `Δ`, ruling W8): `E₁(u, u) = ∫ |∇u|² + ∫ u²`, `F = H¹₀(D)`.

Mathlib has no `H¹₀`; the encodings (both standard equivalent forms):

* `IsFiniteEnergyIntegral D µ`: the inequality on the special standard core `C_c^∞(D)` (`IsCapTestFunction`) with PW2-C1's
  1-energy `energyOne` (equivalent to the `F ∩ C₀(D)` form by approximation in `E₁` and uniformly on compacts);
* `HasBoundedOnePotential D µ`: `U₁µ ≤ M` a.e., in the dual form `∫ R₁f dµ ≤ M ∫_D f` for all measurable `f ≥ 0`, where
  `R₁f(y) = E_y[∫_0^{τ_D} e^{−t} f(B_t) dt]` is the 1-resolvent of the killed process (`killedResolventOne`). Indeed
  `(U₁µ, f)_{L²} = E₁(U₁µ, R₁f) = ∫ R₁f dµ` ([FOT11] §2.2 with the resolvent of the process, §4.2), so the bound for all `f ≥ 0`
  is exactly `U₁µ ≤ M` a.e.;
* `IsS00 D µ`: `µ` lives on `D`, is finite, of finite energy integral, with bounded 1-potential.

`isS00_of_decayCondition`: the decay condition (1.15) implies `IsS00` (`d ≥ 2`, `D` bounded open). Proof: finiteness from
(1.15) on the bounded `D`; finite energy integral from the Green potential `v = G_Bµ` of a ball `B ⊇ D̄` (bounded gradient,
weak equation `∫_B ∇v·∇ψ = ∫ ψ dµ`) tested with `ψ = φ²`: `∫ φ² dµ ≤ ‖∇v‖_∞ E₁(φ, φ)`, then Cauchy–Schwarz; bounded
1-potential from `R₁ ≤ R₀`, domain monotonicity of the occupation measure, the ball Green function bound
`G_B(y, x) ≤ (4R/σ_d)|y − x|^{1−d}` (Lemma 9.4) and the uniform bound `sup_x ∫ |x − y|^{1−d} µ(dy) < ∞` from (1.15).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace ParameterizedWalkGMC

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

/-! ### Definitions -/

/-- **The 1-resolvent of speed-2 Brownian motion killed on leaving `D`**: `R₁f(y) = E_y[∫_0^{τ_D} e^{−t} f(B_t) dt]`. -/
noncomputable def killedResolventOne (D : Set (Euc d)) (f : Euc d → ℝ≥0∞) (y : Euc d) : ℝ≥0∞ :=
  brownianLIntegral y fun ω => ∫⁻ t in Ioi (0 : ℝ),
    {t : ℝ | (t.toNNReal : ℝ≥0∞) < pathExitTime D ω}.indicator
      (fun t => ENNReal.ofReal (Real.exp (-t)) * f (ω t.toNNReal)) t

/-- **Finite energy integral** ([FOT11] §2.2, the class `S₀`), on the core `C_c^∞(D)`:
`∫ |φ| dµ ≤ C √E₁(φ, φ)`. -/
def IsFiniteEnergyIntegral (D : Set (Euc d)) (μ : Measure (Euc d)) : Prop :=
  ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ φ : Euc d → ℝ, IsCapTestFunction D φ →
    ∫⁻ x, ENNReal.ofReal |φ x| ∂μ ≤ C * energyOne φ ^ (1 / 2 : ℝ)

/-- **Bounded 1-potential** ([FOT11] §2.2: `‖U₁µ‖_∞ < ∞`), in the dual form `⟨µ, R₁f⟩ = (U₁µ, f) ≤ M ∫_D f` for `f ≥ 0`. -/
def HasBoundedOnePotential (D : Set (Euc d)) (μ : Measure (Euc d)) : Prop :=
  ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ f : Euc d → ℝ≥0∞, Measurable f →
    ∫⁻ y, killedResolventOne D f y ∂μ ≤ M * ∫⁻ x in D, f x

/-- **The class `S₀₀`** of [FOT11] for speed-2 Brownian motion killed on leaving `D`: finite measures on `D` of finite energy
integral with bounded 1-potential. -/
def IsS00 (D : Set (Euc d)) (μ : Measure (Euc d)) : Prop :=
  μ Dᶜ = 0 ∧ μ univ ≠ ⊤ ∧ IsFiniteEnergyIntegral D μ ∧ HasBoundedOnePotential D μ

/-! ### The 1-resolvent is below the Green operator -/

theorem killedResolventOne_le (D : Set (Euc d)) (f : Euc d → ℝ≥0∞) (y : Euc d) :
    killedResolventOne D f y ≤ brownianLIntegral y (occupationIntegral D f) := by
  unfold killedResolventOne brownianLIntegral occupationIntegral
  refine lintegral_mono fun ω => setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
  refine indicator_le_indicator ?_
  have h1 : ENNReal.ofReal (Real.exp (-t)) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 (by linarith [mem_Ioi.1 ht]))
  calc ENNReal.ofReal (Real.exp (-t)) * f ((startAt y ω) t.toNNReal)
      ≤ 1 * f ((startAt y ω) t.toNNReal) := by gcongr
    _ = _ := one_mul _

/-! ### Finiteness -/

theorem measure_univ_ne_top_of_decayCondition {D : Set (Euc d)} (hDb : Bornology.IsBounded D) {μ : Measure (Euc d)}
    (hμ : μ Dᶜ = 0) {δ C : ℝ} (h : DecayCondition D μ δ C) : μ univ ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (measure_mono (show univ ⊆ D ∪ Dᶜ by simp) |>.trans (measure_union_le _ _))
  rw [hμ, add_zero]
  exact (measure_lt_top_of_isBounded h hDb).ne

/-! ### Finite energy integral -/

/-- **(1.15) gives finite energy integral**: `∫ φ² dµ ≤ ‖∇G_Bµ‖_∞ E₁(φ, φ)` for `φ ∈ C_c^∞(D)`, `B ⊇ D̄` a ball, then
Cauchy–Schwarz. -/
theorem isFiniteEnergyIntegral_of_decayCondition (hd : 2 ≤ d) {D : Set (Euc d)} (hDb : Bornology.IsBounded D)
    {μ : Measure (Euc d)} (hμ : μ Dᶜ = 0) {δ C : ℝ} (h : DecayCondition D μ δ C) : IsFiniteEnergyIntegral D μ := by
  have hd1 : 1 ≤ d := by omega
  have hfin : μ univ ≠ ⊤ := measure_univ_ne_top_of_decayCondition hDb hμ h
  have hfinM : IsFiniteMeasure μ := ⟨hfin.lt_top⟩
  obtain ⟨R, hR⟩ := hDb.subset_closedBall (0 : Euc d)
  set r : ℝ := max R 1 with hr
  set R' : ℝ := r + 1 with hR'
  have hDr : D ⊆ closedBall 0 r := hR.trans (closedBall_subset_closedBall (le_max_left _ _))
  have hr0 : 0 < r := lt_max_of_lt_right one_pos
  have hR'0 : 0 < R' := by positivity
  have hrR' : r < R' := by linarith
  have hDB : D ⊆ ball (0 : Euc d) R' := hDr.trans (closedBall_subset_ball hrR')
  set δ' : ℝ := max δ (1 / 2) with hδ'
  have hδ'0 : 0 < δ' := lt_max_of_lt_right (by norm_num)
  have hδ'1 : δ' < 1 := max_lt h.2.1 (by norm_num)
  have h' : DecayCondition D μ δ' C := decayCondition_of_le h hd1 (le_max_left _ _) hδ'1
  set A : ℝ := 2 ^ ((d : ℝ) - δ') * max C (μ D).toReal with hA
  have hA0 : 0 ≤ A := mul_nonneg (by positivity) (le_max_of_le_left h.2.2.1.le)
  have hμD : μ.restrict D = μ := Measure.restrict_eq_self_of_ae_mem (measure_eq_zero_iff_ae_notMem.1 hμ |>.mono
    fun x hx => by simpa using hx)
  have hdecD : HasDecayBound μ δ' A := by
    have := HasDecayBound.of_decayCondition h' hd1 subset_rfl hDb
    rwa [hμD] at this
  have hσ : HasDecayBound (μ.restrict (ball (0 : Euc d) R')) δ' A := hdecD.mono Measure.restrict_le_self
  have hσr : μ (closedBall (0 : Euc d) r)ᶜ = 0 := measure_mono_null (compl_subset_compl.2 hDr) hμ
  obtain ⟨Mg, hMg0, hMg⟩ := exists_norm_gradient_measureBallGreenPotential_le hd hR'0 hδ'0 hδ'1 hA0 hσ hrR' hσr
  have hweak := isWeakSolution_measureBallGreenPotential hd hR'0 hδ'0 hδ'1 hA0 hσ
  set v := measureBallGreenPotential d (0 : Euc d) R' μ with hv
  refine ⟨(μ univ * ENNReal.ofReal Mg) ^ (1 / 2 : ℝ), ?_, fun φ hφ => ?_⟩
  · exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.mul_ne_top hfin ENNReal.ofReal_ne_top)
  -- the test function `ψ = φ²`
  have hφB : IsCapTestFunction (ball (0 : Euc d) R') φ := hφ.mono hDB
  set ψ : Euc d → ℝ := fun x => φ x * φ x with hψdef
  have hψ := hφ.1.mul hφ.1
  have hψc : HasCompactSupport ψ := hφ.2.1.mul_right
  have hψB : tsupport ψ ⊆ ball (0 : Euc d) R' := (tsupport_mul_subset_left).trans hφB.2.2
  have hw := hweak ψ hψ hψc hψB
  simp only [integral_zero_measure, add_zero, sub_zero] at hw
  have hφ1 : ContDiff ℝ 1 φ := hφ.1.of_le (by simp)
  have hgψ : ∀ x, gradient ψ x = (2 * φ x) • gradient φ x := by
    intro x
    rw [hψdef, gradient_mul_of_mem isOpen_univ hφ1 hφ1.contDiffOn (mem_univ x), ← add_smul]
    ring_nf
  have hpt : ∀ x ∈ ball (0 : Euc d) R',
      ‖inner ℝ (gradient v x) (gradient ψ x)‖ ≤ Mg * (‖gradient φ x‖ ^ 2 + φ x ^ 2) := by
    intro x hx
    rw [hgψ x, inner_smul_right, Real.norm_eq_abs, abs_mul, abs_mul, abs_two]
    have h1 := abs_real_inner_le_norm (gradient v x) (gradient φ x)
    have h2 := hMg x hx
    have h3 : 2 * |φ x| * ‖gradient φ x‖ ≤ ‖gradient φ x‖ ^ 2 + φ x ^ 2 := by
      nlinarith [sq_nonneg (|φ x| - ‖gradient φ x‖), sq_abs (φ x)]
    calc 2 * |φ x| * |inner ℝ (gradient v x) (gradient φ x)|
        ≤ 2 * |φ x| * (‖gradient v x‖ * ‖gradient φ x‖) := by gcongr
      _ ≤ 2 * |φ x| * (Mg * ‖gradient φ x‖) := by gcongr
      _ = Mg * (2 * |φ x| * ‖gradient φ x‖) := by ring
      _ ≤ Mg * (‖gradient φ x‖ ^ 2 + φ x ^ 2) := by gcongr
  have hE := hφ.integrable_energy
  have hint : ∫ x, ψ x ∂μ ≤ Mg * ∫ x, (‖gradient φ x‖ ^ 2 + φ x ^ 2) := by
    rw [← hw]
    calc ∫ x in ball (0 : Euc d) R', inner ℝ (gradient v x) (gradient ψ x)
        ≤ ‖∫ x in ball (0 : Euc d) R', inner ℝ (gradient v x) (gradient ψ x)‖ := Real.le_norm_self _
      _ ≤ ∫ x in ball (0 : Euc d) R', Mg * (‖gradient φ x‖ ^ 2 + φ x ^ 2) :=
          norm_integral_le_of_norm_le (hE.const_mul Mg).integrableOn
            ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall hpt))
      _ ≤ ∫ x, Mg * (‖gradient φ x‖ ^ 2 + φ x ^ 2) :=
          setIntegral_le_integral (hE.const_mul Mg) (Eventually.of_forall fun x => by positivity)
      _ = Mg * ∫ x, (‖gradient φ x‖ ^ 2 + φ x ^ 2) := integral_const_mul _ _
  -- to `ℝ≥0∞`
  have hψint : Integrable ψ μ := hψ.continuous.integrable_of_hasCompactSupport hψc
  have hlin : ∫⁻ x, ENNReal.ofReal (φ x ^ 2) ∂μ ≤ ENNReal.ofReal Mg * energyOne φ := by
    have e1 : ∫⁻ x, ENNReal.ofReal (φ x ^ 2) ∂μ = ENNReal.ofReal (∫ x, ψ x ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hψint (ae_of_all _ fun x => mul_self_nonneg (φ x))]
      congr 1
      ext x
      rw [hψdef, sq]
    have e2 : energyOne φ = ENNReal.ofReal (∫ x, (‖gradient φ x‖ ^ 2 + φ x ^ 2)) := by
      rw [energyOne, ofReal_integral_eq_lintegral_ofReal hE (ae_of_all _ fun x => by positivity)]
    rw [e1, e2, ← ENNReal.ofReal_mul hMg0]
    exact ENNReal.ofReal_le_ofReal hint
  -- Cauchy–Schwarz
  have hgm : AEMeasurable (fun x => ENNReal.ofReal |φ x|) μ :=
    (hφ.1.continuous.abs.measurable.ennreal_ofReal).aemeasurable
  have hCS := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (f := fun _ => (1 : ℝ≥0∞)) (g := fun x => ENNReal.ofReal |φ x|) aemeasurable_const hgm
  have hsq : ∀ x, ENNReal.ofReal |φ x| ^ (2 : ℝ) = ENNReal.ofReal (φ x ^ 2) := fun x => by
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), Real.rpow_two, sq_abs]
  simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const, one_mul, hsq] at hCS
  refine hCS.trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_assoc]
  gcongr
  calc (∫⁻ x, ENNReal.ofReal (φ x ^ 2) ∂μ) ^ (1 / 2 : ℝ) ≤ (ENNReal.ofReal Mg * energyOne φ) ^ (1 / 2 : ℝ) := by
        gcongr
    _ = ENNReal.ofReal Mg ^ (1 / 2 : ℝ) * energyOne φ ^ (1 / 2 : ℝ) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)

/-! ### Bounded 1-potential -/

/-- **(1.15) gives a bounded 1-potential**: `∫ R₁f dµ ≤ M ∫_D f` for measurable `f ≥ 0`. -/
theorem hasBoundedOnePotential_of_decayCondition (hd : 2 ≤ d) {D : Set (Euc d)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {μ : Measure (Euc d)} (hμ : μ Dᶜ = 0) {δ C : ℝ} (h : DecayCondition D μ δ C) :
    HasBoundedOnePotential D μ := by
  have hd1 : 1 ≤ d := by omega
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hfin : μ univ ≠ ⊤ := measure_univ_ne_top_of_decayCondition hDb hμ h
  have hfinM : IsFiniteMeasure μ := ⟨hfin.lt_top⟩
  obtain ⟨R, hR⟩ := hDb.subset_ball (0 : Euc d)
  set R' : ℝ := max R 1 with hR'
  have hR'0 : 0 < R' := lt_max_of_lt_right one_pos
  have hDB : D ⊆ ball (0 : Euc d) R' := hR.trans (ball_subset_ball (le_max_left _ _))
  set δ' : ℝ := max δ (1 / 2) with hδ'
  have hδ'1 : δ' < 1 := max_lt h.2.1 (by norm_num)
  have h' : DecayCondition D μ δ' C := decayCondition_of_le h hd1 (le_max_left _ _) hδ'1
  set A : ℝ := 2 ^ ((d : ℝ) - δ') * max C (μ D).toReal with hA
  have hA0 : 0 ≤ A := mul_nonneg (by positivity) (le_max_of_le_left h.2.2.1.le)
  have hμD : μ.restrict D = μ := Measure.restrict_eq_self_of_ae_mem (measure_eq_zero_iff_ae_notMem.1 hμ |>.mono
    fun x hx => by simpa using hx)
  have hdecD : HasDecayBound μ δ' A := by
    have := HasDecayBound.of_decayCondition h' hd1 subset_rfl hDb
    rwa [hμD] at this
  -- the uniform potential bound
  set α : ℝ := (d : ℝ) - 1 with hα
  have hα0 : 0 ≤ α := by linarith
  have hαd : α < (d : ℝ) - δ' := by linarith
  set K₀ : ℝ≥0∞ := ENNReal.ofReal (2 ^ α * A / (1 - 2 ^ (-((d : ℝ) - δ' - α))) * (1 : ℝ) ^ ((d : ℝ) - δ' - α)) +
    μ univ with hK₀
  have hK₀ : K₀ ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hfin⟩
  have hpot : ∀ x : Euc d, ∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ (-α)) ∂μ ≤ K₀ := by
    intro x
    rw [← lintegral_add_compl _ (measurableSet_ball (x := x) (ε := 1))]
    refine add_le_add (hdecD.lintegral_ball_rpow_le hA0 hα0 hαd x one_pos) ?_
    calc ∫⁻ y in (ball x 1)ᶜ, ENNReal.ofReal (‖x - y‖ ^ (-α)) ∂μ ≤ ∫⁻ _ in (ball x 1)ᶜ, 1 ∂μ := by
          refine setLIntegral_mono' measurableSet_ball.compl fun y hy => ?_
          rw [mem_compl_iff, mem_ball, not_lt, dist_comm, dist_eq_norm] at hy
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one_of_one_le_of_nonpos hy (by linarith))
      _ ≤ μ univ := by
          rw [lintegral_one, Measure.restrict_apply_univ]
          exact measure_mono (subset_univ _)
  -- the kernel bound of Lemma 9.4
  have hσ := unitSphereArea_pos (d := d) hd1
  set κ : ℝ := 4 * R' / unitSphereArea d with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hker : ∀ y ∈ ball (0 : Euc d) R', ∀ x ∈ ball (0 : Euc d) R', x ≠ y →
      ballGreen d 0 R' y x ≤ κ * ‖x - y‖ ^ (-α) := by
    intro y hy x hx hxy
    have h1 := ballGreen_le hd hR'0 (ball_subset_closedBall hy) (ball_subset_closedBall hx) (Ne.symm hxy)
    rw [norm_fundamentalGradient_eq_rpow hd, norm_sub_rev y x, sub_zero] at h1
    have hy0 : 0 ≤ ‖y‖ := norm_nonneg y
    have hpow : 0 ≤ ‖x - y‖ ^ (-α) := Real.rpow_nonneg (norm_nonneg _) _
    refine h1.trans ?_
    rw [hκ, show -((d : ℝ) - 1) = -α by rw [hα]]
    have : 4 * (‖x - y‖ ^ (-α) / unitSphereArea d) * (R' - ‖y‖) ≤ 4 * (‖x - y‖ ^ (-α) / unitSphereArea d) * R' :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    refine this.trans (le_of_eq ?_)
    field_simp
  refine ⟨ENNReal.ofReal κ * K₀, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK₀, fun f hf => ?_⟩
  set g : Euc d → ℝ≥0∞ := D.indicator f with hg
  have hgm : Measurable g := hf.indicator hD.measurableSet
  have hstep : ∀ y ∈ D, killedResolventOne D f y ≤ ∫⁻ x, ENNReal.ofReal (κ * ‖x - y‖ ^ (-α)) * g x := by
    intro y hy
    have hyB : y ∈ ball (0 : Euc d) R' := hDB hy
    calc killedResolventOne D f y ≤ brownianLIntegral y (occupationIntegral D f) := killedResolventOne_le D f y
      _ = ∫⁻ x, f x ∂occupationMeasure D y := (lintegral_occupationMeasure hD y hf).symm
      _ ≤ ∫⁻ x, g x ∂occupationMeasure (ball (0 : Euc d) R') y :=
          lintegral_occupationMeasure_le_of_subset hD isOpen_ball hDB y hf
      _ = ∫⁻ x, ENNReal.ofReal (ballGreen d 0 R' y x) * g x ∂(volume.restrict (ball (0 : Euc d) R')) := by
          rw [occupationMeasure_ball hd hR'0 hyB,
            lintegral_withDensity_eq_lintegral_mul _ (measurable_ballGreen_right 0 R' y).ennreal_ofReal hgm]
          rfl
      _ ≤ ∫⁻ x, ENNReal.ofReal (κ * ‖x - y‖ ^ (-α)) * g x ∂(volume.restrict (ball (0 : Euc d) R')) := by
          refine lintegral_mono_ae ?_
          have hne : ∀ᵐ x ∂(volume.restrict (ball (0 : Euc d) R')), x ≠ y := by
            have : (volume : Measure (Euc d)) {y} = 0 := by
              have := nontrivial_euc hd1
              exact measure_singleton y
            exact ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 this |>.mono fun x hx => by simpa using hx)
          filter_upwards [hne, ae_restrict_mem measurableSet_ball] with x hxy hx
          gcongr
          exact hker y hyB x hx hxy
      _ ≤ ∫⁻ x, ENNReal.ofReal (κ * ‖x - y‖ ^ (-α)) * g x := lintegral_mono' Measure.restrict_le_self le_rfl
  have hjoint : AEMeasurable (Function.uncurry fun (y x : Euc d) => ENNReal.ofReal (κ * ‖x - y‖ ^ (-α)) * g x)
      (μ.prod volume) := by
    refine Measurable.aemeasurable ?_
    exact ((measurable_const.mul ((measurable_snd.sub measurable_fst).norm.pow_const _)).ennreal_ofReal).mul
      (hgm.comp measurable_snd)
  calc ∫⁻ y, killedResolventOne D f y ∂μ
      ≤ ∫⁻ y, ∫⁻ x, ENNReal.ofReal (κ * ‖x - y‖ ^ (-α)) * g x ∂volume ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 hμ] with y hy
        exact hstep y (by simpa using hy)
    _ = ∫⁻ x, ∫⁻ y, ENNReal.ofReal (κ * ‖x - y‖ ^ (-α)) * g x ∂μ ∂volume := lintegral_lintegral_swap hjoint
    _ ≤ ∫⁻ x, ENNReal.ofReal κ * K₀ * g x ∂volume := by
        refine lintegral_mono fun x => ?_
        have hm : Measurable fun y : Euc d => ENNReal.ofReal (‖x - y‖ ^ (-α)) :=
          ((measurable_const.sub measurable_id).norm.pow_const _).ennreal_ofReal
        calc ∫⁻ y, ENNReal.ofReal (κ * ‖x - y‖ ^ (-α)) * g x ∂μ
            = (∫⁻ y, ENNReal.ofReal κ * ENNReal.ofReal (‖x - y‖ ^ (-α)) ∂μ) * g x := by
              have hm2 : Measurable fun y : Euc d => ENNReal.ofReal κ * ENNReal.ofReal (‖x - y‖ ^ (-α)) :=
                measurable_const.mul hm
              rw [← lintegral_mul_const (g x) hm2]
              refine lintegral_congr fun y => ?_
              rw [ENNReal.ofReal_mul hκ0]
          _ = ENNReal.ofReal κ * (∫⁻ y, ENNReal.ofReal (‖x - y‖ ^ (-α)) ∂μ) * g x := by
              rw [lintegral_const_mul _ hm]
          _ ≤ ENNReal.ofReal κ * K₀ * g x := by gcongr; exact hpot x
    _ = ENNReal.ofReal κ * K₀ * ∫⁻ x in D, f x := by
        rw [lintegral_const_mul _ hgm, hg, lintegral_indicator hD.measurableSet]

/-! ### `(1.15) ⇒ µ ∈ S₀₀` -/

/-- **Remark 1.5 (i)**: a measure on a bounded open `D` with the decay condition (1.15) belongs to `S₀₀` of [FOT11] for speed-2
Brownian motion killed outside `D` (finite, of finite energy integral, with bounded 1-potential), `d ≥ 2`. -/
theorem isS00_of_decayCondition (hd : 2 ≤ d) {D : Set (Euc d)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {μ : Measure (Euc d)} (hμ : μ Dᶜ = 0) {δ C : ℝ} (h : DecayCondition D μ δ C) : IsS00 D μ :=
  ⟨hμ, measure_univ_ne_top_of_decayCondition hDb hμ h, isFiniteEnergyIntegral_of_decayCondition hd hDb hμ h,
    hasBoundedOnePotential_of_decayCondition hd hD hDb hμ h⟩

end ParameterizedWalkGMC
