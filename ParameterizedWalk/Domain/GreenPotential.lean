import ParameterizedWalk.Domain.ExitHarmonic
import ParameterizedWalk.Analysis.MeasurePotential
import ParameterizedWalk.Analysis.MeasureRegularity
import ParameterizedWalk.Analysis.WeylRegularity
import ParameterizedWalk.Analysis.HolderLocal

/-!
# Green potentials of measures on an arbitrary bounded open set (Paper Prop 9.7)

Paper Prop 9.7 (revised version, PDF p. 57): for a bounded domain `U` (no regularity) and `µ` with (9.1),
`u(x) = ∫_U G_U(x,y) dµ(y)` is in `C^{1,1-δ}_loc(U)`. Here `G_U = domainGreen U`,
`G_U(x,y) = Γ(x - y) - E_x[Γ(B_T - y)]`, and `u = domainGreenPotential U µ`.

Route (survey C, blueprint W5 Prop 9.7(b), without the symmetry (G2) of `G_U`):

* `integrable_domainGreen`: `y ↦ G_U(x,y)` is `µ|_U`-integrable (so `u` is a genuine integral), by Tonelli and the
  uniform bound `sup_z ∫ |Γ(z - y)| dµ|_U(y) < ∞` (`exists_lintegral_abs_fundamentalSolution_le`);
* `domainGreenPotential_eq`: `u = w - p` on `U`, where `w = Γ * (µ|_U)` (`measureNewtonPotential`) and, by Fubini,
  `p(x) = ∫_U E_x[Γ(B_T - y)] dµ(y) = E_x[w(B_T)]` is the exit expectation of `1_{∂U} w`;
* `p` is continuous in `U` and weakly harmonic in every ball `B̄ ⊆ U` (`Domain/ExitHarmonic.lean`), and
  `w ∈ C^{1,1-δ}` (`isC1HolderOn_measureNewtonPotential`); Weyl's lemma (`isC1HolderOn_of_isWeaklyHarmonicOn_sub`)
  on each ball and `isC1HolderOn_of_locally` give `u ∈ C^{1,1-δ}_loc(U)` (`isC1HolderOn_domainGreenPotential`).
-/

open MeasureTheory Metric Filter Set InnerProductSpace Laplacian
open scoped ENNReal NNReal Topology

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-- The Green potential `u(x) = ∫_U G_U(x,y) dµ(y)` of a measure `µ` on a bounded open set `U`
(Paper Prop 9.7; `G_U = domainGreen U`). -/
noncomputable def domainGreenPotential (U : Set (Euc d)) (μ : Measure (Euc d)) (x : Euc d) : ℝ :=
  ∫ y in U, domainGreen U x y ∂μ

/-- A measure with (9.1) restricted to a bounded set is a decay measure with bounded support. -/
theorem isDecayMeasure_restrict_of_isBounded {μ : Measure (Euc d)} {δ A : ℝ} {U : Set (Euc d)}
    (hμ : HasDecayBound (μ.restrict U) δ A) (hA : 0 ≤ A) (hb : Bornology.IsBounded U) :
    ∃ R : ℝ, 0 < R ∧ U ⊆ ball (0 : Euc d) R ∧ IsDecayMeasure (μ.restrict U) δ A R := by
  obtain ⟨R, hR⟩ := hb.subset_ball (0 : Euc d)
  refine ⟨max R 1, lt_of_lt_of_le one_pos (le_max_right _ _),
    hR.trans (ball_subset_ball (le_max_left _ _)), ⟨hμ, hA, ?_⟩⟩
  rw [Measure.restrict_apply measurableSet_ball.compl]
  refine measure_mono_null (fun y hy => ?_) measure_empty
  exact absurd (hR.trans (ball_subset_ball (le_max_left _ _)) hy.2) hy.1

/-- **Uniform bound**: `sup_{|z| ≤ ρ} ∫ |Γ(z - y)| dσ(y) < ∞` for a decay measure with bounded support. -/
theorem exists_lintegral_abs_fundamentalSolution_le (hd : 2 ≤ d) {σ : Measure (Euc d)} {δ A R : ℝ}
    (hσ : IsDecayMeasure σ δ A R) (hδ1 : δ < 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Euc d, ‖z‖ ≤ ρ →
      ∫⁻ y, ENNReal.ofReal |fundamentalSolution d (z - y)| ∂σ ≤ ENNReal.ofReal C := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set ρ' : ℝ := ρ + |R| + 1 with hρ'
  have hρ'1 : 1 ≤ ρ' := by have := abs_nonneg R; linarith
  obtain ⟨C₀, hC₀0, hC₀⟩ := exists_abs_fundamentalSolution_le_rpow hd (η := 1 / 2) (by norm_num) hρ'1
  set α : ℝ := (d : ℝ) - 2 + 1 / 2 with hα
  have hα0 : 0 ≤ α := by rw [hα]; linarith
  have hαd : α < (d : ℝ) - δ := by rw [hα]; linarith
  set K : ℝ := 2 ^ α * A / (1 - 2 ^ (-((d : ℝ) - δ - α))) * ρ' ^ ((d : ℝ) - δ - α) with hK
  have hK0 : 0 ≤ K := by
    have hq : (2 : ℝ) ^ (-((d : ℝ) - δ - α)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have := hσ.nonneg
    have : 0 ≤ 2 ^ α * A / (1 - 2 ^ (-((d : ℝ) - δ - α))) :=
      div_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) this) (by linarith)
    exact mul_nonneg this (Real.rpow_nonneg (by linarith) _)
  refine ⟨C₀ * K, mul_nonneg hC₀0 hK0, fun z hz => ?_⟩
  have hsupp : ∀ᵐ y ∂σ, y ∈ ball z ρ' := by
    filter_upwards [hσ.ae_mem_ball] with y hy
    rw [mem_ball, dist_zero_right] at hy
    rw [mem_ball, dist_eq_norm, norm_sub_rev]
    calc ‖z - y‖ ≤ ‖z‖ + ‖y‖ := norm_sub_le _ _
      _ < ρ' := by rw [hρ']; have := le_abs_self R; linarith
  calc ∫⁻ y, ENNReal.ofReal |fundamentalSolution d (z - y)| ∂σ
      ≤ ∫⁻ y in ball z ρ', ENNReal.ofReal (C₀ * ‖z - y‖ ^ (-α)) ∂σ := by
        rw [Measure.restrict_eq_self_of_ae_mem hsupp]
        refine lintegral_mono_ae ?_
        filter_upwards [hsupp] with y hy
        refine ENNReal.ofReal_le_ofReal (hC₀ _ ?_)
        rw [mem_ball, dist_eq_norm, norm_sub_rev] at hy
        exact hy.le
    _ = ENNReal.ofReal C₀ * ∫⁻ y in ball z ρ', ENNReal.ofReal (‖z - y‖ ^ (-α)) ∂σ := by
        rw [← lintegral_const_mul _ (measurable_norm_sub_rpow z α).ennreal_ofReal]
        refine lintegral_congr fun y => ?_
        rw [ENNReal.ofReal_mul hC₀0]
    _ ≤ ENNReal.ofReal C₀ * ENNReal.ofReal K := by
        gcongr
        exact hσ.decay.lintegral_ball_rpow_le hσ.nonneg hα0 hαd z (by linarith)
    _ = ENNReal.ofReal (C₀ * K) := (ENNReal.ofReal_mul hC₀0).symm

section Potential

variable {U : Set (Euc d)} {σ : Measure (Euc d)} {δ A R : ℝ}

/-- Joint integrability of `(ω, y) ↦ Γ(B_T(ω) - y)` (`x ∈ U` fixed) for the Fubini step. -/
theorem integrable_fundamentalSolution_exit_prod (hd : 2 ≤ d) (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (hσ : IsDecayMeasure σ δ A R) (hδ1 : δ < 1) {x : Euc d}
    (hx : x ∈ U) :
    Integrable (fun p : BrownianPath d × Euc d => fundamentalSolution d
      (startAt x p.1 (pathExitTime U (startAt x p.1)).toNNReal - p.2))
      ((euclideanWienerLaw d).prod σ) := by
  have hd1 : 1 ≤ d := by omega
  have := hσ.isFiniteMeasure
  obtain ⟨ρ, hρ⟩ := hb.closure.exists_norm_le
  have hρ0 : 0 ≤ ρ := (norm_nonneg x).trans (hρ x (subset_closure hx))
  obtain ⟨C, hC0, hC⟩ := exists_lintegral_abs_fundamentalSolution_le hd hσ hδ1 hρ0
  have hmexit := measurable_exit_position hU x (d := d)
  have hm : Measurable (fun p : BrownianPath d × Euc d => fundamentalSolution d
      (startAt x p.1 (pathExitTime U (startAt x p.1)).toNNReal - p.2)) :=
    measurable_fundamentalSolution.comp ((hmexit.comp measurable_fst).sub measurable_snd)
  have hexit := ae_startAt_exit_mem_frontier hd1 hU hb hx
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · refine ae_of_all _ fun ω => ?_
    exact hσ.integrable_fundamentalSolution_sub hd hδ1
      (startAt x ω (pathExitTime U (startAt x ω)).toNNReal)
  · refine Integrable.of_bound (C := C) ?_ ?_
    · exact (hm.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
    · filter_upwards [hexit] with ω hω
      have hz : ‖startAt x ω (pathExitTime U (startAt x ω)).toNNReal‖ ≤ ρ :=
        hρ _ (frontier_subset_closure hω)
      have h1 := hC _ hz
      have hi := (hσ.integrable_fundamentalSolution_sub hd hδ1
        (startAt x ω (pathExitTime U (startAt x ω)).toNNReal)).norm
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have h2 := ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => norm_nonneg _)
      simp only [Real.norm_eq_abs] at h2 ⊢
      rw [← h2] at h1
      exact (ENNReal.ofReal_le_ofReal_iff hC0).mp h1

/-- `y ↦ E_x[Γ(B_T - y)]` is `σ`-integrable, and `∫ E_x[Γ(B_T - y)] dσ(y) = E_x[w(B_T)]`,
`w = Γ * σ` (Fubini). -/
theorem integral_exitPotential_eq (hd : 2 ≤ d) (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hσ : IsDecayMeasure σ δ A R) (hδ1 : δ < 1) {x : Euc d} (hx : x ∈ U) :
    Integrable (exitPotential U x) σ ∧
      ∫ y, exitPotential U x y ∂σ = exitExpectation U (measureNewtonPotential d σ) x := by
  have hprod := integrable_fundamentalSolution_exit_prod hd hU hb hσ hδ1 hx
  have := hσ.isFiniteMeasure
  refine ⟨hprod.swap.integral_prod_left, ?_⟩
  have hswap := integral_integral_swap (f := fun (ω : BrownianPath d) (y : Euc d) =>
    fundamentalSolution d (startAt x ω (pathExitTime U (startAt x ω)).toNNReal - y)) hprod
  have hL : ∫ y, exitPotential U x y ∂σ = ∫ y, ∫ ω, fundamentalSolution d
      (startAt x ω (pathExitTime U (startAt x ω)).toNNReal - y) ∂euclideanWienerLaw d ∂σ := rfl
  rw [hL, ← hswap, exitExpectation]
  rfl

/-- `∂U`-indicator of the Newtonian potential: the bounded boundary datum of `p`. -/
noncomputable def boundaryNewtonDatum (U : Set (Euc d)) (σ : Measure (Euc d)) : Euc d → ℝ :=
  (frontier U).indicator (measureNewtonPotential d σ)

/-- `p = E_·[w(B_T)]` equals the exit expectation of the boundary datum `1_{∂U} w`. -/
theorem exitExpectation_newton_eq (hd : 2 ≤ d) (hU : IsOpen U) (hb : Bornology.IsBounded U)
    {x : Euc d} (hx : x ∈ U) :
    exitExpectation U (measureNewtonPotential d σ) x = exitExpectation U (boundaryNewtonDatum U σ) x := by
  refine integral_congr_ae ?_
  filter_upwards [ae_startAt_exit_mem_frontier (by omega) hU hb hx] with ω hω
  rw [boundaryNewtonDatum, indicator_of_mem hω]

/-- **`u = w - p`** on `U`, with `p = E_·[(1_{∂U} w)(B_T)]`; and `y ↦ G_U(x,y)` is `σ`-integrable. -/
theorem domainGreen_integrable_and_eq (hd : 2 ≤ d) (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hσ : IsDecayMeasure σ δ A R) (hδ1 : δ < 1) {x : Euc d} (hx : x ∈ U) :
    Integrable (domainGreen U x) σ ∧
      ∫ y, domainGreen U x y ∂σ =
        measureNewtonPotential d σ x - exitExpectation U (boundaryNewtonDatum U σ) x := by
  obtain ⟨hpi, hpeq⟩ := integral_exitPotential_eq hd hU hb hσ hδ1 hx
  have hwi := hσ.integrable_fundamentalSolution_sub hd hδ1 x
  have hGi : Integrable (domainGreen U x) σ := by
    have : domainGreen U x = fun y => fundamentalSolution d (x - y) - exitPotential U x y := rfl
    rw [this]
    exact hwi.sub hpi
  refine ⟨hGi, ?_⟩
  have : ∫ y, domainGreen U x y ∂σ = ∫ y, fundamentalSolution d (x - y) ∂σ - ∫ y, exitPotential U x y ∂σ :=
    integral_sub hwi hpi
  rw [this, hpeq, exitExpectation_newton_eq hd hU hb hx]
  rfl

end Potential

/-- **Paper Prop 9.7 (general bounded open set, the integrability part)**: for `x ∈ U`, `y ↦ G_U(x,y)` is
`µ|_U`-integrable. -/
theorem integrableOn_domainGreen (hd : 2 ≤ d) {U : Set (Euc d)} (hU : IsOpen U)
    (hb : Bornology.IsBounded U) {μ : Measure (Euc d)} {δ A : ℝ}
    (hμ : HasDecayBound (μ.restrict U) δ A) (hδ1 : δ < 1) (hA : 0 ≤ A) {x : Euc d} (hx : x ∈ U) :
    IntegrableOn (domainGreen U x) U μ := by
  obtain ⟨R, -, -, hσ⟩ := isDecayMeasure_restrict_of_isBounded hμ hA hb
  exact (domainGreen_integrable_and_eq hd hU hb hσ hδ1 hx).1

/-- **Paper Prop 9.7 (general bounded open set)**: `u(x) = ∫_U G_U(x,y) dµ(y)` is in `C^{1,1-δ}_loc(U)`. -/
theorem isC1HolderOn_domainGreenPotential (hd : 2 ≤ d) {U : Set (Euc d)} (hU : IsOpen U)
    (hb : Bornology.IsBounded U) {μ : Measure (Euc d)} {δ A : ℝ}
    (hμ : HasDecayBound (μ.restrict U) δ A) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hA : 0 ≤ A) :
    IsC1HolderOn (domainGreenPotential U μ) U (1 - δ).toNNReal := by
  obtain ⟨R, hR0, hUR, hσ⟩ := isDecayMeasure_restrict_of_isBounded hμ hA hb
  set σ := μ.restrict U with hσdef
  set w := measureNewtonPotential d σ with hw
  set F := boundaryNewtonDatum U σ with hF
  set p := exitExpectation U F with hp
  have hwC := contDiff_measureNewtonPotential hσ hd hδ0 hδ1
  have hwc : Continuous w := hwC.continuous
  -- the boundary datum is bounded, measurable, with bounded support
  have hK : IsCompact (frontier U) :=
    hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨Cw, hCw⟩ := hK.exists_bound_of_continuousOn hwc.continuousOn
  have hCw0 : 0 ≤ max Cw 0 := le_max_right _ _
  have hFb : ∀ y, |F y| ≤ max Cw 0 := by
    intro y
    by_cases hy : y ∈ frontier U
    · rw [hF, boundaryNewtonDatum, indicator_of_mem hy, ← Real.norm_eq_abs]
      exact (hCw y hy).trans (le_max_left _ _)
    · rw [hF, boundaryNewtonDatum, indicator_of_notMem hy, abs_zero]; exact hCw0
  have hFm : Measurable F := hwc.measurable.indicator isClosed_frontier.measurableSet
  have hFs : Bornology.IsBounded (Function.support F) :=
    hK.isBounded.subset Set.support_indicator_subset
  have hpc : ContinuousOn p U := continuousOn_exitExpectation (by omega) hU hb hFm hFb hFs
  -- `u = w - p` on `U`
  have hueq : ∀ x ∈ U, domainGreenPotential U μ x = w x - p x := fun x hx =>
    (domainGreen_integrable_and_eq hd hU hb hσ hδ1 hx).2
  have hα := toNNReal_one_sub_le_one δ hδ0.le
  refine isC1HolderOn_of_locally hU fun x₀ hx₀ => ?_
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  have hcl : closedBall x₀ (ε / 2) ⊆ U := (closedBall_subset_ball (half_lt_self hε)).trans hball
  have hsub : ball x₀ (ε / 2) ⊆ U := ball_subset_closedBall.trans hcl
  refine ⟨ε / 2, half_pos hε, hsub, ?_⟩
  have hpharm := isWeaklyHarmonicOn_exitExpectation hd hU hb hFm hFb hFs (half_pos hε) hcl
  refine isC1HolderOn_of_isWeaklyHarmonicOn_sub hd isOpen_ball
    (((hwc.continuousOn).sub (hpc.mono hsub)).congr fun y hy => hueq y (hsub hy)) hα
    (isC1HolderOn_measureNewtonPotential hσ hd hδ0 hδ1 _) ?_
  intro φ hφ hφc hφB
  have h0 := hpharm φ hφ hφc hφB
  have : (fun y => (domainGreenPotential U μ y - w y) * Δ φ y) = fun y => -(p y * Δ φ y) := by
    funext y
    by_cases hy : y ∈ ball x₀ (ε / 2)
    · rw [hueq y (hsub hy)]; ring
    · rw [laplacian_eq_zero_of_notMem_tsupport (g := φ) (fun h => hy (hφB h))]; ring
  rw [this, integral_neg, h0, neg_zero]

end ParameterizedWalk
