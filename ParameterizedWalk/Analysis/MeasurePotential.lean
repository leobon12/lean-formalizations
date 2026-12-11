import ParameterizedWalk.Analysis.DecayIntegral
import ParameterizedWalk.Analysis.NewtonianWeak
import ParameterizedWalk.Analysis.Weyl

/-!
# Newtonian potentials of measures with the decay bound (Paper Prop 9.7(a))

For a measure `σ ≥ 0` with (9.1) (`HasDecayBound σ δ A`, `0 < δ < 1`) and support in `B_R(0)`
(`IsDecayMeasure σ δ A R`), the Newtonian potential `w(x) = ∫ Γ(x - y) dσ(y)` (`measureNewtonPotential`):

* is finite (`integrable_fundamentalSolution_sub`), with `∇w(x) = V(x) := ∫ ∇Γ(x - y) dσ(y)`
  (`hasFDerivAt_measureNewtonPotential`);
* `‖V(x) - V(x')‖ ≤ K A |x - x'|^{1-δ}` (`norm_measureNewtonGradient_sub_le`), so `w ∈ C^{1,1-δ}`
  (`isC1HolderOn_measureNewtonPotential`, `contDiff_measureNewtonPotential`);
* `‖V(x)‖ ≤ K'(A + σ(ℝ^d))` (`norm_measureNewtonGradient_le`);
* `-Δw = σ` weakly: `∫ w (-Δφ) dx = ∫ φ dσ` (`integral_measureNewtonPotential_mul_neg_laplacian`).

Signed `σ = σ₁ - σ₂` is handled by linearity (`w₁ - w₂`). Proofs follow the blueprint; differentiability is
proved directly (`w(x+h) - w(x) - ⟨V(x),h⟩ = O(|h|^{2-δ-η})`), with the kernel integrals of Lemma 9.6.
-/

open MeasureTheory Metric Filter Set Function Asymptotics
open scoped InnerProductSpace Topology ContDiff NNReal ENNReal
open InnerProductSpace Laplacian

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-! ### Kernel bounds -/

theorem fundamentalGradient_zero : fundamentalGradient d 0 = 0 := by
  simp [fundamentalGradient]

theorem fundamentalSolution_zero (hd : 2 ≤ d) : fundamentalSolution d 0 = 0 := by
  rcases (show d = 2 ∨ 3 ≤ d by omega) with rfl | h3
  · rw [fundamentalSolution_two]; simp
  · rw [fundamentalSolution_of_three_le h3, norm_zero,
      Real.zero_rpow (by have : (3 : ℝ) ≤ d := by exact_mod_cast h3
                         linarith), zero_div]

/-- `‖∇Γ(z)‖ = ‖z‖^{-(d-1)}/σ_d` (for every `z`; both sides vanish at `0`). -/
theorem norm_fundamentalGradient_eq_rpow (hd : 2 ≤ d) (z : Euc d) :
    ‖fundamentalGradient d z‖ = ‖z‖ ^ (-((d : ℝ) - 1)) / unitSphereArea d := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rcases eq_or_ne z 0 with rfl | hz
  · simp only [fundamentalGradient_zero, norm_zero]
    rw [Real.zero_rpow (by linarith), zero_div]
  · have hpos : 0 < ‖z‖ := norm_pos_iff.2 hz
    rw [norm_fundamentalGradient (by omega), show -((d : ℝ) - 1) = 1 - d by ring,
      Real.rpow_sub hpos, Real.rpow_one, Real.rpow_natCast]
    field_simp

/-- **Power bound for `Γ`** on bounded sets: for `η > 0` and `ρ ≥ 1` there is `C ≥ 0` with
`|Γ(z)| ≤ C ‖z‖^{-(d-2+η)}` for `‖z‖ ≤ ρ`. -/
theorem exists_abs_fundamentalSolution_le_rpow (hd : 2 ≤ d) {η : ℝ} (hη : 0 < η) {ρ : ℝ}
    (hρ : 1 ≤ ρ) : ∃ C, 0 ≤ C ∧ ∀ z : Euc d, ‖z‖ ≤ ρ →
      |fundamentalSolution d z| ≤ C * ‖z‖ ^ (-((d : ℝ) - 2 + η)) := by
  have hρ0 : 0 < ρ := by linarith
  rcases (show d = 2 ∨ 3 ≤ d by omega) with rfl | h3
  · -- `d = 2`: `|log t| ≤ (1/η + log ρ · ρ^η) t^{-η}` on `(0, ρ]`
    set C' := 1 / η + Real.log ρ * ρ ^ η with hC'
    have hlogρ : 0 ≤ Real.log ρ := Real.log_nonneg hρ
    have hC'0 : 0 ≤ C' := add_nonneg (by positivity) (mul_nonneg hlogρ (by positivity))
    refine ⟨C' / (2 * Real.pi), div_nonneg hC'0 (by positivity), fun z hz => ?_⟩
    rcases eq_or_ne z 0 with rfl | hz0
    · rw [fundamentalSolution_zero le_rfl, abs_zero]
      exact mul_nonneg (div_nonneg hC'0 (by positivity)) (Real.rpow_nonneg (norm_nonneg _) _)
    have ht : 0 < ‖z‖ := norm_pos_iff.2 hz0
    have hexp : -((2 : ℕ) - 2 + η : ℝ) = -η := by push_cast; ring
    rw [hexp, fundamentalSolution_two, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
    have hlog : |Real.log ‖z‖| ≤ C' * ‖z‖ ^ (-η) := by
      rcases le_total ‖z‖ 1 with h1 | h1
      · rw [abs_of_nonpos (Real.log_nonpos ht.le h1), ← Real.log_inv]
        have := Real.log_le_rpow_div (inv_nonneg.2 ht.le) hη
        rw [Real.inv_rpow ht.le, ← Real.rpow_neg ht.le] at this
        calc Real.log ‖z‖⁻¹ ≤ ‖z‖ ^ (-η) / η := this
          _ = 1 / η * ‖z‖ ^ (-η) := by ring
          _ ≤ C' * ‖z‖ ^ (-η) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ht.le _)
              rw [hC']; linarith [mul_nonneg hlogρ (Real.rpow_nonneg hρ0.le η)]
      · rw [abs_of_nonneg (Real.log_nonneg h1)]
        have h2 : 1 ≤ ρ ^ η * ‖z‖ ^ (-η) := by
          rw [Real.rpow_neg ht.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
          exact Real.rpow_le_rpow ht.le hz hη.le
        calc Real.log ‖z‖ ≤ Real.log ρ := Real.log_le_log ht hz
          _ ≤ Real.log ρ * (ρ ^ η * ‖z‖ ^ (-η)) := le_mul_of_one_le_right hlogρ h2
          _ = Real.log ρ * ρ ^ η * ‖z‖ ^ (-η) := by ring
          _ ≤ C' * ‖z‖ ^ (-η) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ht.le _)
              rw [hC']; linarith [one_div_pos.2 hη]
    calc 1 / (2 * Real.pi) * |Real.log ‖z‖| ≤ 1 / (2 * Real.pi) * (C' * ‖z‖ ^ (-η)) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = C' / (2 * Real.pi) * ‖z‖ ^ (-η) := by ring
  · -- `d ≥ 3`: `Γ(z) = ‖z‖^{2-d}/((d-2)σ_d)`
    have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast h3
    have hσ := unitSphereArea_pos (d := d) (by omega)
    have hden : 0 < ((d : ℝ) - 2) * unitSphereArea d := mul_pos (by linarith) hσ
    refine ⟨ρ ^ η / (((d : ℝ) - 2) * unitSphereArea d), div_nonneg (by positivity) hden.le,
      fun z hz => ?_⟩
    rw [fundamentalSolution_of_three_le h3]
    rcases eq_or_ne z 0 with rfl | hz0
    · rw [norm_zero, Real.zero_rpow (by linarith), zero_div, abs_zero]
      exact mul_nonneg (div_nonneg (by positivity) hden.le) (Real.rpow_nonneg le_rfl _)
    have ht : 0 < ‖z‖ := norm_pos_iff.2 hz0
    rw [abs_of_nonneg (div_nonneg (Real.rpow_nonneg ht.le _) hden.le)]
    have hsplit : ‖z‖ ^ ((2 : ℝ) - d) = ‖z‖ ^ (-((d : ℝ) - 2 + η)) * ‖z‖ ^ η := by
      rw [← Real.rpow_add ht]; ring_nf
    rw [hsplit, div_mul_eq_mul_div, mul_comm (ρ ^ η)]
    refine div_le_div_of_nonneg_right ?_ hden.le
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.le hz hη.le)
      (Real.rpow_nonneg ht.le _)

/-! ### The class of measures -/

/-- A measure with the decay bound (9.1) (constants `A ≥ 0`, `δ`) and support in `B_R(0)`: the measures of
Paper Prop 9.7 (bounded support). -/
structure IsDecayMeasure (σ : Measure (Euc d)) (δ A R : ℝ) : Prop where
  decay : HasDecayBound σ δ A
  nonneg : 0 ≤ A
  support : σ (ball (0 : Euc d) R)ᶜ = 0

namespace IsDecayMeasure

variable {σ : Measure (Euc d)} {δ A R : ℝ}

theorem isFiniteMeasure (h : IsDecayMeasure σ δ A R) : IsFiniteMeasure σ := by
  refine ⟨lt_of_le_of_lt (measure_univ_le_add_compl (ball (0 : Euc d) R)) ?_⟩
  rw [h.support, add_zero]
  exact h.decay.measure_lt_top_of_isBounded isBounded_ball

theorem ae_mem_ball (h : IsDecayMeasure σ δ A R) : ∀ᵐ y ∂σ, y ∈ ball (0 : Euc d) R :=
  ae_iff.2 h.support

/-- `y ↦ ‖x - y‖^{-α}` is `σ`-integrable for `0 ≤ α < d - δ` (by (9.10) near `x`, bounded elsewhere). -/
theorem integrable_norm_sub_rpow (h : IsDecayMeasure σ δ A R) {α : ℝ} (hα0 : 0 ≤ α)
    (hα : α < (d : ℝ) - δ) (x : Euc d) : Integrable (fun y => ‖x - y‖ ^ (-α)) σ := by
  have := h.isFiniteMeasure
  rw [← integrableOn_univ, ← union_compl_self (ball x 1)]
  refine (h.decay.integrableOn_ball_rpow h.nonneg hα0 hα x one_pos).union ?_
  refine Integrable.mono' (integrable_const (1 : ℝ))
    (measurable_norm_sub_rpow x α).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
  rw [mem_compl_iff, mem_ball, not_lt, dist_eq_norm, norm_sub_rev] at hy
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact Real.rpow_le_one_of_one_le_of_nonpos hy (by linarith)

/-- `y ↦ ∇Γ(x - y)` is `σ`-integrable (`δ < 1`). -/
theorem integrable_fundamentalGradient_sub (h : IsDecayMeasure σ δ A R) (hd : 2 ≤ d)
    (hδ1 : δ < 1) (x : Euc d) : Integrable (fun y => fundamentalGradient d (x - y)) σ := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hI := (h.integrable_norm_sub_rpow (α := (d : ℝ) - 1) (by linarith) (by linarith) x).div_const
    (unitSphereArea d)
  have hm : Measurable fun y => fundamentalGradient d (x - y) :=
    measurable_fundamentalGradient.comp (measurable_const.sub measurable_id)
  refine hI.mono' hm.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [norm_fundamentalGradient_eq_rpow hd]

/-- `y ↦ Γ(x - y)` is `σ`-integrable (`δ < 1`). -/
theorem integrable_fundamentalSolution_sub (h : IsDecayMeasure σ δ A R) (hd : 2 ≤ d)
    (hδ1 : δ < 1) (x : Euc d) : Integrable (fun y => fundamentalSolution d (x - y)) σ := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨C, hC0, hC⟩ := exists_abs_fundamentalSolution_le_rpow hd (η := 1 / 2) (by norm_num)
    (ρ := max 1 (‖x‖ + R)) (le_max_left _ _)
  have hI := (h.integrable_norm_sub_rpow (α := (d : ℝ) - 2 + 1 / 2) (by linarith) (by linarith)
    x).const_mul C
  have hm : Measurable fun y => fundamentalSolution d (x - y) :=
    measurable_fundamentalSolution.comp (measurable_const.sub measurable_id)
  refine hI.mono' hm.aestronglyMeasurable ?_
  filter_upwards [h.ae_mem_ball] with y hy
  rw [Real.norm_eq_abs]
  refine hC _ ?_
  rw [mem_ball, dist_zero_right] at hy
  calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
    _ ≤ max 1 (‖x‖ + R) := le_max_of_le_right (by linarith)

/-- `∫_{B_ε(x)} |∇Γ(x - y)| dσ ≤ 2^{d-1} A/(1 - 2^{-(1-δ)}) ε^{1-δ}/σ_d` ((9.10) with `α = d - 1`). -/
theorem setIntegral_norm_fundamentalGradient_le (h : IsDecayMeasure σ δ A R) (hd : 2 ≤ d)
    (hδ1 : δ < 1) (x : Euc d) {ε : ℝ} (hε : 0 < ε) :
    ∫ y in ball x ε, ‖fundamentalGradient d (x - y)‖ ∂σ ≤
      2 ^ ((d : ℝ) - 1) * A / (1 - 2 ^ (-(1 - δ))) * ε ^ (1 - δ) / unitSphereArea d := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  simp_rw [norm_fundamentalGradient_eq_rpow hd]
  rw [integral_div]
  refine div_le_div_of_nonneg_right ?_ (unitSphereArea_pos (by omega)).le
  have := h.decay.integral_ball_rpow_le h.nonneg (α := (d : ℝ) - 1) (by linarith) (by linarith) x hε
  have he : (d : ℝ) - δ - ((d : ℝ) - 1) = 1 - δ := by ring
  rwa [he] at this

/-- `∫_{ℝ^d ∖ B_ε(x)} |x - y|^{-d} dσ ≤ 2^{d-δ} A/(1 - 2^{-δ}) ε^{-δ}` ((9.11) with `α = d`). -/
theorem setIntegral_compl_ball_rpow_neg_le (h : IsDecayMeasure σ δ A R) (hd : 2 ≤ d)
    (hδ0 : 0 < δ) (x : Euc d) {ε : ℝ} (hε : 0 < ε) :
    ∫ y in (ball x ε)ᶜ, ‖x - y‖ ^ (-(d : ℝ)) ∂σ ≤
      2 ^ ((d : ℝ) - δ) * A / (1 - 2 ^ (-δ)) * ε ^ (-δ) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have := h.decay.integral_compl_ball_rpow_le h.nonneg (α := d) (by linarith) (by linarith) x hε
  have he : (d : ℝ) - δ - d = -δ := by ring
  rwa [he] at this

end IsDecayMeasure

/-! ### The potential and its gradient -/

/-- The Newtonian potential `w(x) = ∫ Γ(x - y) dσ(y)` of a measure. -/
noncomputable def measureNewtonPotential (d : ℕ) (σ : Measure (Euc d)) (x : Euc d) : ℝ :=
  ∫ y, fundamentalSolution d (x - y) ∂σ

/-- Its gradient `V(x) = ∫ ∇Γ(x - y) dσ(y)`. -/
noncomputable def measureNewtonGradient (d : ℕ) (σ : Measure (Euc d)) (x : Euc d) : Euc d :=
  ∫ y, fundamentalGradient d (x - y) ∂σ

/-- The Hölder constant of Prop 9.7(a) (per unit of `A`). -/
noncomputable def newtonHolderConst (d : ℕ) (δ : ℝ) : ℝ :=
  ((2 ^ (1 - δ) + 3 ^ (1 - δ)) * (2 ^ ((d : ℝ) - 1) / (1 - 2 ^ (-(1 - δ)))) +
    ((d : ℝ) + 1) * 2 ^ d * 2 ^ (-δ) * (2 ^ ((d : ℝ) - δ) / (1 - 2 ^ (-δ)))) / unitSphereArea d

variable {σ : Measure (Euc d)} {δ A R : ℝ}

theorem newtonHolderConst_nonneg (hd : 1 ≤ d) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    0 ≤ newtonHolderConst d δ := by
  unfold newtonHolderConst
  have h1 : (2 : ℝ) ^ (-(1 - δ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h2 : (2 : ℝ) ^ (-δ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  exact div_nonneg (add_nonneg (mul_nonneg (by positivity) (div_nonneg (by positivity)
    (by linarith))) (mul_nonneg (by positivity) (div_nonneg (by positivity) (by linarith))))
    (unitSphereArea_pos hd).le

/-- **Paper Prop 9.7(a), Hölder bound**: `‖V(x) - V(x')‖ ≤ C_{d,δ} A |x - x'|^{1-δ}`. -/
theorem norm_measureNewtonGradient_sub_le (h : IsDecayMeasure σ δ A R) (hd : 2 ≤ d)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (x x' : Euc d) :
    ‖measureNewtonGradient d σ x - measureNewtonGradient d σ x'‖ ≤
      newtonHolderConst d δ * A * ‖x - x'‖ ^ (1 - δ) := by
  have hd1 : 1 ≤ d := by omega
  have hσd := unitSphereArea_pos hd1
  have hfin := h.isFiniteMeasure
  set ρ := ‖x - x'‖ with hρdef
  rcases eq_or_lt_of_le (norm_nonneg (x - x')) with hρ0 | hρ
  · rw [← hρdef] at hρ0
    have hxx : x = x' := sub_eq_zero.1 (norm_eq_zero.1 hρ0.symm)
    rw [hxx, sub_self, norm_zero]
    refine mul_nonneg (mul_nonneg ?_ h.nonneg) (Real.rpow_nonneg (norm_nonneg _) _)
    · -- nonnegativity of the constant
      unfold newtonHolderConst
      have h1 : (2 : ℝ) ^ (-(1 - δ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
      have h2 : (2 : ℝ) ^ (-δ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
      refine div_nonneg (add_nonneg (mul_nonneg (by positivity) (div_nonneg (by positivity)
        (by linarith))) (mul_nonneg (by positivity) (div_nonneg (by positivity) (by linarith))))
        hσd.le
  rw [← hρdef] at hρ
  set B := ball x (2 * ρ) with hBdef
  have hIx := h.integrable_fundamentalGradient_sub hd hδ1 x
  have hIx' := h.integrable_fundamentalGradient_sub hd hδ1 x'
  have hdiff : measureNewtonGradient d σ x - measureNewtonGradient d σ x' =
      ∫ y, (fundamentalGradient d (x - y) - fundamentalGradient d (x' - y)) ∂σ :=
    (integral_sub hIx hIx').symm
  rw [hdiff]
  have hInorm : Integrable (fun y => ‖fundamentalGradient d (x - y) - fundamentalGradient d (x' - y)‖) σ :=
    (hIx.sub hIx').norm
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_add_compl measurableSet_ball hInorm]
  -- near part
  have hnear : ∫ y in B, ‖fundamentalGradient d (x - y) - fundamentalGradient d (x' - y)‖ ∂σ ≤
      (2 ^ (1 - δ) + 3 ^ (1 - δ)) * (2 ^ ((d : ℝ) - 1) * A / (1 - 2 ^ (-(1 - δ)))) *
        ρ ^ (1 - δ) / unitSphereArea d := by
    have hB1 : ∫ y in B, ‖fundamentalGradient d (x - y)‖ ∂σ ≤
        2 ^ ((d : ℝ) - 1) * A / (1 - 2 ^ (-(1 - δ))) * (2 * ρ) ^ (1 - δ) / unitSphereArea d :=
      h.setIntegral_norm_fundamentalGradient_le hd hδ1 x (by positivity)
    have hB2 : ∫ y in B, ‖fundamentalGradient d (x' - y)‖ ∂σ ≤
        2 ^ ((d : ℝ) - 1) * A / (1 - 2 ^ (-(1 - δ))) * (3 * ρ) ^ (1 - δ) / unitSphereArea d := by
      refine le_trans ?_ (h.setIntegral_norm_fundamentalGradient_le hd hδ1 x' (ε := 3 * ρ)
        (by positivity))
      refine setIntegral_mono_set hIx'.norm.integrableOn
        (Eventually.of_forall fun y => norm_nonneg _) (Eventually.of_forall fun y hy => ?_)
      rw [hBdef, mem_ball] at hy
      rw [mem_ball]
      have : dist x x' = ρ := by rw [dist_eq_norm]
      linarith [dist_triangle y x x']
    calc ∫ y in B, ‖fundamentalGradient d (x - y) - fundamentalGradient d (x' - y)‖ ∂σ
        ≤ ∫ y in B, (‖fundamentalGradient d (x - y)‖ + ‖fundamentalGradient d (x' - y)‖) ∂σ :=
          setIntegral_mono hInorm.integrableOn (hIx.norm.add hIx'.norm).integrableOn
            fun y => norm_sub_le _ _
      _ = (∫ y in B, ‖fundamentalGradient d (x - y)‖ ∂σ) +
            ∫ y in B, ‖fundamentalGradient d (x' - y)‖ ∂σ :=
          integral_add hIx.norm.integrableOn hIx'.norm.integrableOn
      _ ≤ 2 ^ ((d : ℝ) - 1) * A / (1 - 2 ^ (-(1 - δ))) * (2 * ρ) ^ (1 - δ) / unitSphereArea d +
            2 ^ ((d : ℝ) - 1) * A / (1 - 2 ^ (-(1 - δ))) * (3 * ρ) ^ (1 - δ) / unitSphereArea d :=
          add_le_add hB1 hB2
      _ = (2 ^ (1 - δ) + 3 ^ (1 - δ)) * (2 ^ ((d : ℝ) - 1) * A / (1 - 2 ^ (-(1 - δ)))) *
            ρ ^ (1 - δ) / unitSphereArea d := by
          rw [Real.mul_rpow (by norm_num) hρ.le, Real.mul_rpow (by norm_num) hρ.le]
          ring
  -- far part
  have hfar : ∫ y in Bᶜ, ‖fundamentalGradient d (x - y) - fundamentalGradient d (x' - y)‖ ∂σ ≤
      ((d : ℝ) + 1) * 2 ^ d / unitSphereArea d * ρ *
        (2 ^ ((d : ℝ) - δ) * A / (1 - 2 ^ (-δ)) * (2 * ρ) ^ (-δ)) := by
    have hIc := (h.decay.integrableOn_compl_ball_rpow h.nonneg (α := d) (by positivity)
      (by linarith) x (show 0 < 2 * ρ by positivity))
    calc ∫ y in Bᶜ, ‖fundamentalGradient d (x - y) - fundamentalGradient d (x' - y)‖ ∂σ
        ≤ ∫ y in Bᶜ, ((d : ℝ) + 1) * 2 ^ d / unitSphereArea d * ρ * ‖x - y‖ ^ (-(d : ℝ)) ∂σ := by
          refine setIntegral_mono_on hInorm.integrableOn (hIc.const_mul _) measurableSet_ball.compl
            fun y hy => ?_
          rw [hBdef, mem_compl_iff, mem_ball, not_lt, dist_eq_norm, norm_sub_rev] at hy
          have ha : x - y ≠ 0 := by
            intro h0; rw [h0, norm_zero] at hy; linarith
          have hab : ‖(x' - y) - (x - y)‖ ≤ ‖x - y‖ / 2 := by
            rw [sub_sub_sub_cancel_right, norm_sub_rev, ← hρdef]; linarith
          have key : ‖fundamentalGradient d (x - y) - fundamentalGradient d (x' - y)‖ ≤
              ((d : ℝ) + 1) * 2 ^ d / (unitSphereArea d * ‖x - y‖ ^ d) * ρ := by
            have := norm_fundamentalGradient_sub_le hd1 ha hab
            rw [norm_sub_rev (fundamentalGradient d (x' - y)), sub_sub_sub_cancel_right,
              norm_sub_rev x' x] at this
            exact this
          have hpos : 0 < ‖x - y‖ := norm_pos_iff.2 ha
          rw [Real.rpow_neg hpos.le, Real.rpow_natCast]
          calc ‖fundamentalGradient d (x - y) - fundamentalGradient d (x' - y)‖
              ≤ ((d : ℝ) + 1) * 2 ^ d / (unitSphereArea d * ‖x - y‖ ^ d) * ρ := key
            _ = ((d : ℝ) + 1) * 2 ^ d / unitSphereArea d * ρ * (‖x - y‖ ^ d)⁻¹ := by
                field_simp
      _ = ((d : ℝ) + 1) * 2 ^ d / unitSphereArea d * ρ *
            ∫ y in Bᶜ, ‖x - y‖ ^ (-(d : ℝ)) ∂σ := integral_const_mul _ _
      _ ≤ ((d : ℝ) + 1) * 2 ^ d / unitSphereArea d * ρ *
            (2 ^ ((d : ℝ) - δ) * A / (1 - 2 ^ (-δ)) * (2 * ρ) ^ (-δ)) :=
          mul_le_mul_of_nonneg_left (h.setIntegral_compl_ball_rpow_neg_le hd hδ0 x (by positivity))
            (by positivity)
  calc (∫ y in B, ‖fundamentalGradient d (x - y) - fundamentalGradient d (x' - y)‖ ∂σ) +
        ∫ y in Bᶜ, ‖fundamentalGradient d (x - y) - fundamentalGradient d (x' - y)‖ ∂σ
      ≤ (2 ^ (1 - δ) + 3 ^ (1 - δ)) * (2 ^ ((d : ℝ) - 1) * A / (1 - 2 ^ (-(1 - δ)))) *
          ρ ^ (1 - δ) / unitSphereArea d + ((d : ℝ) + 1) * 2 ^ d / unitSphereArea d * ρ *
          (2 ^ ((d : ℝ) - δ) * A / (1 - 2 ^ (-δ)) * (2 * ρ) ^ (-δ)) := add_le_add hnear hfar
    _ = newtonHolderConst d δ * A * ρ ^ (1 - δ) := by
        have hρρ : ρ * (2 * ρ) ^ (-δ) = 2 ^ (-δ) * ρ ^ (1 - δ) := by
          rw [Real.mul_rpow (by norm_num) hρ.le, show 1 - δ = 1 + -δ by ring,
            Real.rpow_add hρ, Real.rpow_one]
          ring
        unfold newtonHolderConst
        rw [show ((d : ℝ) + 1) * 2 ^ d / unitSphereArea d * ρ *
            (2 ^ ((d : ℝ) - δ) * A / (1 - 2 ^ (-δ)) * (2 * ρ) ^ (-δ)) =
            ((d : ℝ) + 1) * 2 ^ d / unitSphereArea d * (2 ^ ((d : ℝ) - δ) * A / (1 - 2 ^ (-δ))) *
              (ρ * (2 * ρ) ^ (-δ)) by ring, hρρ]
        field_simp

/-! ### Differentiability -/

/-- **Second-order Taylor bound for `Γ`**: for `a ≠ 0` and `‖v‖ ≤ ‖a‖/2`,
`|Γ(a + v) - Γ(a) - ⟨∇Γ(a), v⟩| ≤ (d+1) 2^d ‖v‖²/(σ_d ‖a‖^d)`. -/
theorem abs_fundamentalSolution_taylor_le (hd : 2 ≤ d) {a v : Euc d} (ha : a ≠ 0)
    (hv : ‖v‖ ≤ ‖a‖ / 2) :
    |fundamentalSolution d (a + v) - fundamentalSolution d a - ⟪fundamentalGradient d a, v⟫_ℝ| ≤
      ((d : ℝ) + 1) * 2 ^ d / (unitSphereArea d * ‖a‖ ^ d) * ‖v‖ ^ 2 := by
  have hd1 : 1 ≤ d := by omega
  have hapos : 0 < ‖a‖ := norm_pos_iff.2 ha
  set S := segment ℝ a (a + v) with hS
  have hSball : S ⊆ closedBall a ‖v‖ :=
    (convex_closedBall a ‖v‖).segment_subset (mem_closedBall_self (norm_nonneg _))
      (by rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left])
  have hS0 : ∀ z ∈ S, z ≠ 0 := by
    intro z hz hz0
    have := hSball hz
    rw [mem_closedBall, hz0, dist_eq_norm, zero_sub, norm_neg] at this
    linarith
  set g : Euc d → ℝ := fun z => fundamentalSolution d z - ⟪fundamentalGradient d a, z⟫_ℝ with hg
  have hderiv : ∀ z ∈ S, HasFDerivWithinAt g
      (innerSL ℝ (fundamentalGradient d z) - innerSL ℝ (fundamentalGradient d a)) S z := by
    intro z hz
    have h1 := hasFDerivAt_fundamentalSolution hd (hS0 z hz)
    have h2 : HasFDerivAt (fun z => ⟪fundamentalGradient d a, z⟫_ℝ)
        (innerSL ℝ (fundamentalGradient d a)) z := (innerSL ℝ (fundamentalGradient d a)).hasFDerivAt
    exact (h1.sub h2).hasFDerivWithinAt
  have hbound : ∀ z ∈ S, ‖innerSL ℝ (fundamentalGradient d z) - innerSL ℝ (fundamentalGradient d a)‖ ≤
      ((d : ℝ) + 1) * 2 ^ d / (unitSphereArea d * ‖a‖ ^ d) * ‖v‖ := by
    intro z hz
    rw [← map_sub, innerSL_apply_norm]
    have hza : ‖z - a‖ ≤ ‖v‖ := by
      have := hSball hz; rwa [mem_closedBall, dist_eq_norm] at this
    refine (norm_fundamentalGradient_sub_le hd1 ha (hza.trans hv)).trans ?_
    exact mul_le_mul_of_nonneg_left hza
      (div_nonneg (by positivity) (mul_pos (unitSphereArea_pos hd1) (pow_pos hapos d)).le)
  have hmvt := (convex_segment a (a + v)).norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv hbound
    (left_mem_segment ℝ a (a + v)) (right_mem_segment ℝ a (a + v))
  have hgdiff : g (a + v) - g a =
      fundamentalSolution d (a + v) - fundamentalSolution d a - ⟪fundamentalGradient d a, v⟫_ℝ := by
    simp only [hg, inner_add_right]; ring
  rw [hgdiff, add_sub_cancel_left, Real.norm_eq_abs] at hmvt
  calc _ ≤ ((d : ℝ) + 1) * 2 ^ d / (unitSphereArea d * ‖a‖ ^ d) * ‖v‖ * ‖v‖ := hmvt
    _ = _ := by ring

/-- The defect `w(x+v) - w(x) - ⟨V(x), v⟩` is `O(‖v‖^{1+(1-δ)/2})`. -/
theorem exists_abs_measureNewtonPotential_sub_le (h : IsDecayMeasure σ δ A R) (hd : 2 ≤ d)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (x : Euc d) :
    ∃ K, ∀ v : Euc d, ‖v‖ ≤ 1 →
      |measureNewtonPotential d σ (x + v) - measureNewtonPotential d σ x -
        ⟪measureNewtonGradient d σ x, v⟫_ℝ| ≤ K * ‖v‖ ^ (1 + (1 - δ) / 2) := by
  have hd1 : 1 ≤ d := by omega
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hσd := unitSphereArea_pos hd1
  have hfin := h.isFiniteMeasure
  set η := (1 - δ) / 2 with hηdef
  have hη : 0 < η := by rw [hηdef]; linarith
  set α := (d : ℝ) - 2 + η with hαdef
  have hα0 : 0 ≤ α := by rw [hαdef]; linarith
  have hαd : α < (d : ℝ) - δ := by rw [hαdef, hηdef]; linarith
  have hsα : (d : ℝ) - δ - α = 1 + η := by rw [hαdef, hηdef]; ring
  set ρ := max 1 (‖x‖ + R + 1) with hρdef
  obtain ⟨CΓ, hCΓ0, hCΓ⟩ := exists_abs_fundamentalSolution_le_rpow hd hη (le_max_left 1 (‖x‖ + R + 1))
  set Kη := 2 ^ α * A / (1 - 2 ^ (-(1 + η))) with hKη
  have hKη0 : 0 ≤ Kη := by
    have : (2 : ℝ) ^ (-(1 + η)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    exact div_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) h.nonneg) (by linarith)
  -- the bound for `∫_{B_ε(p)} |Γ(p - y)| dσ`
  have hΓball : ∀ p : Euc d, ‖p‖ ≤ ‖x‖ + 1 → ∀ ε > 0,
      ∫ y in ball p ε, |fundamentalSolution d (p - y)| ∂σ ≤ CΓ * (Kη * ε ^ (1 + η)) := by
    intro p hp ε hε
    have hI := h.decay.integrableOn_ball_rpow h.nonneg hα0 hαd p hε
    calc ∫ y in ball p ε, |fundamentalSolution d (p - y)| ∂σ
        ≤ ∫ y in ball p ε, CΓ * ‖p - y‖ ^ (-α) ∂σ := by
          refine setIntegral_mono_ae_restrict (h.integrable_fundamentalSolution_sub hd hδ1 p).abs.integrableOn
            (hI.const_mul CΓ) ?_
          filter_upwards [ae_restrict_of_ae h.ae_mem_ball] with y hy
          refine hCΓ _ ?_
          rw [mem_ball, dist_zero_right] at hy
          calc ‖p - y‖ ≤ ‖p‖ + ‖y‖ := norm_sub_le _ _
            _ ≤ ρ := le_max_of_le_right (by linarith)
      _ = CΓ * ∫ y in ball p ε, ‖p - y‖ ^ (-α) ∂σ := integral_const_mul _ _
      _ ≤ CΓ * (Kη * ε ^ (1 + η)) := by
          refine mul_le_mul_of_nonneg_left ?_ hCΓ0
          have := h.decay.integral_ball_rpow_le h.nonneg hα0 hαd p hε
          rwa [hsα] at this
  -- constants for the remaining terms
  set K₁ := 2 ^ ((d : ℝ) - 1) * A / (1 - 2 ^ (-(1 - δ))) with hK₁
  set K₂ := 2 ^ ((d : ℝ) - δ) * A / (1 - 2 ^ (-δ)) with hK₂
  set c := ((d : ℝ) + 1) * 2 ^ d / unitSphereArea d with hc
  have hK₁0 : 0 ≤ K₁ := by
    have : (2 : ℝ) ^ (-(1 - δ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    exact div_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) h.nonneg) (by linarith)
  have hK₂0 : 0 ≤ K₂ := by
    have : (2 : ℝ) ^ (-δ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    exact div_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) h.nonneg) (by linarith)
  have hc0 : 0 ≤ c := by positivity
  refine ⟨CΓ * Kη * (3 ^ (1 + η) + 2 ^ (1 + η)) + (c * K₂ * 2 ^ (-δ) + K₁ * 2 ^ (1 - δ) /
    unitSphereArea d), fun v hv => ?_⟩
  rcases eq_or_lt_of_le (norm_nonneg v) with hv0 | hvpos
  · have : v = 0 := norm_eq_zero.1 hv0.symm
    subst this
    simp only [add_zero, sub_self, inner_zero_right, abs_zero, norm_zero]
    rw [Real.zero_rpow (by linarith), mul_zero]
  set r := ‖v‖ with hrdef
  have hr1 : r ≤ 1 := hv
  -- integrability of the three pieces
  have hI1 := h.integrable_fundamentalSolution_sub hd hδ1 (x + v)
  have hI2 := h.integrable_fundamentalSolution_sub hd hδ1 x
  have hI3 := h.integrable_fundamentalGradient_sub hd hδ1 x
  have hI3' : Integrable (fun y => ⟪fundamentalGradient d (x - y), v⟫_ℝ) σ := by
    exact hI3.inner_const v
  have hE : measureNewtonPotential d σ (x + v) - measureNewtonPotential d σ x -
      ⟪measureNewtonGradient d σ x, v⟫_ℝ =
      ∫ y, (fundamentalSolution d (x + v - y) - fundamentalSolution d (x - y) -
        ⟪fundamentalGradient d (x - y), v⟫_ℝ) ∂σ := by
    have hin : ⟪measureNewtonGradient d σ x, v⟫_ℝ =
        ∫ y, ⟪fundamentalGradient d (x - y), v⟫_ℝ ∂σ := by
      rw [measureNewtonGradient, real_inner_comm, ← integral_inner (𝕜 := ℝ) hI3 v]
      simp_rw [real_inner_comm v]
    have hI12 : Integrable (fun y => fundamentalSolution d (x + v - y) -
        fundamentalSolution d (x - y)) σ := hI1.sub hI2
    rw [hin, measureNewtonPotential, measureNewtonPotential, ← integral_sub hI1 hI2,
      ← integral_sub hI12 hI3']
  set k : Euc d → ℝ := fun y => fundamentalSolution d (x + v - y) - fundamentalSolution d (x - y) -
    ⟪fundamentalGradient d (x - y), v⟫_ℝ with hk
  have hkI : Integrable k σ := (hI1.sub hI2).sub hI3'
  rw [hE]
  refine (abs_integral_le_integral_abs).trans ?_
  rw [← integral_add_compl (measurableSet_ball (x := x) (ε := 2 * r)) hkI.abs]
  -- near part
  have hnear : ∫ y in ball x (2 * r), |k y| ∂σ ≤ CΓ * (Kη * (3 * r) ^ (1 + η)) +
      CΓ * (Kη * (2 * r) ^ (1 + η)) + r * (K₁ * (2 * r) ^ (1 - δ) / unitSphereArea d) := by
    have hpt : ∀ y, |k y| ≤ |fundamentalSolution d (x + v - y)| + |fundamentalSolution d (x - y)| +
        r * ‖fundamentalGradient d (x - y)‖ := by
      intro y
      have h1 : |⟪fundamentalGradient d (x - y), v⟫_ℝ| ≤ r * ‖fundamentalGradient d (x - y)‖ := by
        rw [mul_comm]; exact abs_real_inner_le_norm _ _
      have h2 := abs_sub (fundamentalSolution d (x + v - y)) (fundamentalSolution d (x - y))
      have h3 := abs_sub (fundamentalSolution d (x + v - y) - fundamentalSolution d (x - y))
        ⟪fundamentalGradient d (x - y), v⟫_ℝ
      simp only [hk]
      linarith
    have hJ1 : ∫ y in ball x (2 * r), |fundamentalSolution d (x + v - y)| ∂σ ≤
        CΓ * (Kη * (3 * r) ^ (1 + η)) := by
      have hsub : ball x (2 * r) ⊆ ball (x + v) (3 * r) := by
        intro y hy
        rw [mem_ball] at hy ⊢
        have : dist x (x + v) = r := by rw [dist_eq_norm, sub_add_cancel_left, norm_neg]
        linarith [dist_triangle y x (x + v)]
      exact le_trans (setIntegral_mono_set hI1.abs.integrableOn
        (Eventually.of_forall fun y => abs_nonneg _) hsub.eventuallyLE)
        (hΓball (x + v) (by linarith [norm_add_le x v]) (3 * r) (by positivity))
    have hJ2 : ∫ y in ball x (2 * r), |fundamentalSolution d (x - y)| ∂σ ≤
        CΓ * (Kη * (2 * r) ^ (1 + η)) := hΓball x (by linarith) (2 * r) (by positivity)
    have hJ3 : ∫ y in ball x (2 * r), ‖fundamentalGradient d (x - y)‖ ∂σ ≤
        K₁ * (2 * r) ^ (1 - δ) / unitSphereArea d :=
      h.setIntegral_norm_fundamentalGradient_le hd hδ1 x (by positivity)
    calc ∫ y in ball x (2 * r), |k y| ∂σ
        ≤ ∫ y in ball x (2 * r), (|fundamentalSolution d (x + v - y)| +
            |fundamentalSolution d (x - y)| + r * ‖fundamentalGradient d (x - y)‖) ∂σ :=
          setIntegral_mono hkI.abs.integrableOn
            ((hI1.abs.add hI2.abs).add (hI3.norm.const_mul r)).integrableOn hpt
      _ = (∫ y in ball x (2 * r), |fundamentalSolution d (x + v - y)| ∂σ) +
            (∫ y in ball x (2 * r), |fundamentalSolution d (x - y)| ∂σ) +
            r * ∫ y in ball x (2 * r), ‖fundamentalGradient d (x - y)‖ ∂σ := by
          have hA : Integrable (fun y => |fundamentalSolution d (x + v - y)| +
              |fundamentalSolution d (x - y)|) σ := hI1.abs.add hI2.abs
          have hB : Integrable (fun y => r * ‖fundamentalGradient d (x - y)‖) σ :=
            hI3.norm.const_mul r
          rw [integral_add hA.integrableOn hB.integrableOn,
            integral_add hI1.abs.integrableOn hI2.abs.integrableOn, integral_const_mul]
      _ ≤ _ := by
          gcongr
  -- far part
  have hfar : ∫ y in (ball x (2 * r))ᶜ, |k y| ∂σ ≤ c * r ^ 2 * (K₂ * (2 * r) ^ (-δ)) := by
    have hIc := h.decay.integrableOn_compl_ball_rpow h.nonneg (α := d) (by positivity)
      (by linarith) x (show 0 < 2 * r by positivity)
    calc ∫ y in (ball x (2 * r))ᶜ, |k y| ∂σ
        ≤ ∫ y in (ball x (2 * r))ᶜ, c * r ^ 2 * ‖x - y‖ ^ (-(d : ℝ)) ∂σ := by
          refine setIntegral_mono_on hkI.abs.integrableOn (hIc.const_mul _)
            measurableSet_ball.compl fun y hy => ?_
          rw [mem_compl_iff, mem_ball, not_lt, dist_eq_norm, norm_sub_rev] at hy
          have ha : x - y ≠ 0 := by
            intro h0; rw [h0, norm_zero] at hy; linarith
          have hpos : 0 < ‖x - y‖ := norm_pos_iff.2 ha
          have ht := abs_fundamentalSolution_taylor_le hd ha (v := v) (by rw [← hrdef]; linarith)
          rw [show x - y + v = x + v - y by abel] at ht
          refine ht.trans (le_of_eq ?_)
          rw [Real.rpow_neg hpos.le, Real.rpow_natCast, hc, ← hrdef]
          field_simp
      _ = c * r ^ 2 * ∫ y in (ball x (2 * r))ᶜ, ‖x - y‖ ^ (-(d : ℝ)) ∂σ := integral_const_mul _ _
      _ ≤ c * r ^ 2 * (K₂ * (2 * r) ^ (-δ)) :=
          mul_le_mul_of_nonneg_left (h.setIntegral_compl_ball_rpow_neg_le hd hδ0 x (by positivity))
            (by positivity)
  -- combine
  have e1 : (3 * r) ^ (1 + η) = 3 ^ (1 + η) * r ^ (1 + η) := Real.mul_rpow (by norm_num) hvpos.le
  have e2 : (2 * r) ^ (1 + η) = 2 ^ (1 + η) * r ^ (1 + η) := Real.mul_rpow (by norm_num) hvpos.le
  have e3 : r * (K₁ * (2 * r) ^ (1 - δ) / unitSphereArea d) =
      K₁ * 2 ^ (1 - δ) / unitSphereArea d * r ^ (2 - δ) := by
    rw [Real.mul_rpow (by norm_num) hvpos.le, show (2 : ℝ) - δ = 1 + (1 - δ) by ring,
      Real.rpow_add hvpos, Real.rpow_one]
    ring
  have e4 : c * r ^ 2 * (K₂ * (2 * r) ^ (-δ)) = c * K₂ * 2 ^ (-δ) * r ^ (2 - δ) := by
    rw [Real.mul_rpow (by norm_num) hvpos.le, show (2 : ℝ) - δ = 2 + -δ by ring,
      Real.rpow_add hvpos, Real.rpow_two]
    ring
  have hle : r ^ (2 - δ) ≤ r ^ (1 + η) :=
    Real.rpow_le_rpow_of_exponent_ge hvpos hr1 (by rw [hηdef]; linarith)
  have hP : 0 ≤ c * K₂ * 2 ^ (-δ) + K₁ * 2 ^ (1 - δ) / unitSphereArea d := by
    have : (0 : ℝ) ≤ 2 ^ (-δ) := Real.rpow_nonneg (by norm_num) _
    have : (0 : ℝ) ≤ 2 ^ (1 - δ) := Real.rpow_nonneg (by norm_num) _
    exact add_nonneg (by positivity) (div_nonneg (by positivity) hσd.le)
  calc (∫ y in ball x (2 * r), |k y| ∂σ) + ∫ y in (ball x (2 * r))ᶜ, |k y| ∂σ
      ≤ CΓ * (Kη * (3 * r) ^ (1 + η)) + CΓ * (Kη * (2 * r) ^ (1 + η)) +
          r * (K₁ * (2 * r) ^ (1 - δ) / unitSphereArea d) + c * r ^ 2 * (K₂ * (2 * r) ^ (-δ)) :=
        add_le_add hnear hfar
    _ = CΓ * Kη * (3 ^ (1 + η) + 2 ^ (1 + η)) * r ^ (1 + η) +
          (c * K₂ * 2 ^ (-δ) + K₁ * 2 ^ (1 - δ) / unitSphereArea d) * r ^ (2 - δ) := by
        rw [e1, e2, e3, e4]; ring
    _ ≤ CΓ * Kη * (3 ^ (1 + η) + 2 ^ (1 + η)) * r ^ (1 + η) +
          (c * K₂ * 2 ^ (-δ) + K₁ * 2 ^ (1 - δ) / unitSphereArea d) * r ^ (1 + η) := by
        gcongr
    _ = _ := by ring

/-- **Paper Prop 9.7(a), differentiability**: `∇w = V`. -/
theorem hasFDerivAt_measureNewtonPotential (h : IsDecayMeasure σ δ A R) (hd : 2 ≤ d)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (x : Euc d) :
    HasFDerivAt (measureNewtonPotential d σ) (innerSL ℝ (measureNewtonGradient d σ x)) x := by
  obtain ⟨K, hK⟩ := exists_abs_measureNewtonPotential_sub_le h hd hδ0 hδ1 x
  set η := (1 - δ) / 2 with hηdef
  have hη : 0 < η := by rw [hηdef]; linarith
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hcont : Tendsto (fun v : Euc d => |K| * ‖v‖ ^ η) (𝓝 0) (𝓝 0) := by
    have h1 : Tendsto (fun v : Euc d => ‖v‖ ^ η) (𝓝 0) (𝓝 (‖(0 : Euc d)‖ ^ η)) :=
      ((Real.continuousAt_rpow_const _ η (Or.inr hη.le)).comp continuous_norm.continuousAt).tendsto
    have h2 := h1.const_mul |K|
    rwa [norm_zero, Real.zero_rpow hη.ne', mul_zero] at h2
  filter_upwards [hcont (Iic_mem_nhds hc), closedBall_mem_nhds (0 : Euc d) one_pos] with v hv1 hv2
  rw [mem_closedBall, dist_zero_right] at hv2
  simp only [mem_preimage, mem_Iic] at hv1
  rw [innerSL_apply_apply, Real.norm_eq_abs]
  calc _ ≤ K * ‖v‖ ^ (1 + η) := hK v hv2
    _ ≤ |K| * ‖v‖ ^ (1 + η) := mul_le_mul_of_nonneg_right (le_abs_self K)
        (Real.rpow_nonneg (norm_nonneg _) _)
    _ = |K| * ‖v‖ ^ η * ‖v‖ := by
        rw [Real.rpow_add' (norm_nonneg _) (by linarith), Real.rpow_one]; ring
    _ ≤ c * ‖v‖ := mul_le_mul_of_nonneg_right hv1 (norm_nonneg _)

theorem holderWith_measureNewtonGradient (h : IsDecayMeasure σ δ A R) (hd : 2 ≤ d)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    HolderWith (newtonHolderConst d δ * A).toNNReal (1 - δ).toNNReal (measureNewtonGradient d σ) := by
  have hC : 0 ≤ newtonHolderConst d δ * A :=
    mul_nonneg (newtonHolderConst_nonneg (by omega) hδ0 hδ1) h.nonneg
  rw [← holderOnWith_univ]
  refine holderOnWith_of_dist_le fun x _ y _ => ?_
  rw [Real.coe_toNNReal _ hC, Real.coe_toNNReal _ (by linarith), dist_eq_norm, dist_eq_norm]
  exact norm_measureNewtonGradient_sub_le h hd hδ0 hδ1 x y

theorem continuous_measureNewtonGradient (h : IsDecayMeasure σ δ A R) (hd : 2 ≤ d)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) : Continuous (measureNewtonGradient d σ) :=
  (holderWith_measureNewtonGradient h hd hδ0 hδ1).continuous
    (by rw [Real.toNNReal_pos]; linarith)

theorem fderiv_measureNewtonPotential (h : IsDecayMeasure σ δ A R) (hd : 2 ≤ d)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    fderiv ℝ (measureNewtonPotential d σ) = fun x => innerSL ℝ (measureNewtonGradient d σ x) :=
  funext fun x => (hasFDerivAt_measureNewtonPotential h hd hδ0 hδ1 x).fderiv

theorem gradient_measureNewtonPotential (h : IsDecayMeasure σ δ A R) (hd : 2 ≤ d)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (x : Euc d) :
    gradient (measureNewtonPotential d σ) x = measureNewtonGradient d σ x :=
  gradient_eq_of_hasFDerivAt (hasFDerivAt_measureNewtonPotential h hd hδ0 hδ1 x)

/-- `w ∈ C¹(ℝ^d)`. -/
theorem contDiff_measureNewtonPotential (h : IsDecayMeasure σ δ A R) (hd : 2 ≤ d)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) : ContDiff ℝ 1 (measureNewtonPotential d σ) := by
  rw [contDiff_one_iff_fderiv, fderiv_measureNewtonPotential h hd hδ0 hδ1]
  exact ⟨fun x => (hasFDerivAt_measureNewtonPotential h hd hδ0 hδ1 x).differentiableAt,
    (innerSL ℝ).continuous.comp (continuous_measureNewtonGradient h hd hδ0 hδ1)⟩

/-- `Dw` is globally `(1-δ)`-Hölder with constant `C_{d,δ} A`. -/
theorem holderWith_fderiv_measureNewtonPotential (h : IsDecayMeasure σ δ A R) (hd : 2 ≤ d)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    HolderWith (newtonHolderConst d δ * A).toNNReal (1 - δ).toNNReal
      (fderiv ℝ (measureNewtonPotential d σ)) := by
  rw [fderiv_measureNewtonPotential h hd hδ0 hδ1]
  intro x y
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← map_sub, innerSL_apply_norm,
    ← dist_eq_norm, ← dist_eq_norm, ← edist_dist, ← edist_dist]
  exact holderWith_measureNewtonGradient h hd hδ0 hδ1 x y

/-- **Paper Prop 9.7(a)** in the anchor form: `w ∈ C^{1,1-δ}` (on any set). -/
theorem isC1HolderOn_measureNewtonPotential (h : IsDecayMeasure σ δ A R) (hd : 2 ≤ d)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (U : Set (Euc d)) :
    IsC1HolderOn (measureNewtonPotential d σ) U (1 - δ).toNNReal :=
  ⟨(contDiff_measureNewtonPotential h hd hδ0 hδ1).contDiffOn, fun _ _ _ =>
    ⟨_, (holderWith_fderiv_measureNewtonPotential h hd hδ0 hδ1).holderOnWith _⟩⟩

/-- **Paper Prop 9.7(a), global gradient bound**:
`‖∇w(x)‖ ≤ (2^{d-1} A/(1 - 2^{-(1-δ)}) + σ(ℝ^d))/σ_d`. -/
theorem norm_measureNewtonGradient_le (h : IsDecayMeasure σ δ A R) (hd : 2 ≤ d) (hδ1 : δ < 1)
    (x : Euc d) :
    ‖measureNewtonGradient d σ x‖ ≤
      (2 ^ ((d : ℝ) - 1) * A / (1 - 2 ^ (-(1 - δ))) + (σ univ).toReal) / unitSphereArea d := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hσd := unitSphereArea_pos (d := d) (by omega)
  have hfin := h.isFiniteMeasure
  have hI := h.integrable_fundamentalGradient_sub hd hδ1 x
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_add_compl measurableSet_ball hI.norm (s := ball x 1)]
  have h1 := h.setIntegral_norm_fundamentalGradient_le hd hδ1 x one_pos
  rw [Real.one_rpow, mul_one] at h1
  have h2 : ∫ y in (ball x 1)ᶜ, ‖fundamentalGradient d (x - y)‖ ∂σ ≤ (σ univ).toReal / unitSphereArea d := by
    calc ∫ y in (ball x 1)ᶜ, ‖fundamentalGradient d (x - y)‖ ∂σ
        ≤ ∫ y in (ball x 1)ᶜ, 1 / unitSphereArea d ∂σ := by
          refine setIntegral_mono_on hI.norm.integrableOn (integrableOn_const (measure_ne_top _ _))
            measurableSet_ball.compl fun y hy => ?_
          rw [mem_compl_iff, mem_ball, not_lt, dist_eq_norm, norm_sub_rev] at hy
          have := norm_fundamentalGradient_le_of_le (d := d) (by omega) one_pos hy
          rwa [one_pow, one_mul] at this
      _ = (σ (ball x 1)ᶜ).toReal * (1 / unitSphereArea d) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real]
      _ ≤ (σ univ).toReal * (1 / unitSphereArea d) := by
          gcongr
          · exact measure_ne_top _ _
          · exact subset_univ _
      _ = (σ univ).toReal / unitSphereArea d := by ring
  calc (∫ y in ball x 1, ‖fundamentalGradient d (x - y)‖ ∂σ) +
        ∫ y in (ball x 1)ᶜ, ‖fundamentalGradient d (x - y)‖ ∂σ
      ≤ 2 ^ ((d : ℝ) - 1) * A / (1 - 2 ^ (-(1 - δ))) / unitSphereArea d +
          (σ univ).toReal / unitSphereArea d := add_le_add h1 h2
    _ = _ := by ring

/-! ### The weak equation -/

/-- **Paper Prop 9.7(a), the equation** `-Δw = σ` in `𝒟'(ℝ^d)`: `∫ w (-Δφ) dx = ∫ φ dσ` for
`φ ∈ C²_c`. -/
theorem integral_measureNewtonPotential_mul_neg_laplacian (h : IsDecayMeasure σ δ A R)
    (hd : 2 ≤ d) {φ : Euc d → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    ∫ x, measureNewtonPotential d σ x * -Δ φ x = ∫ y, φ y ∂σ := by
  have hfin := h.isFiniteMeasure
  have hΔc : Continuous (Δ φ) := continuous_laplacian hφ
  have hgc : HasCompactSupport (fun x => -Δ φ x) := (hasCompactSupport_laplacian hφc).neg
  obtain ⟨M, hM⟩ := hΔc.neg.bounded_above_of_compact_support hgc
  obtain ⟨R', hR'⟩ := hgc.isCompact.isBounded.subset_ball (0 : Euc d)
  have hg : IsBoundedDensity (fun x => -Δ φ x) M R' :=
    ⟨hΔc.neg.measurable, fun y => by rw [← Real.norm_eq_abs]; exact hM y,
      fun y hy => hR' (subset_tsupport _ hy)⟩
  set ρ := |R| + |R'| with hρ
  set C := M * ∫ z in ball (0 : Euc d) ρ, |fundamentalSolution d z| with hCdef
  set F : Euc d × Euc d → ℝ := fun p => fundamentalSolution d (p.1 - p.2) * -Δ φ p.1 with hF
  have hFm : Measurable F :=
    (measurable_fundamentalSolution.comp (measurable_fst.sub measurable_snd)).mul
      (hΔc.measurable.comp measurable_fst).neg
  have hsec : ∀ y, Integrable (fun x => fundamentalSolution d (x - y) * -Δ φ x) := by
    intro y
    refine (integrable_fundamentalSolution_mul hd hg y).congr (Eventually.of_forall fun x => ?_)
    simp only [fundamentalSolution_sub_comm y x]
  have hFint : Integrable F (volume.prod σ) := by
    rw [integrable_prod_iff' hFm.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun y => hsec y, ?_⟩
    refine Integrable.mono' (integrable_const C)
      (hFm.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable) ?_
    filter_upwards [h.ae_mem_ball] with y hy
    rw [mem_ball, dist_zero_right] at hy
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have := integral_norm_fundamentalSolution_mul_le hd hg y (ρ := ρ)
      (by rw [hρ]; linarith [le_abs_self R, le_abs_self R'])
    refine le_trans (le_of_eq ?_) this
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hF, fundamentalSolution_sub_comm y x]
  calc ∫ x, measureNewtonPotential d σ x * -Δ φ x
      = ∫ x, ∫ y, fundamentalSolution d (x - y) * -Δ φ x ∂σ := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [measureNewtonPotential]
        rw [integral_mul_const]
    _ = ∫ y, ∫ x, fundamentalSolution d (x - y) * -Δ φ x ∂volume ∂σ :=
        integral_integral_swap (f := fun x y => fundamentalSolution d (x - y) * -Δ φ x) hFint
    _ = ∫ y, φ y ∂σ := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        exact integral_fundamentalSolution_mul_neg_laplacian hd hφ hφc y

/-- **Paper Prop 9.7(a)** in the frozen-anchor form: `w` is a weak solution of `-Δw = σ` on `ℝ^d`
(`IsWeakSolution univ 0 σ 0`). -/
theorem isWeakSolution_measureNewtonPotential (h : IsDecayMeasure σ δ A R) (hd : 2 ≤ d)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    IsWeakSolution univ 0 σ 0 (measureNewtonPotential d σ) := by
  intro φ hφ hφc _
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have hgreen := integral_mul_laplacian_eq_neg_integral_inner isOpen_univ
    (contDiff_measureNewtonPotential h hd hδ0 hδ1).contDiffOn hφ2 hφc (subset_univ _)
  have hw := integral_measureNewtonPotential_mul_neg_laplacian h hd hφ2 hφc
  rw [setIntegral_univ, integral_zero_measure, add_zero, integral_zero_measure, sub_zero, ← hw,
    show (fun x => measureNewtonPotential d σ x * -Δ φ x) =
      fun x => -(measureNewtonPotential d σ x * Δ φ x) by funext x; ring, integral_neg, hgreen,
    neg_neg]

end ParameterizedWalk
