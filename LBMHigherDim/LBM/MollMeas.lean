import LBMHigherDim.LBM.MollProb

/-!
# Theorem L2.B, part 3: joint measurability for the regularized clocks

`mollTrunc α ε g` is `µ_ε(g)` when its balls `B̄(0,n)` have finite mass (`mollLF`), `0` otherwise: a measurable family of locally
finite measures. `measurable_pcafClock_family_uncurry`: `(x, b, t) ↦ pcafClock (M x) b t` is jointly measurable.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

theorem measurable_mollMeasure_apply (α ε : ℝ) {A : Set (Euc d)} (hA : MeasurableSet A) :
    Measurable fun g : DistRd d => mollMeasure α ε g A := by
  have h : Measurable fun g : DistRd d => ∫⁻ y in A, ENNReal.ofReal (mollDensity α ε g y) :=
    (measurable_mollDensity_uncurry α ε).ennreal_ofReal.lintegral_prod_right'
  have e : (fun g : DistRd d => mollMeasure α ε g A) =
      fun g => ∫⁻ y in A, ENNReal.ofReal (mollDensity α ε g y) := funext fun g => by
    unfold mollMeasure; rw [withDensity_apply _ hA]
  rw [e]; exact h

/-- The fields whose `µ_ε` has finite mass on every `B̄(0,n)`. -/
def mollLF (α ε : ℝ) : Set (DistRd d) := {g | ∀ n : ℕ, mollMeasure α ε g (closedBall (0 : Euc d) n) ≠ ⊤}

theorem measurableSet_mollLF (α ε : ℝ) : MeasurableSet (mollLF (d := d) α ε) := by
  have e : mollLF (d := d) α ε = ⋂ n : ℕ, {g | mollMeasure α ε g (closedBall (0 : Euc d) n) ≠ ⊤} := by
    ext g; simp [mollLF]
  rw [e]
  exact MeasurableSet.iInter fun n =>
    (measurableSet_eq_fun (measurable_mollMeasure_apply α ε measurableSet_closedBall) measurable_const).compl

open Classical in
/-- `µ_ε(g)` on `mollLF`, `0` elsewhere. -/
noncomputable def mollTrunc (α ε : ℝ) (g : DistRd d) : Measure (Euc d) :=
  if g ∈ mollLF α ε then mollMeasure α ε g else 0

theorem mollTrunc_of_mem {α ε : ℝ} {g : DistRd d} (h : g ∈ mollLF α ε) : mollTrunc α ε g = mollMeasure α ε g := by
  unfold mollTrunc; rw [if_pos h]

theorem isLocallyFiniteMeasure_mollTrunc (α ε : ℝ) (g : DistRd d) : IsLocallyFiniteMeasure (mollTrunc α ε g) := by
  unfold mollTrunc
  split_ifs with h
  · refine ⟨fun x => ⟨ball x 1, ball_mem_nhds x one_pos, ?_⟩⟩
    have hsub : ball x 1 ⊆ closedBall (0 : Euc d) (⌈‖x‖⌉₊ + 1 : ℕ) := by
      intro v hv
      rw [mem_ball] at hv
      rw [mem_closedBall, dist_zero_right]
      push_cast
      linarith [norm_le_norm_add_norm_sub' v x, Nat.le_ceil ‖x‖, dist_eq_norm v x]
    exact lt_of_le_of_lt (measure_mono hsub) (lt_top_iff_ne_top.2 (h _))
  · infer_instance

open Classical in
theorem measurable_mollTrunc (α ε : ℝ) : Measurable (mollTrunc (d := d) α ε) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have e : (fun g : DistRd d => mollTrunc α ε g A) =
      fun g => if g ∈ mollLF α ε then mollMeasure α ε g A else 0 := by
    funext g; unfold mollTrunc; split_ifs <;> simp
  rw [e]
  exact Measurable.ite (measurableSet_mollLF α ε) (measurable_mollMeasure_apply α ε hA) measurable_const

theorem mem_mollLF_of_isLocallyFinite {α ε : ℝ} {g : DistRd d} (h : IsLocallyFiniteMeasure (mollMeasure α ε g)) :
    g ∈ mollLF α ε := fun n => measure_closedBall_lt_top.ne

/-- `(x, b, t) ↦ pcafClock (M x) b t` is jointly measurable for a measurable family of locally finite measures. -/
theorem measurable_pcafClock_family_uncurry {X : Type*} [MeasurableSpace X] {M : X → Measure (Euc d)}
    (hM : Measurable M) (hlf : ∀ x, IsLocallyFiniteMeasure (M x)) :
    Measurable fun p : (X × BrownianPath d) × ℝ≥0 => pcafClock (M p.1.1) p.1.2 p.2 := by
  show Measurable fun p : (X × BrownianPath d) × ℝ≥0 =>
    limsup (fun k : ℕ => ENNReal.ofReal (GMCTilings.clockApprox (M p.1.1) ((1 / 2) ^ k) p.1.2 p.2)) atTop
  refine Measurable.limsup fun k => ?_
  refine Measurable.ennreal_ofReal ?_
  have h := measurable_uncurry_of_continuous_of_measurable
    (u := fun (t : ℝ≥0) (p : X × BrownianPath d) => GMCTilings.clockApprox (M p.1) ((1 / 2) ^ k) p.2 t)
    (fun p => by have := hlf p.1; exact GMCTilings.continuous_clockApprox _ (GMCTilings.dyadic_pos k) p.2)
    (fun t => measurable_clockApprox_family hM hlf (GMCTilings.dyadic_pos k) t)
  exact h.comp measurable_swap

end LBMHigherDim
