import LBMHigherDim.LBM.Approx
import LBMHigherDim.GMC.Ident.Bridge

/-!
# Joint measurability of the clock in a parameter and the path (Definition L2.13, L2-GMC-6)

For a measurable family `M : X → Measure (Euc d)` of locally finite measures (e.g. `ω ↦ Ψ_α(h ω)`): the mollified
densities, the approximations `A^ε`, the clock `pcafClock (M x) b t` and the defining set `Λ = {ClockExists}` are jointly
measurable in `(x, b)`. The proofs are GMCTilings' (`Clock/JointMeasurable.lean`, for its `gmc`), for any family.
Also: `eq_of_monotone_of_eqOn_rat`, a continuous function and a monotone one agreeing at nonnegative rationals agree.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open BouRabeeGwynne ParameterizedWalk

attribute [local irreducible] GMCTilings.mollTest

variable {d : ℕ} {X : Type*} [MeasurableSpace X] {M : X → Measure (Euc d)}

theorem measurable_mollDens_family (hM : Measurable M) (hlf : ∀ x, IsLocallyFiniteMeasure (M x)) {ε : ℝ}
    (hε : 0 < ε) : Measurable fun p : X × Euc d => GMCTilings.mollDens (M p.1) ε p.2 :=
  GMCTilings.measurable_uncurry_swap (g := fun x y => GMCTilings.mollDens (M x) ε y)
    (fun x => by have := hlf x; exact GMCTilings.continuous_mollDens (M x) hε)
    (fun y => measurable_integral_of_measurable hM hlf (GMCTilings.mollTest ε y).continuous
      (GMCTilings.mollTest ε y).hasCompactSupport)

theorem clockApprox_eq_integral_Ioc (ν : Measure (Euc d)) (ε : ℝ) (w : BrownianPath d) (t : ℝ≥0) :
    GMCTilings.clockApprox ν ε w t = ∫ u in Set.Ioc (0 : ℝ) t, GMCTilings.mollDens ν ε (w u.toNNReal) := by
  rw [GMCTilings.clockApprox_eq_timeIntegral, timeIntegral, intervalIntegral.integral_of_le t.coe_nonneg]

theorem measurable_clockApprox_family (hM : Measurable M) (hlf : ∀ x, IsLocallyFiniteMeasure (M x)) {ε : ℝ}
    (hε : 0 < ε) (t : ℝ≥0) : Measurable fun p : X × BrownianPath d => GMCTilings.clockApprox (M p.1) ε p.2 t := by
  have h1 : Measurable fun r : (X × BrownianPath d) × ℝ => r.1.2 r.2.toNNReal :=
    GMCTilings.measurable_comp_toNNReal (Z := fun r : (X × BrownianPath d) × ℝ => r.1.2) (T := fun r => r.2)
      (measurable_snd.comp measurable_fst) measurable_snd
  have hf : Measurable fun r : (X × BrownianPath d) × ℝ => GMCTilings.mollDens (M r.1.1) ε (r.1.2 r.2.toNNReal) :=
    Measurable.comp (g := fun p : X × Euc d => GMCTilings.mollDens (M p.1) ε p.2)
      (f := fun r : (X × BrownianPath d) × ℝ => (r.1.1, r.1.2 r.2.toNNReal)) (measurable_mollDens_family hM hlf hε)
      ((measurable_fst.comp measurable_fst).prodMk h1)
  have h2 : Measurable fun p : X × BrownianPath d =>
      ∫ u in Set.Ioc (0 : ℝ) t, GMCTilings.mollDens (M p.1) ε (p.2 u.toNNReal) :=
    (hf.stronglyMeasurable.integral_prod_right').measurable
  have e : (fun p : X × BrownianPath d => GMCTilings.clockApprox (M p.1) ε p.2 t) =
      fun p => ∫ u in Set.Ioc (0 : ℝ) t, GMCTilings.mollDens (M p.1) ε (p.2 u.toNNReal) :=
    funext fun p => clockApprox_eq_integral_Ioc _ ε p.2 t
  rw [e]
  exact h2

/-- The clock `pcafClock (M x) b t` is jointly measurable in `(x, b)` (Definition L2.13). -/
theorem measurable_pcafClock_family (hM : Measurable M) (hlf : ∀ x, IsLocallyFiniteMeasure (M x)) (t : ℝ≥0) :
    Measurable fun p : X × BrownianPath d => pcafClock (M p.1) p.2 t := by
  show Measurable fun p : X × BrownianPath d =>
    limsup (fun k : ℕ => ENNReal.ofReal (GMCTilings.clockApprox (M p.1) ((1 / 2) ^ k) p.2 t)) atTop
  exact Measurable.limsup fun k => (measurable_clockApprox_family hM hlf (GMCTilings.dyadic_pos k) t).ennreal_ofReal

/-- The defining set `Λ[M x]` is jointly measurable in `(x, b)`. -/
theorem measurableSet_clockExists_family (hM : Measurable M) (hlf : ∀ x, IsLocallyFiniteMeasure (M x)) :
    MeasurableSet {p : X × BrownianPath d | GMCTilings.ClockExists (M p.1) p.2} := by
  have hiff : ∀ p : X × BrownianPath d, GMCTilings.ClockExists (M p.1) p.2 ↔
      GMCTilings.CauchyRat fun (k : ℕ) t => GMCTilings.clockApprox (M p.1) ((1 / 2) ^ k) p.2 t := fun p => by
    have := hlf p.1
    exact GMCTilings.exists_tendstoLocallyUniformly_iff fun k =>
      GMCTilings.continuous_clockApprox _ (GMCTilings.dyadic_pos k) p.2
  have e : {p : X × BrownianPath d | GMCTilings.ClockExists (M p.1) p.2} =
      ⋂ n : ℕ, ⋂ m : ℕ, ⋃ K : ℕ, ⋂ j : ℕ, ⋂ k : ℕ, ⋂ q : ℚ,
      {p : X × BrownianPath d | (K ≤ j ∧ K ≤ k ∧ (0 : ℚ) ≤ q ∧ q ≤ (n : ℚ)) →
        p ∈ {p : X × BrownianPath d | |GMCTilings.clockApprox (M p.1) ((1 / 2) ^ j) p.2 (q : ℝ).toNNReal -
          GMCTilings.clockApprox (M p.1) ((1 / 2) ^ k) p.2 (q : ℝ).toNNReal| ≤ 1 / ((m : ℝ) + 1)}} := by
    ext p
    simp only [Set.mem_ofPred_eq, hiff, GMCTilings.CauchyRat, mem_iInter, mem_iUnion]
    constructor
    · intro h n m
      obtain ⟨K, hK⟩ := h n m
      exact ⟨K, fun j k q hc => hK j k q hc.1 hc.2.1 hc.2.2.1 hc.2.2.2⟩
    · intro h n m
      obtain ⟨K, hK⟩ := h n m
      exact ⟨K, fun j k q h1 h2 h3 h4 => hK j k q ⟨h1, h2, h3, h4⟩⟩
  rw [e]
  refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun m => MeasurableSet.iUnion fun K =>
    MeasurableSet.iInter fun j => MeasurableSet.iInter fun k => MeasurableSet.iInter fun q =>
      GMCTilings.measurableSet_imp_const _ ?_
  have hm : Measurable fun p : X × BrownianPath d =>
      |GMCTilings.clockApprox (M p.1) ((1 / 2) ^ j) p.2 (q : ℝ).toNNReal -
        GMCTilings.clockApprox (M p.1) ((1 / 2) ^ k) p.2 (q : ℝ).toNNReal| :=
    ((measurable_clockApprox_family hM hlf (GMCTilings.dyadic_pos j) _).sub
      (measurable_clockApprox_family hM hlf (GMCTilings.dyadic_pos k) _)).abs
  exact measurableSet_le hm measurable_const

/-- A continuous function and a monotone function on `ℝ≥0` (values in `ℝ≥0∞`) that agree at every nonnegative rational
agree everywhere. -/
theorem eq_of_monotone_of_eqOn_rat {f g : ℝ≥0 → ℝ≥0∞} (hf : Continuous f) (hg : Monotone g)
    (h : ∀ q : ℚ, f (q : ℝ).toNNReal = g (q : ℝ).toNNReal) (t : ℝ≥0) : f t = g t := by
  have hlim : ∀ u : ℕ → ℚ, Tendsto (fun n => ((u n : ℚ) : ℝ)) atTop (𝓝 (t : ℝ)) →
      Tendsto (fun n => f ((u n : ℝ)).toNNReal) atTop (𝓝 (f t)) := fun u hu => by
    have h1 : Tendsto (fun n => ((u n : ℝ)).toNNReal) atTop (𝓝 t) := by
      have := (continuous_real_toNNReal.tendsto (t : ℝ)).comp hu
      rw [Real.toNNReal_coe] at this
      exact this
    exact (hf.tendsto t).comp h1
  apply le_antisymm
  · obtain ⟨u, -, hu_lt, hu⟩ := Real.exists_seq_rat_strictMono_tendsto (t : ℝ)
    refine le_of_tendsto' (hlim u hu) fun n => ?_
    rw [h]
    refine hg ?_
    rw [Real.toNNReal_le_iff_le_coe]
    exact (hu_lt n).le
  · obtain ⟨v, -, hv_gt, hv⟩ := Real.exists_seq_rat_strictAnti_tendsto (t : ℝ)
    refine ge_of_tendsto' (hlim v hv) fun n => ?_
    rw [h]
    refine hg ?_
    rw [Real.le_toNNReal_iff_coe_le (le_trans t.coe_nonneg (hv_gt n).le)]
    exact (hv_gt n).le

end LBMHigherDim
