import ChargeContinuity.CanHiChaosTilt
import ChargeContinuity.CanHiChaosOpen

/-!
# Points sampled from the chaos are thick: (2.3) of the paper

`ae_ae_thick`: for every dimension and every real `β`, almost surely `H_i(x)/(i log 2) → -β` for almost every point `x` of the chaos of `-X` at `β`.
The proof does not use that the limit defining the chaos exists: if it does not, the chaos is `0`. For an open set the mass in the limit is at most the lower limit of the masses, so the first moment bound of
`CanHiChaosTilt` passes to the limit, and Borel–Cantelli applies for almost every `ω`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open PositiveQMetric NonposCharge NonposCharge.Proofs
open scoped ENNReal

namespace ChargeContinuity.CanHi

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem chaosApprox_eq (S : Setup K P) (β : ℝ) (n : ℕ) (ω : Ω) : chaosApprox S β n ω = volume.withDensity fun x => dens S β n x ω := rfl

theorem continuous_densR (S : Setup K P) (β : ℝ) (n : ℕ) (ω : Ω) : Continuous fun x => Real.exp (-β * S.H 0 n x ω - β ^ 2 / 2 * (n * Real.log 2)) :=
  Real.continuous_exp.comp ((continuous_const.mul (S.continuous_H n.cast_nonneg ω)).sub continuous_const)

instance isLocallyFiniteMeasure_chaosApprox (S : Setup K P) (β : ℝ) (n : ℕ) (ω : Ω) : IsLocallyFiniteMeasure (chaosApprox S β n ω) :=
  IsLocallyFiniteMeasure.withDensity_ofReal (continuous_densR S β n ω)

/-- the chaos of an open bounded set is at most the lower limit of the approximations -/
theorem chaos_open_le (S : Setup K P) (β : ℝ) (ω : Ω) {U : Set (Space d)} (hU : IsOpen U) (hb : Bornology.IsBounded U) :
    chaos S β ω U ≤ liminf (fun n => chaosApprox S β n ω U) atTop := by
  by_cases h : ∃ μ, LBMHigherDim.IsVagueLimitSeq (fun n => chaosApprox S β n ω) μ
  · exact vague_open_le (fun n => isLocallyFiniteMeasure_chaosApprox S β n ω) (LBMHigherDim.isVagueLimitSeq_vagueLim h) hU hb
  · rw [chaos, LBMHigherDim.vagueLim_of_not h]; exact zero_le

/-- `(ω,x) ↦ density` on a measurable random set -/
theorem measurable_dens_ind (S : Setup K P) (β : ℝ) (n : ℕ) {E : Set (Ω × Space d)} (hE : MeasurableSet E) : Measurable fun p : Ω × Space d => dens S β n p.2 p.1 * E.indicator 1 p :=
  (measurable_dens S β n).mul (measurable_one.indicator hE)

theorem chaosApprox_apply (S : Setup K P) (β : ℝ) (n : ℕ) {E : Set (Ω × Space d)} (hE : MeasurableSet E) (ω : Ω) :
    chaosApprox S β n ω {x | (ω, x) ∈ E} = ∫⁻ x, dens S β n x ω * E.indicator 1 (ω, x) := by
  have hm : MeasurableSet {x | (ω, x) ∈ E} := measurable_prodMk_left hE
  rw [chaosApprox_eq, withDensity_apply _ hm, ← lintegral_indicator hm]
  refine lintegral_congr fun x => ?_
  by_cases h : (ω, x) ∈ E
  · rw [indicator_of_mem (show x ∈ {x | (ω, x) ∈ E} from h), indicator_of_mem h, Pi.one_apply, mul_one]
  · rw [indicator_of_notMem (show x ∉ {x | (ω, x) ∈ E} from h), indicator_of_notMem h, mul_zero]

theorem measurable_chaosApprox_apply (S : Setup K P) (β : ℝ) (n : ℕ) {E : Set (Ω × Space d)} (hE : MeasurableSet E) : Measurable fun ω => chaosApprox S β n ω {x | (ω, x) ∈ E} := by
  simp only [chaosApprox_apply S β n hE]
  exact (measurable_dens_ind S β n hE).lintegral_prod_right'

/-- mean of the approximate mass of a random set -/
theorem lintegral_chaosApprox_apply [SFinite P] (S : Setup K P) (β : ℝ) (n : ℕ) {E : Set (Ω × Space d)} (hE : MeasurableSet E) :
    ∫⁻ ω, chaosApprox S β n ω {x | (ω, x) ∈ E} ∂P = ∫⁻ x, ∫⁻ ω, dens S β n x ω * E.indicator 1 (ω, x) ∂P := by
  simp only [chaosApprox_apply S β n hE]
  exact lintegral_lintegral_swap (measurable_dens_ind S β n hE).aemeasurable

/-- mean of the approximate mass of a fixed set -/
theorem lintegral_chaosApprox [SFinite P] (S : Setup K P) (β : ℝ) (n : ℕ) {B : Set (Space d)} (hB : MeasurableSet B) : ∫⁻ ω, chaosApprox S β n ω B ∂P = volume B := by
  have h := lintegral_chaosApprox_apply S β n (measurable_snd hB : MeasurableSet {p : Ω × Space d | p.2 ∈ B})
  refine h.trans ?_
  have : ∀ x, ∫⁻ ω, dens S β n x ω * {p : Ω × Space d | p.2 ∈ B}.indicator 1 (ω, x) ∂P = B.indicator 1 x := fun x => by
    by_cases hx : x ∈ B
    · simp [hx, lintegral_dens]
    · simp [hx]
  exact (lintegral_congr this).trans (lintegral_indicator_one hB)

/-- the far points of one scale in a ball -/
def farB (S : Setup K P) (β ε R : ℝ) (j : ℕ) : Set (Ω × Space d) := {p | p.2 ∈ far S β ε j p.1 ∩ Metric.ball 0 R}

theorem measurableSet_farB (S : Setup K P) (β ε R : ℝ) (j : ℕ) : MeasurableSet (farB S β ε R j) :=
  (measurableSet_far S β ε j).inter (measurable_snd Metric.isOpen_ball.measurableSet)

/-- the mean mass of the far points of the scale `j ≤ n` -/
theorem lintegral_farB_le [SFinite P] (S : Setup K P) (β : ℝ) {ε : ℝ} (hε : 0 < ε) (R : ℝ) {j n : ℕ} (hjn : j ≤ n) :
    ∫⁻ ω, chaosApprox S β n ω {x | (ω, x) ∈ farB S β ε R j} ∂P ≤ 2 * ENNReal.ofReal (Real.exp (-(ε ^ 2 * (j * Real.log 2) / 2))) * volume (Metric.ball (0 : Space d) R) := by
  rw [lintegral_chaosApprox_apply S β n (measurableSet_farB S β ε R j), ← lintegral_indicator_const Metric.isOpen_ball.measurableSet]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ Metric.ball (0 : Space d) R
  · rw [indicator_of_mem hx]
    refine (lintegral_mono fun ω => ?_).trans (lintegral_dens_far_le S β hε hjn x)
    refine mul_le_mul_right (?_ : _ ≤ _) _
    by_cases h : x ∈ far S β ε j ω
    · have h1 : (ω, x) ∈ farB S β ε R j := ⟨h, hx⟩
      have h2 : ω ∈ {ω | x ∈ far S β ε j ω} := h
      rw [indicator_of_mem h1, indicator_of_mem h2]; exact le_rfl
    · have h1 : (ω, x) ∉ farB S β ε R j := fun h' => h h'.1
      rw [indicator_of_notMem h1]; exact zero_le
  · have h0 : ∀ ω, dens S β n x ω * (farB S β ε R j).indicator 1 (ω, x) = 0 := fun ω => by
      have h1 : (ω, x) ∉ farB S β ε R j := fun h' => hx h'.2
      rw [indicator_of_notMem h1, mul_zero]
    rw [indicator_of_notMem hx, lintegral_congr h0, lintegral_zero]

theorem tsum_gauss_ne_top {ε : ℝ} (hε : 0 < ε) : ∑' j : ℕ, ENNReal.ofReal (Real.exp (-(ε ^ 2 * (j * Real.log 2) / 2))) ≠ ∞ := by
  have hl : 0 < ε ^ 2 * Real.log 2 / 2 := by have := Real.log_pos one_lt_two; positivity
  refine Summable.tsum_ofReal_ne_top ((Real.summable_exp_nat_mul_iff.2 (neg_lt_zero.2 hl)).congr fun j => ?_)
  congr 1; ring

/-- the masses of the far points of all scales have a finite sum -/
theorem ae_tsum_far (S : Setup K P) (β : ℝ) {ε : ℝ} (hε : 0 < ε) (R : ℝ) :
    ∀ᵐ ω ∂P, ∑' j : ℕ, chaos S β ω (far S β ε j ω ∩ Metric.ball 0 R) ≠ ∞ := by
  have := S.isProbabilityMeasure
  let g : ℕ → Ω → ℝ≥0∞ := fun j ω => liminf (fun n => chaosApprox S β n ω {x | (ω, x) ∈ farB S β ε R j}) atTop
  have hm : ∀ j n, Measurable fun ω => chaosApprox S β n ω {x | (ω, x) ∈ farB S β ε R j} := fun j n => measurable_chaosApprox_apply S β n (measurableSet_farB S β ε R j)
  have hg : ∀ j, Measurable (g j) := fun j => .liminf (hm j)
  have h1 : ∀ j, ∫⁻ ω, g j ω ∂P ≤ 2 * ENNReal.ofReal (Real.exp (-(ε ^ 2 * (j * Real.log 2) / 2))) * volume (Metric.ball (0 : Space d) R) := fun j => by
    refine (lintegral_liminf_le (hm j)).trans (liminf_le_of_frequently_le' (Eventually.frequently ?_))
    filter_upwards [eventually_ge_atTop j] with n hn using lintegral_farB_le S β hε R hn
  have h2 : ∫⁻ ω, ∑' j, g j ω ∂P ≠ ∞ := by
    rw [lintegral_tsum fun j => (hg j).aemeasurable]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h1)
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) (tsum_gauss_ne_top hε)) Metric.isBounded_ball.measure_lt_top.ne
  filter_upwards [ae_lt_top (Measurable.tsum hg) h2] with ω hω
  exact ne_top_of_le_ne_top hω.ne (ENNReal.tsum_le_tsum fun j => chaos_open_le S β ω ((isOpen_far S β ε j ω).inter Metric.isOpen_ball) (Metric.isBounded_ball.subset inter_subset_right))

/-- **(2.3) for the levels `H_i`**: almost surely, almost every point of the chaos of `-X` at `β` has thickness `-β`. -/
theorem ae_ae_thick (S : Setup K P) (β : ℝ) :
    ∀ᵐ ω ∂P, ∀ᵐ x ∂(chaos S β ω), Tendsto (fun i : ℕ => S.H 0 i x ω / (i * Real.log 2)) atTop (𝓝 (-β)) := by
  have hall : ∀ᵐ ω ∂P, ∀ m R : ℕ, ∑' j : ℕ, chaos S β ω (far S β (1 / ((m : ℝ) + 1)) j ω ∩ Metric.ball 0 R) ≠ ∞ :=
    ae_all_iff.2 fun m => ae_all_iff.2 fun R => ae_tsum_far S β (by positivity) R
  filter_upwards [hall] with ω hω
  have h1 : ∀ᵐ x ∂(chaos S β ω), ∀ m R : ℕ, ∀ᶠ j : ℕ in atTop, x ∉ far S β (1 / ((m : ℝ) + 1)) j ω ∩ Metric.ball 0 R :=
    ae_all_iff.2 fun m => ae_all_iff.2 fun R => ae_eventually_notMem (hω m R)
  filter_upwards [h1] with x hx
  obtain ⟨R, hR⟩ := exists_nat_gt ‖x‖
  refine Metric.tendsto_atTop'.2 fun δ hδ => ?_
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hx m R)
  refine ⟨N, fun j hj => ?_⟩
  have h2 : x ∉ far S β (1 / ((m : ℝ) + 1)) j ω := fun h => hN j hj.le ⟨h, by simpa using hR⟩
  have h3 : |S.H 0 j x ω + β * (j * Real.log 2)| ≤ 1 / ((m : ℝ) + 1) * (j * Real.log 2) := not_lt.1 h2
  have hv : 0 < (j : ℝ) * Real.log 2 := mul_pos (by exact_mod_cast (Nat.zero_le N).trans_lt hj) (Real.log_pos one_lt_two)
  rw [Real.dist_eq, sub_neg_eq_add, show S.H 0 j x ω / (j * Real.log 2) + β = (S.H 0 j x ω + β * (j * Real.log 2)) / (j * Real.log 2) by rw [add_div, mul_div_assoc, div_self hv.ne', mul_one], abs_div, abs_of_pos hv]
  exact ((div_le_iff₀ hv).2 h3).trans_lt hm

end ChargeContinuity.CanHi
