import ChargeContinuity.StatementAssignment
import NonposCharge.Proofs.S03Rat
import NonposCharge.Proofs.S02BandCov

/-!
# One point of the stationary bands under the weight of the chaos (paper, page 7 and (2.3))

* `lintegral_exp_pair`: `E exp(a H_n(x) + b H_j(x)) = exp((a² n + 2ab j + b² j) (log 2)/2)` for `j ≤ n`, any `d ≥ 1`.
* `lintegral_dens`: the density of `μ_{β,n}` has mean one.
* `lintegral_dens_far_le`: under the weight of `μ_{β,n}` at `x`, the value `H_j(x)` is within `ε j log 2` of `-β j log 2` up to probability `2 e^{-ε² j (log 2)/2}`, uniformly in `n ≥ j`. Every real `β`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open PositiveQMetric NonposCharge NonposCharge.Proofs
open scoped ENNReal

namespace ChargeContinuity.CanHi

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

omit [NeZero d] in
theorem inner_bandKer (K : NoiseKernel d) {j n : ℝ} (hjn : j ≤ n) (x : Space d) :
    inner ℝ (bandKer K 0 n x) (bandKer K 0 j x) = ‖bandKer K 0 j x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  unfold bandKer
  rw [HigherDimLFPP.inner_bandVec K.2 (scale_pos _) (scale_pos _), HigherDimLFPP.inner_bandVec K.2 (scale_pos _) (scale_pos _), max_self, max_eq_right (scale_le hjn)]

omit [NeZero d] in
theorem normSq_bandKer (K : NoiseKernel d) {j : ℝ} (hj : 0 ≤ j) (x : Space d) : ‖bandKer K 0 j x‖ ^ 2 = j * Real.log 2 := by
  rw [norm_bandKer K hj, Real.sq_sqrt (mul_nonneg (by linarith) (Real.log_nonneg one_le_two)), sub_zero]

theorem lintegral_exp_pair (S : Setup K P) (a b : ℝ) {j n : ℝ} (hj : 0 ≤ j) (hjn : j ≤ n) (x : Space d) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (a * S.H 0 n x ω + b * S.H 0 j x ω)) ∂P = ENNReal.ofReal (Real.exp ((a ^ 2 * n + 2 * a * b * j + b ^ 2 * j) * Real.log 2 / 2)) := by
  have hW := S.whiteNoise
  have hc : (fun ω => ENNReal.ofReal (Real.exp (a * S.H 0 n x ω + b * S.H 0 j x ω))) =ᵐ[P]
      fun ω => ENNReal.ofReal (Real.exp (1 * S.W (a • bandKer K 0 n x + b • bandKer K 0 j x) ω)) := by
    filter_upwards [(S.band_le (hj.trans hjn)).ae_eq x, (S.band_le hj).ae_eq x, hW.add_ae (a • bandKer K 0 n x) (b • bandKer K 0 j x), hW.smul_ae a (bandKer K 0 n x),
      hW.smul_ae b (bandKer K 0 j x)] with ω h1 h2 h3 h4 h5
    rw [h1, h2, one_mul, h3, h4, h5]
  rw [lintegral_congr_ae hc, ← ofReal_integral_eq_lintegral_ofReal (HigherDimLFPP.Lower.integrable_exp_W hW _ 1) (ae_of_all _ fun _ => (Real.exp_pos _).le),
    HigherDimLFPP.Lower.integral_exp_W hW, norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, mul_pow, mul_pow, normSq_bandKer K (hj.trans hjn),
    normSq_bandKer K hj, inner_bandKer K hjn, normSq_bandKer K hj]
  simp only [Real.norm_eq_abs, sq_abs, RCLike.conj_to_real]
  congr 2; ring

/-- the density of `μ_{β,n}` at `x` -/
def dens (S : Setup K P) (β : ℝ) (n : ℕ) (x : Space d) (ω : Ω) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-β * S.H 0 n x ω - β ^ 2 / 2 * (n * Real.log 2)))

theorem measurable_H_uncurry (S : Setup K P) {n : ℝ} (hn : 0 ≤ n) : Measurable fun p : Ω × Space d => S.H 0 n p.2 p.1 :=
  (measurable_uncurry_of_continuous_of_measurable (u := fun (x : Space d) (ω : Ω) => S.H 0 n x ω) (S.continuous_H hn) (S.measurable_H hn)).comp measurable_swap

theorem measurable_dens (S : Setup K P) (β : ℝ) (n : ℕ) : Measurable fun p : Ω × Space d => dens S β n p.2 p.1 :=
  (((measurable_H_uncurry S n.cast_nonneg).const_mul (-β)).sub_const _).exp.ennreal_ofReal

theorem lintegral_dens_exp (S : Setup K P) (β b c : ℝ) {j n : ℕ} (hjn : j ≤ n) (x : Space d) :
    ∫⁻ ω, dens S β n x ω * ENNReal.ofReal (Real.exp (b * S.H 0 j x ω + c)) ∂P = ENNReal.ofReal (Real.exp ((-(2 * β * b) + b ^ 2) * (j * Real.log 2) / 2 + c)) := by
  have h : ∀ ω, dens S β n x ω * ENNReal.ofReal (Real.exp (b * S.H 0 j x ω + c)) =
      ENNReal.ofReal (Real.exp (c - β ^ 2 / 2 * (n * Real.log 2))) * ENNReal.ofReal (Real.exp (-β * S.H 0 n x ω + b * S.H 0 j x ω)) := fun ω => by
    rw [dens, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add]
    congr 2; ring
  simp only [h]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_exp_pair S (-β) b j.cast_nonneg (Nat.cast_le.2 hjn), ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2; ring

theorem lintegral_dens (S : Setup K P) (β : ℝ) (n : ℕ) (x : Space d) : ∫⁻ ω, dens S β n x ω ∂P = 1 := by
  simpa using lintegral_dens_exp S β 0 0 (le_refl n) x

/-- the points where `H_j` is not within `ε j log 2` of `-β j log 2` -/
def far (S : Setup K P) (β ε : ℝ) (j : ℕ) (ω : Ω) : Set (Space d) := {x | ε * (j * Real.log 2) < |S.H 0 j x ω + β * (j * Real.log 2)|}

theorem isOpen_far (S : Setup K P) (β ε : ℝ) (j : ℕ) (ω : Ω) : IsOpen (far S β ε j ω) :=
  isOpen_lt continuous_const ((S.continuous_H j.cast_nonneg ω).add continuous_const).abs

theorem measurableSet_far (S : Setup K P) (β ε : ℝ) (j : ℕ) : MeasurableSet {p : Ω × Space d | p.2 ∈ far S β ε j p.1} :=
  measurableSet_lt measurable_const ((measurable_H_uncurry S j.cast_nonneg).add_const _).abs

/-- **(2.3) at one point and one scale.** -/
theorem lintegral_dens_far_le (S : Setup K P) (β : ℝ) {ε : ℝ} (hε : 0 < ε) {j n : ℕ} (hjn : j ≤ n) (x : Space d) :
    ∫⁻ ω, dens S β n x ω * {ω | x ∈ far S β ε j ω}.indicator 1 ω ∂P ≤ 2 * ENNReal.ofReal (Real.exp (-(ε ^ 2 * (j * Real.log 2) / 2))) := by
  set v := j * Real.log 2 with hv
  have hv0 : 0 ≤ v := mul_nonneg j.cast_nonneg (Real.log_nonneg one_le_two)
  have hm : ∀ b c : ℝ, Measurable fun ω => dens S β n x ω * ENNReal.ofReal (Real.exp (b * S.H 0 j x ω + c)) := fun b c =>
    ((measurable_dens S β n).comp (measurable_id.prodMk measurable_const)).mul (((S.measurable_H j.cast_nonneg x).const_mul b).add_const c).exp.ennreal_ofReal
  calc _ ≤ ∫⁻ ω, (dens S β n x ω * ENNReal.ofReal (Real.exp (ε * S.H 0 j x ω + (ε * β * v - ε ^ 2 * v))) +
        dens S β n x ω * ENNReal.ofReal (Real.exp (-ε * S.H 0 j x ω + (-(ε * β * v) - ε ^ 2 * v)))) ∂P := by
        refine lintegral_mono fun ω => ?_
        rw [← mul_add]
        refine mul_le_mul_right (?_ : _ ≤ _) _
        by_cases h : ω ∈ {ω | x ∈ far S β ε j ω}
        swap
        · rw [indicator_of_notMem h]; exact zero_le
        rw [indicator_of_mem h, Pi.one_apply]
        have h1 : ∀ t : ℝ, 0 ≤ t → 1 ≤ ENNReal.ofReal (Real.exp t) := fun t ht => ENNReal.one_le_ofReal.2 (Real.one_le_exp ht)
        rcases lt_abs.1 (show ε * v < |S.H 0 j x ω + β * v| from h) with h | h
        · exact le_trans (h1 _ (by nlinarith)) le_self_add
        · exact le_trans (h1 _ (by nlinarith)) le_add_self
    _ = _ := by
        rw [lintegral_add_left (hm _ _), lintegral_dens_exp S β _ _ hjn, lintegral_dens_exp S β _ _ hjn, two_mul (ENNReal.ofReal _)]
        rw [← hv]; congr 3 <;> ring

end ChargeContinuity.CanHi
