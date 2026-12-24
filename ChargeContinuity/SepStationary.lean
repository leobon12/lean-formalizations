import ChargeContinuity.SepCoarse
import ChargeContinuity.SepEvents

/-!
# Separated observations for the stationary field `X` (the last part of Lemma 1.2)

`stationary_blockBound`: let the windows `U i` lie in balls of radius at most `ρ` inside `B(0,R)`. If they are separated for the whole-space field with constant `p`, then the inequality for blocks holds for `X = H_{0,∞}` with every exponent `p' > p`, as soon as `ρ ≤ ρ(R, p, p')`.
So the two arrangements serve for `X` too, with exponent `2` as in the paper (take `p = 3/2`, `p' = 2`), on scales below a fixed one.

Reason: on tests of integral zero `Var (X, ∑ φ i) ≤ Var (h, ∑ φ i) ≤ p ∑ Var (h, φ i) ≤ p (1-η)^{-1} ∑ Var (X, φ i)`; the last step is `rest_small`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace
open HigherDimLFPP (Rd IsWhiteNoise)
open HigherDimLQGMetric
open PositiveQMetric (NoiseKernel fineVector testNoiseVector restrictionSigma inner_testNoiseVector)
open NonposCharge (Setup)

namespace ChargeContinuity.Sep

variable {d : ℕ}

/-- elements of the span of the pairings with tests in `V` are pairings with tests in `V`, for every random distribution -/
theorem span_pair_gen {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → DistRd d} (hY : ∀ φ : TestRd0 d, MemLp (fun ω => Y ω φ.1) 2 P) (V : Set (Rd d)) {v : Lp ℝ 2 P}
    (hv : v ∈ Submodule.span ℝ ((fun φ => (hY φ).toLp (fun ω => Y ω φ.1)) '' {φ | tsupport φ.1 ⊆ V})) : ∃ φ : TestRd0 d, tsupport φ.1 ⊆ V ∧ (hY φ).toLp (fun ω => Y ω φ.1) = v := by
  induction hv using Submodule.span_induction with
  | mem v hv => obtain ⟨φ, h1, h2⟩ := hv; exact ⟨φ, h1, h2⟩
  | zero =>
    refine ⟨testRd0Zero, by change tsupport (0 : Rd d → ℝ) ⊆ V; simp, ?_⟩
    apply Lp.ext
    filter_upwards [(hY testRd0Zero).coeFn_toLp, Lp.coeFn_zero ℝ 2 P] with ω h1 h2
    rw [h1, h2]; exact map_zero (Y ω)
  | add v w _ _ hv hw =>
    obtain ⟨φ, h1, h2⟩ := hv
    obtain ⟨ψ, h3, h4⟩ := hw
    refine ⟨testRd0Add φ ψ, (tsupport_add (φ.1 : Rd d → ℝ) (ψ.1 : Rd d → ℝ)).trans (union_subset h1 h3), ?_⟩
    rw [← h2, ← h4, ← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (ae_of_all _ fun ω => map_add (Y ω) φ.1 ψ.1)
  | smul c v _ hv =>
    obtain ⟨φ, h1, h2⟩ := hv
    refine ⟨testRd0Smul c φ, (closure_mono (Function.support_const_smul_subset c (φ.1 : Rd d → ℝ))).trans h1, ?_⟩
    rw [← h2, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (ae_of_all _ fun ω => map_smul (Y ω) c φ.1)

/-- **Lemma 1.2 for the stationary field `X = H_{0,∞}`.** -/
theorem stationary_blockBound [NeZero d] (K : NoiseKernel d) {p p' : ℝ} (hp : 1 ≤ p) (hpp : p < p') (R : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {ι : Type*} [Fintype ι] (U : ι → Set (Rd d)) (z : ι → Rd d),
      (∀ i, U i ⊆ Metric.closedBall (z i) ρ) → (∀ i, U i ⊆ Metric.closedBall 0 R) → WindowsSep U p → BlockBound P (fun i => restrictionSigma S.Hfine (U i)) p' := by
  have hd : 1 ≤ d := NeZero.one_le
  have hp0 : 0 < p := by linarith
  have hp'0 : 0 < p' := by linarith
  obtain ⟨ρ, hρ, hsmall⟩ := rest_small K R (η := 1 - p / p') (by rw [sub_pos, div_lt_one hp'0]; exact hpp)
  refine ⟨ρ, hρ, ?_⟩
  intro Ω _ P S ι _ U z hU hUR hsep F hF h0 h1
  have hP := S.isProbabilityMeasure
  let a : TestRd0 d → HigherDimLFPP.WN d := fun φ => fineVector K one φ.1
  let t : TestRd0 d → HigherDimLFPP.WN d := testNoiseVector K
  have hae : ∀ φ : TestRd0 d, (fun ω => S.Hfine ω φ.1) =ᵐ[P] S.W (a φ) := fun φ => S.fine.ae_pairing φ.1
  have hL2 : ∀ φ : TestRd0 d, MemLp (fun ω => S.Hfine ω φ.1) 2 P := fun φ => (memLp_congr_ae (hae φ)).2 (S.whiteNoise.memLp (a φ) 2 (by norm_num))
  have hG : IsGaussianProcess (fun (φ : TestRd0 d) ω => S.Hfine ω φ.1) P := (S.whiteNoise.isGaussianProcess_comp a).congr fun φ => (hae φ).symm
  have hc : ∀ φ : TestRd0 d, ∫ ω, S.Hfine ω φ.1 ∂P = 0 := fun φ => by rw [integral_congr_ae (hae φ), S.whiteNoise.integral_eq_zero]
  refine block_holder hG hc (fun φ => (measurable_distOn_apply φ.1).comp S.fine.measurable) hL2 (B := fun i => {φ | tsupport φ.1 ⊆ U i}) (hp.trans hpp.le) ?_ hF h0 h1
  intro v hv
  choose φ hφ hφv using fun i => span_pair_gen hL2 (U i) (hv i)
  have hin : ∀ φ ψ : TestRd0 d, ⟪(hL2 φ).toLp _, (hL2 ψ).toLp _⟫ = ⟪a φ, a ψ⟫ := by
    intro φ ψ
    rw [← S.whiteNoise.cov_eq, L2.inner_def]
    unfold covariance
    rw [S.whiteNoise.integral_eq_zero, S.whiteNoise.integral_eq_zero]
    apply integral_congr_ae
    filter_upwards [(hL2 φ).coeFn_toLp, (hL2 ψ).coeFn_toLp, hae φ, hae ψ] with ω h1 h2 h3 h4
    rw [h1, h2, h3, h4]
    simp [mul_comm]
  have hnorm : ∀ i, ‖v i‖ ^ 2 = ‖a (φ i)‖ ^ 2 := fun i => by rw [← hφv, ← real_inner_self_eq_norm_sq, hin, real_inner_self_eq_norm_sq]
  have hsum : ‖∑ i, v i‖ ^ 2 = ‖∑ i, a (φ i)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, sum_inner, sum_inner]
    simp only [inner_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [← hφv, ← hφv, hin]
  -- `h` has at least the variance of `X`
  have horth : ⟪∑ i, a (φ i), ∑ i, (t (φ i) - a (φ i))⟫ = 0 := by
    rw [sum_inner]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [inner_sum]
    exact Finset.sum_eq_zero fun j _ => inner_fine_rest K (φ i) (φ j)
  have hle : ‖∑ i, a (φ i)‖ ^ 2 ≤ ‖∑ i, t (φ i)‖ ^ 2 := by
    have e : ∑ i, t (φ i) = ∑ i, a (φ i) + ∑ i, (t (φ i) - a (φ i)) := by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by abel
    rw [e, norm_add_sq_real, horth]
    nlinarith [sq_nonneg ‖∑ i, (t (φ i) - a (φ i))‖]
  have ht : ‖∑ i, t (φ i)‖ ^ 2 = ∑ i, ∑ j, logCovRd (φ i).1 (φ j).1 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp only [inner_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => inner_testNoiseVector K (φ i) (φ j)
  have hone : ∀ i, p * logCovRd (φ i).1 (φ i).1 ≤ p' * ‖a (φ i)‖ ^ 2 := by
    intro i
    have h2 := hsmall (z i) (φ i) ((hφ i).trans (hU i)) ((hφ i).trans (hUR i))
    have h3 : ‖t (φ i)‖ ^ 2 = logCovRd (φ i).1 (φ i).1 := by rw [← real_inner_self_eq_norm_sq]; exact inner_testNoiseVector K _ _
    have h4 : ‖t (φ i)‖ ^ 2 = ‖a (φ i)‖ ^ 2 + ‖t (φ i) - a (φ i)‖ ^ 2 := by
      have e : t (φ i) = a (φ i) + (t (φ i) - a (φ i)) := by abel
      have h5 : ⟪a (φ i), t (φ i) - a (φ i)⟫ = 0 := inner_fine_rest K (φ i) (φ i)
      conv_lhs => rw [e]
      rw [norm_add_sq_real, h5]; ring
    rw [logNorm_sq hd] at h2
    change ‖t (φ i) - a (φ i)‖ ^ 2 ≤ _ at h2
    rw [h3] at h4
    have h6 : p / p' * logCovRd (φ i).1 (φ i).1 ≤ ‖a (φ i)‖ ^ 2 := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hp'0] at h6
    linarith
  rw [hsum]
  simp only [hnorm]
  calc _ ≤ _ := hle
    _ = _ := ht
    _ ≤ p * ∑ i, logCovRd (φ i).1 (φ i).1 := hsep φ hφ
    _ ≤ p' * ∑ i, ‖a (φ i)‖ ^ 2 := by rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => hone i

end ChargeContinuity.Sep
