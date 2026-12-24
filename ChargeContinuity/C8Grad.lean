import ChargeContinuity.C8State
import ChargeContinuity.C8Mden
import ChargeContinuity.SkelCJoin

/-!
# `StC8`, part 7: `C6` for the translated state, in the coordinates

For a fixed translation `v`: `x ↦ g(state(x)(· + v))` is Lipschitz (`lip_part`) and its derivatives are, up to `Cλ`, the integrals of `Mden` (`grad_part`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set TopologicalSpace
open PositiveQMetric
open scoped NNReal ENNReal RealInnerProductSpace

namespace ChargeContinuity.C8
open Skel Skel.Sec3 NonposCharge NonposCharge.Proofs NonposCharge.Proofs.Mean

variable {d : ℕ} [NeZero d] {K : NoiseKernel d}

/-- the conclusion of `StC6a` with the constant `C`, for one functional -/
def Grad6 (K : NoiseKernel d) (Q : Par d) (C : ℝ) : Prop := ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∀ᵐ ω ∂P, ∀ (L : ℕ) (v : WhiteNoiseIndex d), BandL L v →
    (∀ v' : WhiteNoiseIndex d, BandL L v' → |Q.g (addSt K v L (stX S ω)) - Q.g (addSt K v' L (stX S ω))| ≤ (Q.t * √L + C * Q.lam) * ‖v - v'‖) ∧
    (Q.g (addSt K v L (stX S ω)) < Q.cap → ∀ ν : Measure (Space d), Q.IsLim (addSt K v L (stX S ω)) ν → ∀ y : WhiteNoiseIndex d, BandL L y → ∀ δ : ℝ,
      HasDerivAt (fun s : ℝ => Q.g (addSt K (v + s • y) L (stX S ω))) δ 0 → |δ - Q.t * ∫ z, kf K y L z ∂ν| ≤ C * Q.lam * ‖y‖)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- the translated state with the coordinates `x` -/
def ys (S : Setup K P) {N : ℕ} (e : Fin N → WhiteNoiseIndex d) (L : ℕ) (v : Space d) (x : GSpace N) (ω : Ω) : St d := shSt v (addSt K (Vb e x) L (perpSt S e L ω))

theorem ys_eq (S : Setup K P) {N : ℕ} (e : Fin N → WhiteNoiseIndex d) (L : ℕ) (v : Space d) {S' : Setup K P} (hS' : ∀ ω, stX S' ω = shSt v (stX S ω)) (x : GSpace N) (ω : Ω) :
    ys S e L v x ω = addSt K (tr v (Vb e x - Vb e (xi S.W e ω))) L (stX S' ω) := by
  rw [ys, addSt_perpSt, shSt_addSt, hS']

variable {Q : Par d} {C : ℝ} {L N : ℕ} {e : Fin N → WhiteNoiseIndex d}

omit [NeZero d] in
theorem band_tr (heL : ∀ i, BandL L (e i)) (v : Space d) (x y : GSpace N) : BandL L (tr v (Vb e x - Vb e y)) := by
  rw [← map_sub]; exact bandL_symm_tr v (bandL_Vb heL _)

theorem lip_part (h6 : Grad6 K Q C) (S : Setup K P) (he : Orthonormal ℝ e) (heL : ∀ i, BandL L (e i)) (v : Space d) :
    ∀ᵐ ω ∂P, LipschitzWith (Q.t * √L + C * Q.lam).toNNReal fun x => Q.g (ys S e L v x ω) := by
  obtain ⟨S', hS'⟩ := exists_shift S v
  filter_upwards [h6 S'] with ω hω
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, ys_eq S e L v hS', ys_eq S e L v hS']
  refine ((hω L _ (band_tr heL v x _)).1 _ (band_tr heL v y _)).trans ?_
  rw [← map_sub, LinearIsometryEquiv.norm_map, sub_sub_sub_cancel_right, ← map_sub, norm_Vb he, dist_eq_norm]
  exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (norm_nonneg _)

/-- `C6` in the coordinates: `ν` is any choice which is a limit of near minimizers below the cap and `0` at the cap -/
theorem grad_part (h6 : Grad6 K Q C) (hC : 0 ≤ C) (hl : 0 ≤ Q.lam) (S : Setup K P) (he : Orthonormal ℝ e) (heL : ∀ i, BandL L (e i)) {v : Space d} (hv : ‖v‖ ≤ 1) :
    ∀ᵐ ω ∂P, ∀ (x : GSpace N) (ν : Measure (Space d)), ν univ ≤ 1 → ν (V3c d)ᶜ = 0 → (Q.g (ys S e L v x ω) < Q.cap → Q.IsLim (ys S e L v x ω) ν) → (Q.g (ys S e L v x ω) = Q.cap → ν = 0) →
      ∀ (h : GSpace N) (δ : ℝ), HasDerivAt (fun s : ℝ => Q.g (ys S e L v (x + s • h) ω)) δ 0 → |δ - ∑ i, h i * ∫ q, Mden K Q.t L v ν q * e i q| ≤ C * Q.lam * ‖h‖ := by
  obtain ⟨S', hS'⟩ := exists_shift S v
  obtain ⟨R, hR⟩ := NonposCharge.exists_isKernelRadius K
  filter_upwards [h6 S'] with ω hω x ν hν1 hνV hlim hzero h δ hδ
  rw [sum_Mden hR Q.t L hv hν1 hνV]
  have e1 : ∀ s : ℝ, ys S e L v (x + s • h) ω = addSt K (tr v (Vb e x - Vb e (xi S.W e ω)) + s • tr v (Vb e h)) L (stX S' ω) := fun s => by
    rw [ys_eq S e L v hS', ← map_smul, ← map_add, ← map_smul (Vb e), map_add (Vb e), add_sub_right_comm]
  simp only [e1] at hδ
  have hn : ‖tr v (Vb e h)‖ = ‖h‖ := by rw [LinearIsometryEquiv.norm_map, norm_Vb he]
  rcases (Q.g_le_cap hl (ys S e L v x ω)).lt_or_eq with h1 | h1
  · have h2 := hlim h1
    rw [ys_eq S e L v hS'] at h1 h2
    rw [← hn]
    exact (hω L _ (band_tr heL v x _)).2 h1 ν h2 _ (bandL_symm_tr v (bandL_Vb heL h)) δ hδ
  · rw [hzero h1, integral_zero_measure, mul_zero, sub_zero]
    rw [ys_eq S e L v hS'] at h1
    rw [SkelC.deriv_cap hl h1 hδ, abs_zero]
    positivity

end ChargeContinuity.C8
