import AlmostSureLFPP.StatementCutoffs
import LQGMetric.LFPP.WeylBounds

/-!
# Tests of the heat kernel cutoff and of the sharp cutoff

* `heatConv_const`: `c ∗ p_{ε²/2} = c`; `abs_heatConv_le`: `|f ∗ p_{ε²/2}| ≤ ‖f‖`.
* `medianNormalizer_sharp`: for the sharp cutoff the normalizer is the number `𝔞_ε` of the library on nonpositive charge ("the annular normalization" of [N]).
* `hcut_two_rpow`: `S.hcut .sphere 2^{-t} = H_t + G`; `isNormalizedLGF_hp`: the field `S.hp .sphere` of `sharp_converges` is the pinned field.
* `exists_setup_space`: setups exist.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric NonposCharge
open scoped ENNReal NNReal BoundedContinuousFunction

namespace AlmostSureLFPP.ST

variable {d : ℕ}

theorem heatConv_const (ε : Scale) (c : ℝ) (x : Space 2) : heatConv ε (BoundedContinuousFunction.const _ c) x = c := by
  have hs : 0 < ε.1 ^ 2 / 2 := div_pos (pow_pos ε.2 2) two_pos
  change ∫ w : ℂ, LQGMetric.heatKernel (ε.1 ^ 2 / 2) (planeIso.symm x) w * c = c
  rw [integral_mul_const, LQGMetric.integral_heatKernel _ hs, one_mul]

/-- The convolution is bounded by `‖f‖`; no default value of the integral is used, since `heatKernel` is integrable. -/
theorem abs_heatConv_le (ε : Scale) (f : Space 2 →ᵇ ℝ) (x : Space 2) : |heatConv ε f x| ≤ ‖f‖ := by
  have hs : 0 < ε.1 ^ 2 / 2 := div_pos (pow_pos ε.2 2) two_pos
  have h0 : ∀ w : ℂ, 0 ≤ LQGMetric.heatKernel (ε.1 ^ 2 / 2) (planeIso.symm x) w := fun w => by unfold LQGMetric.heatKernel; positivity
  have hi := (LQGMetric.integrable_heatKernel _ hs (planeIso.symm x)).mul_const ‖f‖
  refine (norm_integral_le_of_norm_le (f := fun w : ℂ => LQGMetric.heatKernel (ε.1 ^ 2 / 2) (planeIso.symm x) w * f (planeIso w)) hi (ae_of_all _ fun w => ?_)).trans_eq ?_
  · rw [norm_mul, Real.norm_of_nonneg (h0 w)]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (h0 w)
  · rw [integral_mul_const, LQGMetric.integral_heatKernel _ hs, one_mul]

section Sharp
variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **"The annular normalization"**: `Med T(D_h^ε)` for the sharp cutoff is the number `𝔞_ε` of the library. -/
theorem medianNormalizer_sharp (S : Setup K P) (ψ a : ℝ) (ε : Scale) : medianNormalizer P ψ (shell a) (fun ω => S.hcut .sphere ε.1 ω) = S.aeps .sphere a ψ ε.1 := by
  refine congrArg ENNReal.toReal (congrArg (lowerMed P) (funext fun ω => ?_))
  exact congrArg (fun F => crossT F a (2 * a)) (funext fun p => (plDist_eq ψ (S.hcut .sphere ε.1 ω).continuous p.1 p.2).symm)

theorem hcut_two_rpow (S : Setup K P) (t : ℝ≥0) (ω : Ω) : S.hcut .sphere ((2 : ℝ) ^ (-(t : ℝ))) ω = S.sharp t ω + S.G ω := S.hcut_sphere t ω

theorem isNormalizedLGF_hp (hd : 3 ≤ d) (S : Setup K P) : HigherDimLQGMetric.IsNormalizedLGF (S.hp .sphere) P := S.isNormalizedLGF_h hd

theorem exists_setup_space (hd : 1 ≤ d) (K : NoiseKernel d) : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω), Nonempty (Setup K P) := Setup.exists_probabilitySpace hd K

/-- Joint continuity of `H_t(x)` gives joint continuity of the cutoff fields `(ε, x) ↦ h_{ε}(x)`. -/
theorem HasJointSharpField.hcut {S : Setup K P} (hS : HasJointSharpField S) : ∀ᵐ ω ∂P, Continuous fun p : Scale × Space d => S.hcut .sphere p.1.1 ω p.2 := by
  filter_upwards [hS] with ω h
  have h1 : Continuous fun p : Scale × Space d => (cutT p.1.1, p.2) := by
    refine Continuous.prodMk (continuous_real_toNNReal.comp ?_) continuous_snd
    refine continuous_iff_continuousAt.2 fun p => ?_
    have h2 : ContinuousAt (fun q : Scale × Space d => 1 / q.1.1) p := continuousAt_const.div (continuous_subtype_val.comp continuous_fst).continuousAt p.1.2.ne'
    exact h2.logb (one_div_pos.2 p.1.2).ne'
  exact (h.comp h1).add ((S.Gp .sphere ω).continuous.comp continuous_snd)

end Sharp

end AlmostSureLFPP.ST
