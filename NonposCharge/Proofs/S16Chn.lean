import NonposCharge.Proofs.S13Exi
import NonposCharge.Proofs.S13Hme
import NonposCharge.Proofs.S13Res
import NonposCharge.Proofs.S14Unq
import NonposCharge.Proofs.S16CrsBar
import NonposCharge.Proofs.S16Esp
import NonposCharge.Proofs.S16ReaEsc

/-!
# Proposition 16.27 (`prop:escape`): the case `q < 0`

`exists_limit_metD`: there are `D_∞` as in Theorem 12.4 and a strong exponential metric `D` as in Theorem 13.8 with `D_h = 𝖣`. With the uniqueness theorem `X_h = c𝖣`, so the summable chain of Proposition 16.25 is one for `X_h` and for its
multiple `X_{h^pin}`, and Lemma 16.26 applies.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal

namespace NonposCharge.Proofs
namespace S16Chn

variable {d : ℕ}

/-- There is a cutoff `ϑ₀`. -/
theorem exists_isCutoff : ∃ θ : Test d, IsCutoff θ := by
  let f : Space d → ℝ := fun x => Real.smoothTransition ((1 - ‖x‖ ^ 2) * (4 / 3))
  have h0 : ∀ x : Space d, 1 ≤ ‖x‖ → f x = 0 := fun x hx => Real.smoothTransition.zero_of_nonpos (by nlinarith)
  have hs : HasCompactSupport f := HasCompactSupport.intro (isCompact_closedBall (0 : Space d) 1) fun x hx => h0 x (by
    rw [mem_closedBall_zero_iff, not_le] at hx; exact hx.le)
  refine ⟨⟨f, Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_norm_sq ℝ)).mul contDiff_const), hs, subset_univ _⟩, ?_,
    fun x => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, fun x hx => ?_, fun x hx => h0 x hx.le⟩
  · intro x y h
    change f x = f y
    simp only [f, h]
  · exact Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg x])

variable [NeZero d]

/-- `D_∞` of Theorem 12.4 and the strong exponential metric `D` of Theorem 13.8, with `D_h = 𝖣` almost surely for every setup. -/
theorem exists_limit_metD (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) :
    ∃ (Dinf : Noise d → ExtMetric (Space d)) (D : Distribution d → LSCMetric (Space d)), IsLocalLimitMetric K ξ Dinf ∧ IsLimitMetric K ξ D ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∀ᵐ ω ∂P, (D (S.h ω)).toExtMetric = S.metD ξ Dinf ω := by
  obtain ⟨Dinf, hDinf⟩ := (local_convergence (K := K) hd hξ hq).1
  obtain ⟨⟨Ψ⟩, -, C₃, -, hC₃⟩ := residual_projection hd K
  obtain ⟨⟨t, ht⟩, h2⟩ := limit_function_of_field hd K hξ hq hDinf C₃
  obtain ⟨Φ₀, e, he⟩ := h2 hC₃ t ht
  obtain ⟨θ, hθ⟩ := exists_isCutoff (d := d)
  obtain ⟨Ω₀, _, P₀, ⟨S₀⟩⟩ := Setup.exists_probabilitySpace (d := d) (by omega) K
  let A : EtaData K := ⟨t, fun n => (toPos (S₀.a ξ (t n)))⁻¹, e, Ψ, θ⟩
  have hA : A.Good ξ Dinf C₃ Φ₀ := ⟨ht, fun S n => by
    change ((toPos (S₀.a ξ (t n)))⁻¹ : PosReal).1 = _
    rw [S.a_eq S₀]
    change ((toPos (S₀.a ξ (t n)) : PosReal) : ℝ)⁻¹ = _
    rw [coe_toPos (S₀.a_pos hξ _)], he, hθ⟩
  refine ⟨Dinf, A.map ξ, hDinf, (exists_strongExpMetric hd K hξ hq hDinf A hA).1, fun S => ?_⟩
  filter_upwards [(good_fields hd K hξ hq hDinf A hA).2 S] with ω h
  exact ExtMetric.ext h

/-- For every strong exponential metric `X`, almost surely `X_h = c𝖣` with a deterministic constant `c`. -/
theorem exists_smul_metD (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0)
    {X : Distribution d → LSCMetric (Space d)} (hX : IsStrongExpMetric ξ (charge K ξ) X) :
    ∃ (Dinf : Noise d → ExtMetric (Space d)) (c : PosReal), IsLocalLimitMetric K ξ Dinf ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), ∀ᵐ ω ∂P, (X (S.h ω)).toExtMetric = smulMet c (S.metD ξ Dinf ω) := by
  obtain ⟨Dinf, D, hDinf, hD, hDh⟩ := exists_limit_metD hd K hξ hq
  obtain ⟨c, hc, h⟩ := uniqueness hd K hξ hq hX hD
  refine ⟨Dinf, ⟨c, hc⟩, hDinf, fun {Ω _ P} S => ?_⟩
  have := S.isProbabilityMeasure
  filter_upwards [h P (S.hp .sphere) (S.isLGFPlusCont_hp .sphere), hDh S] with ω h1 h2
  rw [← h2]
  refine ExtMetric.ext fun ⟨x, y⟩ => ?_
  rw [smulMet_apply]
  exact h1 x y

/-- A summable chain as in Proposition 16.25. -/
def HasChain (D : ExtMetric (Space d)) : Prop :=
  ∃ x : ℕ → Space d, (∀ k, 1 ≤ k → x k ∈ escQ k) ∧ ∑' k : ℕ, intDist D (escF (k + 1)) (x (k + 1)) (x (k + 2)) < ∞

theorem HasChain.smul {D : ExtMetric (Space d)} (h : HasChain D) (c : PosReal) : HasChain (smulMet c D) := by
  obtain ⟨x, hx, hs⟩ := h
  refine ⟨x, hx, ?_⟩
  simp only [Apx.intDist_smulMet, ENNReal.tsum_mul_left]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hs

end S16Chn

open S16Chn

/-- **Proposition 16.27** (`prop:escape`), the case `q < 0`, for the field with any pinning. -/
theorem charge_negative {d : ℕ} [NeZero d] (hd : 3 ≤ d) {K : NoiseKernel d} {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ < 0)
    {X : Distribution d → LSCMetric (Space d)} (hX : IsStrongExpMetric ξ (charge K ξ) X)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (pin : Pinning d) :
    ∀ᵐ ω ∂P, HasEscapingCurve (X (S.hp pin ω)).toExtMetric ∧ ¬ ComponentComplete (X (S.hp pin ω)).toExtMetric := by
  obtain ⟨Dinf, c, hDinf, hc⟩ := exists_smul_metD hd K hξ hq.le hX
  have h1 : ∀ᵐ ω ∂P, S.h ω ∈ {g : Distribution d | HasChain (X g).toExtMetric} := by
    refine ae_mem_of_noise hd _ (fun {Ω₀ _ P₀} S₀ => ?_) S P S.h ((S.isNormalizedLGF_h hd).1.measurable) rfl
    filter_upwards [hc S₀, escape_points hd hξ hq hDinf S₀] with ω h2 h3
    rw [h2]
    exact HasChain.smul h3 c
  filter_upwards [h1, ae_hp_scale hd hX S pin, ae_locallyRegular_h hd hξ hX S pin] with ω h2 ⟨b, hb, h3⟩ h4
  have h5 : (X (S.hp pin ω)).toExtMetric = smulMet ⟨b, hb⟩ (X (S.h ω)).toExtMetric := ExtMetric.ext fun p => by
    rw [smulMet_apply]; exact h3 p
  have h6 : HasChain (X (S.hp pin ω)).toExtMetric := by
    rw [h5]; exact HasChain.smul h2 _
  obtain ⟨x, hx, hs⟩ := h6
  obtain ⟨h7, -, -, -, h8⟩ := escape_curve hd h4 hx hs
  exact ⟨h7, h8⟩

end NonposCharge.Proofs
