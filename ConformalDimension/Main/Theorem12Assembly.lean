import ConformalDimension.Main.Prop72
import ConformalDimension.Graph.TheoremACorollary
import ConformalDimension.ConfDimAPI.Assembly
import ConformalDimension.ConfDimAPI.Parameters
import ConformalDimension.BallMass.Prop62
import ConformalDimension.Inputs.Proper
import HigherDimLQGMetric.Metric.WeylAxioms
import HigherDimLQGMetric.Field.Basic
import HigherDimLQGMetric.Field.LGFPlusCont
import HigherDimLQGMetric.Field.SphereAvgBasic
import LBMHigherDim.Field.Similarity

/-!
# Theorem 1.2 from Proposition 7.2 (packet ASM-pre, item 2; blueprint A §A9.5)

`theorem12_of_prop72`: for the hypotheses of the frozen `ConformalDimension.theorem12` (`d ≥ 2`, `0 < γ < √(2d)`,
`ξ > 0`, `D` strong at `(ξ, d/γ + γ/2)`, a whole-space LGF `h` on a probability space `Ω : Type`) together with
`Prop72Statement d γ ξ D`, the exact conclusion of `theorem12`. `theorem12_of_forall_prop72` is the same in the
anchor's form: Proposition 7.2 for all admissible `(d, γ, ξ, D)` implies the statement of `theorem12` verbatim.

*Proof* (blueprint A §A9.5). Let `h̄ = h − h₁(0)` (`addConst (h ω) (-sphereAvg (h ω) 1 0)`, again a whole-space LGF,
`isWholeSpaceLGF_normalize`), `M ω := D_{h̄(ω)}`, `µ ω := canonGMC γ h̄(ω)`.
* (SH) a.s. for `M`: `D_{h̄}` is a length metric (axiom (I)) and proper (`strong_proper`, using `√(2d) < d/γ + γ/2`,
  Lemma 0.1): `ae_isLength_properSpace`.
* For fixed `p > d`: Proposition 7.2 gives `α, ζ, η` with `ParamsA α ζ η` and `q > γ/ξ`; take
  `q₀ := (γ/ξ + q)/2 ∈ (γ/ξ, q)`. (H1) a.s. from Proposition 6.2 applied to the field `h̄` (whose normalization is
  a.s. `h̄` itself, `ae_addConst_normalize`) through `ae_ballMassLower` (`ae_ballMassLower_normalize`); (H2) a.s. from
  Proposition 7.2 at `q₀` through `productDecay_of_tsum_ne_top` (the same measure `µ`).
* Theorem A, Corollary C and Theorem B (`natCast_le_confDim`) are combined by PA-5's
  `theorem12_conclusion_of_theoremA`: the conclusion of `theorem12` for `D_{h̄}`.
* Transfer to `D_h`: a.s. `D_h = e^{ξ h₁(0)} D_{h̄}` (axioms (I) + (III) with the constant function `h₁(0)`,
  `ae_apply_eq_exp_mul_normalize`), and both conclusions are invariant under multiplying the metric by a positive
  constant (`confDim_eq_of_eq_mul`, `exists_metricOn_of_eq_mul`: the identity `(ℝ^d, K·D) → (ℝ^d, D)` is
  quasisymmetric, PD1).

`prop72Statement_of_unnormalized`: Proposition 7.2 with the weights of `D_h` in place of those of `D_{h̄}` (a stronger
statement, the first wording of packet ASM-pre) implies `Prop72Statement` (apply it to the field `h̄`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ConformalDimension

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open LBMHigherDim (canonGMC)
open ConformalDimension.Graph (ParamsA vWeight BallMassLower ae_ballMassLower productDecay_of_tsum_ne_top
  theorem12_conclusion_of_theoremA)

variable {d : ℕ}

/-! ### The normalized field `h̄ = h − h₁(0)` -/

/-- The normalized field `h̄ = h − h₁(0)` of a whole-space LGF is a whole-space LGF. -/
theorem isWholeSpaceLGF_normalize {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → DistRd d}
    (hh : IsWholeSpaceLGF h P) : IsWholeSpaceLGF (fun ω => addConst (h ω) (-sphereAvg (h ω) 1 0)) P :=
  hh.addConst (hh.measurable.sphereAvg 1 0).neg

/-- Normalizing twice changes nothing: a.s. `h̄₁(0) = 0`, so `h̄ − h̄₁(0) = h̄` (`d ≥ 2`). -/
theorem ae_addConst_normalize (hd : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DistRd d} (hh : IsWholeSpaceLGF h P) :
    ∀ᵐ ω ∂P, addConst (addConst (h ω) (-sphereAvg (h ω) 1 0))
      (-sphereAvg (addConst (h ω) (-sphereAvg (h ω) 1 0)) 1 0) = addConst (h ω) (-sphereAvg (h ω) 1 0) := by
  filter_upwards [hh.ae_sphereAvg_addConst hd] with ω hω
  rw [hω 1 one_pos 0, add_neg_cancel, neg_zero, addConst_zero]

/-- **`D_h = e^{ξ h₁(0)} D_{h̄}`** almost surely, for a strong metric (axioms (I) and (III) with the constant function
`h₁(0)`, applied to the field `h̄`). -/
theorem ae_apply_eq_exp_mul_normalize {ξ Q : ℝ} {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ Q D) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → DistRd d} (hh : IsWholeSpaceLGF h P) :
    ∀ᵐ ω ∂P, ∀ x y : Rd d, (D (h ω)).1 (x, y) =
      Real.exp (ξ * sphereAvg (h ω) 1 0) * (D (addConst (h ω) (-sphereAvg (h ω) 1 0))).1 (x, y) := by
  filter_upwards [hD.ae_apply_addFun_const (isWholeSpaceLGF_normalize hh).isLGFPlusCont] with ω hω x y
  have e := hω (sphereAvg (h ω) 1 0) x y
  rwa [addFun_const, addConst_addConst, neg_add_cancel, addConst_zero] at e

/-! ### Invariance of the conclusion under multiplying the metric by a positive constant -/

/-- If `D' = K·D` with `K > 0`, then `D' ≤ max(K, K⁻¹)·D` and `D ≤ max(K, K⁻¹)·D'`. -/
theorem apply_le_max_inv_mul {D D' : ContMetric d} {K : ℝ} (hK : 0 < K)
    (hDD' : ∀ x y, D'.1 (x, y) = K * D.1 (x, y)) :
    (∀ x y, D'.1 (x, y) ≤ max K K⁻¹ * D.1 (x, y)) ∧ ∀ x y, D.1 (x, y) ≤ max K K⁻¹ * D'.1 (x, y) := by
  refine ⟨fun x y => ?_, fun x y => ?_⟩
  · rw [hDD']
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (D.nonneg _ _)
  · have e : D.1 (x, y) = K⁻¹ * D'.1 (x, y) := by
      rw [hDD', ← mul_assoc, inv_mul_cancel₀ hK.ne', one_mul]
    rw [e]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (D'.nonneg _ _)

/-- `Cdim(ℝ^d, K·D) = Cdim(ℝ^d, D)` for `K > 0` (PD1's `confDim_eq_of_le_mul`). -/
theorem confDim_eq_of_eq_mul {D D' : ContMetric d} {K : ℝ} (hK : 0 < K)
    (hDD' : ∀ x y, D'.1 (x, y) = K * D.1 (x, y)) : confDim D'.Space = confDim D.Space :=
  confDim_eq_of_le_mul D' D (apply_le_max_inv_mul hK hDD').2 (apply_le_max_inv_mul hK hDD').1

/-- The "more precisely" clause transfers from `D` to `D' = K·D`, `K > 0`: the same metric `δ` works, since the identity
`(ℝ^d, K·D) → (ℝ^d, D)` is quasisymmetric (PD1's `isQuasisymmetric_pt_unpt_of_le_mul`, Lemma 1.7). -/
theorem exists_metricOn_of_eq_mul {D D' : ContMetric d} {K : ℝ} (hK : 0 < K)
    (hDD' : ∀ x y, D'.1 (x, y) = K * D.1 (x, y)) {p : ℝ}
    (h : ∃ δ : MetricOn D.Space, IsQuasisymmetric δ.pt ∧ μH[p] (univ : Set δ.Space) = 0) :
    ∃ δ : MetricOn D'.Space, IsQuasisymmetric δ.pt ∧ μH[p] (univ : Set δ.Space) = 0 := by
  obtain ⟨δ, hδ, hμ⟩ := h
  have hqs : IsQuasisymmetric (fun x : D'.Space => D.pt (D'.unpt x)) :=
    isQuasisymmetric_pt_unpt_of_le_mul D' D (apply_le_max_inv_mul hK hDD').2 (apply_le_max_inv_mul hK hDD').1
  exact ⟨δ, hδ.comp hqs, hμ⟩

/-! ### The inputs (SH) and (H1) of Theorem A -/

/-- (SH) almost surely: for `d ≥ 2`, `0 < γ < √(2d)`, `ξ > 0` and a strong metric at `(ξ, d/γ + γ/2)`, a.s. `D_h` is a
length metric (axiom (I)) and `(ℝ^d, D_h)` is proper (`strong_proper`). -/
theorem ae_isLength_properSpace (hd : 2 ≤ d) {γ ξ : ℝ} (hγ : 0 < γ) (hγd : γ < Real.sqrt (2 * d)) (hξ : 0 < ξ)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → DistRd d) (hh : IsWholeSpaceLGF h P) :
    ∀ᵐ ω ∂P, (D (h ω)).IsLength ∧ ProperSpace (D (h ω)).Space := by
  have hQ : Real.sqrt (2 * d) < (d : ℝ) / γ + γ / 2 := sqrt_lt_div_add_half (Nat.cast_nonneg d) hγ hγd
  filter_upwards [hD.length P h hh.isLGFPlusCont, strong_proper hd hξ hQ hD P h hh] with ω h₁ h₂
  exact ⟨h₁, h₂⟩

/-- (H1) almost surely for the metric and the chaos of the normalized field `h̄`, every `q₀ > γ/ξ`: Proposition 6.2
(`BallMass.prop62`) applied to the field `h̄`, through `ae_ballMassLower`. -/
theorem ae_ballMassLower_normalize (hd : 2 ≤ d) {γ ξ : ℝ} (hγ : 0 < γ) (hγd : γ < Real.sqrt (2 * d))
    (hξ : 0 < ξ) {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → DistRd d) (hh : IsWholeSpaceLGF h P) {q₀ : ℝ} (hq₀ : γ / ξ < q₀) :
    ∀ᵐ ω ∂P, BallMassLower (D (addConst (h ω) (-sphereAvg (h ω) 1 0)))
      (canonGMC γ (addConst (h ω) (-sphereAvg (h ω) 1 0))) q₀ := by
  refine ae_ballMassLower P (fun ω => D (addConst (h ω) (-sphereAvg (h ω) 1 0)))
    (fun ω => canonGMC γ (addConst (h ω) (-sphereAvg (h ω) 1 0))) fun K hK => ?_
  filter_upwards [BallMass.prop62 hd hγ hγd hξ hD P _ (isWholeSpaceLGF_normalize hh) hq₀ K hK,
    ae_addConst_normalize hd hh] with ω h1 h2
  rwa [h2] at h1

/-! ### Theorem 1.2 -/

/-- **Theorem 1.2 from Proposition 7.2** (blueprint A §A9.5): under the hypotheses of the frozen `theorem12` and
`Prop72Statement d γ ξ D`, almost surely `Cdim(ℝ^d, D_h) = d`, and for each `p > d`, almost surely some metric `δ` on
`ℝ^d` makes the identity `(ℝ^d, D_h) → (ℝ^d, δ)` quasisymmetric and has `H^p_δ(ℝ^d) = 0`. Theorem A is applied to
`D_{h̄}` with the exponent `q₀ = (γ/ξ + q)/2`; the conclusion transfers to `D_h = e^{ξ h₁(0)} D_{h̄}`. -/
theorem theorem12_of_prop72 (hd : 2 ≤ d) {γ ξ : ℝ} (hγ : 0 < γ) (hγd : γ < Real.sqrt (2 * d)) (hξ : 0 < ξ)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D)
    (h72 : Prop72Statement d γ ξ D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → DistRd d) (hh : IsWholeSpaceLGF h P) :
    (∀ᵐ ω ∂P, confDim (D (h ω)).Space = d) ∧
      ∀ p : ℝ, (d : ℝ) < p → ∀ᵐ ω ∂P, ∃ δ : MetricOn (D (h ω)).Space,
        IsQuasisymmetric δ.pt ∧ μH[p] (univ : Set δ.Space) = 0 := by
  -- Theorem A, Corollary C and Theorem B for the metric `D_{h̄}` of the normalized field
  have H := theorem12_conclusion_of_theoremA P (fun ω => D (addConst (h ω) (-sphereAvg (h ω) 1 0)))
    (ae_isLength_properSpace hd hγ hγd hξ hD P _ (isWholeSpaceLGF_normalize hh)) fun p hp => by
      obtain ⟨α, ζ, η, hP, q, hq, h72p⟩ := h72 p hp
      have hq₀ : γ / ξ < (γ / ξ + q) / 2 := by linarith
      have hq₀q : (γ / ξ + q) / 2 < q := by linarith
      filter_upwards [ae_ballMassLower_normalize hd hγ hγd hξ hD P h hh hq₀,
        h72p ((γ / ξ + q) / 2) hq₀ hq₀q P h hh] with ω h1 h2
      exact ⟨_, α, ζ, η, (γ / ξ + q) / 2, hP, h1, productDecay_of_tsum_ne_top h2⟩
  -- transfer to `D_h = e^{ξ h₁(0)} D_{h̄}`
  refine ⟨?_, fun p hp => ?_⟩
  · filter_upwards [H.1, ae_apply_eq_exp_mul_normalize hD hh] with ω h1 h2
    rw [confDim_eq_of_eq_mul (Real.exp_pos _) h2]
    exact h1
  · filter_upwards [H.2 p hp, ae_apply_eq_exp_mul_normalize hD hh] with ω h1 h2
    exact exists_metricOn_of_eq_mul (Real.exp_pos _) h2 h1

/-- **Theorem 1.2 from Proposition 7.2, anchor form**: Proposition 7.2 for every admissible `(d, γ, ξ, D)` implies the
statement of the frozen `theorem12` verbatim (seal: `theorem12_of_forall_prop72 <proof of Prop 7.2>`). -/
theorem theorem12_of_forall_prop72
    (H : ∀ (d : ℕ) (γ ξ : ℝ), 2 ≤ d → 0 < γ → γ < Real.sqrt (2 * d) → 0 < ξ →
      ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D →
      Prop72Statement d γ ξ D) :
    ∀ (d : ℕ) (γ ξ : ℝ), 2 ≤ d → 0 < γ → γ < Real.sqrt (2 * d) → 0 < ξ →
    ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistRd d), IsWholeSpaceLGF h P →
      (∀ᵐ ω ∂P, confDim (D (h ω)).Space = d) ∧
      ∀ p : ℝ, (d : ℝ) < p → ∀ᵐ ω ∂P, ∃ δ : MetricOn (D (h ω)).Space,
        IsQuasisymmetric δ.pt ∧ μH[p] (univ : Set δ.Space) = 0 := by
  intro d γ ξ hd hγ hγd hξ D hD Ω _ P _ h hh
  exact theorem12_of_prop72 hd hγ hγd hξ hD (H d γ ξ hd hγ hγd hξ D hD) P h hh

/-! ### The unnormalized form of Proposition 7.2 -/

/-- Proposition 7.2 with the weights of `D_h` (instead of `D_{h̄}`; a stronger statement, since the additive constant
of `h` is arbitrary) implies `Prop72Statement`: apply it to the field `h̄`, whose normalization is a.s. `h̄`. -/
theorem prop72Statement_of_unnormalized (hd : 2 ≤ d) {γ ξ : ℝ} {D : DistRd d → ContMetric d}
    (H : ∀ p : ℝ, (d : ℝ) < p → ∃ α ζ η : ℝ, ParamsA α ζ η ∧ ∃ q : ℝ, γ / ξ < q ∧
      ∀ q₀ : ℝ, γ / ξ < q₀ → q₀ < q →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (h : Ω → DistRd d), IsWholeSpaceLGF h P →
        ∀ᵐ ω ∂P, ∀ K : Set (Rd d), IsCompact K →
          ∑' n : ℕ, ENNReal.ofReal (α ^ (-(q₀ * ((n + 1 : ℕ) : ℝ)))) *
            ∫⁻ x in K, ENNReal.ofReal
              ((∏ j ∈ Finset.Icc 1 (n + 1), vWeight (D (h ω)) α ζ η 1 1 (j : ℤ) x) ^ p)
              ∂(canonGMC γ (addConst (h ω) (-sphereAvg (h ω) 1 0))) ≠ ∞) :
    Prop72Statement d γ ξ D := by
  intro p hp
  obtain ⟨α, ζ, η, hP, q, hq, hH⟩ := H p hp
  refine ⟨α, ζ, η, hP, q, hq, fun q₀ hq₀ hq₀q Ω _ P _ h hh => ?_⟩
  filter_upwards [hH q₀ hq₀ hq₀q P _ (isWholeSpaceLGF_normalize hh), ae_addConst_normalize hd hh]
    with ω h1 h2
  rwa [h2] at h1

end ConformalDimension
