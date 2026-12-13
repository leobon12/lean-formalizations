import CriticalCase.MK.Cube.Final
import CriticalCase.Chaos.Defs

/-! # FIN: the final chain (FIN0) — the frozen anchor's statement from five named inputs

Packet FIN of `planning/PACKETS-MK.md` (§4.3 step 1). Source: MK §14, l. 2181–2258 (Theorem 1.1 at γ = √(2d)).

* `formW_reduction_crit` (**`thm1.1#form-W-reduction`**, deterministic on one sample): on the (14.1) event of `X`, for
  every continuous `f` and every bounded `A` with `µ_{h̄+f}(∂A) = 0`, closed- and open-ball content of `D_{h̄+f}` with
  respect to `e^{γ(F+f)} M`: (14.2) (`MinkowskiContent.Endgame.det14`) applied to the continuous perturbation `F + f`
  of `X`, since `h̄ + f = X + (F + f)` (`MinkowskiContent.Field.hbar_eq_addFun`) and `ξ · (γ/ξ) = γ`.
* `theorem11_crit_cStar_of_inputs` (**`thm1.1#constant-law-invariance`**): the anchor's conclusion with the explicit
  constant `c = cStarCrit ξ γ D 2` (MK-A decision A22): `c` is a closed term in `(d, ξ, γ, D)` alone, chosen before the
  white-noise space, the sample, `f` and `A`; `0 < c` (`cStarCrit_pos_crit`, from POS0 and CUBE0's sandwich on the
  standard white noise).
* `theorem11_crit_of_inputs` (**FIN headline**, nodes `thm1.1` (modulo the inputs) and its steps): the frozen anchor's
  statement, verbatim, from the five inputs `hM` (CH-EX + CH-L101 + BAR), `hOcc` (CO0), `hToll` (P92C), `hShr` (KTH-2),
  `hFrac` (TT-2). The inputs are discharged in `CriticalCase/MK/Assembly/Theorem11Crit.lean`.

The proof is SigsB's FIN0 (`planning/drafts/PLAN-MK/SigsB.lean`), factored through the node lemmas of
`CriticalCase/MK/Cube/Final.lean` ((13.9) with `c_* > 0`, (14.1)) and `formW_reduction_crit`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

open HigherDimLFPP (Rd WN IsWhiteNoise)

namespace CriticalCase.MK.Crit

open MinkowskiContent HigherDimLQGMetric
open MinkowskiContent.Endgame (cube tripleCube HasContent HasOpenContent IsDyadicUnion dyPlane)
open MinkowskiContent.Boundary (descIdx descCorner)
open MinkowskiContent.Profile (PBall ProfChar prof profLaw cPhi refPairLaw)
open MinkowskiContent.Cube (IsLocalMarks BTollStatement markLaw phiRho profR rhoSeq IsRadDensity)
open MinkowskiContent.Chaos (barrier)
open MinkowskiContent.Filtration (height alive occ)
open MinkowskiContent.Field (fieldX couplingF wnScale)
open MinkowskiContent.Coarse (chi)
open ConformalDimension.Chaos (bandField)

/-- **Form-W reduction** (node `thm1.1#form-W-reduction`; MK l. 2245–2249), deterministic on one sample `ω`: if `D_X` is a
length metric with the Weyl property for every continuous perturbation, `µ` is locally finite with null dyadic
hyperplanes and `ε^Δ N_ε(A; D_X) → c µ(A)` for every finite dyadic union `A` ((14.1)), then for every continuous `f` and
every bounded `A` with `µ_{h̄+f}(∂A) = 0`, `µ_{h̄+f} = e^{γ(F+f)} µ`, the closed- and open-ball counts of `D_{h̄+f}`
satisfy `ε^Δ N_ε(A) → c µ_{h̄+f}(A)`: (14.2) (`Endgame.det14`) for the continuous perturbation `F + f` of `X`. -/
theorem formW_reduction_crit {d : ℕ} [NeZero d] {ξ γ c : ℝ} (hξ : 0 < ξ) (hγ : 0 < γ)
    {D : DistRd d → ContMetric d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} {ω : Ω}
    {μ : Measure (Rd d)} [IsLocallyFiniteMeasure μ]
    (hL : (D (fieldX P W ω)).IsLength) (hplane : ∀ i j k, μ (dyPlane i j k) = 0)
    (hdy : ∀ A : Set (Rd d), IsDyadicUnion A → HasContent (D (fieldX P W ω)) (γ / ξ) c μ A)
    (hWe : ∀ (f : C(Rd d, ℝ)) (z w : Rd d),
      weylScale ξ f (D (fieldX P W ω)) z w = ENNReal.ofReal ((D (addFun (fieldX P W ω) f)).1 (z, w)))
    (f : C(Rd d, ℝ)) {A : Set (Rd d)} (hA : Bornology.IsBounded A)
    (hfr : μ.withDensity (fun x => ENNReal.ofReal (Real.exp (γ * (Field.couplingF P W ω x + f x)))) (frontier A) = 0) :
    Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ (γ / ξ)) *
        (coverNum (D (addFun (ConformalDimension.Chaos.hbar P W ω) f)) ε A : ℝ≥0∞))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal c *
        μ.withDensity (fun x => ENNReal.ofReal (Real.exp (γ * (Field.couplingF P W ω x + f x)))) A)) ∧
    Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ (γ / ξ)) *
        (openCoverNum (D (addFun (ConformalDimension.Chaos.hbar P W ω) f)) ε A : ℝ≥0∞))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal c *
        μ.withDensity (fun x => ENNReal.ofReal (Real.exp (γ * (Field.couplingF P W ω x + f x)))) A)) := by
  have hfun : addFun (ConformalDimension.Chaos.hbar P W ω) f =
      addFun (fieldX P W ω) (couplingF P W ω + f) := by
    rw [Field.hbar_eq_addFun, addFun_addFun]
  have hμ : μ.withDensity (fun x => ENNReal.ofReal (Real.exp (γ * (couplingF P W ω x + f x)))) =
      μ.withDensity (fun x => ENNReal.ofReal (Real.exp (ξ * (γ / ξ) * (couplingF P W ω + f) x))) := by
    congr 1
    funext x
    rw [mul_div_cancel₀ γ hξ.ne']
    rfl
  rw [hμ] at hfr ⊢
  rw [hfun]
  exact Endgame.det14 (div_pos hγ hξ) hL hplane hdy (couplingF P W ω + f) (hWe _) hA hfr

/-- **The anchor's conclusion with the explicit constant `c = cStarCrit ξ γ D 2`** (node
`thm1.1#constant-law-invariance`; MK l. 2153–2165, l. 2249; decision A22), from the five inputs of the FIN headline. The
constant is a closed term in `(d, ξ, γ, D)`: it does not depend on the white-noise space `(Ω, P, W)`, the sample, `f` or
`A`, and it is positive. -/
theorem theorem11_crit_cStar_of_inputs
    (hM : ∀ (d : ℕ) [NeZero d] (γ : ℝ), 2 ≤ d → γ = Real.sqrt (2 * d) →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ), IsWhiteNoise P W →
      ∃ (M : Ω → Measure (Rd d)) (H : ℝ → (Rd d → ℝ) → Ω → ℝ), CritMeasureAt P W γ M H ∧
        ∀ a : ℝ, 0 < a → CriticalCase.Chaos.IsHarmLimCrit P W γ a (H a))
    (hOcc : ∀ (d : ℕ) [NeZero d] (γ : ℝ), 2 ≤ d → γ = Real.sqrt (2 * d) →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ), IsWhiteNoise P W →
      ∀ H : ℝ → (Rd d → ℝ) → Ω → ℝ, (∀ a : ℝ, 0 < a → CriticalCase.Chaos.IsHarmLimCrit P W γ a (H a)) →
        BOccAt P W γ (profR d) H)
    (hToll : ∀ (d : ℕ) [NeZero d] (γ ξ : ℝ), 2 ≤ d → γ = Real.sqrt (2 * d) → 0 < ξ →
      ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ γ D → BTollStatement d ξ γ D 2)
    (hShr : ∀ (d : ℕ) [NeZero d] (γ ξ : ℝ), 2 ≤ d → γ = Real.sqrt (2 * d) → 0 < ξ →
      ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ γ D →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ), IsWhiteNoise P W → ShrinkAt P W D)
    (hFrac : ∀ (d : ℕ) [NeZero d] (γ ξ : ℝ), 2 ≤ d → γ = Real.sqrt (2 * d) → 0 < ξ →
      ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ γ D →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ), IsWhiteNoise P W → FracHalfAt P W D) :
    ∀ (d : ℕ) [NeZero d] (γ ξ : ℝ), 2 ≤ d → γ = Real.sqrt (2 * d) → 0 < ξ →
    ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D →
    0 < cStarCrit ξ γ D 2 ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ), IsWhiteNoise P W →
      ∀ᵐ ω ∂P, ∃ M : Measure (Rd d), IsLocallyFiniteMeasure M ∧
        (∀ φ : Rd d → ℝ, Continuous φ → HasCompactSupport φ →
          Tendsto (fun t : ℝ => ∫ x, φ x * ((γ * t - ConformalDimension.Chaos.bandField P W t x ω) *
              Real.exp (γ * ConformalDimension.Chaos.bandField P W t x ω - d * t)))
            atTop (𝓝 (∫ x, φ x ∂M))) ∧
        ∀ f : C(Rd d, ℝ), ∀ A : Set (Rd d), Bornology.IsBounded A → MeasurableSet A →
          M.withDensity (fun x => ENNReal.ofReal (Real.exp (γ * (Field.couplingF P W ω x + f x)))) (frontier A) = 0 →
          Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ (γ / ξ)) *
              (coverNum (D (addFun (ConformalDimension.Chaos.hbar P W ω) f)) ε A : ℝ≥0∞))
            (𝓝[>] 0) (𝓝 (ENNReal.ofReal (cStarCrit ξ γ D 2) *
              M.withDensity (fun x => ENNReal.ofReal (Real.exp (γ * (Field.couplingF P W ω x + f x)))) A)) ∧
          Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ (γ / ξ)) *
              (openCoverNum (D (addFun (ConformalDimension.Chaos.hbar P W ω) f)) ε A : ℝ≥0∞))
            (𝓝[>] 0) (𝓝 (ENNReal.ofReal (cStarCrit ξ γ D 2) *
              M.withDensity (fun x => ENNReal.ofReal (Real.exp (γ * (Field.couplingF P W ω x + f x)))) A)) := by
  intro d _ γ ξ hd hγ hξ D hD
  obtain ⟨hγ0, hγ2, hQ⟩ := crit_params (by omega : 1 ≤ d) hγ
  rw [hQ] at hD
  have hW0 := ConformalDimension.Field.isWhiteNoise_stdWN (d := d)
  obtain ⟨M₀, H₀, hM₀, hH₀⟩ := hM d γ hd hγ LQGDimension.ExistAsm.stdP (ConformalDimension.Field.stdWN d) hW0
  have hc : 0 < cStarCrit ξ γ D 2 := cStarCrit_pos_crit hd hξ hγ0 hγ2 hD le_rfl hM₀.toCubeChaosFacts
    (hOcc d γ hd hγ _ _ hW0 H₀ hH₀) (hToll d γ ξ hd hγ hξ D hD) (hShr d γ ξ hd hγ hξ D hD _ _ hW0)
    (hFrac d γ ξ hd hγ hξ D hD _ _ hW0)
  refine ⟨hc, ?_⟩
  intro Ω _ P W hW
  have := hW.isProbabilityMeasure
  obtain ⟨M, H, hMf, hH⟩ := hM d γ hd hγ P W hW
  obtain ⟨-, h141⟩ := ae_eq14_1_crit_of_pos hd hξ hγ0 hγ2 hD le_rfl hW hMf.toCubeChaosFacts
    (hOcc d γ hd hγ P W hW H hH) (hToll d γ ξ hd hγ hξ D hD) (hShr d γ ξ hd hγ hξ D hD P W hW) hc
  filter_upwards [h141, hMf.vague, Field.ae_isLength_fieldX hD hW,
    hD.weyl P (fieldX P W) (Field.isLGFPlusCont_fieldX hW)] with ω h1 hv hL hWe
  obtain ⟨hloc, hpl, hdy⟩ := h1
  refine ⟨M ω, hloc, hv, fun f A hA _ hfr => ?_⟩
  exact formW_reduction_crit hξ hγ0 hL hpl (fun A hA => (hdy A hA).1) hWe f hA hfr

/-- FIN headline (FIN0 of MK-A, re-proved here with the characterized limit `H`, A20): the frozen anchor's type (draft `CriticalCase/Frozen/MK/Theorem11Crit.lean`, 12-12 21:13) from the
five named inputs. -/
theorem theorem11_crit_of_inputs
    (hM : ∀ (d : ℕ) [NeZero d] (γ : ℝ), 2 ≤ d → γ = Real.sqrt (2 * d) →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ), IsWhiteNoise P W →
      ∃ (M : Ω → Measure (Rd d)) (H : ℝ → (Rd d → ℝ) → Ω → ℝ), CritMeasureAt P W γ M H ∧
        ∀ a : ℝ, 0 < a → CriticalCase.Chaos.IsHarmLimCrit P W γ a (H a))
    (hOcc : ∀ (d : ℕ) [NeZero d] (γ : ℝ), 2 ≤ d → γ = Real.sqrt (2 * d) →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ), IsWhiteNoise P W →
      ∀ H : ℝ → (Rd d → ℝ) → Ω → ℝ, (∀ a : ℝ, 0 < a → CriticalCase.Chaos.IsHarmLimCrit P W γ a (H a)) →
        BOccAt P W γ (profR d) H)
    (hToll : ∀ (d : ℕ) [NeZero d] (γ ξ : ℝ), 2 ≤ d → γ = Real.sqrt (2 * d) → 0 < ξ →
      ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ γ D → BTollStatement d ξ γ D 2)
    (hShr : ∀ (d : ℕ) [NeZero d] (γ ξ : ℝ), 2 ≤ d → γ = Real.sqrt (2 * d) → 0 < ξ →
      ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ γ D →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ), IsWhiteNoise P W → ShrinkAt P W D)
    (hFrac : ∀ (d : ℕ) [NeZero d] (γ ξ : ℝ), 2 ≤ d → γ = Real.sqrt (2 * d) → 0 < ξ →
      ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ γ D →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ), IsWhiteNoise P W → FracHalfAt P W D) :
    ∀ (d : ℕ) [NeZero d] (γ ξ : ℝ), 2 ≤ d → γ = Real.sqrt (2 * d) → 0 < ξ →
    ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ ((d : ℝ) / γ + γ / 2) D →
    ∃ c : ℝ, 0 < c ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : WN d → Ω → ℝ), IsWhiteNoise P W →
      ∀ᵐ ω ∂P, ∃ M : Measure (Rd d), IsLocallyFiniteMeasure M ∧
        (∀ φ : Rd d → ℝ, Continuous φ → HasCompactSupport φ →
          Tendsto (fun t : ℝ => ∫ x, φ x * ((γ * t - ConformalDimension.Chaos.bandField P W t x ω) *
              Real.exp (γ * ConformalDimension.Chaos.bandField P W t x ω - d * t)))
            atTop (𝓝 (∫ x, φ x ∂M))) ∧
        ∀ f : C(Rd d, ℝ), ∀ A : Set (Rd d), Bornology.IsBounded A → MeasurableSet A →
          M.withDensity (fun x => ENNReal.ofReal (Real.exp (γ * (Field.couplingF P W ω x + f x)))) (frontier A) = 0 →
          Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ (γ / ξ)) *
              (coverNum (D (addFun (ConformalDimension.Chaos.hbar P W ω) f)) ε A : ℝ≥0∞))
            (𝓝[>] 0) (𝓝 (ENNReal.ofReal c *
              M.withDensity (fun x => ENNReal.ofReal (Real.exp (γ * (Field.couplingF P W ω x + f x)))) A)) ∧
          Tendsto (fun ε : ℝ => ENNReal.ofReal (ε ^ (γ / ξ)) *
              (openCoverNum (D (addFun (ConformalDimension.Chaos.hbar P W ω) f)) ε A : ℝ≥0∞))
            (𝓝[>] 0) (𝓝 (ENNReal.ofReal c *
              M.withDensity (fun x => ENNReal.ofReal (Real.exp (γ * (Field.couplingF P W ω x + f x)))) A)) := by
  intro d _ γ ξ hd hγ hξ D hD
  obtain ⟨hc, h⟩ := theorem11_crit_cStar_of_inputs hM hOcc hToll hShr hFrac d γ ξ hd hγ hξ D hD
  exact ⟨cStarCrit ξ γ D 2, hc, h⟩

end CriticalCase.MK.Crit
