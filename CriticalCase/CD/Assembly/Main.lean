import ConformalDimension.Main.Theorem12Assembly
import ConformalDimension.Main.Prop51Input
import ConformalDimension.Chaos.NormCov
import ConformalDimension.Covariant.Consequences
import ConformalDimension.Radial.Functionals
import ConformalDimension.Field.Env
import ConformalDimension.Field.ProjP
import CriticalCase.CD.Assembly.Transfer
import CriticalCase.CD.Relax.Prop11
import CriticalCase.CD.Radial.CritLaw
import CriticalCase.Chaos.LimitPlug

/-!
# ASM: the frozen CD statement at `γ = √(2d)` from Proposition 5.1 (packet P-CD-ASM)

Plan `planning/PACKETS-CD.md`, card ASM (wave 13); graph `planning/graph/CD/DEPGRAPH.md` (GRAPH_VERSION 4), the ten
step nodes `cd.thm.1.2.crit#…` of the proof of Theorem 1.2 ([CD] l. 125–135, proof l. 1452–1487); blueprint
`blueprint/CD-A.md` §4–§5; BP-A probe `planning/drafts/BP-A/Probe.lean` (`conclusion_of_interface`,
`theorem12_crit_of_interfaces`).

**Early start** (plan rule D-6, ruling CR16). The plan headline `Assembly.theorem12_crit_of_prop51` (itself conditional
on `H51`, the critical Proposition 5.1 of R11; distinct name, closes no node) is delivered as
`Assembly.theorem12_crit_of_prop51_of`, whose only extra hypotheses are the plan headlines of the two start
predecessors that it consumes and that have not landed: P62 (`BallMass.prop62_crit`, binder `HP62`) and P72
(`Main.prop72_crit_of_prop51`, binder `HP72`), verbatim and universally closed, at `Ω : Type` (ruling CR17). The landed
predecessors are used directly: XFER (`Assembly.exists_coupling_wn`, `Assembly.lawTransfer_crit`,
`CriticalCase/CD/Assembly/Transfer.lean`), CR-A (`prop11_crit`, `CriticalCase/CD/Relax/Prop11.lean`) and CH-EX's
`Chaos.exists_critMeasure` (`CriticalCase/Chaos/LimitPlug.lean`). CH-CD and RC are not used by the proof.
Plug-in once P62 and P72 land:
`theorem12_crit_of_prop51 H51 := theorem12_crit_of_prop51_of @BallMass.prop62_crit @Main.prop72_crit_of_prop51 H51`
(adapter `fun … => …` if the landed binder order differs).

**Interface definitions.** `brownianPart`, `radCorr`, `critCutW`, `envMetricCrit` and `Prop51InputCrit` are owned by
R12a (`CriticalCase/CD/Radial/Interfaces.lean`, not landed). This file carries verbatim copies of their plan texts
(`planning/drafts/PLAN-CD/ProbeR.lean` l. 122–155) in the namespace `CriticalCase.CD.Assembly.Local`; when R12a lands,
delete that block and the `open CriticalCase.CD.Assembly.Local` line and import `CriticalCase.CD.Radial.Interfaces`
instead (the texts are identical, so every statement below is unchanged). Only `Prop51InputCrit` occurs in statements,
and only inside `H51`, which the proof passes on to `HP72` untouched.

**Route** (CD-A §4.1, §4.4; CD-C §7). On every white-noise space `(Ω₁, P₁, W)`: the critical family `M`
(`exists_critMeasure`), (SH) for `D ∘ hbar` (CR-A), the ball-mass form at every `q₀ > √(2d)/ξ` (`HP62`) and the
product decay (`HP72` with `H51`) give the conclusion for `D ∘ hbar` through CDL's Theorem A
(`Graph.theorem12_conclusion_of_theoremA`); the realization (3.1) `Field.field31` differs from `hbar` by an additive
constant, so `D_{field31} = K · D_{hbar}` (XFER's `ae_field31_eq_mul_of_coupling`) and the conclusion moves to (3.1);
XFER's law-transfer theorem then gives the frozen conclusion for every whole-space LGF on every probability space.

**Node theorems** (one per node of the card, named after the node: `cd.thm.1.2.crit#cover-sum` ↦
`cd_thm_1_2_crit_cover_sum`; conditional ones carry the suffix `_of` and close nothing until the plug-in).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Metric ProbabilityTheory
open scoped ENNReal NNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)

/-! ### Local copies of the R12a interface definitions (delete when `CriticalCase.CD.Radial.Interfaces` lands) -/

namespace CriticalCase.CD.Assembly.Local

open ConformalDimension ConformalDimension.Radial ConformalDimension.Graph HigherDimLQGMetric
open CriticalCase.CD.Radial (critLaw)

variable {d : ℕ}

open Classical in
/-- Verbatim copy of the plan text (`ProbeR.lean`, owner R12a). R12.1: `β(ω) = (w − 2u⁻, g, ϑ)` (junk branch off
continuity). -/
def brownianPart (ξ : ℝ) (ω : envSpace d) : envSpace d :=
  if h : Continuous (fun t => ω.1 t - 2 * min (uClock ξ 0 ω t) 0) then (⟨_, h⟩, ω.2) else ω

variable [NeZero d]

/-- Verbatim copy of the plan text (`ProbeR.lean`, owner R12a). R12.2: the radial correction `P(2u⁻)`. -/
def radCorr (ξ : ℝ) (ω : envSpace d) (x : Rd d) : ℝ := Field.projP (fun t => 2 * min (uClock ξ 0 ω t) 0) x

open Classical in
/-- Verbatim copy of the plan text (`ProbeR.lean`, owner R12a). R12.2: the critical cut-off weight (junk branch off
continuity). -/
def critCutW (γ ξ : ℝ) (n : ℕ) (ω : envSpace d) : C(Rd d, ℝ) :=
  let F : Rd d → ℝ := fun z =>
    (if z = 0 then γ * Real.log (n + 1) else min (-γ * Real.log ‖z‖ + radCorr ξ ω z) (γ * Real.log (n + 1))) -
      ξ⁻¹ * Real.log (jInt ξ ω 0)
  if h : Continuous F then ⟨F, h⟩ else 0

/-- Verbatim copy of the plan text (`ProbeR.lean`, owner R12a). R12.2: the critical environment metric (monotone
limit of the cut-offs). -/
def envMetricCrit (D : DistRd d → ContMetric d) (γ ξ : ℝ) (ω : envSpace d) (f : C(Rd d, ℝ)) : ContMetric d :=
  limMetric fun n => D (addFun (Field.envField 0 (brownianPart ξ ω)) (critCutW γ ξ n ω + f))

/-- Verbatim copy of the plan text (`ProbeR.lean`, owner R12a). The critical Proposition 5.1 input (twin of
`ConformalDimension.Prop51Input` with `critLaw`, `envMetricCrit`). -/
def Prop51InputCrit (d : ℕ) [NeZero d] (ξ : ℝ) (D : DistRd d → ContMetric d) (p : ℝ) : Prop :=
  (∀ f : C(Rd d, ℝ), (∀ z, |f z| ≤ 1) →
    ∀ᵐ e ∂(critLaw d ξ (Field.residualLaw d)), ProperSpace (envMetricCrit D (Real.sqrt (2 * d)) ξ e f).Space) ∧
  ∃ ζ : ℝ, 0 < ζ ∧ ζ < 1 ∧ ∀ α₀ : ℝ, 0 < α₀ → ∃ α : ℝ, 0 < α ∧ α ≤ α₀ ∧ ∃ η : ℝ, 0 < η ∧ η < α ∧
    ∃ q : ℝ, Real.sqrt (2 * d) / ξ < q ∧ ∃ C : ℝ, ∃ b : ℝ, 1 < b ∧
      ∀ n : ℕ, 1 ≤ n → ∀ R₀ : ℝ, 0 < R₀ → ∀ f : C(Rd d, ℝ), (∀ z, |f z| ≤ 1) →
        ∫⁻ e, ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 n,
            vWeight (envMetricCrit D (Real.sqrt (2 * d)) ξ e f) α ζ η R₀ b (j : ℤ) 0) ^ p)
          ∂(critLaw d ξ (Field.residualLaw d)) ≤ ENNReal.ofReal (C * α ^ (q * n))

end CriticalCase.CD.Assembly.Local

/-! ### The assembly -/

namespace CriticalCase.CD

open ConformalDimension HigherDimLQGMetric CriticalCase.CD.Radial
open CriticalCase.CD.Assembly.Local
open ConformalDimension.Graph (ParamsA BallMassLower ProductDecay ae_ballMassLower
  theorem12_conclusion_of_theoremA)

namespace Assembly

variable {d : ℕ}

/-- **ASM-W core** (CD-A §4.1; BP-A probe, proved there): generic in the random field `g`, the random measure `M` and
the threshold `s` (at criticality `s = √(2d)/ξ`): (SH), the Proposition 6.2 form and the Proposition 7.2 form for ONE
family `M` give the conclusion of the frozen anchor for `D ∘ g`. Only CDL's Theorem A (class (a)) is used. -/
theorem conclusion_of_interface {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (D : DistRd d → ContMetric d) (g : Ω → DistRd d) (M : Ω → Measure (Rd d)) (s : ℝ)
    (hSH : ∀ᵐ ω ∂P, (D (g ω)).IsLength ∧ ProperSpace (D (g ω)).Space)
    (H62 : ∀ q₀ : ℝ, s < q₀ → ∀ K : Set (Rd d), IsCompact K → ∀ᵐ ω ∂P, ∃ c > 0, ∃ r₀ > 0, ∀ x ∈ K,
      ∀ r : ℝ, 0 < r → r < r₀ → ENNReal.ofReal (c * r ^ q₀) ≤ M ω {y | (D (g ω)).1 (x, y) < r})
    (H72 : ∀ p : ℝ, (d : ℝ) < p → ∃ α ζ η : ℝ, ParamsA α ζ η ∧ ∃ q : ℝ, s < q ∧
      ∀ q₀ : ℝ, s < q₀ → q₀ < q → ∀ᵐ ω ∂P, ProductDecay (D (g ω)) (M ω) α ζ η q₀ p) :
    (∀ᵐ ω ∂P, confDim (D (g ω)).Space = d) ∧
      ∀ p : ℝ, (d : ℝ) < p → ∀ᵐ ω ∂P, ∃ δ : MetricOn (D (g ω)).Space,
        IsQuasisymmetric δ.pt ∧ μH[p] (univ : Set δ.Space) = 0 := by
  refine theorem12_conclusion_of_theoremA P (fun ω => D (g ω)) hSH fun p hp => ?_
  obtain ⟨α, ζ, η, hP, q, hq, h72⟩ := H72 p hp
  have hq₀ : s < (s + q) / 2 := by linarith
  have hq₀q : (s + q) / 2 < q := by linarith
  filter_upwards [ae_ballMassLower P (fun ω => D (g ω)) M (H62 _ hq₀), h72 _ hq₀ hq₀q] with ω h1 h2
  exact ⟨M ω, α, ζ, η, _, hP, h1, h2⟩

/-- The conclusion (A) ∧ (B) of the frozen anchor moves along a positive random multiple of the metric
(`D' = K · D`, `K > 0`), with the same exceptional events. -/
theorem conclusion_of_ae_eq_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M M' : Ω → ContMetric d}
    (hK : ∀ᵐ ω ∂P, ∃ K : ℝ, 0 < K ∧ ∀ x y : Rd d, (M' ω).1 (x, y) = K * (M ω).1 (x, y))
    (H : (∀ᵐ ω ∂P, confDim (M ω).Space = d) ∧
      ∀ p : ℝ, (d : ℝ) < p → ∀ᵐ ω ∂P, ∃ δ : MetricOn (M ω).Space,
        IsQuasisymmetric δ.pt ∧ μH[p] (univ : Set δ.Space) = 0) :
    (∀ᵐ ω ∂P, confDim (M' ω).Space = d) ∧
      ∀ p : ℝ, (d : ℝ) < p → ∀ᵐ ω ∂P, ∃ δ : MetricOn (M' ω).Space,
        IsQuasisymmetric δ.pt ∧ μH[p] (univ : Set δ.Space) = 0 := by
  refine ⟨?_, fun p hp => ?_⟩
  · filter_upwards [H.1, hK] with ω h1 h2
    obtain ⟨K, hK0, hKe⟩ := h2
    rw [confDim_eq_of_eq_mul hK0 hKe]
    exact h1
  · filter_upwards [H.2 p hp, hK] with ω h1 h2
    obtain ⟨K, hK0, hKe⟩ := h2
    exact exists_metricOn_of_eq_mul hK0 hKe h1

end Assembly

/-- **ASM headline, early-start form** (plan card ASM; statement of `Assembly.theorem12_crit_of_prop51`, verbatim from
`planning/drafts/PLAN-CD/ProbeR.lean`, preceded by the plan headlines of P62 and P72 as `Prop` binders, universally
closed at `Ω : Type` (ruling CR17)). [CD] Theorem 1.2 (l. 125–135) at `γ = Q = √(2d)`, proof l. 1452–1487, from the
critical Proposition 5.1 (`H51`). Conditional helper: distinct name, closes no node. -/
theorem Assembly.theorem12_crit_of_prop51_of
    (HP62 : ∀ {d : ℕ} [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
      [IsProbabilityMeasure P], 2 ≤ d → ∀ {ξ : ℝ}, 0 < ξ →
      ∀ {D : DistRd d → ContMetric d}, IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D →
      IsWhiteNoise P W → ∀ {M : Ω → Measure (Rd d)}, Measurable M →
      (∀ᵐ ω ∂P, CriticalCase.Chaos.IsCritLimit d (Real.sqrt (2 * d)) (CriticalCase.Chaos.bandPathFun P W ω) (M ω)) →
      ∀ {q₀ : ℝ}, Real.sqrt (2 * d) / ξ < q₀ →
      ∀ K : Set (Rd d), IsCompact K → ∀ᵐ ω ∂P, ∃ c > 0, ∃ r₀ > 0, ∀ x ∈ K, ∀ r : ℝ, 0 < r → r < r₀ →
        ENNReal.ofReal (c * r ^ q₀) ≤ M ω {y | (D (ConformalDimension.Chaos.hbar P W ω)).1 (x, y) < r})
    (HP72 : ∀ {d : ℕ} [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
      [IsProbabilityMeasure P], 2 ≤ d → ∀ {ξ : ℝ}, 0 < ξ →
      ∀ {D : DistRd d → ContMetric d}, IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D →
      (∀ p : ℝ, (d : ℝ) < p → Prop51InputCrit d ξ D p) →
      IsWhiteNoise P W → ∀ {M : Ω → Measure (Rd d)}, Measurable M →
      (∀ᵐ ω ∂P, CriticalCase.Chaos.IsCritLimit d (Real.sqrt (2 * d)) (CriticalCase.Chaos.bandPathFun P W ω) (M ω)) →
      ∀ p : ℝ, (d : ℝ) < p → ∃ α ζ η : ℝ, ParamsA α ζ η ∧ ∃ q : ℝ, Real.sqrt (2 * d) / ξ < q ∧
        ∀ q₀ : ℝ, Real.sqrt (2 * d) / ξ < q₀ → q₀ < q →
          ∀ᵐ ω ∂P, ProductDecay (D (ConformalDimension.Chaos.hbar P W ω)) (M ω) α ζ η q₀ p)
    (H51 : ∀ (d : ℕ) [NeZero d] (ξ : ℝ), 2 ≤ d → 0 < ξ → ∀ D : DistRd d → ContMetric d,
      IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D → ∀ p : ℝ, (d : ℝ) < p → Prop51InputCrit d ξ D p) :
    ∀ (d : ℕ) (ξ : ℝ), 2 ≤ d → 0 < ξ → ∀ D : DistRd d → ContMetric d,
      IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
        IsWholeSpaceLGF h P →
        (∀ᵐ ω ∂P, confDim (D (h ω)).Space = d) ∧
          ∀ p : ℝ, (d : ℝ) < p → ∀ᵐ ω ∂P, ∃ δ : MetricOn (D (h ω)).Space,
            IsQuasisymmetric δ.pt ∧ μH[p] (univ : Set δ.Space) = 0 := by
  intro d ξ hd hξ D hD Ω _ P _ h hh
  have : NeZero d := ⟨by omega⟩
  -- the conclusion for `D ∘ hbar` on every white-noise space
  have Hwn : ∀ {Ω₁ : Type} [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁]
      (W : WN d → Ω₁ → ℝ), IsWhiteNoise P₁ W →
      (∀ᵐ ω ∂P₁, confDim (D (ConformalDimension.Chaos.hbar P₁ W ω)).Space = d) ∧
        ∀ p : ℝ, (d : ℝ) < p → ∀ᵐ ω ∂P₁, ∃ δ : MetricOn (D (ConformalDimension.Chaos.hbar P₁ W ω)).Space,
          IsQuasisymmetric δ.pt ∧ μH[p] (univ : Set δ.Space) = 0 := by
    intro Ω₁ _ P₁ _ W hW
    obtain ⟨M, hMm, -, hM⟩ := CriticalCase.Chaos.exists_critMeasure d (Real.sqrt (2 * d)) hd
      (sqrt_two_mul_pos hd) (Real.sq_sqrt (by positivity)) P₁ W hW
    have hM' : ∀ᵐ ω ∂P₁, CriticalCase.Chaos.IsCritLimit d (Real.sqrt (2 * d))
        (CriticalCase.Chaos.bandPathFun P₁ W ω) (M ω) := hM.mono fun _ hω => hω.1
    have hSH := (prop11_crit hd hξ hD).2.1 P₁ _ (ConformalDimension.Chaos.isNormalizedLGF_hbar hd hW).1
    exact Assembly.conclusion_of_interface P₁ D (ConformalDimension.Chaos.hbar P₁ W) M _ hSH
      (fun q₀ hq₀ => HP62 hd hξ hD hW hMm hM' hq₀) (HP72 hd hξ hD (H51 d ξ hd hξ D hD) hW hMm hM')
  -- move to the realization (3.1), then transfer the law (XFER)
  have H31 : ∀ {Ω₁ : Type} [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁]
      (W : WN d → Ω₁ → ℝ), IsWhiteNoise P₁ W →
      (∀ᵐ ω ∂P₁, confDim (D (ConformalDimension.Field.field31 P₁ W ω)).Space = d) ∧
        ∀ p : ℝ, (d : ℝ) < p → ∀ᵐ ω ∂P₁, ∃ δ : MetricOn (D (ConformalDimension.Field.field31 P₁ W ω)).Space,
          IsQuasisymmetric δ.pt ∧ μH[p] (univ : Set δ.Space) = 0 := by
    intro Ω₁ _ P₁ _ W hW
    exact Assembly.conclusion_of_ae_eq_mul (Assembly.ae_field31_eq_mul_of_coupling hd hD hW) (Hwn P₁ W hW)
  refine Assembly.lawTransfer_crit hd hD ?_ ?_ P h hh
  · intro Ω₁ _ P₁ _ W hW
    exact (H31 P₁ W hW).1
  · intro p hp Ω₁ _ P₁ _ W hW
    exact (H31 P₁ W hW).2 p hp


/-! ### The node theorems of the card (graph nodes `cd.thm.1.2.crit#…`, contracts `…@crit-1`)

Realization: the step nodes of the upper bound are stated, as Propositions 6.2 and 7.2 are in the plan (P62, P72), for
the normalized white-noise field `hbar P W` (the realization (3.1) up to the additive constant `−h₁(0)`, which only
multiplies the metric by `e^{−ξ h₁(0)}`; see XFER's `ae_field31_eq_mul_of_coupling`) and the critical family `M` with
`IsCritLimit` (CH-EX). The conditional ones (suffix `_of`) take the plan headlines of P62 and P72 as binders, in the form
of the two abbreviations below (the verbatim statements of the binders `HP62`, `HP72` of the headline). -/

namespace Assembly

open ConformalDimension.Graph ConformalDimension.Hull

variable {d : ℕ}

/-- The plan headline of P62 (`BallMass.prop62_crit`, `planning/drafts/PLAN-CD/ProbeA.lean` l. 188), universally
closed at `Ω : Type` (ruling CR17): verbatim the binder `HP62` of `theorem12_crit_of_prop51_of`. -/
abbrev Prop62CritStatement : Prop :=
  ∀ {d : ℕ} [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
    [IsProbabilityMeasure P], 2 ≤ d → ∀ {ξ : ℝ}, 0 < ξ →
    ∀ {D : DistRd d → ContMetric d}, IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D →
    IsWhiteNoise P W → ∀ {M : Ω → Measure (Rd d)}, Measurable M →
    (∀ᵐ ω ∂P, CriticalCase.Chaos.IsCritLimit d (Real.sqrt (2 * d)) (CriticalCase.Chaos.bandPathFun P W ω) (M ω)) →
    ∀ {q₀ : ℝ}, Real.sqrt (2 * d) / ξ < q₀ →
    ∀ K : Set (Rd d), IsCompact K → ∀ᵐ ω ∂P, ∃ c > 0, ∃ r₀ > 0, ∀ x ∈ K, ∀ r : ℝ, 0 < r → r < r₀ →
      ENNReal.ofReal (c * r ^ q₀) ≤ M ω {y | (D (ConformalDimension.Chaos.hbar P W ω)).1 (x, y) < r}

/-- The plan headline of P72 (`Main.prop72_crit_of_prop51`, `planning/drafts/PLAN-CD/ProbeR.lean` l. 436), universally
closed at `Ω : Type` (ruling CR17): verbatim the binder `HP72` of `theorem12_crit_of_prop51_of`. -/
abbrev Prop72CritStatement : Prop :=
  ∀ {d : ℕ} [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}
    [IsProbabilityMeasure P], 2 ≤ d → ∀ {ξ : ℝ}, 0 < ξ →
    ∀ {D : DistRd d → ContMetric d}, IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D →
    (∀ p : ℝ, (d : ℝ) < p → Prop51InputCrit d ξ D p) →
    IsWhiteNoise P W → ∀ {M : Ω → Measure (Rd d)}, Measurable M →
    (∀ᵐ ω ∂P, CriticalCase.Chaos.IsCritLimit d (Real.sqrt (2 * d)) (CriticalCase.Chaos.bandPathFun P W ω) (M ω)) →
    ∀ p : ℝ, (d : ℝ) < p → ∃ α ζ η : ℝ, ParamsA α ζ η ∧ ∃ q : ℝ, Real.sqrt (2 * d) / ξ < q ∧
      ∀ q₀ : ℝ, Real.sqrt (2 * d) / ξ < q₀ → q₀ < q →
        ∀ᵐ ω ∂P, ProductDecay (D (ConformalDimension.Chaos.hbar P W ω)) (M ω) α ζ η q₀ p

/-- **Deterministic core of the cover-sum step** ([CD] l. 1453–1466; CDL `Graph.hausdorffMeasure_closedBallD_eq_zero`,
whose internal steps are re-run here with the product over `[m, n]` of (8.9)): for `K = B̄^D_R(o)`, `V = B̄^D_{R+1}(o)`,
`V' = B̄^D_{R+2}(o)` and a lower ball-mass bound at `q₀`, for all large `n` the `p`-th powers of the weights of any finite
set of level-`n` net points in `V` sum to at most `C α^{−q₀ n} ∫_{V'} (∏_{j=m}^n v_j)^p dµ`. -/
theorem coverSum_le {D : ContMetric d} {α ζ η : ℝ} (hL : D.IsLength) [ProperSpace D.Space] (hP : ParamsA α ζ η)
    {p q₀ : ℝ} (hp : 0 ≤ p) {μ : Measure (Rd d)} (hH1 : BallMassLower D μ q₀) (N : NetSystem D α ζ η 1)
    (o : Rd d) (R : ℝ) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop, ∀ S : Finset (Rd d), (∀ x ∈ S, x ∈ N.A n ∧ D.1 (o, x) ≤ R + 1) →
      ∀ m : ℕ, 1 ≤ m →
        ENNReal.ofReal c * ∑ x ∈ S, ENNReal.ofReal (N.piNat n x ^ p) ≤
          ENNReal.ofReal (α ^ (-(q₀ * n))) * ∫⁻ z in {y | D.1 (o, y) ≤ R + 2},
            ENNReal.ofReal ((∏ j ∈ Finset.Icc m n, vWeight D α ζ η 1 1 (j : ℤ) z) ^ p) ∂μ := by
  obtain ⟨c, hc, r₀, hr₀, hball⟩ := hH1 _ (isCompact_closedBallD D o (R + 1))
  refine ⟨c / 3 ^ q₀, div_pos hc (Real.rpow_pos_of_pos (by norm_num) _), ?_⟩
  have hsmall : ∀ᶠ n : ℕ in atTop, rScale α 1 n < 3 * r₀ :=
    (hP.tendsto_rScale (R₀ := 1)).eventually (gt_mem_nhds (by positivity))
  filter_upwards [hsmall] with n hn S hS m hm
  have hrn : 0 < rScale α 1 n := hP.r_pos one_pos n
  set B : Rd d → Set (Rd d) := fun x => {z | D.1 (x, z) < rScale α 1 n / 3} with hB
  have hBm : ∀ x, MeasurableSet (B x) := fun x =>
    (isOpen_lt (continuous_metric_left D x) continuous_const).measurableSet
  have hone : ∀ x ∈ S, ENNReal.ofReal (c * (rScale α 1 n / 3) ^ q₀) * ENNReal.ofReal (N.piNat n x ^ p) ≤
      ∫⁻ z in B x, ENNReal.ofReal ((∏ j ∈ Finset.Icc m n, vWeight D α ζ η 1 1 (j : ℤ) z) ^ p) ∂μ := by
    intro x hx
    have hxA := hS x hx
    have hmass := hball x (show D.1 (o, x) ≤ R + 1 from hxA.2) (rScale α 1 n / 3) (by positivity) (by linarith)
    have e : (⟨n, x, hxA.1⟩ : Vtx N).pi = N.piNat n x := Vtx.pi_eq_piNat rfl
    have h0 : 0 < N.piNat n x := e ▸ Vtx.pi_pos hP _
    calc ENNReal.ofReal (c * (rScale α 1 n / 3) ^ q₀) * ENNReal.ofReal (N.piNat n x ^ p)
        ≤ μ (B x) * ENNReal.ofReal (N.piNat n x ^ p) := mul_le_mul_left hmass _
      _ = ∫⁻ _ in B x, ENNReal.ofReal (N.piNat n x ^ p) ∂μ := by rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ z in B x, ENNReal.ofReal ((∏ j ∈ Finset.Icc m n, vWeight D α ζ η 1 1 (j : ℤ) z) ^ p) ∂μ := by
        refine setLIntegral_mono' (hBm x) fun z hz => ENNReal.ofReal_le_ofReal ?_
        have hz' : D.1 (x, z) ≤ rScale α 1 n / 3 := le_of_lt hz
        have h9 := Vtx.pi_le_prod_vWeight_Icc hL hP one_pos hm (v := (⟨n, x, hxA.1⟩ : Vtx N)) rfl hz'
        rw [e] at h9
        exact Real.rpow_le_rpow h0.le h9 hp
  have hdisj : Set.PairwiseDisjoint (↑S : Set (Rd d)) B := by
    intro x hx x' hx' hne
    refine Set.disjoint_left.2 fun z hz hz' => ?_
    have hsep := N.sep n x (hS x hx).1 x' (hS x' hx').1 hne
    have hz1 : D.1 (x, z) < rScale α 1 n / 3 := hz
    have hz2 : D.1 (x', z) < rScale α 1 n / 3 := hz'
    have t1 := D.apply_triangle x z x'
    rw [D.apply_comm z x'] at t1
    linarith
  have hsub : (⋃ x ∈ S, B x) ⊆ {y | D.1 (o, y) ≤ R + 2} := by
    intro z hz
    obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.1 hz
    have hz1 : D.1 (x, z) < rScale α 1 n / 3 := hzx
    have hox := (hS x hx).2
    have hr1 : rScale α 1 n ≤ 1 := hP.rScale_natCast_le zero_le_one n
    have t1 := D.apply_triangle o x z
    show D.1 (o, z) ≤ R + 2
    linarith
  have hsumB : ENNReal.ofReal (c * (rScale α 1 n / 3) ^ q₀) * ∑ x ∈ S, ENNReal.ofReal (N.piNat n x ^ p) ≤
      ∫⁻ z in {y | D.1 (o, y) ≤ R + 2},
        ENNReal.ofReal ((∏ j ∈ Finset.Icc m n, vWeight D α ζ η 1 1 (j : ℤ) z) ^ p) ∂μ := by
    rw [Finset.mul_sum]
    calc ∑ x ∈ S, ENNReal.ofReal (c * (rScale α 1 n / 3) ^ q₀) * ENNReal.ofReal (N.piNat n x ^ p)
        ≤ ∑ x ∈ S, ∫⁻ z in B x,
            ENNReal.ofReal ((∏ j ∈ Finset.Icc m n, vWeight D α ζ η 1 1 (j : ℤ) z) ^ p) ∂μ :=
          Finset.sum_le_sum hone
      _ = ∫⁻ z in ⋃ x ∈ S, B x,
            ENNReal.ofReal ((∏ j ∈ Finset.Icc m n, vWeight D α ζ η 1 1 (j : ℤ) z) ^ p) ∂μ :=
          (lintegral_biUnion_finset hdisj (fun x _ => hBm x) _).symm
      _ ≤ _ := lintegral_mono_set hsub
  have hid : ENNReal.ofReal (c / 3 ^ q₀) =
      ENNReal.ofReal (α ^ (-(q₀ * n))) * ENNReal.ofReal (c * (rScale α 1 n / 3) ^ q₀) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hP.alpha_pos.le _), rpow_neg_mul_rScale hP.alpha_pos]
  rw [hid, mul_assoc]
  exact mul_le_mul_right hsumB _

/-- **Geometry of the cover-sum step** ([CD] l. 1453–1455; deterministic): for `K = B̄^D_R(o)`, the net points `x` whose
`r_n`-balls meet `K` lie in `V = B̄^D_{R+1}(o)` (`r_n ≤ 1`); the `r_n/3`-balls of distinct level-`n` net points are
disjoint (`r_n`-separation); for centers in `V` they lie in `V' = B̄^D_{R+2}(o)`. -/
theorem coverSum_geometry {D : ContMetric d} {α ζ η : ℝ} (hP : ParamsA α ζ η) (N : NetSystem D α ζ η 1)
    (o : Rd d) (R : ℝ) :
    (∀ (n : ℕ) (x y : Rd d), D.1 (o, y) ≤ R → D.1 (x, y) < rScale α 1 n → D.1 (o, x) ≤ R + 1) ∧
    (∀ n : ℕ, Set.PairwiseDisjoint (N.A n) fun x => {z | D.1 (x, z) < rScale α 1 n / 3}) ∧
    (∀ (n : ℕ) (x : Rd d), D.1 (o, x) ≤ R + 1 →
      {z | D.1 (x, z) < rScale α 1 n / 3} ⊆ {y | D.1 (o, y) ≤ R + 2}) := by
  have hr1 : ∀ n : ℕ, rScale α 1 n ≤ 1 := fun n => hP.rScale_natCast_le zero_le_one n
  refine ⟨fun n x y hy hxy => ?_, fun n x hx x' hx' hne => ?_, fun n x hx z hz => ?_⟩
  · have t1 := D.apply_triangle o y x
    rw [D.apply_comm y x] at t1
    linarith [hr1 n]
  · refine Set.disjoint_left.2 fun z hz hz' => ?_
    have hsep := N.sep n x hx x' hx' hne
    have hrn : 0 < rScale α 1 n := hP.r_pos one_pos n
    have hz1 : D.1 (x, z) < rScale α 1 n / 3 := hz
    have hz2 : D.1 (x', z) < rScale α 1 n / 3 := hz'
    have t1 := D.apply_triangle x z x'
    rw [D.apply_comm z x'] at t1
    linarith
  · have hz1 : D.1 (x, z) < rScale α 1 n / 3 := hz
    have t1 := D.apply_triangle o x z
    show D.1 (o, z) ≤ R + 2
    linarith [hr1 n]

/-- A compact set of `ℝ^d` lies in a closed `D`-ball around `0`, for every `D : ContMetric d`. -/
theorem exists_subset_closedBallD (D : ContMetric d) {K : Set (Rd d)} (hK : IsCompact K) :
    ∃ R : ℝ, ∀ y ∈ K, D.1 (0, y) ≤ R := by
  obtain ⟨R, hR⟩ := (hK.image (continuous_metric_left D 0)).isBounded.bddAbove
  exact ⟨R, fun y hy => hR ⟨y, hy, rfl⟩⟩

/-- **Node `cd.thm.1.2.crit#parameter-choice`** (contract `cd.thm.1.2.crit#parameter-choice@crit-1`; [CD]
l. 1452–1455, IMPRECISE at l. 1452 (α small, see the graph NOTE)): for fixed `p > d`, the parameters `(α, ζ, η, q)` of
Proposition 7.2 (Proposition 5.1 with `L_f = 1`, through P72), compatible with §8 — `ParamsA α ζ η` is the §8 smallness
(`α^ζ ≤ 2⁻⁷`, `α^{1−ζ} < 2⁻⁶`, `0 < η < 32 α`), hence `β = 32α < 1/2` and `η < β` — and then `s < q₀ < q' < q` with
`s = √(2d)/ξ` (1.2): the decay form of (7.6) holds for every `q'' ∈ (s, q)` (in particular at `q'` and at `q₀`) and
Proposition 6.2 applies at `q₀`. Realization: `hbar P W` with the critical family `M`. Conditional on the plan
headlines of P62 and P72 and on `H51` (R11). -/
theorem cd_thm_1_2_crit_parameter_choice_of (HP62 : Prop62CritStatement) (HP72 : Prop72CritStatement)
    [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} [IsProbabilityMeasure P]
    (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D) (H51 : ∀ p : ℝ, (d : ℝ) < p → Prop51InputCrit d ξ D p)
    (hW : IsWhiteNoise P W) {M : Ω → Measure (Rd d)} (hMm : Measurable M)
    (hM : ∀ᵐ ω ∂P, CriticalCase.Chaos.IsCritLimit d (Real.sqrt (2 * d)) (CriticalCase.Chaos.bandPathFun P W ω) (M ω))
    {p : ℝ} (hp : (d : ℝ) < p) :
    ∃ α ζ η q q₀ q' : ℝ, ParamsA α ζ η ∧ 32 * α < 1 / 2 ∧ η < 32 * α ∧
      Real.sqrt (2 * d) / ξ < q₀ ∧ q₀ < q' ∧ q' < q ∧
      (∀ q'' : ℝ, Real.sqrt (2 * d) / ξ < q'' → q'' < q →
        ∀ᵐ ω ∂P, ProductDecay (D (ConformalDimension.Chaos.hbar P W ω)) (M ω) α ζ η q'' p) ∧
      ∀ K : Set (Rd d), IsCompact K → ∀ᵐ ω ∂P, ∃ c > 0, ∃ r₀ > 0, ∀ x ∈ K, ∀ r : ℝ, 0 < r → r < r₀ →
        ENNReal.ofReal (c * r ^ q₀) ≤ M ω {y | (D (ConformalDimension.Chaos.hbar P W ω)).1 (x, y) < r} := by
  obtain ⟨α, ζ, η, hP, q, hq, h72⟩ := HP72 hd hξ hD H51 hW hMm hM p hp
  refine ⟨α, ζ, η, q, Real.sqrt (2 * d) / ξ + (q - Real.sqrt (2 * d) / ξ) / 3,
    Real.sqrt (2 * d) / ξ + 2 * (q - Real.sqrt (2 * d) / ξ) / 3, hP, hP.beta_lt_half, hP.eta_lt,
    by linarith, by linarith, by linarith, h72, HP62 hd hξ hD hW hMm hM (by linarith)⟩

/-- **Node `cd.thm.1.2.crit#apply-boundary-metric`** (contract `cd.thm.1.2.crit#apply-boundary-metric@crit-1`; [CD]
l. 1452–1453): Proposition 8.4 applied to `D_h` on the almost-sure event where `D_h` is a proper length metric (CR-A:
`prop11_crit`, i.e. `cd.s2.properness`, `cd.s2.geodesic`; Euclidean topology is built into `ContMetric`). For any
parameters of §8 (`ParamsA α ζ η`, supplied by `cd.thm.1.2.crit#parameter-choice`), almost surely there are nets and
weights (a `NetSystem`, scale `R₀ = 1`) whose boundary metric `δ_p` on all of `ℝ^d` makes the identity
`(ℝ^d, D_h) → (ℝ^d, δ_p)` quasisymmetric, with (8.8) (`δ_p`-diameter of `B̄^D_{r_n}(x) ≤ C π(x, n)` and
`π(x, n) ≤ (1 − η)^n`) and (8.9)
(`π(x, n) ≤ ∏_{j=m}^n v_j(z)` for `D(x, z) ≤ r_n/3`, `v_j` the factor (5.1) at `f = 0` centered at `z`). No measurable
selection is claimed. Unconditional (CR-A, CDL `Graph/*`). -/
theorem cd_thm_1_2_crit_apply_boundary_metric [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WN d → Ω → ℝ} [IsProbabilityMeasure P] (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D) (hW : IsWhiteNoise P W) {α ζ η : ℝ} (hP : ParamsA α ζ η) :
    ∀ᵐ ω ∂P, ∃ (hL : (D (ConformalDimension.Chaos.hbar P W ω)).IsLength)
      (_ : ProperSpace (D (ConformalDimension.Chaos.hbar P W ω)).Space)
      (N : NetSystem (D (ConformalDimension.Chaos.hbar P W ω)) α ζ η 1),
      IsQuasisymmetric (N.bdryMetric hL hP one_pos).pt ∧
      (∀ v : Vtx N, Metric.ediam ({y | (D (ConformalDimension.Chaos.hbar P W ω)).1 (v.pt, y) ≤ rScale α 1 v.lev} :
          Set (N.bdryMetric hL hP one_pos).Space) ≤ ENNReal.ofReal (2 * ((2 + 4 / η) / η ^ 2) * v.pi)) ∧
      (∀ (n : ℕ) (v : Vtx N), v.lev = n → v.pi ≤ (1 - η) ^ n) ∧
      ∀ (n m : ℕ), 1 ≤ m → ∀ v : Vtx N, v.lev = n → ∀ z : Rd d,
        (D (ConformalDimension.Chaos.hbar P W ω)).1 (v.pt, z) ≤ rScale α 1 n / 3 →
          v.pi ≤ ∏ j ∈ Finset.Icc m n, vWeight (D (ConformalDimension.Chaos.hbar P W ω)) α ζ η 1 1 (j : ℤ) z := by
  filter_upwards [(prop11_crit hd hξ hD).2.1 P _ (ConformalDimension.Chaos.isNormalizedLGF_hbar hd hW).1]
    with ω hω
  obtain ⟨hL, hprop⟩ := hω
  refine ⟨hL, hprop, NetSystem.some _ ζ η hP.alpha_pos zero_le_one, ?_, ?_, ?_, ?_⟩
  · exact NetSystem.isQuasisymmetric_bdryMetric _ hL hP one_pos
  · exact fun v => NetSystem.ediam_le_pi _ hL hP one_pos v
  · exact fun n v hv => Vtx.pi_le_pow_of_le hP one_pos (le_of_eq hv.symm)
  · exact fun n m hm v hv z hz => Vtx.pi_le_prod_vWeight_Icc hL hP one_pos hm hv hz

/-- **Node `cd.thm.1.2.crit#cover-sum`** (contract `cd.thm.1.2.crit#cover-sum@crit-1`; [CD] l. 1453–1466): with
`K = B̄^D_R(o)`, `V = B̄^D_{R+1}(o)`, `V' = B̄^D_{R+2}(o)` (every compact set lies in such a `K`, see
`exists_subset_closedBallD`), almost surely, for the nets and weights of `cd.thm.1.2.crit#apply-boundary-metric`:
the net points `x` whose `r_n`-balls meet `K` lie in `V`; the `r_n/3`-balls of distinct level-`n` net points are
disjoint and, for centers in `V`, lie in `V'`; and for all large `n`, every `1 ≤ m` and every finite set of level-`n`
net points in `V`, `Σ_x π(x, n)^p ≤ C α^{−q₀ n} ∫_{V'} ∏_{j=m}^n v_j^p dµ_h` (Proposition 6.2 at `q₀ > s` and (8.9)).
Conditional on the plan headline of P62. -/
theorem cd_thm_1_2_crit_cover_sum_of (HP62 : Prop62CritStatement)
    [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} [IsProbabilityMeasure P]
    (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D) (hW : IsWhiteNoise P W) {M : Ω → Measure (Rd d)}
    (hMm : Measurable M)
    (hM : ∀ᵐ ω ∂P, CriticalCase.Chaos.IsCritLimit d (Real.sqrt (2 * d)) (CriticalCase.Chaos.bandPathFun P W ω) (M ω))
    {α ζ η : ℝ} (hP : ParamsA α ζ η) {q₀ p : ℝ} (hq₀ : Real.sqrt (2 * d) / ξ < q₀) (hp : 0 ≤ p) :
    ∀ᵐ ω ∂P, (D (ConformalDimension.Chaos.hbar P W ω)).IsLength →
      ∀ [ProperSpace (D (ConformalDimension.Chaos.hbar P W ω)).Space]
      (N : NetSystem (D (ConformalDimension.Chaos.hbar P W ω)) α ζ η 1) (o : Rd d) (R : ℝ),
      (∀ (n : ℕ) (x y : Rd d), (D (ConformalDimension.Chaos.hbar P W ω)).1 (o, y) ≤ R →
        (D (ConformalDimension.Chaos.hbar P W ω)).1 (x, y) < rScale α 1 n →
          (D (ConformalDimension.Chaos.hbar P W ω)).1 (o, x) ≤ R + 1) ∧
      (∀ n : ℕ, Set.PairwiseDisjoint (N.A n)
        fun x => {z | (D (ConformalDimension.Chaos.hbar P W ω)).1 (x, z) < rScale α 1 n / 3}) ∧
      (∀ (n : ℕ) (x : Rd d), (D (ConformalDimension.Chaos.hbar P W ω)).1 (o, x) ≤ R + 1 →
        {z | (D (ConformalDimension.Chaos.hbar P W ω)).1 (x, z) < rScale α 1 n / 3} ⊆
          {y | (D (ConformalDimension.Chaos.hbar P W ω)).1 (o, y) ≤ R + 2}) ∧
      ∃ c > 0, ∀ᶠ n : ℕ in atTop, ∀ S : Finset (Rd d),
        (∀ x ∈ S, x ∈ N.A n ∧ (D (ConformalDimension.Chaos.hbar P W ω)).1 (o, x) ≤ R + 1) →
        ∀ m : ℕ, 1 ≤ m →
          ENNReal.ofReal c * ∑ x ∈ S, ENNReal.ofReal (N.piNat n x ^ p) ≤
            ENNReal.ofReal (α ^ (-(q₀ * n))) * ∫⁻ z in {y | (D (ConformalDimension.Chaos.hbar P W ω)).1 (o, y) ≤ R + 2},
              ENNReal.ofReal ((∏ j ∈ Finset.Icc m n,
                vWeight (D (ConformalDimension.Chaos.hbar P W ω)) α ζ η 1 1 (j : ℤ) z) ^ p) ∂(M ω) := by
  filter_upwards [ae_ballMassLower P (fun ω => D (ConformalDimension.Chaos.hbar P W ω)) M
    (HP62 hd hξ hD hW hMm hM hq₀)] with ω hω hL _ N o R
  obtain ⟨g1, g2, g3⟩ := coverSum_geometry hP N o R
  exact ⟨g1, g2, g3, coverSum_le hL hP hp hω N o R⟩

/-- **Node `cd.thm.1.2.crit#hausdorff-null-compact`** (contract `cd.thm.1.2.crit#hausdorff-null-compact@crit-1`;
[CD] l. 1466–1472): for fixed `p > d`, with the parameters of `cd.thm.1.2.crit#parameter-choice` (here `q₀ < q` and the
decay form of (7.6) at `q₀`, SIMPLER S-A1: `q' = q₀`), for every fixed compact `K ⊆ ℝ^d` almost surely
`α^{−q₀ n} ∫_{V'} ∏_{j=1}^n v_j^p dµ_h → 0` for every compact `V'` (`ProductDecay`), and `H^p_{δ_p}(K) = 0` for the
boundary metric `δ_p` of every net system of `cd.thm.1.2.crit#apply-boundary-metric` (the covering diameters tend
uniformly to `0` by (8.8); CDL `Graph.hausdorffMeasure_closedBallD_eq_zero`). (7.6) is used for `D` itself: the plan's
P72 headline is stated for `D` (with `H51` for `D`), so the return from the covariant version `L` to `D`
(`cd.thm.1.2.crit#version-transfer`, proved below) is not needed at this step. Conditional on the plan headlines of P62
and P72 and on `H51` (R11). -/
theorem cd_thm_1_2_crit_hausdorff_null_compact_of (HP62 : Prop62CritStatement) (HP72 : Prop72CritStatement)
    [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} [IsProbabilityMeasure P]
    (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D) (H51 : ∀ p : ℝ, (d : ℝ) < p → Prop51InputCrit d ξ D p)
    (hW : IsWhiteNoise P W) {M : Ω → Measure (Rd d)} (hMm : Measurable M)
    (hM : ∀ᵐ ω ∂P, CriticalCase.Chaos.IsCritLimit d (Real.sqrt (2 * d)) (CriticalCase.Chaos.bandPathFun P W ω) (M ω))
    {p : ℝ} (hp : (d : ℝ) < p) :
    ∃ (α ζ η q₀ : ℝ) (hP : ParamsA α ζ η), Real.sqrt (2 * d) / ξ < q₀ ∧
      ∀ K : Set (Rd d), IsCompact K → ∀ᵐ ω ∂P,
        ProductDecay (D (ConformalDimension.Chaos.hbar P W ω)) (M ω) α ζ η q₀ p ∧
        ∀ (hL : (D (ConformalDimension.Chaos.hbar P W ω)).IsLength)
          [ProperSpace (D (ConformalDimension.Chaos.hbar P W ω)).Space]
          (N : NetSystem (D (ConformalDimension.Chaos.hbar P W ω)) α ζ η 1),
          μH[p] ({y | y ∈ K} : Set (N.bdryMetric hL hP one_pos).Space) = 0 := by
  obtain ⟨α, ζ, η, q, q₀, q', hP, -, -, hq₀, hq₀q', hq'q, h76, h62⟩ :=
    cd_thm_1_2_crit_parameter_choice_of HP62 HP72 hd hξ hD H51 hW hMm hM hp
  have hp0 : 0 ≤ p := (Nat.cast_nonneg d).trans hp.le
  refine ⟨α, ζ, η, q₀, hP, hq₀, fun K _ => ?_⟩
  filter_upwards [ae_ballMassLower P (fun ω => D (ConformalDimension.Chaos.hbar P W ω)) M h62,
    h76 q₀ hq₀ (hq₀q'.trans hq'q)] with ω h1 h2
  refine ⟨h2, fun hL _ N => ?_⟩
  obtain ⟨R, hR⟩ := exists_subset_closedBallD (D (ConformalDimension.Chaos.hbar P W ω)) ‹IsCompact K›
  refine measure_mono_null (fun y hy => hR y hy) ?_
  exact hausdorffMeasure_closedBallD_eq_zero hL hP hp0 h1 h2 N 0 R

/-- **Node `cd.thm.1.2.crit#compact-exhaustion`** (contract `cd.thm.1.2.crit#compact-exhaustion@crit-1`; [CD]
l. 1472–1473): for each fixed `p > d`, almost surely — the countable intersection of the events of
`cd.thm.1.2.crit#hausdorff-null-compact` for the compacts `K_n = B̄(0, n)` exhausting `ℝ^d` —
`H^p_{δ_p}(ℝ^d) = 0` for the one target metric `δ_p` (every net system of `cd.thm.1.2.crit#apply-boundary-metric`).
Conditional on the plan headlines of P62 and P72 and on `H51` (R11). -/
theorem cd_thm_1_2_crit_compact_exhaustion_of (HP62 : Prop62CritStatement) (HP72 : Prop72CritStatement)
    [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ} [IsProbabilityMeasure P]
    (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {D : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D) (H51 : ∀ p : ℝ, (d : ℝ) < p → Prop51InputCrit d ξ D p)
    (hW : IsWhiteNoise P W) {M : Ω → Measure (Rd d)} (hMm : Measurable M)
    (hM : ∀ᵐ ω ∂P, CriticalCase.Chaos.IsCritLimit d (Real.sqrt (2 * d)) (CriticalCase.Chaos.bandPathFun P W ω) (M ω))
    {p : ℝ} (hp : (d : ℝ) < p) :
    ∃ (α ζ η : ℝ) (hP : ParamsA α ζ η), ∀ᵐ ω ∂P,
      ∀ (hL : (D (ConformalDimension.Chaos.hbar P W ω)).IsLength)
        [ProperSpace (D (ConformalDimension.Chaos.hbar P W ω)).Space]
        (N : NetSystem (D (ConformalDimension.Chaos.hbar P W ω)) α ζ η 1),
        μH[p] (univ : Set (N.bdryMetric hL hP one_pos).Space) = 0 := by
  obtain ⟨α, ζ, η, q₀, hP, -, H⟩ :=
    cd_thm_1_2_crit_hausdorff_null_compact_of HP62 HP72 hd hξ hD H51 hW hMm hM hp
  refine ⟨α, ζ, η, hP, ?_⟩
  filter_upwards [ae_all_iff.2 fun n : ℕ => H (Metric.closedBall (0 : Rd d) n) (isCompact_closedBall _ _)]
    with ω hω hL _ N
  have hU : (univ : Set (N.bdryMetric hL hP one_pos).Space) =
      ⋃ n : ℕ, ({y | y ∈ Metric.closedBall (0 : Rd d) n} : Set (N.bdryMetric hL hP one_pos).Space) := by
    refine (Set.eq_univ_of_forall fun y => Set.mem_iUnion.2 ?_).symm
    obtain ⟨n, hn⟩ := exists_nat_ge ‖@id (Rd d) y‖
    exact ⟨n, mem_closedBall_zero_iff.2 hn⟩
  rw [hU]
  exact measure_iUnion_null fun n => (hω n).2 hL N

/-- **Node `cd.thm.1.2.crit#poincare-miranda`** (contract `cd.thm.1.2.crit#poincare-miranda@crit-1`; [CD]
l. 1480–1483): Poincaré–Miranda from Brouwer. For the cube `C = [0, 1]^d` with faces `F_i^- = {x_i = 0}`,
`F_i^+ = {x_i = 1}` and `f : C → [0, 1]^d` continuous with `f_i = 0` on `F_i^-` and `f_i = 1` on `F_i^+`,
`f(C) = [0, 1]^d`: the open cube is covered by the fixed-point argument (CDL `openUnitCube_subset_image_Rd`, from
`brouwerFPT`), and compactness of `f(C)` supplies the boundary values. -/
theorem cd_thm_1_2_crit_poincare_miranda {f : Rd d → Rd d}
    (hf : ContinuousOn f (ConformalDimension.Brouwer.unitCube (Fin d)))
    (hmaps : MapsTo f (ConformalDimension.Brouwer.unitCube (Fin d)) (ConformalDimension.Brouwer.unitCube (Fin d)))
    (h0 : ∀ x ∈ ConformalDimension.Brouwer.unitCube (Fin d), ∀ i, x i = 0 → f x i = 0)
    (h1 : ∀ x ∈ ConformalDimension.Brouwer.unitCube (Fin d), ∀ i, x i = 1 → f x i = 1) :
    f '' ConformalDimension.Brouwer.unitCube (Fin d) = ConformalDimension.Brouwer.unitCube (Fin d) := by
  refine Subset.antisymm (image_subset_iff.2 hmaps) ?_
  have hcl : IsClosed (f '' ConformalDimension.Brouwer.unitCube (Fin d)) :=
    (ConformalDimension.Brouwer.isCompact_unitCube.image_of_continuousOn hf).isClosed
  have hopen := openUnitCube_subset_image_Rd hf h0 h1
  intro x hx
  set c : Rd d := WithLp.toLp 2 (fun _ : Fin d => (1 / 2 : ℝ)) with hc
  have ht : Tendsto (fun n : ℕ => x + (1 / ((n : ℝ) + 1)) • (c - x)) atTop (𝓝 x) := by
    have h1 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) • (c - x)) atTop (𝓝 ((0 : ℝ) • (c - x))) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat).smul_const (c - x)
    have h2 : Tendsto (fun n : ℕ => x + (1 / ((n : ℝ) + 1)) • (c - x)) atTop (𝓝 (x + (0 : ℝ) • (c - x))) :=
      tendsto_const_nhds.add h1
    rwa [zero_smul, add_zero] at h2
  refine hcl.closure_subset_iff.2 hopen (mem_closure_of_tendsto ht (Eventually.of_forall fun n => ?_))
  intro i
  have hxi := hx i
  have htp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have ht1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have e : (x + (1 / ((n : ℝ) + 1)) • (c - x)) i = x i + 1 / ((n : ℝ) + 1) * (1 / 2 - x i) := by
    simp [hc]
  rw [e]
  constructor <;> nlinarith [hxi.1, hxi.2]

/-- **Node `cd.thm.1.2.crit#cube-dimension-lower`** (contract `cd.thm.1.2.crit#cube-dimension-lower@crit-1`; [CD]
l. 1474–1485): every metric `δ` on `ℝ^d` compatible with the Euclidean topology has `dim_H(ℝ^d, δ) ≥ d` (opposite faces
of the cube at positive `δ`-distance, Lipschitz face functions, Poincaré–Miranda, Lipschitz maps do not raise Hausdorff
dimension; CDL Theorem B `natCast_le_dimH_of_continuous_pt`). Only the continuity of the identity `ℝ^d → (ℝ^d, δ)`
is needed (a weaker hypothesis than inducing the Euclidean topology). -/
theorem cd_thm_1_2_crit_cube_dimension_lower (δ : MetricOn (Rd d)) (hδ : Continuous δ.pt) :
    (d : ℝ≥0∞) ≤ dimH (univ : Set δ.Space) :=
  natCast_le_dimH_of_continuous_pt δ hδ

/-- **Node `cd.thm.1.2.crit#lower-bound`** (contract `cd.thm.1.2.crit#lower-bound@crit-1`; [CD] l. 1474–1485): for
every sample (deterministic; `D_h` induces the Euclidean topology, built into `ContMetric`): every metric `δ` for which
the identity `(ℝ^d, D_h) → (ℝ^d, δ)` is quasisymmetric induces the Euclidean topology, hence `dim_H(ℝ^d, δ) ≥ d`; so
`Cdim(ℝ^d, D_h) ≥ d` (CDL `isHomeomorph_pt_comp_of_isQuasisymmetric`, `natCast_le_confDim`). -/
theorem cd_thm_1_2_crit_lower_bound (D : ContMetric d) :
    (∀ δ : MetricOn D.Space, IsQuasisymmetric δ.pt →
      IsHomeomorph (fun x : Rd d => δ.pt (D.pt x)) ∧ (d : ℝ≥0∞) ≤ dimH (univ : Set δ.Space)) ∧
    (d : ℝ≥0∞) ≤ confDim D.Space :=
  ⟨fun δ hδ => ⟨isHomeomorph_pt_comp_of_isQuasisymmetric D δ hδ,
      natCast_le_dimH_of_isQuasisymmetric D δ hδ⟩, natCast_le_confDim D⟩

/-- **Node `cd.thm.1.2.crit#intersect-p`** (contract `cd.thm.1.2.crit#intersect-p@crit-1`; [CD] l. 1485–1486): if for
each `n` almost surely some `δ_{d+1/(n+1)}` is quasisymmetric to `D_h` with `H^{d+1/(n+1)}_δ(ℝ^d) = 0` (the
conclusions of `cd.thm.1.2.crit#apply-boundary-metric` and `cd.thm.1.2.crit#compact-exhaustion` at
`p = d + 1/(n+1)`), then, on the intersection of these countably many events, `Cdim(ℝ^d, D_h) ≤ d + 1/(n+1)` for every
`n`, so `Cdim ≤ d`, and with the lower bound (`cd.thm.1.2.crit#lower-bound`) `Cdim(ℝ^d, D_h) = d` almost surely
(1.4). Generic in the random metric. -/
theorem cd_thm_1_2_crit_intersect_p {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (M : Ω → ContMetric d)
    (hup : ∀ n : ℕ, ∀ᵐ ω ∂P, ∃ δ : MetricOn (M ω).Space, IsQuasisymmetric δ.pt ∧
      μH[(d : ℝ) + 1 / ((n : ℝ) + 1)] (univ : Set δ.Space) = 0) :
    ∀ᵐ ω ∂P, confDim (M ω).Space = d := by
  filter_upwards [ae_all_iff.2 hup] with ω hω
  refine le_antisymm ?_ (cd_thm_1_2_crit_lower_bound (M ω)).2
  have hup' : ∀ n : ℕ, confDim (M ω).Space ≤ ENNReal.ofReal ((d : ℝ) + 1 / ((n : ℝ) + 1)) := fun n => by
    obtain ⟨δ, hδ, hμ⟩ := hω n
    exact confDim_le_of_hausdorffMeasure_eq_zero δ hδ (by positivity) hμ
  have hlim : Tendsto (fun n : ℕ => (d : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 d) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat).const_add (d : ℝ)
  have h := ge_of_tendsto (ENNReal.tendsto_ofReal hlim) (Eventually.of_forall hup')
  rwa [ENNReal.ofReal_natCast] at h

/-- **Node `cd.thm.1.2.crit#version-transfer`** (contract `cd.thm.1.2.crit#version-transfer@crit-1`, SOURCE_GAP;
[CD] l. 1471, with l. 118–119, 1713–1716): a covariant representative `L` of `D` exists (Proposition 10.2 with
`C = 1`, CR-A's `prop11_crit`, node `cd.prop.1.1#simultaneous-covariance`), and for EVERY covariant version `L` of `D`
and every white-noise space, almost surely — one exceptional event, independent of `p` — `L = D` as metrics on `ℝ^d`
at the realization (3.1) (`Field.field31`) and at its normalization `hbar`; hence on that event every functional of the
metric agrees, in particular the factors `v_j` of (5.1) (`vWeight`, built from the hulls) at every center, every scale
and every `j`. Unconditional. -/
theorem cd_thm_1_2_crit_version_transfer [NeZero d] (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D) :
    (∃ L : DistRd d → ContMetric d, Covariant.IsCovariantVersion d ξ (Real.sqrt (2 * d)) D L) ∧
    ∀ L : DistRd d → ContMetric d, Covariant.IsCovariantVersion d ξ (Real.sqrt (2 * d)) D L →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : WN d → Ω → ℝ),
        IsWhiteNoise P W → ∀ᵐ ω ∂P,
          L (ConformalDimension.Field.field31 P W ω) = D (ConformalDimension.Field.field31 P W ω) ∧
          L (ConformalDimension.Chaos.hbar P W ω) = D (ConformalDimension.Chaos.hbar P W ω) ∧
          ∀ (α ζ η R₀ b : ℝ) (j : ℤ) (z : Rd d),
            vWeight (L (ConformalDimension.Field.field31 P W ω)) α ζ η R₀ b j z =
                vWeight (D (ConformalDimension.Field.field31 P W ω)) α ζ η R₀ b j z ∧
              vWeight (L (ConformalDimension.Chaos.hbar P W ω)) α ζ η R₀ b j z =
                vWeight (D (ConformalDimension.Chaos.hbar P W ω)) α ζ η R₀ b j z := by
  refine ⟨(prop11_crit hd hξ hD).2.2, fun L hL Ω _ P _ W hW => ?_⟩
  filter_upwards [hL.ae_eq P (ConformalDimension.Field.isWholeSpaceLGF_field31 hW).isLGFPlusCont,
    hL.ae_eq P (ConformalDimension.Chaos.isNormalizedLGF_hbar hd hW).1.isLGFPlusCont] with ω h1 h2
  exact ⟨h1, h2, fun α ζ η R₀ b j z => ⟨by rw [h1], by rw [h2]⟩⟩

end Assembly

end CriticalCase.CD
