import ConformalDimension.Main.Prop72Proof
import ConformalDimension.Graph.TheoremACorollary
import ConformalDimension.Field.ProjP
import CriticalCase.CD.Radial.CritLaw
import CriticalCase.Chaos.Defs
import CriticalCase.CD.Relax.Prop11

/-!
# P72: Proposition 7.2 at criticality, conditional on Proposition 5.1 (packet P-CD-P72)

Source: CD = `source/conformal-dimension-2026-11-23.txt`, Proposition 7.2 (statement l. 1158–1166, proof l. 1168–1235);
blueprint `blueprint/CD-C.md` §6; plan `planning/PACKETS-CD.md`, card P72; graph nodes `cd.prop.7.2`,
`cd.prop.7.2#confinement`, `#random-scale`, `#scale-bins`, `#localized-moment`, `#quantifier-closure`. Subcritical
template: ConformalDimension `Main/Prop72Proof.lean` (`prop72_of_prop51`, `ae_tsumBall_ne_top`),
`Main/Prop72ProofLocal.lean` (`prod_vWeight_le_bin`), `Main/Prop72ProofRoot.lean` (`rootG_rooted_le`),
`Rooting/LocalComparison.lean` (`LocalComparison`, `vWeight_le_vWeight_bin`, `exists_bin`).

**Status: BLOCKED for the early-start form** (report `planning/reports/P-CD-P72.md`). Plan rule D-6 asks for
`Main.prop72_crit_of_prop51_of`, whose only extra hypotheses are the plan headlines of the start predecessors. That
theorem cannot be derived from those headlines: ROOT's headline (`lintegral_barrier_le_root`) roots functionals of the
*band field*, while RID's headline (`exists_rootEnvSample`) speaks of `rootMetric` built from `hbar`, and no headline
links the two; RID's perturbation `f` is chosen per sample inside the almost-sure quantifier, while `Prop51InputCrit`
bounds only deterministic `f`; and RID's radius, dilation and constant are anonymous existentials, so the random scale
cannot be localized. The report gives the exact failing statements and the requested statement change (GCR-P72-1).
The `_of` theorem is therefore not stated, and no node is closed.

**What this file proves** (all unconditional except the last item, closing no node):
* `P72.exists_params_of_prop51InputCrit`: the parameters of Proposition 5.1 satisfy part A's constraints `ParamsA`
  (CD l. 1158, "choose the parameters in Proposition 5.1").
* `P72.ae_productDecay_of_localized` (content of `#quantifier-closure`, CD l. 1231–1235): countably many measurable
  localizations that cover every closed ball almost surely, each with a moment bound `A α^{qN}`, give (H2)
  `ProductDecay` almost surely for every `q₀ < q`.
* `P72.prod_vWeight_le_bin_of_localComparison` (content of `#confinement`, `#random-scale`, `#scale-bins`, CD
  l. 1208–1222): if the rooted metric, centred at the root, and an environment metric have internal metrics that agree on
  a set `U ⊇ B̄(0, ρ)` up to a factor `Λ ∈ [λ, bλ]` and the rooted metric escapes `B(0, ρ)` at cost `m`, then
  `∏_{j ≤ N} v_j(rooted, x) ≤ η^{−j₀} ∏_{j ≤ N} v_j^{(b)}(env, 0; λ)` with a deterministic `j₀ = j₀(α, m)`.
* `P72.lam_mem_window` (arithmetic of `#random-scale`, CD l. 1196–1198): on the localization `|c| ≤ T`,
  `J ∈ [T⁻¹, T]`, the dilation `e^{−ξc}/J` lies in a deterministic window.
* `P72.aemeasurable_setLIntegral`: for a measurable family of measures, finite on a compact set almost surely, the
  integral over that set of a jointly measurable integrand is a.e.-measurable (no s-finiteness of the family needed).
* `P72.localizedMoment_of_rootedLocalBound` (content of `#localized-moment`, CD l. 1204–1230): (5.2) for deterministic
  `R₀`, `f`, the measurability of `envMetricCrit` and a rooted local bound for a localization give the localized moment
  bound `A α^{qN}`.
* `P72.RootedLocalBound` (definition) and the reduction `Main.prop72_crit_of_prop51_of_rootedLocalBound` (the
  assembly): the P72 headline's conclusion from `H51`, the measurability of
  `envMetricCrit` in the environment (R12a), and a rooted local bound for countably many localizations of every closed
  ball. `RootedLocalBound` is the statement that GCR-P72-1 asks ROOT (with RID and R3d) to deliver; it bundles the
  rooted density comparison (CD l. 1204–1207), (7.3) on the localized rooted law (CD l. 1205–1206), and RID's local
  identity at a localized scale (CD l. 1180–1198, 1211–1212).

**Interface definitions.** `brownianPart`, `radCorr`, `critCutW`, `envMetricCrit` and `Prop51InputCrit` are owned by
R12a (`CriticalCase/CD/Radial/EnvField.lean`, not landed when this file was written). This file carries verbatim copies of their plan texts
(`planning/drafts/PLAN-CD/ProbeR.lean` l. 122–155) in the namespace `CriticalCase.CD.Main.P72Local`, exactly as
`CriticalCase/CD/Assembly/Main.lean` does; when R12a lands, delete that block and the `P72Local.` prefixes and import
`CriticalCase.CD.Radial.EnvField` instead (the texts are identical).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Metric ProbabilityTheory
open scoped ENNReal NNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)

/-! ### Local copies of the R12a interface definitions (delete when `CriticalCase.CD.Radial.EnvField` lands) -/

namespace CriticalCase.CD.Main.P72Local

open ConformalDimension ConformalDimension.Radial ConformalDimension.Graph HigherDimLQGMetric
open CriticalCase.CD.Radial (critLaw)

variable {d : ℕ}

open Classical in
/-- Verbatim copy of the plan text (`ProbeR.lean`, owner R12a), R12.1: `β(ω) = (w − 2u⁻, g, ϑ)` (junk branch off
continuity). -/
def brownianPart (ξ : ℝ) (ω : envSpace d) : envSpace d :=
  if h : Continuous (fun t => ω.1 t - 2 * min (uClock ξ 0 ω t) 0) then (⟨_, h⟩, ω.2) else ω

variable [NeZero d]

/-- Verbatim copy of the plan text (owner R12a), R12.2: the radial correction `P(2u⁻)`. -/
def radCorr (ξ : ℝ) (ω : envSpace d) (x : Rd d) : ℝ := Field.projP (fun t => 2 * min (uClock ξ 0 ω t) 0) x

open Classical in
/-- Verbatim copy of the plan text (owner R12a), R12.2: the critical cut-off weight (junk branch off continuity). -/
def critCutW (γ ξ : ℝ) (n : ℕ) (ω : envSpace d) : C(Rd d, ℝ) :=
  let F : Rd d → ℝ := fun z =>
    (if z = 0 then γ * Real.log (n + 1) else min (-γ * Real.log ‖z‖ + radCorr ξ ω z) (γ * Real.log (n + 1))) -
      ξ⁻¹ * Real.log (jInt ξ ω 0)
  if h : Continuous F then ⟨F, h⟩ else 0

/-- Verbatim copy of the plan text (owner R12a), R12.2: the critical environment metric (monotone limit of the
cut-offs). -/
def envMetricCrit (D : DistRd d → ContMetric d) (γ ξ : ℝ) (ω : envSpace d) (f : C(Rd d, ℝ)) : ContMetric d :=
  limMetric fun n => D (addFun (Field.envField 0 (brownianPart ξ ω)) (critCutW γ ξ n ω + f))

/-- Verbatim copy of the plan text (owner R12a): the critical Proposition 5.1 input (twin of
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

end CriticalCase.CD.Main.P72Local

/-! ### P72: parameters, quantifier closure, scale bins, measurability -/

namespace CriticalCase.CD.Main.P72

open ConformalDimension ConformalDimension.Graph ConformalDimension.Hull ConformalDimension.Rooting HigherDimLQGMetric
open CriticalCase.CD.Radial (critLaw)

variable {d : ℕ}

/-! #### Elementary facts -/

/-- `α^{−q₀ N} α^{q N} = (α^{q − q₀})^N` in `ℝ≥0∞` (`α > 0`). -/
theorem ofReal_rpow_neg_mul_ofReal_rpow {α q q₀ : ℝ} (hα : 0 < α) (N : ℕ) :
    ENNReal.ofReal (α ^ (-(q₀ * (N : ℝ)))) * ENNReal.ofReal (α ^ (q * (N : ℝ))) =
      ENNReal.ofReal (α ^ (q - q₀)) ^ N := by
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hα.le _), ← ENNReal.ofReal_pow (Real.rpow_nonneg hα.le _)]
  congr 1
  rw [← Real.rpow_add hα, ← Real.rpow_natCast, ← Real.rpow_mul hα.le]
  congr 1
  ring

/-- The scale `j₀` with `64 α^{j₀−1} < m/3` (`0 < α < 1`, `m > 0`): CDL's `exists_j0` at an integer level `T > 3/m`. -/
theorem exists_j0_of_pos {α m : ℝ} (hα1 : α < 1) (hm : 0 < m) :
    ∃ j₀ : ℕ, 64 * rScale α 1 ((j₀ : ℤ) - 1) < m / 3 := by
  obtain ⟨T, hT⟩ := exists_nat_gt (3 / m)
  have hT0 : 0 < T := by
    have : (0 : ℝ) < T := lt_trans (div_pos (by norm_num) hm) hT
    exact_mod_cast this
  obtain ⟨j₀, hj₀⟩ := Prop72Proof.exists_j0 hα1 hT0
  refine ⟨j₀, hj₀.trans ?_⟩
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT0
  rw [div_lt_div_iff₀ hT' (by norm_num : (0 : ℝ) < 3), one_mul]
  rw [div_lt_iff₀ hm] at hT
  linarith

/-- Finitely many bins `[Λ₁ b^i, Λ₁ b^{i+1}]`, `i ≤ I`, cover `[Λ₁, Λ₂]` (`b > 1`, `Λ₁ > 0`). -/
theorem exists_numBins_of_lt {b Λ₁ Λ₂ : ℝ} (hb : 1 < b) (hΛ₁ : 0 < Λ₁) : ∃ I : ℕ, Λ₂ ≤ Λ₁ * b ^ (I + 1) := by
  obtain ⟨I, hI⟩ := pow_unbounded_of_one_lt (Λ₂ / Λ₁) hb
  refine ⟨I, ?_⟩
  rw [div_lt_iff₀ hΛ₁] at hI
  have hb0 : 0 ≤ b ^ I := pow_nonneg (by linarith) I
  have : b ^ I ≤ b ^ (I + 1) := pow_le_pow_right₀ hb.le (Nat.le_succ I)
  nlinarith

/-! #### The parameters of Proposition 5.1 -/

/-- **The parameters** (CD l. 1158: "choose the parameters in Proposition 5.1"): Proposition 5.1 at `p`, applied with
`α₀ = alphaA ζ` (part A's admissible bound), gives `α ζ η` with `ParamsA α ζ η`, `q > √(2d)/ξ`, `b > 1` and the
moment bound (5.2) for every `n ≥ 1`, every deterministic `R₀ > 0` and every deterministic `f` with `|f| ≤ 1`. -/
theorem exists_params_of_prop51InputCrit [NeZero d] {ξ : ℝ} {D : DistRd d → ContMetric d} {p : ℝ}
    (H : P72Local.Prop51InputCrit d ξ D p) :
    ∃ α ζ η q C b : ℝ, ParamsA α ζ η ∧ Real.sqrt (2 * d) / ξ < q ∧ 1 < b ∧
      ∀ n : ℕ, 1 ≤ n → ∀ R₀ : ℝ, 0 < R₀ → ∀ f : C(Rd d, ℝ), (∀ z, |f z| ≤ 1) →
        ∫⁻ e, ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 n,
            vWeight (P72Local.envMetricCrit D (Real.sqrt (2 * d)) ξ e f) α ζ η R₀ b (j : ℤ) 0) ^ p)
          ∂(critLaw d ξ (Field.residualLaw d)) ≤ ENNReal.ofReal (C * α ^ (q * n)) := by
  obtain ⟨_, ζ, hζ0, hζ1, hα₀⟩ := H
  obtain ⟨α, hα, hαA, η, hη, hηα, q, hq, C, b, hb, hbound⟩ := hα₀ (Graph.alphaA ζ) (Graph.alphaA_pos ζ)
  exact ⟨α, ζ, η, q, C, b, Graph.ParamsA.of_le_alphaA hζ0 hζ1 hα hαA hη (by linarith), hq, hb, hbound⟩

/-! #### Quantifier closure (`cd.prop.7.2#quantifier-closure`) -/

/-- **Quantifier closure** (CD l. 1231–1235; node `cd.prop.7.2#quantifier-closure`): suppose that for every closed
ball `B̄(0, k)` there are countably many sets `G ℓ ⊆ ℝ^d × Ω` (the localizations) such that almost surely some `G ℓ`
contains `B̄(0, k) × {ω}`, and each localized `N`-th integral is a.e.-measurable with expectation at most `A_ℓ α^{qN}`.
Then for every `q₀ < q`, almost surely `ProductDecay (Dω ω) (M ω) α ζ η q₀ p` ((H2) for every compact set): multiply by
`α^{−q₀N}`, sum (Tonelli), use `Σ_N α^{(q−q₀)N} < ∞`, take the countable union over `(k, ℓ)`, remove the indicator on
the covering event and pass from balls to compact sets. -/
theorem ae_productDecay_of_localized {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Dω : Ω → ContMetric d} {M : Ω → Measure (Rd d)} {α ζ η q q₀ p : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hq₀q : q₀ < q)
    (h : ∀ k : ℕ, ∃ G : ℕ → Set (Rd d × Ω),
      (∀ᵐ ω ∂P, ∃ ℓ, ∀ x ∈ Metric.closedBall (0 : Rd d) k, (x, ω) ∈ G ℓ) ∧
      ∀ ℓ, ∃ A : ℝ≥0∞, A ≠ ∞ ∧ ∀ N : ℕ, 1 ≤ N →
        AEMeasurable (fun ω => ∫⁻ x in Metric.closedBall (0 : Rd d) k, (G ℓ).indicator 1 (x, ω) *
          ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 N, vWeight (Dω ω) α ζ η 1 1 (j : ℤ) x) ^ p) ∂(M ω)) P ∧
        ∫⁻ ω, ∫⁻ x in Metric.closedBall (0 : Rd d) k, (G ℓ).indicator 1 (x, ω) *
          ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 N, vWeight (Dω ω) α ζ η 1 1 (j : ℤ) x) ^ p) ∂(M ω) ∂P ≤
          A * ENNReal.ofReal (α ^ (q * (N : ℝ)))) :
    ∀ᵐ ω ∂P, ProductDecay (Dω ω) (M ω) α ζ η q₀ p := by
  choose G hcov hA using h
  -- the localized series
  set I : ℕ → ℕ → ℕ → Ω → ℝ≥0∞ := fun k ℓ N ω =>
    ∫⁻ x in Metric.closedBall (0 : Rd d) k, (G k ℓ).indicator 1 (x, ω) *
      ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 N, vWeight (Dω ω) α ζ η 1 1 (j : ℤ) x) ^ p) ∂(M ω) with hIdef
  have hr : ENNReal.ofReal (α ^ (q - q₀)) < 1 :=
    ENNReal.ofReal_lt_one.2 (Real.rpow_lt_one hα.le hα1 (by linarith))
  -- each localized series is finite almost surely
  have hfin : ∀ k ℓ : ℕ, ∀ᵐ ω ∂P,
      ∑' n : ℕ, ENNReal.ofReal (α ^ (-(q₀ * ((n + 1 : ℕ) : ℝ)))) * I k ℓ (n + 1) ω < ∞ := by
    intro k ℓ
    obtain ⟨A, hAne, hAN⟩ := hA k ℓ
    have hmeas : ∀ n : ℕ, AEMeasurable (fun ω => ENNReal.ofReal (α ^ (-(q₀ * ((n + 1 : ℕ) : ℝ)))) *
        I k ℓ (n + 1) ω) P := fun n => (hAN (n + 1) (Nat.le_add_left 1 n)).1.const_mul _
    refine ae_lt_top' (AEMeasurable.tsum hmeas) ?_
    rw [lintegral_tsum hmeas]
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hAne (Prop72Proof.tsum_pow_succ_lt_top hr).ne)
      ?_
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun n => ?_
    rw [lintegral_const_mul'' _ (hAN (n + 1) (Nat.le_add_left 1 n)).1]
    calc ENNReal.ofReal (α ^ (-(q₀ * ((n + 1 : ℕ) : ℝ)))) * ∫⁻ ω, I k ℓ (n + 1) ω ∂P
        ≤ ENNReal.ofReal (α ^ (-(q₀ * ((n + 1 : ℕ) : ℝ)))) *
            (A * ENNReal.ofReal (α ^ (q * ((n + 1 : ℕ) : ℝ)))) :=
          mul_le_mul_right ((hAN (n + 1) (Nat.le_add_left 1 n)).2) _
      _ = A * (ENNReal.ofReal (α ^ (-(q₀ * ((n + 1 : ℕ) : ℝ)))) *
            ENNReal.ofReal (α ^ (q * ((n + 1 : ℕ) : ℝ)))) := by ring
      _ = A * ENNReal.ofReal (α ^ (q - q₀)) ^ (n + 1) := by rw [ofReal_rpow_neg_mul_ofReal_rpow hα]
  have hall : ∀ᵐ ω ∂P, ∀ k ℓ : ℕ,
      ∑' n : ℕ, ENNReal.ofReal (α ^ (-(q₀ * ((n + 1 : ℕ) : ℝ)))) * I k ℓ (n + 1) ω < ∞ := by
    rw [ae_all_iff]; intro k
    rw [ae_all_iff]; exact hfin k
  have hcov' : ∀ᵐ ω ∂P, ∀ k : ℕ, ∃ ℓ, ∀ x ∈ Metric.closedBall (0 : Rd d) k, (x, ω) ∈ G k ℓ :=
    ae_all_iff.2 hcov
  filter_upwards [hall, hcov'] with ω h1 h2
  refine productDecay_of_tsum_ne_top (tsum_ne_top_of_closedBall fun k => ?_)
  obtain ⟨ℓ, hℓ⟩ := h2 k
  refine ne_of_lt (lt_of_le_of_lt (le_of_eq ?_) (h1 k ℓ))
  refine tsum_congr fun n => ?_
  congr 1
  refine setLIntegral_congr_fun Metric.isClosed_closedBall.measurableSet fun x hx => ?_
  simp only [Set.indicator_of_mem (hℓ x hx), Pi.one_apply, one_mul]

/-! #### Scale bins (`#confinement`, `#random-scale`, `#scale-bins`) -/

/-- **Scale bins at a root** (CD l. 1208–1222; deterministic content of `cd.prop.7.2#confinement`,
`#random-scale`, `#scale-bins`; the CDL proof of `Prop72Proof.prod_vWeight_le_bin` with its Weyl hypothesis replaced by
the local comparison itself). If `τ_x D_R` (the rooted metric centred at the root `x`) and `D₁` (the environment metric)
satisfy `LocalComparison` at `0` on a set `U ⊇ B̄(0, ρ)` with factor `Λ ∈ [λ, bλ]` and escape cost `m`, and
`64 α^{j₀−1} < m/3`, then the factors with `j ≥ j₀` see only `B(x, ρ)` and are dominated by the bin weights of `D₁`
(radius multipliers `64 → 64b`, `[3/16, 1/4] → [3b/16, 1/4]`, `32 → 32b`, initial scale `R₀ = λ`), and the deterministic
prefix `j < j₀` costs at most `η^{−j₀}` (`η ≤ v_j ≤ 1`):
`∏_{j=1}^N v_j(D_R, x) ≤ η^{−j₀} ∏_{j=1}^N v_j^{(b)}(D₁, 0; λ)`. -/
theorem prod_vWeight_le_bin_of_localComparison (hd0 : 0 < d) {DR D₁ : ContMetric d} {x : Rd d}
    {U : Set (Rd d)} {ρ Λ m : ℝ} (hC : LocalComparison (transl x DR) D₁ U 0 ρ Λ m) [ProperSpace DR.Space]
    [ProperSpace D₁.Space] {α ζ η b lam : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hζ : 0 ≤ ζ) (hη : 0 < η) (hη1 : η ≤ 1)
    (hlam : 0 < lam) (hlo : lam ≤ Λ) (hhi : Λ ≤ b * lam)
    {j₀ : ℕ} (hj₀ : 64 * rScale α 1 ((j₀ : ℤ) - 1) < m / 3) (N : ℕ) :
    ∏ j ∈ Finset.Icc 1 N, vWeight DR α ζ η 1 1 (j : ℤ) x ≤
      η⁻¹ ^ j₀ * ∏ j ∈ Finset.Icc 1 N, vWeight D₁ α ζ η lam b (j : ℤ) 0 := by
  have hfac : ∀ j ∈ Finset.Icc 1 N, vWeight DR α ζ η 1 1 (j : ℤ) x ≤
      (if j < j₀ then η⁻¹ else 1) * vWeight D₁ α ζ η lam b (j : ℤ) 0 := by
    intro j _
    split_ifs with hjj
    · calc vWeight DR α ζ η 1 1 (j : ℤ) x ≤ 1 := vWeight_le_one _ _
        _ = η⁻¹ * η := (inv_mul_cancel₀ hη.ne').symm
        _ ≤ η⁻¹ * vWeight D₁ α ζ η lam b (j : ℤ) 0 :=
          mul_le_mul_of_nonneg_left (eta_le_vWeight hη1 _ _) (inv_nonneg.2 hη.le)
    · rw [one_mul]
      have hjj' : (j₀ : ℤ) ≤ j := by exact_mod_cast not_lt.1 hjj
      have hr := rScale_sub_one_le hα hα1 zero_le_one hjj'
      exact vWeight_le_vWeight_bin_transl hd0 hC hα hα1 hζ hlam hlo hhi (by linarith)
  calc ∏ j ∈ Finset.Icc 1 N, vWeight DR α ζ η 1 1 (j : ℤ) x
      ≤ ∏ j ∈ Finset.Icc 1 N, ((if j < j₀ then η⁻¹ else 1) * vWeight D₁ α ζ η lam b (j : ℤ) 0) :=
        Finset.prod_le_prod₀ (fun j _ => vWeight_nonneg hη.le _ _) hfac
    _ = (∏ j ∈ Finset.Icc 1 N, (if j < j₀ then η⁻¹ else 1)) *
          ∏ j ∈ Finset.Icc 1 N, vWeight D₁ α ζ η lam b (j : ℤ) 0 := Finset.prod_mul_distrib
    _ ≤ η⁻¹ ^ j₀ * ∏ j ∈ Finset.Icc 1 N, vWeight D₁ α ζ η lam b (j : ℤ) 0 :=
        mul_le_mul_of_nonneg_right (Prop72Proof.prod_ite_inv_le hη hη1 j₀ N)
          (Finset.prod_nonneg fun j _ => vWeight_nonneg hη.le _ _)

/-- **The random-scale window** (CD l. 1196–1198, 1211–1212; arithmetic of `cd.prop.7.2#random-scale`): on a
localization `|c| ≤ T`, `J ∈ [T⁻¹, T]` (`T > 0`, `ξ ≥ 0`), the dilation `Λ = e^{−ξc}/J` lies in the deterministic window
`[e^{−ξT}/T, T e^{ξT}]`; this is how the window `[Λ₁, Λ₂]` of `RootedLocalBound` arises from the source's localization. -/
theorem lam_mem_window {ξ T c J : ℝ} (hξ : 0 ≤ ξ) (hT : 0 < T) (hc : |c| ≤ T) (hJ0 : T⁻¹ ≤ J) (hJ1 : J ≤ T) :
    Real.exp (-(ξ * c)) / J ∈ Icc (Real.exp (-(ξ * T)) / T) (T * Real.exp (ξ * T)) := by
  have hJ : 0 < J := lt_of_lt_of_le (inv_pos.2 hT) hJ0
  have hc1 : c ≤ T := (le_abs_self c).trans hc
  have hc2 : -c ≤ T := (neg_le_abs c).trans hc
  constructor
  · rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul (Real.exp_le_exp.2 (by nlinarith [mul_nonneg hξ (sub_nonneg.2 hc1)]))
      ((inv_le_inv₀ hT hJ).2 hJ1) (inv_nonneg.2 hT.le) (Real.exp_pos _).le
  · rw [div_eq_mul_inv, mul_comm T]
    exact mul_le_mul (Real.exp_le_exp.2 (by nlinarith [mul_nonneg hξ (by linarith : (0 : ℝ) ≤ T + c)]))
      ((inv_le_comm₀ hJ hT).2 hJ0) (inv_nonneg.2 hJ.le) (Real.exp_pos _).le

/-- **The bin majorant in `ℝ≥0∞`**: under the hypotheses of `prod_vWeight_le_bin_of_localComparison`, with the
environment metric standing, the `p`-th power of the Borel product of the rooted metric is at most
`η^{−p j₀}` times the `p`-th power of the Borel product of the environment metric at the bin scale `λ`. -/
theorem ofReal_prodPow_le_bin (hd0 : 0 < d) {DR D₁ : ContMetric d} {x : Rd d}
    {U : Set (Rd d)} {ρ Λ m : ℝ} (hC : LocalComparison (transl x DR) D₁ U 0 ρ Λ m) [ProperSpace DR.Space]
    [ProperSpace D₁.Space] {α ζ η b lam p : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hζ : 0 ≤ ζ) (hη : 0 < η) (hη1 : η ≤ 1)
    (hp : 0 ≤ p) (hlam : 0 < lam) (hlo : lam ≤ Λ) (hhi : Λ ≤ b * lam)
    {j₀ : ℕ} (hj₀ : 64 * rScale α 1 ((j₀ : ℤ) - 1) < m / 3) (N : ℕ) :
    ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 N, vWeightM α ζ η 1 1 (j : ℤ) (DR, x)) ^ p) ≤
      ENNReal.ofReal ((η⁻¹ ^ j₀) ^ p) *
        ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 N, vWeightM α ζ η lam b (j : ℤ) (D₁, 0)) ^ p) := by
  have hD₁st : D₁ ∈ standingSet d := ⟨hC.isLength₁, inferInstance⟩
  have hprod1 : 0 ≤ ∏ j ∈ Finset.Icc 1 N, vWeight D₁ α ζ η lam b (j : ℤ) 0 :=
    Finset.prod_nonneg fun _ _ => vWeight_nonneg hη.le _ _
  have hprod0 : 0 ≤ ∏ j ∈ Finset.Icc 1 N, vWeight DR α ζ η 1 1 (j : ℤ) x :=
    Finset.prod_nonneg fun _ _ => vWeight_nonneg hη.le _ _
  have hK0 : 0 ≤ η⁻¹ ^ j₀ := pow_nonneg (inv_nonneg.2 hη.le) _
  calc ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 N, vWeightM α ζ η 1 1 (j : ℤ) (DR, x)) ^ p)
      ≤ ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 N, vWeight DR α ζ η 1 1 (j : ℤ) x) ^ p) :=
        Prop72Proof.ofReal_prodPow_vWeightM_le hη.le hp _ DR x
    _ ≤ ENNReal.ofReal ((η⁻¹ ^ j₀ * ∏ j ∈ Finset.Icc 1 N, vWeight D₁ α ζ η lam b (j : ℤ) 0) ^ p) :=
        ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hprod0
          (prod_vWeight_le_bin_of_localComparison hd0 hC hα hα1 hζ hη hη1 hlam hlo hhi hj₀ N) hp)
    _ = ENNReal.ofReal ((η⁻¹ ^ j₀) ^ p) *
          ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 N, vWeightM α ζ η lam b (j : ℤ) (D₁, 0)) ^ p) := by
        rw [Real.mul_rpow hK0 hprod1, ENNReal.ofReal_mul (Real.rpow_nonneg hK0 _), prod_vWeightM_eq hD₁st]

/-! #### Measurability of localized integrals against a measurable family of measures -/

section Kernel

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The finite kernel `ω ↦ (1 + M_ω(K))⁻¹ · M_ω|_K`. -/
def finKer (M : Ω → Measure (Rd d)) (hMm : Measurable M) (K : Set (Rd d)) (hK : MeasurableSet K) :
    Kernel Ω (Rd d) where
  toFun ω := (1 + M ω K)⁻¹ • (M ω).restrict K
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have hc : Measurable fun ω => M ω K := (Measure.measurable_coe hK).comp hMm
    have hcs : Measurable fun ω => M ω (s ∩ K) := (Measure.measurable_coe (hs.inter hK)).comp hMm
    have e : ∀ ω, ((1 + M ω K)⁻¹ • (M ω).restrict K) s = (1 + M ω K)⁻¹ * M ω (s ∩ K) := fun ω => by
      rw [Measure.smul_apply, Measure.restrict_apply hs, smul_eq_mul]
    simp only [e]
    exact (hc.const_add 1).inv.mul hcs

instance isFiniteKernel_finKer {M : Ω → Measure (Rd d)} {hMm : Measurable M} {K : Set (Rd d)}
    {hK : MeasurableSet K} : IsFiniteKernel (finKer M hMm K hK) := by
  refine ⟨⟨1, ENNReal.one_lt_top, fun ω => ?_⟩⟩
  show ((1 + M ω K)⁻¹ • (M ω).restrict K) univ ≤ 1
  rw [Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter, smul_eq_mul]
  by_cases hM : M ω K = ⊤
  · rw [hM]; simp
  · rw [ENNReal.inv_mul_le_iff (by simp) (by simp [hM]), mul_one]; exact le_add_self

/-- The s-finite kernel `ω ↦ M_ω|_K` where `M_ω(K) < ∞` (and `0` elsewhere). -/
def sfinKer (M : Ω → Measure (Rd d)) (hMm : Measurable M) (K : Set (Rd d)) (hK : MeasurableSet K) :
    Kernel Ω (Rd d) :=
  Kernel.withDensity (finKer M hMm K hK) fun ω _ => if M ω K = ⊤ then 0 else 1 + M ω K

theorem measurable_sfinDens {M : Ω → Measure (Rd d)} (hMm : Measurable M) {K : Set (Rd d)} (hK : MeasurableSet K) :
    Measurable (Function.uncurry fun (ω : Ω) (_ : Rd d) => if M ω K = ⊤ then (0 : ℝ≥0∞) else 1 + M ω K) := by
  have hc : Measurable fun ω => M ω K := (Measure.measurable_coe hK).comp hMm
  show Measurable fun p : Ω × Rd d => if M p.1 K = ⊤ then (0 : ℝ≥0∞) else 1 + M p.1 K
  exact Measurable.ite (measurableSet_eq_fun (hc.comp measurable_fst) measurable_const) measurable_const
    ((hc.comp measurable_fst).const_add 1)

instance isSFiniteKernel_sfinKer {M : Ω → Measure (Rd d)} {hMm : Measurable M} {K : Set (Rd d)}
    {hK : MeasurableSet K} : IsSFiniteKernel (sfinKer M hMm K hK) :=
  Kernel.IsSFiniteKernel.withDensity _ fun ω _ => by
    split_ifs with h
    · exact ENNReal.zero_ne_top
    · exact ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, h⟩

theorem sfinKer_apply {M : Ω → Measure (Rd d)} (hMm : Measurable M) {K : Set (Rd d)} (hK : MeasurableSet K)
    {ω : Ω} (hω : M ω K ≠ ⊤) : sfinKer M hMm K hK ω = (M ω).restrict K := by
  rw [sfinKer, Kernel.withDensity_apply _ (measurable_sfinDens hMm hK)]
  show ((1 + M ω K)⁻¹ • (M ω).restrict K).withDensity (fun _ => if M ω K = ⊤ then 0 else 1 + M ω K) = _
  simp only [hω, ite_false]
  rw [withDensity_const, smul_smul]
  have h1 : (1 + M ω K) ≠ 0 := by simp
  have h2 : (1 + M ω K) ≠ ⊤ := by simp [hω]
  rw [ENNReal.mul_inv_cancel h1 h2, one_smul]

/-- **Measurability of localized integrals** (used for Tonelli in the quantifier closure, CD l. 1232): for a
measurable family `M` of measures, a measurable set `K` with `M_ω(K) < ∞` almost surely, and a jointly measurable
`F ≥ 0`, the function `ω ↦ ∫⁻_K F(x, ω) dM_ω(x)` is a.e.-measurable. No s-finiteness of `ω ↦ M_ω` is assumed (the
restricted family is replaced by the a.s. equal s-finite kernel `sfinKer`). -/
theorem aemeasurable_setLIntegral {P : Measure Ω} {M : Ω → Measure (Rd d)} (hMm : Measurable M)
    {K : Set (Rd d)} (hK : MeasurableSet K) (hfin : ∀ᵐ ω ∂P, M ω K ≠ ∞) {F : Rd d × Ω → ℝ≥0∞}
    (hF : Measurable F) : AEMeasurable (fun ω => ∫⁻ x in K, F (x, ω) ∂(M ω)) P := by
  have hm : Measurable fun ω => ∫⁻ x, F (x, ω) ∂(sfinKer M hMm K hK ω) :=
    Measurable.lintegral_kernel_prod_right (f := fun ω x => F (x, ω)) (hF.comp measurable_swap)
  refine hm.aemeasurable.congr ?_
  filter_upwards [hfin] with ω hω
  rw [sfinKer_apply hMm hK hω]

end Kernel

/-! #### The rooted local bound (interface of GCR-P72-1) -/

section Interface

variable [NeZero d]

/-- **The rooted local bound** for a localization `G ⊆ ℝ^d × Ω` of the set `K` (interface proposed by P72 in GCR-P72-1;
to be delivered by ROOT, using RID's environment sample and R3d's (7.3)). There are a rooted probability space `Ω'`
with laws `ν x` (the rooted law at the root `x`, restricted to the rooted localization), rooted metrics `R x ω'`,
environment samples `S x ω'`, deterministic perturbations `f x` with `|f x| ≤ 1`, and constants such that:
1. **rooted density comparison** (CD l. 1204–1207, node `cd.prop.7.2#rooted-density-comparison`): for every measurable
   functional `Φ ≥ 0` of the root and the metric,
   `E ∫_K 1_G Φ(x, D_ω) dM_ω ≤ A ∫_K E_{ν x}[Φ(x, R x ·)] dx`;
2. **(7.3) on the localized rooted law** (CD l. 1205–1206, R3d with the restriction `J ≤ T` of the localization):
   `E_{ν x}[g(S x ·)] ≤ C E_*[g]` for every measurable `g ≥ 0` on environments, `S x` measurable;
3. **local identity at a localized scale** (CD l. 1180–1198, 1208–1212, RID's identity, `#confinement` data): for
   `ν x`-a.e. `ω'`, both metrics are proper and `τ_x(R x ω')` and `envMetricCrit(S x ω', f x)` satisfy CDL's
   `LocalComparison` at `0` with radius `ρ`, escape cost `m > 0` and a factor `Λ` in the deterministic window
   `[Λ₁, Λ₂] ⊂ (0, ∞)`. -/
def RootedLocalBound (D : DistRd d → ContMetric d) (ξ : ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Dω : Ω → ContMetric d) (M : Ω → Measure (Rd d)) (K : Set (Rd d)) (G : Set (Rd d × Ω)) : Prop :=
  ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (ν : Rd d → Measure Ω') (R : Rd d → Ω' → ContMetric d)
    (S : Rd d → Ω' → Radial.envSpace d) (f : Rd d → C(Rd d, ℝ)) (A C ρ m Λ₁ Λ₂ : ℝ),
    0 < m ∧ 0 < Λ₁ ∧ (∀ x z, |f x z| ≤ 1) ∧
    (∀ Φ : Rd d × ContMetric d → ℝ≥0∞, Measurable Φ →
      ∫⁻ ω, ∫⁻ x in K, G.indicator 1 (x, ω) * Φ (x, Dω ω) ∂(M ω) ∂P ≤
        ENNReal.ofReal A * ∫⁻ x in K, ∫⁻ ω', Φ (x, R x ω') ∂(ν x)) ∧
    (∀ x ∈ K, Measurable (S x) ∧ ∀ g : Radial.envSpace d → ℝ≥0∞, Measurable g →
      ∫⁻ ω', g (S x ω') ∂(ν x) ≤ ENNReal.ofReal C * ∫⁻ e, g e ∂(critLaw d ξ (Field.residualLaw d))) ∧
    (∀ x ∈ K, ∀ᵐ ω' ∂(ν x), ProperSpace (R x ω').Space ∧
      ProperSpace (P72Local.envMetricCrit D (Real.sqrt (2 * d)) ξ (S x ω') (f x)).Space ∧
      ∃ Λ ∈ Icc Λ₁ Λ₂, ∃ U : Set (Rd d), LocalComparison (transl x (R x ω'))
        (P72Local.envMetricCrit D (Real.sqrt (2 * d)) ξ (S x ω') (f x)) U 0 ρ Λ m)

/-! #### The localized moment (`cd.prop.7.2#localized-moment`) -/

/-- **The localized moment** (CD l. 1204–1230; content of node `cd.prop.7.2#localized-moment`): let the parameters
`α ζ η q b` carry the moment bound (5.2) of Proposition 5.1 for deterministic `R₀ > 0` and deterministic `f` with
`|f| ≤ 1` (`hbound`, as produced by `exists_params_of_prop51InputCrit`), let `envMetricCrit` be measurable in the
environment (`hEm`, R12a), let `Dω` be measurable and almost surely standing, and let `G` be a measurable localization of
a set `K` of finite volume, `M_ω(K) < ∞` almost surely, carrying the rooted local bound `RootedLocalBound`. Then the
localized `N`-th integrals are a.e.-measurable with expectation at most `A α^{qN}` for one finite `A` and every `N ≥ 1`.

Proof: on the standing event the weights are the Borel weights `vWeightM`; the rooted density comparison moves the
localized expectation to the rooted laws; at a rooted sample the factor `Λ ∈ [Λ₁, Λ₂]` lies in a bin
`[Λ₁ b^i, Λ₁ b^{i+1}]`, `i ≤ I`, and `ofReal_prodPow_le_bin` bounds the rooted product by `η^{−p j₀}` times the sum over
the `I + 1` bins of the bin products of the environment metric; (7.3) moves the environment sample to `P_*`, and (5.2)
at `R₀ = Λ₁ b^i` bounds each bin by `C₅ α^{qN}`. -/
theorem localizedMoment_of_rootedLocalBound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D : DistRd d → ContMetric d} {Dω : Ω → ContMetric d} {M : Ω → Measure (Rd d)} {ξ p α ζ η q C₅ b : ℝ}
    (hp0 : 0 < p) (hα : 0 < α) (hα1 : α < 1) (hζ : 0 ≤ ζ) (hη : 0 < η) (hη1 : η ≤ 1) (hb : 1 < b)
    (hbound : ∀ n : ℕ, 1 ≤ n → ∀ R₀ : ℝ, 0 < R₀ → ∀ f : C(Rd d, ℝ), (∀ z, |f z| ≤ 1) →
      ∫⁻ e, ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 n,
          vWeight (P72Local.envMetricCrit D (Real.sqrt (2 * d)) ξ e f) α ζ η R₀ b (j : ℤ) 0) ^ p)
        ∂(critLaw d ξ (Field.residualLaw d)) ≤ ENNReal.ofReal (C₅ * α ^ (q * n)))
    (hEm : ∀ f : C(Rd d, ℝ), Measurable fun e => P72Local.envMetricCrit D (Real.sqrt (2 * d)) ξ e f)
    (hMm : Measurable M) (hDm : Measurable Dω) (hst : ∀ᵐ ω ∂P, Dω ω ∈ standingSet d)
    {K : Set (Rd d)} (hKm : MeasurableSet K) (hKfin : volume K ≠ ∞) (hfin : ∀ᵐ ω ∂P, M ω K ≠ ∞)
    {G : Set (Rd d × Ω)} (hGm : MeasurableSet G) (hloc : RootedLocalBound D ξ P Dω M K G) :
    ∃ A : ℝ≥0∞, A ≠ ∞ ∧ ∀ N : ℕ, 1 ≤ N →
      AEMeasurable (fun ω => ∫⁻ x in K, G.indicator 1 (x, ω) *
        ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 N, vWeight (Dω ω) α ζ η 1 1 (j : ℤ) x) ^ p) ∂(M ω)) P ∧
      ∫⁻ ω, ∫⁻ x in K, G.indicator 1 (x, ω) *
        ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 N, vWeight (Dω ω) α ζ η 1 1 (j : ℤ) x) ^ p) ∂(M ω) ∂P ≤
        A * ENNReal.ofReal (α ^ (q * (N : ℝ))) := by
  have hd0 : 0 < d := Nat.pos_of_neZero d
  obtain ⟨Ω', _, ν, R, S, f, A, C, ρ, m, Λ₁, Λ₂, hm, hΛ₁, hf, hcmp, hS, hR⟩ := hloc
  obtain ⟨j₀, hj₀⟩ := exists_j0_of_pos hα1 hm
  obtain ⟨I, hI⟩ := exists_numBins_of_lt (Λ₂ := Λ₂) hb hΛ₁
  set B : ℝ≥0∞ := ENNReal.ofReal ((η⁻¹ ^ j₀) ^ p) with hBdef
  set A' : ℝ≥0∞ := ENNReal.ofReal A * (volume K * (B * (ENNReal.ofReal C *
    (((I + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (max C₅ 0))))) with hA'def
  have hA' : A' ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hKfin
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top))))
  refine ⟨A', hA', fun N hN => ?_⟩
  -- the Borel integrand
  set Φ : Rd d × ContMetric d → ℝ≥0∞ := fun z =>
    ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 N, vWeightM α ζ η 1 1 (j : ℤ) (z.2, z.1)) ^ p) with hΦdef
  have hΦ : Measurable Φ :=
    (measurable_prodPow_vWeightM hd0 α ζ η 1 1 p (Finset.Icc 1 N)).comp measurable_swap
  -- the a.s. identification of the weights with the Borel weights
  have heq : (fun ω => ∫⁻ x in K, G.indicator 1 (x, ω) * ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 N,
      vWeight (Dω ω) α ζ η 1 1 (j : ℤ) x) ^ p) ∂(M ω)) =ᵐ[P]
      fun ω => ∫⁻ x in K, G.indicator 1 (x, ω) * Φ (x, Dω ω) ∂(M ω) := by
    filter_upwards [hst] with ω hω
    refine lintegral_congr fun x => ?_
    simp only [hΦdef, prod_vWeightM_eq hω]
  refine ⟨?_, ?_⟩
  · -- a.e.-measurability
    have hF : Measurable fun z : Rd d × Ω =>
        G.indicator 1 z * Φ (z.1, Dω z.2) :=
      (measurable_one.indicator (hGm)).mul (hΦ.comp (measurable_fst.prodMk (hDm.comp measurable_snd)))
    exact (aemeasurable_setLIntegral hMm hKm hfin hF).congr heq.symm
  · -- the moment bound
    rw [lintegral_congr_ae heq]
    refine (hcmp Φ hΦ).trans ?_
    -- the bound at each root
    have hroot_le : ∀ x ∈ K, ∫⁻ ω', Φ (x, R x ω') ∂(ν x) ≤
        B * (ENNReal.ofReal C * (((I + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (max C₅ 0))) *
          ENNReal.ofReal (α ^ (q * (N : ℝ))) := by
      intro x hx
      obtain ⟨hSm, hS73⟩ := hS x hx
      set g : Radial.envSpace d → ℝ≥0∞ := fun e => ∑ i ∈ Finset.range (I + 1),
        ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 N, vWeightM α ζ η (Λ₁ * b ^ i) b (j : ℤ)
          (P72Local.envMetricCrit D (Real.sqrt (2 * d)) ξ e (f x), 0)) ^ p) with hgdef
      have hgi : ∀ i : ℕ, Measurable fun e : Radial.envSpace d =>
          ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 N, vWeightM α ζ η (Λ₁ * b ^ i) b (j : ℤ)
            (P72Local.envMetricCrit D (Real.sqrt (2 * d)) ξ e (f x), 0)) ^ p) := fun i =>
        (measurable_prodPow_vWeightM hd0 α ζ η (Λ₁ * b ^ i) b p (Finset.Icc 1 N)).comp
          ((hEm (f x)).prodMk measurable_const)
      have hg : Measurable g := Finset.measurable_sum _ fun i _ => hgi i
      -- pointwise bin bound
      have hpt : ∀ᵐ ω' ∂(ν x), Φ (x, R x ω') ≤ B * g (S x ω') := by
        filter_upwards [hR x hx] with ω' hω'
        obtain ⟨hRp, hEp, Λ, hΛ, U, hC⟩ := hω'
        obtain ⟨i, hiI, hi1, hi2⟩ := exists_bin hb hΛ₁ hΛ.1 hΛ.2 hI
        have hlam : 0 < Λ₁ * b ^ i := mul_pos hΛ₁ (pow_pos (by linarith) i)
        have hi2' : Λ ≤ b * (Λ₁ * b ^ i) := by rw [pow_succ] at hi2; linarith
        have h1 := ofReal_prodPow_le_bin hd0 hC hα hα1.le hζ hη hη1 hp0.le hlam hi1 hi2' hj₀ N
        refine h1.trans (mul_le_mul_right ?_ _)
        exact Finset.single_le_sum (f := fun i => ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 N,
          vWeightM α ζ η (Λ₁ * b ^ i) b (j : ℤ)
            (P72Local.envMetricCrit D (Real.sqrt (2 * d)) ξ (S x ω') (f x), 0)) ^ p))
          (fun _ _ => zero_le) (Finset.mem_range.2 (Nat.lt_succ_of_le hiI))
      -- the bin sum under `P_*`
      have hsum : ∫⁻ e, g e ∂(critLaw d ξ (Field.residualLaw d)) ≤
          ((I + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (max C₅ 0) * ENNReal.ofReal (α ^ (q * (N : ℝ)))) := by
        rw [hgdef, lintegral_finsetSum _ fun i _ => hgi i]
        calc ∑ i ∈ Finset.range (I + 1), ∫⁻ e, ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 N,
              vWeightM α ζ η (Λ₁ * b ^ i) b (j : ℤ)
                (P72Local.envMetricCrit D (Real.sqrt (2 * d)) ξ e (f x), 0)) ^ p)
                  ∂(critLaw d ξ (Field.residualLaw d))
            ≤ ∑ i ∈ Finset.range (I + 1), ENNReal.ofReal (max C₅ 0) * ENNReal.ofReal (α ^ (q * (N : ℝ))) := by
              refine Finset.sum_le_sum fun i _ => ?_
              have hlam : 0 < Λ₁ * b ^ i := mul_pos hΛ₁ (pow_pos (by linarith) i)
              calc _ ≤ ∫⁻ e, ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 N, vWeight
                      (P72Local.envMetricCrit D (Real.sqrt (2 * d)) ξ e (f x)) α ζ η (Λ₁ * b ^ i) b
                        (j : ℤ) 0) ^ p) ∂(critLaw d ξ (Field.residualLaw d)) :=
                    lintegral_mono fun e => Prop72Proof.ofReal_prodPow_vWeightM_le hη.le hp0.le _ _ _
                _ ≤ ENNReal.ofReal (C₅ * α ^ (q * N)) := hbound N hN _ hlam (f x) (hf x)
                _ ≤ ENNReal.ofReal (max C₅ 0) * ENNReal.ofReal (α ^ (q * (N : ℝ))) := by
                    rw [← ENNReal.ofReal_mul (le_max_right _ _)]
                    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _)
                      (Real.rpow_nonneg hα.le _))
          _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      calc ∫⁻ ω', Φ (x, R x ω') ∂(ν x) ≤ ∫⁻ ω', B * g (S x ω') ∂(ν x) := lintegral_mono_ae hpt
        _ = B * ∫⁻ ω', g (S x ω') ∂(ν x) := lintegral_const_mul _ (hg.comp hSm)
        _ ≤ B * (ENNReal.ofReal C * ∫⁻ e, g e ∂(critLaw d ξ (Field.residualLaw d))) :=
            mul_le_mul_right (hS73 g hg) _
        _ ≤ B * (ENNReal.ofReal C * (((I + 1 : ℕ) : ℝ≥0∞) *
              (ENNReal.ofReal (max C₅ 0) * ENNReal.ofReal (α ^ (q * (N : ℝ)))))) :=
            mul_le_mul_right (mul_le_mul_right hsum _) _
        _ = _ := by ring
    calc ENNReal.ofReal A * ∫⁻ x in K, ∫⁻ ω', Φ (x, R x ω') ∂(ν x)
        ≤ ENNReal.ofReal A * ∫⁻ _ in K, B * (ENNReal.ofReal C * (((I + 1 : ℕ) : ℝ≥0∞) *
            ENNReal.ofReal (max C₅ 0))) * ENNReal.ofReal (α ^ (q * (N : ℝ))) :=
          mul_le_mul_right (setLIntegral_mono measurable_const hroot_le) _
      _ = A' * ENNReal.ofReal (α ^ (q * (N : ℝ))) := by
          rw [setLIntegral_const, hA'def]; ring


end Interface

end CriticalCase.CD.Main.P72

/-! ### The reduction: Proposition 7.2 from Proposition 5.1 and the rooted local bound -/

namespace CriticalCase.CD

open ConformalDimension ConformalDimension.Graph ConformalDimension.Hull ConformalDimension.Rooting HigherDimLQGMetric
open CriticalCase.CD.Radial (critLaw)
open CriticalCase.CD.Main.P72

variable {d : ℕ} [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- **Proposition 7.2 at criticality from Proposition 5.1 and the rooted local bound** (CD l. 1158–1235; the
localized moment `cd.prop.7.2#localized-moment` and the assembly; conditional helper with a distinct name, closes no
node). The headline binders of `Main.prop72_crit_of_prop51` (plan, `ProbeR.lean`), at `Ω : Type`, plus
* `hEm`: the environment metric `envMetricCrit` is measurable in the environment (R12a's measurability fact, the twin of
  CDL's `measurable_envMetric`);
* `hroot`: for every closed ball `B̄(0, k)`, countably many measurable localizations covering it almost surely, each with
  the rooted local bound `P72.RootedLocalBound` (GCR-P72-1).

Proof. Fix `p > d` and the parameters of Proposition 5.1 (`exists_params_of_prop51InputCrit`). For one localization
and `N ≥ 1`: almost surely `D(h̄)` is standing (CR-A), so the weights are the Borel weights `vWeightM`; the rooted density
comparison moves the localized expectation to the rooted laws; at `ν x`-a.e. rooted sample the local comparison with a
factor in `[Λ₁, Λ₂]` and the bin `[Λ₁ b^i, Λ₁ b^{i+1}]` containing it bound the rooted product by `η^{−p j₀}` times the
bin product of the environment metric (`ofReal_prodPow_le_bin`); (7.3) moves the environment sample to `P_*`, and
Proposition 5.1 at `R₀ = Λ₁ b^i` and the deterministic `f x` bounds each of the `I + 1` bins by `C α^{qN}`
(`localizedMoment_of_rootedLocalBound`). The quantifier closure (`ae_productDecay_of_localized`) concludes. -/
theorem Main.prop72_crit_of_prop51_of_rootedLocalBound [IsProbabilityMeasure P] (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D)
    (H51 : ∀ p : ℝ, (d : ℝ) < p → P72Local.Prop51InputCrit d ξ D p)
    (hW : IsWhiteNoise P W) {M : Ω → Measure (Rd d)} (hMm : Measurable M)
    (hM : ∀ᵐ ω ∂P, CriticalCase.Chaos.IsCritLimit d (Real.sqrt (2 * d)) (CriticalCase.Chaos.bandPathFun P W ω) (M ω))
    (hEm : ∀ f : C(Rd d, ℝ), Measurable fun e => P72Local.envMetricCrit D (Real.sqrt (2 * d)) ξ e f)
    (hroot : ∀ k : ℕ, ∃ G : ℕ → Set (Rd d × Ω), (∀ ℓ, MeasurableSet (G ℓ)) ∧
      (∀ᵐ ω ∂P, ∃ ℓ, ∀ x ∈ Metric.closedBall (0 : Rd d) k, (x, ω) ∈ G ℓ) ∧
      ∀ ℓ, P72.RootedLocalBound D ξ P (fun ω => D (ConformalDimension.Chaos.hbar P W ω)) M
        (Metric.closedBall (0 : Rd d) k) (G ℓ)) :
    ∀ p : ℝ, (d : ℝ) < p → ∃ α ζ η : ℝ, ParamsA α ζ η ∧ ∃ q : ℝ, Real.sqrt (2 * d) / ξ < q ∧
      ∀ q₀ : ℝ, Real.sqrt (2 * d) / ξ < q₀ → q₀ < q →
        ∀ᵐ ω ∂P, ProductDecay (D (ConformalDimension.Chaos.hbar P W ω)) (M ω) α ζ η q₀ p := by
  intro p hp
  have hp0 : 0 < p := lt_of_le_of_lt (Nat.cast_nonneg d) hp
  obtain ⟨α, ζ, η, q, C₅, b, hP, hq, hb, hbound⟩ := exists_params_of_prop51InputCrit (H51 p hp)
  have hα := hP.alpha_pos
  have hα1 := hP.alpha_lt_one
  have hη := hP.eta_pos
  have hη1 := hP.eta_lt_one.le
  have hζ := hP.zeta_pos.le
  refine ⟨α, ζ, η, hP, q, hq, fun q₀ _ hq₀q => ?_⟩
  -- the field and its metric
  have hh := ConformalDimension.Chaos.isNormalizedLGF_hbar hd hW
  have hDm : Measurable fun ω => D (ConformalDimension.Chaos.hbar P W ω) := hD.measurable.comp hh.1.measurable
  have hst : ∀ᵐ ω ∂P, D (ConformalDimension.Chaos.hbar P W ω) ∈ standingSet d :=
    (prop11_crit hd hξ hD).2.1 P _ hh.1
  refine ae_productDecay_of_localized hα hα1 hq₀q fun k => ?_
  obtain ⟨G, hGm, hcov, hloc⟩ := hroot k
  refine ⟨G, hcov, fun ℓ => ?_⟩
  have hfin : ∀ᵐ ω ∂P, M ω (Metric.closedBall (0 : Rd d) k) ≠ ∞ := by
    filter_upwards [hM] with ω hω
    have := hω.1
    exact (isCompact_closedBall (0 : Rd d) k).measure_lt_top.ne
  exact localizedMoment_of_rootedLocalBound hp0 hα hα1 hζ hη hη1 hb hbound hEm hMm hDm hst
    Metric.isClosed_closedBall.measurableSet measure_closedBall_lt_top.ne hfin (hGm ℓ) (hloc ℓ)

end CriticalCase.CD
