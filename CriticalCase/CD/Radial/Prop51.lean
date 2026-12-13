import CriticalCase.CD.Radial.FreshStartPlug
import ConformalDimension.Radial.PB12Core

/-!
# R11: Proposition 5.1 at `a = 0` (the rooted product estimate) — packet P-CD-R11

Source: CD = `source/conformal-dimension-2026-11-23.txt`, Proposition 5.1 (statement l. 754–775, proof l. 777–813);
blueprint `blueprint/CD-R.md` §R11; plan `planning/PACKETS-CD.md`, card R11; subcritical template ConformalDimension
`Radial/PB12Main.prop51Input_of`, `PB12Core.core_bound`, `PB12Assembly`, `PB12Points` (twins / reuse).

**Early start** (plan rule D-6, ruling CR16). See the report `planning/reports/P-CD-R11.md`.

**Route.** The subcritical proof with three changes:
* the measure: `P_* = critLaw d ξ (residualLaw d)` instead of `palmLaw`, the clock `tClock ξ 0` through R2d's measurable
  version `Stationary.tC` (CDL's `measurable_tClock_uncurry` needs `0 < a`);
* the decay input: R4's exact (3.10) `lintegral_exp_neg_sum_tClock_le_crit` (landed, `FreshStartPlug`), so `λ = √(2p)`
  and the paper's `β(p) = λ₀(p)/ξ`, no constant;
* the perturbation bound `L_f ≥ 0` is general (`κ = ξ L_f` in the geometry), the multiplier `b ∈ [1, 4/3)` is general,
  and the threshold is explicit: every `K ≥ K_*` works (node `#every-small-alpha`).

The assembly `core_bound_gen` is generic in the measure, the clock, the envelope process and the metric family; the
critical form `prop51_core_crit` takes the envelope geometry, properness, the thin-band bound and the envelope count of
one metric family as hypotheses. The plan-interface form `prop51Input_crit_of_family` derives these from the interface
twins `IsEnvMetricFamilyCrit`, `EnvelopeStatementCrit`, `ThinBandStatementCrit`.

**Interface definitions.** `brownianPart`, `radCorr`, `critCutW`, `envMetricCrit`, `Prop51InputCrit` and the interface
twins are owned by R12a (`CriticalCase/CD/Radial/EnvField.lean`, `Interfaces.lean`, not landed). This file carries
verbatim copies of their plan texts (`planning/drafts/PLAN-CD/ProbeR.lean`) in `CriticalCase.CD.Radial.Prop51.Local`;
when R12a lands, delete that block and import R12a's modules instead (the texts are identical).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

/-! ### Local copies of R12a's definitions (verbatim plan texts; delete when R12a lands) -/

namespace CriticalCase.CD.Radial.Prop51.Local

open ConformalDimension ConformalDimension.Radial ConformalDimension.Graph HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

open Classical in
/-- R12.1: `β(ω) = (w − 2u⁻, g, ϑ)` (junk branch off continuity). Verbatim copy of the plan text (owner R12a). -/
def brownianPart (ξ : ℝ) (ω : envSpace d) : envSpace d :=
  if h : Continuous (fun t => ω.1 t - 2 * min (uClock ξ 0 ω t) 0) then (⟨_, h⟩, ω.2) else ω

variable [NeZero d]

/-- R12.2: the radial correction `P(2u⁻)`. Verbatim copy of the plan text (owner R12a). -/
def radCorr (ξ : ℝ) (ω : envSpace d) (x : Rd d) : ℝ := Field.projP (fun t => 2 * min (uClock ξ 0 ω t) 0) x

open Classical in
/-- R12.2: the critical cut-off weight (junk branch off continuity). Verbatim copy of the plan text (owner R12a). -/
def critCutW (γ ξ : ℝ) (n : ℕ) (ω : envSpace d) : C(Rd d, ℝ) :=
  let F : Rd d → ℝ := fun z =>
    (if z = 0 then γ * Real.log (n + 1) else min (-γ * Real.log ‖z‖ + radCorr ξ ω z) (γ * Real.log (n + 1))) -
      ξ⁻¹ * Real.log (jInt ξ ω 0)
  if h : Continuous F then ⟨F, h⟩ else 0

/-- R12.2: the critical environment metric (monotone limit of the cut-offs). Verbatim copy (owner R12a). -/
def envMetricCrit (D : DistRd d → ContMetric d) (γ ξ : ℝ) (ω : envSpace d) (f : C(Rd d, ℝ)) : ContMetric d :=
  limMetric fun n => D (addFun (Field.envField 0 (brownianPart ξ ω)) (critCutW γ ξ n ω + f))

/-- The critical Proposition 5.1 input (twin of `ConformalDimension.Prop51Input` with `critLaw`, `envMetricCrit`).
Verbatim copy of the plan text (owner R12a). -/
def Prop51InputCrit (d : ℕ) [NeZero d] (ξ : ℝ) (D : DistRd d → ContMetric d) (p : ℝ) : Prop :=
  (∀ f : C(Rd d, ℝ), (∀ z, |f z| ≤ 1) →
    ∀ᵐ e ∂(critLaw d ξ (Field.residualLaw d)), ProperSpace (envMetricCrit D (Real.sqrt (2 * d)) ξ e f).Space) ∧
  ∃ ζ : ℝ, 0 < ζ ∧ ζ < 1 ∧ ∀ α₀ : ℝ, 0 < α₀ → ∃ α : ℝ, 0 < α ∧ α ≤ α₀ ∧ ∃ η : ℝ, 0 < η ∧ η < α ∧
    ∃ q : ℝ, Real.sqrt (2 * d) / ξ < q ∧ ∃ C : ℝ, ∃ b : ℝ, 1 < b ∧
      ∀ n : ℕ, 1 ≤ n → ∀ R₀ : ℝ, 0 < R₀ → ∀ f : C(Rd d, ℝ), (∀ z, |f z| ≤ 1) →
        ∫⁻ e, ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 n,
            vWeight (envMetricCrit D (Real.sqrt (2 * d)) ξ e f) α ζ η R₀ b (j : ℤ) 0) ^ p)
          ∂(critLaw d ξ (Field.residualLaw d)) ≤ ENNReal.ofReal (C * α ^ (q * n))

open Classical in
/-- Verbatim copy of the plan text (owner R12a): Proposition 4.4 (a) at `a = 0`. -/
def EnvelopeCountStatementCrit (d : ℕ) [NeZero d] (ξ γ : ℝ) (L : DistRd d → ContMetric d) : Prop :=
  ∀ ε δ B : ℝ, 0 < ε → 0 < δ → 0 < B →
    ∃ L₀ C : ℝ, 0 < L₀ ∧ 0 ≤ C ∧ ∀ ℓ : ℝ, L₀ ≤ ℓ → ∀ n : ℕ, 1 ≤ n → ∀ v₀ : ℝ,
      critLaw d ξ (Field.residualLaw d)
          {ω | δ * n ≤ ((Finset.Icc 1 n).filter fun j : ℕ =>
            ENNReal.ofReal (Real.exp (ε * ℓ)) < envR L 0 γ ξ ω (v₀ + j * ℓ)).card} ≤
        ENNReal.ofReal (C * Real.exp (-(B * n * ℓ)))

/-- Verbatim copy of the plan text (owner R12a). -/
structure IsCellMarkMetricCrit (d : ℕ) [NeZero d] (ξ γ : ℝ) (L : DistRd d → ContMetric d)
    (D' : envSpace d → ContMetric d) : Prop where
  mark_eq : ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), ∀ t : ℝ,
    Marks.envMark L 0 γ ξ t ω = Marks.cellMark (D' ω) (Marks.envPhase ω) ⌈t - Marks.envPhase ω⌉ (-ξ * ω.1 t)
  isLength : ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), (D' ω).IsLength
  proper : ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), ProperSpace (D' ω).Space

/-- Verbatim copy of the plan text (owner R12a): Proposition 4.4 (b) at `a = 0`. -/
def EnvelopeGeometryStatementCrit (d : ℕ) [NeZero d] (ξ γ : ℝ) (L : DistRd d → ContMetric d) : Prop :=
  ∃ cE : ℝ, 0 ≤ cE ∧ ∀ D' : envSpace d → ContMetric d, IsCellMarkMetricCrit d ξ γ L D' →
    ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), ∀ u : ℝ,
      (∀ q : Rd d, Real.exp (tClock ξ 0 ω u + cE) ≤ ‖q‖ →
        ENNReal.ofReal (jInt ξ ω (tClock ξ 0 ω u)) ≤ envR L 0 γ ξ ω u * ENNReal.ofReal ((D' ω).1 (0, q))) ∧
      (∀ ρ : ℝ, ENNReal.ofReal (jInt ξ ω (tClock ξ 0 ω u)) * envR L 0 γ ξ ω u ≤ ENNReal.ofReal ρ →
        Metric.ball (0 : Rd d) (Real.exp (tClock ξ 0 ω u - cE)) ⊆ Hull.hullClosed (D' ω) 0 ρ)

/-- Verbatim copy of the plan text (owner R12a). -/
def EnvelopeStatementCrit (d : ℕ) [NeZero d] (ξ γ : ℝ) (L : DistRd d → ContMetric d) : Prop :=
  EnvelopeCountStatementCrit d ξ γ L ∧ EnvelopeGeometryStatementCrit d ξ γ L

/-- Verbatim copy of the plan text (owner R12a). -/
structure IsEnvMetricFamilyCrit (d : ℕ) [NeZero d] (ξ γ : ℝ) (L : DistRd d → ContMetric d)
    (D' : envSpace d → ContMetric d) (Dm : envSpace d → C(Rd d, ℝ) → ContMetric d) : Prop
    extends IsCellMarkMetricCrit d ξ γ L D' where
  weyl : ∀ (f : C(Rd d, ℝ)) (c : ℝ), (∀ z, |f z| ≤ c) →
    ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), ∀ x y : Rd d,
      jInt ξ ω 0 * (Dm ω f).1 (x, y) ≤ Real.exp (ξ * c) * (D' ω).1 (x, y) ∧
        (D' ω).1 (x, y) ≤ Real.exp (ξ * c) * (jInt ξ ω 0 * (Dm ω f).1 (x, y))
  isLength_pert : ∀ (f : C(Rd d, ℝ)) (c : ℝ), (∀ z, |f z| ≤ c) →
    ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), (Dm ω f).IsLength
  proper_pert : ∀ (f : C(Rd d, ℝ)) (c : ℝ), (∀ z, |f z| ≤ c) →
    ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), ProperSpace (Dm ω f).Space

open Classical in
/-- Verbatim copy of the plan text (owner R12a): Proposition 4.6 at `a = 0`. -/
def ThinBandStatementCrit (d : ℕ) [NeZero d] (ξ γ : ℝ) (L : DistRd d → ContMetric d) : Prop :=
  ∀ (D' : envSpace d → ContMetric d) (Dm : envSpace d → C(Rd d, ℝ) → ContMetric d),
    IsEnvMetricFamilyCrit d ξ γ L D' Dm →
    ∀ b₁ b₂ C₀ ζ Lf δ B : ℝ, 0 < b₁ → b₁ < b₂ → 0 < C₀ → 0 < ζ → 0 ≤ Lf → 0 < δ → 0 < B →
      ∃ α₁ : ℝ, 0 < α₁ ∧ ∀ α : ℝ, 0 < α → α ≤ α₁ → ∃ C : ℝ, 0 ≤ C ∧
        ∀ n : ℕ, 1 ≤ n → ∀ R₀ : ℝ, 0 < R₀ → ∀ f : C(Rd d, ℝ), (∀ z, |f z| ≤ Lf) →
          critLaw d ξ (Field.residualLaw d)
              {ω | δ * n ≤ ((Finset.range n).filter fun j : ℕ =>
                IsThinBand (Dm ω f) α ζ R₀ b₁ b₂ C₀ (j : ℤ)).card} ≤
            ENNReal.ofReal (C * α ^ (B * n))

end CriticalCase.CD.Radial.Prop51.Local

/-! ### The generic assembly (measure, clock, envelope and metric family arbitrary) -/

namespace CriticalCase.CD.Radial.Prop51

open ConformalDimension ConformalDimension.Radial ConformalDimension.Graph ConformalDimension.Hull HigherDimLQGMetric
open ConformalDimension.Radial.PB12
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- The exterior condition at a good index with a general Weyl exponent `κ < εK` (twin of `PB12.out_cond`, which has
`κ = ξ`): `64 b r_j < e^{ξ u_j⁻ − κ − εK}`. -/
theorem out_cond_gen {ξ ε K b R₀ κ : ℝ} (hξ : 0 < ξ) (hb : 0 < b) (hR₀ : 0 < R₀) (hκ : κ < ε * K) (j : ℕ) :
    64 * b * rScale (Real.exp (-K)) R₀ (j : ℤ) < Real.exp (ξ * uMinus ξ ε K b R₀ j - κ - ε * K) := by
  rw [xi_mul_uMinus hξ, rScale, rpow_exp_neg]
  simp only [Int.cast_natCast]
  have hpos : 0 < 64 * b * R₀ := by positivity
  have e : Real.exp (Real.log (64 * b * R₀) + 2 * ε * K - j * K - κ - ε * K) =
      64 * b * (R₀ * Real.exp (-(K * j))) * Real.exp (ε * K - κ) := by
    rw [show Real.log (64 * b * R₀) + 2 * ε * K - j * K - κ - ε * K =
      Real.log (64 * b * R₀) + -(K * j) + (ε * K - κ) by ring, Real.exp_add, Real.exp_add, Real.exp_log hpos]
    ring
  rw [e]
  exact lt_mul_of_one_lt_right (by positivity) (Real.one_lt_exp_iff.2 (by linarith))

/-- The interior condition at a good index with a general Weyl exponent `κ < εK` (twin of `PB12.in_cond`):
`e^{κ} e^{ξ u_j⁺} e^{εK} < u_j/2`. -/
theorem in_cond_gen {ξ ε ζ K R₀ κ : ℝ} (hξ : 0 < ξ) (hR₀ : 0 < R₀) (hκ : κ < ε * K) (j : ℕ) :
    Real.exp κ * Real.exp (ξ * uPlus ξ ε ζ K R₀ j) * Real.exp (ε * K) <
      uScale (Real.exp (-K)) ζ R₀ (j : ℤ) / 2 := by
  rw [xi_mul_uPlus hξ, uScale, rpow_exp_neg]
  simp only [Int.cast_natCast]
  have hpos : 0 < R₀ / 2 := by positivity
  have e : Real.exp κ * Real.exp (Real.log (R₀ / 2) + (1 - ζ) * K - 2 * ε * K - j * K) *
      Real.exp (ε * K) = R₀ * Real.exp (-(K * ((j : ℝ) - 1 + ζ))) / 2 * Real.exp (κ - ε * K) := by
    rw [← Real.exp_add, ← Real.exp_add, show κ + (Real.log (R₀ / 2) + (1 - ζ) * K - 2 * ε * K - j * K) +
      ε * K = Real.log (R₀ / 2) + -(K * ((j : ℝ) - 1 + ζ)) + (κ - ε * K) by ring, Real.exp_add, Real.exp_add,
      Real.exp_log hpos]
    ring
  rw [e]
  exact mul_lt_of_lt_one_right (by positivity) (Real.exp_lt_one_iff.2 (by linarith))

/-- **Expectation over one deterministic index set** (CD l. 808–809, node `cd.prop.5.1#deterministic-index-bound`),
generic: for an arbitrary measurable clock `T` with the exact decay form (3.10) and disjoint `[u⁻_j, u⁺_j]` of common
length `ℓ ≥ 0`, `E ∏_{j ∈ G} (A₀ + B₀ e^{−p(T(u⁺_j) − T(u⁻_j))}) ≤ (A₀ + B₀ e^{−λℓ})^{|G|}`. -/
theorem lintegral_prod_le_gen {μ : Measure (envSpace d)} {T : envSpace d → ℝ → ℝ}
    (hT : ∀ u, Measurable fun e => T e u) {p lam A₀ B₀ ℓ : ℝ} (hA₀ : 0 ≤ A₀) (hB₀ : 0 ≤ B₀)
    {uM uP : ℕ → ℝ} (hℓ : ∀ j, uP j - uM j = ℓ) (hdisj : ∀ i j, i < j → uP j ≤ uM i)
    (hdec : ∀ (S : Finset ℕ) (b c : ℕ → ℝ), (∀ i ∈ S, b i ≤ c i) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → c i ≤ b j ∨ c j ≤ b i) →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (-p * ∑ i ∈ S, (T ω (c i) - T ω (b i)))) ∂μ ≤
        ENNReal.ofReal (Real.exp (-(lam * ∑ i ∈ S, (c i - b i)))))
    (hℓ0 : 0 ≤ ℓ) (G : Finset ℕ) :
    ∫⁻ e, ∏ j ∈ G, ENNReal.ofReal (A₀ + B₀ * Real.exp (-p * (T e (uP j) - T e (uM j)))) ∂μ ≤
      ENNReal.ofReal (A₀ + B₀ * Real.exp (-(lam * ℓ))) ^ G.card := by
  set B : ℕ → envSpace d → ℝ≥0∞ :=
    fun j e => ENNReal.ofReal (B₀ * Real.exp (-p * (T e (uP j) - T e (uM j)))) with hBdef
  have hBm : ∀ j, Measurable (B j) := fun j =>
    ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.measurable_exp.comp
      (measurable_const.mul ((hT (uP j)).sub (hT (uM j))))))
  have hsplit : ∀ e (j : ℕ), ENNReal.ofReal (A₀ + B₀ * Real.exp (-p * (T e (uP j) - T e (uM j)))) =
      ENNReal.ofReal A₀ + B j e := fun e j =>
    ENNReal.ofReal_add hA₀ (mul_nonneg hB₀ (Real.exp_pos _).le)
  simp_rw [hsplit]
  have hE : 0 ≤ Real.exp (-(lam * ℓ)) := (Real.exp_pos _).le
  set bb := ENNReal.ofReal (B₀ * Real.exp (-(lam * ℓ))) with hbb
  have hb : ∀ H : Finset ℕ, ∫⁻ e, ∏ j ∈ H, B j e ∂μ ≤ bb ^ H.card := by
    intro H
    have hprod : ∀ e, ∏ j ∈ H, B j e = ENNReal.ofReal (B₀ ^ H.card) *
        ENNReal.ofReal (Real.exp (-p * ∑ j ∈ H, (T e (uP j) - T e (uM j)))) := by
      intro e
      rw [hBdef]
      simp only
      rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ => mul_nonneg hB₀ (Real.exp_pos _).le),
        ← ENNReal.ofReal_mul (pow_nonneg hB₀ _), Finset.prod_mul_distrib, Finset.prod_const,
        ← Real.exp_sum, Finset.mul_sum]
    simp_rw [hprod]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hgap : ∀ i ∈ H, uM i ≤ uP i := fun i _ => by linarith [hℓ i]
    have hdj : ∀ i ∈ H, ∀ j ∈ H, i ≠ j → uP i ≤ uM j ∨ uP j ≤ uM i := fun i _ j _ hij => by
      rcases lt_or_gt_of_ne hij with h | h
      · exact Or.inr (hdisj i j h)
      · exact Or.inl (hdisj j i h)
    calc ENNReal.ofReal (B₀ ^ H.card) *
          ∫⁻ e, ENNReal.ofReal (Real.exp (-p * ∑ j ∈ H, (T e (uP j) - T e (uM j)))) ∂μ
        ≤ ENNReal.ofReal (B₀ ^ H.card) * ENNReal.ofReal (Real.exp (-(lam * ∑ i ∈ H, (uP i - uM i)))) :=
          mul_le_mul_right (hdec H uM uP hgap hdj) _
      _ = bb ^ H.card := by
          simp_rw [hℓ]
          rw [Finset.sum_const, nsmul_eq_mul, hbb, ← ENNReal.ofReal_pow (mul_nonneg hB₀ hE),
            ← ENNReal.ofReal_mul (pow_nonneg hB₀ _), mul_pow, ← Real.exp_nat_mul]
          congr 2
          ring_nf
  refine (lintegral_prod_add_le G hBm _ bb fun H _ => hb H).trans_eq ?_
  rw [hbb, ← ENNReal.ofReal_add hA₀ (mul_nonneg hB₀ hE)]

/-- **Expectation of the sum over index sets** (twin of `PB12.lintegral_sum_prod_le` for an arbitrary measurable clock
`T` and the exact decay form (3.10) of CD, no constant): for disjoint `[u⁻_j, u⁺_j]` of common length `ℓ ≥ 0`,
`E Σ_{|G| = m} ∏_{j ∈ G} (A₀ + B₀ e^{−p(T(u⁺_j) − T(u⁻_j))}) ≤ 2^n (A₀ + B₀ e^{−λℓ})^m`. -/
theorem lintegral_sum_prod_le_gen {μ : Measure (envSpace d)} {T : envSpace d → ℝ → ℝ}
    (hT : ∀ u, Measurable fun e => T e u) {p lam A₀ B₀ ℓ : ℝ} (hA₀ : 0 ≤ A₀) (hB₀ : 0 ≤ B₀)
    {uM uP : ℕ → ℝ} (hℓ : ∀ j, uP j - uM j = ℓ) (hℓ0 : 0 ≤ ℓ) (hdisj : ∀ i j, i < j → uP j ≤ uM i)
    (hdec : ∀ (S : Finset ℕ) (b c : ℕ → ℝ), (∀ i ∈ S, b i ≤ c i) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → c i ≤ b j ∨ c j ≤ b i) →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (-p * ∑ i ∈ S, (T ω (c i) - T ω (b i)))) ∂μ ≤
        ENNReal.ofReal (Real.exp (-(lam * ∑ i ∈ S, (c i - b i)))))
    (n m : ℕ) :
    ∫⁻ e, ∑ G ∈ (Finset.Icc 1 n).powersetCard m, ∏ j ∈ G,
        ENNReal.ofReal (A₀ + B₀ * Real.exp (-p * (T e (uP j) - T e (uM j)))) ∂μ ≤
      2 ^ n * ENNReal.ofReal (A₀ + B₀ * Real.exp (-(lam * ℓ))) ^ m := by
  have hmG : ∀ G : Finset ℕ, Measurable fun e =>
      ∏ j ∈ G, ENNReal.ofReal (A₀ + B₀ * Real.exp (-p * (T e (uP j) - T e (uM j)))) := fun G =>
    Finset.measurable_prod G fun j _ => ENNReal.measurable_ofReal.comp (measurable_const.add (measurable_const.mul
      (Real.measurable_exp.comp (measurable_const.mul ((hT (uP j)).sub (hT (uM j)))))))
  rw [lintegral_finsetSum _ (fun G _ => hmG G)]
  calc ∑ G ∈ (Finset.Icc 1 n).powersetCard m,
        ∫⁻ e, ∏ j ∈ G, ENNReal.ofReal (A₀ + B₀ * Real.exp (-p * (T e (uP j) - T e (uM j)))) ∂μ
      ≤ ∑ G ∈ (Finset.Icc 1 n).powersetCard m, ENNReal.ofReal (A₀ + B₀ * Real.exp (-(lam * ℓ))) ^ m := by
        refine Finset.sum_le_sum fun G hG => ?_
        have hc := (Finset.mem_powersetCard.1 hG).2
        refine (lintegral_prod_le_gen hT hA₀ hB₀ hℓ hdisj hdec hℓ0 G).trans_eq ?_
        rw [hc]
    _ = ((n.choose m : ℕ) : ℝ≥0∞) * ENNReal.ofReal (A₀ + B₀ * Real.exp (-(lam * ℓ))) ^ m := by
        rw [Finset.sum_const, Finset.card_powersetCard, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    _ ≤ 2 ^ n * ENNReal.ofReal (A₀ + B₀ * Real.exp (-(lam * ℓ))) ^ m := by
        refine mul_le_mul_left ?_ _
        exact_mod_cast Nat.choose_le_two_pow n m

open Classical in
/-- **The bad-index count** (blueprint B §B11; CD l. 790–792, node `cd.prop.5.1#good-indices`), generic: the event
that at least `δn` of the indices `1 ≤ j ≤ n` fail `F_*^{(b)}(0, j)` or one of the envelope bounds `R(u_j^±) ≤ e^{εK}`
splits into three counts `≥ δn/3` (`three_counts`): thin bands at `(3b/16, 1/4, 32b)` (`card_not_fStarB`) and
envelope exceedances along the two arithmetic progressions `u_j^∓` (`card_filter_reflect`). -/
theorem measure_badCount_le_gen {ξ : ℝ} {P : Measure (envSpace d)} {Rv : envSpace d → ℝ → ℝ≥0∞}
    {Dm : envSpace d → C(Rd d, ℝ) → ContMetric d} (f : C(Rd d, ℝ)) {K ε ζ δ b CTB CE B : ℝ} (n : ℕ) (R₀ : ℝ)
    (hTB : P {ω | δ / 3 * n ≤ ((Finset.range n).filter fun j : ℕ =>
        IsThinBand (Dm ω f) (Real.exp (-K)) ζ R₀ (3 * b / 16) (1 / 4) (32 * b) (j : ℤ)).card} ≤
      ENNReal.ofReal (CTB * Real.exp (-K) ^ (B * n)))
    (hEnvC : ∀ v₀ : ℝ, P {ω | δ / 3 * n ≤ ((Finset.Icc 1 n).filter fun j : ℕ =>
        ENNReal.ofReal (Real.exp (ε * K)) < Rv ω (v₀ + j * (K / ξ))).card} ≤
      ENNReal.ofReal (CE * Real.exp (-(B * n * K)))) :
    P {ω | δ * n ≤ ((Finset.Icc 1 n).filter fun j : ℕ =>
        ¬(FStarB (Dm ω f) (Real.exp (-K)) ζ R₀ b (j : ℤ) 0 ∧
          Rv ω (uMinus ξ ε K b R₀ j) ≤ ENNReal.ofReal (Real.exp (ε * K)) ∧
          Rv ω (uPlus ξ ε ζ K R₀ j) ≤ ENNReal.ofReal (Real.exp (ε * K)))).card} ≤
      ENNReal.ofReal (CTB * Real.exp (-K) ^ (B * n)) + ENNReal.ofReal (CE * Real.exp (-(B * n * K))) +
        ENNReal.ofReal (CE * Real.exp (-(B * n * K))) := by
  set α : ℝ := Real.exp (-K) with hα_def
  set X : ℝ≥0∞ := ENNReal.ofReal (Real.exp (ε * K)) with hX
  have hα0 : 0 < α := Real.exp_pos _
  set CntTB : Set (envSpace d) := {ω | δ / 3 * n ≤ ((Finset.range n).filter fun j : ℕ =>
      IsThinBand (Dm ω f) α ζ R₀ (3 * b / 16) (1 / 4) (32 * b) (j : ℤ)).card} with hCntTB
  set AM : ℝ := (Real.log (64 * b * R₀) + 2 * ε * K) / ξ with hAM
  set AP : ℝ := (Real.log (R₀ / 2) + (1 - ζ) * K - 2 * ε * K) / ξ with hAP
  set CntM : Set (envSpace d) := {ω | δ / 3 * n ≤ ((Finset.Icc 1 n).filter fun j : ℕ =>
      ENNReal.ofReal (Real.exp (ε * K)) < Rv ω (AM - (n + 1) * (K / ξ) + j * (K / ξ))).card} with hCntM
  set CntP : Set (envSpace d) := {ω | δ / 3 * n ≤ ((Finset.Icc 1 n).filter fun j : ℕ =>
      ENNReal.ofReal (Real.exp (ε * K)) < Rv ω (AP - (n + 1) * (K / ξ) + j * (K / ξ))).card} with hCntP
  have hsub : {ω | δ * n ≤ ((Finset.Icc 1 n).filter fun j : ℕ =>
        ¬(FStarB (Dm ω f) α ζ R₀ b (j : ℤ) 0 ∧ Rv ω (uMinus ξ ε K b R₀ j) ≤ X ∧
          Rv ω (uPlus ξ ε ζ K R₀ j) ≤ X)).card} ⊆ CntTB ∪ CntM ∪ CntP := by
    intro ω hω
    have h3 := three_counts (A := fun j : ℕ => FStarB (Dm ω f) α ζ R₀ b (j : ℤ) 0)
      (B := fun j => Rv ω (uMinus ξ ε K b R₀ j) ≤ X) (C := fun j => Rv ω (uPlus ξ ε ζ K R₀ j) ≤ X) hω
    rcases h3 with h | h | h
    · left; left
      show δ / 3 * n ≤ _
      rw [← card_not_fStarB (Dm ω f) hα0 n]
      linarith
    · left; right
      show δ / 3 * n ≤ _
      rw [← card_filter_reflect n (fun x => ENNReal.ofReal (Real.exp (ε * K)) < Rv ω x) AM (K / ξ)]
      have e : ((Finset.Icc 1 n).filter fun j : ℕ => ¬Rv ω (uMinus ξ ε K b R₀ j) ≤ X) =
          (Finset.Icc 1 n).filter fun j : ℕ => ENNReal.ofReal (Real.exp (ε * K)) < Rv ω (AM - j * (K / ξ)) :=
        Finset.filter_congr fun j _ => by rw [not_le]; rfl
      rw [e] at h
      linarith
    · right
      show δ / 3 * n ≤ _
      rw [← card_filter_reflect n (fun x => ENNReal.ofReal (Real.exp (ε * K)) < Rv ω x) AP (K / ξ)]
      have e : ((Finset.Icc 1 n).filter fun j : ℕ => ¬Rv ω (uPlus ξ ε ζ K R₀ j) ≤ X) =
          (Finset.Icc 1 n).filter fun j : ℕ => ENNReal.ofReal (Real.exp (ε * K)) < Rv ω (AP - j * (K / ξ)) :=
        Finset.filter_congr fun j _ => by rw [not_le]; rfl
      rw [e] at h
      linarith
  calc _ ≤ P (CntTB ∪ CntM ∪ CntP) := measure_mono hsub
    _ ≤ P CntTB + P CntM + P CntP :=
        (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
    _ ≤ _ := add_le_add (add_le_add hTB (hEnvC _)) (hEnvC _)

open Classical in
/-- **The rooted product estimate at one scale ratio `α = e^{−K}`**, generic (twin of `PB12.core_bound`): for an
arbitrary measure `P`, measurable clock `T`, envelope process `Rv`, metric family `Dm` and set of perturbations `Fs`,
from the envelope geometry with Weyl exponent `κ` (`P`-a.s., every `f ∈ Fs`), properness, the exact decay (3.10) with
rate `λ`, the thin-band bound at `(3b/16, 1/4, 32b)` and the envelope count at spacing `K/ξ`, and the parameter
conditions `κ < εK`, `ℓ ≥ 0`, `2^p η^p + 2^p c₁^p e^{−λℓ} ≤ C₆ e^{−θK}` (`c₁ = 128 e^{2c_E}`),
`2C₆ ≤ e^{(θ(1−δ) − q)K}`: `E[(∏_{j=1}^n v_j^{(b)}(Dm ω f, 0; R₀))^p] ≤ (C_TB + 2C_E + 1) α^{qn}`. -/
theorem core_bound_gen (hd0 : 0 < d) {ξ : ℝ} (hξ : 0 < ξ) {P : Measure (envSpace d)}
    {T : envSpace d → ℝ → ℝ} (hT : ∀ u, Measurable fun e => T e u) {Rv : envSpace d → ℝ → ℝ≥0∞}
    {Dm : envSpace d → C(Rd d, ℝ) → ContMetric d} {Fs : Set C(Rd d, ℝ)} {cE κ : ℝ}
    (hgeo : ∀ f ∈ Fs, ∀ᵐ ω ∂P, ∀ u : ℝ,
        (∀ q : Rd d, Real.exp (T ω u + cE) ≤ ‖q‖ →
          ENNReal.ofReal (Real.exp (ξ * u)) ≤
            ENNReal.ofReal (Real.exp κ) * Rv ω u * ENNReal.ofReal ((Dm ω f).1 (0, q))) ∧
        (∀ ρ : ℝ, ENNReal.ofReal (Real.exp κ) * ENNReal.ofReal (Real.exp (ξ * u)) * Rv ω u ≤ ENNReal.ofReal ρ →
          Metric.ball (0 : Rd d) (Real.exp (T ω u - cE)) ⊆ Hull.hullClosed (Dm ω f) 0 ρ))
    (hprop : ∀ f ∈ Fs, ∀ᵐ ω ∂P, ProperSpace (Dm ω f).Space)
    {K ε ζ δ b η p q θ C₆ lam CTB CE : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε) (hζ : 0 ≤ ζ) (hδ : 0 ≤ δ)
    (hb : 1 ≤ b) (hη : 0 ≤ η) (hp : 0 ≤ p) (hθ : 0 ≤ θ) (hCTB : 0 ≤ CTB)
    (hCE : 0 ≤ CE) (hκK : κ < ε * K) (hℓ0 : 0 ≤ ellB ξ ε ζ K b)
    (hY : 2 ^ p * η ^ p + 2 ^ p * (128 * Real.exp (2 * cE)) ^ p * Real.exp (-(lam * ellB ξ ε ζ K b)) ≤
      C₆ * Real.exp (-(θ * K)))
    (hC₆ : 1 ≤ C₆) (hKq : 2 * C₆ ≤ Real.exp ((θ * (1 - δ) - q) * K))
    (hdec : ∀ (S : Finset ℕ) (b c : ℕ → ℝ), (∀ i ∈ S, b i ≤ c i) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → c i ≤ b j ∨ c j ≤ b i) →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (-p * ∑ i ∈ S, (T ω (c i) - T ω (b i)))) ∂P ≤
        ENNReal.ofReal (Real.exp (-(lam * ∑ i ∈ S, (c i - b i)))))
    (hTB : ∀ n : ℕ, 1 ≤ n → ∀ R₀ : ℝ, 0 < R₀ → ∀ f ∈ Fs,
      P {ω | δ / 3 * n ≤ ((Finset.range n).filter fun j : ℕ =>
          IsThinBand (Dm ω f) (Real.exp (-K)) ζ R₀ (3 * b / 16) (1 / 4) (32 * b) (j : ℤ)).card} ≤
        ENNReal.ofReal (CTB * Real.exp (-K) ^ ((q + 1) * n)))
    (hEnvC : ∀ n : ℕ, 1 ≤ n → ∀ v₀ : ℝ,
      P {ω | δ / 3 * n ≤ ((Finset.Icc 1 n).filter fun j : ℕ =>
          ENNReal.ofReal (Real.exp (ε * K)) < Rv ω (v₀ + j * (K / ξ))).card} ≤
        ENNReal.ofReal (CE * Real.exp (-((q + 1) * n * K))))
    (n : ℕ) (hn : 1 ≤ n) (R₀ : ℝ) (hR₀ : 0 < R₀) (f : C(Rd d, ℝ)) (hf : f ∈ Fs) :
    ∫⁻ e, ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 n, vWeight (Dm e f) (Real.exp (-K)) ζ η R₀ b (j : ℤ) 0) ^ p) ∂P ≤
      ENNReal.ofReal ((CTB + 2 * CE + 1) * Real.exp (-K) ^ (q * n)) := by
  set α : ℝ := Real.exp (-K) with hα_def
  set uM : ℕ → ℝ := uMinus ξ ε K b R₀ with huM
  set uP : ℕ → ℝ := uPlus ξ ε ζ K R₀ with huP
  set ℓ := ellB ξ ε ζ K b with hℓ
  set m : ℕ := ⌈(1 - δ) * n⌉₊ with hm_def
  set A₀ : ℝ := 2 ^ p * η ^ p with hA₀
  set B₀ : ℝ := 2 ^ p * (128 * Real.exp (2 * cE)) ^ p with hB₀
  set X : ℝ≥0∞ := ENNReal.ofReal (Real.exp (ε * K)) with hX
  have hb0 : 0 < b := by linarith
  have hℓK : ℓ ≤ K / ξ := by
    have hlog : 0 ≤ Real.log (128 * b) := Real.log_nonneg (by linarith)
    exact div_le_div_of_nonneg_right (by nlinarith) hξ.le
  -- the geometry event, of full `P`-measure
  set Geo : Set (envSpace d) := {ω | ProperSpace (Dm ω f).Space ∧ ∀ u : ℝ,
      (∀ q : Rd d, Real.exp (T ω u + cE) ≤ ‖q‖ →
        ENNReal.ofReal (Real.exp (ξ * u)) ≤
          ENNReal.ofReal (Real.exp κ) * Rv ω u * ENNReal.ofReal ((Dm ω f).1 (0, q))) ∧
      (∀ ρ : ℝ, ENNReal.ofReal (Real.exp κ) * ENNReal.ofReal (Real.exp (ξ * u)) * Rv ω u ≤ ENNReal.ofReal ρ →
        Metric.ball (0 : Rd d) (Real.exp (T ω u - cE)) ⊆ Hull.hullClosed (Dm ω f) 0 ρ)} with hGeo_def
  have hGeo : P Geoᶜ = 0 := by
    have h1 : ∀ᵐ ω ∂P, ω ∈ Geo := by
      filter_upwards [hgeo f hf, hprop f hf] with ω h1 h2
      exact ⟨h2, h1⟩
    exact ae_iff.1 h1
  -- the event of many bad indices
  set Cnt : Set (envSpace d) := {ω | δ * n ≤ ((Finset.Icc 1 n).filter fun j : ℕ =>
      ¬(FStarB (Dm ω f) α ζ R₀ b (j : ℤ) 0 ∧ Rv ω (uM j) ≤ X ∧ Rv ω (uP j) ≤ X)).card} with hCnt_def
  -- the sum term
  set S : envSpace d → ℝ≥0∞ := fun e => ∑ G ∈ (Finset.Icc 1 n).powersetCard m, ∏ j ∈ G,
      ENNReal.ofReal (A₀ + B₀ * Real.exp (-p * (T e (uP j) - T e (uM j)))) with hS_def
  have hpt : ∀ e, ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 n, vWeight (Dm e f) α ζ η R₀ b (j : ℤ) 0) ^ p) ≤
      (Geoᶜ ∪ Cnt).indicator 1 e + S e := by
    intro e
    by_cases he : e ∈ Geoᶜ ∪ Cnt
    · rw [indicator_of_mem he, Pi.one_apply]
      refine le_trans ?_ le_self_add
      exact ENNReal.ofReal_le_one.2 (Real.rpow_le_one (Finset.prod_nonneg fun j _ => vWeight_nonneg hη _ _)
        (Finset.prod_le_one₀ (fun j _ => vWeight_nonneg hη _ _) fun j _ => vWeight_le_one _ _) hp)
    · rw [indicator_of_notMem he, zero_add]
      simp only [mem_union, mem_compl_iff, not_or, not_not] at he
      obtain ⟨⟨hP, hge⟩, hc⟩ := he
      have := hP
      have hm : m ≤ ((Finset.Icc 1 n).filter fun j : ℕ => FStarB (Dm e f) α ζ R₀ b (j : ℤ) 0 ∧
          Rv e (uM j) ≤ X ∧ Rv e (uP j) ≤ X).card :=
        ceil_le_card_good (by simp) hc
      exact ofReal_prod_vWeight_rpow_le (uM := uM) (uP := uP) (tM := fun j => T e (uM j))
        (tP := fun j => T e (uP j)) (RM := fun j => Rv e (uM j))
        (RP := fun j => Rv e (uP j)) hd0 hη hp (fun j _ => (hge (uM j)).1) (fun j _ => (hge (uP j)).2)
        (fun j _ => out_cond_gen hξ hb0 hR₀ hκK j) (fun j _ => in_cond_gen hξ hR₀ hκK j) hm
  have hSm : Measurable S := by
    refine Finset.measurable_sum _ fun G _ => Finset.measurable_prod G fun j _ => ?_
    exact ENNReal.measurable_ofReal.comp (measurable_const.add (measurable_const.mul (Real.measurable_exp.comp
      (measurable_const.mul ((hT _).sub (hT _))))))
  have hint : ∫⁻ e, ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 n, vWeight (Dm e f) α ζ η R₀ b (j : ℤ) 0) ^ p) ∂P ≤
      P (Geoᶜ ∪ Cnt) + 2 ^ n * ENNReal.ofReal (A₀ + B₀ * Real.exp (-(lam * ℓ))) ^ m := by
    calc _ ≤ ∫⁻ e, ((Geoᶜ ∪ Cnt).indicator 1 e + S e) ∂P := lintegral_mono hpt
      _ = ∫⁻ e, (Geoᶜ ∪ Cnt).indicator 1 e ∂P + ∫⁻ e, S e ∂P := lintegral_add_right _ hSm
      _ ≤ _ := add_le_add (lintegral_indicator_one_le _)
          (lintegral_sum_prod_le_gen hT (by positivity) (by positivity)
            (fun j => uPlus_sub_uMinus hb0 hR₀ j) hℓ0 (fun i j hij => uPlus_le_uMinus hξ hb0 hR₀ hℓK hK hij)
            hdec n m)
  have hα0 : 0 < α := Real.exp_pos _
  have hnK : 0 ≤ (n : ℝ) * K := by positivity
  have hpow1 : α ^ ((q + 1) * n) ≤ α ^ (q * n) := by
    rw [rpow_exp_neg, rpow_exp_neg]
    exact Real.exp_le_exp.2 (by nlinarith)
  have hpow2 : Real.exp (-((q + 1) * n * K)) ≤ α ^ (q * n) := by
    rw [rpow_exp_neg]
    exact Real.exp_le_exp.2 (by nlinarith)
  have hαq : 0 ≤ α ^ (q * n) := Real.rpow_nonneg hα0.le _
  have hPCnt : P (Geoᶜ ∪ Cnt) ≤ ENNReal.ofReal (CTB * α ^ (q * n)) + ENNReal.ofReal (CE * α ^ (q * n)) +
      ENNReal.ofReal (CE * α ^ (q * n)) := by
    calc P (Geoᶜ ∪ Cnt) ≤ P Geoᶜ + P Cnt := measure_union_le _ _
      _ = P Cnt := by rw [hGeo, zero_add]
      _ ≤ ENNReal.ofReal (CTB * α ^ ((q + 1) * n)) + ENNReal.ofReal (CE * Real.exp (-((q + 1) * n * K))) +
          ENNReal.ofReal (CE * Real.exp (-((q + 1) * n * K))) :=
          measure_badCount_le_gen f n R₀ (hTB n hn R₀ hR₀ f hf) (hEnvC n hn)
      _ ≤ _ := by
          refine add_le_add (add_le_add ?_ ?_) ?_ <;> refine ENNReal.ofReal_le_ofReal ?_
          · exact mul_le_mul_of_nonneg_left hpow1 hCTB
          · exact mul_le_mul_of_nonneg_left hpow2 hCE
          · exact mul_le_mul_of_nonneg_left hpow2 hCE
  have hY0 : 0 ≤ A₀ + B₀ * Real.exp (-(lam * ℓ)) := by positivity
  have hfin : 2 ^ n * ENNReal.ofReal (A₀ + B₀ * Real.exp (-(lam * ℓ))) ^ m ≤
      ENNReal.ofReal (α ^ (q * n)) := by
    have h2 : (2 : ℝ≥0∞) ^ n = ENNReal.ofReal (2 ^ n) := by
      rw [ENNReal.ofReal_pow (by norm_num)]; simp
    rw [← ENNReal.ofReal_pow hY0, h2, ← ENNReal.ofReal_mul (by positivity), rpow_exp_neg]
    exact ENNReal.ofReal_le_ofReal (two_pow_mul_pow_le hY0 hY hC₆ (by positivity) (Nat.le_ceil _)
      (ceil_le_n hδ n) hKq)
  calc _ ≤ P (Geoᶜ ∪ Cnt) + 2 ^ n * ENNReal.ofReal (A₀ + B₀ * Real.exp (-(lam * ℓ))) ^ m := hint
    _ ≤ (ENNReal.ofReal (CTB * α ^ (q * n)) + ENNReal.ofReal (CE * α ^ (q * n)) +
        ENNReal.ofReal (CE * α ^ (q * n))) + ENNReal.ofReal (α ^ (q * n)) := add_le_add hPCnt hfin
    _ = ENNReal.ofReal ((CTB + 2 * CE + 1) * α ^ (q * n)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity)
          (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

/-! ### The critical specialization (`P_* = critLaw`, `a = 0`) -/

section Crit

variable [NeZero d]

open Local

/-- `β(p) = λ₀(p)/ξ = √(2p)/ξ` (CD l. 777; `λ₀(p) = √(2p)` at `a = 0`). -/
def betaP (ξ p : ℝ) : ℝ := Real.sqrt (2 * p) / ξ

/-- `s = γ/ξ = √(2d)/ξ`. -/
def sP (d : ℕ) (ξ : ℝ) : ℝ := Real.sqrt (2 * d) / ξ

/-- `δ = ζ = ε = δ₀ = (1 − s/β(p))/12` (CD l. 777–779 with the subcritical choice of PB12Main). -/
def delta0 (d : ℕ) (ξ p : ℝ) : ℝ := (1 - sP d ξ / betaP ξ p) / 12

/-- `q = (β(p) + 3s)/4 ∈ (s, ϑ)`. -/
def qP (d : ℕ) (ξ p : ℝ) : ℝ := (betaP ξ p + 3 * sP d ξ) / 4

/-- `ϑ₀ = (1 − ζ − 4ε)β(p)` (the paper's `ϑ` is `(1 − δ)ϑ₀`). -/
def thetaP (d : ℕ) (ξ p : ℝ) : ℝ := (1 - delta0 d ξ p - 4 * delta0 d ξ p) * betaP ξ p

omit [NeZero d] in
/-- The exponent facts of the parameter choice: `s < β(p)`, `0 < δ₀ < 1/12`, `ϑ₀ ≤ β(p)`, `s < q < ϑ₀(1 − δ₀)`. -/
theorem params_facts {ξ p : ℝ} (hξ : 0 < ξ) (hp : (d : ℝ) < p) (hd : 1 ≤ d) :
    0 < sP d ξ ∧ sP d ξ < betaP ξ p ∧ 0 < delta0 d ξ p ∧ delta0 d ξ p < 1 / 12 ∧ 0 < thetaP d ξ p ∧
      thetaP d ξ p ≤ betaP ξ p ∧ sP d ξ < qP d ξ p ∧ qP d ξ p < thetaP d ξ p * (1 - delta0 d ξ p) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 < sP d ξ := div_pos (Real.sqrt_pos.2 (by linarith)) hξ
  have hsβ : sP d ξ < betaP ξ p :=
    div_lt_div_of_pos_right (Real.sqrt_lt_sqrt (by linarith) (by linarith)) hξ
  have hβ0 : 0 < betaP ξ p := hs0.trans hsβ
  have hκ1 : sP d ξ / betaP ξ p < 1 := (div_lt_one hβ0).2 hsβ
  have hκ0 : 0 < sP d ξ / betaP ξ p := div_pos hs0 hβ0
  have hδ₀0 : 0 < delta0 d ξ p := by unfold delta0; linarith
  have hδ₀1 : delta0 d ξ p < 1 / 12 := by unfold delta0; linarith
  have h5δ : 0 < 1 - delta0 d ξ p - 4 * delta0 d ξ p := by linarith
  refine ⟨hs0, hsβ, hδ₀0, hδ₀1, mul_pos h5δ hβ0, ?_, ?_, ?_⟩
  · have : betaP ξ p - thetaP d ξ p = 5 * delta0 d ξ p * betaP ξ p := by unfold thetaP; ring
    have : 0 ≤ 5 * delta0 d ξ p * betaP ξ p := by positivity
    linarith
  · unfold qP; linarith
  · have h1 : (1 - 6 * delta0 d ξ p) * betaP ξ p = (betaP ξ p + sP d ξ) / 2 := by
      unfold delta0; field_simp; ring
    have h2 : thetaP d ξ p * (1 - delta0 d ξ p) - (1 - 6 * delta0 d ξ p) * betaP ξ p =
        5 * delta0 d ξ p ^ 2 * betaP ξ p := by unfold thetaP; ring
    have h3 : 0 ≤ 5 * delta0 d ξ p ^ 2 * betaP ξ p := by positivity
    unfold qP; linarith

/-- **Envelope geometry for the perturbed family at `a = 0`** (twin of CDL `EnvelopeGeometryStatement.pert`):
Proposition 4.4 (b) for `D'` and the Weyl comparison of `IsEnvMetricFamilyCrit` give, `P_*`-a.s. for every `u`, with
`J_{t(u)} = e^{ξu} J₀` (R2d's `Stationary.jInt_tClock`): `e^{ξu} ≤ e^{ξc} R(u) Dm_f(0, q)` for `|q| ≥ e^{t(u) + c_E}`,
and `B^E(0, e^{t(u) − c_E}) ⊆ H•_ρ(0; Dm_f)` whenever `e^{ξc} e^{ξu} R(u) ≤ ρ` (`|f| ≤ c`). -/
theorem envelopeGeometry_pert_crit {ξ γ : ℝ} {L : DistRd d → ContMetric d} (hξ : 0 < ξ)
    (hG : EnvelopeGeometryStatementCrit d ξ γ L) {D' : envSpace d → ContMetric d}
    {Dm : envSpace d → C(Rd d, ℝ) → ContMetric d} (hF : IsEnvMetricFamilyCrit d ξ γ L D' Dm) :
    ∃ cE : ℝ, 0 ≤ cE ∧ ∀ (f : C(Rd d, ℝ)) (c : ℝ), (∀ z, |f z| ≤ c) →
      ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), ∀ u : ℝ,
        (∀ q : Rd d, Real.exp (tClock ξ 0 ω u + cE) ≤ ‖q‖ →
          ENNReal.ofReal (Real.exp (ξ * u)) ≤
            ENNReal.ofReal (Real.exp (ξ * c)) * envR L 0 γ ξ ω u * ENNReal.ofReal ((Dm ω f).1 (0, q))) ∧
        (∀ ρ : ℝ, ENNReal.ofReal (Real.exp (ξ * c)) * ENNReal.ofReal (Real.exp (ξ * u)) * envR L 0 γ ξ ω u ≤
            ENNReal.ofReal ρ →
          Metric.ball (0 : Rd d) (Real.exp (tClock ξ 0 ω u - cE)) ⊆ Hull.hullClosed (Dm ω f) 0 ρ) := by
  obtain ⟨cE, hcE, hG'⟩ := hG
  refine ⟨cE, hcE, fun f c hf => ?_⟩
  filter_upwards [hG' D' hF.toIsCellMarkMetricCrit, hF.weyl f c hf,
    (ae_critGood_critLaw (μG := Field.residualLaw d) hξ).2] with ω h1 h2 hω u
  have hJ0 : 0 < jInt ξ ω 0 := jInt_pos_crit hω 0
  have hJt : jInt ξ ω (tClock ξ 0 ω u) = Real.exp (ξ * u) * jInt ξ ω 0 := Stationary.jInt_tClock hξ hω u
  have hJ0ne : ENNReal.ofReal (jInt ξ ω 0) ≠ 0 := (ENNReal.ofReal_pos.2 hJ0).ne'
  set R := envR L 0 γ ξ ω u with hR
  set E := ENNReal.ofReal (Real.exp (ξ * c)) with hE
  obtain ⟨hb1, hb2⟩ := h1 u
  refine ⟨fun q hq => ?_, fun ρ hρ => ?_⟩
  · have key := hb1 q hq
    rw [hJt, ENNReal.ofReal_mul (Real.exp_pos _).le] at key
    have hD'le : ENNReal.ofReal ((D' ω).1 (0, q)) ≤
        ENNReal.ofReal (jInt ξ ω 0) * (E * ENNReal.ofReal ((Dm ω f).1 (0, q))) := by
      rw [hE, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul hJ0.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have := (h2 0 q).2
      nlinarith
    have h3 : ENNReal.ofReal (jInt ξ ω 0) * ENNReal.ofReal (Real.exp (ξ * u)) ≤
        ENNReal.ofReal (jInt ξ ω 0) * (E * R * ENNReal.ofReal ((Dm ω f).1 (0, q))) := by
      calc ENNReal.ofReal (jInt ξ ω 0) * ENNReal.ofReal (Real.exp (ξ * u))
          = ENNReal.ofReal (Real.exp (ξ * u)) * ENNReal.ofReal (jInt ξ ω 0) := mul_comm _ _
        _ ≤ R * ENNReal.ofReal ((D' ω).1 (0, q)) := key
        _ ≤ R * (ENNReal.ofReal (jInt ξ ω 0) * (E * ENNReal.ofReal ((Dm ω f).1 (0, q)))) :=
          mul_le_mul_right hD'le R
        _ = ENNReal.ofReal (jInt ξ ω 0) * (E * R * ENNReal.ofReal ((Dm ω f).1 (0, q))) := by ring
    exact (ENNReal.mul_le_mul_iff_right hJ0ne ENNReal.ofReal_ne_top).1 h3
  · set ρ' := jInt ξ ω 0 * Real.exp (-(ξ * c)) * ρ with hρ'
    have hpos : 0 ≤ jInt ξ ω 0 * Real.exp (-(ξ * c)) := mul_nonneg hJ0.le (Real.exp_pos _).le
    have hJR : ENNReal.ofReal (jInt ξ ω (tClock ξ 0 ω u)) * R ≤ ENNReal.ofReal ρ' := by
      have hEE : ENNReal.ofReal (jInt ξ ω 0 * Real.exp (-(ξ * c))) * E = ENNReal.ofReal (jInt ξ ω 0) := by
        rw [hE, ← ENNReal.ofReal_mul hpos, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      calc ENNReal.ofReal (jInt ξ ω (tClock ξ 0 ω u)) * R
          = ENNReal.ofReal (jInt ξ ω 0) * ENNReal.ofReal (Real.exp (ξ * u)) * R := by
            rw [hJt, mul_comm (Real.exp (ξ * u)), ENNReal.ofReal_mul hJ0.le]
        _ = ENNReal.ofReal (jInt ξ ω 0 * Real.exp (-(ξ * c))) * (E * ENNReal.ofReal (Real.exp (ξ * u)) * R) := by
            rw [← hEE]; ring
        _ ≤ ENNReal.ofReal (jInt ξ ω 0 * Real.exp (-(ξ * c))) * ENNReal.ofReal ρ := mul_le_mul_right hρ _
        _ = ENNReal.ofReal ρ' := by rw [hρ', ← ENNReal.ofReal_mul hpos]
    refine (hb2 ρ' hJR).trans ?_
    have hle : ∀ x z, (Dm ω f).1 (x, z) ≤ (Real.exp (ξ * c) / jInt ξ ω 0) * (D' ω).1 (x, z) := fun x z => by
      rw [div_mul_eq_mul_div, le_div_iff₀ hJ0]
      have := (h2 x z).1
      linarith
    have hsub := Hull.hullClosed_subset_of_le_mul (div_nonneg (Real.exp_pos _).le hJ0.le) hle 0 ρ'
    have hρρ : Real.exp (ξ * c) / jInt ξ ω 0 * ρ' = ρ := by
      rw [hρ']
      field_simp
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rwa [hρρ] at hsub

/-- R4's exact (3.10) under `P_*` in the form used by `core_bound_gen` (clock `Stationary.tC`, equal to `tClock ξ 0`
on `critGood`, which has full `P_*`-measure). -/
theorem decay_tC_crit {ξ : ℝ} (hξ : 0 < ξ) {p : ℝ} (hp : 0 < p) (S : Finset ℕ) (b c : ℕ → ℝ)
    (hbc : ∀ i ∈ S, b i ≤ c i) (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → c i ≤ b j ∨ c j ≤ b i) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-p * ∑ i ∈ S, (Stationary.tC ξ (c i, ω) - Stationary.tC ξ (b i, ω))))
        ∂(critLaw d ξ (Field.residualLaw d)) ≤
      ENNReal.ofReal (Real.exp (-(Real.sqrt (2 * p) * ∑ i ∈ S, (c i - b i)))) := by
  have h := lintegral_exp_neg_sum_tClock_le_crit (μG := Field.residualLaw d) hξ
    Field.isDilationInvariant_residualLaw hp S b c hbc hdisj
  refine le_trans (le_of_eq ?_) h
  refine lintegral_congr_ae ?_
  filter_upwards [(ae_critGood_critLaw (μG := Field.residualLaw d) hξ).2] with ω hω
  simp only [Stationary.tC_of_mem hω]

open Classical in
/-- **The inputs of Proposition 5.1 for one metric family** `Dm` (perturbations `|f| ≤ L_f`) with envelope process `R`
under `P_* = critLaw d ξ (residualLaw d)`:
* `geo`: the envelope geometry (Proposition 4.4 (b), perturbed form at Weyl exponent `ξ L_f`, constant `c_E`);
* `proper`: properness of `Dm ω f`;
* `thinBand`: Proposition 4.6 for the family (every `(b₁, b₂, C₀)`, `ζ`, `δ`, `B`);
* `envCount`: Proposition 4.4 (a) for `R` (every `ε, δ, B`).
For the critical metric family `envMetricCrit` and `R = envR L 0 γ ξ` they follow from the plan interface twins
(`familyInputs_of_interfaces`). -/
structure FamilyInputs (d : ℕ) [NeZero d] (ξ Lf cE : ℝ) (Renv : envSpace d → ℝ → ℝ≥0∞)
    (Dm : envSpace d → C(Rd d, ℝ) → ContMetric d) : Prop where
  geo : ∀ f : C(Rd d, ℝ), (∀ z, |f z| ≤ Lf) → ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), ∀ u : ℝ,
      (∀ q : Rd d, Real.exp (tClock ξ 0 ω u + cE) ≤ ‖q‖ →
        ENNReal.ofReal (Real.exp (ξ * u)) ≤
          ENNReal.ofReal (Real.exp (ξ * Lf)) * Renv ω u * ENNReal.ofReal ((Dm ω f).1 (0, q))) ∧
      (∀ ρ : ℝ, ENNReal.ofReal (Real.exp (ξ * Lf)) * ENNReal.ofReal (Real.exp (ξ * u)) * Renv ω u ≤
          ENNReal.ofReal ρ →
        Metric.ball (0 : Rd d) (Real.exp (tClock ξ 0 ω u - cE)) ⊆ Hull.hullClosed (Dm ω f) 0 ρ)
  proper : ∀ f : C(Rd d, ℝ), (∀ z, |f z| ≤ Lf) →
    ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), ProperSpace (Dm ω f).Space
  thinBand : ∀ b₁ b₂ C₀ ζ δ B : ℝ, 0 < b₁ → b₁ < b₂ → 0 < C₀ → 0 < ζ → 0 < δ → 0 < B →
    ∃ α₁ : ℝ, 0 < α₁ ∧ ∀ α : ℝ, 0 < α → α ≤ α₁ → ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : ℕ, 1 ≤ n → ∀ R₀ : ℝ, 0 < R₀ → ∀ f : C(Rd d, ℝ), (∀ z, |f z| ≤ Lf) →
        critLaw d ξ (Field.residualLaw d)
            {ω | δ * n ≤ ((Finset.range n).filter fun j : ℕ =>
              IsThinBand (Dm ω f) α ζ R₀ b₁ b₂ C₀ (j : ℤ)).card} ≤
          ENNReal.ofReal (C * α ^ (B * n))
  envCount : ∀ ε δ B : ℝ, 0 < ε → 0 < δ → 0 < B →
    ∃ L₀ C : ℝ, 0 < L₀ ∧ 0 ≤ C ∧ ∀ ℓ : ℝ, L₀ ≤ ℓ → ∀ n : ℕ, 1 ≤ n → ∀ v₀ : ℝ,
      critLaw d ξ (Field.residualLaw d)
          {ω | δ * n ≤ ((Finset.Icc 1 n).filter fun j : ℕ =>
            ENNReal.ofReal (Real.exp (ε * ℓ)) < Renv ω (v₀ + j * ℓ)).card} ≤
        ENNReal.ofReal (C * Real.exp (-(B * n * ℓ)))

/-- **Proposition 5.1 at `a = 0`, threshold form** (CD l. 777–813; twin of `PB12Main.prop51Input_of`): for a metric
family `Dm` and an envelope process `R` under `P_*` satisfying the envelope geometry (Proposition 4.4 (b), perturbed
form, Weyl exponent `ξ L_f`), properness, the thin-band bound (Proposition 4.6) and the envelope count (Proposition 4.4
(a)) (`FamilyInputs`), with `ζ = δ₀(p)` and `q = q(p) > s` fixed first: for every multiplier `b ∈ [1, 4/3)` and every `M₀` with
`M₀ p > β(p) + 1` there is `K₀ ≥ 1` such that for every `K ≥ K₀`, with `α = e^{−K}`, `η = α^{M₀}`, (5.2) holds:
`E_*[(∏_{j=1}^n v_j^{(b)})^p] ≤ C α^{qn}` uniformly in `n ≥ 1`, `R₀ > 0` and `|f| ≤ L_f`. -/
theorem prop51_core_crit (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {p : ℝ} (hp : (d : ℝ) < p)
    {Renv : envSpace d → ℝ → ℝ≥0∞} {Dm : envSpace d → C(Rd d, ℝ) → ContMetric d} {Lf cE : ℝ} (hLf : 0 ≤ Lf)
    (H : FamilyInputs d ξ Lf cE Renv Dm)
    {b : ℝ} (hb1 : 1 ≤ b) (hb43 : b < 4 / 3) {M₀ : ℝ} (hM₀p : betaP ξ p + 1 < M₀ * p) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K : ℝ, K₀ ≤ K → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ R₀ : ℝ, 0 < R₀ →
      ∀ f : C(Rd d, ℝ), (∀ z, |f z| ≤ Lf) →
        ∫⁻ e, ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 n,
            vWeight (Dm e f) (Real.exp (-K)) (delta0 d ξ p) (Real.exp (-K) ^ M₀) R₀ b (j : ℤ) 0) ^ p)
          ∂(critLaw d ξ (Field.residualLaw d)) ≤ ENNReal.ofReal (C * Real.exp (-K) ^ (qP d ξ p * n)) := by
  obtain ⟨hgeo, hprop, hTB, hEC⟩ := H
  obtain ⟨hs0, hsβ, hδ₀0, hδ₀1, hθ0, hθβ, hsq, hqθ⟩ := params_facts (d := d) hξ hp (by omega)
  set δ₀ := delta0 d ξ p with hδ₀
  set β' := betaP ξ p with hβ'
  set θ := thetaP d ξ p with hθ
  set q := qP d ξ p with hq
  have hd0 : 0 < d := by omega
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have h5δ : 0 < 1 - δ₀ - 4 * δ₀ := by linarith
  have hb0 : 0 < b := by linarith
  have hq1 : 0 < q + 1 := by linarith
  have hβ0 : 0 < β' := hs0.trans hsβ
  set lam : ℝ := Real.sqrt (2 * p) with hlam
  have hlamβ : lam = β' * ξ := by rw [hβ', betaP, hlam, div_mul_cancel₀ _ hξ.ne']
  -- thin bands (Proposition 4.6) at `(3b/16, 1/4, 32b)`, `ζ = δ₀`, `δ₀/3`, `B = q + 1`
  obtain ⟨α₁, hα₁, hTBα⟩ := hTB (3 * b / 16) (1 / 4) (32 * b) δ₀ (δ₀ / 3) (q + 1) (by positivity) (by linarith)
    (by positivity) hδ₀0 (by positivity) hq1
  -- envelope counts (Proposition 4.4 (a)) with `(δ₀ ξ, δ₀/3, (q + 1) ξ)`
  obtain ⟨L₀, CE, hL₀, hCE, hEnvα⟩ := hEC (δ₀ * ξ) (δ₀ / 3) ((q + 1) * ξ) (by positivity) (by positivity)
    (mul_pos hq1 hξ)
  set c₁ : ℝ := 128 * Real.exp (2 * cE) with hc₁
  set C₆ : ℝ := 2 ^ p * (1 + c₁ ^ p * Real.exp (β' * Real.log (128 * b))) with hC₆
  have hC₆1 : 1 ≤ C₆ := by
    have h2 : (1 : ℝ) ≤ 2 ^ p := Real.one_le_rpow (by norm_num) hp0.le
    have h3 : 0 ≤ c₁ ^ p * Real.exp (β' * Real.log (128 * b)) := by positivity
    calc (1 : ℝ) ≤ 2 ^ p := h2
      _ = 2 ^ p * 1 := (mul_one _).symm
      _ ≤ C₆ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hgap : 0 < θ * (1 - δ₀) - q := by linarith
  refine ⟨max 1 (max (2 * ξ * (Lf + 1) / δ₀) (max ((ξ + Real.log (128 * b)) / (1 - δ₀ - 4 * δ₀))
    (max (ξ * L₀) (max (-Real.log α₁) (Real.log (2 * C₆) / (θ * (1 - δ₀) - q)))))), le_max_left _ _,
    fun K hK => ?_⟩
  have hK1 : 1 ≤ K := (le_max_left _ _).trans hK
  have hKa : 2 * ξ * (Lf + 1) / δ₀ ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans hK
  have hKb : (ξ + Real.log (128 * b)) / (1 - δ₀ - 4 * δ₀) ≤ K :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hK
  have hKc : ξ * L₀ ≤ K :=
    ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hK
  have hKd : -Real.log α₁ ≤ K :=
    (((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans hK
  have hKe : Real.log (2 * C₆) / (θ * (1 - δ₀) - q) ≤ K :=
    (((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans hK
  have hK0 : 0 ≤ K := by linarith
  have hκK : ξ * Lf < δ₀ * K := by
    have := (div_le_iff₀ hδ₀0).1 hKa
    nlinarith
  have hℓ1 : 1 ≤ ellB ξ δ₀ δ₀ K b := by
    unfold ellB
    rw [le_div_iff₀ hξ]
    have := (div_le_iff₀ h5δ).1 hKb
    linarith
  have hKL : L₀ ≤ K / ξ := by
    rw [le_div_iff₀ hξ]; linarith
  have hαα₁ : Real.exp (-K) ≤ α₁ := by
    calc Real.exp (-K) ≤ Real.exp (Real.log α₁) := Real.exp_le_exp.2 (by linarith)
      _ = α₁ := Real.exp_log hα₁
  have hKq : 2 * C₆ ≤ Real.exp ((θ * (1 - δ₀) - q) * K) := by
    calc 2 * C₆ = Real.exp (Real.log (2 * C₆)) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp ((θ * (1 - δ₀) - q) * K) := by
          refine Real.exp_le_exp.2 ?_
          have := (div_le_iff₀ hgap).1 hKe
          linarith
  set α : ℝ := Real.exp (-K) with hα_def
  have hα0 : 0 < α := Real.exp_pos _
  obtain ⟨CTB, hCTB, hTBb⟩ := hTBα α hα0 hαα₁
  refine ⟨CTB + 2 * CE + 1, by positivity, fun n hn R₀ hR₀ f hf => ?_⟩
  -- the envelope counts in the form of `core_bound_gen`
  have hEnvC : ∀ n : ℕ, 1 ≤ n → ∀ v₀ : ℝ,
      critLaw d ξ (Field.residualLaw d) {ω | δ₀ / 3 * n ≤ ((Finset.Icc 1 n).filter fun j : ℕ =>
          ENNReal.ofReal (Real.exp (δ₀ * K)) < Renv ω (v₀ + j * (K / ξ))).card} ≤
        ENNReal.ofReal (CE * Real.exp (-((q + 1) * n * K))) := by
    intro n hn v₀
    have h := hEnvα (K / ξ) hKL n hn v₀
    have e1 : δ₀ * ξ * (K / ξ) = δ₀ * K := by field_simp
    have e2 : (q + 1) * ξ * n * (K / ξ) = (q + 1) * n * K := by field_simp
    rw [e1, e2] at h
    exact h
  -- `2^p η^p + 2^p c₁^p e^{−λℓ} ≤ C₆ e^{−ϑ₀K}`
  have hY : 2 ^ p * (α ^ M₀) ^ p + 2 ^ p * (128 * Real.exp (2 * cE)) ^ p *
      Real.exp (-(lam * ellB ξ δ₀ δ₀ K b)) ≤ C₆ * Real.exp (-(θ * K)) := by
    have hl : lam * ellB ξ δ₀ δ₀ K b = θ * K - β' * Real.log (128 * b) := by
      rw [hlamβ, ellB, hθ, thetaP, ← hδ₀, ← hβ']
      field_simp
      try ring
    have hηp : (α ^ M₀) ^ p ≤ Real.exp (-(θ * K)) := by
      rw [hα_def, rpow_exp_neg, rpow_exp_neg]
      refine Real.exp_le_exp.2 ?_
      have hM : θ ≤ M₀ * p := by linarith
      have : θ * K ≤ K * M₀ * p :=
        calc θ * K ≤ (M₀ * p) * K := mul_le_mul_of_nonneg_right hM hK0
          _ = K * M₀ * p := by ring
      linarith
    have he : Real.exp (-(lam * ellB ξ δ₀ δ₀ K b)) =
        Real.exp (β' * Real.log (128 * b)) * Real.exp (-(θ * K)) := by
      rw [hl, ← Real.exp_add]; ring_nf
    rw [he, hC₆]
    have h2 : (0 : ℝ) ≤ 2 ^ p := by positivity
    calc 2 ^ p * (α ^ M₀) ^ p + 2 ^ p * c₁ ^ p * (Real.exp (β' * Real.log (128 * b)) *
          Real.exp (-(θ * K)))
        ≤ 2 ^ p * Real.exp (-(θ * K)) + 2 ^ p * c₁ ^ p * (Real.exp (β' * Real.log (128 * b)) *
          Real.exp (-(θ * K))) := by gcongr
      _ = 2 ^ p * (1 + c₁ ^ p * Real.exp (β' * Real.log (128 * b))) * Real.exp (-(θ * K)) := by ring
  -- the geometry with the measurable clock `tC`
  have hgeo' : ∀ g ∈ {g : C(Rd d, ℝ) | ∀ z, |g z| ≤ Lf}, ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), ∀ u : ℝ,
      (∀ q : Rd d, Real.exp (Stationary.tC ξ (u, ω) + cE) ≤ ‖q‖ →
        ENNReal.ofReal (Real.exp (ξ * u)) ≤
          ENNReal.ofReal (Real.exp (ξ * Lf)) * Renv ω u * ENNReal.ofReal ((Dm ω g).1 (0, q))) ∧
      (∀ ρ : ℝ, ENNReal.ofReal (Real.exp (ξ * Lf)) * ENNReal.ofReal (Real.exp (ξ * u)) * Renv ω u ≤
          ENNReal.ofReal ρ →
        Metric.ball (0 : Rd d) (Real.exp (Stationary.tC ξ (u, ω) - cE)) ⊆ Hull.hullClosed (Dm ω g) 0 ρ) := by
    intro g hg
    filter_upwards [hgeo g hg, (ae_critGood_critLaw (μG := Field.residualLaw d) hξ).2] with ω h hω u
    simpa only [Stationary.tC_of_mem hω] using h u
  have hT : ∀ u, Measurable fun e : envSpace d => Stationary.tC ξ (u, e) := fun u =>
    (Stationary.measurable_tC hξ).comp (measurable_const.prodMk measurable_id)
  exact core_bound_gen (T := fun e u => Stationary.tC ξ (u, e)) (Rv := Renv)
    (Fs := {g : C(Rd d, ℝ) | ∀ z, |g z| ≤ Lf}) (lam := lam) hd0 hξ hT hgeo' (fun g hg => hprop g hg) hK0
    hδ₀0.le hδ₀0.le hδ₀0.le hb1 (Real.rpow_nonneg hα0.le _) hp0.le hθ0.le hCTB hCE hκK (by linarith) hY hC₆1
    hKq (fun S b c hbc hdj => decay_tC_crit hξ hp0 S b c hbc hdj)
    (fun n hn R₀ hR₀ g hg => hTBb n hn R₀ hR₀ g hg) hEnvC n hn R₀ hR₀ f hf

/-! ### From the plan interface twins; the headline in family form -/

/-- The inputs `FamilyInputs` from the plan interface twins: a metric family tied to the marks
(`IsEnvMetricFamilyCrit`), Proposition 4.4 (`EnvelopeStatementCrit`) and Proposition 4.6 (`ThinBandStatementCrit`) for
the same `L` give, with one constant `c_E`, the inputs of Proposition 5.1 for `Dm` and `R = envR L 0 γ ξ` at every
perturbation bound `L_f ≥ 0`. -/
theorem familyInputs_of_interfaces {ξ γ : ℝ} (hξ : 0 < ξ) {L : DistRd d → ContMetric d}
    {D' : envSpace d → ContMetric d} {Dm : envSpace d → C(Rd d, ℝ) → ContMetric d}
    (hF : IsEnvMetricFamilyCrit d ξ γ L D' Dm) (hEnv : EnvelopeStatementCrit d ξ γ L)
    (hTB : ThinBandStatementCrit d ξ γ L) :
    ∃ cE : ℝ, 0 ≤ cE ∧ ∀ Lf : ℝ, 0 ≤ Lf → FamilyInputs d ξ Lf cE (envR L 0 γ ξ) Dm := by
  obtain ⟨cE, hcE, hgeo⟩ := envelopeGeometry_pert_crit hξ hEnv.2 hF
  exact ⟨cE, hcE, fun Lf hLf => ⟨fun f hf => hgeo f Lf hf, fun f hf => hF.proper_pert f Lf hf,
    fun b₁ b₂ C₀ ζ δ B h1 h2 h3 h4 h5 h6 => hTB D' Dm hF b₁ b₂ C₀ ζ Lf δ B h1 h2 h3 h4 hLf h5 h6, hEnv.1⟩⟩

omit [NeZero d] in
theorem one_lt_p {p : ℝ} (hd : 2 ≤ d) (hp : (d : ℝ) < p) : 1 < p := by
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  linarith

omit [NeZero d] in
/-- `M₀ = β(p) + 2` satisfies `M₀ > 2` and `M₀ p > β(p) + 1`. -/
theorem M0_facts {ξ p : ℝ} (hξ : 0 < ξ) (hp1 : 1 < p) :
    2 < betaP ξ p + 2 ∧ betaP ξ p + 1 < (betaP ξ p + 2) * p := by
  have hβ : 0 < betaP ξ p := div_pos (Real.sqrt_pos.2 (by linarith)) hξ
  constructor
  · linarith
  · nlinarith

/-- **R11 headline, conditional on a metric family** (twin of `PB12Main.prop51Input_of`; distinct name, closes no
node): if the critical metric family `envMetricCrit D √(2d) ξ` is tied to the marks of some `L` with some `D'`
(`IsEnvMetricFamilyCrit`), and Propositions 4.4 and 4.6 hold for that `L` (`EnvelopeStatementCrit`,
`ThinBandStatementCrit`, the R9 and R10 headline conclusions), then `Prop51InputCrit d ξ D p` for every `p > d`. The
properness clause is the family's `proper_pert` at `c = 1`; `b = 5/4`, `M₀ = β(p) + 2`. -/
theorem prop51Input_crit_of_family (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {D L : DistRd d → ContMetric d}
    {D' : envSpace d → ContMetric d}
    (hF : IsEnvMetricFamilyCrit d ξ (Real.sqrt (2 * d)) L D' (envMetricCrit D (Real.sqrt (2 * d)) ξ))
    (hEnv : EnvelopeStatementCrit d ξ (Real.sqrt (2 * d)) L)
    (hTB : ThinBandStatementCrit d ξ (Real.sqrt (2 * d)) L) {p : ℝ} (hp : (d : ℝ) < p) :
    Prop51InputCrit d ξ D p := by
  obtain ⟨cE, -, hI⟩ := familyInputs_of_interfaces hξ hF hEnv hTB
  obtain ⟨-, -, hδ₀0, hδ₀1, -, -, hsq, -⟩ := params_facts (d := d) hξ hp (by omega)
  have hp1 := one_lt_p hd hp
  obtain ⟨hM₀2, hM₀p⟩ := M0_facts hξ hp1
  set M₀ := betaP ξ p + 2 with hM₀
  obtain ⟨K₀, hK₀1, hK⟩ := prop51_core_crit hd hξ hp zero_le_one (hI 1 zero_le_one) (b := 5 / 4) (by norm_num)
    (by norm_num) hM₀p
  refine ⟨fun f hf => hF.proper_pert f 1 hf, delta0 d ξ p, hδ₀0, by linarith, fun α₀ hα₀ => ?_⟩
  set K := max K₀ (-Real.log α₀) with hK_def
  have hKK₀ : K₀ ≤ K := le_max_left _ _
  have hK1 : 1 ≤ K := hK₀1.trans hKK₀
  obtain ⟨C, -, hC⟩ := hK K hKK₀
  refine ⟨Real.exp (-K), Real.exp_pos _, ?_, Real.exp (-K) ^ M₀, Real.rpow_pos_of_pos (Real.exp_pos _) _, ?_,
    qP d ξ p, hsq, C, 5 / 4, by norm_num, fun n hn R₀ hR₀ f hf => hC n hn R₀ hR₀ f hf⟩
  · calc Real.exp (-K) ≤ Real.exp (Real.log α₀) := Real.exp_le_exp.2 (by linarith [le_max_right K₀ (-Real.log α₀)])
      _ = α₀ := Real.exp_log hα₀
  · rw [rpow_exp_neg]
    exact Real.exp_lt_exp.2 (by nlinarith)

/-! ### Node theorems (CD Proposition 5.1 and its proof steps; contracts `cd.prop.5.1*@crit-1`) -/

omit [NeZero d] in
/-- **Node `cd.prop.5.1#parameters`** (contract `cd.prop.5.1#parameters@crit-1`; CD l. 777–789; unconditional,
deterministic). At `a = 0`: `β(p) = λ₀(p)/ξ = √(2p)/ξ > s = √(2d)/ξ` for `p > d`; with `δ = ζ = ε = δ₀(p) ∈ (0, 1/12)`,
`ϑ = (1 − δ)(1 − ζ − 4ε)β(p) > s` and `s < q < ϑ` (`q = (β(p) + 3s)/4`). For every `M₀ > 2` with `M₀ p > β(p) + 1`,
every `L_f ≥ 0` and every multiplier `b ≥ 1` there is `K_* > 0` such that for every `K₀ ≥ K_*` (`α = e^{−K₀}`) and
`R₀ > 0`: `η = α^{M₀} ∈ (0, 1/2)`, `e^{εK₀} > e^{ξ L_f}`, and the deterministic intervals
`I_j = [u_j⁻, u_j⁺] = [(log(64 b r_j) + 2εK₀)/ξ, (log(u_j/2) − 2εK₀)/ξ]` (`r_j = R₀α^j`, `u_j = R₀α^{j−1+ζ}`) have
common length `ℓ = ((1 − ζ − 4ε)K₀ − log(128 b))/ξ ≥ 1` and are pairwise disjoint. -/
theorem prop51_parameters {ξ p : ℝ} (hξ : 0 < ξ) (hd : 1 ≤ d) (hp : (d : ℝ) < p) :
    sP d ξ < betaP ξ p ∧ 0 < delta0 d ξ p ∧ delta0 d ξ p < 1 / 12 ∧
      sP d ξ < (1 - delta0 d ξ p) * thetaP d ξ p ∧ sP d ξ < qP d ξ p ∧
      qP d ξ p < (1 - delta0 d ξ p) * thetaP d ξ p ∧
      ∀ M₀ Lf b : ℝ, 2 < M₀ → betaP ξ p + 1 < M₀ * p → 0 ≤ Lf → 1 ≤ b →
        ∃ Ks : ℝ, 0 < Ks ∧ ∀ K : ℝ, Ks ≤ K → ∀ R₀ : ℝ, 0 < R₀ →
          0 < Real.exp (-K) ^ M₀ ∧ Real.exp (-K) ^ M₀ < 1 / 2 ∧
          Real.exp (ξ * Lf) < Real.exp (delta0 d ξ p * K) ∧
          (∀ j : ℕ, uPlus ξ (delta0 d ξ p) (delta0 d ξ p) K R₀ j - uMinus ξ (delta0 d ξ p) K b R₀ j =
            ellB ξ (delta0 d ξ p) (delta0 d ξ p) K b) ∧
          1 ≤ ellB ξ (delta0 d ξ p) (delta0 d ξ p) K b ∧
          (∀ i j : ℕ, i < j → uPlus ξ (delta0 d ξ p) (delta0 d ξ p) K R₀ j ≤ uMinus ξ (delta0 d ξ p) K b R₀ i) := by
  obtain ⟨hs0, hsβ, hδ₀0, hδ₀1, hθ0, hθβ, hsq, hqθ⟩ := params_facts (d := d) hξ hp hd
  set δ₀ := delta0 d ξ p with hδ₀
  refine ⟨hsβ, hδ₀0, hδ₀1, by nlinarith, hsq, by linarith, fun M₀ Lf b hM₀ _ hLf hb => ?_⟩
  have h5δ : 0 < 1 - δ₀ - 4 * δ₀ := by linarith
  have hb0 : 0 < b := by linarith
  refine ⟨max 1 (max (2 * ξ * (Lf + 1) / δ₀) ((ξ + Real.log (128 * b)) / (1 - δ₀ - 4 * δ₀))),
    lt_of_lt_of_le one_pos (le_max_left _ _), fun K hK R₀ hR₀ => ?_⟩
  have hK1 : 1 ≤ K := (le_max_left _ _).trans hK
  have hKa : 2 * ξ * (Lf + 1) / δ₀ ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans hK
  have hKb : (ξ + Real.log (128 * b)) / (1 - δ₀ - 4 * δ₀) ≤ K :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hK
  have hK0 : 0 ≤ K := by linarith
  have hℓ1 : 1 ≤ ellB ξ δ₀ δ₀ K b := by
    unfold ellB
    rw [le_div_iff₀ hξ]
    have := (div_le_iff₀ h5δ).1 hKb
    linarith
  have hℓK : ellB ξ δ₀ δ₀ K b ≤ K / ξ := by
    have hlog : 0 ≤ Real.log (128 * b) := Real.log_nonneg (by linarith)
    exact div_le_div_of_nonneg_right (by nlinarith) hξ.le
  refine ⟨Real.rpow_pos_of_pos (Real.exp_pos _) _, ?_, ?_, fun j => uPlus_sub_uMinus hb0 hR₀ j, hℓ1,
    fun i j hij => uPlus_le_uMinus hξ hb0 hR₀ hℓK hK0 hij⟩
  · rw [rpow_exp_neg]
    calc Real.exp (-(K * M₀)) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by nlinarith)
      _ < 1 / 2 := by
          rw [Real.exp_neg, inv_eq_one_div]
          exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [Real.exp_one_gt_d9])
  · refine Real.exp_lt_exp.2 ?_
    have := (div_le_iff₀ hδ₀0).1 hKa
    nlinarith

omit [NeZero d] in
/-- **Node `cd.prop.5.1#hull-sandwich`** (contract `cd.prop.5.1#hull-sandwich@crit-1`; CD l. 792–806; unconditional,
pathwise deterministic). For a proper metric `M` (the metric `D_{F+f}` at one sample), an index `j` with
`F_*^{(b)}(0, j)`, the envelope geometry at `u_j⁻` and `u_j⁺` with Weyl exponent `κ` (Proposition 4.4 (b) at the
physical times `t⁻ = t(u_j⁻)`, `t⁺ = t(u_j⁺)`, constant `c_E`), the envelope bounds `R(u_j^±) ≤ e^{εK}` and
`κ < εK` (from `e^{εK₀} > e^{ξ L_f}`): `out₀ H•_{64 b r_j}(0) ≤ e^{t⁻ + c_E}`, `e^{t⁺ − c_E} ≤ in₀ H°_{u_j/2}(0)`, hence
`(v_j^{(b)})^p ≤ 2^p η^p + 2^p (128 e^{2c_E})^p e^{−p(t⁺ − t⁻)}` (the paper's `2^{p−1}(η^p + 128^p e^{−pΔ_j})` with
the Lean envelope constant `c_E` and the convexity constant `2^p`). -/
theorem prop51_hullSandwich (hd0 : 0 < d) {M : ContMetric d} [ProperSpace M.Space]
    {ξ ε ζ K b R₀ κ cE η p tM tP : ℝ} {RM RP : ℝ≥0∞} (hξ : 0 < ξ) (hb : 0 < b) (hR₀ : 0 < R₀)
    (hκ : κ < ε * K) (hη : 0 ≤ η) (hp : 0 ≤ p) (j : ℕ) (hF : FStarB M (Real.exp (-K)) ζ R₀ b (j : ℤ) 0)
    (hb1 : ∀ q : Rd d, Real.exp (tM + cE) ≤ ‖q‖ →
      ENNReal.ofReal (Real.exp (ξ * uMinus ξ ε K b R₀ j)) ≤ ENNReal.ofReal (Real.exp κ) * RM * ENNReal.ofReal (M.1 (0, q)))
    (hb2 : ∀ ρ : ℝ, ENNReal.ofReal (Real.exp κ) * ENNReal.ofReal (Real.exp (ξ * uPlus ξ ε ζ K R₀ j)) * RP ≤
        ENNReal.ofReal ρ → Metric.ball (0 : Rd d) (Real.exp (tP - cE)) ⊆ hullClosed M 0 ρ)
    (hRM : RM ≤ ENNReal.ofReal (Real.exp (ε * K))) (hRP : RP ≤ ENNReal.ofReal (Real.exp (ε * K))) :
    outRad 0 (hullClosed M 0 (64 * b * rScale (Real.exp (-K)) R₀ (j : ℤ))) ≤ Real.exp (tM + cE) ∧
      Real.exp (tP - cE) ≤ inRad 0 (hullOpen M 0 (uScale (Real.exp (-K)) ζ R₀ (j : ℤ) / 2)) ∧
      vWeight M (Real.exp (-K)) ζ η R₀ b (j : ℤ) 0 ^ p ≤
        2 ^ p * η ^ p + 2 ^ p * (128 * Real.exp (2 * cE)) ^ p * Real.exp (-p * (tP - tM)) := by
  have hout := out_cond_gen hξ hb hR₀ hκ j
  have hin := in_cond_gen (ζ := ζ) hξ hR₀ hκ j
  refine ⟨?_, ?_, ?_⟩
  · refine outRad_hullClosed_le hout fun q hq => ?_
    have h1 := (hb1 q hq).trans (mul_le_mul_left (mul_le_mul_right hRM _) _)
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul
      (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)] at h1
    have h2 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      (M.nonneg _ _))).1 h1
    have hpos : 0 < Real.exp κ * Real.exp (ε * K) := mul_pos (Real.exp_pos _) (Real.exp_pos _)
    have e : Real.exp (ξ * uMinus ξ ε K b R₀ j - κ - ε * K) =
        Real.exp (ξ * uMinus ξ ε K b R₀ j) / (Real.exp κ * Real.exp (ε * K)) := by
      rw [← Real.exp_add, ← Real.exp_sub]; ring_nf
    rw [e, div_le_iff₀ hpos]
    linarith
  · refine exp_le_inRad_hullOpen hd0 hin (hb2 _ ?_)
    rw [ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),
      ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact mul_le_mul_right hRP _
  · have hv := vWeight_le_of_good (η := η) hd0 hF hb1 hb2 hRM hRP hout hin
    refine rpow_le_of_le_add_exp (vWeight_nonneg hη _ _) hη (by positivity) hp (hv.trans_eq ?_)
    rw [mul_div_assoc, ← Real.exp_sub, mul_assoc, ← Real.exp_add]
    ring_nf

/-- **Node `cd.prop.5.1#deterministic-index-bound`** (contract `cd.prop.5.1#deterministic-index-bound@crit-1`; CD
l. 808–809; unconditional, from R4's exact (3.10), `FreshStartPlug.lintegral_exp_neg_sum_tClock_le_crit`). For
deterministic, pairwise disjoint intervals `[u_j⁻, u_j⁺]` of common length `ℓ ≥ 0`, `p > 0`, `A₀, B₀ ≥ 0` and every
deterministic finite `G`: `E_* ∏_{j ∈ G} (A₀ + B₀ e^{−pΔ_j}) ≤ (A₀ + B₀ e^{−λ₀(p) ℓ})^{|G|}`, `Δ_j = t(u_j⁺) − t(u_j⁻)`,
`λ₀(p) = √(2p)` (the paper's case: `A₀ = 2^{p−1}η^p`, `B₀ = 2^{p−1}128^p`). -/
theorem prop51_deterministicIndexBound {ξ : ℝ} (hξ : 0 < ξ) {p : ℝ} (hp : 0 < p) {A₀ B₀ ℓ : ℝ}
    (hA₀ : 0 ≤ A₀) (hB₀ : 0 ≤ B₀) {uM uP : ℕ → ℝ} (hℓ : ∀ j, uP j - uM j = ℓ) (hℓ0 : 0 ≤ ℓ)
    (hdisj : ∀ i j, i < j → uP j ≤ uM i) (G : Finset ℕ) :
    ∫⁻ ω, ∏ j ∈ G, ENNReal.ofReal (A₀ + B₀ * Real.exp (-p * (tClock ξ 0 ω (uP j) - tClock ξ 0 ω (uM j))))
        ∂(critLaw d ξ (Field.residualLaw d)) ≤
      ENNReal.ofReal (A₀ + B₀ * Real.exp (-(Real.sqrt (2 * p) * ℓ))) ^ G.card := by
  have hT : ∀ u, Measurable fun e : envSpace d => Stationary.tC ξ (u, e) := fun u =>
    (Stationary.measurable_tC hξ).comp (measurable_const.prodMk measurable_id)
  have h := lintegral_prod_le_gen (μ := critLaw d ξ (Field.residualLaw d)) (T := fun e u => Stationary.tC ξ (u, e))
    hT hA₀ hB₀ hℓ hdisj (fun S b c hbc hdj => decay_tC_crit hξ hp S b c hbc hdj) hℓ0 G
  refine le_trans (le_of_eq ?_) h
  refine lintegral_congr_ae ?_
  filter_upwards [(ae_critGood_critLaw (μG := Field.residualLaw d) hξ).2] with ω hω
  simp only [Stationary.tC_of_mem hω]

omit [NeZero d] in
/-- A common threshold for finitely many upward-closed real conditions. -/
theorem exists_common_of_finset {ι : Type*} (s : Finset ι) {Q : ι → ℝ → Prop}
    (hmono : ∀ i x y, x ≤ y → Q i x → Q i y) (h : ∀ i ∈ s, ∃ x, Q i x) (x₀ : ℝ) :
    ∃ x, x₀ ≤ x ∧ ∀ i ∈ s, Q i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨x₀, le_rfl, by simp⟩
  | insert a s ha ih =>
    obtain ⟨x₁, hx₁⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨x₂, hx₂0, hx₂⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    refine ⟨max x₁ x₂, hx₂0.trans (le_max_right _ _), fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hmono _ _ _ (le_max_left _ _) hx₁
    · exact hmono _ _ _ (le_max_right _ _) (hx₂ i hi)

open Classical in
/-- **Node `cd.prop.5.1#good-indices`** (contract `cd.prop.5.1#good-indices@crit-1`; CD l. 790–792), conditional on the
inputs of one metric family (distinct name; closes no node). With `δ = ζ = ε = δ₀(p)` and a multiplier `b ∈ [1, 4/3)`:
for every `B > 0` there is `K_*` such that for every `K ≥ K_*` (`α = e^{−K}`) there is `C ≥ 0` with, for all `n ≥ 1`,
deterministic `R₀ > 0` and `|f| ≤ L_f`, `P_*[at least δn indices j ≤ n fail F_*^{(b)}(0, j), R(u_j⁻) ≤ e^{εK} or
R(u_j⁺) ≤ e^{εK}] ≤ C α^{Bn}` (the complement of "at least `(1 − δ)n` good indices"). Inputs: Proposition 4.6 at
`(3b/16, 1/4, 32b)` and Proposition 4.4 (a) at spacing `K/ξ` (`FamilyInputs.thinBand`, `.envCount`). -/
theorem goodIndices_crit_of_family {ξ : ℝ} (hξ : 0 < ξ) (hd : 1 ≤ d) {p : ℝ} (hp : (d : ℝ) < p)
    {Renv : envSpace d → ℝ → ℝ≥0∞} {Dm : envSpace d → C(Rd d, ℝ) → ContMetric d} {Lf cE : ℝ}
    (H : FamilyInputs d ξ Lf cE Renv Dm) {b : ℝ} (hb1 : 1 ≤ b) (hb43 : b < 4 / 3) {B : ℝ} (hB : 0 < B) :
    ∃ Ks : ℝ, ∀ K : ℝ, Ks ≤ K → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ R₀ : ℝ, 0 < R₀ →
      ∀ f : C(Rd d, ℝ), (∀ z, |f z| ≤ Lf) →
        critLaw d ξ (Field.residualLaw d) {ω | delta0 d ξ p * n ≤ ((Finset.Icc 1 n).filter fun j : ℕ =>
          ¬(FStarB (Dm ω f) (Real.exp (-K)) (delta0 d ξ p) R₀ b (j : ℤ) 0 ∧
            Renv ω (uMinus ξ (delta0 d ξ p) K b R₀ j) ≤ ENNReal.ofReal (Real.exp (delta0 d ξ p * K)) ∧
            Renv ω (uPlus ξ (delta0 d ξ p) (delta0 d ξ p) K R₀ j) ≤
              ENNReal.ofReal (Real.exp (delta0 d ξ p * K)))).card} ≤
          ENNReal.ofReal (C * Real.exp (-K) ^ (B * n)) := by
  obtain ⟨-, -, hδ₀0, -, -, -, -, -⟩ := params_facts (d := d) hξ hp hd
  set δ₀ := delta0 d ξ p with hδ₀
  have hb0 : 0 < b := by linarith
  obtain ⟨α₁, hα₁, hTBα⟩ := H.thinBand (3 * b / 16) (1 / 4) (32 * b) δ₀ (δ₀ / 3) B (by positivity) (by linarith)
    (by positivity) hδ₀0 (by positivity) hB
  obtain ⟨L₀, CE, hL₀, hCE, hEnvα⟩ := H.envCount (δ₀ * ξ) (δ₀ / 3) (B * ξ) (by positivity) (by positivity)
    (by positivity)
  refine ⟨max (ξ * L₀) (-Real.log α₁), fun K hK => ?_⟩
  have hKL : L₀ ≤ K / ξ := by
    rw [le_div_iff₀ hξ]; linarith [le_max_left (ξ * L₀) (-Real.log α₁)]
  have hαα₁ : Real.exp (-K) ≤ α₁ := by
    calc Real.exp (-K) ≤ Real.exp (Real.log α₁) :=
          Real.exp_le_exp.2 (by linarith [le_max_right (ξ * L₀) (-Real.log α₁)])
      _ = α₁ := Real.exp_log hα₁
  obtain ⟨CTB, hCTB, hTBb⟩ := hTBα (Real.exp (-K)) (Real.exp_pos _) hαα₁
  refine ⟨CTB + 2 * CE, by positivity, fun n hn R₀ hR₀ f hf => ?_⟩
  have hEnvC : ∀ v₀ : ℝ, critLaw d ξ (Field.residualLaw d) {ω | δ₀ / 3 * n ≤ ((Finset.Icc 1 n).filter fun j : ℕ =>
        ENNReal.ofReal (Real.exp (δ₀ * K)) < Renv ω (v₀ + j * (K / ξ))).card} ≤
      ENNReal.ofReal (CE * Real.exp (-(B * n * K))) := by
    intro v₀
    have h := hEnvα (K / ξ) hKL n hn v₀
    have e1 : δ₀ * ξ * (K / ξ) = δ₀ * K := by field_simp
    have e2 : B * ξ * n * (K / ξ) = B * n * K := by field_simp
    rw [e1, e2] at h
    exact h
  refine (measure_badCount_le_gen f n R₀ (hTBb n hn R₀ hR₀ f hf) hEnvC).trans (le_of_eq ?_)
  have e : Real.exp (-(B * n * K)) = Real.exp (-K) ^ (B * n) := by rw [rpow_exp_neg]; ring_nf
  have hα : 0 ≤ Real.exp (-K) ^ (B * n) := Real.rpow_nonneg (Real.exp_pos _).le _
  rw [e, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity)
    (by positivity)]
  congr 1
  ring

/-- **Node `cd.prop.5.1#multiplier-changes`** (contract `cd.prop.5.1#multiplier-changes@crit-1`; CD l. 773–775,
812–813), conditional on the inputs of one metric family (distinct name; closes no node). The changes of the radius
multipliers, the ratio coefficient and the boundary-diameter threshold used downstream are the multipliers `b` of
`vWeight`/`FStarB` (`64 → 64b`, `128 → 128b` in `ℓ`, `[3/16, 1/4] → [3b/16, 1/4]`, `32 → 32b`, `b ∈ [1, 4/3)`): for a
prescribed finite set of them, `ζ = δ₀(p)`, `q = q(p)` and `M₀` unchanged, one threshold `K₀` (the maximum of finitely
many) gives (5.2) with one constant for every change in the set and every `K ≥ K₀`. -/
theorem multiplierChanges_crit_of_family (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {p : ℝ} (hp : (d : ℝ) < p)
    {Renv : envSpace d → ℝ → ℝ≥0∞} {Dm : envSpace d → C(Rd d, ℝ) → ContMetric d} {Lf cE : ℝ} (hLf : 0 ≤ Lf)
    (H : FamilyInputs d ξ Lf cE Renv Dm) {M₀ : ℝ} (hM₀p : betaP ξ p + 1 < M₀ * p) (Bs : Finset ℝ)
    (hBs : ∀ b ∈ Bs, 1 ≤ b ∧ b < 4 / 3) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K : ℝ, K₀ ≤ K → ∃ C : ℝ, 0 ≤ C ∧ ∀ b ∈ Bs, ∀ n : ℕ, 1 ≤ n → ∀ R₀ : ℝ, 0 < R₀ →
      ∀ f : C(Rd d, ℝ), (∀ z, |f z| ≤ Lf) →
        ∫⁻ e, ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 n,
            vWeight (Dm e f) (Real.exp (-K)) (delta0 d ξ p) (Real.exp (-K) ^ M₀) R₀ b (j : ℤ) 0) ^ p)
          ∂(critLaw d ξ (Field.residualLaw d)) ≤ ENNReal.ofReal (C * Real.exp (-K) ^ (qP d ξ p * n)) := by
  obtain ⟨K₀, hK₀1, hK₀⟩ := exists_common_of_finset Bs
    (Q := fun b K₀ => ∀ K : ℝ, K₀ ≤ K → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ R₀ : ℝ, 0 < R₀ →
      ∀ f : C(Rd d, ℝ), (∀ z, |f z| ≤ Lf) →
        ∫⁻ e, ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 n,
            vWeight (Dm e f) (Real.exp (-K)) (delta0 d ξ p) (Real.exp (-K) ^ M₀) R₀ b (j : ℤ) 0) ^ p)
          ∂(critLaw d ξ (Field.residualLaw d)) ≤ ENNReal.ofReal (C * Real.exp (-K) ^ (qP d ξ p * n)))
    (fun b x y hxy h K hK => h K (hxy.trans hK))
    (fun b hb => (prop51_core_crit hd hξ hp hLf H (hBs b hb).1 (hBs b hb).2 hM₀p).imp fun _ h => h.2) 1
  refine ⟨K₀, hK₀1, fun K hK => ?_⟩
  obtain ⟨C, hC0, hC⟩ := exists_common_of_finset Bs
    (Q := fun b C => ∀ n : ℕ, 1 ≤ n → ∀ R₀ : ℝ, 0 < R₀ → ∀ f : C(Rd d, ℝ), (∀ z, |f z| ≤ Lf) →
        ∫⁻ e, ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 n,
            vWeight (Dm e f) (Real.exp (-K)) (delta0 d ξ p) (Real.exp (-K) ^ M₀) R₀ b (j : ℤ) 0) ^ p)
          ∂(critLaw d ξ (Field.residualLaw d)) ≤ ENNReal.ofReal (C * Real.exp (-K) ^ (qP d ξ p * n)))
    (fun b x y hxy h n hn R₀ hR₀ f hf => (h n hn R₀ hR₀ f hf).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hxy (Real.rpow_nonneg (Real.exp_pos _).le _))))
    (fun b hb => (hK₀ b hb K hK).imp fun _ h => h.2) 0
  exact ⟨C, hC0, hC⟩

/-- **Node `cd.prop.5.1#every-small-alpha`** (contract `cd.prop.5.1#every-small-alpha@crit-1`; CD l. 777–813),
conditional on the inputs of one metric family (distinct name; closes no node). There are `ζ ∈ (0, 1)` and `q > s`
(namely `δ₀(p)`, `q(p)`; they depend only on `p, d, ξ`) such that for every `M₀ > 2` with `M₀ p > β(p) + 1` and every
prescribed finite set of multiplier changes there is `α_* ∈ (0, 1)` such that for every `α ∈ (0, α_*)`:
`η = α^{M₀} ∈ (0, 1/2)` and (5.2) `E_*[(∏_{j=1}^n v_j^{(b)})^p] ≤ C α^{qn}` holds with one `C` for every change `b` in
the set, every `n ≥ 1`, deterministic `R₀ > 0` and `|f| ≤ L_f`. -/
theorem everySmallAlpha_crit_of_family (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {p : ℝ} (hp : (d : ℝ) < p)
    {Renv : envSpace d → ℝ → ℝ≥0∞} {Dm : envSpace d → C(Rd d, ℝ) → ContMetric d} {Lf cE : ℝ} (hLf : 0 ≤ Lf)
    (H : FamilyInputs d ξ Lf cE Renv Dm) :
    ∃ ζ q : ℝ, 0 < ζ ∧ ζ < 1 ∧ sP d ξ < q ∧ ∀ M₀ : ℝ, 2 < M₀ → betaP ξ p + 1 < M₀ * p →
      ∀ Bs : Finset ℝ, (∀ b ∈ Bs, 1 ≤ b ∧ b < 4 / 3) →
        ∃ αs : ℝ, 0 < αs ∧ αs < 1 ∧ ∀ α : ℝ, 0 < α → α < αs → 0 < α ^ M₀ ∧ α ^ M₀ < 1 / 2 ∧
          ∃ C : ℝ, 0 ≤ C ∧ ∀ b ∈ Bs, ∀ n : ℕ, 1 ≤ n → ∀ R₀ : ℝ, 0 < R₀ → ∀ f : C(Rd d, ℝ), (∀ z, |f z| ≤ Lf) →
            ∫⁻ e, ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 n, vWeight (Dm e f) α ζ (α ^ M₀) R₀ b (j : ℤ) 0) ^ p)
              ∂(critLaw d ξ (Field.residualLaw d)) ≤ ENNReal.ofReal (C * α ^ (q * n)) := by
  obtain ⟨-, -, hδ₀0, hδ₀1, -, -, hsq, -⟩ := params_facts (d := d) hξ hp (by omega)
  refine ⟨delta0 d ξ p, qP d ξ p, hδ₀0, by linarith, hsq, fun M₀ hM₀ hM₀p Bs hBs => ?_⟩
  obtain ⟨K₀, hK₀1, hK₀⟩ := multiplierChanges_crit_of_family hd hξ hp hLf H hM₀p Bs hBs
  have he1 : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [Real.exp_one_gt_d9])
  refine ⟨Real.exp (-K₀), Real.exp_pos _, Real.exp_lt_one_iff.2 (by linarith), fun α hα hαs => ?_⟩
  have hlog : Real.log α < -K₀ := by
    rw [← Real.log_exp (-K₀)]; exact Real.log_lt_log hα hαs
  have hαK : α = Real.exp (-(-Real.log α)) := by rw [neg_neg, Real.exp_log hα]
  have hα1 : α < 1 := hαs.trans (Real.exp_lt_one_iff.2 (by linarith))
  have hαe : α < Real.exp (-1) := hαs.trans_le (Real.exp_le_exp.2 (by linarith))
  refine ⟨Real.rpow_pos_of_pos hα _, ?_, ?_⟩
  · calc α ^ M₀ ≤ α ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hα hα1.le (by linarith)
      _ = α := Real.rpow_one α
      _ < 1 / 2 := hαe.trans he1
  · obtain ⟨C, hC0, hC⟩ := hK₀ (-Real.log α) (by linarith)
    refine ⟨C, hC0, fun b hb n hn R₀ hR₀ f hf => ?_⟩
    rw [hαK]
    exact hC b hb n hn R₀ hR₀ f hf

/-- **Node `cd.prop.5.1`** (contract `cd.prop.5.1@crit-1`; Proposition 5.1 at `a = 0`, CD l. 754–775), conditional on
the inputs of one metric family (distinct name; closes no node). For every `M₀ > 2` with `M₀ p > β(p) + 1` and every
prescribed finite set of multiplier changes there are `α, ζ ∈ (0, 1)`, `η = α^{M₀} ∈ (0, 1/2)`, `q > s` and `C` such
that (5.2) `E_*[(∏_{j=1}^n v_j^{(b)})^p] ≤ C α^{qn}` holds for every change `b` in the set, every `n ≥ 1`, every
deterministic `R₀ > 0` and every continuous `f` with `|f| ≤ L_f`. -/
theorem prop51_crit_of_family (hd : 2 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {p : ℝ} (hp : (d : ℝ) < p)
    {Renv : envSpace d → ℝ → ℝ≥0∞} {Dm : envSpace d → C(Rd d, ℝ) → ContMetric d} {Lf cE : ℝ} (hLf : 0 ≤ Lf)
    (H : FamilyInputs d ξ Lf cE Renv Dm) (M₀ : ℝ) (hM₀ : 2 < M₀) (hM₀p : betaP ξ p + 1 < M₀ * p)
    (Bs : Finset ℝ) (hBs : ∀ b ∈ Bs, 1 ≤ b ∧ b < 4 / 3) :
    ∃ α ζ η q C : ℝ, 0 < α ∧ α < 1 ∧ 0 < ζ ∧ ζ < 1 ∧ 0 < η ∧ η < 1 / 2 ∧ η = α ^ M₀ ∧ sP d ξ < q ∧
      ∀ b ∈ Bs, ∀ n : ℕ, 1 ≤ n → ∀ R₀ : ℝ, 0 < R₀ → ∀ f : C(Rd d, ℝ), (∀ z, |f z| ≤ Lf) →
        ∫⁻ e, ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 n, vWeight (Dm e f) α ζ η R₀ b (j : ℤ) 0) ^ p)
          ∂(critLaw d ξ (Field.residualLaw d)) ≤ ENNReal.ofReal (C * α ^ (q * n)) := by
  obtain ⟨ζ, q, hζ0, hζ1, hsq, h⟩ := everySmallAlpha_crit_of_family hd hξ hp hLf H
  obtain ⟨αs, hαs0, hαs1, hα⟩ := h M₀ hM₀ hM₀p Bs hBs
  obtain ⟨hη0, hη1, C, -, hC⟩ := hα (αs / 2) (by positivity) (by linarith)
  exact ⟨αs / 2, ζ, (αs / 2) ^ M₀, q, C, by positivity, by linarith, hζ0, hζ1, hη0, hη1, rfl, hsq, hC⟩

end Crit

end CriticalCase.CD.Radial.Prop51
