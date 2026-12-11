import ParameterizedWalk.Revised.S6Sample
import ParameterizedWalk.Paper.S7
import ParameterizedWalk.Paper.S1Admissible

/-!
# §6 of the revised paper: every numbered entry (packet PW2-S6)

Revised paper of 7 Dec 2026 (`source/parameterized-walk-2026-12-07.pdf`), §6 "Joint Convergence of Exit Time and Position",
PDF pp. 38–45: Remark 6.1, Proposition 6.2, Remarks 6.3, 6.4, Proposition 6.5, Lemma 6.6, Corollary 6.7, Lemma 6.8,
Proposition 6.9, Lemma 6.10, Corollary 6.11, Lemma 6.12, named `ParameterizedWalk.Paper.<kind>_6_<n>` (ruling W31).

**The setting of §6** (PDF p. 39), for the ball `B = B_R(x₀)` (the printed `B_1(0)`: `x₀ = 0`, `R = 1`; Remark 6.1 is the
statement for all balls):
* `U`, `D` bounded domains with `B ⋐ U ⋐ D`, `d ≥ 2` (`Revised.S6.Setup d x₀ R U D`);
* `µ` admissible on `D` (Definition 1.3, `definition_1_3`; the declarations `…_of_isAdmissible` read it as the old
  `IsAdmissible`, ruling W38, and the printed forms are derived through `definition_1_3.isAdmissible`, bridge B1);
* tilings `G_n` covering `D` with zero perimeter at `∞`, mesh `→ 0` (`IsTilingSequenceFor`), satisfying the hypotheses of
  one of Theorems 1.8, 1.9, 1.11 (`Section7Conditions`, the same printed conditions as in §7);
* the speed-2 Brownian motion `B` (`startAt z` under the Wiener measure) and "the PCAF `A` with Revuz measure `µ`": every
  `A` with `IsRevuzPCAF D µ A` (ruling W39; its full support is derived, `hasFullSupport_of_isAdmissible`);
  `T = inf{t : B_t ∉ B}` (`exitNN`), `µ_z` the law of `(B_T, A_T)` (`Revised.S6.exitPairLaw`);
* `z^n` the printed start rule in `V_n[B]` for an enumeration `e n` of `V_n` (`Revised.S6.ballStart`, any `e n : V_n → ℕ`;
  for an injective `e n` it is exactly the printed rule, `Revised.S6.ballStart_eq_some_iff`);
* `X^n` the walk reflected off `∞` on `(V̄_n[U], Ē_n[U])` with rate `π(v)/µ(P_v)` (`IsParamWalk (G n) _ U µ`; "the" walk read
  as every walk family, its law being unique, Proposition 2.17; walk families exist for large `n`,
  `section6_exists_walk`);
* `T^n = inf{t ≥ 0 : X^n_t ∈ ∂V_n[B]}` (`hitT (ballBoundary …)`), `S^n = δ_n⌈T^n/δ_n⌉` (`samplingTime`).

The printed equations are `Revised.S6.Eq61`, `Eq62`, `Eq63`, `Eq65`, `Eq612` (`Revised/S6Joint.lean`), `Eq621`, `Eq625`
(`Revised/S6Lebesgue.lean`), `Eq627` (`Revised/S6Sample.lean`); `lim sup = 0` of non-negative quantities is a limit in
`[0, ∞]`, probabilities of possibly non-measurable events are outer measures, and `E_v[·]` is the Bochner integral.

**Remark 6.3, claim (i)** ("it is possible that `X^n_{T^n} = ∞` with positive probability") is open (reports PW2-S6, PW2-R63;
rulings W41, W43): the proved claims are `remark_6_3_proved_part`, the open one is the proposition
`remark_6_3_claim_i_target`; the entry `remark_6_3` (`Paper/S6Remark63.lean`) is the proved claims, with claim (i) stated and
marked unproved in its doc comment.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal ContDiff

open BouRabeeGwynne ReflectedWalk

namespace ParameterizedWalk.Paper

open Revised.S6

variable {d : ℕ}

/-! ## The statements, for a general ball `B_R(x₀)` -/

section Statements

variable (adm : Set (Euc d) → Measure (Euc d) → Prop) (x₀ : Euc d) (R : ℝ)

/-- The statement of **Proposition 6.2** for the ball `B_R(x₀)`, with the admissibility notion `adm` (Definition 1.3 or the
old `IsAdmissible`). -/
def Statement62 : Prop :=
  ∀ (U D : Set (Euc d)) (μ : Measure (Euc d)) (G : ℕ → OrthogonalTiling d) (hG : IsTilingSequenceFor G D)
    (A : BrownianPath d → ℝ≥0 → ℝ≥0) (e : (n : ℕ) → (G n).V → ℕ)
    (𝓧 : (n : ℕ) → ProcessFamily (closedCellsMeeting (G n) U)),
    Setup d x₀ R U D → adm D μ → Section7Conditions G D μ → IsRevuzPCAF D μ A →
    (∀ᶠ n in atTop, IsParamWalk (G n) (hG.locallyFinite n) U μ (𝓧 n)) →
    ∃ (δ : ℕ → ℝ≥0) (dn : ℕ → ℝ), (∀ n, 0 < δ n) ∧ Tendsto δ atTop (𝓝 0) ∧ Tendsto dn atTop (𝓝 0) ∧
      Eq61 G U x₀ R e 𝓧 A δ ∧ Eq62 G U x₀ R 𝓧 δ dn

/-- The statement of **Proposition 6.5** for the ball `B_R(x₀)`. -/
def Statement65 : Prop :=
  ∀ (U D : Set (Euc d)) (μ : Measure (Euc d)) (G : ℕ → OrthogonalTiling d) (hG : IsTilingSequenceFor G D)
    (A : BrownianPath d → ℝ≥0 → ℝ≥0) (e : (n : ℕ) → (G n).V → ℕ)
    (𝓧 : (n : ℕ) → ProcessFamily (closedCellsMeeting (G n) U)),
    Setup d x₀ R U D → adm D μ → Section7Conditions G D μ → IsRevuzPCAF D μ A →
    (∀ᶠ n in atTop, IsParamWalk (G n) (hG.locallyFinite n) U μ (𝓧 n)) →
    ∃ (δ : ℕ → ℝ≥0) (dn : ℕ → ℝ), (∀ n, 0 < δ n) ∧ Tendsto δ atTop (𝓝 0) ∧ Tendsto dn atTop (𝓝 0) ∧
      (∀ g : Euc d → ℝ, ContDiff ℝ ∞ g → ∀ lam : ℝ≥0, Eq63 G U x₀ R e 𝓧 A δ g lam) ∧ Eq62 G U x₀ R 𝓧 δ dn

/-- The statement of **Lemma 6.6** for the ball `B_R(x₀)`: minimisers of (6.4) exist for all large `n`, and every family
of them satisfies (6.5). -/
def Statement66 : Prop :=
  ∀ (U D : Set (Euc d)) (μ : Measure (Euc d)) (G : ℕ → OrthogonalTiling d) (_ : IsTilingSequenceFor G D)
    (A : BrownianPath d → ℝ≥0 → ℝ≥0) (e : (n : ℕ) → (G n).V → ℕ),
    Setup d x₀ R U D → adm D μ → Section7Conditions G D μ → IsRevuzPCAF D μ A →
    ∀ (lam : ℝ≥0) (g : Euc d → ℝ), ContDiff ℝ ∞ g → HasCompactSupport g →
      (∀ᶠ n in atTop, ∃ u : closedCellsMeeting (G n) (ball x₀ R) → ℝ,
          Revised.IsPrintedMinimizer ((lam : ℝ≥0∞) • μ) g u) ∧
        ∀ u : (n : ℕ) → closedCellsMeeting (G n) (ball x₀ R) → ℝ,
          (∀ᶠ n in atTop, Revised.IsPrintedMinimizer ((lam : ℝ≥0∞) • μ) g (u n)) → Eq65 G x₀ R e A u g lam

/-- The statement of **Corollary 6.7** for the ball `B_R(x₀)`. -/
def Statement67 : Prop :=
  ∀ (U D : Set (Euc d)) (μ : Measure (Euc d)) (G : ℕ → OrthogonalTiling d) (hG : IsTilingSequenceFor G D)
    (A : BrownianPath d → ℝ≥0 → ℝ≥0) (e : (n : ℕ) → (G n).V → ℕ)
    (𝓧 : (n : ℕ) → ProcessFamily (closedCellsMeeting (G n) U)),
    Setup d x₀ R U D → adm D μ → Section7Conditions G D μ → IsRevuzPCAF D μ A →
    (∀ᶠ n in atTop, IsParamWalk (G n) (hG.locallyFinite n) U μ (𝓧 n)) →
    ∀ lam : ℝ≥0, Eq612 G U x₀ R e 𝓧 A lam

/-- The statement of **Proposition 6.9** for the ball `B_R(x₀)` (`µ = λ_d`): one constant `C(d) > 0` serves every setting
and every `r, ε > 0` with `B_{R+r}(x₀) ⋐ U` and `r² ≥ ε`. -/
def Statement69 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (U D : Set (Euc d)) (G : ℕ → OrthogonalTiling d) (hG : IsTilingSequenceFor G D)
    (𝓧 : (n : ℕ) → ProcessFamily (closedCellsMeeting (G n) U)),
    Setup d x₀ R U D → Section7Conditions G D (volume.restrict D) →
    (∀ᶠ n in atTop, IsParamWalk (G n) (hG.locallyFinite n) U (volume.restrict D) (𝓧 n)) →
    ∀ r ε : ℝ, 0 < r → 0 < ε → closure (ball x₀ (R + r)) ⊆ U → ε ≤ r ^ 2 →
      limsup (fun n => ⨆ v ∈ ballCells (G n) U (ball x₀ R), (𝓧 n).P v {ζ |
        farTime (fun w : closedCellsMeeting (G n) U => (G n).pos w) r ((𝓧 n).trajectory ζ) <
          ((ε.toNNReal : ℝ≥0) : WithTop ℝ≥0)}) atTop ≤ ENNReal.ofReal (C * Real.exp (-(r ^ 2 / (256 * ε))))

/-- The bound (6.17) of **Proposition 6.9** for the ball `B_R(x₀)` with a given constant `C` (the body of `Statement69`, which
is `∃ C > 0, Statement69With x₀ R C`, `statement69_iff`). Remark 6.1 uses it to state that one constant `C(d)` serves every
ball. -/
def Statement69With (C : ℝ) : Prop :=
  ∀ (U D : Set (Euc d)) (G : ℕ → OrthogonalTiling d) (hG : IsTilingSequenceFor G D)
    (𝓧 : (n : ℕ) → ProcessFamily (closedCellsMeeting (G n) U)),
    Setup d x₀ R U D → Section7Conditions G D (volume.restrict D) →
    (∀ᶠ n in atTop, IsParamWalk (G n) (hG.locallyFinite n) U (volume.restrict D) (𝓧 n)) →
    ∀ r ε : ℝ, 0 < r → 0 < ε → closure (ball x₀ (R + r)) ⊆ U → ε ≤ r ^ 2 →
      limsup (fun n => ⨆ v ∈ ballCells (G n) U (ball x₀ R), (𝓧 n).P v {ζ |
        farTime (fun w : closedCellsMeeting (G n) U => (G n).pos w) r ((𝓧 n).trajectory ζ) <
          ((ε.toNNReal : ℝ≥0) : WithTop ℝ≥0)}) atTop ≤ ENNReal.ofReal (C * Real.exp (-(r ^ 2 / (256 * ε))))

/-- `Statement69` (Proposition 6.9 for `B_R(x₀)`) is: some constant `C > 0` satisfies `Statement69With x₀ R C`. -/
theorem statement69_iff : Statement69 (d := d) x₀ R ↔ ∃ C : ℝ, 0 < C ∧ Statement69With x₀ R C := Iff.rfl

/-- The statement of **Lemma 6.10** for the ball `B_R(x₀)` (`µ = λ_d`). -/
def Statement610 : Prop :=
  ∀ (U D : Set (Euc d)) (G : ℕ → OrthogonalTiling d) (hG : IsTilingSequenceFor G D)
    (𝓧 : (n : ℕ) → ProcessFamily (closedCellsMeeting (G n) U)),
    Setup d x₀ R U D → Section7Conditions G D (volume.restrict D) →
    (∀ᶠ n in atTop, IsParamWalk (G n) (hG.locallyFinite n) U (volume.restrict D) (𝓧 n)) → Eq621 G U x₀ R 𝓧

/-- The statement of **Corollary 6.11** for the ball `B_R(x₀)` (`µ = λ_d`). -/
def Statement611 : Prop :=
  ∀ (U D : Set (Euc d)) (G : ℕ → OrthogonalTiling d) (hG : IsTilingSequenceFor G D)
    (𝓧 : (n : ℕ) → ProcessFamily (closedCellsMeeting (G n) U)),
    Setup d x₀ R U D → Section7Conditions G D (volume.restrict D) →
    (∀ᶠ n in atTop, IsParamWalk (G n) (hG.locallyFinite n) U (volume.restrict D) (𝓧 n)) →
    ∃ δ : ℕ → ℝ≥0, (∀ n, 0 < δ n) ∧ Tendsto δ atTop (𝓝 0) ∧ Eq625 G U x₀ R 𝓧 δ

/-- The statement of **Lemma 6.12** for the ball `B_R(x₀)`, with the two choices of `δ_n` of §6.1.2: for finite tilings,
any `δ_n ↓ 0` with `δ_n max_{v ∈ ∂V_n[B]} π(v)/µ(P_v) → 0`; for `µ = λ_d` (infinite tilings), any `δ_n → 0` with (6.25)
(the sequence of Corollary 6.11). -/
def Statement612 : Prop :=
  ∀ (U D : Set (Euc d)) (μ : Measure (Euc d)) (G : ℕ → OrthogonalTiling d) (hG : IsTilingSequenceFor G D)
    (𝓧 : (n : ℕ) → ProcessFamily (closedCellsMeeting (G n) U)),
    Setup d x₀ R U D → adm D μ → Section7Conditions G D μ →
    (∀ᶠ n in atTop, IsParamWalk (G n) (hG.locallyFinite n) U μ (𝓧 n)) →
    ∀ (lam : ℝ≥0) (g : Euc d → ℝ), ContDiff ℝ ∞ g → ∀ u : (n : ℕ) → closedCellsMeeting (G n) (ball x₀ R) → ℝ,
      (∀ᶠ n in atTop, Revised.IsPrintedMinimizer ((lam : ℝ≥0∞) • μ) g (u n)) →
      ((∀ n, Finite (G n).V) → ∀ δ : ℕ → ℝ≥0, Antitone δ → (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
          Tendsto (fun n => (δ n : ℝ≥0∞) * ⨆ v ∈ ballBoundary (G n) U (ball x₀ R),
            ENNReal.ofReal (refRate (G n) (hG.locallyFinite n) U μ v)) atTop (𝓝 0) →
          Eq627 G U x₀ R 𝓧 δ u g lam) ∧
      (μ = volume.restrict D → ∀ δ : ℕ → ℝ≥0, (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) → Eq625 G U x₀ R 𝓧 δ →
          Eq627 G U x₀ R 𝓧 δ u g lam)

end Statements

/-! ## The proofs for a general ball -/

section Proofs

variable (x₀ : Euc d) (R : ℝ)

theorem statement62 : Statement62 IsAdmissible x₀ R := by
  intro U D μ G hG A e 𝓧 hS hμ hcond hA h𝓧
  obtain ⟨δ, dn, hδpos, hδ, hdn, h61, h62, -⟩ := exists_eq61_eq62_eq63 hS hμ hG
    (section7Conditions_case hcond (by have := hS.two_le; omega) hG) hA e 𝓧 h𝓧
  exact ⟨δ, dn, hδpos, hδ, hdn, h61, h62⟩

theorem statement65 : Statement65 IsAdmissible x₀ R := by
  intro U D μ G hG A e 𝓧 hS hμ hcond hA h𝓧
  obtain ⟨δ, dn, hδpos, hδ, hdn, -, h62, h63⟩ := exists_eq61_eq62_eq63 hS hμ hG
    (section7Conditions_case hcond (by have := hS.two_le; omega) hG) hA e 𝓧 h𝓧
  exact ⟨δ, dn, hδpos, hδ, hdn, h63, h62⟩

theorem statement66 : Statement66 IsAdmissible x₀ R := by
  intro U D μ G hG A e hS hμ hcond hA lam g hg hgc
  exact lemma66 hS hμ hG (section7Conditions_case hcond (by have := hS.two_le; omega) hG) hA e hg hgc lam

theorem statement67 : Statement67 IsAdmissible x₀ R := by
  intro U D μ G hG A e 𝓧 hS hμ hcond hA h𝓧 lam
  exact eq612 hS hμ hG (section7Conditions_case hcond (by have := hS.two_le; omega) hG) hA e 𝓧 h𝓧 lam

/-- The bound of Proposition 6.9 for the ball `B_R(x₀)` with the constant `C = |N| + 1`, `N = capCover d` (a finite cap cover
of the unit sphere), which depends only on `d`: the same constant for every ball. -/
theorem statement69With : Statement69With (d := d) x₀ R ((capCover d).card + 1) := by
  intro U D G hG 𝓧 hS hcond h𝓧 r ε hr hε hrU _
  refine (limsup_farTime_le hS hG (section7Conditions_case hcond (by have := hS.two_le; omega) hG) 𝓧 h𝓧 hr hε
    hrU).trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

theorem statement69 : Statement69 (d := d) x₀ R :=
  ⟨(capCover d).card + 1, by positivity, statement69With x₀ R⟩

theorem statement610 : Statement610 (d := d) x₀ R := by
  intro U D G hG 𝓧 hS hcond h𝓧
  exact eq621 hS hG (section7Conditions_case hcond (by have := hS.two_le; omega) hG) 𝓧 h𝓧

theorem statement611 : Statement611 (d := d) x₀ R := by
  intro U D G hG 𝓧 hS hcond h𝓧
  exact exists_eq625 hS hG (section7Conditions_case hcond (by have := hS.two_le; omega) hG) 𝓧 h𝓧

theorem statement612 : Statement612 IsAdmissible x₀ R := by
  intro U D μ G hG 𝓧 hS hμ _ h𝓧 lam g hg u hu
  refine ⟨fun hfin δ _ hδpos hδ hrate => eq627_finite hS hμ hG hfin 𝓧 h𝓧 δ hδpos hδ hrate hg lam u hu,
    fun hμL δ hδpos hδ h625 => ?_⟩
  subst hμL
  exact eq627_lebesgue hS hG 𝓧 h𝓧 δ hδpos hδ h625 hg lam u hu

/-- The printed Definition 1.3 gives the old `IsAdmissible` in the setting of §6 (bridge B1). -/
theorem section6_isAdmissible {U D : Set (Euc d)} (hS : Setup d x₀ R U D) {μ : Measure (Euc d)}
    (hμ : definition_1_3 D μ) : IsAdmissible D μ :=
  hμ.isAdmissible hS.two_le hS.isOpen_D hS.bounded_D

theorem statement62_printed : Statement62 definition_1_3 x₀ R :=
  fun U D μ G hG A e 𝓧 hS hμ => statement62 x₀ R U D μ G hG A e 𝓧 hS (section6_isAdmissible x₀ R hS hμ)

theorem statement65_printed : Statement65 definition_1_3 x₀ R :=
  fun U D μ G hG A e 𝓧 hS hμ => statement65 x₀ R U D μ G hG A e 𝓧 hS (section6_isAdmissible x₀ R hS hμ)

theorem statement66_printed : Statement66 definition_1_3 x₀ R :=
  fun U D μ G hG A e hS hμ => statement66 x₀ R U D μ G hG A e hS (section6_isAdmissible x₀ R hS hμ)

theorem statement67_printed : Statement67 definition_1_3 x₀ R :=
  fun U D μ G hG A e 𝓧 hS hμ => statement67 x₀ R U D μ G hG A e 𝓧 hS (section6_isAdmissible x₀ R hS hμ)

theorem statement612_printed : Statement612 definition_1_3 x₀ R :=
  fun U D μ G hG 𝓧 hS hμ => statement612 x₀ R U D μ G hG 𝓧 hS (section6_isAdmissible x₀ R hS hμ)

end Proofs

/-! ## Remark 6.1 -/

/-- **Remark 6.1**, with "µ admissible" read as the old `IsAdmissible` (ruling W38). Revised paper, PDF p. 39.
Printed: "The results are stated for `B_1(0)` and also hold for its translates and dilates. We work with `B_1(0)` for
notational convenience but we will need the result for all balls in the next section and in the proof of Proposition 6.9."
Lean: literal: for every ball `B_R(x₀)`, `R > 0` (the translates and dilates of `B_1(0)`), the statements of
Propositions 6.2, 6.5, 6.9, Lemmas 6.6, 6.10, 6.12 and Corollaries 6.7, 6.11 hold with `B_R(x₀)` in place of `B_1(0)` (and
`B_{R+r}(x₀)` in place of `B_{1+r}(0)` in Proposition 6.9); the constant `C(d)` of Proposition 6.9 depends only on `d`, so one
constant serves every ball (`∃ C` before `∀ x₀ R`; `Statement69With`). Lemma 6.8 does not involve `B_1(0)`. Proof: the support
theorems are proved for an arbitrary ball (`statement62`, …, `statement612`), directly, not by rescaling (a rescaled tiling
has other conductances and masses; blueprint Remark 6.1); Proposition 6.9 with `C = |N| + 1` for every ball
(`statement69With`, `N = capCover d`). -/
theorem remark_6_1_of_isAdmissible : ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : Euc d) (R : ℝ), 0 < R →
    Statement62 IsAdmissible x₀ R ∧ Statement65 IsAdmissible x₀ R ∧ Statement66 IsAdmissible x₀ R ∧
      Statement67 IsAdmissible x₀ R ∧ Statement69With x₀ R C ∧ Statement610 x₀ R ∧ Statement611 x₀ R ∧
      Statement612 IsAdmissible x₀ R :=
  ⟨(capCover d).card + 1, by positivity, fun x₀ R _ => ⟨statement62 x₀ R, statement65 x₀ R, statement66 x₀ R,
    statement67 x₀ R, statement69With x₀ R, statement610 x₀ R, statement611 x₀ R, statement612 x₀ R⟩⟩

/-- **Remark 6.1**. Revised paper, PDF p. 39.
Printed: "The results are stated for `B_1(0)` and also hold for its translates and dilates. We work with `B_1(0)` for
notational convenience but we will need the result for all balls in the next section and in the proof of Proposition 6.9."
Lean: literal, with "µ admissible" the printed Definition 1.3 (`definition_1_3`): for every ball `B_R(x₀)`, `R > 0`, the
statements of Propositions 6.2, 6.5, 6.9, Lemmas 6.6, 6.10, 6.12 and Corollaries 6.7, 6.11 hold with `B_R(x₀)` in place of
`B_1(0)`, and the constant `C(d)` of Proposition 6.9, "depending only on the dimension `d`", is one constant for all balls
(`∃ C` before `∀ x₀ R`; `Statement69With x₀ R C` is the bound (6.17) for `B_R(x₀)` with the constant `C`). Proof:
`remark_6_1_of_isAdmissible` (with `C = |N| + 1`, `N = capCover d`) and `definition_1_3.isAdmissible` (bridge B1). -/
theorem remark_6_1 : ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : Euc d) (R : ℝ), 0 < R →
    Statement62 definition_1_3 x₀ R ∧ Statement65 definition_1_3 x₀ R ∧ Statement66 definition_1_3 x₀ R ∧
      Statement67 definition_1_3 x₀ R ∧ Statement69With x₀ R C ∧ Statement610 x₀ R ∧ Statement611 x₀ R ∧
      Statement612 definition_1_3 x₀ R :=
  ⟨(capCover d).card + 1, by positivity, fun x₀ R _ => ⟨statement62_printed x₀ R, statement65_printed x₀ R,
    statement66_printed x₀ R, statement67_printed x₀ R, statement69With x₀ R, statement610 x₀ R, statement611 x₀ R,
    statement612_printed x₀ R⟩⟩

/-! ## Proposition 6.2 -/

/-- **Proposition 6.2** (Joint Convergence in Prokhorov Metric), with "µ admissible" read as the old `IsAdmissible`
(ruling W38). Revised paper, PDF p. 39.
Printed: let `µ_z` denote the law of `(B_T, A_T)` where `(B_t)` is started from `z`. Then there exist sequences
`δ_n, d_n → 0` such that if we define the stopping time `S^n := δ_n⌈T^n/δ_n⌉` and let `µ^n_z` denote the joint law of
`(X^n_{S^n}, S^n)` for `(X^n_t)` started from `z^n` then `lim_n sup_{z ∈ B_1(0)} d^Pr(µ^n_z, µ_z) = 0` (6.1) and
`lim_n inf_{v ∈ V_n[B_1(0)]} P_v[X^n_t ∈ B_{d_n+1}(0) for all 0 ≤ t ≤ S^n with X^n_t ≠ ∞] = 1` (6.2).
Lean: encoding, in the setting of §6 (module header) for `B_1(0)`: every walk family `𝓧` (for large `n`) has `δ_n > 0`
(needed for `S^n`), `δ_n → 0`, `d_n → 0` with (6.1) (`Eq61`: `µ^n_z` is the law of `samplePair` under `P_{z^n}`, `µ_z` is
`exitPairLaw`, `d^Pr` the Lévy–Prokhorov distance on `ℝ^d × [0, ∞)`) and (6.2) (`Eq62`, outer measure). Proof: `statement62`:
`exists_jointConvergence` (vertex form, PW-WP9A) with the inputs discharged (`Setup.inputs`), the starts `z^n` through the
uniform Lévy–Prokhorov continuity of `z ↦ µ_z` near `\overline{B_1(0)}` (Cor 9.12, `uniform_exitLaw`) and `|z^n - z| ≤ 2ε_n`,
and (6.2) from `eventually_measure_leaves_thickening_le` with `d_n = ε_n + 2w_n`. -/
theorem proposition_6_2_of_isAdmissible : Statement62 IsAdmissible (0 : Euc d) 1 := statement62 0 1

/-- **Proposition 6.2** (Joint Convergence in Prokhorov Metric). Revised paper, PDF p. 39.
Printed: as in `proposition_6_2_of_isAdmissible`, with `µ` admissible in the sense of Definition 1.3.
Lean: encoding as in `proposition_6_2_of_isAdmissible`, with "µ admissible" the printed `definition_1_3`. Proof:
`proposition_6_2_of_isAdmissible` and `definition_1_3.isAdmissible` (bridge B1). -/
theorem proposition_6_2 : Statement62 definition_1_3 (0 : Euc d) 1 := statement62_printed 0 1

/-! ## Remark 6.3 -/

/-- **The open claim (i) of Remark 6.3** ("it is possible that `X^n_{T^n} = ∞` with positive probability"), as a
proposition: there are an instance of the setting of §6 (domains `B_1(0) ⋐ U ⋐ D`, an admissible `µ`, tilings with the
conditions of Theorems 1.8, 1.9, 1.11), an index `n`, a walk on `(V̄_n[U], Ē_n[U])` and a start `v ∈ V_n[B_1(0)]` with
`P_v[T^n < ∞, X^n_{T^n} = ∞] > 0`. BLOCKED (ruling W36; report PW2-S6): an example needs an infinite tiling whose singular
set has positive capacity near `∂B_1(0)` and a lower bound for the harmonic measure of `∞`. -/
def remark_6_3_claim_i_target : Prop :=
  ∃ (U D : Set (Euc d)) (μ : Measure (Euc d)) (G : ℕ → OrthogonalTiling d) (hG : IsTilingSequenceFor G D),
    Setup d 0 1 U D ∧ definition_1_3 D μ ∧ Section7Conditions G D μ ∧
    ∃ (n : ℕ) (𝓧 : ProcessFamily (closedCellsMeeting (G n) U)) (v : closedCellsMeeting (G n) U),
      IsParamWalk (G n) (hG.locallyFinite n) U μ 𝓧 ∧ v ∈ ballCells (G n) U (ball 0 1) ∧
      0 < 𝓧.P v {ζ | ∃ T : ℝ≥0, hitT (ballBoundary (G n) U (ball 0 1)) (𝓧.trajectory ζ) = T ∧
        𝓧.trajectory ζ T = none}

/-- **Remark 6.3**, the proved claims (ii), (iii) and the parenthetical one; claim (i) is BLOCKED
(`remark_6_3_claim_i_target`). Revised paper, PDF p. 39.
Printed: "In Proposition 6.2 we don't ask for `(X^n_{T^n}, T^n)` to converge in distribution to `(B_T, A_T)` because it is
possible that `X^n_{T^n} = ∞` with positive probability [(i)]. Even if it is possible to assign a value to `X^n` at the
infinite times (as is the case when the singular set of `V_n` is totally disconnected) [(iv)], it is not clear if it is
possible to extend the Markov property … to infinite times. … Because `S^n` is an integer multiple of `δ_n`, `X^n_{S^n}`
almost surely lies in `V_n` [(ii)], allowing us to apply the Markov property at the times `S^n` [(iii)]."
Lean: in the setting of §6 (`Setup`, tilings, any `µ` and any walk on `(V̄_n[U], Ē_n[U])`, any `δ > 0`), with
`S = δ⌈T/δ⌉` for `T` the hitting time of `∂V_n[B_1(0)]`: (ii) `S` is an integer multiple of `δ` when finite, and a.s.
`X_S` is a vertex when `S < ∞`; (iii) the strong Markov property at `S` for every event of the stopped σ-field and every
start `v ∈ V_n[B_1(0)]`; (iv) if the singular set `X_n` is totally disconnected, every walk from every vertex has a
continuous version (`IsInterpolatedWalkVersion`: a point of `ℝ^d` at each `∞`-time). "It is not clear if…" is not a claim.
Proof: (ii) `samplingTime_eq_grid`, `ae_samplingTime_vertex`; (iii) `samplingTime_strongMarkov` (blueprint Lemma 6.B(d));
(iv) `IsParamWalk.exists_isInterpolatedWalkVersion` (W2 Proposition 3.15). -/
theorem remark_6_3_proved_part {U D : Set (Euc d)} (hS : Setup d 0 1 U D) {G : ℕ → OrthogonalTiling d}
    (hG : IsTilingSequenceFor G D) {μ : Measure (Euc d)} (n : ℕ)
    (𝓧 : ProcessFamily (closedCellsMeeting (G n) U)) (h𝓧 : IsParamWalk (G n) (hG.locallyFinite n) U μ 𝓧)
    (δ : ℝ≥0) (hδ : 0 < δ) :
    -- (ii)
    (∀ (γ : Trajectory (closedCellsMeeting (G n) U)) (s : ℝ≥0),
        samplingTime (ballBoundary (G n) U (ball 0 1)) δ γ = s → ∃ k : ℕ, s = (k : ℝ≥0) * δ) ∧
    (∀ v, ∀ᵐ ζ ∂𝓧.P v, ∀ s : ℝ≥0, samplingTime (ballBoundary (G n) U (ball 0 1)) δ (𝓧.trajectory ζ) = s →
        ∃ y, 𝓧.trajectory ζ s = some y) ∧
    -- (iii)
    (∀ v ∈ ballCells (G n) U (ball 0 1), ∀ {F : Set 𝓧.Ω},
      (∀ k : ℕ, ∃ E, MeasurableSet[Theorem16.pastSigma 𝓧.X ((k : ℝ≥0) * δ)] E ∧
        F ∩ {ξ | samplingTime (ballBoundary (G n) U (ball 0 1)) δ (𝓧.trajectory ξ) ≤
          (((k : ℝ≥0) * δ : ℝ≥0) : WithTop ℝ≥0)} =ᵐ[𝓧.P v] E) →
      ∀ (x : closedCellsMeeting (G n) U) {B : Set (Trajectory (closedCellsMeeting (G n) U))}, MeasurableSet B →
        𝓧.P v (F ∩ Theorem16.stopEvent 𝓧.X (fun ξ => samplingTime (ballBoundary (G n) U (ball 0 1)) δ
            (𝓧.trajectory ξ)) x ∩
          Theorem16.futureAt 𝓧.X (fun ξ => samplingTime (ballBoundary (G n) U (ball 0 1)) δ (𝓧.trajectory ξ)) ⁻¹' B) =
        𝓧.P v (F ∩ Theorem16.stopEvent 𝓧.X (fun ξ => samplingTime (ballBoundary (G n) U (ball 0 1)) δ
            (𝓧.trajectory ξ)) x) * 𝓧.law x B) ∧
    -- (iv)
    (IsTotallyDisconnected (definition_1_1_singularitySet (G n)) →
      ∀ v, ∃ Y : 𝓧.Ω → C(ℝ≥0, Euc d), IsInterpolatedWalkVersion (G n) (hG.locallyFinite n) U μ v 𝓧 Y) := by
  obtain ⟨hmin, hrw⟩ := id h𝓧
  refine ⟨fun γ s hs => samplingTime_eq_grid hs, fun v => ae_samplingTime_vertex hrw _ v δ,
    fun v hv F hF x B hB => samplingTime_strongMarkov hrw (notMem_ballBoundary_of_mem hv) hδ hF x hB, fun hX v => ?_⟩
  exact h𝓧.exists_isInterpolatedWalkVersion
    (hG.connected_refGraph hS.two_le hS.isOpen_U hS.isConnected_U hS.U_subset_D n) (hG.bounded n)
    (by rwa [definition_1_1_singularitySet_eq] at hX) v

/-! ## Remark 6.4 -/

/-- **Remark 6.4** (a heuristic and a pointer). Revised paper, PDF p. 39.
Printed: "Equation (6.2) heuristically says that `(X^n_t)` does not jump too far outside of `B_1(0)` before time `S^n` with
high probability. This is critical for allowing us to perform the coupling argument in the following section."
Lean: the remark is bound to the two Lean results it describes: (a) the mechanism: in the setting of §6 (with `µ` vanishing
off `D` and decaying, every walk family), if the window oscillation of the walk is small (the window bound (6.2′) along
`δ_n, w_n > 0`), then (6.2) holds with `d_n = ε_n + 2w_n` (the walk does not jump farther than `ε_n + 2w_n` outside
`B_1(0)` before `S^n`); (b) the use in §7: Theorem 7.1 (`Theorem71Statement`, the coupling) follows from the joint
convergence with its window bound (`Prop62Input`) and Corollaries 9.12, 9.13. Proof: (a) `eventually_measure_leaves_thickening_le`
and `eq62_of_thickening`; (b) `theorem71_of_inputs`. -/
theorem remark_6_4 :
    (∀ (U D : Set (Euc d)) (μ : Measure (Euc d)) (G : ℕ → OrthogonalTiling d) (hG : IsTilingSequenceFor G D)
      (𝓧 : (n : ℕ) → ProcessFamily (closedCellsMeeting (G n) U)), Setup d 0 1 U D → μ Dᶜ = 0 →
      (∃ δd Cd, DecayCondition D μ δd Cd) → (∀ᶠ n in atTop, IsParamWalk (G n) (hG.locallyFinite n) U μ (𝓧 n)) →
      ∀ (δ : ℕ → ℝ≥0) (w : ℕ → ℝ), (∀ n, 0 < δ n) → (∀ n, 0 < w n) →
        (∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop, ∀ v ∈ ballCells (G n) U (ball 0 1),
          (𝓧 n).P v {ζ | WindowExceeds (fun v : closedCellsMeeting (G n) U => (G n).pos v)
            (ballBoundary (G n) U (ball 0 1)) (δ n) (w n) ((𝓧 n).trajectory ζ)} ≤ ε) →
        Eq62 G U 0 1 𝓧 δ (fun n => (G n).mesh.toReal + 2 * w n)) ∧
    (Prop62Input → Cor912Input → Cor913Input → Theorem71Statement) := by
  refine ⟨fun U D μ G hG 𝓧 hS hμD hdec h𝓧 δ w hδpos hwpos hwin => ?_, theorem71_of_inputs⟩
  obtain ⟨δd, Cd, hdec⟩ := hdec
  exact eq62_of_thickening hS hG 𝓧 δ _ (eventually_measure_leaves_thickening_le hG hS.two_le hS.isOpen_D
    hS.bounded_D hS.isOpen_U hS.isConnected_U hS.closure_U_subset hμD hdec 𝓧 h𝓧 hS.radius_pos hS.closure_ball_subset
    δ hδpos w hwpos hwin)

/-! ## Proposition 6.5, Lemma 6.6, Corollary 6.7 -/

/-- **Proposition 6.5**, with "µ admissible" read as the old `IsAdmissible` (ruling W38). Revised paper, PDF p. 40.
Printed: there exist sequences `δ_n, d_n → 0` such that if we define the stopping time `S^n = δ_n⌈T^n/δ_n⌉` then for any
`g ∈ C^∞(ℝ^d)` and `λ ≥ 0`, `lim_n sup_{z ∈ B_1(0)} |E_{z^n}[g(X^n_{S^n}) e^{-λS^n}] - E_z[g(B_T) e^{-λA_T}]| = 0` (6.3).
Additionally (6.2) holds.
Lean: encoding, in the setting of §6 for `B_1(0)`: every walk family has `δ_n > 0`, `δ_n → 0`, `d_n → 0` with (6.3) for
every `g ∈ C^∞` and `λ ≥ 0` (`Eq63`, `λ ∈ ℝ≥0`; `E_{z^n}[g(X_{S^n})…]` the integral of `samplePair`, `E_z[g(B_T)…]` is
`exitPairLaplace`) and (6.2) (`Eq62`). Proof: `statement65`: the vertex form `eventually_abs_walkSample_sub_ballExitLaplace_le`
for `g` cut off outside a ball containing the reference graphs (`exists_smooth_compactSupport_eqOn`), the starts `z^n`
through the uniform continuity of `z ↦ E_z[g(B_T) e^{-λA_T}]` (Cor 9.12), and the windows of `exists_jointConvergence`. -/
theorem proposition_6_5_of_isAdmissible : Statement65 IsAdmissible (0 : Euc d) 1 := statement65 0 1

/-- **Proposition 6.5**. Revised paper, PDF p. 40.
Printed: as in `proposition_6_5_of_isAdmissible`. Lean: as there, with "µ admissible" the printed `definition_1_3`.
Proof: `proposition_6_5_of_isAdmissible` and `definition_1_3.isAdmissible`. -/
theorem proposition_6_5 : Statement65 definition_1_3 (0 : Euc d) 1 := statement65_printed 0 1

/-- **Lemma 6.6**, with "µ admissible" read as the old `IsAdmissible` (ruling W38). Revised paper, PDF p. 40.
Printed: fix `λ ≥ 0` and `g ∈ C_c^∞(ℝ^d)`. For each `n ≥ 1` let `u_n : V̄_n[B_1(0)] → ℝ` minimize
`∑_{e ∈ Ē_n[B_1(0)]} a(e)∇f(e)² + ∑_{v ∈ V_n[B_1(0)]} λµ(P_v) f(v)²` subject to `f = g` on `∂V_n[B_1(0)]` (6.4). Also define
`u(z) := E_z[g(B_T) e^{-λA_T}]`. Then `lim_n sup_{z ∈ B_1(0)} |u_n(z^n) - u(z)| = 0` (6.5).
Lean: encoding, in the setting of §6 for `B_1(0)`: (6.4) is `Revised.IsPrintedMinimizer` for the measure `λµ` on `V̄_n[B_1(0)]`
(the energy (1.22) of `V̄_n[B_1(0)]`); "for each `n` let `u_n` minimize" is read as: minimisers exist for all large `n` (first
conjunct) and every family of minimisers (for large `n`) satisfies (6.5) (`Eq65`, `u` is `exitPairLaplace`). Proof:
`statement66`: the old Lemma 6.6 for the minimiser on `V̄_n[U]` with boundary `∂V_n[B_1(0)]`
(`eventually_abs_ballMinimizer_sub_le`), the decoupling `extendCells_eq_of_isPrintedMinimizer` (the printed minimiser is its
restriction), and the starts `z^n` (uniform continuity of `u`, Lemma 9.10/Cor 9.12). -/
theorem lemma_6_6_of_isAdmissible : Statement66 IsAdmissible (0 : Euc d) 1 := statement66 0 1

/-- **Lemma 6.6**. Revised paper, PDF p. 40.
Printed: as in `lemma_6_6_of_isAdmissible`. Lean: as there, with "µ admissible" the printed `definition_1_3`.
Proof: `lemma_6_6_of_isAdmissible` and `definition_1_3.isAdmissible`. -/
theorem lemma_6_6 : Statement66 definition_1_3 (0 : Euc d) 1 := statement66_printed 0 1

/-- **Corollary 6.7**, with "µ admissible" read as the old `IsAdmissible` (ruling W38). Revised paper, PDF p. 41.
Printed: for all `λ ≥ 0`, `lim_n sup_{z ∈ B_1(0)} |E_{z^n}[e^{-λT^n}] - E_z[e^{-λA_T}]| = 0` (6.12).
Lean: encoding, in the setting of §6 for `B_1(0)`, for every walk family and every `λ ∈ ℝ≥0` (`Eq612`; `e^{-λT^n}` is
`laplaceTop`, value `0` on the null event `T^n = ∞`). Proof: `statement67`: `eventually_abs_integral_laplaceTop_sub_le`
(vertex form: Lemma 2.18 and the old Lemma 6.6) and the starts `z^n`. -/
theorem corollary_6_7_of_isAdmissible : Statement67 IsAdmissible (0 : Euc d) 1 := statement67 0 1

/-- **Corollary 6.7**. Revised paper, PDF p. 41.
Printed: as in `corollary_6_7_of_isAdmissible`. Lean: as there, with "µ admissible" the printed `definition_1_3`.
Proof: `corollary_6_7_of_isAdmissible` and `definition_1_3.isAdmissible`. -/
theorem corollary_6_7 : Statement67 definition_1_3 (0 : Euc d) 1 := statement67_printed 0 1

/-! ## §6.1.1: Lemma 6.8, Proposition 6.9, Lemma 6.10, Corollary 6.11 (`µ = λ_d`) -/

/-- **Lemma 6.8**. Revised paper, PDF p. 41.
Printed: (`B` the speed-2 Brownian motion, `T_r = inf{t ≥ 0 : |B_t| = r}`) there exists `C_d > 0` such that provided
`r√λ ≥ 1/64`, `E_0[e^{-λT_r}] ≤ C_d e^{-r√λ/2}` (6.13).
Lean: literal, for `d ≥ 2` (§1.3): one `C > 0` (depending on `d` only) for all real `r`, `λ` with `r√λ ≥ 1/64` (which
forces `r, λ > 0`);
`B = startAt 0 ξ` under the Wiener measure, `T_r = levelTime r B` (`inf{t : |B_t| = r}`, a.s. finite), the expectation a
Bochner integral of `exp(-λ T_r)`. The standing `µ = λ_d` of §6.1.1 plays no role. Proof: the printed proof uses Bessel
functions; here `C = |N| + 1` for a finite cap cover `N` of the sphere (`capCover`):
`integral_exp_neg_mul_pathExitTime_ball_le_capCover` (discounted Dynkin formula with `e^{√λ⟨θ, y⟩}`, `θ ∈ N`, every
dimension) and `levelTime_eq_pathExitTime`. -/
theorem lemma_6_8 (hd : 2 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ r lam : ℝ, 1 / 64 ≤ r * Real.sqrt lam →
    ∫ ξ, Real.exp (-lam * (levelTime r (startAt (0 : Euc d) ξ)).toReal) ∂euclideanWienerLaw d ≤
      C * Real.exp (-(r * Real.sqrt lam / 2)) := by
  refine ⟨(capCover d).card + 1, by positivity, fun r lam h => ?_⟩
  have hsq : 0 < Real.sqrt lam := by
    by_contra hc
    rw [not_lt] at hc
    have h0 : Real.sqrt lam = 0 := le_antisymm hc (Real.sqrt_nonneg _)
    rw [h0, mul_zero] at h
    norm_num at h
  have hlam : 0 < lam := Real.sqrt_pos.1 hsq
  have hr : 0 < r := by
    by_contra hc
    rw [not_lt] at hc
    have : r * Real.sqrt lam ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc hsq.le
    linarith
  have hd1 : 1 ≤ d := by omega
  calc ∫ ξ, Real.exp (-lam * (levelTime r (startAt (0 : Euc d) ξ)).toReal) ∂euclideanWienerLaw d
      = ∫ ξ, Real.exp (-lam * (pathExitTime (ball (0 : Euc d) r) (startAt 0 ξ)).toReal) ∂euclideanWienerLaw d := by
        refine integral_congr_ae ?_
        filter_upwards [ae_startAt_zero (0 : Euc d)] with ξ hξ
        rw [levelTime_eq_pathExitTime hξ hr]
    _ ≤ (capCover d).card * Real.exp (-(r * Real.sqrt lam / 2)) :=
        integral_exp_neg_mul_pathExitTime_ball_le_capCover hd1 0 hr hlam.le
    _ ≤ ((capCover d).card + 1) * Real.exp (-(r * Real.sqrt lam / 2)) := by
        gcongr
        linarith

/-- **Proposition 6.9**. Revised paper, PDF p. 41.
Printed: (`µ = λ_d`) let `r, ε > 0` so that `B_{1+r}(0) ⋐ U`. Define the stopping time
`T^n_r = inf{t ≥ 0 : X^n_t ∉ B_r(X^n_0) ∪ {∞}}` (6.16). Then there exists a constant `C(d)` depending only on the dimension
`d` such that provided `r² ≥ ε`, `limsup_n sup_{v ∈ V_n[B_1(0)]} P_v[T^n_r < ε] ≤ C_d exp(-r²/(256ε))` (6.17).
Lean: literal in the setting of §6 for `B_1(0)` with `µ = λ_D` (Lebesgue measure restricted to `D`; the standing
"µ admissible" holds for `λ_D` and is not stated): one `C > 0` serves every setting, every walk family and every
`r, ε > 0` with `B_{1+r}(0) ⋐ U` (`closure ⊆ U`) and `r² ≥ ε`; `T^n_r` is `farTime` (`∞` on the null event `X_0 = ∞`), the
limsup is in `[0, ∞]`, the probability an outer measure. Proof: `statement69`: `C = |N| + 1` (`capCover`), the proof of the
paper with the Lemma 6.8 of every dimension and `λ = r²/(256 ε²)` (`eventually_measure_hitT_far_le_cap`, from Cor 6.7 for the
balls `B_{r/2}(x_i)`), on the compact `\overline{B_{1+η}(0)}` (`limsup_farTime_le`). The hypothesis `r² ≥ ε` (needed for the
printed Bessel asymptotics) is not used. -/
theorem proposition_6_9 : Statement69 (0 : Euc d) 1 := statement69 0 1

/-- **Lemma 6.10**. Revised paper, PDF p. 42.
Printed: (`µ = λ_d`) for `δ > 0`, and integers `n ≥ 1`, `k ≥ 0`, define the event
`A^n_{k,δ} = {sup_{δk ≤ t ≤ δ(k+1), X^n_t ≠ ∞} |X^n_t - X^n_{δk}| ≥ δ^{1/4}} ∩ {T^n ≥ δk}` (6.20). Then
`lim_{δ → 0} limsup_n sup_{v ∈ V_n[B_1(0)]} P_v[⋃_{k=0}^∞ A^n_{k,δ}] = 0` (6.21).
Lean: literal in the setting of §6 for `B_1(0)` with `µ = λ_D` (as in `proposition_6_9`), for every walk family: `A^n_{k,δ}`
is `StepEventPrinted` (the supremum `stepOsc` in `[0, ∞]`, `0` on the null event `X^n_{δk} = ∞`; `≥ δ^{1/4}` and
`T^n ≥ δk` as printed), `δ → 0` is `δ → 0+` in `ℝ≥0`, the limsup in `[0, ∞]`. Proof: `statement610`: the printed event lies,
up to the null event `T^n = δk` (`ae_hitT_ne_grid`), in the strict event with threshold `δ^{1/4}/2`
(`stepExceeds_half_of_stepEventPrinted`), and the old Lemma 6.10 is rerun with that threshold
(`forall_exists_eventually_measure_stepExceeds_half_le`: the Markov property at `δk`, Prop 6.9, Prop 3.10 through (6.12′)). -/
theorem lemma_6_10 : Statement610 (0 : Euc d) 1 := statement610 0 1

/-- **Corollary 6.11**. Revised paper, PDF p. 42.
Printed: (`µ = λ_d`) there exists a sequence `δ_n → 0` such that if we define `S^n = δ_n⌈T^n/δ_n⌉` then
`lim_n sup_{v ∈ V_n[B_1(0)]} P_v[sup_{S^n - δ_n ≤ t ≤ S^n, X^n_t ≠ ∞} |X^n_t - X^n_{S^n - δ_n}| ≥ δ_n^{1/4}] = 0` (6.25).
Lean: literal in the setting of §6 for `B_1(0)` with `µ = λ_D`, for every walk family: `δ_n > 0` (needed for `S^n`),
`δ_n → 0`, and (6.25) (`Eq625`, the supremum `windowOsc` in `[0, ∞]`). Proof: `statement611`: the diagonal argument
`exists_windowSequence_of_steps` for the positions `2·pos` (threshold `δ^{1/4}` for `2·pos` is `δ^{1/4}/2` for `pos`), fed
with the rerun of Lemma 6.10; the printed event lies in the strict window event with threshold `δ_n^{1/4}/2`. -/
theorem corollary_6_11 : Statement611 (0 : Euc d) 1 := statement611 0 1

/-! ## Lemma 6.12 -/

/-- **Lemma 6.12**, with "µ admissible" read as the old `IsAdmissible` (ruling W38). Revised paper, PDF p. 43.
Printed: fix `λ ≥ 0` and `g ∈ C^∞(ℝ^d)`. Suppose `u_n : V̄_n[B_1(0)] → ℝ` satisfies: `u_n` minimizes
`∑_{e ∈ Ē_n[B_1(0)]} a(e)∇f(e)² + ∑_{v ∈ V_n[B_1(0)]} λµ(P_v) f(v)²` subject to `f = g` on `∂V_n[B_1(0)]` (6.26). Then
`lim_n sup_{v ∈ V_n[B_1(0)]} |u_n(v) - E_v[g(X^n_{S^n}) e^{-λS^n}]| = 0` (6.27); here `δ_n` is fixed in §6.1.2: "For finite
tilings and any admissible µ …, choose `δ_n ↓ 0` so that `δ_n max_{v ∈ ∂V_n[B_1(0)]} π(v)/µ(P_v) → 0`. … For infinite
tilings we use the sequence constructed in the preceding subsection" (Corollary 6.11, `µ = λ_d`).
Lean: encoding, in the setting of §6 for `B_1(0)`, every walk family, every `λ ∈ ℝ≥0`, `g ∈ C^∞` and every family `u_n` of
minimisers of (6.26) (`Revised.IsPrintedMinimizer` for `λµ`, for large `n`): (6.27) (`Eq627`) holds (a) when every `G_n` is
finite, for every `δ_n ↓ 0` (antitone, positive, `→ 0`) with `δ_n max_{∂V_n[B_1(0)]} π(v)/µ(P_v) → 0` (`π/µ(P)` is the rate
`refRate` of the walk, `π` the sum of the conductances of `(V̄_n[U], Ē_n[U])`; the maximum is a supremum in `[0, ∞]`), and
(b) when `µ = λ_D`, for every `δ_n > 0`, `δ_n → 0` with (6.25) (`Eq625`). This covers the printed choice in every case
(finite tilings: (a); infinite tilings: `µ = λ_d` and (b)). Proof: `statement612`: (a) the paper's one-jump argument
(`eq627_finite`, `abs_integral_hitFunctional_sub_sample_le`: strong Markov property at `T^n`, exponential holding time,
Lemma 2.18 with finite boundary); (b) the old core `eventually_abs_ballMinimizer_sub_walkSample_le` with the window
threshold `δ_n^{1/4}` (`eq627_lebesgue`); in both the printed minimiser is identified with the outer one
(`extendCells_eq_of_isPrintedMinimizer`) and `g` is cut off. -/
theorem lemma_6_12_of_isAdmissible : Statement612 IsAdmissible (0 : Euc d) 1 := statement612 0 1

/-- **Lemma 6.12**. Revised paper, PDF p. 43.
Printed: as in `lemma_6_12_of_isAdmissible`. Lean: as there, with "µ admissible" the printed `definition_1_3`.
Proof: `lemma_6_12_of_isAdmissible` and `definition_1_3.isAdmissible`. -/
theorem lemma_6_12 : Statement612 definition_1_3 (0 : Euc d) 1 := statement612_printed 0 1

/-! ## Non-vacuity -/

/-- **The walks of §6 exist** for all large `n`, under the printed Definition 1.3 (bridge B1, then
`IsAdmissible.eventually_exists_isParamWalk`), so the statements quantifying over walk families are not vacuous. -/
theorem section6_exists_walk {x₀ : Euc d} {R : ℝ} {U D : Set (Euc d)} (hS : Setup d x₀ R U D) {μ : Measure (Euc d)}
    (hμ : definition_1_3 D μ) {G : ℕ → OrthogonalTiling d} (hG : IsTilingSequenceFor G D) :
    ∀ᶠ n in atTop, ∃ 𝓧 : ProcessFamily (closedCellsMeeting (G n) U), IsParamWalk (G n) (hG.locallyFinite n) U μ 𝓧 :=
  (section6_isAdmissible x₀ R hS hμ).eventually_exists_isParamWalk hG hS.two_le hS.isOpen_D hS.bounded_D hS.isOpen_U
    hS.isConnected_U hS.bounded_U hS.closure_U_subset

/-- **The setting of §6 is satisfiable** in every dimension `d ≥ 2`: `B_1(0) ⋐ B_{3/2}(0) ⋐ B_2(0)`, `µ = λ_D` (admissible
in the printed sense), the cube grids of `theorem_7_1_applies` (finite, shape condition) and the Lebesgue PCAF. -/
theorem section6_applies (hd : 2 ≤ d) :
    ∃ (G : ℕ → OrthogonalTiling d) (_ : IsTilingSequenceFor G (ball (0 : Euc d) 2)),
      Setup d 0 1 (ball (0 : Euc d) (3 / 2)) (ball (0 : Euc d) 2) ∧
      definition_1_3 (ball (0 : Euc d) 2) (volume.restrict (ball (0 : Euc d) 2)) ∧
      Section7Conditions G (ball (0 : Euc d) 2) (volume.restrict (ball (0 : Euc d) 2)) ∧
      IsRevuzPCAF (ball (0 : Euc d) 2) (volume.restrict (ball (0 : Euc d) 2)) (lebesguePCAF (ball (0 : Euc d) 2)) := by
  obtain ⟨G, hG, -, hμ, hcond, hA, -⟩ := theorem_7_1_applies hd
  refine ⟨G, hG, ⟨hd, one_pos, isOpen_ball, (convex_ball _ _).isConnected (nonempty_ball.2 (by norm_num)),
    isBounded_ball, isOpen_ball, (convex_ball _ _).isConnected (nonempty_ball.2 (by norm_num)), isBounded_ball, ?_, ?_⟩,
    (definition_1_3_iff_isAdmissible hd isOpen_ball isBounded_ball).2 hμ, hcond, hA⟩
  · rw [closure_ball _ one_ne_zero]
    exact closedBall_subset_ball (by norm_num)
  · rw [closure_ball _ (by norm_num)]
    exact closedBall_subset_ball (by norm_num)

end ParameterizedWalk.Paper
