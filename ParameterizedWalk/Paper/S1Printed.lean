import ParameterizedWalk.Paper.S7
import ParameterizedWalk.Paper.S1Admissible
import ParameterizedWalk.Paper.S9FeynmanKac2
import ParameterizedWalk.Brownian.PCAFUniqueness
import ParameterizedWalk.NonVacuity.LebesguePCAF
import ParameterizedWalk.NonVacuity.DensityWitness
import ParameterizedWalk.Domain.C2Domain
import ParameterizedWalk.Domain.P2GreenBoundary
import ParameterizedWalk.Revised.RevuzInjective

/-!
# The printed forms of the entries that use Definition 1.3, and Remark 1.4 (packets PW2-T7F, PW2-R14)

Revised paper of 7 Dec 2026 (`source/parameterized-walk-2026-12-07.pdf`). Track T7, final part (rulings W38, W39;
`planning/paper/T7-TARGETS.md`).

The printed hypothesis "`µ` admissible" is Definition 1.3 (`definition_1_3`, packet PW2-C1: decay condition (1.15) and full
quasi-support for the Brownian 1-capacity of `D`). The entries below were first proved with it read as the old encoding
`IsAdmissible` (declarations `…_of_isAdmissible`, packets PW2-M2, PW2-M3, PW2-P3); here the printed forms are derived through
bridge B1, `definition_1_3.isAdmissible` (`ParameterizedWalk.bridgeB1`), exactly as packet PW2-S6 derived the §6 entries.
"The PCAF corresponding to `µ`" is every `A` with `IsRevuzPCAF D µ A`; its full support is derived, never assumed
(ruling W39).

* `remark_1_4`: the literature pointer to the Revuz correspondence, bound to the Lean Revuz correspondence, which is
  one-to-one: existence of the PCAF of `µ` (`measurePCAF`), its uniqueness up to indistinguishability, and the converse
  (a PCAF determines its Revuz measure, `IsRevuzPCAF.measure_eq_of_isRevuzPCAF`, `Revised/RevuzInjective.lean`, packet
  PW2-R14); `remark_1_4_exists_unique` (the first two claims); `remark_1_4_of_definition_1_3` for admissible `µ`;
* `theorem_1_8`: Theorem 1.8 with the printed Definition 1.3 (from `theorem_1_8_of_isAdmissible`, `Paper/S1Walk.lean`);
* `theorem_7_1`: Theorem 7.1 likewise (from `theorem_7_1_of_isAdmissible`, `Paper/S7.lean`);
* `remark_7_5`: Remark 7.5 likewise (from `remark_7_5_of_isAdmissible`, `Paper/S7.lean`);
* `corollary_9_13`: Corollary 9.13 likewise (from `corollary_9_13_of_isAdmissible`, `Paper/S9FeynmanKac2.lean`);
* non-vacuity: `definition_1_3_volume_restrict` (Lebesgue measure on a bounded open `D` is admissible in the printed sense,
  bridge B2), `theorem_1_8_applies_printed`, `theorem_1_8_applies_density_printed`, `theorem_7_1_applies_printed`,
  `corollary_9_13_applies`: the hypotheses of the printed forms are satisfiable, and the conclusions (which contain the
  existence of the walks and their versions) hold there.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology

open BouRabeeGwynne ReflectedWalk

namespace ParameterizedWalk.Paper

variable {d : ℕ}

/-! ## Remark 1.4 -/

/-- Remark 1.4, claims (i) and (ii) (the statement of `remark_1_4` before packet PW2-R14): for a measure `µ` carried by `D`
with the decay condition (1.15), the PCAF of `µ` exists (the mollifier limit `measurePCAF µ D`) and is unique up to
indistinguishability. Proof: `isRevuzPCAF_measurePCAF_of_decayCondition` (existence), `IsRevuzPCAF.ae_eq_measurePCAF`
(uniqueness). -/
theorem remark_1_4_exists_unique (hd : 2 ≤ d) {D : Set (Euc d)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {μ : Measure (Euc d)} (hμ : μ Dᶜ = 0) (hdec : definition_1_3_decayCondition D μ) :
    IsRevuzPCAF D μ (measurePCAF μ D) ∧
      ∀ A : BrownianPath d → ℝ≥0 → ℝ≥0, IsRevuzPCAF D μ A → ∀ x ∈ D,
        ∀ᵐ ω ∂euclideanWienerLaw d, ∀ t, A (startAt x ω) t = measurePCAF μ D (startAt x ω) t := by
  obtain ⟨δ, C, h⟩ := hdec
  exact ⟨isRevuzPCAF_measurePCAF_of_decayCondition hd hD hDb hμ h,
    fun A hA x hx => hA.ae_eq_measurePCAF hd hD hDb hμ h hx⟩

/-- **Remark 1.4**. Revised paper, PDF p. 4.
Printed: "See Chapter 5 in [FOT11] for a discussion of the Revuz correspondence."
Lean: literature pointer (ruling W31); the remark itself makes no mathematical claim. It is bound to the Lean Revuz
correspondence, in the setting of §1.3 (`d ≥ 2`, `D` bounded open) for measures carried by `D` with the decay condition
(1.15) (in particular every admissible `µ`, `remark_1_4_of_definition_1_3`). `IsRevuzPCAF D µ A` is the frozen form of the
correspondence (strict: from every start in `D`; continuous, additive, stopped at `τ_D`, and
`E_x[A_{τ_W}] = ∫_W G_W(x, y) µ(dy)` for every open `W ⊆ D` with Green function `G_W` and every `x ∈ W`). The
correspondence is one-to-one: (i) a PCAF of the speed-2 Brownian motion killed on leaving `D` with Revuz measure `µ` exists,
namely the mollifier limit `measurePCAF µ D`; (ii) it is unique up to indistinguishability: every `A` with
`IsRevuzPCAF D µ A` agrees with `measurePCAF µ D` at all times, `P_x`-almost surely, for every `x ∈ D`; (iii) a PCAF
determines its Revuz measure: if `A` is a PCAF with Revuz measure `µ` and with Revuz measure `ν`, for a measure `ν` in the
same class (`ν Dᶜ = 0` and the decay condition (1.15)), then `µ = ν`. Claims (i) and (ii) are `remark_1_4_exists_unique`.
(The Revuz formula on a general domain `U ⊆ D` is Lemma 9.3, `lemma_9_3`.) Proof:
`isRevuzPCAF_measurePCAF_of_decayCondition` (existence), `IsRevuzPCAF.ae_eq_measurePCAF` (uniqueness),
`IsRevuzPCAF.measure_eq_of_isRevuzPCAF` (injectivity, `Revised/RevuzInjective.lean`: on every ball `B ⊆ D` the Revuz
identity with the explicit Green function makes the Green potentials of `µ` and `ν` equal, `−Δu = µ` in `𝒟'(B)` (Paper
Prop 9.7(b)) gives `∫ φ dµ = ∫ φ dν` for `φ ∈ C²_c(B)`, smooth cutoffs and outer regularity give `µ|_B = ν|_B`, and a
countable cover of `D` by balls gives `µ = ν`). -/
theorem remark_1_4 (hd : 2 ≤ d) {D : Set (Euc d)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {μ : Measure (Euc d)} (hμ : μ Dᶜ = 0) (hdec : definition_1_3_decayCondition D μ) :
    IsRevuzPCAF D μ (measurePCAF μ D) ∧
      (∀ A : BrownianPath d → ℝ≥0 → ℝ≥0, IsRevuzPCAF D μ A → ∀ x ∈ D,
        ∀ᵐ ω ∂euclideanWienerLaw d, ∀ t, A (startAt x ω) t = measurePCAF μ D (startAt x ω) t) ∧
      ∀ ν : Measure (Euc d), ν Dᶜ = 0 → definition_1_3_decayCondition D ν →
        ∀ A : BrownianPath d → ℝ≥0 → ℝ≥0, IsRevuzPCAF D μ A → IsRevuzPCAF D ν A → μ = ν := by
  obtain ⟨hex, huniq⟩ := remark_1_4_exists_unique hd hD hDb hμ hdec
  refine ⟨hex, huniq, fun ν hν hνdec A hμA hνA => ?_⟩
  obtain ⟨δ₁, C₁, h₁⟩ := hdec
  obtain ⟨δ₂, C₂, h₂⟩ := hνdec
  exact hμA.measure_eq_of_isRevuzPCAF hd hD hμ hν h₁ h₂ hνA

/-- Remark 1.4 for a measure admissible in the printed sense (Definition 1.3): its PCAF exists (`measurePCAF µ D`), is
unique up to indistinguishability, and determines `µ`: a PCAF of `µ` is a PCAF of no other measure `ν` carried by `D` with
the decay condition (1.15) (in particular of no other admissible measure). -/
theorem remark_1_4_of_definition_1_3 (hd : 2 ≤ d) {D : Set (Euc d)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {μ : Measure (Euc d)} (h : definition_1_3 D μ) :
    IsRevuzPCAF D μ (measurePCAF μ D) ∧
      (∀ A : BrownianPath d → ℝ≥0 → ℝ≥0, IsRevuzPCAF D μ A → ∀ x ∈ D,
        ∀ᵐ ω ∂euclideanWienerLaw d, ∀ t, A (startAt x ω) t = measurePCAF μ D (startAt x ω) t) ∧
      ∀ ν : Measure (Euc d), ν Dᶜ = 0 → definition_1_3_decayCondition D ν →
        ∀ A : BrownianPath d → ℝ≥0 → ℝ≥0, IsRevuzPCAF D μ A → IsRevuzPCAF D ν A → μ = ν :=
  remark_1_4 hd hD hDb h.measure_compl h.decayCondition

/-! ## Theorem 1.8 -/

/-- **Theorem 1.8** (Uniform Convergence for Finite Tilings). Revised paper, PDF p. 5.
Printed: in the setting of §1.4 (`U ⋐ V ⋐ D` with `U` Lipschitz, an admissible measure `µ` on `D`, tiling graphs `G_n`
covering `D` with zero perimeter at `∞`, `⋃ P_v` bounded, mesh `→ 0`), suppose each `G_n` is finite and (1) `d = 2` and
`µ = λ_d`, or (2) the sequence of tilings satisfies the volume condition and `µ = λ_d`, or (3) it satisfies the shape
condition; then `lim_{n→∞} sup_{z∈U} d^Pr(µ^{n,z}, µ^z) = 0` (1.17).
Lean: encoding as in `theorem_1_8_of_isAdmissible` (setting `Revised.Domains`, tilings `IsTilingSequenceFor`, the walk on
`(V̄_n[V], Ē_n[V])` with rate `π(v)/µ(P_v)`, the printed start rule, `µ^{n,z}`, `µ^z` on the space `C_∞` of continuous paths
with a finite limit at `∞`, `d^Pr` the Lévy–Prokhorov distance of the uniform metric, conclusion
`Revised.UniformConvergenceInf`), with "`µ` admissible" the printed Definition 1.3 (`definition_1_3 D µ`; rulings W38, W39)
and "the PCAF corresponding to `µ`" every `A` with `IsRevuzPCAF D µ A` (unique up to indistinguishability, `remark_1_4`),
whose full support is derived, not assumed. Proof: `theorem_1_8_of_isAdmissible` and `definition_1_3.isAdmissible`
(bridge B1, `ParameterizedWalk.bridgeB1`). -/
theorem theorem_1_8 {U V D : Set (Euc d)} (hS : Revised.Domains d U V D) {μ : Measure (Euc d)}
    (hμ : definition_1_3 D μ) {G : ℕ → OrthogonalTiling d} (hG : IsTilingSequenceFor G D)
    (hfinite : ∀ n, Finite (G n).V)
    (hcase : (d = 2 ∧ μ = volume.restrict D) ∨ (definition_1_7 G ∧ μ = volume.restrict D) ∨ definition_1_6 G)
    (e : (n : ℕ) → (G n).V → ℕ) {A : BrownianPath d → ℝ≥0 → ℝ≥0} (hA : IsRevuzPCAF D μ A) :
    Revised.UniformConvergenceInf G hG.locallyFinite V μ U D A e :=
  theorem_1_8_of_isAdmissible hS (hμ.isAdmissible hS.two_le hS.isOpen_D hS.bounded_D) hG hfinite hcase e hA

/-! ## Theorem 7.1 -/

/-- **Theorem 7.1**. Revised paper, PDF p. 45.
Printed: in the setting of §7 (bounded domains `U ⋐ V ⋐ D` with `U` Lipschitz, an admissible measure `µ` on `D`, tiling
graphs covering `D` with zero perimeter at `∞` and mesh `→ 0`, one of the conditions of Theorems 1.8, 1.9, 1.11), there
exists a family of couplings `{(Y^{n,z}, Ŷ^{n,z})}_{n≥1, z∈U}` with `Y^{n,z} =d X^{n,z}`, `Ŷ^{n,z} =d X^z` and, for all
`ε > 0`, `lim_{n→∞} sup_{z∈U} P[sup_{t≥0, Y^{n,z}_{t∧τ^n_U} ≠ ∞} |Y^{n,z}_{t∧τ^n_U} − Ŷ^{n,z}_{t∧τ_U}| > ε] = 0` (7.1).
Lean: encoding as in `theorem_7_1_of_isAdmissible` (setting `Revised.Domains`, `IsTilingSequenceFor`,
`Section7Conditions`; walk families exist for large `n`; the couplings `Q n z` with the two marginals; (7.1) with the outer
measure, in `ℝ≥0∞`), with "`µ` admissible" the printed Definition 1.3 (`definition_1_3 D µ`; rulings W38, W39) and "the
PCAF with Revuz measure `µ`" every `A` with `IsRevuzPCAF D µ A`, whose full support is derived, not assumed.
Proof: `theorem_7_1_of_isAdmissible` and `definition_1_3.isAdmissible` (bridge B1). -/
theorem theorem_7_1 {U V D : Set (Euc d)} (hS : Revised.Domains d U V D) {μ : Measure (Euc d)}
    (hμ : definition_1_3 D μ) {G : ℕ → OrthogonalTiling d} (hG : IsTilingSequenceFor G D)
    (hcond : Section7Conditions G D μ) (e : (n : ℕ) → (G n).V → ℕ)
    {A : BrownianPath d → ℝ≥0 → ℝ≥0} (hA : IsRevuzPCAF D μ A) :
    (∃ 𝓧 : (n : ℕ) → ProcessFamily (closedCellsMeeting (G n) V),
        ∀ᶠ n in atTop, IsParamWalk (G n) (hG.locallyFinite n) V μ (𝓧 n)) ∧
    ∀ 𝓧 : (n : ℕ) → ProcessFamily (closedCellsMeeting (G n) V),
      (∀ᶠ n in atTop, IsParamWalk (G n) (hG.locallyFinite n) V μ (𝓧 n)) →
      ∃ Q : (n : ℕ) → Euc d → Measure ((𝓧 n).Ω × BrownianPath d),
        (∀ᶠ n in atTop, ∀ z ∈ U, ∃ v, Revised.startRule (G n) V (e n) z = some v ∧ IsProbabilityMeasure (Q n z) ∧
          (Q n z).map Prod.fst = (𝓧 n).P v ∧ (Q n z).map Prod.snd = euclideanWienerLaw d) ∧
        ∀ ε : ℝ, 0 < ε → Tendsto (fun n => ⨆ z ∈ U, Q n z {p | ENNReal.ofReal ε <
          ⨆ t ∈ {t : ℝ≥0 | (𝓧 n).X (stopTime t (interpolatedExitTime
                (fun v : closedCellsMeeting (G n) V => (G n).pos v) U ((𝓧 n).trajectory p.1))) p.1 ≠ none},
            edist (interpolatedPosition (fun v : closedCellsMeeting (G n) V => (G n).pos v) ((𝓧 n).trajectory p.1)
                (stopTime t (interpolatedExitTime (fun v : closedCellsMeeting (G n) V => (G n).pos v) U
                  ((𝓧 n).trajectory p.1))))
              ((targetPath U D A z p.2).path t)}) atTop (𝓝 0) :=
  theorem_7_1_of_isAdmissible hS (hμ.isAdmissible hS.two_le hS.isOpen_D hS.bounded_D) hG hcond e hA

/-! ## Remark 7.5 -/

/-- **Remark 7.5**. Revised paper, PDF p. 49.
Printed: "if for all large enough `n` the set of singular points of the tiling is totally disconnected, then to each infinite
time of the random walk we can associate a point of `ℝ^d`. When we do this (if we linearly interpolate rather than have the
discrete-time walks `X^n` jump between states), we find that `X^n_{t∧τ^n_U}` is a `C([0, ∞), ℝ^d)`-valued random variable for
each such `n` and hence we can turn the convergence in (7.1) into uniform convergence in the Lévy–Prokhorov Metric."
Lean: encoding as in `remark_7_5_of_isAdmissible`, in the setting of `theorem_7_1`, as the conjunction of its claims:
(i) continuous versions of the interpolated walk when the singular set is totally disconnected; (ii) the stopped version is
an a.e.-measurable `C([0, ∞), ℝ^d)`-valued map, for large `n` a.s. in `C_∞`; (iii) couplings with (7.1) and continuous
versions from the printed starts give `lim_n sup_{z ∈ U} d^Pr(µ^{n,z}, µ^z) = 0` for the uniform metric; (iv) hence the
conclusion of Theorems 1.8, 1.9 in its "every version" form (`Revised.UniformConvergenceInf`). "`µ` admissible" is the
printed Definition 1.3 (`definition_1_3 D µ`; rulings W38, W39), and the PCAF is every `A` with `IsRevuzPCAF D µ A`,
whose full support is derived, not assumed. Proof: `remark_7_5_of_isAdmissible` and `definition_1_3.isAdmissible`
(bridge B1). -/
theorem remark_7_5 {U V D : Set (Euc d)} (hS : Revised.Domains d U V D) {μ : Measure (Euc d)}
    (hμ : definition_1_3 D μ) {G : ℕ → OrthogonalTiling d} (hG : IsTilingSequenceFor G D)
    (hcond : Section7Conditions G D μ) (e : (n : ℕ) → (G n).V → ℕ)
    {A : BrownianPath d → ℝ≥0 → ℝ≥0} (hA : IsRevuzPCAF D μ A)
    (hX : ∀ᶠ n in atTop, IsTotallyDisconnected (definition_1_1_singularitySet (G n))) :
    (∀ n, IsTotallyDisconnected (definition_1_1_singularitySet (G n)) →
      ∀ 𝓧 : ProcessFamily (closedCellsMeeting (G n) V), IsParamWalk (G n) (hG.locallyFinite n) V μ 𝓧 →
        ∀ v, ∃ Y : 𝓧.Ω → C(ℝ≥0, Euc d), IsInterpolatedWalkVersion (G n) (hG.locallyFinite n) V μ v 𝓧 Y) ∧
    (∀ n (𝓧 : ProcessFamily (closedCellsMeeting (G n) V)) (v : closedCellsMeeting (G n) V)
        (Y : 𝓧.Ω → C(ℝ≥0, Euc d)), IsInterpolatedWalkVersion (G n) (hG.locallyFinite n) V μ v 𝓧 Y →
      AEMeasurable (fun ω => (stoppedPath U (Y ω)).path) (𝓧.P v)) ∧
    (∀ᶠ n in atTop, ∀ (𝓧 : ProcessFamily (closedCellsMeeting (G n) V)) (v : closedCellsMeeting (G n) V)
        (Y : 𝓧.Ω → C(ℝ≥0, Euc d)), IsInterpolatedWalkVersion (G n) (hG.locallyFinite n) V μ v 𝓧 Y →
      (∀ᵐ ω ∂𝓧.P v, ∃ L, Tendsto (stoppedPath U (Y ω)).path atTop (𝓝 L)) ∧
        AEMeasurable (fun ω => Revised.PathInf.ofPath (stoppedPath U (Y ω)).path) (𝓧.P v)) ∧
    (∀ (𝓧 : (n : ℕ) → ProcessFamily (closedCellsMeeting (G n) V))
        (Q : (n : ℕ) → Euc d → Measure ((𝓧 n).Ω × BrownianPath d)),
      (∀ᶠ n in atTop, ∀ z ∈ U, ∃ v, Revised.startRule (G n) V (e n) z = some v ∧ IsProbabilityMeasure (Q n z) ∧
        (Q n z).map Prod.fst = (𝓧 n).P v ∧ (Q n z).map Prod.snd = euclideanWienerLaw d) →
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n => ⨆ z ∈ U, Q n z {p | ENNReal.ofReal ε <
        ⨆ t ∈ {t : ℝ≥0 | (𝓧 n).X (stopTime t (interpolatedExitTime
              (fun v : closedCellsMeeting (G n) V => (G n).pos v) U ((𝓧 n).trajectory p.1))) p.1 ≠ none},
          edist (interpolatedPosition (fun v : closedCellsMeeting (G n) V => (G n).pos v) ((𝓧 n).trajectory p.1)
              (stopTime t (interpolatedExitTime (fun v : closedCellsMeeting (G n) V => (G n).pos v) U
                ((𝓧 n).trajectory p.1))))
            ((targetPath U D A z p.2).path t)}) atTop (𝓝 0)) →
      ∀ Y : (n : ℕ) → closedCellsMeeting (G n) V → (𝓧 n).Ω → C(ℝ≥0, Euc d),
        (∀ᶠ n in atTop, ∀ z ∈ U, ∀ v, Revised.startRule (G n) V (e n) z = some v →
          IsInterpolatedWalkVersion (G n) (hG.locallyFinite n) V μ v (𝓧 n) (Y n v)) →
        Tendsto (fun n => ⨆ z ∈ U, ⨆ v ∈ {v | Revised.startRule (G n) V (e n) z = some v},
          Revised.PathInf.prokhorovDist (Revised.stoppedLaw ((𝓧 n).P v) U (Y n v)) (Revised.targetLawInf U D A z))
          atTop (𝓝 0)) ∧
    Revised.UniformConvergenceInf G hG.locallyFinite V μ U D A e :=
  remark_7_5_of_isAdmissible hS (hμ.isAdmissible hS.two_le hS.isOpen_D hS.bounded_D) hG hcond e hA hX

/-! ## Corollary 9.13 -/

/-- **Corollary 9.13** (Uniform Exit Time Control). Revised paper, PDF p. 60.
Printed: in the setup of Lemma 9.10, under the additional assumption that `µ` is admissible, for any compact `K ⊂ U`,
`lim_{ε → 0} sup_{z ∈ K} P_z[A^µ_T ≤ ε] = 0` (9.29).
Lean: encoding as in `corollary_9_13_of_isAdmissible` (standing setting `Section91Setting µ A δ` of §9.1, `U` a bounded
`C²` domain, `T` its exit time `pathExitTime U`, `A^µ` any PCAF of `µ` (`IsRevuzPCAF D µ A^µ`) on a bounded open `D ⊇ Ū`,
ruling W17; `ε → 0⁺`, the supremum in `[0, ∞]`), with "`µ` admissible" the printed Definition 1.3 on `D`
(`definition_1_3 D µ`; rulings W38, W39); the full support of `A^µ` is derived, not assumed. Proof:
`corollary_9_13_of_isAdmissible` and `definition_1_3.isAdmissible` (bridge B1). -/
theorem corollary_9_13 (hd : 2 ≤ d) {μ : Measure (Euc d)} {A δ : ℝ}
    (hS : Section91Setting μ A δ) {U : Set (Euc d)} (hU : IsBoundedC2Domain U) {D : Set (Euc d)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (hUD : closure U ⊆ D) {Aμ : BrownianPath d → ℝ≥0 → ℝ≥0}
    (hAμ : IsRevuzPCAF D μ Aμ) (hadm : definition_1_3 D μ) {K : Set (Euc d)} (hK : IsCompact K) (hKU : K ⊆ U) :
    Tendsto (fun ε : ℝ => ⨆ z ∈ K, euclideanWienerLaw d
      {w | (Aμ (startAt z w) (pathExitTime U (startAt z w)).toNNReal : ℝ) ≤ ε}) (𝓝[>] 0) (𝓝 0) :=
  corollary_9_13_of_isAdmissible hd hS hU hD hDb hUD hAμ (hadm.isAdmissible hd hD hDb) hK hKU

/-! ## Non-vacuity of the printed forms -/

/-- **Lebesgue measure on `D` is admissible in the printed sense** (Definition 1.3) for `d ≥ 2` and `D` bounded open: it is
admissible in the old sense (`isAdmissible_volume_restrict`), hence has full quasi-support (bridge B2,
`definition_1_3_iff_isAdmissible`). -/
theorem definition_1_3_volume_restrict (hd : 2 ≤ d) {D : Set (Euc d)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) :
    definition_1_3 D (volume.restrict D) :=
  (definition_1_3_iff_isAdmissible hd hD hDb).2 (isAdmissible_volume_restrict hD)

/-- **The hypotheses of the printed Theorem 1.8 are satisfiable** in every dimension `d ≥ 2`, by finite tilings with both
the volume and the shape condition (cases (2) and (3)): the witness of `theorem_1_8_applies`, with `µ = λ_D` admissible in
the printed sense (`definition_1_3_volume_restrict`). The conclusion contains the existence of the walk and of its
continuous versions, so `theorem_1_8` is not vacuous. -/
theorem theorem_1_8_applies_printed (hd : 2 ≤ d) :
    ∃ (G : ℕ → OrthogonalTiling d) (hG : IsTilingSequenceFor G (ball (0 : Euc d) 2)),
      Revised.Domains d (ball (0 : Euc d) 1) (ball (0 : Euc d) (3 / 2)) (ball (0 : Euc d) 2) ∧ (∀ n, Finite (G n).V) ∧
      definition_1_7 G ∧ definition_1_6 G ∧
      definition_1_3 (ball (0 : Euc d) 2) (volume.restrict (ball (0 : Euc d) 2)) ∧
      IsRevuzPCAF (ball (0 : Euc d) 2) (volume.restrict (ball (0 : Euc d) 2)) (lebesguePCAF (ball (0 : Euc d) 2)) ∧
      Revised.UniformConvergenceInf G hG.locallyFinite (ball (0 : Euc d) (3 / 2)) (volume.restrict (ball (0 : Euc d) 2))
        (ball (0 : Euc d) 1) (ball (0 : Euc d) 2) (lebesguePCAF (ball (0 : Euc d) 2)) (fun _ _ => 0) := by
  obtain ⟨G, hG, hS, hfin, hv, hsh, -, hA, -⟩ := theorem_1_8_applies (d := d) hd
  have hμ := definition_1_3_volume_restrict hd (D := ball (0 : Euc d) 2) isOpen_ball isBounded_ball
  exact ⟨G, hG, hS, hfin, hv, hsh, hμ, hA, theorem_1_8 hS hμ hG hfin (Or.inr (Or.inl ⟨hv, rfl⟩)) _ hA⟩

/-- **The printed Theorem 1.8, case (3), applies to a measure that is no multiple of Lebesgue measure**:
`µ = (1 + ‖x‖) · λ_D` (`densityMeasure`, `radialDensity`) is admissible in the printed sense (Definition 1.3, via bridge B2
from `exists_density_walk_witness`), with its PCAF `densityPCAF`, on finite cube grids with the shape condition. -/
theorem theorem_1_8_applies_density_printed (hd : 2 ≤ d) :
    ∃ (G : ℕ → OrthogonalTiling d) (hG : IsTilingSequenceFor G (ball (0 : Euc d) 2)),
      (∀ n, Finite (G n).V) ∧ definition_1_6 G ∧
      definition_1_3 (ball (0 : Euc d) 2) (densityMeasure (ball (0 : Euc d) 2) radialDensity) ∧
      (∀ k : ℝ≥0∞, densityMeasure (ball (0 : Euc d) 2) radialDensity ≠ k • volume.restrict (ball (0 : Euc d) 2)) ∧
      Revised.UniformConvergenceInf G hG.locallyFinite (ball (0 : Euc d) (3 / 2))
        (densityMeasure (ball (0 : Euc d) 2) radialDensity) (ball (0 : Euc d) 1) (ball (0 : Euc d) 2)
        (densityPCAF (ball (0 : Euc d) 2) radialDensity) (fun _ _ => 0) := by
  obtain ⟨G, -, -, hG, hfin, hshape, -, hadm, hA, -, hne⟩ := exists_density_walk_witness (d := d) hd
  have hsh : definition_1_6 G := (definition_1_6_iff hG.bounded).2 hshape
  have hμ : definition_1_3 (ball (0 : Euc d) 2) (densityMeasure (ball (0 : Euc d) 2) radialDensity) :=
    (definition_1_3_iff_isAdmissible hd isOpen_ball isBounded_ball).2 hadm
  exact ⟨G, hG, hfin, hsh, hμ, hne, theorem_1_8 (domains_ball hd) hμ hG hfin (Or.inr (Or.inr hsh)) _ hA⟩

/-- **The hypotheses of the printed Theorem 7.1 and Remark 7.5 are satisfiable** in every dimension `d ≥ 2`: the witness of
`theorem_7_1_applies` (finite cube grids with the shape condition, `µ = λ_D`, `lebesguePCAF`, empty hence totally
disconnected singular sets), with `µ = λ_D` admissible in the printed sense (`definition_1_3_volume_restrict`). The
conclusions contain the existence of the walk families and (in `remark_7_5`) of their continuous versions, so
`theorem_7_1` and `remark_7_5` are not vacuous. -/
theorem theorem_7_1_applies_printed (hd : 2 ≤ d) :
    ∃ (G : ℕ → OrthogonalTiling d) (_ : IsTilingSequenceFor G (ball (0 : Euc d) 2)),
      Revised.Domains d (ball (0 : Euc d) 1) (ball (0 : Euc d) (3 / 2)) (ball (0 : Euc d) 2) ∧
      definition_1_3 (ball (0 : Euc d) 2) (volume.restrict (ball (0 : Euc d) 2)) ∧
      Section7Conditions G (ball (0 : Euc d) 2) (volume.restrict (ball (0 : Euc d) 2)) ∧
      IsRevuzPCAF (ball (0 : Euc d) 2) (volume.restrict (ball (0 : Euc d) 2)) (lebesguePCAF (ball (0 : Euc d) 2)) ∧
      (∀ n, IsTotallyDisconnected (definition_1_1_singularitySet (G n))) := by
  obtain ⟨G, hG, hS, -, hcond, hA, hX⟩ := theorem_7_1_applies (d := d) hd
  exact ⟨G, hG, hS, definition_1_3_volume_restrict hd isOpen_ball isBounded_ball, hcond, hA, hX⟩

/-- **The hypotheses of the printed Corollary 9.13 are satisfiable** in every dimension `d ≥ 2`: `U = B_1(0)` (a bounded
`C²` domain), `D = B_2(0)`, `µ = λ_D` (it satisfies (9.1) with `δ = 1/2`, `hasDecayBound_volume_restrict`, and is admissible
in the printed sense, `definition_1_3_volume_restrict`), its PCAF `lebesguePCAF D`, and `K = B̄_{1/2}(0)`; (9.29) holds. -/
theorem corollary_9_13_applies (hd : 2 ≤ d) :
    ∃ (μ : Measure (Euc d)) (A δ : ℝ), Section91Setting μ A δ ∧ IsBoundedC2Domain (ball (0 : Euc d) 1) ∧
      closure (ball (0 : Euc d) 1) ⊆ ball (0 : Euc d) 2 ∧ IsRevuzPCAF (ball (0 : Euc d) 2) μ (lebesguePCAF (ball (0 : Euc d) 2)) ∧
      definition_1_3 (ball (0 : Euc d) 2) μ ∧ IsCompact (closedBall (0 : Euc d) (1 / 2)) ∧
      closedBall (0 : Euc d) (1 / 2) ⊆ ball (0 : Euc d) 1 ∧
      Tendsto (fun ε : ℝ => ⨆ z ∈ closedBall (0 : Euc d) (1 / 2), euclideanWienerLaw d
        {w | (lebesguePCAF (ball (0 : Euc d) 2) (startAt z w)
          (pathExitTime (ball (0 : Euc d) 1) (startAt z w)).toNNReal : ℝ) ≤ ε}) (𝓝[>] 0) (𝓝 0) := by
  have hd1 : 1 ≤ d := by omega
  set D : Set (Euc d) := ball (0 : Euc d) 2 with hDdef
  have hD : IsOpen D := isOpen_ball
  have hDb : Bornology.IsBounded D := isBounded_ball
  have hδd : (1 / 2 : ℝ) ≤ d := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    linarith
  have hdec := hasDecayBound_volume_restrict hd1 hDb (by norm_num : (0 : ℝ) ≤ 1 / 2) hδd
  have hApos : 0 < max (volume.real (ball (0 : Euc d) 1)) (volume.real D) := by
    refine lt_max_of_lt_left ?_
    rw [measureReal_def]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hS : Section91Setting (volume.restrict D) (max (volume.real (ball (0 : Euc d) 1)) (volume.real D)) (1 / 2) :=
    ⟨hApos, by norm_num, by norm_num, hdec⟩
  have hU := isBoundedC2Domain_ball (0 : Euc d) (R := 1) one_pos
  have hUD : closure (ball (0 : Euc d) 1) ⊆ D :=
    (closure_ball_subset_closedBall).trans (closedBall_subset_ball (by norm_num))
  have hA := isRevuzPCAF_lebesguePCAF (d := d) (D := D) hD
  have hμ := definition_1_3_volume_restrict hd hD hDb
  have hK : IsCompact (closedBall (0 : Euc d) (1 / 2)) := isCompact_closedBall 0 _
  have hKU : closedBall (0 : Euc d) (1 / 2) ⊆ ball (0 : Euc d) 1 := closedBall_subset_ball (by norm_num)
  exact ⟨volume.restrict D, _, _, hS, hU, hUD, hA, hμ, hK, hKU,
    corollary_9_13 hd hS hU hD hDb hUD hA hμ hK hKU⟩

end ParameterizedWalk.Paper
