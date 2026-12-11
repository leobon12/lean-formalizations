import ParameterizedWalk.Paper.S1Coupling
import ParameterizedWalk.Revised.M2Convergence
import ParameterizedWalk.NonVacuity.LiteralWitness
import ParameterizedWalk.Revised.FullSupport

/-!
# Theorems 1.8, 1.9 and Remark 1.12 of the revised paper (packet PW2-M2)

Revised paper of 7 Dec 2026 (`source/parameterized-walk-2026-12-07.pdf`), §1.4, PDF pp. 4–6. Rulings W30–W38.

The setting is the one of `theorem_1_11` (packet PW2-M1, `Revised/Setting.lean`): domains `U ⋐ V ⋐ D`
(`Revised.Domains`), tilings `IsTilingSequenceFor G D`, the walk `X̃^n` reflected off `∞` on `(V̄_n[V], Ē_n[V])` with rate
`π(v)/µ(P_v)` (`IsParamWalk (G n) _ V µ`), the printed start rule (`Revised.startRule`). New here (survey A, gaps M3, M5):

* the space `C_∞` of continuous paths with a finite limit at `∞`, the uniform metric, its Borel σ-algebra and the
  Prokhorov distance `d^Pr` of that metric (`Revised.PathInf`, `Revised.PathInf.prokhorovDist`, `Revised/M2PathSpace.lean`);
* `X^n` redefined at its `∞`-times to be continuous is a continuous version `Y` (`IsInterpolatedWalkVersion`), and the printed
  `τ^n_U = inf{t ≥ 0 : X^n_t ∉ U ∪ {∞}}`, defined after the redefinition, is the exit time of `Y` from `U`; `µ^{n,z}` is the law
  on `C_∞` of `Y` stopped there (`Revised.stoppedLaw`), `µ^z` that of `X` stopped at `τ_U` (`Revised.targetLawInf`);
* the conclusion (1.17)/(1.18) is `Revised.UniformConvergenceInf`.

The uniform metric is not derivable from the sealed statements (they use the local metric `ρ` and the exit time of the
unmodified walk); the entries are derived from the internal coupling of Theorem 7.1 (`Revised/M2Convergence.lean`).

The PCAF of `µ` is every `A` with `IsRevuzPCAF D µ A`; its full support is derived from admissibility, not assumed (ruling
W39, packet PW2-FX1: `Revised.Domains.hasFullSupport`, `Revised.Domains.hasFullSupport_volume`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology

open BouRabeeGwynne ReflectedWalk

namespace ParameterizedWalk.Paper

variable {d : ℕ}

/-! ## Theorem 1.8 -/

/-- **Theorem 1.8** (Uniform Convergence for Finite Tilings), with "`µ` admissible" read as the frozen `IsAdmissible`.
Revised paper, PDF p. 5.
Printed: in the setting of §1.4, suppose each `G_n` is finite and (1) `d = 2` and `µ = λ_d`, or (2) the sequence of tilings
satisfies the volume condition and `µ = λ_d`, or (3) it satisfies the shape condition; then
`lim_{n→∞} sup_{z∈U} d^Pr(µ^{n,z}, µ^z) = 0` (1.17), where `µ^{n,z}`, `µ^z` are the laws of `(X^n_{t∧τ^n_U})_{t≥0}` from `z^n`
and of `(X_{t∧τ_U})_{t≥0}` from `z`, measures on the continuous paths with a finite limit at `∞`, and `d^Pr` is the Prokhorov
distance of the uniform metric.
Lean: encoding (rulings W38, W39: this companion reads the printed "`µ` admissible" as the frozen `IsAdmissible`; the entry
`theorem_1_8`, with the printed Definition 1.3, is derived from it in `Paper/S1Printed.lean` by bridge B1,
`definition_1_3.isAdmissible`). Setting as in `theorem_1_11`: `Revised.Domains`,
`IsTilingSequenceFor` (covering `D` with zero perimeter at `∞`, bounded, mesh `→ 0`), the walk `IsParamWalk (G n) _ V µ` on
`(V̄_n[V], Ē_n[V])`, `z^n = Revised.startRule` for arbitrary enumerations `e n` (for an injective `e n`, exactly the printed rule),
`X` the speed-2 Brownian motion time-changed by "the PCAF corresponding to `µ`", read as every `A` with `IsRevuzPCAF D µ A`
(unique up to indistinguishability, `IsRevuzPCAF.ae_eq_measurePCAF`), whose full support is derived from `IsAdmissible`, not
assumed (ruling W39: `Revised.Domains.hasFullSupport`); conditions (2), (3) in printed form (`definition_1_7`,
`definition_1_6`). `X^n` redefined at the `∞`-times is every continuous version `Y` of the interpolated walk (ruling W16),
`τ^n_U` is the exit time of `Y` from `U` (the printed definition, after the redefinition; survey A gap M5),
`C_∞ = Revised.PathInf` with the uniform metric and its Borel σ-algebra,
`d^Pr = Revised.PathInf.prokhorovDist` (Lévy–Prokhorov). The conclusion `Revised.UniformConvergenceInf` states that `µ^z` and
every `µ^{n,z}` (large `n`) are laws on `C_∞` (a.s. finite limit at `∞`, a.e. measurable), that the walk and its versions exist
for large `n`, and (1.17) as `Tendsto (sup_{z ∈ U} d^Pr) → 0` in `ℝ≥0∞`, the supremum also over all walk families and versions.
Proof: `Revised.uniformConvergenceInf_of_totallyDisconnected` (a finite tiling has an empty singular set), with the full
support of `A` from `Revised.Domains.hasFullSupport`: the coupling bound `Revised.prokhorovDist_stoppedLaw_le` (pathwise
`Revised.dist_stoppedPath_le`, boundary regularity `Revised.exists_targetGood` from Lemma 7.4), the couplings
`Revised.eventually_exists_coupling` (Theorem 7.1 `theorem71_of_prop62 prop62Input_holds`,
Theorem 7.D(c) `exists_coupling_refGraph_of_outer`, Lemma 2.22 `Revised.exists_coupling_outer_of_coupling`, boundary starts). -/
theorem theorem_1_8_of_isAdmissible {U V D : Set (Euc d)} (hS : Revised.Domains d U V D) {μ : Measure (Euc d)}
    (hμ : IsAdmissible D μ) {G : ℕ → OrthogonalTiling d} (hG : IsTilingSequenceFor G D) (hfinite : ∀ n, Finite (G n).V)
    (hcase : (d = 2 ∧ μ = volume.restrict D) ∨ (definition_1_7 G ∧ μ = volume.restrict D) ∨ definition_1_6 G)
    (e : (n : ℕ) → (G n).V → ℕ) {A : BrownianPath d → ℝ≥0 → ℝ≥0} (hA : IsRevuzPCAF D μ A) :
    Revised.UniformConvergenceInf G hG.locallyFinite V μ U D A e := by
  have hd1 : 1 ≤ d := by have := hS.two_le; omega
  refine Revised.uniformConvergenceInf_of_totallyDisconnected hS hμ hG ?_ (fun n => ?_) e hA (hS.hasFullSupport hμ hA)
  · rcases hcase with ⟨h2, hL⟩ | ⟨hV, hL⟩ | hshape
    · exact Or.inl ⟨hL, Or.inl h2⟩
    · exact Or.inl ⟨hL, Or.inr (Or.inl ⟨hfinite, (definition_1_7_iff hd1 hG.mesh hG.bounded).1 hV⟩)⟩
    · exact Or.inr ⟨hfinite, (definition_1_6_iff hG.bounded).1 hshape⟩
  · have := hfinite n
    exact isTotallyDisconnected_singularSet_of_finite

/-! ## Theorem 1.9 -/

/-- **Theorem 1.9** (Uniform Convergence for Infinite Tilings). Revised paper, PDF p. 5.
Printed: in the setting of §1.4, suppose that `µ = λ_d` and either `d = 2`, or the sequence of tilings satisfies the shape
condition and the singular set of `G_n` is totally disconnected for all `n`; then `lim_{n→∞} sup_{z∈U} d^Pr(µ^{n,z}, µ^z) = 0`
(1.18).
Lean: encoding, as `theorem_1_8_of_isAdmissible`, with `µ = λ_d` restricted to `D` (`volume.restrict D`, as printed in §1.4);
the PCAF is every `A` with `IsRevuzPCAF D λ_D A`, its full support derived (ruling W39:
`Revised.Domains.hasFullSupport_volume`).
The standing "admissible measure `µ`" of §1.4 is left out because it holds for `µ = λ_D`: `λ_D` satisfies the printed
Definition 1.3 (decay condition and full quasi-support: `definition_1_3_volume_restrict`, `Paper/S1Printed.lean`) and the
frozen `IsAdmissible` (`isAdmissible_volume_restrict`); leaving it out does not change the statement. The singular set is
`definition_1_1_singularitySet` (= `singularSet`). The walk may reach the singular set, at an `∞`-time, on `∂U`: there the
printed `τ^n_U` (exit time of the continuous version) can be smaller than the exit time of the unmodified walk (gap M5); the
coupling bound covers this by the boundary regularity of `X`.
Proof: `Revised.uniformConvergenceInf_of_totallyDisconnected` with `isAdmissible_volume_restrict` and
`Revised.Domains.hasFullSupport_volume`; for `d = 2` the singular sets are totally disconnected
(`IsTilingSequenceFor.isTotallyDisconnected_singularSet_of_dim_two`, Remark 1.10); conditions as for
`theorem_1_8_of_isAdmissible` (Theorem 7.1 under (A1) or (A3)). -/
theorem theorem_1_9 {U V D : Set (Euc d)} (hS : Revised.Domains d U V D) {G : ℕ → OrthogonalTiling d}
    (hG : IsTilingSequenceFor G D)
    (hcase : d = 2 ∨ (definition_1_6 G ∧ ∀ n, IsTotallyDisconnected (definition_1_1_singularitySet (G n))))
    (e : (n : ℕ) → (G n).V → ℕ) {A : BrownianPath d → ℝ≥0 → ℝ≥0} (hA : IsRevuzPCAF D (volume.restrict D) A) :
    Revised.UniformConvergenceInf G hG.locallyFinite V (volume.restrict D) U D A e := by
  have hμ : IsAdmissible D (volume.restrict D) := isAdmissible_volume_restrict hS.isOpen_D
  refine Revised.uniformConvergenceInf_of_totallyDisconnected hS hμ hG ?_ ?_ e hA (hS.hasFullSupport_volume hA)
  · rcases hcase with h2 | ⟨hshape, -⟩
    · exact Or.inl ⟨rfl, Or.inl h2⟩
    · exact Or.inl ⟨rfl, Or.inr (Or.inr ((definition_1_6_iff hG.bounded).1 hshape))⟩
  · rcases hcase with h2 | ⟨-, hX⟩
    · exact fun n => hG.isTotallyDisconnected_singularSet_of_dim_two h2 n
    · exact hX

/-! ## Remark 1.12 -/

/-- **Remark 1.12, the implication from the couplings of Theorem 1.11** (any admissible `µ`, read as the frozen `IsAdmissible`
as in `theorem_1_8_of_isAdmissible`, and every PCAF `A` of `µ` (`IsRevuzPCAF D µ A`); the full support of `A` is derived,
not assumed (ruling W39: `Revised.Domains.hasFullSupport`)). If, for the walk families `𝓧` on `(V̄_n[V], Ē_n[V])`, the
couplings `Q` satisfy the conclusion of Theorem 1.11 (for all large `n` and `z ∈ U`, `Q n z` couples the walk from `z^n` with
the Wiener law, and (1.19) holds for every `ε > 0`, with the outer measure as in `theorem_1_11`), and the walk can be extended
continuously at its `∞`-times (continuous versions `Y n v`, `v = z^n`), then `µ^{n,z}` (the law of `Y n z^n` stopped at its
exit from `U`) is a law on `C_∞` for all large `n`, and `lim_n sup_{z ∈ U} d^Pr(µ^{n,z}, µ^z) = 0` for the uniform metric.
Proof: `Revised.tendsto_prokhorovDist_of_coupling` and `Revised.Domains.hasFullSupport`. -/
theorem remark_1_12_of_coupling {U V D : Set (Euc d)} (hS : Revised.Domains d U V D) {G : ℕ → OrthogonalTiling d}
    (hG : IsTilingSequenceFor G D) (e : (n : ℕ) → (G n).V → ℕ) {μ : Measure (Euc d)} (hμ : IsAdmissible D μ)
    {A : BrownianPath d → ℝ≥0 → ℝ≥0} (hA : IsRevuzPCAF D μ A) (𝓧 : (n : ℕ) → ProcessFamily (closedCellsMeeting (G n) V))
    (Q : (n : ℕ) → Euc d → Measure ((𝓧 n).Ω × BrownianPath d))
    (hQ : ∀ᶠ n in atTop, ∀ z ∈ U, ∃ v, Revised.startRule (G n) V (e n) z = some v ∧ IsProbabilityMeasure (Q n z) ∧
      (Q n z).map Prod.fst = (𝓧 n).P v ∧ (Q n z).map Prod.snd = euclideanWienerLaw d)
    (h119 : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => ⨆ z ∈ U, Q n z {p | ENNReal.ofReal ε ≤
      ⨆ t ∈ {t : ℝ≥0 | (𝓧 n).X (stopTime t (interpolatedExitTime
            (fun v : closedCellsMeeting (G n) V => (G n).pos v) U ((𝓧 n).trajectory p.1))) p.1 ≠ none},
        edist (interpolatedPosition (fun v : closedCellsMeeting (G n) V => (G n).pos v) ((𝓧 n).trajectory p.1)
            (stopTime t (interpolatedExitTime (fun v : closedCellsMeeting (G n) V => (G n).pos v) U
              ((𝓧 n).trajectory p.1))))
          ((targetPath U D A z p.2).path t)}) atTop (𝓝 0))
    (Y : (n : ℕ) → closedCellsMeeting (G n) V → (𝓧 n).Ω → C(ℝ≥0, Euc d))
    (hY : ∀ᶠ n in atTop, ∀ z ∈ U, ∀ v, Revised.startRule (G n) V (e n) z = some v →
      IsInterpolatedWalkVersion (G n) (hG.locallyFinite n) V μ v (𝓧 n) (Y n v)) :
    (∀ᶠ n in atTop, ∀ z ∈ U, ∀ v, Revised.startRule (G n) V (e n) z = some v →
      (∀ᵐ ω ∂(𝓧 n).P v, ∃ L, Tendsto (stoppedPath U (Y n v ω)).path atTop (𝓝 L)) ∧
        AEMeasurable (fun ω => Revised.PathInf.ofPath (stoppedPath U (Y n v ω)).path) ((𝓧 n).P v)) ∧
    Tendsto (fun n => ⨆ z ∈ U, ⨆ v ∈ {v | Revised.startRule (G n) V (e n) z = some v},
      Revised.PathInf.prokhorovDist (Revised.stoppedLaw ((𝓧 n).P v) U (Y n v)) (Revised.targetLawInf U D A z))
      atTop (𝓝 0) :=
  Revised.tendsto_prokhorovDist_of_coupling hS hG e hA (hS.hasFullSupport hμ hA) 𝓧 Q hQ h119 Y hY

/-- **Remark 1.12**. Revised paper, PDF p. 6.
Printed: "If it is possible to extend `X^n_t` to be continuous at the infinite times, then the above theorem would imply
uniform convergence in `C([0, ∞), ℝ^d)` topology in the sense of the previous two theorems."
Lean: encoding of the implication, in the setting of Theorem 1.11 (as `theorem_1_11`: shape condition `definition_1_6`,
`µ = λ_d`, no assumption on the singular sets), with "continuous extension at the infinite times" = a continuous version of the
interpolated walk (`IsInterpolatedWalkVersion`) and "uniform convergence in the sense of Theorems 1.8, 1.9" = the Prokhorov
distance of the uniform metric on `C_∞`, `τ^n_U` the exit time of the extension; `X` is time-changed by every PCAF `A` of
`λ_D` (`IsRevuzPCAF D λ_D A`), whose full support is derived, not assumed (ruling W39:
`Revised.Domains.hasFullSupport_volume`):
(i) for walk families `𝓧` and extensions `Y` from the printed starts, Theorem 1.11 implies the convergence: its couplings
(`theorem_1_11`) and `remark_1_12_of_coupling`;
(ii) if every walk on `(V̄_n[V], Ē_n[V])` from `z^n` can be extended (for all large `n`), the conclusion of Theorems 1.8, 1.9 holds
in their "every version" form (`Revised.UniformConvergenceInf`).
The implication is not immediate as printed: (1.19) gives no control of `X` after `τ^n_U` when the walk leaves `U` at an
`∞`-time; the missing input is the boundary regularity of `X` (Lemma 7.4, `Revised.exists_targetGood`), a property of `X` alone.
Proof: (i) `theorem_1_11` and `remark_1_12_of_coupling` (`Revised.tendsto_prokhorovDist_of_coupling`) with
`isAdmissible_volume_restrict`; (ii) `Revised.uniformConvergenceInf_of_versions` (Theorem 7.1 under (A3)) and
`Revised.Domains.hasFullSupport_volume`. -/
theorem remark_1_12 :
    (∀ {U V D : Set (Euc d)} (_ : Revised.Domains d U V D) {G : ℕ → OrthogonalTiling d} (hG : IsTilingSequenceFor G D),
      definition_1_6 G → ∀ (e : (n : ℕ) → (G n).V → ℕ) {A : BrownianPath d → ℝ≥0 → ℝ≥0},
      IsRevuzPCAF D (volume.restrict D) A →
      ∀ 𝓧 : (n : ℕ) → ProcessFamily (closedCellsMeeting (G n) V),
        (∀ᶠ n in atTop, IsParamWalk (G n) (hG.locallyFinite n) V (volume.restrict D) (𝓧 n)) →
      ∀ Y : (n : ℕ) → closedCellsMeeting (G n) V → (𝓧 n).Ω → C(ℝ≥0, Euc d),
        (∀ᶠ n in atTop, ∀ z ∈ U, ∀ v, Revised.startRule (G n) V (e n) z = some v →
          IsInterpolatedWalkVersion (G n) (hG.locallyFinite n) V (volume.restrict D) v (𝓧 n) (Y n v)) →
        (∀ᶠ n in atTop, ∀ z ∈ U, ∀ v, Revised.startRule (G n) V (e n) z = some v →
          (∀ᵐ ω ∂(𝓧 n).P v, ∃ L, Tendsto (stoppedPath U (Y n v ω)).path atTop (𝓝 L)) ∧
            AEMeasurable (fun ω => Revised.PathInf.ofPath (stoppedPath U (Y n v ω)).path) ((𝓧 n).P v)) ∧
        Tendsto (fun n => ⨆ z ∈ U, ⨆ v ∈ {v | Revised.startRule (G n) V (e n) z = some v},
          Revised.PathInf.prokhorovDist (Revised.stoppedLaw ((𝓧 n).P v) U (Y n v)) (Revised.targetLawInf U D A z))
          atTop (𝓝 0)) ∧
    (∀ {U V D : Set (Euc d)} (_ : Revised.Domains d U V D) {G : ℕ → OrthogonalTiling d} (hG : IsTilingSequenceFor G D),
      definition_1_6 G → ∀ (e : (n : ℕ) → (G n).V → ℕ) {A : BrownianPath d → ℝ≥0 → ℝ≥0},
      IsRevuzPCAF D (volume.restrict D) A →
      (∀ᶠ n in atTop, ∀ z ∈ U, ∀ v, Revised.startRule (G n) V (e n) z = some v →
        ∀ 𝓧 : ProcessFamily (closedCellsMeeting (G n) V),
          IsParamWalk (G n) (hG.locallyFinite n) V (volume.restrict D) 𝓧 →
          ∃ Y : 𝓧.Ω → C(ℝ≥0, Euc d), IsInterpolatedWalkVersion (G n) (hG.locallyFinite n) V (volume.restrict D) v 𝓧 Y) →
      Revised.UniformConvergenceInf G hG.locallyFinite V (volume.restrict D) U D A e) := by
  refine ⟨fun {U V D} hS {G} hG hshape e {A} hA 𝓧 hw Y hY => ?_, fun {U V D} hS {G} hG hshape e {A} hA hext => ?_⟩
  · obtain ⟨Q, hQ, h119⟩ := (theorem_1_11 hS hG hshape e hA).2 𝓧 hw
    exact remark_1_12_of_coupling hS hG e (isAdmissible_volume_restrict hS.isOpen_D) hA 𝓧 Q hQ h119 Y hY
  · exact Revised.uniformConvergenceInf_of_versions hS (isAdmissible_volume_restrict hS.isOpen_D) hG
      (Or.inl ⟨rfl, Or.inr (Or.inr ((definition_1_6_iff hG.bounded).1 hshape))⟩) e hA (hS.hasFullSupport_volume hA) hext

/-! ## Non-vacuity -/

/-- **The hypotheses of Theorem 1.8 are satisfiable** in every dimension `d ≥ 2`, by finite tilings with both the volume and
the shape condition (cases (2) and (3); case (1) as well when `d = 2`): the balls of `domains_ball`, the cube grids of
`NonVacuity/CubeGrid.lean`, `µ = λ_D` and its PCAF `lebesguePCAF`. The conclusion contains the existence of the walk and of its
continuous versions, so `theorem_1_8_of_isAdmissible` is not vacuous. -/
theorem theorem_1_8_applies (hd : 2 ≤ d) :
    ∃ (G : ℕ → OrthogonalTiling d) (hG : IsTilingSequenceFor G (ball (0 : Euc d) 2)),
      Revised.Domains d (ball (0 : Euc d) 1) (ball (0 : Euc d) (3 / 2)) (ball (0 : Euc d) 2) ∧ (∀ n, Finite (G n).V) ∧
      definition_1_7 G ∧ definition_1_6 G ∧
      IsAdmissible (ball (0 : Euc d) 2) (volume.restrict (ball (0 : Euc d) 2)) ∧
      IsRevuzPCAF (ball (0 : Euc d) 2) (volume.restrict (ball (0 : Euc d) 2)) (lebesguePCAF (ball (0 : Euc d) 2)) ∧
      Revised.UniformConvergenceInf G hG.locallyFinite (ball (0 : Euc d) (3 / 2)) (volume.restrict (ball (0 : Euc d) 2))
        (ball (0 : Euc d) 1) (ball (0 : Euc d) 2) (lebesguePCAF (ball (0 : Euc d) 2)) (fun _ _ => 0) := by
  obtain ⟨G, -, hG, hfin, hshape, hvol, -, -⟩ := exists_walk_witness (d := d) hd
  have hd1 : 1 ≤ d := by omega
  have hsh : definition_1_6 G := (definition_1_6_iff hG.bounded).2 hshape
  have hv : definition_1_7 G := (definition_1_7_iff hd1 hG.mesh hG.bounded).2 hvol
  have hμ := isAdmissible_volume_restrict (d := d) (D := ball (0 : Euc d) 2) isOpen_ball
  have hA := isRevuzPCAF_lebesguePCAF (d := d) (D := ball (0 : Euc d) 2) isOpen_ball
  exact ⟨G, hG, domains_ball hd, hfin, hv, hsh, hμ, hA,
    theorem_1_8_of_isAdmissible (domains_ball hd) hμ hG hfin (Or.inr (Or.inl ⟨hv, rfl⟩)) _ hA⟩

/-- **Theorem 1.8, case (3), applies to a measure that is no multiple of Lebesgue measure**: `µ = (1 + ‖x‖) · λ_D` with its
PCAF (`exists_density_walk_witness`), on the finite cube grids with the shape condition. -/
theorem theorem_1_8_applies_density (hd : 2 ≤ d) :
    ∃ (G : ℕ → OrthogonalTiling d) (hG : IsTilingSequenceFor G (ball (0 : Euc d) 2)),
      (∀ n, Finite (G n).V) ∧ definition_1_6 G ∧
      (∀ k : ℝ≥0∞, densityMeasure (ball (0 : Euc d) 2) radialDensity ≠ k • volume.restrict (ball (0 : Euc d) 2)) ∧
      Revised.UniformConvergenceInf G hG.locallyFinite (ball (0 : Euc d) (3 / 2))
        (densityMeasure (ball (0 : Euc d) 2) radialDensity) (ball (0 : Euc d) 1) (ball (0 : Euc d) 2)
        (densityPCAF (ball (0 : Euc d) 2) radialDensity) (fun _ _ => 0) := by
  obtain ⟨G, -, -, hG, hfin, hshape, -, hadm, hA, -, hne⟩ := exists_density_walk_witness (d := d) hd
  have hsh : definition_1_6 G := (definition_1_6_iff hG.bounded).2 hshape
  exact ⟨G, hG, hfin, hsh, hne,
    theorem_1_8_of_isAdmissible (domains_ball hd) hadm hG hfin (Or.inr (Or.inr hsh)) _ hA⟩

/-- **The hypotheses of Theorem 1.9 are satisfiable by infinite tilings** in every dimension `d ≥ 2`: tilings of `D = B(0, 2)`
with the shape condition, infinitely many tiles and singular set `X_n = {0}` (totally disconnected), from
`exists_isTilingSequenceFor_shapeCondition_singularSet_eq_of_hasThinCovers`; `µ = λ_D` and its PCAF `lebesguePCAF`. -/
theorem theorem_1_9_applies (hd : 2 ≤ d) :
    ∃ (G : ℕ → OrthogonalTiling d) (hG : IsTilingSequenceFor G (ball (0 : Euc d) 2)),
      (∀ n, ¬ Finite (G n).V) ∧ definition_1_6 G ∧
      (∀ n, IsTotallyDisconnected (definition_1_1_singularitySet (G n))) ∧
      IsRevuzPCAF (ball (0 : Euc d) 2) (volume.restrict (ball (0 : Euc d) 2)) (lebesguePCAF (ball (0 : Euc d) 2)) ∧
      Revised.UniformConvergenceInf G hG.locallyFinite (ball (0 : Euc d) (3 / 2)) (volume.restrict (ball (0 : Euc d) 2))
        (ball (0 : Euc d) 1) (ball (0 : Euc d) 2) (lebesguePCAF (ball (0 : Euc d) 2)) (fun _ _ => 0) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨G, hG, hshape, hX⟩ := exists_isTilingSequenceFor_shapeCondition_singularSet_eq_of_hasThinCovers hd1
    (isBounded_ball (x := (0 : Euc d)) (r := 2)) isCompact_singleton (singleton_nonempty 0) (interior_singleton_zero hd1)
    (hasThinCovers_singleton hd)
  have hsh : definition_1_6 G := (definition_1_6_iff hG.bounded).2 hshape
  have hTD : ∀ n, IsTotallyDisconnected (definition_1_1_singularitySet (G n)) := fun n => by
    rw [definition_1_1_singularitySet_eq, hX n]
    exact isTotallyDisconnected_singleton
  have hinf : ∀ n, ¬ Finite (G n).V := fun n hfin => by
    have h := singularSet_eq_empty_of_finite (G n)
    rw [hX n] at h
    exact singleton_ne_empty 0 h
  have hA := isRevuzPCAF_lebesguePCAF (d := d) (D := ball (0 : Euc d) 2) isOpen_ball
  exact ⟨G, hG, hinf, hsh, hTD, hA, theorem_1_9 (domains_ball hd) hG (Or.inr ⟨hsh, hTD⟩) _ hA⟩

end ParameterizedWalk.Paper
