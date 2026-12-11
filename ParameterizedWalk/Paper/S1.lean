import ParameterizedWalk.Revised.Setting
import ParameterizedWalk.Revised.HausdorffBalls
import ParameterizedWalk.Revised.TilingConditions
import ParameterizedWalk.Revised.PDEProblems
import ParameterizedWalk.Frozen.LinftyConvergenceFiniteTilings
import ParameterizedWalk.Frozen.LinftyConvergenceInfiniteTilings
import ParameterizedWalk.Frozen.IsInterpolatedWalkVersion
import ParameterizedWalk.Path.WalkVersion

/-!
# The numbered entries of §1 of the revised paper (packet PW2-M1)

Revised paper of 7 Dec 2026 (`source/parameterized-walk-2026-12-07.pdf`), §§1.2–1.5, PDF pp. 3–6. Rulings W30–W38.

* `definition_1_1`: the singularity set (1.9) and "covers `U` with zero perimeter at `∞`" (conditions 1 and 2, (1.10));
* `remark_1_2`: condition 2 dominates the ball condition, and the ball condition is exactly `H^{d-1}(X) = 0`;
* `definition_1_6`: the shape condition; `definition_1_7`: the volume condition (1.16);
* `remark_1_10`: for `d = 2`, `H^1(X_n) = 0`, `X_n` totally disconnected, and the walk of §1.4 extends continuously;
* `theorem_1_13`, `theorem_1_14`: `L^∞` convergence of the discrete problems (1.20), (1.22), in the printed setting of §1.5,
  with `u_C` in the local class `C^{1,1-δ̄}_loc(D)` (ruling W44); `theorem_1_13_uniform`, `theorem_1_14_uniform`: their
  special cases for the uniform class (derivative Hölder on all of `D`).

Theorem 1.11 is in `ParameterizedWalk/Paper/S1Coupling.lean`. Definition 1.3, Remarks 1.4, 1.5 (tracks T6, T7) and
Theorems 1.8, 1.9, Remark 1.12 (packet PW2-M2) are not here.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology

open BouRabeeGwynne ReflectedWalk

namespace ParameterizedWalk.Paper

variable {d : ℕ}

/-! ## Definition 1.1 -/

/-- **Definition 1.1, (1.9)** (singularity set). Revised paper, PDF p. 3.
Printed: `X = {x ∈ ℝ^d : ∀ ε > 0, B_ε(x) intersects infinitely many polytopes P_v}`.
Lean: literal; it is the frozen `singularSet` (`definition_1_1_singularitySet_eq`), and the "Kuratowski limit superior"
form of the printed parenthesis is `definition_1_1_singularitySet_eq_limsup`. -/
def definition_1_1_singularitySet (T : OrthogonalTiling d) : Set (Euc d) :=
  {x | ∀ ε > (0 : ℝ), {v : T.V | ((T.cell v).carrier ∩ ball x ε).Nonempty}.Infinite}

theorem definition_1_1_singularitySet_eq (T : OrthogonalTiling d) :
    definition_1_1_singularitySet T = singularSet T := rfl

/-- The printed parenthesis of Definition 1.1: `X` is the Kuratowski limit superior of `{P_v}`, the set of points every
neighbourhood of which meets infinitely many `P_v`. -/
theorem definition_1_1_singularitySet_eq_limsup (T : OrthogonalTiling d) :
    definition_1_1_singularitySet T = {x | ∀ s ∈ 𝓝 x, {v : T.V | ((T.cell v).carrier ∩ s).Nonempty}.Infinite} := by
  ext x
  constructor
  · intro hx s hs
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hs
    refine (hx ε hε).mono fun v hv => ?_
    obtain ⟨y, hyv, hy⟩ := hv
    exact ⟨y, hyv, hball hy⟩
  · intro hx ε hε
    exact hx _ (ball_mem_nhds x hε)

/-- **Definition 1.1** (covers `U` with zero perimeter at `∞`). Revised paper, PDF p. 3.
Printed: `G` covers the open set `U` with zero perimeter at `∞` if (1) `U \ X ⊆ ⋃_v P_v` and (2) for all `ε > 0` there is a
countable collection of pairs `{(x_j, r_j)}_{j≥1}` with `X ⊆ ⋃_j B_{r_j/2}(x_j)` and
`∑_j Vol_d(\widetilde{B_{r_j}(x_j)} ∪ B_{r_j}(x_j))/r_j ≤ ε` (1.10).
Lean: literal: `X = definition_1_1_singularitySet`; condition 2 is `Revised.ZeroPerimeterPrinted` (radii `r_j > 0`, the
accent of (1.10) is the wide tilde of (1.8): `tildeRegion`). Equivalent, for `d ≥ 2`, to the frozen `CoversWithZeroPerimeter`
(families padded with radius `0`): `definition_1_1_iff`. Proof: `Revised.zeroPerimeterPrinted_iff`. -/
def definition_1_1 (T : OrthogonalTiling d) (U : Set (Euc d)) : Prop :=
  U \ definition_1_1_singularitySet T ⊆ ⋃ v, (T.cell v).carrier ∧ Revised.ZeroPerimeterPrinted T

/-- Definition 1.1 is the frozen `CoversWithZeroPerimeter` (for `d ≥ 2`). -/
theorem definition_1_1_iff (hd : 2 ≤ d) (T : OrthogonalTiling d) (U : Set (Euc d)) :
    definition_1_1 T U ↔ CoversWithZeroPerimeter T U :=
  and_congr Iff.rfl (Revised.zeroPerimeterPrinted_iff hd T)

/-! ## Remark 1.2 -/

/-- **Remark 1.2**. Revised paper, PDF p. 3.
Printed: "Condition 2 should be viewed as a condition on the `(d-1)`-dimensional Hausdorff measure of the singularity set,
modified slightly to account for the particular geometry of the tiling. In particular, if
`\widetilde{B_{r_j}(x_j)} ∪ B_{r_j}(x_j)` is replaced by `B_{r_j}(x_j)` in condition 2, this is exactly the statement that
`H^{d-1}(X) = 0`."
Lean: literal, for `d ≥ 2` (standing in §1.2): (i) condition 2 implies the ball condition (`Revised.BallCoverCondition`, the
modified sum dominates), and (ii) the ball condition is equivalent to `H^{d-1}(X) = 0`; hence condition 2 gives
`H^{d-1}(X) = 0` (`remark_1_2_hausdorffMeasure`). Proof: `Revised.ballCoverCondition_iff` (the converse direction is new:
a Hausdorff cover by sets `t_n` becomes a cover by the balls `B_{r_n/2}(x_n)`, `x_n ∈ t_n`, `r_n = 3 diam t_n + η_n`). -/
theorem remark_1_2 (hd : 2 ≤ d) (T : OrthogonalTiling d) :
    (Revised.ZeroPerimeterPrinted T → Revised.BallCoverCondition (definition_1_1_singularitySet T)) ∧
      (Revised.BallCoverCondition (definition_1_1_singularitySet T) ↔
        μH[((d - 1 : ℕ) : ℝ)] (definition_1_1_singularitySet T) = 0) := by
  refine ⟨fun h ε hε => ?_, Revised.ballCoverCondition_iff hd _⟩
  obtain ⟨x, r, hr, hcover, hsum⟩ := h ε hε
  exact ⟨x, r, hr, hcover, le_trans (ENNReal.tsum_le_tsum fun j =>
    ENNReal.div_le_div_right (measure_mono subset_union_right) _) hsum⟩

/-- Remark 1.2: condition 2 of Definition 1.1 implies `H^{d-1}(X) = 0`. -/
theorem remark_1_2_hausdorffMeasure (hd : 2 ≤ d) {T : OrthogonalTiling d} (h : Revised.ZeroPerimeterPrinted T) :
    μH[((d - 1 : ℕ) : ℝ)] (definition_1_1_singularitySet T) = 0 :=
  (remark_1_2 hd T).2.1 ((remark_1_2 hd T).1 h)

/-! ## Definitions 1.6 and 1.7 -/

/-- **Definition 1.6** (shape condition). Revised paper, PDF p. 5.
Printed: "the sequence of tilings satisfies the shape condition if there exist `C, α > 0` so that for all `n` and `v ∈ V_n`,
`diam(Q_v) ≤ C Vol_d(Q_v)^α`".
Lean: literal (`Metric.diam`, `volume` of the star cell `Q_v = starCell`, (1.2)). Equivalent to the frozen `ShapeCondition`
(stated in `ℝ≥0∞`, free of junk values) for tilings with bounded union of cells, as in §1.4: `definition_1_6_iff`.
Proof: `Revised.ediam_le_iff_diam_le`, `Revised.isBounded_starCell`. -/
def definition_1_6 (G : ℕ → OrthogonalTiling d) : Prop :=
  ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ n (v : (G n).V),
    Metric.diam (starCell (G n) v) ≤ C * (volume (starCell (G n) v)).toReal ^ α

/-- Definition 1.6 is the frozen `ShapeCondition` for tilings with bounded unions of cells. -/
theorem definition_1_6_iff {G : ℕ → OrthogonalTiling d} (hb : ∀ n, Bornology.IsBounded (⋃ v, ((G n).cell v).carrier)) :
    definition_1_6 G ↔ ShapeCondition G := by
  constructor
  · rintro ⟨C, α, hC, hα, h⟩
    exact ⟨C, α, hC, hα, fun n v =>
      (Revised.ediam_le_iff_diam_le (Revised.isBounded_starCell (hb n) v) hC hα).2 (h n v)⟩
  · rintro ⟨C, α, hC, hα, h⟩
    exact ⟨C, α, hC, hα, fun n v =>
      (Revised.ediam_le_iff_diam_le (Revised.isBounded_starCell (hb n) v) hC hα).1 (h n v)⟩

/-- **Definition 1.7** (volume condition). Revised paper, PDF p. 5.
Printed: "the sequence of tilings satisfies the volume condition if all but finitely many of the graphs `G_n` are finite and
there exists `0 < α < 1` such that `lim_{n→∞} -ε_n^α log(min_{v∈V_n} Vol_d(P_v)) = 0`" (1.16), `ε_n = sup_v diam(P_v)`.
Lean: literal; `min_v Vol_d(P_v)` is `minCellVolume` (the infimum, a minimum on the finite `G_n`), `ε_n` is BRG's `mesh`.
Equivalent to the frozen `VolumeCondition` when the mesh tends to `0` and the tilings are bounded (§1.4):
`definition_1_7_iff`. Proof: `volumeCondition_iff_volumeLimitCondition`, `Revised.finite_of_le_volume_cell` (a bounded
tiling with cells of volume `≥ e^{-q}` is finite), `Revised.minCellVolume_pos_of_finite`. -/
def definition_1_7 (G : ℕ → OrthogonalTiling d) : Prop :=
  (∀ᶠ n in atTop, Finite (G n).V) ∧ ∃ α : ℝ, 0 < α ∧ α < 1 ∧
    Tendsto (fun n => -(((G n).mesh.toReal) ^ α * Real.log (minCellVolume (G n)).toReal)) atTop (𝓝 0)

/-- Definition 1.7 is the frozen `VolumeCondition`, for bounded tilings with mesh tending to `0`. -/
theorem definition_1_7_iff (hd : 1 ≤ d) {G : ℕ → OrthogonalTiling d} (hmesh : MeshTendsToZero G)
    (hb : ∀ n, Bornology.IsBounded (⋃ v, ((G n).cell v).carrier)) : definition_1_7 G ↔ VolumeCondition G := by
  constructor
  · rintro ⟨hfin, α, hα0, hα1, hlim⟩
    refine VolumeLimitCondition.volumeCondition ⟨α, hα0, hα1, ?_, hlim⟩
    filter_upwards [hfin] with n hn
    exact Revised.minCellVolume_pos_of_finite (G n)
  · intro h
    obtain ⟨α, hα0, hα1, hpos, hlim⟩ := h.volumeLimitCondition hd hmesh
    refine ⟨?_, α, hα0, hα1, hlim⟩
    obtain ⟨-, -, -, q, -, hq⟩ := h
    filter_upwards [hq] with n hn
    exact Revised.finite_of_le_volume_cell (G n) (hb n) (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' hn

/-! ## Remark 1.10 -/

/-- **Remark 1.10**. Revised paper, PDF p. 5.
Printed: "When `d = 2` by the zero perimeter at `∞` condition we have that `H^1({Singular Set of G_n}) = 0` for all `n ≥ 1`
and hence the singular set of `G_n` is totally disconnected for all `n ≥ 1`. Thus by Proposition 3.14, we can extend
`(X^n_t)_{t≥0}` to be continuous." (The last sentence of the remark is a heuristic lead-in to Theorem 1.11.)
Lean: literal, in the setting of §1.4 (`Revised.Domains`, `IsTilingSequenceFor`): for `d = 2`, every `G_n` has `H^1(X_n) = 0`
and totally disconnected `X_n`, and every walk family on `(V̄_n[V], Ē_n[V])` (for any `µ`) has, from every start, a continuous
version of its interpolation (`IsInterpolatedWalkVersion`: the values at the `∞`-times redefined). Proof:
`hausdorffMeasure_singularSet_eq_zero`, `isTotallyDisconnected_singularSet`, `IsParamWalk.exists_isInterpolatedWalkVersion`
(W2 Prop 3.15, built on Prop 3.14). -/
theorem remark_1_10 {U V D : Set (Euc d)} (hS : Revised.Domains d U V D) {G : ℕ → OrthogonalTiling d}
    (hG : IsTilingSequenceFor G D) (hd : d = 2) :
    (∀ n, μH[(1 : ℝ)] (definition_1_1_singularitySet (G n)) = 0) ∧
      (∀ n, IsTotallyDisconnected (definition_1_1_singularitySet (G n))) ∧
      ∀ (n : ℕ) (μ : Measure (Euc d)) (𝓧 : ProcessFamily (closedCellsMeeting (G n) V)),
        IsParamWalk (G n) (hG.locallyFinite n) V μ 𝓧 → ∀ v₀ : closedCellsMeeting (G n) V,
          ∃ Y : 𝓧.Ω → C(ℝ≥0, Euc d), IsInterpolatedWalkVersion (G n) (hG.locallyFinite n) V μ v₀ 𝓧 Y := by
  refine ⟨fun n => ?_, fun n => hG.isTotallyDisconnected_singularSet_of_dim_two hd n,
    fun n μ 𝓧 hw v₀ => hw.exists_isInterpolatedWalkVersion ?_ (hG.bounded n)
      (hG.isTotallyDisconnected_singularSet_of_dim_two hd n) v₀⟩
  · have h := hausdorffMeasure_singularSet_eq_zero (G n) hS.two_le (hG.covers n).2
    subst hd
    rw [definition_1_1_singularitySet_eq]
    simpa using h
  · exact hG.connected_refGraph hS.two_le hS.isOpen_V hS.isConnected_V hS.V_subset_D n

/-! ## Theorems 1.13 and 1.14 -/

/-- The printed hypotheses of §1.5 give the frozen ones, with the exponent `δ' = (1 + δ̄)/2 ∈ (0, 1)` and one constant. -/
private lemma frozen_decay {D : Set (Euc d)} {μ : Measure (Euc d)} {ν : SignedMeasure (Euc d)} {δ : ℝ}
    (hμdec : ∃ C, DecayCondition D μ δ C) (hνdec : ∃ C, DecayCondition D ν.totalVariation δ C) :
    ∃ δ' C : ℝ, 0 < δ' ∧ δ ≤ δ' ∧ DecayCondition D μ δ' C ∧
      DecayCondition D ν.toJordanDecomposition.posPart δ' C ∧ DecayCondition D ν.toJordanDecomposition.negPart δ' C := by
  obtain ⟨Cμ, hμd⟩ := hμdec
  obtain ⟨Cν, hνd⟩ := hνdec
  have hδ0 : 0 ≤ δ := hμd.1
  have hδ1 : δ < 1 := hμd.2.1
  have hδδ' : δ ≤ (1 + δ) / 2 := by linarith
  have hδ'1 : (1 + δ) / 2 < 1 := by linarith
  have hν' : DecayCondition D ν.totalVariation ((1 + δ) / 2) (max Cμ Cν) :=
    Revised.decayCondition_mono_const (hνd.mono_delta hδδ' hδ'1) (le_max_right _ _)
  exact ⟨(1 + δ) / 2, max Cμ Cν, by linarith, hδδ',
    Revised.decayCondition_mono_const (hμd.mono_delta hδδ' hδ'1) (le_max_left _ _),
    Revised.decayCondition_posPart hν', Revised.decayCondition_negPart hν'⟩

/-- **Theorem 1.13** (`L^∞` Convergence for Finite Tilings). Revised paper, PDF p. 6.
Printed: setting of §1.5: `µ` a non-negative Radon measure on `D`, `ν` a signed measure on `D`, `µ, |ν|` with the decay
condition (1.15) with a common exponent `δ̄`, `u_C ∈ C^{1,1-δ̄}(D)` with `-Δu_C + u_C µ = ν` weakly. If each `G_n` is finite and
(1) `d = 2`, `dµ/dλ_d = b`, `dν/dλ_d = f`, `b, f ∈ L^∞(D)`, `b ≥ 0`; or (2) the volume condition and the same densities; or (3)
the shape condition, then for all sufficiently large `n`, `u^n_D : V̄_n[U] → ℝ` solving (1.20) satisfies
`lim_n sup_{v ∈ V_n[U]} |u^n_D - u_C|(v) = 0` (1.21).
Lean: encoding (the printed statement with the following encodings): the standing setting of §§1.3–1.4
(`StandingDomains`, `IsTilingSequenceFor`); `µ` on `D` is `µ Dᶜ = 0` (it is finite, hence Radon, by (1.15) and `D` bounded);
`ν` is a (finite) `SignedMeasure` with `|ν|(Dᶜ) = 0` (`|ν|` is finite by (1.15) and `D` bounded, so no generality is lost);
"decay with a common exponent `δ̄`" is `DecayCondition` for `µ` and `|ν| = ν.totalVariation` with the same `δ̄` (each with its
own constant); `C^{1,1-δ̄}(D)` is the local class `C^{1,1-δ̄}_loc(D)`, the frozen `IsC1HolderOn` (`C¹` on `D`, derivative
`(1-δ̄)`-Hölder on every compact subset of `D`; ruling W44): the paper uses `C^{1,1-δ̄}(D)` and `C^{1,1-δ̄}_loc(D)`
interchangeably (§4, PDF pp. 25–26: "we will work with a function `u_C ∈ C^{1,1-δ}_loc(D)`"; such `u_C` come from
Lemma 9.10, which gives only the local class), and it is Gilbarg–Trudinger's convention for an open set. The special case
of the uniform class `Revised.IsC1HolderUniformOn` (derivative `(1-δ̄)`-Hölder on all of `D`) is `theorem_1_13_uniform`.
"Weakly" is `IsWeakSolution` with test functions `C_c^∞(D)` and `∫ φ dν = ∫ φ dν⁺ - ∫ φ dν⁻`; the densities are
`Revised.HasLInftyDensity`, `Revised.HasLInftySignedDensity`; the volume and shape conditions are `definition_1_7`,
`definition_1_6`; (1.20) is `Revised.SolvesPrintedPDE`. "For all sufficiently large `n`, let `u^n_D` solve (1.20)" is read
as: solutions exist for all large `n` (first conjunct), and every family of functions that solve (1.20) for all large `n`
satisfies (1.21) (second conjunct); the supremum is taken in `ℝ≥0∞`. Proof: the sealed `linftyConvergence_finiteTilings`
with `δ' = (1 + δ̄)/2` (`DecayCondition.mono_delta`, `Revised.isC1HolderOn_mono_exponent`), `ν₁, ν₂ = ν⁺, ν⁻`,
`Revised.solvesPrintedPDE_iff`, `definition_1_6_iff`, `definition_1_7_iff`. -/
theorem theorem_1_13 {U D : Set (Euc d)} (hS : StandingDomains d U D) {G : ℕ → OrthogonalTiling d}
    (hG : IsTilingSequenceFor G D) {μ : Measure (Euc d)} (hμD : μ Dᶜ = 0) {ν : SignedMeasure (Euc d)}
    (hνD : ν.totalVariation Dᶜ = 0) {δ : ℝ} (hμdec : ∃ C, DecayCondition D μ δ C)
    (hνdec : ∃ C, DecayCondition D ν.totalVariation δ C) {uC : Euc d → ℝ}
    (huC : IsC1HolderOn uC D (1 - δ).toNNReal)
    (hweak : IsWeakSolution D μ ν.toJordanDecomposition.posPart ν.toJordanDecomposition.negPart uC)
    (hfinite : ∀ n, Finite (G n).V)
    (hcase : (d = 2 ∧ Revised.HasLInftyDensity D μ ∧ Revised.HasLInftySignedDensity D ν) ∨
      (definition_1_7 G ∧ Revised.HasLInftyDensity D μ ∧ Revised.HasLInftySignedDensity D ν) ∨ definition_1_6 G) :
    (∀ᶠ n in atTop, ∃ u : closedCellsMeeting (G n) U → ℝ, Revised.SolvesPrintedPDE μ ν uC u) ∧
      ∀ u : (n : ℕ) → closedCellsMeeting (G n) U → ℝ, (∀ᶠ n in atTop, Revised.SolvesPrintedPDE μ ν uC (u n)) →
        Tendsto (fun n => ⨆ v : closedCellsMeeting (G n) U, ⨆ (_ : (v : (G n).V) ∈ cellsMeeting (G n) U),
          ENNReal.ofReal |u n v - uC ((G n).pos v)|) atTop (𝓝 0) := by
  have hd1 : 1 ≤ d := by have := hS.two_le; omega
  obtain ⟨δ', C, hδ'0, hδδ', hμ', hν₁, hν₂⟩ := frozen_decay hμdec hνdec
  have hν₁D : ν.toJordanDecomposition.posPart Dᶜ = 0 :=
    nonpos_iff_eq_zero.1 ((Revised.posPart_le_totalVariation ν Dᶜ).trans hνD.le)
  have hν₂D : ν.toJordanDecomposition.negPart Dᶜ = 0 :=
    nonpos_iff_eq_zero.1 ((Revised.negPart_le_totalVariation ν Dᶜ).trans hνD.le)
  have huC' : IsC1HolderOn uC D (1 - δ').toNNReal :=
    Revised.isC1HolderOn_mono_exponent huC (Real.toNNReal_le_toNNReal (by linarith))
  have hcase' : (d = 2 ∧ HasBoundedDensity D μ ∧
        HasBoundedSignedDensity D ν.toJordanDecomposition.posPart ν.toJordanDecomposition.negPart) ∨
      (VolumeCondition G ∧ HasBoundedDensity D μ ∧
        HasBoundedSignedDensity D ν.toJordanDecomposition.posPart ν.toJordanDecomposition.negPart) ∨
      ShapeCondition G := by
    rcases hcase with ⟨hd, hb, hf⟩ | ⟨hv, hb, hf⟩ | hsh
    · exact Or.inl ⟨hd, hb.hasBoundedDensity, hf.hasBoundedSignedDensity hS.bounded_D⟩
    · exact Or.inr (Or.inl ⟨(definition_1_7_iff hd1 hG.mesh hG.bounded).1 hv, hb.hasBoundedDensity,
        hf.hasBoundedSignedDensity hS.bounded_D⟩)
    · exact Or.inr (Or.inr ((definition_1_6_iff hG.bounded).1 hsh))
  obtain ⟨hex, hbd⟩ := linftyConvergence_finiteTilings d U D hS G hG hfinite μ ν.toJordanDecomposition.posPart
    ν.toJordanDecomposition.negPart δ' C hδ'0 hμD hν₁D hν₂D hμ' hν₁ hν₂ uC huC' hweak hcase'
  refine ⟨?_, fun u hu => ?_⟩
  · filter_upwards [hex] with n hn
    obtain ⟨f, hf⟩ := hn
    exact ⟨_, Revised.solvesPrintedPDE_of_solvesDiscretePDE hf⟩
  · refine Revised.tendsto_zero_of_forall_eventually_le fun η hη => ?_
    filter_upwards [hu, hbd η hη] with n hun hbn
    refine iSup₂_le fun v _ => ?_
    have h1 := hbn _ (Revised.solvesPrintedPDE_iff.1 hun) v v.2
    rw [Revised.extendCells_coe] at h1
    exact ENNReal.ofReal_le_ofReal h1

/-- **Theorem 1.13 for the uniform class** (a special case of `theorem_1_13`): the hypothesis `u_C ∈ C^{1,1-δ̄}(D)` read as
the uniform class `Revised.IsC1HolderUniformOn` (`C¹` on `D`, derivative `(1-δ̄)`-Hölder on all of `D`), which is contained in
the local class of the entry `theorem_1_13` (`Revised.IsC1HolderUniformOn.isC1HolderOn`). Otherwise as `theorem_1_13`. -/
theorem theorem_1_13_uniform {U D : Set (Euc d)} (hS : StandingDomains d U D) {G : ℕ → OrthogonalTiling d}
    (hG : IsTilingSequenceFor G D) {μ : Measure (Euc d)} (hμD : μ Dᶜ = 0) {ν : SignedMeasure (Euc d)}
    (hνD : ν.totalVariation Dᶜ = 0) {δ : ℝ} (hμdec : ∃ C, DecayCondition D μ δ C)
    (hνdec : ∃ C, DecayCondition D ν.totalVariation δ C) {uC : Euc d → ℝ}
    (huC : Revised.IsC1HolderUniformOn uC D (1 - δ).toNNReal)
    (hweak : IsWeakSolution D μ ν.toJordanDecomposition.posPart ν.toJordanDecomposition.negPart uC)
    (hfinite : ∀ n, Finite (G n).V)
    (hcase : (d = 2 ∧ Revised.HasLInftyDensity D μ ∧ Revised.HasLInftySignedDensity D ν) ∨
      (definition_1_7 G ∧ Revised.HasLInftyDensity D μ ∧ Revised.HasLInftySignedDensity D ν) ∨ definition_1_6 G) :
    (∀ᶠ n in atTop, ∃ u : closedCellsMeeting (G n) U → ℝ, Revised.SolvesPrintedPDE μ ν uC u) ∧
      ∀ u : (n : ℕ) → closedCellsMeeting (G n) U → ℝ, (∀ᶠ n in atTop, Revised.SolvesPrintedPDE μ ν uC (u n)) →
        Tendsto (fun n => ⨆ v : closedCellsMeeting (G n) U, ⨆ (_ : (v : (G n).V) ∈ cellsMeeting (G n) U),
          ENNReal.ofReal |u n v - uC ((G n).pos v)|) atTop (𝓝 0) :=
  theorem_1_13 hS hG hμD hνD hμdec hνdec huC.isC1HolderOn hweak hfinite hcase

/-- **Theorem 1.14** (`L^∞` Convergence for Infinite Tilings). Revised paper, PDF p. 6.
Printed: setting of §1.5 (as for Theorem 1.13). Suppose `ν = 0` and (1) `d = 2`, `dµ/dλ_d = b` for some `b ∈ L^∞(D)` with
`b ≥ 0`; or (2) the shape condition. For all sufficiently large `n`, define `u^n_D : V̄_n[U] → ℝ` such that `u^n_D` minimizes
`∑_{e ∈ Ē_n[U]} a(e)∇u^n_D(e)² + ∑_{v ∈ V_n[U]} µ(P_v)u^n_D(v)²` subject to `u^n_D = u_C` on `∂V_n[U]` (1.22). Then
`lim_n sup_{v ∈ V_n[U]} |u^n_D - u_C|(v) = 0` (1.23).
Lean: encoding, as for `theorem_1_13` (`u_C` in the local class `C^{1,1-δ̄}_loc(D)`, the frozen `IsC1HolderOn`, ruling W44;
the special case of the uniform class `Revised.IsC1HolderUniformOn` is `theorem_1_14_uniform`; tilings possibly infinite;
`ν = 0` is the hypothesis `hν0` on the signed measure of the standing setting); (1.22) is `Revised.IsPrintedMinimizer` (the
energy `discreteEnergy` in `ℝ≥0∞`, edges as ordered pairs with the factor `1/2`); "for all sufficiently large `n`, define
`u^n_D` such that it minimizes" is read as: minimizers exist for all large `n`, and every family of functions that minimize
(1.22) for all large `n` satisfies (1.23). Proof: the sealed `linftyConvergence_infiniteTilings` with `δ' = (1 + δ̄)/2`
(whose minimizers have finite energy; a printed minimizer is one of them once one exists:
`Revised.IsPrintedMinimizer.isDiscreteEnergyMinimizer`), `definition_1_6_iff`. -/
theorem theorem_1_14 {U D : Set (Euc d)} (hS : StandingDomains d U D) {G : ℕ → OrthogonalTiling d}
    (hG : IsTilingSequenceFor G D) {μ : Measure (Euc d)} (hμD : μ Dᶜ = 0) {ν : SignedMeasure (Euc d)}
    (hνD : ν.totalVariation Dᶜ = 0) {δ : ℝ} (hμdec : ∃ C, DecayCondition D μ δ C)
    (hνdec : ∃ C, DecayCondition D ν.totalVariation δ C) {uC : Euc d → ℝ}
    (huC : IsC1HolderOn uC D (1 - δ).toNNReal)
    (hweak : IsWeakSolution D μ ν.toJordanDecomposition.posPart ν.toJordanDecomposition.negPart uC)
    (hν0 : ν = 0) (hcase : (d = 2 ∧ Revised.HasLInftyDensity D μ) ∨ definition_1_6 G) :
    (∀ᶠ n in atTop, ∃ u : closedCellsMeeting (G n) U → ℝ, Revised.IsPrintedMinimizer μ uC u) ∧
      ∀ u : (n : ℕ) → closedCellsMeeting (G n) U → ℝ, (∀ᶠ n in atTop, Revised.IsPrintedMinimizer μ uC (u n)) →
        Tendsto (fun n => ⨆ v : closedCellsMeeting (G n) U, ⨆ (_ : (v : (G n).V) ∈ cellsMeeting (G n) U),
          ENNReal.ofReal |u n v - uC ((G n).pos v)|) atTop (𝓝 0) := by
  obtain ⟨δ', C, hδ'0, hδδ', hμ', -, -⟩ := frozen_decay hμdec hνdec
  have huC' : IsC1HolderOn uC D (1 - δ').toNNReal :=
    Revised.isC1HolderOn_mono_exponent huC (Real.toNNReal_le_toNNReal (by linarith))
  subst hν0
  have hweak' : IsWeakSolution D μ 0 0 uC := by
    simpa [SignedMeasure.toJordanDecomposition_zero] using hweak
  have hcase' : (d = 2 ∧ HasBoundedDensity D μ) ∨ ShapeCondition G := by
    rcases hcase with ⟨hd, hb⟩ | hsh
    · exact Or.inl ⟨hd, hb.hasBoundedDensity⟩
    · exact Or.inr ((definition_1_6_iff hG.bounded).1 hsh)
  obtain ⟨hex, hbd⟩ := linftyConvergence_infiniteTilings d U D hS G hG μ δ' C hδ'0 hμD hμ' uC huC' hweak' hcase'
  refine ⟨?_, fun u hu => ?_⟩
  · filter_upwards [hex] with n hn
    obtain ⟨f, hf⟩ := hn
    exact ⟨_, Revised.isPrintedMinimizer_of_isDiscreteEnergyMinimizer hf⟩
  · refine Revised.tendsto_zero_of_forall_eventually_le fun η hη => ?_
    filter_upwards [hu, hex, hbd η hη] with n hun hexn hbn
    obtain ⟨f₀, hf₀⟩ := hexn
    have hmin := hun.isDiscreteEnergyMinimizer hf₀.1 hf₀.2.1
    refine iSup₂_le fun v _ => ?_
    have h1 := hbn _ hmin v v.2
    rw [Revised.extendCells_coe] at h1
    exact ENNReal.ofReal_le_ofReal h1

/-- **Theorem 1.14 for the uniform class** (a special case of `theorem_1_14`): `u_C ∈ C^{1,1-δ̄}(D)` read as the uniform
class `Revised.IsC1HolderUniformOn`, as in `theorem_1_13_uniform`. Otherwise as `theorem_1_14`. -/
theorem theorem_1_14_uniform {U D : Set (Euc d)} (hS : StandingDomains d U D) {G : ℕ → OrthogonalTiling d}
    (hG : IsTilingSequenceFor G D) {μ : Measure (Euc d)} (hμD : μ Dᶜ = 0) {ν : SignedMeasure (Euc d)}
    (hνD : ν.totalVariation Dᶜ = 0) {δ : ℝ} (hμdec : ∃ C, DecayCondition D μ δ C)
    (hνdec : ∃ C, DecayCondition D ν.totalVariation δ C) {uC : Euc d → ℝ}
    (huC : Revised.IsC1HolderUniformOn uC D (1 - δ).toNNReal)
    (hweak : IsWeakSolution D μ ν.toJordanDecomposition.posPart ν.toJordanDecomposition.negPart uC)
    (hν0 : ν = 0) (hcase : (d = 2 ∧ Revised.HasLInftyDensity D μ) ∨ definition_1_6 G) :
    (∀ᶠ n in atTop, ∃ u : closedCellsMeeting (G n) U → ℝ, Revised.IsPrintedMinimizer μ uC u) ∧
      ∀ u : (n : ℕ) → closedCellsMeeting (G n) U → ℝ, (∀ᶠ n in atTop, Revised.IsPrintedMinimizer μ uC (u n)) →
        Tendsto (fun n => ⨆ v : closedCellsMeeting (G n) U, ⨆ (_ : (v : (G n).V) ∈ cellsMeeting (G n) U),
          ENNReal.ofReal |u n v - uC ((G n).pos v)|) atTop (𝓝 0) :=
  theorem_1_14 hS hG hμD hνD hμdec hνdec huC.isC1HolderOn hweak hν0 hcase

end ParameterizedWalk.Paper
