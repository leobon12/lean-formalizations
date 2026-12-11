import ParameterizedWalk.Revised.S35Volume
import ParameterizedWalk.Revised.FX3Energy

/-!
# §5 of the revised paper: every numbered entry (packet PW2-S35)

Revised paper (L. Bonanno, 7 Dec 2026, `source/parameterized-walk-2026-12-07.pdf`), §5 "`L^∞` Convergence", PDF pp. 30–38:
Lemma 5.1, Proposition 5.2, Lemma 5.3, Theorems 5.4, 5.5, 5.6 and Remark 5.7, named `ParameterizedWalk.Paper.<kind>_5_<n>`
(ruling W31).

The standing setup of §5 (PDF p. 30) is that of §4 (`Revised.S35.Setting4 T U V D δ uC`: §3's setup with (3.1), `U ⋐ V ⋐ D`,
`d(∂U, ∂V) > ½ d(∂U, ∂D)`, `u_C ∈ C^{1,1-δ̄}_loc(D)`), which gives the mesh assumption (5.1)
`ε = sup_{v ∈ V̄[U]} diam(P_v) < min(½ d(∂U, ∂V), 1)` (`Setting4.mesh_lt`; `ε` is `Revised.S35.meshReal T U`). In §§5.1, 5.2,
5.4: `b, f ∈ L^∞(D)` with `b ≥ 0` (`Revised.S35.DensityData D b f`, `b ≥ 0` a.e.), `-Δu_C + b u_C = f` weakly
(`Revised.S35.IsWeakSolutionDensity`: `∫_D ∇u_C·∇φ + ∫_D b u_C φ = ∫_D f φ` for `φ ∈ C_c^∞(D)`), `b^G, f^G` the cell
integrals (5.2) (`Revised.S35.cellIntegral`), and the constants (5.3) `M_b = ‖b‖_{L^∞(V)}`, `M_f = ‖f‖_{L^∞(V)}`,
`M_{u_C} = ‖u_C‖_{L^∞(V)}`, `M_{∇u_C} = ‖∇u_C‖_{L^∞(V)}` (`Revised.S35.linftyNorm`, `∇u_C = gradient u_C`); `M_δ̄` is (4.4)
(`Revised.S35.holderSeminorm u_C V (1 - δ̄)`). The statements use the weakest printed regularity of `u_C`, the standing
`C^{1,1-δ̄}_loc(D)` of §4 (the printed `C^{1,1-δ̄}(D)` of §5 is contained in it).

Encodings: sums and suprema of non-negative quantities are in `ℝ≥0∞` (suprema of `|u_D - u_C|` are
`⨆ ENNReal.ofReal |…|`); `u_D : V̄[U] → ℝ` is a function on the subtype `closedCellsMeeting T U`, extended by `0`
(`extendZero`) where a sum over all vertices or a value at a vertex of `T.V` is needed; "`u_D` minimizes `E`" is
`IsMinimizerAmong` (no finiteness assumed). **Energies.** (5.5) = (5.14) and (5.25) are stated as printed, with the vertex
sum over `V̄[U]` (`Revised.S35.energy55Printed`, `energy525Printed`, in the hypotheses `Case51Printed`, `Case52Printed`,
`Case54Printed`; packet PW2-FX3); the functionals used in the proofs (`energy55`, `printedEnergy … (cellsMeeting T U)`) sum
over `V[U]`, differ from the printed ones by a finite constant on the functions with `u = u_C` on `∂V[U]`, and so have the
same minimisers (`Setting4.case51Printed_iff`, `case52Printed_iff`, `case54Printed_iff`).
**Constants.** "There exists a constant `C(p₁, …, p_k)`" is stated literally as:
there is a function `C` of `(p₁, …, p_k)` such that for every instance of the setting the bound holds with
`C(p₁, …, p_k)` evaluated at the quantities `p_i` of that instance (so `C` depends on nothing else, in particular not on the
tiling); the proofs give `C` explicitly.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Topology Set MeasureTheory
open scoped ENNReal NNReal

open BouRabeeGwynne

namespace ParameterizedWalk.Paper

open ParameterizedWalk.Revised.S35

variable {d : ℕ}

/-! ## §5.1 Preliminaries -/

/-- **Lemma 5.1**. Revised paper, PDF pp. 30–31.
Printed: in the setting of §5.1, if `G` is finite let `u_D : V̄[U] → ℝ` solve `-Δ^G_a u_D + b^G u_D = f^G` in `V[U]`,
`u_D = u_C` on `∂V[U]` (5.4). Define `E(u) := ∑_{e ∈ Ē[U]} a(e) ∇u(e)² + ∑_{v ∈ V̄[U]} b^G(v) u(v)²` (5.5), and if `G` is
infinite let `u_D` minimize `E` among all functions with `u = u_C` on `∂V[U]`. There exists some constant
`C(M_{u_C}, M_{∇u_C}, M_b, M_f, U, V)` such that for any vertex set `A ⊆ V[U]`,
`sup_{v ∈ A} |u_D(v) - u_C(v)| ≤ sup_{v ∈ ∂A} |u_D(v) - u_C(v)| + C diam(Q_A)` (5.6).
Lean: literal, with the reading of the constants in the module header: one function `C` of
`(M_{u_C}, M_{∇u_C}, M_b, M_f, U, V)` serves every instance (`Setting4`, `DensityData`, `IsWeakSolutionDensity`, the two
cases `Revised.S35.Case51Printed` with (5.4) = `SolvesCellSystem` and (5.5) = `energy55Printed`, the vertex sum over `V̄[U]`
as printed) and every `A ⊆ V[U]`. Proof: `Setting4.case51Printed_iff` (on the functions with `u = u_C` on `∂V[U]`, (5.5) is
`energy55`, the same energy with the vertex sum over `V[U]`, plus the constant `∑_{v ∈ ∂V[U]} b^G(v) u_C(v)²`, which is finite
(`Setting4.boundaryMass_lt_top`), so the two energies have the same minimisers) and `Setting4.lemma51`, with
`C = max(M_∇, 4 M_u / d(∂U, ∂V)) + (M_f + M_b M_u) diam(V)/d` (`lemma51Const`; the first term is the printed (5.12)), from
`IsDiscreteSolution.abs_sub_le_of_starRegion` (one barrier comparison instead of the printed four-term decomposition) for
`withDomain T V _`. -/
theorem lemma_5_1 : ∃ C : ℝ → ℝ → ℝ → ℝ → Set (Euc d) → Set (Euc d) → ℝ,
    ∀ (T : OrthogonalTiling d) (U V D : Set (Euc d)) (δ : ℝ) (uC b f : Euc d → ℝ),
      Setting4 T U V D δ uC → DensityData D b f → IsWeakSolutionDensity D b f uC →
      ∀ uD : closedCellsMeeting T U → ℝ, Case51Printed T U b f uC uD →
      ∀ A ⊆ cellsMeeting T U,
        (⨆ v ∈ A, ENNReal.ofReal |extendZero _ uD v - uC (T.pos v)|) ≤
          (⨆ v ∈ T.vertexBoundary A, ENNReal.ofReal |extendZero _ uD v - uC (T.pos v)|) +
            ENNReal.ofReal (C (linftyNorm uC V) (linftyNorm (gradient uC) V) (linftyNorm b V) (linftyNorm f V) U V *
              Metric.diam (starRegion T A)) :=
  ⟨lemma51Const, fun _ _ _ _ _ _ _ _ S hb hw _ hcase _ hA =>
    S.lemma51 hb hw ((S.case51Printed_iff hb).1 hcase) hA⟩

/-! ## §5.2 `L^∞` convergence in two dimensions -/

/-- **Proposition 5.2**. Revised paper, PDF p. 32.
Printed: suppose `d = 2` and `u_C ∈ C^{1,1-δ̄}(D)` satisfies `-Δu_C + b u_C = f` for some `b, f ∈ L^∞(D)`. If the tiling `G` is
finite let `u_D : V̄[U] → ℝ` solve (5.13) (= (5.4)). If the tiling is infinite we restrict to the case that `f ≡ 0` and define
`u_D` to be the function minimizing `∑_{e ∈ Ē[U]} a(e) ∇u(e)² + ∑_{v ∈ V̄[U]} b^G(v) u(v)²` (5.14) (= (5.5)) among all
functions with `u = u_C` on `∂V[U]`. Then there exists `C(M_f, M_b, M_δ̄, M_{u_C}, M_{∇u_C}, U, V)` such that
`sup_{v ∈ V̄[U]} |u_D - u_C|(v) ≤ C ε^{(2/3)(1-δ̄)}` (5.15).
Lean: literal for `d = 2` (`T : OrthogonalTiling 2`), with the reading of the constants in the module header; the cases are
`Revised.S35.Case52Printed` (`f ≡ 0` as an element of `L^∞(D)`: `f = 0` a.e. on `D`; (5.14) = `energy55Printed`, the vertex
sum over `V̄[U]` as printed). Proof: `Setting4.case52Printed_iff` (the printed (5.14) and `energy55`, with the vertex sum over
`V[U]`, have the same minimisers, as in Lemma 5.1) and `Setting4.prop52`, from `EnergyHypotheses.abs_sub_le_two_dim` with
`D := V`, `C = prop52Const` (`twoDimConstant` with `diam V`, `Vol(V)(1 + M_b) + 1` for the library's `diam D`,
`Vol(D) + µ(D) + 1`). -/
theorem proposition_5_2 : ∃ C : ℝ → ℝ → ℝ → ℝ → ℝ → Set (Euc 2) → Set (Euc 2) → ℝ,
    ∀ (T : OrthogonalTiling 2) (U V D : Set (Euc 2)) (δ : ℝ) (uC b f : Euc 2 → ℝ),
      Setting4 T U V D δ uC → DensityData D b f → IsWeakSolutionDensity D b f uC →
      ∀ uD : closedCellsMeeting T U → ℝ, Case52Printed D b f uC uD →
        (⨆ v : closedCellsMeeting T U, ENNReal.ofReal |uD v - uC (T.pos v)|) ≤
          ENNReal.ofReal (C (linftyNorm f V) (linftyNorm b V) (holderSeminorm uC V (1 - δ)) (linftyNorm uC V)
            (linftyNorm (gradient uC) V) U V * meshReal T U ^ (2 / 3 * (1 - δ))) :=
  ⟨prop52Const, fun _ _ _ _ _ _ _ _ S hb hw _ hcase =>
    iSup_le fun v => ENNReal.ofReal_le_ofReal (S.prop52 hb hw ((S.case52Printed_iff hb).1 hcase) v)⟩

/-! ## §5.3 Shape condition -/

/-- **Lemma 5.3**. Revised paper, PDF p. 33.
Printed: let `G = (V, E)` be an orthogonal tiling graph and `A ⊆ V` any subset of vertices. Then for any `f : B₁A → ℝ` and
`δ ≥ sup_{e ∈ Ē[A]} ‖e‖`, if `E_δ := {e ∈ Ē[A] : |∇^G f(e)| > δ}`, then `d ∑_{e ∈ E_δ} Vol_d(Q_e) ≤ D(f, Ē[A])` (5.22).
Lean: literal (`d ≥ 2` standing; the tiling graph is locally finite, a hypothesis the proof does not use): edges are
unordered pairs, `‖e‖ = ‖v - w‖` (`edgeLength`), `|∇f(e)| = |f(w) - f(v)|` (`edgeGradAbs`), `Q_e` is (1.1) (`edgeDual`,
BRG's `dualPolytope`); `δ ≥ sup_{Ē[A]} ‖e‖` is `‖e‖ ≤ δ` for all `e ∈ Ē[A]`; the sum is in `ℝ≥0∞`. Proof:
`Revised.S35.dim_mul_tsum_volume_edgeDual_le`, from `dim_mul_tsum_dualVolume_le_edgeEnergy` (= [BRG25, Lemma 3.5], proved in the
library) for one orientation of each edge (`Quot.out`). -/
theorem lemma_5_3 (hd : 2 ≤ d) (T : OrthogonalTiling d) (_hfin : GraphLocallyFinite T) (A : Set T.V)
    (f : T.closedVertexSet A → ℝ) (δ : ℝ) (hδ : ∀ e ∈ touchingEdges T A, edgeLength T e ≤ δ) :
    (d : ℝ≥0∞) * ∑' e : {e : Sym2 T.V // e ∈ touchingEdges T A ∧ δ < edgeGradAbs (extendZero _ f) e},
        volume (edgeDual T e) ≤ dirichletEnergyOn T (extendZero _ f) (touchingEdges T A) :=
  dim_mul_tsum_volume_edgeDual_le (by omega) A _ δ hδ

/-- **Theorem 5.4**. Revised paper, PDF p. 33.
Printed: suppose `u_C ∈ C^{1,1-δ̄}(D)` satisfies `-Δu_C + u_C µ = ν`, `µ` a measure and `ν` a signed measure such that `µ, |ν|`
satisfy the decay condition (1.15), and `diam(Q_v) ≤ J Vol_d(Q_v)^α` for all `v ∈ V[U]` (5.23), `J, α > 0`. If `G` is finite
let `u_D : V̄[U] → ℝ` solve (5.24); if `G` is infinite, `ν ≡ 0` and `u_D` minimizes
`∑_{e ∈ Ē[U]} a(e) ∇u(e)² + ∑_{v ∈ V̄[U]} µ(P_v) u(v)²` (5.25) among all functions with `u = u_C` on `∂V[U]`. There exists
`C(U, V, d, J, M_δ̄, M_{∇u_C}, µ, α, δ̄)` such that, provided `ε < min(1/3, ¼ d(∂U, ∂V))` and
`(d M_δ̄² + M_{∇u_C}²)(3ε)^{2(1-δ̄)} ≤ d/4` (5.26), `sup_{v ∈ V̄[U]} |u_D(v) - u_C(v)| ≤ C ε^{1-δ̄} log(ε^{-1})` (5.27).
Lean: literal, with the reading of the constants in the module header (`µ, ν` on `D`, the weak equation as in §4; (5.24) is
`Revised.SolvesPrintedPDE`, (5.25) is `energy525Printed`, the vertex sum over `V̄[U]` as printed, cases
`Revised.S35.Case54Printed`; `M_δ̄, M_{∇u_C}` are (4.4); `d(∂U, ∂V)` is `frontierDist`, finite). Proof:
`Setting4.case54Printed_iff` (on the functions with `u = u_C` on `∂V[U]`, (5.25) is `printedEnergy` (4.8) on `V[U]` plus the
constant `∑_{v ∈ ∂V[U]} µ(P_v) u_C(v)² ≤ µ(V) M_{u_C}² < ∞` (`Setting4.boundaryMass_lt_top`: by the decay condition `µ(V) < ∞`
and the cells do not overlap for `µ`), so the two energies have the same minimisers) and `Setting4.thm54`, from
`EnergyHypotheses.abs_sub_le_of_shape` with `D := V`, `C = shapeConstant (domainDiam V) (d M_δ̄² + M_∇²) J (domainArea V µ) α
(1-δ̄)`. -/
theorem theorem_5_4 : ∃ C : Set (Euc d) → Set (Euc d) → ℕ → ℝ → ℝ → ℝ → Measure (Euc d) → ℝ → ℝ → ℝ,
    ∀ (T : OrthogonalTiling d) (U V D : Set (Euc d)) (δ : ℝ) (uC : Euc d → ℝ) (μ : Measure (Euc d))
      (ν : SignedMeasure (Euc d)),
      Setting4 T U V D δ uC → μ Dᶜ = 0 → ν.totalVariation Dᶜ = 0 → (∃ δ' C, DecayCondition D μ δ' C) →
      (∃ δ' C, DecayCondition D ν.totalVariation δ' C) →
      IsWeakSolution D μ ν.toJordanDecomposition.posPart ν.toJordanDecomposition.negPart uC →
      ∀ J α : ℝ, 0 < J → 0 < α →
      (∀ v ∈ cellsMeeting T U, Metric.diam (starCell T v) ≤ J * (volume (starCell T v)).toReal ^ α) →
      ∀ uD : closedCellsMeeting T U → ℝ, Case54Printed μ ν uC uD →
      meshReal T U < min (1 / 3) (frontierDist U V / 4) →
      (d * holderSeminorm uC V (1 - δ) ^ 2 + supNormGrad uC V ^ 2) * (3 * meshReal T U) ^ (2 * (1 - δ)) ≤ d / 4 →
        (⨆ v : closedCellsMeeting T U, ENNReal.ofReal |uD v - uC (T.pos v)|) ≤
          ENNReal.ofReal (C U V d J (holderSeminorm uC V (1 - δ)) (supNormGrad uC V) μ α δ *
            meshReal T U ^ (1 - δ) * Real.log (meshReal T U)⁻¹) := by
  refine ⟨fun _ V d J Md Mg μ α δ => shapeConstant (domainDiam V) (gammaConst d Mg Md) J (domainArea V μ) α (1 - δ),
    fun T U V D δ uC μ ν S _ _ hμ hν hw J α hJ hα hshape uD hcase hε hsmall => ?_⟩
  exact iSup_le fun v => ENNReal.ofReal_le_ofReal (S.thm54 hμ hν hw hJ hα hshape ((S.case54Printed_iff hμ).1 hcase)
    (hε.trans_le (min_le_left _ _)) hsmall v)

/-! ## §5.4 Volume condition -/

/-- **Theorem 5.5**. Revised paper, PDF p. 36.
Printed: let `G_n = (V_n, E_n)` be a sequence of tilings covering `D` with mesh size `ε_n := sup_{v ∈ V̄_n[U]} diam(P_v)` and
minimum volume `m_n := min_{v ∈ V̄_n[U]} Vol_d(P_v)`. Suppose `lim_n ε_n = 0` and there exists `0 < α < 1` such that
`lim_n ε_n^α log(m_n^{-1}) = 0` (5.50). Suppose `u_C ∈ C¹(D)` solves `-Δu_C + b u_C = f` for some `b, f ∈ L^∞(D)` with `b ≥ 0`.
For all sufficiently large `n` let `u^n_D` solve (5.51) (`-Δ^{G_n}_a u + b^{G_n} u = f^{G_n}` in `V_n[U]`, `u = u_C` on
`∂V_n[U]`). Then `lim_n sup_{v ∈ V̄_n[U]} |(u^n_D - u_C)(v)| = 0`.
Lean: encoding (of the minimum `m_n` and of `log(m_n^{-1})`), in the setting of §§3–5 for a sequence:
`Revised.S35.Domains5 U V D` (the domains of §4) and each `G_n` a bounded orthogonal tiling graph covering `D` with zero
perimeter at `∞` (`IsTiling5`; no mesh assumption per `n`); `ε_n` is `meshReal (G n) U`, `m_n` is `minVolume (G n) U` (the
infimum of the real volumes over `V̄_n[U]`); `m_n` being a minimum, so that `log(m_n^{-1})` is defined, is `0 < m_n` for large
`n` (`hpos`: the infimum of the positive volumes is positive exactly when `V̄_n[U]` is finite, i.e. when the minimum exists;
without it the real `log 0 = 0` would be a junk value); (5.50) is then the real limit; `C¹(D)` is `ContDiffOn ℝ 1 u_C D`;
(5.51) is `SolvesCellSystem`. "For all sufficiently large `n` let
`u^n_D` solve (5.51)" is read as in `theorem_1_13`: solutions exist for all large `n` (first conjunct), and every family
solving (5.51) for all large `n` satisfies the conclusion (second conjunct; suprema in `ℝ≥0∞`). Proof: `Revised.S35.thm55`:
interior regularity `boundedDensityRegularity` on a bounded neighbourhood of `closure V` (`u_C ∈ C^{1,α}`), finiteness of
`V_n[U]` from `m_n > 0` (`finite_of_le_volume`), and `EnergyHypotheses.abs_sub_le_of_volume` with `D := V` for each large
`n`. -/
theorem theorem_5_5 {U V D : Set (Euc d)} (hS : Domains5 U V D) {G : ℕ → OrthogonalTiling d}
    (hG : ∀ n, IsTiling5 (G n) D) (hmesh : Tendsto (fun n => meshReal (G n) U) atTop (𝓝 0))
    (h550 : ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      Tendsto (fun n => meshReal (G n) U ^ α * Real.log (minVolume (G n) U)⁻¹) atTop (𝓝 0))
    (hpos : ∀ᶠ n in atTop, 0 < minVolume (G n) U)
    {uC b f : Euc d → ℝ} (huC : ContDiffOn ℝ 1 uC D) (hb : DensityData D b f)
    (hw : IsWeakSolutionDensity D b f uC) :
    (∀ᶠ n in atTop, ∃ u : closedCellsMeeting (G n) U → ℝ, SolvesCellSystem (G n) U b f uC u) ∧
      ∀ u : (n : ℕ) → closedCellsMeeting (G n) U → ℝ, (∀ᶠ n in atTop, SolvesCellSystem (G n) U b f uC (u n)) →
        Tendsto (fun n => ⨆ v : closedCellsMeeting (G n) U, ENNReal.ofReal |u n v - uC ((G n).pos v)|) atTop
          (𝓝 0) := by
  obtain ⟨α, hα0, hα1, hlim⟩ := h550
  exact thm55 hS hG hmesh hα0 hα1 hpos hlim huC hb hw

/-- **Theorem 5.6**. Revised paper, PDF p. 37.
Printed: suppose `u_C ∈ C^{1,1-δ̄}(D)` solves `-Δu_C + b u_C = f` for some `b, f ∈ L^∞(D)` with `b ≥ 0` and that `G` is finite
with mesh size `ε < min(1/3, ½ d(∂U, ∂V))`, `4(d M_δ̄² + M_{∇u_C}²) ε^{2(1-δ̄)} < d` (5.52). Let `u_D : V̄[U] → ℝ` solve (5.53).
For any `K ≥ 1` define, with `sup ∅ = 0`, `A_K = {v ∈ V̄[U] : Vol_d(P_v) < ε^K}` and
`R_K = sup{diam(Q_L) : L a connected component of A_K}` (5.54). There exist constants
`C_i(M_f, M_b, M_{u_C}, M_{∇u_C}, M_δ̄, U, V, d)`, `i ∈ {1, 2}`, such that for all `K ≥ 1`,
`sup_{v ∈ V̄[U]} |(u_D - u_C)(v)| ≤ C_1 K ε^{1-δ̄} log(ε^{-1}) + C_2 R_K` (5.55).
Lean: literal, with the reading of the constants in the module header (`G` finite: `Finite T.V`; (5.53) = `SolvesCellSystem`;
`A_K` is `thinSet T U ε K`, `R_K` is `componentDiamSup T A_K`, the components of the subgraph induced by `A_K`, real
supremum, `0` for `A_K = ∅`). Proof: `Setting4.thm56`, from `EnergyHypotheses.abs_sub_le_of_power_thin` with `D := V`
(each component in the library's thin set `{v ∈ V[U] : Vol < ε^K}` lies in a component of `A_K` and in `V`, so
`R := min(R_K, diam V)` serves); `C_1 = thm56C1`, `C_2 = lemma51Const`. -/
theorem theorem_5_6 : ∃ C₁ C₂ : ℝ → ℝ → ℝ → ℝ → ℝ → Set (Euc d) → Set (Euc d) → ℕ → ℝ,
    ∀ (T : OrthogonalTiling d) (U V D : Set (Euc d)) (δ : ℝ) (uC b f : Euc d → ℝ),
      Setting4 T U V D δ uC → DensityData D b f → IsWeakSolutionDensity D b f uC → Finite T.V →
      meshReal T U < min (1 / 3) (frontierDist U V / 2) →
      4 * (d * holderSeminorm uC V (1 - δ) ^ 2 + linftyNorm (gradient uC) V ^ 2) * meshReal T U ^ (2 * (1 - δ)) < d →
      ∀ uD : closedCellsMeeting T U → ℝ, SolvesCellSystem T U b f uC uD →
      ∀ K : ℝ, 1 ≤ K →
        (⨆ v : closedCellsMeeting T U, ENNReal.ofReal |uD v - uC (T.pos v)|) ≤
          ENNReal.ofReal (C₁ (linftyNorm f V) (linftyNorm b V) (linftyNorm uC V) (linftyNorm (gradient uC) V)
              (holderSeminorm uC V (1 - δ)) U V d * K * meshReal T U ^ (1 - δ) * Real.log (meshReal T U)⁻¹ +
            C₂ (linftyNorm f V) (linftyNorm b V) (linftyNorm uC V) (linftyNorm (gradient uC) V)
              (holderSeminorm uC V (1 - δ)) U V d * componentDiamSup T (thinSet T U (meshReal T U) K)) := by
  refine ⟨fun Mf Mb Mu Mg Md U V _ => thm56C1 Mf Mb Mu Mg Md U V,
    fun Mf Mb Mu Mg _ U V _ => lemma51Const Mu Mg Mb Mf U V,
    fun T U V D δ uC b f S hb hw hT hε hsmall uD hsys K hK => ?_⟩
  have : Finite T.V := hT
  exact iSup_le fun v => ENNReal.ofReal_le_ofReal
    (S.thm56 hb hw (hε.trans_le (min_le_left _ _)) hsmall hsys hK v)

/-- **Remark 5.7**. Revised paper, PDF p. 37.
Printed: "Note that if `K` is chosen large enough so that `A_K` is empty then the second term in (5.55) is zero."
Lean: literal: (i) if `A_K = ∅` then the second term `C_2 R_K` of (5.55) is `0` (for every `C_2`: `R_K = sup ∅ = 0`);
(ii) the choice is possible: in the setting of Theorem 5.6 (finite tiling, `0 < ε < 1`) there is `K ≥ 1` with `A_K = ∅`.
Proof: `componentDiamSup_eq_zero_of_empty`, `Setting4.exists_thinSet_eq_empty` (`ε^K` below the least cell volume). -/
theorem remark_5_7 :
    (∀ (T : OrthogonalTiling d) (U : Set (Euc d)) (ε K C₂ : ℝ), thinSet T U ε K = ∅ →
      C₂ * componentDiamSup T (thinSet T U ε K) = 0) ∧
    ∀ (T : OrthogonalTiling d) (U V D : Set (Euc d)) (δ : ℝ) (uC : Euc d → ℝ), Setting4 T U V D δ uC →
      Finite T.V → ∃ K : ℝ, 1 ≤ K ∧ thinSet T U (meshReal T U) K = ∅ :=
  ⟨fun _ _ _ _ _ h => by rw [componentDiamSup_eq_zero_of_empty h, mul_zero],
    fun _ _ _ _ _ _ S hT => by
      have : Finite _ := hT
      exact S.exists_thinSet_eq_empty⟩

end ParameterizedWalk.Paper
