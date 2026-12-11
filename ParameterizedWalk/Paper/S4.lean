import ParameterizedWalk.Revised.S35Energy

/-!
# §4 of the revised paper: every numbered entry (packet PW2-S35)

Revised paper (L. Bonanno, 7 Dec 2026, `source/parameterized-walk-2026-12-07.pdf`), §4 "Convergence of the Energy", PDF
pp. 25–30: Propositions 4.1, 4.2 and Remark 4.3, named `ParameterizedWalk.Paper.<kind>_4_<n>` (ruling W31).

The standing setup of §4 (PDF pp. 25–26) is `Revised.S35.Setting4 T U V D δ uC`: the setup of §3 (`Setting3`, with the
mesh assumption (3.1)), an open `V` with `U ⋐ V ⋐ D` and `d(∂U, ∂V) > ½ d(∂U, ∂D)`, and `u_C : D → ℝ` with
`u_C ∈ C^{1,1-δ̄}_loc(D)`, `0 < δ̄ < 1`. A set `A ⊆ V[U]` with connected induced subgraph is fixed, with the mesh (4.1)
`ε = sup_{v ∈ B₁A} diam(P_v)` (`Revised.S35.meshClosed`); the constants (4.4) are `M_{∇u_C} = supNormGrad u_C V`,
`M_δ̄ = holderSeminorm u_C V (1 - δ̄)` (`∇u_C = gradient u_C`). §4.1 assumes `u_C ∈ C^{1,1-δ̄}(D)`; the statements below use
the weaker standing hypothesis of the setup, `C^{1,1-δ̄}_loc(D)` (`IsC1HolderOn`), so they also hold for the uniform class.

Encodings: the energies (4.8), (4.9), (4.24) are `Revised.S35.printedEnergy` (sums in `ℝ≥0∞`); a function `u_D : B₁A → ℝ`
is a function on the subtype `T.closedVertexSet A`, extended by `0` (`Revised.S35.extendZero`) where a sum needs all vertices
(the energies only read `B₁A`); "`u_D` minimizes (4.8) among all functions with `u = u_C` on `∂A`" is
`Revised.S35.IsMinimizerAmong` (no finiteness assumed); the discrete Laplacian is the frozen `discreteLaplacian` (1.14);
`µ` is a measure on `D` (`µ Dᶜ = 0`), `ν` a signed measure on `D` (`|ν|(Dᶜ) = 0`), `-Δu_C + u_C µ = ν` weakly is
`IsWeakSolution D µ ν⁺ ν⁻ u_C` (as in `Paper.theorem_1_13`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Topology Set MeasureTheory
open scoped ENNReal NNReal

open BouRabeeGwynne

namespace ParameterizedWalk.Paper

open ParameterizedWalk.Revised.S35

variable {d : ℕ}

/-- **Proposition 4.1** (`L²` Convergence For Infinite Tilings). Revised paper, PDF p. 26.
Printed: in the setup of §4 and §4.1 (`µ` a measure on `D` with the decay condition (1.15), `-Δu_C + u_C µ = 0` weakly), for
`A ⊆ V[U]` with connected induced subgraph and `ε = sup_{v ∈ B₁A} diam(P_v)` (4.1): if `u_D : B₁A → ℝ` minimizes
`∑_{e ∈ Ē[A]} a(e) ∇u(e)² + ∑_{v ∈ A} µ(P_v) u(v)²` (4.8) among all functions with `u = u_C` on `∂A`, then
`∑_{e ∈ Ē[A]} a(e) |∇(u_D - u_C)(e)|² + ∑_{v ∈ A} µ(P_v) (u_D - u_C)(v)² ≤ d M_δ̄² ε^{2(1-δ̄)} Vol_d(Q_A) + M_{∇u_C}² ε² µ(P_A)`
(4.9).
Lean: literal, in `Setting4` (encodings in the module header; `u_C(v) = u_C(T.pos v)`; both sides in `ℝ≥0∞`).
Proof: `Setting4.printedEnergy_sub_le_of_minimizer` (any bound of the effective mesh) with `ε` (4.1)
(`isEffectiveMeshBound_meshClosed`), from `EnergyHypotheses.cellEnergy_sub_le_of_minimizer` (no connectedness needed)
for `withDomain T V _` and `D := V`. -/
theorem proposition_4_1 {T : OrthogonalTiling d} {U V D : Set (Euc d)} {δ : ℝ} {uC : Euc d → ℝ}
    (S : Setting4 T U V D δ uC) {μ : Measure (Euc d)} (_hμD : μ Dᶜ = 0) (hμ : ∃ δ' C, DecayCondition D μ δ' C)
    (hw : IsWeakSolution D μ 0 0 uC) {A : Set T.V} (hA : A ⊆ cellsMeeting T U)
    (_hconn : (CellGeometry.inducedGraph T A).Connected) {uD : T.closedVertexSet A → ℝ}
    (hmin : IsMinimizerAmong (fun u => printedEnergy T μ A (extendZero _ u)) {v | (v : T.V) ∈ T.vertexBoundary A}
      (fun v => uC (T.pos v)) uD) :
    printedEnergy T μ A (extendZero _ uD - fun v => uC (T.pos v)) ≤
      ENNReal.ofReal (d * holderSeminorm uC V (1 - δ) ^ 2 * meshClosed T A ^ (2 * (1 - δ))) *
          volume (starRegion T A) +
        ENNReal.ofReal (supNormGrad uC V ^ 2 * meshClosed T A ^ 2) * μ (cellUnion T A) :=
  S.printedEnergy_sub_le_of_minimizer hμ hw hA (isEffectiveMeshBound_meshClosed S.isBounded_cells A) hmin

/-- **Proposition 4.2** (`L²` Convergence For Finite Tilings). Revised paper, PDF p. 29.
Printed: in the setup of §4 and §4.2 (the tiling is finite; `u_C ∈ C^{1,1-δ̄}_loc(D)` solves `-Δu_C + u_C µ = ν`, `µ` a measure
on `D`, `ν` a signed measure on `D`, `µ, |ν|` with the decay condition (1.15)), for `A ⊆ V[U]` with connected induced
subgraph: if `u_D : B₁A → ℝ` solves `-Δ^G_a u_D(v) + µ(P_v) u_D(v) = ν(P_v)` in `A`, `u_D(v) = u_C(v)` on `∂A` (4.23), then
`∑_{e ∈ Ē[A]} a(e) ∇(u_D - u_C)(e)² + ∑_{v ∈ A} µ(P_v) (u_D - u_C)(v)² ≤ d M_δ̄² ε^{2(1-δ̄)} Vol_d(Q_A) + M_{∇u_C}² ε² µ(P_A)`
(4.24).
Lean: literal, in `Setting4` with `[Finite T.V]` (encodings in the module header; `µ(P_v)` in (4.23) is the real mass,
`ν(P_v)` the value of the signed measure). Proof: `Setting4.printedEnergy_sub_le_of_finite` with `ε` (4.1), from
`EnergyHypotheses.cellEnergy_sub_le_of_finite` (`ν₁, ν₂ = ν⁺, ν⁻`). -/
theorem proposition_4_2 {T : OrthogonalTiling d} {U V D : Set (Euc d)} {δ : ℝ} {uC : Euc d → ℝ}
    (S : Setting4 T U V D δ uC) [Finite T.V] {μ : Measure (Euc d)} (_hμD : μ Dᶜ = 0) {ν : SignedMeasure (Euc d)}
    (_hνD : ν.totalVariation Dᶜ = 0) (hμ : ∃ δ' C, DecayCondition D μ δ' C)
    (hν : ∃ δ' C, DecayCondition D ν.totalVariation δ' C)
    (hw : IsWeakSolution D μ ν.toJordanDecomposition.posPart ν.toJordanDecomposition.negPart uC)
    {A : Set T.V} (hA : A ⊆ cellsMeeting T U) (_hconn : (CellGeometry.inducedGraph T A).Connected)
    {uD : T.closedVertexSet A → ℝ}
    (hsys : ∀ v (hv : v ∈ A), -discreteLaplacian T (extendZero _ uD) v + (μ (T.cell v).carrier).toReal * uD ⟨v, Or.inl hv⟩ =
      ν (T.cell v).carrier)
    (hbd : ∀ v (hv : v ∈ T.vertexBoundary A), uD ⟨v, Or.inr hv⟩ = uC (T.pos v)) :
    printedEnergy T μ A (extendZero _ uD - fun v => uC (T.pos v)) ≤
      ENNReal.ofReal (d * holderSeminorm uC V (1 - δ) ^ 2 * meshClosed T A ^ (2 * (1 - δ))) *
          volume (starRegion T A) +
        ENNReal.ofReal (supNormGrad uC V ^ 2 * meshClosed T A ^ 2) * μ (cellUnion T A) :=
  S.printedEnergy_sub_le_of_finite hμ hν hw hA (isEffectiveMeshBound_meshClosed S.isBounded_cells A) hsys hbd

/-- **Remark 4.3**. Revised paper, PDF p. 30.
Printed: "It follows from the proof of Proposition 4.1 and Proposition 4.2 that the energy estimates also hold with `ε`
replaced by `sup_{v ∈ A} diam(Q_v)`."
Lean: literal: both estimates, (4.9) under the hypotheses of Proposition 4.1 and (4.24) under those of Proposition 4.2,
with `ε` replaced by `sup_{v ∈ A} diam(Q_v)` (`Revised.S35.meshStar`). Proof: `Setting4.printedEnergy_sub_le_of_minimizer`,
`Setting4.printedEnergy_sub_le_of_finite` with the effective-mesh bound `isEffectiveMeshBound_meshStar`
(`IsEffectiveMeshBound.of_starCell`, the repair of ruling W6). -/
theorem remark_4_3 {T : OrthogonalTiling d} {U V D : Set (Euc d)} {δ : ℝ} {uC : Euc d → ℝ}
    (S : Setting4 T U V D δ uC) :
    (∀ μ : Measure (Euc d), μ Dᶜ = 0 → (∃ δ' C, DecayCondition D μ δ' C) → IsWeakSolution D μ 0 0 uC →
      ∀ A ⊆ cellsMeeting T U, (CellGeometry.inducedGraph T A).Connected → ∀ uD : T.closedVertexSet A → ℝ,
      IsMinimizerAmong (fun u => printedEnergy T μ A (extendZero _ u)) {v | (v : T.V) ∈ T.vertexBoundary A}
        (fun v => uC (T.pos v)) uD →
      printedEnergy T μ A (extendZero _ uD - fun v => uC (T.pos v)) ≤
        ENNReal.ofReal (d * holderSeminorm uC V (1 - δ) ^ 2 * meshStar T A ^ (2 * (1 - δ))) *
            volume (starRegion T A) +
          ENNReal.ofReal (supNormGrad uC V ^ 2 * meshStar T A ^ 2) * μ (cellUnion T A)) ∧
    (Finite T.V → ∀ (μ : Measure (Euc d)) (ν : SignedMeasure (Euc d)), μ Dᶜ = 0 → ν.totalVariation Dᶜ = 0 →
      (∃ δ' C, DecayCondition D μ δ' C) → (∃ δ' C, DecayCondition D ν.totalVariation δ' C) →
      IsWeakSolution D μ ν.toJordanDecomposition.posPart ν.toJordanDecomposition.negPart uC →
      ∀ A ⊆ cellsMeeting T U, (CellGeometry.inducedGraph T A).Connected → ∀ uD : T.closedVertexSet A → ℝ,
      (∀ v (hv : v ∈ A), -discreteLaplacian T (extendZero _ uD) v + (μ (T.cell v).carrier).toReal * uD ⟨v, Or.inl hv⟩ =
        ν (T.cell v).carrier) →
      (∀ v (hv : v ∈ T.vertexBoundary A), uD ⟨v, Or.inr hv⟩ = uC (T.pos v)) →
      printedEnergy T μ A (extendZero _ uD - fun v => uC (T.pos v)) ≤
        ENNReal.ofReal (d * holderSeminorm uC V (1 - δ) ^ 2 * meshStar T A ^ (2 * (1 - δ))) *
            volume (starRegion T A) +
          ENNReal.ofReal (supNormGrad uC V ^ 2 * meshStar T A ^ 2) * μ (cellUnion T A)) :=
  ⟨fun _ _ hμ hw A hA _ _ hmin =>
      S.printedEnergy_sub_le_of_minimizer hμ hw hA (isEffectiveMeshBound_meshStar S.isBounded_cells A) hmin,
    fun _ _ _ _ _ hμ hν hw A hA _ _ hsys hbd =>
      S.printedEnergy_sub_le_of_finite hμ hν hw hA (isEffectiveMeshBound_meshStar S.isBounded_cells A) hsys hbd⟩

end ParameterizedWalk.Paper
