import ParameterizedWalk.NonVacuity.LiteralWitness
import ParameterizedWalk.Walk.LiteralCoupling

/-!
# Non-vacuity: the literal forms of Theorems 1.8, 1.9, 1.10 apply (PW-NV-LITERAL)

The frozen statements and `Theorem110LiteralStatement`, applied to the witnesses of `LiteralWitness.lean`. Since the applications
typecheck, no hypothesis of the literal forms is contradictory. As in `Hypotheses.lean`, the `*_applies` theorems assume the statement
and are not results about the walks.

The `exists_isLiteralWalk_*` theorems assume nothing: on these tilings **the walk on the literal `G_n` exists**.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ParameterizedWalk

open BouRabeeGwynne ReflectedWalk

variable {d : ℕ}

/-- The walk on the literal `G_n` exists on the cube grids of `(-2,2)^d`, from `n = 1` on, for `λ|_D` and for `b · λ|_D`. -/
theorem exists_isLiteralWalk_cubeGrid (hd : 2 ≤ d) :
    ∃ (G : ℕ → OrthogonalTiling d) (hG : IsTilingSequenceFor G (openCube d 2)), (∀ n, Finite (G n).V) ∧ ∀ n, 1 ≤ n →
      (∃ 𝓧, IsLiteralWalk (G n) (hG.locallyFinite n) (volume.restrict (openCube d 2)) 𝓧) ∧
      ∃ 𝓧, IsLiteralWalk (G n) (hG.locallyFinite n) (densityMeasure (openCube d 2) radialDensity) 𝓧 := by
  obtain ⟨G, hG, -, -, hfin, -, -, -, -, hL⟩ := exists_literal_cubeGrid_witness (d := d) hd
  exact ⟨G, hG, hfin, fun n hn => ⟨(hL _ isAdmissible_volume_openCube n hn).exists_isLiteralWalk univ,
    (hL _ radialDensityMeasure_openCube_properties.1 n hn).exists_isLiteralWalk univ⟩⟩

/-- The walk on the literal `G_n` exists on infinite tilings of `(-2,2)^d` with `X_n = {0}`, for every `n`. -/
theorem exists_isLiteralWalk_infinite (hd : 2 ≤ d) :
    ∃ (G : ℕ → OrthogonalTiling d) (hG : IsTilingSequenceFor G (openCube d 2)), (∀ n, Infinite (G n).V) ∧
      (∀ n, singularSet (G n) = {0}) ∧
      ∀ᶠ n in atTop, ∃ 𝓧, IsLiteralWalk (G n) (hG.locallyFinite n) (volume.restrict (openCube d 2)) 𝓧 := by
  obtain ⟨G, hG, -, -, -, -, -, -, -, hL, hinf, hX⟩ := theorem19_literal_infinite_hypotheses (d := d) hd
  exact ⟨G, hG, hinf, hX, hL.mono fun n hn => hn.exists_isLiteralWalk univ⟩

/-- **The literal Theorem 1.8 applies**, in its volume case, to `λ|_D`. -/
theorem theorem18_literal_applies (hd : 2 ≤ d) (h : Theorem18Statement) :
    ∃ (G : ℕ → OrthogonalTiling d) (hG : IsTilingSequenceFor G (openCube d 2))
      (s : (n : ℕ) → Euc d → closedCellsMeeting (G n) (Metric.ball (0 : Euc d) 1)),
      LiteralWalkConvergence G hG.locallyFinite (volume.restrict (openCube d 2)) (Metric.ball (0 : Euc d) 1) (openCube d 2)
        (lebesguePCAF (openCube d 2)) s := by
  obtain ⟨G, hG, s, hS, hfin, -, hvol, -, hs, hL⟩ := exists_literal_cubeGrid_witness (d := d) hd
  have hD := isOpen_openCube (d := d) (R := 2) two_pos
  exact ⟨G, hG, s, theorem18_literal h hS (isAdmissible_volume_restrict hD) hG hfin (Or.inr (Or.inl ⟨hvol, rfl⟩)) hs
    (isRevuzPCAF_lebesguePCAF hD) (hasFullSupport_lebesguePCAF hD)
    (eventually_atTop.2 ⟨1, hL _ isAdmissible_volume_openCube⟩)⟩

/-- **The literal Theorem 1.8 applies**, in its shape case, to `μ = (1 + ‖x‖) · λ|_D`, no multiple of Lebesgue measure. -/
theorem theorem18_literal_density_applies (hd : 2 ≤ d) (h : Theorem18Statement) :
    ∃ (G : ℕ → OrthogonalTiling d) (hG : IsTilingSequenceFor G (openCube d 2))
      (s : (n : ℕ) → Euc d → closedCellsMeeting (G n) (Metric.ball (0 : Euc d) 1)),
      LiteralWalkConvergence G hG.locallyFinite (densityMeasure (openCube d 2) radialDensity) (Metric.ball (0 : Euc d) 1)
        (openCube d 2) (densityPCAF (openCube d 2) radialDensity) s := by
  obtain ⟨G, hG, s, hS, hadm, hfin, hshape, hs, hA, hF, hL, -⟩ := theorem18_literal_density_hypotheses (d := d) hd
  exact ⟨G, hG, s, theorem18_literal h hS hadm hG hfin (Or.inr (Or.inr hshape)) hs hA hF hL⟩

/-- **The literal Theorem 1.9 applies**, in its shape case, with infinitely many tiles and `X_n = {0}`. -/
theorem theorem19_literal_applies (hd : 2 ≤ d) (h : Theorem19Statement) :
    ∃ (G : ℕ → OrthogonalTiling d) (hG : IsTilingSequenceFor G (openCube d 2))
      (s : (n : ℕ) → Euc d → closedCellsMeeting (G n) (Metric.ball (0 : Euc d) 1)),
      (∀ n, Infinite (G n).V) ∧ (∀ n, singularSet (G n) = {0}) ∧
      LiteralWalkConvergence G hG.locallyFinite (volume.restrict (openCube d 2)) (Metric.ball (0 : Euc d) 1) (openCube d 2)
        (lebesguePCAF (openCube d 2)) s := by
  obtain ⟨G, hG, s, hS, hshape, htd, hs, hA, hF, hL, hinf, hX⟩ := theorem19_literal_infinite_hypotheses (d := d) hd
  exact ⟨G, hG, s, hinf, hX, theorem19_literal h hS hG (Or.inr ⟨hshape, htd⟩) hs hA hF hL⟩

/-- **The literal Theorem 1.10 applies**, on infinite tilings with `X_n = {0}`, for every `d ≥ 2`. -/
theorem theorem110_literal_applies (hd : 2 ≤ d) (h : Theorem110LiteralStatement) :
    ∃ (G : ℕ → OrthogonalTiling d) (hG : IsTilingSequenceFor G (openCube d 2)) (𝓧 : (n : ℕ) → ProcessFamily (G n).V),
      (∀ n, Infinite (G n).V) ∧
      ∀ᶠ n in atTop, IsLiteralWalk (G n) (hG.locallyFinite n) (volume.restrict (openCube d 2)) (𝓧 n) := by
  obtain ⟨G, hG, s, hS, hshape, -, hs, hA, hF, hL, hinf, -⟩ := theorem19_literal_infinite_hypotheses (d := d) hd
  obtain ⟨𝓧, -, hw, -⟩ := h d _ _ hS G hG hshape s hs _ hA hF hL
  exact ⟨G, hG, 𝓧, hinf, hw⟩

/-- **The literal Theorem 1.10 applies with a singular set which is not totally disconnected**, for every `d ≥ 3`. -/
theorem theorem110_literal_nonTD_applies (hd : 3 ≤ d) (h : Theorem110LiteralStatement) :
    ∃ (G : ℕ → OrthogonalTiling d) (hG : IsTilingSequenceFor G (openCube d 2)) (𝓧 : (n : ℕ) → ProcessFamily (G n).V),
      (∀ n, ¬ IsTotallyDisconnected (singularSet (G n))) ∧
      ∀ᶠ n in atTop, IsLiteralWalk (G n) (hG.locallyFinite n) (volume.restrict (openCube d 2)) (𝓧 n) := by
  obtain ⟨G, hG, s, hS, hshape, hs, hA, hF, hL, -, hX⟩ := theorem110_literal_nonTD_hypotheses (d := d) hd
  obtain ⟨𝓧, -, hw, -⟩ := h d _ _ hS G hG hshape s hs _ hA hF hL
  exact ⟨G, hG, 𝓧, hX, hw⟩

end ParameterizedWalk
