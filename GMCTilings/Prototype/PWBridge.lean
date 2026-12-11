import GMCTilings.Frozen.IsVoronoiPatch
import GMCTilings.Prototype.Voronoi
import ParameterizedWalk.Frozen.WalkConvergenceFiniteTilings
import ParameterizedWalk.Brownian.PCAFUniqueness
import ParameterizedWalk.Brownian.PCAFRevuz

/-!
# Thin module: `Prototype/PWBridge`

The statement-level declarations of this former prototype (GST-ARCH; approved by ruling G20) are now frozen anchors, one per
file in `GMCTilings/Frozen/`, under the same names (packet GST-FROZEN, ruling G19; manifest
`GMCTilings/Frozen/frozen-anchors.json`). This module re-exports them, with the prototype modules it used to import, so that
imports of it keep compiling, and keeps the prototype's proof-side declarations (residue) verbatim below.

Frozen definitions and support lemmas re-exported here: `IsVoronoiPatch`.

Theorem anchors of this file, NOT re-exported (quarantine; the root `GMCTilings.lean` imports them): none. Use the
library proofs (`…_proof`) or the providers (`GMCTilings/Implementation/`, `…_impl`) instead.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk
variable {d : ℕ}

lemma decayCondition_two_smul {D : Set (Euc d)} {ν : Measure (Euc d)} {δ C : ℝ} (h : DecayCondition D ν δ C) :
    DecayCondition D ((2 : ℝ≥0∞) • ν) δ (2 * C) := by
  obtain ⟨h0, h1, hC, hb⟩ := h
  refine ⟨h0, h1, by positivity, fun z hz r hr0 hr1 => ?_⟩
  have hb' := hb z hz r hr0 hr1
  rw [Measure.smul_apply, smul_eq_mul, mul_assoc,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  simp only [ENNReal.ofReal_ofNat]
  gcongr

/-- **Local input of Proposition 7.10, from the sealed Theorem 1.8(3).** `ν` is the speed measure on `D`, and `μ = 2ν` converts the
generator `½Δ` to PW's `Δ`. -/
theorem uniformWalkConvergence_speedMeasure {U D : Set (Euc d)} (hUD : StandingDomains d U D)
    {ν : Measure (Euc d)} {δ C : ℝ} (hν : ν Dᶜ = 0) (hdec : DecayCondition D ν δ C)
    (hfull : HasFullSupport D (measurePCAF ((2 : ℝ≥0∞) • ν) D))
    {G : ℕ → OrthogonalTiling d} (hG : IsTilingSequenceFor G D) (hfin : ∀ n, Finite (G n).V)
    (hshape : ShapeCondition G) {s : (n : ℕ) → Euc d → closedCellsMeeting (G n) U}
    (hs : IsStartSelection G U s) :
    UniformWalkConvergence G hG.locallyFinite ((2 : ℝ≥0∞) • ν) U D
      (measurePCAF ((2 : ℝ≥0∞) • ν) D) s := by
  have hμ : ((2 : ℝ≥0∞) • ν) Dᶜ = 0 := by simp [hν]
  have hdec2 := decayCondition_two_smul hdec
  have hA := isRevuzPCAF_measurePCAF_of_decayCondition hUD.two_le hUD.isOpen_D hUD.bounded_D hμ hdec2
  have hadm : IsAdmissible D ((2 : ℝ≥0∞) • ν) := ⟨hμ, ⟨_, _, hdec2⟩, _, hA, hfull⟩
  exact walkConvergence_finiteTilings d U D hUD _ hadm G hG hfin (Or.inr (Or.inr hshape)) s hs _ hA hfull

/-- On a patch, BRG's conductance (1.1) is the conductance of the statement. -/
lemma IsVoronoiPatch.conductance_eq {S : Set (Euc d)} {T : OrthogonalTiling d} (hT : IsVoronoiPatch S T) (v w : T.V) :
    T.conductance v w = voronoiCond S (T.pos v) (T.pos w) := by
  simp [OrthogonalTiling.conductance, TilingData.conductance, TilingData.facetVolume, TilingData.facet,
    TilingData.edgeLength, hT.cell_eq, voronoiCond]

/-- The cell mass of `2ν`: the rate `π/μ(P_v)` of PW at `μ = 2ν` is the rate `a(v,w)/(2ν(P_v))` of (7.3). -/
lemma cellMass_two_smul (T : OrthogonalTiling d) (ν : Measure (Euc d)) (v : T.V) :
    cellMass T ((2 : ℝ≥0∞) • ν) v = 2 * cellMass T ν v := by
  simp [cellMass, ENNReal.toReal_mul]

end GMCTilings
