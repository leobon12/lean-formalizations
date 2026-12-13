import HigherDimLQGMetric.Frozen.IsStrongExpMetric
import HigherDimLQGMetric.Frozen.IsNormalizedLGF
import HigherDimLQGMetric.Frozen.DistExp
import HigherDimLQGMetric.Frozen.NormLGFLaw
import HigherDimLQGMetric.Frozen.NormLGFLawSpec
import HigherDimLQGMetric.Frozen.BumpTest
import HigherDimLQGMetric.Frozen.UnitSphereProb
import HigherDimLQGContinuity.Frozen.SupDistLU
import HigherDimLQGContinuity.Frozen.IsMedianOne
import HigherDimLQGContinuity.Frozen.EuclidDistC
import HigherDimLFPP.Frozen.E1
import HigherDimLFPP.Upper.PolygonMeasure
import LQGMetric.Statement.LFPP
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Probability.Distributions.Gaussian.Real
import LQGMetric.Statement.Dimension
import SmallParameterAllDim.Frozen.F.Defs.FaceDist
import HigherDimLQGMetric.Limits.Median
import HigherDimLQGContinuity.Frozen.Prop18
import SmallParameterAllDim.Bridge.DistExpTwo
import HigherDimLQGMetric.Sphere.Var
import HigherDimLQGMetric.Field.SphereAvgBasic

/-!
# Provider of `SmallParameterAllDim.faceDist_euclid` (reserved by packet FREEZE-FG)

Implementation module of the DRAFT_SORRY frozen anchor `SmallParameterAllDim.Frozen.F.Sanity.FaceDistEuclid` (`SmallParameterAllDim/Frozen/F/Sanity/FaceDistEuclid.lean`).
Reserved export: `SmallParameterAllDim.Provider.F.faceDist_euclid`, with exactly the anchor's statement. At freeze time this stub has no declaration; the
frozen anchor imports it (the guard requires it in the frozen prefix). It must never import the anchor module. While
the anchor is DRAFT_SORRY, no module other than the anchor may import this module (quarantine).

Filled by SEAL-PREP-1 (2026-12-12): the declaration below is the anchor's prefix text (docstring and declaration up to `:=`) byte for byte, except that the declared name is replaced by the reserved export `SmallParameterAllDim.Provider.F.faceDist_euclid` (written `_root_.…` inside the anchor's own namespace, so the statement elaborates in the anchor's exact `namespace`/`open` context); the only other change is to binder brackets before the type colon (the explicit hypothesis binder(s) `hd` given the default `:= by assumption`), so that the guard's trivial seal body `by exact <export>` elaborates inside the anchor, where these binders are local hypotheses (PositiveQMetric precedent: its providers `upperExponent_finite`, `theorem12`). Types, binder names and order are unchanged; the simulated seal checks that the anchor's exact statement follows. Proof: the one kept by FREEZE-FG in `planning/drafts/FREEZE-FG/proofs/F-Defs-sanity.lean.txt`; private copies of the helper(s) it uses: `zero_mem_cubeFace`, `e₁_mem_cubeFace`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace SmallParameterAllDim

open MeasureTheory Filter Topology Set
open HigherDimLQGMetric
open HigherDimLFPP (Rd e₁)

private theorem zero_mem_cubeFace (d : ℕ) : (0 : Rd d) ∈ cubeFace d 0 := by
  refine ⟨fun i => ?_, fun i _ => ?_⟩ <;> simp

private theorem e₁_mem_cubeFace (d : ℕ) : e₁ d ∈ cubeFace d 1 := by
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · by_cases hi : (i : ℕ) = 0 <;> simp [e₁, hi]
  · simp [e₁, hi]

/-- The Euclidean face distance is `1` (`d ≥ 1`): the opposite-face normalization is nondegenerate at `γ = 0`. -/
theorem _root_.SmallParameterAllDim.Provider.F.faceDist_euclid {d : ℕ} (hd : 1 ≤ d := by assumption) :
    faceDist d (HigherDimLQGContinuity.euclidDistC d) = 1 := by
  have hlow : ∀ x ∈ cubeFace d 0, ∀ y ∈ cubeFace d 1, 1 ≤ dist x y := by
    intro x hx y hy
    let i₀ : Fin d := ⟨0, hd⟩
    have h0 : x i₀ = 0 := hx.2 i₀ rfl
    have h1 : y i₀ = 1 := hy.2 i₀ rfl
    have : |x i₀ - y i₀| ≤ dist x y := by
      have := PiLp.norm_apply_le (p := 2) (x - y) i₀
      simpa [dist_eq_norm, Real.norm_eq_abs] using this
    rw [h0, h1] at this
    norm_num at this
    exact this
  unfold faceDist
  apply le_antisymm
  · -- the pair `(0, e₁)` realizes distance `1`
    have hb : BddBelow (Set.range fun x : cubeFace d 0 =>
        ⨅ y : cubeFace d 1, HigherDimLQGContinuity.euclidDistC d ((x : Rd d), (y : Rd d))) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨x, rfl⟩
      have : Nonempty (cubeFace d 1) := ⟨⟨e₁ d, e₁_mem_cubeFace d⟩⟩
      exact le_ciInf fun y => show (0 : ℝ) ≤ dist (x : Rd d) (y : Rd d) from dist_nonneg
    refine (ciInf_le hb ⟨0, zero_mem_cubeFace d⟩).trans ?_
    have hb' : BddBelow (Set.range fun y : cubeFace d 1 =>
        HigherDimLQGContinuity.euclidDistC d (((⟨0, zero_mem_cubeFace d⟩ : cubeFace d 0) : Rd d),
          (y : Rd d))) :=
      ⟨0, by rintro _ ⟨y, rfl⟩; exact show (0 : ℝ) ≤ dist (0 : Rd d) (y : Rd d) from dist_nonneg⟩
    refine (ciInf_le hb' ⟨e₁ d, e₁_mem_cubeFace d⟩).trans (le_of_eq ?_)
    change dist (0 : Rd d) (e₁ d) = 1
    rw [dist_comm, dist_zero_right]
    have : ‖e₁ d‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      rw [Finset.sum_eq_single (⟨0, hd⟩ : Fin d)]
      · simp [e₁]
      · intro b _ hb
        have : (b : ℕ) ≠ 0 := fun h => hb (Fin.ext h)
        simp [e₁, this]
      · simp
    nlinarith [norm_nonneg (e₁ d)]
  · have : Nonempty (cubeFace d 0) := ⟨⟨0, zero_mem_cubeFace d⟩⟩
    have : Nonempty (cubeFace d 1) := ⟨⟨e₁ d, e₁_mem_cubeFace d⟩⟩
    exact le_ciInf fun x => le_ciInf fun y =>
      show (1 : ℝ) ≤ dist (x : Rd d) (y : Rd d) from hlow x x.2 y y.2

end SmallParameterAllDim
