import MinkowskiContent.Toll.CapBorel
import MinkowskiContent.Toll.Estimates
import MinkowskiContent.Boundary.Diam

/-!
# A.e.-measurability of the toll quantities for `D_{X+g}` (blueprint B §5.3 inputs; packet MB-3)

Source: blueprint `blueprint/B.md` §1.1 (I-A3: Borel versions for every perturbed metric on one event), §5.3.

For a strong metric `D`, the fine field `X` of a white noise and a deterministic `g ∈ C(ℝ^d)`, the right-hand sides of
(9.3)/(9.5) are a.e.-measurable random variables (so that their moments can be computed with `lintegral` additivity and
Hölder in packet MB-4):

* `aemeasurable_coverExcess_addFun`: `ω ↦ K_r(T; D_{X+g}^V)` for every open `V` and `T ⊆ V`;
* `aemeasurable_tollU_addFun`, `aemeasurable_tollJ_addFun`, `aemeasurable_tollZ_addFun`, `aemeasurable_tollB_addFun`;
* `aemeasurable_diamIn_skeleton_addFun`: `ω ↦ diam(S; D_{X+g}^U)` (the dominator of `1_{𝔅}` in `tollBadInd_le`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace MinkowskiContent.Toll

open HigherDimLQGMetric (DistRd ContMetric IsStrongExpMetric diamIn setDistIn addFun)
open HigherDimLFPP (Rd WN IsWhiteNoise)
open MinkowskiContent.Endgame (cube openCube tripleCube internalCoverNum)
open MinkowskiContent.Scale (gen subCorner skeleton isOpen_tripleCube cube_subset_tripleCube cubeExcess)
open MinkowskiContent.Field (fieldX)

variable {d : ℕ}

section Field

variable [NeZero d] {ξ Q : ℝ} {D : DistRd d → ContMetric d}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

theorem measurable_D_addFun (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) (g : C(Rd d, ℝ)) :
    Measurable fun ω => D (addFun (fieldX P W ω) g) :=
  hD.measurable.comp ((HigherDimLQGMetric.measurable_addFun_left g).comp (MinkowskiContent.Field.measurable_fieldX hW))

theorem ae_isLength_addFun (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) (g : C(Rd d, ℝ)) :
    ∀ᵐ ω ∂P, (D (addFun (fieldX P W ω) g)).IsLength := by
  have := hW.isProbabilityMeasure
  exact (MinkowskiContent.Coarse.ae_forall_isLength_addFun hD P (MinkowskiContent.Field.isLGFPlusCont_fieldX hW)).mono
    fun ω hω => hω g

/-- `ω ↦ K_r(T; D_{X+g}^V)` is a.e.-measurable (`V` open, `T ⊆ V`). -/
theorem aemeasurable_coverExcess_addFun (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) (g : C(Rd d, ℝ))
    {V T : Set (Rd d)} (hV : IsOpen V) (hTV : T ⊆ V) (r : ℝ) :
    AEMeasurable (fun ω => coverExcess (D (addFun (fieldX P W ω) g)) V T r) P := by
  have h1 : Measurable fun ω =>
      (MinkowskiContent.Coarse.internalCoverNumB V T (D (addFun (fieldX P W ω) g), r) : ℕ∞) :=
    (MinkowskiContent.Coarse.measurable_internalCoverNumB V T).comp
      ((measurable_D_addFun hD hW g).prodMk measurable_const)
  have h2 : Measurable fun ω =>
      ((MinkowskiContent.Coarse.internalCoverNumB V T (D (addFun (fieldX P W ω) g), r) : ℕ∞) : ℝ≥0∞) :=
    measurable_from_top.comp h1
  have h3 : Measurable fun ω =>
      ((MinkowskiContent.Coarse.internalCoverNumB V T (D (addFun (fieldX P W ω) g), r) : ℕ∞) : ℝ≥0∞) - 1 :=
    h2.sub measurable_const
  refine h3.aemeasurable.congr ?_
  filter_upwards [ae_isLength_addFun hD hW g] with ω hω
  rw [coverExcess, MinkowskiContent.Coarse.internalCoverNum_eq_B _ hω hV hTV]

theorem aemeasurable_cubeExcess_addFun' (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) (g : C(Rd d, ℝ))
    (r : ℝ) (b : Fin d → ℝ) {t : ℝ} (ht : 0 < t) :
    AEMeasurable (fun ω => cubeExcess (D (addFun (fieldX P W ω) g)) r b t) P :=
  aemeasurable_coverExcess_addFun hD hW g (isOpen_tripleCube b t) (cube_subset_tripleCube ht) r

variable {a : Fin d → ℝ} {s : ℝ} {m : ℕ}

theorem aemeasurable_tollU_addFun (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) (g : C(Rd d, ℝ))
    (hs : 0 < s) (hm : 0 < m) (ε : ℝ) :
    AEMeasurable (fun ω => tollU (D (addFun (fieldX P W ω) g)) m a s ε) P :=
  (aemeasurable_cubeExcess_addFun' hD hW g _ a hs).add
    (Finset.aemeasurable_fun_sum _ fun _ _ => aemeasurable_cubeExcess_addFun' hD hW g _ _ (child_side_pos hs hm))

theorem aemeasurable_tollJ_addFun (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) (g : C(Rd d, ℝ))
    (hs : 0 < s) (hm : 0 < m) (ε : ℝ) :
    AEMeasurable (fun ω => tollJ (D (addFun (fieldX P W ω) g)) m a s ε) P :=
  Finset.aemeasurable_fun_sum _ fun _ _ =>
    (aemeasurable_cubeExcess_addFun' hD hW g _ _ (child_side_pos hs hm)).min
      (aemeasurable_cubeExcess_addFun' hD hW g _ _ (child_side_pos hs hm))

theorem aemeasurable_tollZ_addFun (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) (g : C(Rd d, ℝ))
    (hs : 0 < s) (hm : 0 < m) (ε : ℝ) :
    AEMeasurable (fun ω => tollZ (D (addFun (fieldX P W ω) g)) m a s ε) P :=
  (aemeasurable_coverExcess_addFun hD hW g (isOpen_tripleCube a s) (skeleton_subset_tripleCube hs) _).add
    (Finset.aemeasurable_fun_sum _ fun k _ => aemeasurable_coverExcess_addFun hD hW g (isOpen_childTriple k)
      (frontier_dblCube_subset (child_side_pos hs hm)) _)

theorem aemeasurable_tollB_addFun (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W) (g : C(Rd d, ℝ))
    (hs : 0 < s) (hm : 0 < m) :
    AEMeasurable (fun ω => tollB (D (addFun (fieldX P W ω) g)) m a s) P :=
  aemeasurable_const.add (Finset.aemeasurable_fun_sum _ fun _ _ =>
    aemeasurable_capB_addFun hD hW g _ (child_side_pos hs hm))

theorem aemeasurable_diamIn_skeleton_addFun (hD : IsStrongExpMetric d ξ Q D) (hW : IsWhiteNoise P W)
    (g : C(Rd d, ℝ)) (hs : 0 < s) :
    AEMeasurable (fun ω => diamIn (D (addFun (fieldX P W ω) g)) (tripleCube a s) (skeleton m a s)) P := by
  obtain ⟨Φ, hΦ, hΦeq⟩ := MinkowskiContent.Boundary.exists_measurable_diamIn (isOpen_tripleCube a s)
    (skeleton_subset_tripleCube (m := m) hs)
  refine (hΦ.comp (measurable_D_addFun hD hW g)).aemeasurable.congr ?_
  filter_upwards [ae_isLength_addFun hD hW g] with ω hω
  exact (hΦeq _ hω).symm

end Field

end MinkowskiContent.Toll
