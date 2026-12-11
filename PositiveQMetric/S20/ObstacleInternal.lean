import PositiveQMetric.S20.ObstacleWindows
import PositiveQMetric.S12.IntrinsicLowerSemicontinuity
import PositiveQMetric.Appendix.A34

/-!
# The obstacle windows use the actual annular internal metric

SV-20.3, Lemma 13.39, paper pp. 89–90, text lines 4736–4742.
The quotient embedding on the fixed compact port gives its unique ambient
lift. Distances are exactly `ExtMetric.internal` on the open sup-norm annulus,
with no assumption of a finite ambient metric.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal

namespace PositiveQMetric

/-- The quotient image of a compact port buffer. It is written as a range
so the embedding's inverse is literally its unique inverse on that image. -/
def annulusPort {d : ℕ} (K : Set (Space d)) : Set (CollapsedAnnulus d) :=
  range (fun x : K => annulusQuotient (x : Space d))

theorem annulusPort_eq_image {d : ℕ} (K : Set (Space d)) :
    annulusPort K = annulusQuotient '' K := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x, x.property, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩

theorem isClosed_annulusPort {d : ℕ} {K : Set (Space d)} (hK : IsCompact K) :
    IsClosed (annulusPort K) := by
  rw [annulusPort_eq_image]
  exact (hK.image (collapseMap_lipschitz (s20Annulus d)ᶜ).continuous).isClosed

/-- The unique lift of the quotient port, valued in the unchanged annular
ambient subtype. This uses the proved embedding, not an arbitrary section. -/
def annulusPortLift {d : ℕ} {K : Set (Space d)} (hK : IsCompact K)
    (hKO : K ⊆ s20Annulus d) (y : annulusPort K) : s20Annulus d :=
  let x := (isEmbedding_annulusQuotient hK hKO).toHomeomorph.symm y
  ⟨x, hKO x.property⟩

theorem continuous_annulusPortLift {d : ℕ} {K : Set (Space d)}
    (hK : IsCompact K) (hKO : K ⊆ s20Annulus d) :
    Continuous (annulusPortLift hK hKO) := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val.comp
    (isEmbedding_annulusQuotient hK hKO).toHomeomorph.symm.continuous

@[simp] theorem annulusQuotient_annulusPortLift {d : ℕ} {K : Set (Space d)}
    (hK : IsCompact K) (hKO : K ⊆ s20Annulus d) (y : annulusPort K) :
    annulusQuotient (annulusPortLift hK hKO y : Space d) = (y : CollapsedAnnulus d) := by
  exact congrArg Subtype.val
    ((isEmbedding_annulusQuotient hK hKO).toHomeomorph.apply_symm_apply y)

@[simp] theorem annulusPortLift_quotient {d : ℕ} {K : Set (Space d)}
    (hK : IsCompact K) (hKO : K ⊆ s20Annulus d) (x : K) :
    (annulusPortLift hK hKO ⟨annulusQuotient (x : Space d), ⟨x, rfl⟩⟩ : Space d) = x := by
  exact congrArg Subtype.val
    ((isEmbedding_annulusQuotient hK hKO).toHomeomorph.symm_apply_apply x)

/-- The distance used on obstacle windows is precisely the original metric's
actual internal distance in Ω, pulled back by its unique quotient-port lift. -/
def obstaclePortInternal {d : ℕ} (E : ExtMetric (Space d))
    {K : Set (Space d)} (hK : IsCompact K) (hKO : K ⊆ s20Annulus d)
    (x y : annulusPort K) : ℝ≥0∞ :=
  E.internal (s20Annulus d) (annulusPortLift hK hKO x, annulusPortLift hK hKO y)

/-- The intrinsic lower-semicontinuity theorem of SV-12.3 supplies the closed
speed tests. Its exact bounded-ball and germ-access predecessors are explicit. -/
theorem lowerSemicontinuous_obstaclePortInternal {d : ℕ}
    (E : LSCMetric (Space d))
    (hbounded : MetricBallsBoundedInput E.toExtMetric)
    (hgerm : BoundedPathGermAccessInput E.toExtMetric)
    {K : Set (Space d)} (hK : IsCompact K) (hKO : K ⊆ s20Annulus d) :
    LowerSemicontinuous (fun xy : annulusPort K × annulusPort K =>
      obstaclePortInternal E.toExtMetric hK hKO xy.1 xy.2) :=
  (lowerSemicontinuous_intrinsic E hbounded hgerm (isOpen_s20Annulus d)).comp
    (((continuous_annulusPortLift hK hKO).comp continuous_fst).prodMk
      ((continuous_annulusPortLift hK hKO).comp continuous_snd))

/-- SV-20.3's compact fixed-E fiber on the literal collapsed-annulus carrier,
using the actual `E^Ω` and its exact previously proved lsc theorem. -/
theorem isCompact_internalObstacleWindowFiber {d : ℕ}
    (E : LSCMetric (Space d))
    (hbounded : MetricBallsBoundedInput E.toExtMetric)
    (hgerm : BoundedPathGermAccessInput E.toExtMetric)
    {K : Set (Space d)} (hK : IsCompact K) (hKO : K ⊆ s20Annulus d)
    (A M a β h τ : ℝ) (hA : 0 ≤ A) (χ : C(CollapsedAnnulus d, ℝ))
    (ha : 0 < a) (hβ : 0 ≤ β) (hh : 0 ≤ h) :
    IsCompact (Subtype.val '' obstacleWindowFiber (A := A) (M := M) (a := a)
      (β := β) (τ := τ) (hA := hA) (χ := χ)
      (obstaclePortInternal E.toExtMetric hK hKO) hh) :=
  isCompact_obstacleWindowFiber (isClosed_annulusPort hK) ha hβ hh _
    (lowerSemicontinuous_obstaclePortInternal E hbounded hgerm hK hKO)

/-- Open annular subtypes have the locally compact topology required by the
source epigraph coding theorem. -/
local instance annulus_locallyCompact (d : ℕ) : LocallyCompactSpace (s20Annulus d) :=
  (isOpen_s20Annulus d).locallyCompactSpace

/-- The actual annular internal distance, in the existing Appendix A.4 code. -/
def obstacleIntrinsicCode {d : ℕ} (E : LSCMetric (Space d))
    (hbounded : MetricBallsBoundedInput E.toExtMetric)
    (hgerm : BoundedPathGermAccessInput E.toExtMetric) :
    Appendix.EpigraphFun (s20Annulus d × s20Annulus d) :=
  ⟨E.toExtMetric.internal (s20Annulus d),
    lowerSemicontinuous_intrinsic E hbounded hgerm (isOpen_s20Annulus d)⟩

/-- In the source's actual epigraph carrier, joint window admissibility is
closed. Each fixed rational (or real) pair is a closed sublevel of jointly
lower-semicontinuous evaluation at continuously moving window points. -/
theorem isClosed_internalObstacleWindowCodeGraph {d : ℕ}
    {K : Set (Space d)} (hK : IsCompact K) (hKO : K ⊆ s20Annulus d)
    (A M a β h τ : ℝ) (hA : 0 ≤ A) (χ : C(CollapsedAnnulus d, ℝ)) (hh : 0 ≤ h) :
    IsClosed {fc : Appendix.EpigraphFun (s20Annulus d × s20Annulus d) ×
      GeometricObstacle (A := A) (M := M) (a := a) (β := β)
        (h := h) (τ := τ) (hA := hA) (χ := χ) (B := annulusPort K) |
      fc.2 ∈ obstacleWindowFiber
        (fun x y => fc.1 (annulusPortLift hK hKO x, annulusPortLift hK hKO y)) hh} := by
  change IsClosed {fc : Appendix.EpigraphFun (s20Annulus d × s20Annulus d) ×
      GeometricObstacle (A := A) (M := M) (a := a) (β := β)
        (h := h) (τ := τ) (hA := hA) (χ := χ) (B := annulusPort K) |
      ∀ i, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
        fc.1 (annulusPortLift hK hKO (obstaclePortCurve fc.2 i s),
          annulusPortLift hK hKO (obstaclePortCurve fc.2 i t)) ≤
            ENNReal.ofReal (h * dist s t)}
  simp only [ofPred_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun s =>
    isClosed_iInter fun _ => isClosed_iInter fun t => isClosed_iInter fun _ => ?_
  have hs : Continuous (fun fc : Appendix.EpigraphFun (s20Annulus d × s20Annulus d) ×
      GeometricObstacle (A := A) (M := M) (a := a) (β := β)
        (h := h) (τ := τ) (hA := hA) (χ := χ) (B := annulusPort K) =>
      annulusPortLift hK hKO (obstaclePortCurve fc.2 i s)) :=
    (continuous_annulusPortLift hK hKO).comp ((continuous_obstaclePortCurve i).comp
      (continuous_snd.prodMk continuous_const))
  have ht : Continuous (fun fc : Appendix.EpigraphFun (s20Annulus d × s20Annulus d) ×
      GeometricObstacle (A := A) (M := M) (a := a) (β := β)
        (h := h) (τ := τ) (hA := hA) (χ := χ) (B := annulusPort K) =>
      annulusPortLift hK hKO (obstaclePortCurve fc.2 i t)) :=
    (continuous_annulusPortLift hK hKO).comp ((continuous_obstaclePortCurve i).comp
      (continuous_snd.prodMk continuous_const))
  exact (Appendix.EpigraphFun.lowerSemicontinuous_eval.comp
    (continuous_fst.prodMk (hs.prodMk ht))).isClosed_preimage _

/-- SV-20.3's Borel metric/code graph, for the Borel sigma field of the
paper's epigraph topology and the geometric uniform-curve topology. -/
theorem measurableSet_internalObstacleWindowCodeGraph {d : ℕ}
    {K : Set (Space d)} (hK : IsCompact K) (hKO : K ⊆ s20Annulus d)
    (A M a β h τ : ℝ) (hA : 0 ≤ A) (χ : C(CollapsedAnnulus d, ℝ)) (hh : 0 ≤ h) :
    @MeasurableSet
      (Appendix.EpigraphFun (s20Annulus d × s20Annulus d) ×
        GeometricObstacle (A := A) (M := M) (a := a) (β := β)
          (h := h) (τ := τ) (hA := hA) (χ := χ) (B := annulusPort K))
      (borel _) {fc | fc.2 ∈ obstacleWindowFiber
        (fun x y => fc.1 (annulusPortLift hK hKO x, annulusPortLift hK hKO y)) hh} := by
  letI : MeasurableSpace (Appendix.EpigraphFun (s20Annulus d × s20Annulus d) ×
      GeometricObstacle (A := A) (M := M) (a := a) (β := β)
        (h := h) (τ := τ) (hA := hA) (χ := χ) (B := annulusPort K)) := borel _
  letI : BorelSpace (Appendix.EpigraphFun (s20Annulus d × s20Annulus d) ×
      GeometricObstacle (A := A) (M := M) (a := a) (β := β)
        (h := h) (τ := τ) (hA := hA) (χ := χ) (B := annulusPort K)) := ⟨rfl⟩
  exact (isClosed_internalObstacleWindowCodeGraph hK hKO A M a β h τ hA χ hh).measurableSet

#print axioms annulusQuotient_annulusPortLift
#print axioms lowerSemicontinuous_obstaclePortInternal
#print axioms isCompact_internalObstacleWindowFiber
#print axioms isClosed_internalObstacleWindowCodeGraph
#print axioms measurableSet_internalObstacleWindowCodeGraph

end PositiveQMetric
