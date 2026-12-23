import NonposCharge.Defs.S02
import NonposCharge.Defs.Metric
import NonposCharge.Defs.Epigraph
import PositiveQMetric.S11.SmoothMetric
import PositiveQMetric.S14.Geometry
import Mathlib.Algebra.Order.Positive.Field

/-!
# Definitions for Section 9, first part: locally regular metrics and their internal metrics

| text | Lean |
|---|---|
| positive numbers `(0,∞)` | `PosReal` (a subtype; the units `s_j`, `κ_j` have values in it) |
| `D(x,y;U)`, `D(A,B;U)`, Definition 1.6 | `intDist D U x y`, `intSetDist D U A B`; `∞` if there is no `D`-path in `U` |
| `D_f`, `f` continuous, as an extended metric | `pathMet ξ f` (`pathMet_apply`: its values are those of Definition 1.2) |
| `w · D` as an extended metric | `weylMet D w`; its values are `weyl D w` for locally regular `D` (`IsLocallyRegular.weylMet_apply`) |
| `c D`; `(x,y) ↦ c D(z + r x, z + r y)` | `smulMet c D`; `affMet c r z D` |
| locally regular metric, Definition 9.1 | `IsLocallyRegular D` |
| cube `2^{-s}(v + [0,1]^d)`, polycube, `F ⋐ F'` | `gridCube s v`, `Polycube d`, `F.Inside F'` |
| `D(·,·;F) ∈ LSC(F)`, the family `(D(·,·;F))_F ∈ ∏_F LSC(F)` | `epiOn`, `D.fam : FamLSC d` |
| Borel sets of metrics, Convention 9.4 | the instance `MeasurableSpace (ExtMetric (Space d))` |

`D : ExtMetric (Space d)` is any separating extended metric; that it is locally regular is a hypothesis of the statements.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge

variable {d : ℕ}

/-- The set `(0,∞)` of the text, for units and normalizing constants. It is a commutative group. -/
abbrev PosReal := {x : ℝ // 0 < x}

/-- A real number as an element of `(0,∞)`. The default value `1` for `x ≤ 0` is harmless: the function is applied to `a_t` and to real values of
`C_*(ω)` only, which are positive in all statements (`Setup.a_pos`; the hypothesis `C_*(ω) ∈ [C₁⁻¹, C₁]` of Lemma 10.8). -/
def toPos (x : ℝ) : PosReal := if h : 0 < x then ⟨x, h⟩ else 1

theorem coe_toPos {x : ℝ} (h : 0 < x) : (toPos x : ℝ) = x := by rw [toPos, dite_eq_left h]

/-- `2^s` as an element of `(0,∞)`. -/
def twoPow (s : ℝ) : PosReal := ⟨(2 : ℝ) ^ s, Real.rpow_pos_of_pos (by norm_num) s⟩

/-! ### Internal distances and operations on metrics -/

/-- `D(x,y;U)` of **Definition 1.6** (`def:metric`) for all points `x, y`: the infimum of the lengths of `D`-paths in `U` from `x` to `y`, `∞` if there is none (for instance
if `x ∉ U`). For `x, y ∈ U` it is `D.internal U (x,y)` of the library, which is defined on `U × U` only (`intDist_eq_internal`). -/
def intDist (D : ExtMetric (Space d)) (U : Set (Space d)) (x y : Space d) : ℝ≥0∞ :=
  internalEDist (D.pt '' U) (D.pt x) (D.pt y)

theorem intDist_eq_internal (D : ExtMetric (Space d)) (U : Set (Space d)) (p : U × U) :
    intDist D U p.1 p.2 = D.internal U p := rfl

/-- `D(A,B;U) = inf_{x ∈ A, y ∈ B} D(x,y;U)`, **Definition 1.6**. -/
def intSetDist (D : ExtMetric (Space d)) (U A B : Set (Space d)) : ℝ≥0∞ := ⨅ x ∈ A, ⨅ y ∈ B, intDist D U x y

/-- The metric `D_f = D_f(·,·;ℝ^d)` of Definition 1.2 (`def:pathmetric`) for continuous `f`, as an extended metric; its values are `weightedDistanceIn ξ f univ`
(`pathMet_apply`). -/
def pathMet (ξ : ℝ) (f : C(Space d, ℝ)) : ExtMetric (Space d) := S11.contExtMetric (fieldLfppMetric ξ f)

theorem pathMet_apply (ξ : ℝ) (f : C(Space d, ℝ)) (x y : Space d) :
    pathMet ξ f (x, y) = weightedDistanceIn ξ f univ x y := by
  rw [weightedDistanceIn_univ ξ f.continuous, fieldLfppE_eq_ofReal_fieldLfpp f.continuous]
  rfl

theorem pathMet_isLength (ξ : ℝ) (f : C(Space d, ℝ)) : (pathMet ξ f).IsLength :=
  S11.contExtMetric_isLength _ (fieldLfppMetric_isLength ξ f)

/-- The metric `(x,y) ↦ c D(z + r x, z + r y)`, `c, r > 0`. -/
def affMet (c r : PosReal) (z : Space d) (D : ExtMetric (Space d)) : ExtMetric (Space d) where
  dist p := ENNReal.ofReal c * D (z + (r : ℝ) • p.1, z + (r : ℝ) • p.2)
  isExtMetric := by
    have hc : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 c.2).ne'
    refine ⟨fun x => by simp, fun x y h => ?_, fun x y => congrArg _ (D.comm _ _), fun x y w => ?_⟩
    · have h1 := (mul_eq_zero.1 h).resolve_left hc
      have h2 := add_left_cancel ((D.eq_zero_iff _ _).1 h1)
      exact smul_right_injective _ r.2.ne' h2
    · rw [← mul_add]; exact mul_le_mul' le_rfl (D.triangle _ _ _)

@[simp] theorem affMet_apply (c r : PosReal) (z x y : Space d) (D : ExtMetric (Space d)) :
    affMet c r z D (x, y) = ENNReal.ofReal c * D (z + (r : ℝ) • x, z + (r : ℝ) • y) := rfl

/-- The metric `c D`, `c > 0`. -/
def smulMet (c : PosReal) (D : ExtMetric (Space d)) : ExtMetric (Space d) := affMet c 1 0 D

@[simp] theorem smulMet_apply (c : PosReal) (D : ExtMetric (Space d)) (x y : Space d) :
    smulMet c D (x, y) = ENNReal.ofReal c * D (x, y) := by
  simp only [smulMet, affMet_apply, Positive.val_one, one_smul, zero_add]

open Classical in
/-- The metric `w · D` of Definition 1.6 as an extended metric. If `w` is positive and continuous along the topology of `D`, this is the weighted metric of the library, whose values
are those of `weyl D w` (`weylMet_apply`). The default value `D` is harmless: for locally regular `D` and positive continuous `w`, the only case in the text, the condition is
satisfied (`IsLocallyRegular.weylMet_apply`), and random metrics are locally regular almost surely. -/
def weylMet (D : ExtMetric (Space d)) (w : Space d → ℝ) : ExtMetric (Space d) :=
  if h : Continuous (w ∘ D.val) ∧ ∀ x, 0 < w x then D.weighted w h.1 h.2 else D

theorem weylMet_apply {D : ExtMetric (Space d)} {w : Space d → ℝ} (hw : Continuous (w ∘ D.val)) (hpos : ∀ x, 0 < w x)
    (p : Space d × Space d) : weylMet D w p = weyl D w p := by
  rw [weylMet, dite_eq_left ⟨hw, hpos⟩, weyl_eq_weightedDistOn D hw hpos]; rfl

/-! ### Locally regular metrics -/

/-- **Definition 9.1** (`def:locreg`): a locally regular metric is an extended metric which is a length metric and satisfies (r1) and (r2) for every compact `V`. The sequences in (r2)
are in `V`, and so are their limits. The library has only metrics which are lsc on `ℝ^d × ℝ^d` (`LSCMetric`); (r2) is weaker. -/
structure IsLocallyRegular (D : ExtMetric (Space d)) : Prop where
  isLength : D.IsLength
  /-- (r1) `inf {D(x,y) : x ∈ V, y ∈ ℝ^d, |x - y|_∞ ≥ ϱ} > 0` -/
  escape_pos : ∀ V : Set (Space d), IsCompact V → ∀ ϱ : ℝ, 0 < ϱ → 0 < ⨅ x ∈ V, ⨅ y ∈ (obox x ϱ)ᶜ, D (x, y)
  /-- (r2) lower semicontinuity on `V × V` below a positive level `r_V` -/
  lsc_below : ∀ V : Set (Space d), IsCompact V → ∃ r : ℝ≥0∞, 0 < r ∧
    ∀ (x y : ℕ → Space d) (x₀ y₀ : Space d), (∀ n, x n ∈ V) → (∀ n, y n ∈ V) → x₀ ∈ V → y₀ ∈ V →
      Tendsto x atTop (𝓝 x₀) → Tendsto y atTop (𝓝 y₀) → liminf (fun n => D (x n, y n)) atTop < r →
        D (x₀, y₀) ≤ liminf (fun n => D (x n, y n)) atTop

/-- (r1) says that the identity from `(ℝ^d, D)` to `ℝ^d` is continuous (first sentence of the proof of Lemma 9.2). -/
theorem IsLocallyRegular.continuous_val {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) : Continuous D.val := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨ϱ, hϱ, hsub⟩ : ∃ ϱ : ℝ, 0 < ϱ ∧ obox (D.val x) ϱ ⊆ Metric.ball (D.val x) ε := by
    have hc : Continuous fun y : Space d => (WithLp.ofLp y : Fin d → ℝ) := PiLp.continuous_ofLp 2 _
    have hc' : Continuous fun y : Fin d → ℝ => (WithLp.toLp 2 y : Space d) := PiLp.continuous_toLp 2 _
    obtain ⟨ϱ, hϱ, h⟩ := Metric.continuousAt_iff.1 (hc'.continuousAt (x := WithLp.ofLp (D.val x))) ε hε
    refine ⟨ϱ, hϱ, fun y hy => h ?_⟩
    exact (dist_pi_lt_iff hϱ).2 fun i => hy i
  have h := hD.escape_pos {D.val x} isCompact_singleton ϱ hϱ
  refine (EMetric.tendsto_nhds.1 tendsto_id _ h).mono fun y hy => hsub ?_
  by_contra hy'
  refine absurd hy (not_lt.2 ?_)
  rw [edist_comm]
  exact (iInf₂_le (D.val x) (mem_singleton _)).trans (iInf₂_le (D.val y) hy')

theorem IsLocallyRegular.weylMet_apply {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) {w : Space d → ℝ}
    (hw : Continuous w) (hpos : ∀ x, 0 < w x) (p : Space d × Space d) : weylMet D w p = weyl D w p :=
  NonposCharge.weylMet_apply (hw.comp hD.continuous_val) hpos p

/-! ### Polycubes -/

/-- The closed cube `2^{-s}(v + [0,1]^d)`, `v ∈ ℤ^d`. It is dyadic if `s` is an integer. -/
def gridCube (s : ℝ) (v : Zd d) : Set (Space d) :=
  {x | ∀ i, (2 : ℝ) ^ (-s) * v i ≤ x i ∧ x i ≤ (2 : ℝ) ^ (-s) * (v i + 1)}

theorem isClosed_gridCube (s : ℝ) (v : Zd d) : IsClosed (gridCube s v) := by
  simp only [gridCube, ofPred_forall]
  exact isClosed_iInter fun i => (isClosed_le continuous_const (EuclideanSpace.proj i).continuous).inter
    (isClosed_le (EuclideanSpace.proj i).continuous continuous_const)

theorem convex_gridCube (s : ℝ) (v : Zd d) : Convex ℝ (gridCube s v) := by
  intro x hx y hy a b ha hb hab i
  have h1 := hx i; have h2 := hy i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  obtain rfl : b = 1 - a := by linarith
  constructor <;> nlinarith

/-- The finite union of the closed dyadic cubes `2^{-k}(v + [0,1]^d)`, `(k,v) ∈ T`. -/
def cubeUnion (T : Finset (ℤ × Zd d)) : Set (Space d) := ⋃ q ∈ T, gridCube (q.1 : ℝ) q.2

theorem isClosed_cubeUnion (T : Finset (ℤ × Zd d)) : IsClosed (cubeUnion T) :=
  T.finite_toSet.isClosed_biUnion fun _ _ => isClosed_gridCube _ _

/-- **Definition 9.1** (`def:locreg`): a polycube is a finite union of closed dyadic cubes whose interior is connected (so it is not empty). -/
def Polycube (d : ℕ) := {F : Closeds (Space d) // (∃ T : Finset (ℤ × Zd d), (F : Set (Space d)) = cubeUnion T) ∧
  IsConnected (interior (F : Set (Space d)))}

/-- The polycube as a set. -/
instance : CoeOut (Polycube d) (Set (Space d)) := ⟨fun F => F.1⟩

/-- `F ⋐ F'`: `F ⊂ int F'`. -/
def Polycube.Inside (F F' : Polycube d) : Prop := (F : Set (Space d)) ⊆ interior (F' : Set (Space d))

/-- "There are countably many polycubes." -/
instance : Countable (Polycube d) := by
  choose T hT using fun F : Polycube d => F.2.1
  refine Function.Injective.countable (f := T) fun F F' h => Subtype.ext (SetLike.coe_injective ?_)
  rw [hT F, hT F', h]

/-! ### The spaces of internal metrics -/

/-- The Borel sets of `LSC(F)`, Definition 1.7. -/
instance (F : Closeds (Space d)) : MeasurableSpace (LSCOn F) := borel _

instance (F : Closeds (Space d)) : BorelSpace (LSCOn F) := ⟨rfl⟩

/-- `∏_F LSC(F)`, the product over all polycubes, a compact metrizable space with its Borel sets (Convention 9.4). -/
abbrev FamLSC (d : ℕ) := ∀ F : Polycube d, LSCOn F.1

/-- The largest lsc function below `φ`, as an element of `LSC(F)`. If `φ` is lsc, this is `φ` (`epiOn_apply`). -/
def epiOn (F : Closeds (Space d)) (φ : F × F → ℝ≥0∞) : LSCOn F :=
  ⟨fun p => ⨆ g : {g : F × F → ℝ≥0∞ // LowerSemicontinuous g ∧ g ≤ φ}, g.1 p, lowerSemicontinuous_iSup fun g => g.2.1⟩

theorem epiOn_le (F : Closeds (Space d)) (φ : F × F → ℝ≥0∞) (p : F × F) : epiOn F φ p ≤ φ p := iSup_le fun g => g.2.2 p

theorem epiOn_apply {F : Closeds (Space d)} {φ : F × F → ℝ≥0∞} (h : LowerSemicontinuous φ) (p : F × F) : epiOn F φ p = φ p :=
  le_antisymm (epiOn_le F φ p)
    (le_iSup (fun g : {g : F × F → ℝ≥0∞ // LowerSemicontinuous g ∧ g ≤ φ} => g.1 p) ⟨φ, h, le_rfl⟩)

/-- The family `(D(·,·;F))_F ∈ ∏_F LSC(F)` of the internal metrics of `D` on polycubes. For locally regular `D` the functions `D(·,·;F)` are lsc, so nothing is changed by
`epiOn` (`IsLocallyRegular.fam_apply` in `Checks/S09.lean`). -/
def _root_.PositiveQMetric.ExtMetric.fam (D : ExtMetric (Space d)) : FamLSC d := fun F => epiOn F.1 (D.internal F.1)

/-- **Convention 9.4** (`conv:meas`): a random locally regular metric is identified with the random element `(D(·,·;F))_F` of `∏_F LSC(F)`. On the set of locally regular metrics the
measurable sets are the preimages of the Borel sets of this space, and this set is itself measurable. (The second part is needed: `D` and `min(D,1)` have the same family, so without it the only measurable
set which contains all metrics that are not locally regular is too large, and `∀ᵐ p ∂μ, IsLocallyRegular p.2.1` fails for every law `μ ≠ 0` of triples.) -/
instance : MeasurableSpace (ExtMetric (Space d)) :=
  MeasurableSpace.comap (fun D => (D.fam, IsLocallyRegular D)) inferInstance

theorem measurable_fam : Measurable (ExtMetric.fam : ExtMetric (Space d) → FamLSC d) :=
  measurable_fst.comp (comap_measurable fun D : ExtMetric (Space d) => (D.fam, IsLocallyRegular D))

theorem measurableSet_isLocallyRegular : MeasurableSet {D : ExtMetric (Space d) | IsLocallyRegular D} :=
  measurableSet_setOf.2 (measurable_snd.comp (comap_measurable fun D : ExtMetric (Space d) => (D.fam, IsLocallyRegular D)))

theorem measurable_extMetric_iff {Ω : Type*} [MeasurableSpace Ω] {D : Ω → ExtMetric (Space d)} :
    Measurable D ↔ (Measurable fun ω => (D ω).fam) ∧ MeasurableSet {ω | IsLocallyRegular (D ω)} := by
  rw [measurable_comap_iff, measurableSet_setOf]
  exact ⟨fun h => ⟨measurable_fst.comp h, measurable_snd.comp h⟩, fun h => h.1.prodMk h.2⟩

/-- For metrics which are locally regular for every outcome the measurability is that of the family. -/
theorem measurable_extMetric_of_regular {Ω : Type*} [MeasurableSpace Ω] {D : Ω → ExtMetric (Space d)} (hD : ∀ ω, IsLocallyRegular (D ω))
    (h : Measurable fun ω => (D ω).fam) : Measurable D :=
  measurable_extMetric_iff.2 ⟨h, by simp only [hD, ofPred_true, MeasurableSet.univ]⟩

end NonposCharge
