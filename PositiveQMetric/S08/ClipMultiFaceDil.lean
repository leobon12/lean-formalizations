import PositiveQMetric.S08.ClipMultiFaceDilO
import PositiveQMetric.S08.ClipMultiFaceDilOrth
import PositiveQMetric.S21.T131MBridgeQ

/-!
# Field 2's multi-face clips and the near-face assembly (P2c-MultiFace, ruling Q42)

**Target.** `s08_multiFace_srcDilatedCorePC p hQ hcorner : T131MSrcDilatedCoreOnPC p fun z R =>
s08NearFaceClip z R ∧ ¬ s08OneFaceClip z R`, from the cube-exterior template input
`hcorner : S08CubeExtTemplateInput p` (`S08/ClipMultiFaceDilCore.lean`: Proposition 8.2's core bound on
`s08BandK r₀ r₁ η ∩ s08Orthant S sg ∩ s08CubeExterior z' ρ'` in the shape of P1-OffFace's
`S11.s08od_regionCore_srcPinned`, constants before the cube, every cube in QAUDIT-9 §F1.2(3)'s
configurations).

Route. A near-face clip is of type (O) (outer cube near the hole) or (I) (inner cube near the hole):
* (I), `s08_innerNear_srcDilatedCorePC` (`ClipMultiFaceDilI`): one cube-exterior template
  `s08BandK 3 4 (1/2) ∩ s08CubeExterior (λ⁻¹ z) (λ⁻¹ (R/4 − δ))` contains the dilated buffered clip's
  band and every point of the clip in the test band lies in its exterior; the cube is a parameter of
  the input, so no translation in law and no grid of scales is needed. This covers the reflex edges and
  corners, and the one-face clips of type (I) as well.
* (O), `s08_outerNear_srcDilatedCorePC` (`ClipMultiFaceDilO`): the clip is a convex corner near the
  origin; the translated orthant templates `s08BandK (17m/4) (19m/4) (m/16) ∩ s08Orthant S σ` (P2a2's
  route with `{i}` replaced by the set `S` of near faces) and translation invariance in law. The orthant
  templates are the cube-exterior templates with an empty cube (`s08mf_orthTemplate_of_cubeExt`).

So the cube-exterior input alone gives the whole near-face family
(`s08_nearFace_srcDilatedCorePC_of_cubeExt`), hence field 2 (`s01_prelimitCoreMomentsQ_of_cubeExt`).

Assemblies of the brief: `s08_nearFace_srcDilatedCorePC_of_parts` (one-face part + multi-face part) and
`s01_prelimitCoreMomentsQ_of_nearFace` (R4b's `t131m_prelimitCoreMomentsQ_of_srcPartsPC` with
P1-OffFace's `s08_offFace_srcDilatedCorePC`).

Unconditional parts and the reduction of `hcorner`:
* `s08_outerNear_srcDilatedCorePC_of_Q`: the type-(O) clips (convex corners, any number of near faces)
  from `0 < Q p` alone (orthant templates from the landed `proposition_8_2_orthant_actual`,
  `S11.s08mf_orthTemplateInput_of_Q`);
* `S11.s08mf_cubeExtTemplateInput_of_margin0` (`ClipMultiFaceDilBridge`): `hcorner` follows from P2b's
  `proposition_8_2_cubeExterior_actual` with the arms' test region at margin `0`
  (`S08Prop82CubeExtMargin p.d fun _ => 0`); P2b's landed theorem is the margin-`η` instance
  (`s08mf_prop82CubeExt_eta`), which cannot give the clip bound (an arm may run along a face of the
  inner cube, inside the margin layer); hence `s08_multiFace_srcDilatedCorePC_of_margin0` and
  `s01_prelimitCoreMomentsQ_of_margin0`;
* `s01_prelimitCoreMomentsQ_of_oneFace_innerMulti`: field 2 from the one-face clips (P2a2) and the
  type-(I) multi-face clips (the reflex edges and corners of the inner cube) only.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Pointwise

namespace PositiveQMetric

open Assembly HigherDimLQGMetric S15 S11 Interfaces

/-- **The whole near-face family from the cube-exterior template input.** Type (O) by the orthant
templates (the cube-exterior input with an empty cube), type (I) by one cube-exterior template. -/
theorem s08_nearFace_srcDilatedCorePC_of_cubeExt (p : Parameters)
    (hcorner : S08CubeExtTemplateInput p) :
    T131MSrcDilatedCoreOnPC p fun z R => s08NearFaceClip z R :=
  t131m_srcDilatedCoreOnPC_mono p
    (t131m_srcDilatedCoreOnPC_or p
      (s08_outerNear_srcDilatedCorePC p (s08mf_orthTemplate_of_cubeExt p hcorner))
      (s08_innerNear_srcDilatedCorePC p hcorner))
    fun _ _ h => h

/-- **The whole near-face family from its two template inputs**: the orthant input (for the type-(O)
clips; P2a2's `S11.s08ofd_orthCore_srcPinned` has exactly this conclusion) and the cube-exterior input
(used only for the type-(I) clips, at the one template `s08BandK 3 4 (1/2)`, `S = ∅`). -/
theorem s08_nearFace_srcDilatedCorePC_of_templates (p : Parameters)
    (horth : S08OrthTemplateInput p) (hcorner : S08CubeExtTemplateInput p) :
    T131MSrcDilatedCoreOnPC p fun z R => s08NearFaceClip z R :=
  t131m_srcDilatedCoreOnPC_mono p
    (t131m_srcDilatedCoreOnPC_or p (s08_outerNear_srcDilatedCorePC p horth)
      (s08_innerNear_srcDilatedCorePC p hcorner))
    fun _ _ h => h

/-- **P2c-MultiFace, the target.** The near-face clips with two or more near faces (including the
reflex edges and corners of the inner cube), in the form field 2's bridge consumes, from the
cube-exterior template input. -/
theorem s08_multiFace_srcDilatedCorePC (p : Parameters) (hQ : 0 < Q p)
    (hcorner : S08CubeExtTemplateInput p) :
    T131MSrcDilatedCoreOnPC p fun z R => s08NearFaceClip z R ∧ ¬ s08OneFaceClip z R :=
  t131m_srcDilatedCoreOnPC_mono p (s08_nearFace_srcDilatedCorePC_of_cubeExt p hcorner)
    fun _ _ h => h.1

/-- **Assembly 1: the near-face family from its one-face and multi-face parts.** -/
theorem s08_nearFace_srcDilatedCorePC_of_parts (p : Parameters)
    (hone : T131MSrcDilatedCoreOnPC p fun z R => s08OneFaceClip z R)
    (hmulti : T131MSrcDilatedCoreOnPC p fun z R => s08NearFaceClip z R ∧ ¬ s08OneFaceClip z R) :
    T131MSrcDilatedCoreOnPC p fun z R => s08NearFaceClip z R :=
  t131m_srcDilatedCoreOnPC_mono p (t131m_srcDilatedCoreOnPC_or p hone hmulti)
    fun z R h => (em (s08OneFaceClip z R)).imp id fun h1 => ⟨h, h1⟩

/-- **Assembly 2: field 2 (cubical buffers) from the near-face part** (the off-face part is
P1-OffFace's `s08_offFace_srcDilatedCorePC`). -/
theorem s01_prelimitCoreMomentsQ_of_nearFace (p : Parameters) (hQ : 0 < Q p)
    (hnear : T131MSrcDilatedCoreOnPC p fun z R => s08NearFaceClip z R) :
    T131MPrelimitCoreMomentsQ p :=
  t131m_prelimitCoreMomentsQ_of_srcPartsPC p hQ (s08_offFace_srcDilatedCorePC p hQ) hnear

/-- **Field 2 (cubical buffers) from the cube-exterior template input alone.** -/
theorem s01_prelimitCoreMomentsQ_of_cubeExt (p : Parameters) (hQ : 0 < Q p)
    (hcorner : S08CubeExtTemplateInput p) : T131MPrelimitCoreMomentsQ p :=
  s01_prelimitCoreMomentsQ_of_nearFace p hQ (s08_nearFace_srcDilatedCorePC_of_cubeExt p hcorner)

/-! ### Unconditional parts and the margin-`0` reduction -/

/-- **The type-(O) near-face clips (convex corners of the outer cube, one or more near faces), from
`0 < Q p` alone.** -/
theorem s08_outerNear_srcDilatedCorePC_of_Q (p : Parameters) (hQ : 0 < Q p) :
    T131MSrcDilatedCoreOnPC p fun z R => s08OuterNearClip z R :=
  s08_outerNear_srcDilatedCorePC p (S11.s08mf_orthTemplateInput_of_Q p hQ)

/-- The multi-face clips of type (O), from `0 < Q p` alone. -/
theorem s08_multiFaceOuter_srcDilatedCorePC (p : Parameters) (hQ : 0 < Q p) :
    T131MSrcDilatedCoreOnPC p fun z R => s08OuterNearClip z R ∧ ¬ s08OneFaceClip z R :=
  t131m_srcDilatedCoreOnPC_mono p (s08_outerNear_srcDilatedCorePC_of_Q p hQ) fun _ _ h => h.1

/-- **The near-face family from the type-(I) clips alone** (type (O) is unconditional). -/
theorem s08_nearFace_srcDilatedCorePC_of_inner (p : Parameters) (hQ : 0 < Q p)
    (hinner : T131MSrcDilatedCoreOnPC p fun z R => s08InnerNearClip z R) :
    T131MSrcDilatedCoreOnPC p fun z R => s08NearFaceClip z R :=
  t131m_srcDilatedCoreOnPC_mono p
    (t131m_srcDilatedCoreOnPC_or p (s08_outerNear_srcDilatedCorePC_of_Q p hQ) hinner)
    fun _ _ h => h

/-- **Field 2 from the one-face clips and the type-(I) multi-face clips** (the reflex edges and corners
of the inner cube): every other clip is proved. -/
theorem s01_prelimitCoreMomentsQ_of_oneFace_innerMulti (p : Parameters) (hQ : 0 < Q p)
    (hone : T131MSrcDilatedCoreOnPC p fun z R => s08OneFaceClip z R)
    (hIm : T131MSrcDilatedCoreOnPC p fun z R => s08InnerNearClip z R ∧ ¬ s08OneFaceClip z R) :
    T131MPrelimitCoreMomentsQ p := by
  refine s01_prelimitCoreMomentsQ_of_nearFace p hQ (t131m_srcDilatedCoreOnPC_mono p
    (t131m_srcDilatedCoreOnPC_or p (s08_outerNear_srcDilatedCorePC_of_Q p hQ)
      (t131m_srcDilatedCoreOnPC_or p hone hIm)) fun z R h => ?_)
  rcases h with hO | hI
  · exact Or.inl hO
  · exact Or.inr ((em (s08OneFaceClip z R)).imp id fun h1 => ⟨hI, h1⟩)

/-- **The target from Proposition 8.2 on the cube exterior at test margin `0`.** -/
theorem s08_multiFace_srcDilatedCorePC_of_margin0 (p : Parameters) (hQ : 0 < Q p)
    (h0 : S08Prop82CubeExtMargin p.d fun _ => 0) :
    T131MSrcDilatedCoreOnPC p fun z R => s08NearFaceClip z R ∧ ¬ s08OneFaceClip z R :=
  s08_multiFace_srcDilatedCorePC p hQ (S11.s08mf_cubeExtTemplateInput_of_margin0 p hQ h0)

/-- **Field 2 (cubical buffers) from Proposition 8.2 on the cube exterior at test margin `0`.** -/
theorem s01_prelimitCoreMomentsQ_of_margin0 (p : Parameters) (hQ : 0 < Q p)
    (h0 : S08Prop82CubeExtMargin p.d fun _ => 0) : T131MPrelimitCoreMomentsQ p :=
  s01_prelimitCoreMomentsQ_of_cubeExt p hQ (S11.s08mf_cubeExtTemplateInput_of_margin0 p hQ h0)

end PositiveQMetric

#print axioms PositiveQMetric.s08_outerNear_srcDilatedCorePC_of_Q
#print axioms PositiveQMetric.s08_multiFaceOuter_srcDilatedCorePC
#print axioms PositiveQMetric.s08_nearFace_srcDilatedCorePC_of_inner
#print axioms PositiveQMetric.s01_prelimitCoreMomentsQ_of_oneFace_innerMulti
#print axioms PositiveQMetric.s08_multiFace_srcDilatedCorePC_of_margin0
#print axioms PositiveQMetric.s01_prelimitCoreMomentsQ_of_margin0
#print axioms PositiveQMetric.s08_nearFace_srcDilatedCorePC_of_cubeExt
#print axioms PositiveQMetric.s08_nearFace_srcDilatedCorePC_of_templates
#print axioms PositiveQMetric.s08_multiFace_srcDilatedCorePC
#print axioms PositiveQMetric.s08_nearFace_srcDilatedCorePC_of_parts
#print axioms PositiveQMetric.s01_prelimitCoreMomentsQ_of_nearFace
#print axioms PositiveQMetric.s01_prelimitCoreMomentsQ_of_cubeExt
