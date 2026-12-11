import PositiveQMetric.S18.AssemblySelector
import PositiveQMetric.S01.Scaling

/-!
# Output events through one selector: null-measurability and the common path

SV-18.19/.20 (Lemma 13.30; Lemma 13.26's measurable events; A.8). The output event of a
label set `Z` with profile sum `F_Z` evaluates **one** universally measurable selector
`Sel` (of constrained geodesics, `s18_exists_constrained_selector`) at the **pinned base
field** `pin(g − F_Z)`, `pin g = g − g_1(0)`:

* `s18BasePath Sel F g = Sel (pin (g − F))`;
* `s18_basePath_shift`: at the shifted field `h + F` the base path is `Sel (pin h)` —
  **the same path for every output** (the common path of SV-18.20);
* `s18_basePath_addConst`: adding a constant to the field does not change the base path
  wherever the unit-sphere average exists (pinning removes the constant);
* `s18VisitEvent`: the base path visits the positive support of every label of `Z`;
  `s18_visitEvent_nullMeasurable`: it is null-measurable for every finite law (A.8
  selector, measurable field operations, open visit condition);
* `s18_common_visits`: if the shifted fields of several outputs lie in their visit events,
  all their labels are visited by the one common path `Sel (pin h)`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal

namespace PositiveQMetric

open HigherDimLQGMetric

/-- Pinning at the unit sphere around the origin. -/
def s18Pin {d : ℕ} (g : Distribution d) : Distribution d := addConst g (-(sphereAvg g 1 0))

theorem s18_measurable_pin {d : ℕ} : Measurable (s18Pin (d := d)) :=
  measurable_id.addConst (measurable_sphereAvg_left 1 0).neg

/-- The base path of an output with profile sum `F`. -/
def s18BasePath {d : ℕ} (Sel : Distribution d → C(unitInterval, Space d)) (F : C(Space d, ℝ))
    (g : Distribution d) : C(unitInterval, Space d) :=
  Sel (s18Pin (addFun g (-F)))

/-- **The common path**: at every shifted field `h + F`, the base path is `Sel (pin h)`. -/
theorem s18_basePath_shift {d : ℕ} (Sel : Distribution d → C(unitInterval, Space d))
    (F : C(Space d, ℝ)) (h : Distribution d) :
    s18BasePath Sel F (addFun h F) = Sel (s18Pin h) := by
  unfold s18BasePath
  rw [addFun_neg]

/-- Pinning removes constants, wherever the unit-sphere average exists. -/
theorem s18_pin_addConst {d : ℕ} (hd : 1 ≤ d) (g : Distribution d) {a : ℝ}
    (ha : Tendsto (sphereAvgSeq g 1 0) atTop (𝓝 a)) (c : ℝ) :
    s18Pin (addConst g c) = s18Pin g := by
  unfold s18Pin
  rw [sphereAvg_addConst_of_tendsto hd ha c]
  unfold addConst
  rw [addFun_addFun]
  congr 1
  ext x
  simp only [ContinuousMap.add_apply, ContinuousMap.const_apply]
  ring

/-- Adding a constant to the field does not change the base path, wherever the
unit-sphere average of the base field exists. -/
theorem s18_basePath_addConst {d : ℕ} (hd : 1 ≤ d)
    (Sel : Distribution d → C(unitInterval, Space d)) (F : C(Space d, ℝ)) (g : Distribution d)
    {a : ℝ} (ha : Tendsto (sphereAvgSeq (addFun g (-F)) 1 0) atTop (𝓝 a)) (c : ℝ) :
    s18BasePath Sel F (addConst g c) = s18BasePath Sel F g := by
  unfold s18BasePath
  have hcomm : addFun (addConst g c) (-F) = addConst (addFun g (-F)) c := by
    unfold addConst
    rw [addFun_addFun, addFun_addFun, add_comm]
  rw [hcomm, s18_pin_addConst hd _ ha c]

/-- The visit event: the base path visits the positive support of every label of `Z`. -/
def s18VisitEvent {d : ℕ} {α : Type*} (Sel : Distribution d → C(unitInterval, Space d))
    (f : α → Space d → ℝ) (Z : Finset α) (F : C(Space d, ℝ)) : Set (Distribution d) :=
  {g | ∀ i ∈ Z, ∃ t : unitInterval, 0 < f i (s18BasePath Sel F g t)}

/-- **The visit event is null-measurable for every finite law.** -/
theorem s18_visitEvent_nullMeasurable {d : ℕ} {α : Type*}
    (Sel : Distribution d → C(unitInterval, Space d))
    (hSel : letI : MeasurableSpace C(unitInterval, Space d) := borel _
      ∀ μ : Measure (Distribution d), IsFiniteMeasure μ → NullMeasurable Sel μ)
    (f : α → Space d → ℝ) (hf : ∀ i, Continuous (f i)) (Z : Finset α) (F : C(Space d, ℝ))
    (μ : Measure (Distribution d)) [IsFiniteMeasure μ] :
    NullMeasurableSet (s18VisitEvent Sel f Z F) μ := by
  letI : MeasurableSpace C(unitInterval, Space d) := borel _
  haveI : BorelSpace C(unitInterval, Space d) := ⟨rfl⟩
  haveI : PolishSpace C(unitInterval, Space d) :=
    LQGMetric.polishSpace_continuousMap unitInterval (Space d)
  set φ : Distribution d → Distribution d := fun g => s18Pin (addFun g (-F)) with hφ
  have hφm : Measurable φ := s18_measurable_pin.comp (measurable_addFun_left (-F))
  have hSelφ : AEMeasurable Sel (μ.map φ) := (hSel (μ.map φ) inferInstance).aemeasurable
  have hcomp : AEMeasurable (Sel ∘ φ) μ := hSelφ.comp_measurable hφm
  -- the visit condition is open in the path space
  have hO : IsOpen {P : C(unitInterval, Space d) | ∀ i ∈ Z, ∃ t : unitInterval, 0 < f i (P t)} := by
    have : {P : C(unitInterval, Space d) | ∀ i ∈ Z, ∃ t : unitInterval, 0 < f i (P t)} =
        ⋂ i ∈ Z, ⋃ t : unitInterval, {P : C(unitInterval, Space d) | 0 < f i (P t)} := by
      ext P; simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
    rw [this]
    refine isOpen_biInter_finset fun i _ => isOpen_iUnion fun t => ?_
    exact isOpen_lt continuous_const ((hf i).comp (continuous_eval_const t))
  have hset : s18VisitEvent Sel f Z F =
      (Sel ∘ φ) ⁻¹' {P : C(unitInterval, Space d) | ∀ i ∈ Z, ∃ t : unitInterval, 0 < f i (P t)} :=
    rfl
  rw [hset]
  exact hcomp.nullMeasurable hO.measurableSet

/-- **The common visited path of the shifted family**: if the shifted fields `h + F_Z` of
several outputs lie in their visit events, every label of every such output is visited
by the one path `Sel (pin h)`. -/
theorem s18_common_visits {d : ℕ} {α : Type*} (Sel : Distribution d → C(unitInterval, Space d))
    (f : α → Space d → ℝ) (Fof : Finset α → C(Space d, ℝ)) (h : Distribution d)
    (fam : Finset (Finset α)) (hfam : ∀ Z ∈ fam, addFun h (Fof Z) ∈ s18VisitEvent Sel f Z (Fof Z)) :
    ∀ Z ∈ fam, ∀ i ∈ Z, ∃ t : unitInterval, 0 < f i (Sel (s18Pin h) t) := by
  intro Z hZ i hi
  have := hfam Z hZ i hi
  rwa [s18_basePath_shift] at this

open Assembly

/-- The distance-drop event of an output with profile sum `F` (Lemma 13.30's drop
`D_{h−f_Z}[K] ≤ D_h[K] − (a/2)k q s`, additive form): the constrained distance at the
base field `g − F` plus `θ·u(g)` is at most the constrained distance at `g`. -/
def s18DropEvent {p : Parameters} (D : Rule p) (K : Set (Space p.d)) (x y : K)
    (F : C(Space p.d, ℝ)) (u : Distribution p.d → ℝ) (θ : ℝ) : Set (Distribution p.d) :=
  {g | (D (addFun g (-F))).toExtMetric.internal K (x, y) + ENNReal.ofReal (θ * u g) ≤
    (D g).toExtMetric.internal K (x, y)}

/-- **The drop event is Borel** (A.2 for Borel rules). -/
theorem s18_measurableSet_dropEvent {p : Parameters} {D : Rule p} (hD : BorelRule D)
    {K : Set (Space p.d)} (hK : IsCompact K) (x y : K) (F : C(Space p.d, ℝ))
    {u : Distribution p.d → ℝ} (hu : Measurable u) (θ : ℝ) :
    MeasurableSet (s18DropEvent D K x y F u θ) := by
  have h1 : Measurable fun g : Distribution p.d =>
      (D (addFun g (-F))).toExtMetric.internal K (x, y) :=
    (s18_measurable_internal_rule hD hK x y).comp (measurable_addFun_left (-F))
  have h2 : Measurable fun g : Distribution p.d => ENNReal.ofReal (θ * u g) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul hu)
  exact measurableSet_le (h1.add h2) (s18_measurable_internal_rule hD hK x y)

/-- **Constant invariance of the drop event**: if the rule scales by the common factor
`λ = e^{ξc}` at the fields `g` and `g − F`, and the unit scales by `λ`, adding `c` to `g`
does not change membership. -/
theorem s18_dropEvent_addConst_iff {p : Parameters} (D : Rule p) (K : Set (Space p.d))
    (x y : K) (F : C(Space p.d, ℝ)) (u : Distribution p.d → ℝ) {θ : ℝ} (hθ : 0 ≤ θ)
    (g : Distribution p.d) (c : ℝ) {l : ℝ} (hl : 0 < l)
    (hDg : (D (addConst g c)).toExtMetric = (D g).toExtMetric.scale l hl)
    (hDb : (D (addConst (addFun g (-F)) c)).toExtMetric =
      (D (addFun g (-F))).toExtMetric.scale l hl)
    (hu : u (addConst g c) = l * u g) :
    addConst g c ∈ s18DropEvent D K x y F u θ ↔ g ∈ s18DropEvent D K x y F u θ := by
  have hcomm : addFun (addConst g c) (-F) = addConst (addFun g (-F)) c := by
    unfold addConst
    rw [addFun_addFun, addFun_addFun, add_comm]
  simp only [s18DropEvent, mem_ofPred_eq]
  rw [hcomm, hDb, hDg, ExtMetric.internal_scale, ExtMetric.internal_scale, hu]
  have hl0 : ENNReal.ofReal l ≠ 0 := (ENNReal.ofReal_pos.mpr hl).ne'
  have hlt : ENNReal.ofReal l ≠ ⊤ := ENNReal.ofReal_ne_top
  have hsplit : ENNReal.ofReal (θ * (l * u g)) = ENNReal.ofReal l * ENNReal.ofReal (θ * u g) := by
    rw [← ENNReal.ofReal_mul hl.le]; congr 1; ring
  rw [hsplit, ← mul_add]
  exact ENNReal.mul_le_mul_iff_right hl0 hlt

end PositiveQMetric

#print axioms PositiveQMetric.s18_measurable_pin
#print axioms PositiveQMetric.s18_basePath_shift
#print axioms PositiveQMetric.s18_pin_addConst
#print axioms PositiveQMetric.s18_basePath_addConst
#print axioms PositiveQMetric.s18_visitEvent_nullMeasurable
#print axioms PositiveQMetric.s18_common_visits
#print axioms PositiveQMetric.s18_measurableSet_dropEvent
#print axioms PositiveQMetric.s18_dropEvent_addConst_iff
