import PositiveQMetric.S18.PathField
import PositiveQMetric.S18.AssemblyAttachmentSingular

/-!
# Ruling Q28/Q32: the path-contact attachment input escapes both round-5 refutations

Round 5 refuted two forms of the collar attachment:
* **fixed vertex sets** (`s18_uniformCoreAttachment_contact_null`, `s18_collarAttachment_false`):
  with `Vloc z m` independent of `δ`, a single finite set `F = ⋃_{m' ≤ m} Vloc z m'` must contain a
  point within `δ s` of the contact for **every** `δ`, so contacts off the countable menu range are
  null. `S18CollarPathMenuInput` uses `S18MeshCoreAttachmentInput`, whose vertex sets `Vloc δ z m`
  change with `δ`; the argument has no fixed `F` and does not apply;
* **access from every nonsingular collar point** (`s18_access_forces_nonsingular`,
  `s18_collarMeshMenuInput_singular_null`): nonsingular points are dense on the sphere, and by lower
  semicontinuity `D(x, pt q) → ∞` as they approach a singular point, so no finite menu serves them.
  For path contacts this cannot happen: **every limit of path contacts is nonsingular**
  (`s18_pathContact₁_closure_nonsingular`, `s18_pathContact₂_closure_nonsingular`: the partners on
  the other collar lie in the compact `K_{0,R}`, and `D(y, w) ≤ liminf D(xₙ, wₙ) ≤ L`), so singular
  points of the collar stay at positive distance from the contact class
  (`s18_pathContact_singular_not_mem_closure`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

theorem s18_continuous_cubicalRadius0 {d : ℕ} :
    Continuous fun x : Space d => cubicalRadius (x - 0) := by
  unfold cubicalRadius
  fun_prop

/-- A limit of points of `{ρ = r}` lies on `{ρ = r}`. -/
theorem s18_cubicalRadius_of_tendsto {d : ℕ} {x : ℕ → Space d} {y : Space d} {r : ℝ}
    (hx : ∀ n, cubicalRadius (x n - 0) = r) (hxy : Tendsto x atTop (𝓝 y)) :
    cubicalRadius (y - 0) = r := by
  have h1 : Tendsto (fun n => cubicalRadius (x n - 0)) atTop (𝓝 (cubicalRadius (y - 0))) :=
    (s18_continuous_cubicalRadius0.tendsto y).comp hxy
  have h2 : (fun n => cubicalRadius (x n - 0)) = fun _ => r := funext hx
  rw [h2] at h1
  exact tendsto_nhds_unique h1 tendsto_const_nhds

/-- **Limits of inner path contacts are nonsingular**: for a lower semicontinuous metric `D`,
`R > 0` and any `L`, every point of the closure of the inner path contacts lies on `{ρ = R}` and is
nonsingular. -/
theorem s18_pathContact₁_closure_nonsingular {d : ℕ} (D : LSCMetric (Space d)) {R L : ℝ}
    (hR : 0 < R) {y : Space d}
    (hy : y ∈ closure {x | cubicalRadius (x - 0) = R ∧ S18PathContact₁ D.toExtMetric R L x}) :
    cubicalRadius (y - 0) = R ∧ D.toExtMetric.Nonsingular y := by
  obtain ⟨x, hxS, hxy⟩ := mem_closure_iff_seq_limit.mp hy
  have hyR : cubicalRadius (y - 0) = R := s18_cubicalRadius_of_tendsto (fun n => (hxS n).1) hxy
  have hpc : ∀ n, ∃ z : Space d, cubicalRadius (z - 0) = 2 * R ∧
      ∃ (hx : x n ∈ cappedConstraint (0 : Space d) R) (hz : z ∈ cappedConstraint (0 : Space d) R),
        D.toExtMetric.internal (cappedConstraint (0 : Space d) R) (⟨x n, hx⟩, ⟨z, hz⟩) ≤
          ENNReal.ofReal L := fun n => (hxS n).2
  choose z hzR hxK hzK hzle using hpc
  have hDle : ∀ n, D.toExtMetric (x n, z n) ≤ ENNReal.ofReal L := fun n =>
    (D.toExtMetric.le_internal _ (⟨x n, hxK n⟩, ⟨z n, hzK n⟩)).trans (hzle n)
  obtain ⟨w, -, φ, hφ, hzφ⟩ := (isCompact_cappedConstraint (0 : Space d) R).tendsto_subseq hzK
  have hwR : cubicalRadius (w - 0) = 2 * R :=
    s18_cubicalRadius_of_tendsto (x := z ∘ φ) (fun n => hzR (φ n)) hzφ
  have hpair : Tendsto (fun n => (x (φ n), z (φ n))) atTop (𝓝 (y, w)) :=
    (hxy.comp hφ.tendsto_atTop).prodMk_nhds hzφ
  have hyw : D.toExtMetric (y, w) ≤ ENNReal.ofReal L := by
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨n, hn⟩ := (hpair.eventually (D.lowerSemicontinuous (y, w) _ hlt)).exists
    exact absurd (hDle (φ n)) (not_le.mpr hn)
  refine ⟨hyR, w, ?_, lt_of_le_of_lt hyw ENNReal.ofReal_lt_top⟩
  intro hwy
  rw [hwy, hyR] at hwR
  linarith

/-- **Limits of outer path contacts are nonsingular** (the same at the collar `{ρ = 2R}`). -/
theorem s18_pathContact₂_closure_nonsingular {d : ℕ} (D : LSCMetric (Space d)) {R L : ℝ}
    (hR : 0 < R) {y : Space d}
    (hy : y ∈ closure {x | cubicalRadius (x - 0) = 2 * R ∧ S18PathContact₂ D.toExtMetric R L x}) :
    cubicalRadius (y - 0) = 2 * R ∧ D.toExtMetric.Nonsingular y := by
  obtain ⟨x, hxS, hxy⟩ := mem_closure_iff_seq_limit.mp hy
  have hyR : cubicalRadius (y - 0) = 2 * R :=
    s18_cubicalRadius_of_tendsto (fun n => (hxS n).1) hxy
  have hpc : ∀ n, ∃ z : Space d, cubicalRadius (z - 0) = R ∧
      ∃ (hz : z ∈ cappedConstraint (0 : Space d) R) (hx : x n ∈ cappedConstraint (0 : Space d) R),
        D.toExtMetric.internal (cappedConstraint (0 : Space d) R) (⟨z, hz⟩, ⟨x n, hx⟩) ≤
          ENNReal.ofReal L := fun n => (hxS n).2
  choose z hzR hzK hxK hzle using hpc
  have hDle : ∀ n, D.toExtMetric (x n, z n) ≤ ENNReal.ofReal L := fun n => by
    rw [D.toExtMetric.comm]
    exact (D.toExtMetric.le_internal _ (⟨z n, hzK n⟩, ⟨x n, hxK n⟩)).trans (hzle n)
  obtain ⟨w, -, φ, hφ, hzφ⟩ := (isCompact_cappedConstraint (0 : Space d) R).tendsto_subseq hzK
  have hwR : cubicalRadius (w - 0) = R :=
    s18_cubicalRadius_of_tendsto (x := z ∘ φ) (fun n => hzR (φ n)) hzφ
  have hpair : Tendsto (fun n => (x (φ n), z (φ n))) atTop (𝓝 (y, w)) :=
    (hxy.comp hφ.tendsto_atTop).prodMk_nhds hzφ
  have hyw : D.toExtMetric (y, w) ≤ ENNReal.ofReal L := by
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨n, hn⟩ := (hpair.eventually (D.lowerSemicontinuous (y, w) _ hlt)).exists
    exact absurd (hDle (φ n)) (not_le.mpr hn)
  refine ⟨hyR, w, ?_, lt_of_le_of_lt hyw ENNReal.ofReal_lt_top⟩
  intro hwy
  rw [hwy, hyR] at hwR
  linarith

/-- **Singular collar points are not limits of path contacts**, for every realization of every
rule, every `R > 0` and every cost `L`: the density argument of round 5
(`s18_access_forces_nonsingular`) needs contacts accumulating at a singular point and cannot be run
for the path-contact class. -/
theorem s18_pathContact_singular_not_mem_closure (p : Parameters) (D : Rule p)
    (ω : Distribution p.d) {R L : ℝ} (hR : 0 < R) {y : Space p.d}
    (hsing : ¬ (i11Metric D ω).Nonsingular y) :
    y ∉ closure {x | cubicalRadius (x - 0) = R ∧ S18PathContact₁ (i11Metric D ω) R L x} ∧
      y ∉ closure {x | cubicalRadius (x - 0) = 2 * R ∧
        S18PathContact₂ (i11Metric D ω) R L x} :=
  ⟨fun h => hsing (s18_pathContact₁_closure_nonsingular (D ω) hR h).2,
    fun h => hsing (s18_pathContact₂_closure_nonsingular (D ω) hR h).2⟩

/-- Path contacts at the inner collar are nonsingular (`R > 0`). -/
theorem s18_pathContact₁_nonsingular {d : ℕ} (D : ExtMetric (Space d)) {R L : ℝ} (hR : 0 < R)
    {x : Space d} (hxR : cubicalRadius (x - 0) = R) (h : S18PathContact₁ D R L x) :
    D.Nonsingular x := by
  obtain ⟨y, hyR, hx, hy, hle⟩ := h
  refine ⟨y, ?_, lt_of_le_of_lt ((D.le_internal _ (⟨x, hx⟩, ⟨y, hy⟩)).trans hle)
    ENNReal.ofReal_lt_top⟩
  intro hyx
  rw [hyx, hxR] at hyR
  linarith

/-- Path contacts at the outer collar are nonsingular (`R > 0`). -/
theorem s18_pathContact₂_nonsingular {d : ℕ} (D : ExtMetric (Space d)) {R L : ℝ} (hR : 0 < R)
    {x : Space d} (hxR : cubicalRadius (x - 0) = 2 * R) (h : S18PathContact₂ D R L x) :
    D.Nonsingular x := by
  obtain ⟨y, hyR, hy, hx, hle⟩ := h
  refine ⟨y, ?_, ?_⟩
  · intro hyx
    rw [hyx, hxR] at hyR
    linarith
  · show D (x, y) < ⊤
    rw [D.comm]
    exact lt_of_le_of_lt ((D.le_internal _ (⟨y, hy⟩, ⟨x, hx⟩)).trans hle) ENNReal.ofReal_lt_top

/-- **The path-contact menu output is weaker than the old one**: `S18MenuOutput` (access from every
nonsingular collar point) implies `S18MenuOutputP` for every cost `AUp`. -/
theorem s18_menuOutputP_of_menuOutput {p : Parameters} {D : Rule p} {c : ℝ → ℝ} {AUp pUp : ℝ}
    {pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d} {U₁ U₂ : ℝ → Set (Space p.d)}
    {Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)} {Cm K₀ δ₀ : ℝ}
    (h : S18MenuOutput p D c pUp pt₁ pt₂ U₁ U₂ Wm₁ Wm₂ Cm K₀ δ₀) :
    S18MenuOutputP p D c AUp pUp pt₁ pt₂ U₁ U₂ Wm₁ Wm₂ Cm K₀ δ₀ := by
  obtain ⟨hCm, hδ₀, hW₁, hW₂, ha₁, ha₂⟩ := h
  refine ⟨hCm, hδ₀, hW₁, hW₂, fun δ hδ R hR => (measureReal_mono ?_ (measure_ne_top _ _)).trans
    (ha₁ δ hδ R hR), fun δ hδ R hR => (measureReal_mono ?_ (measure_ne_top _ _)).trans
    (ha₂ δ hδ R hR)⟩
  · intro ω hω hall
    apply hω
    intro x hxR hpc
    exact hall x hxR (s18_pathContact₁_nonsingular _ hR hxR hpc)
  · intro ω hω hall
    apply hω
    intro x hxR hpc
    exact hall x hxR (s18_pathContact₂_nonsingular _ hR hxR hpc)

end PositiveQMetric

#print axioms PositiveQMetric.s18_continuous_cubicalRadius0
#print axioms PositiveQMetric.s18_cubicalRadius_of_tendsto
#print axioms PositiveQMetric.s18_pathContact₁_closure_nonsingular
#print axioms PositiveQMetric.s18_pathContact₂_closure_nonsingular
#print axioms PositiveQMetric.s18_pathContact_singular_not_mem_closure
#print axioms PositiveQMetric.s18_pathContact₁_nonsingular
#print axioms PositiveQMetric.s18_pathContact₂_nonsingular
#print axioms PositiveQMetric.s18_menuOutputP_of_menuOutput
