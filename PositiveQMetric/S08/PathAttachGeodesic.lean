import PositiveQMetric.S18.PathField
import PositiveQMetric.S18.CappedToBuffered

/-!
# T08-PA: the two-sided contact class the record actually uses

`S08/PathAttachThick.lean` refutes the path-contact attachment `S18CollarPathMenuInput` from thick
contacts: a path contact is only the *starting point* of a short crossing, and starting points
can be thick. The record's crossings are better than that. In `capped_to_menu_nearmax_path`
(`S18/PathTransfer.lean`) the accessed points `P u'`, `P v'` lie **inside** the parent of a capped
witness, a `K_{0,R}`-geodesic from `{ρ = R/2}` to `{ρ = 3R}` of length `≤ A_H s`
(`CappedWitness`). This is the class of the paper's "eligible contacts" (text 3469–3478) and of
Lemma 13.30's "points of the full parent, a fixed Euclidean distance from its endpoints", where
the occupation estimate (Lemma 13.13: first-to-last visit spans of small balls away from the
endpoints of a geodesic) bounds `D(x, ∂B(x, r)) ≤ A r^β`, which excludes thick points.

* `S08GeodesicContact D R L x`: `x` lies on a Euclidean-continuous `K_{0,R}`-geodesic of length
  `≤ L` running from `{ρ = R/2}` to `{ρ = 3R}`;
* `s08pa_pathContact₁_of_geodesicContact`, `s08pa_pathContact₂_of_geodesicContact`: such points
  of `{ρ = R}` (resp. `{ρ = 2R}`) are path contacts at the same cost;
* `s08pa_geodesicContact_of_parent`: every point of the parent of a capped witness (unit speed,
  length `b - a ≤ A_H s`) is a geodesic contact of cost `A_H s` — in particular the two collar
  crossings that the record accesses;
* `s08pa_meshAttach_mono`: `S18MeshCoreAttachmentInput` is antitone in the contact class;
* `S08CollarGeodesicMenuInput`: `S18CollarPathMenuInput` with geodesic contacts in place of path
  contacts, and `s08pa_collarGeodesicMenuInput_of_path`: it is implied by the old input (it is
  weaker), so restating the record at this class loses nothing.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory LQGMetric.MetricGeometry
open scoped ENNReal

namespace PositiveQMetric

open Assembly Interfaces

/-- **Geodesic contact**: `x` lies on a `K_{0,R}`-constrained geodesic `P` on `[a, b]`, continuous
in the Euclidean topology, of `D`-length `≤ L`, from the sphere `{ρ = R/2}` to `{ρ = 3R}`. -/
def S08GeodesicContact {d : ℕ} (D : ExtMetric (Space d)) (R L : ℝ) (x : Space d) : Prop :=
  ∃ (a b : ℝ) (P : ℝ → cappedConstraint (0 : Space d) R), a ≤ b ∧
    ConstrainedGeodesic D (cappedConstraint (0 : Space d) R) P a b ∧
    ContinuousOn (fun t => (P t : Space d)) (Icc a b) ∧
    D.len (fun t => (P t : Space d)) a b ≤ ENNReal.ofReal L ∧
    cubicalRadius ((P a : Space d) - 0) = R / 2 ∧ cubicalRadius ((P b : Space d) - 0) = 3 * R ∧
    ∃ t ∈ Icc a b, (P t : Space d) = x

/-- The cubical radius along a Euclidean-continuous curve is continuous. -/
theorem s08pa_radius_continuousOn {d : ℕ} {S : Set (Space d)} {P : ℝ → S} {a b : ℝ}
    (hc : ContinuousOn (fun t => (P t : Space d)) (Icc a b)) :
    ContinuousOn (fun t => cubicalRadius ((P t : Space d) - 0)) (Icc a b) :=
  (i11_cubicalRadius_continuous.comp (continuous_id.sub continuous_const)).comp_continuousOn hc

/-- A sub-arc of a curve has at most the length of the whole curve. -/
theorem s08pa_len_sub_le {d : ℕ} (D : ExtMetric (Space d)) (P : ℝ → Space d) {a b t t' : ℝ}
    (hat : a ≤ t) (ht'b : t' ≤ b) : D.len P t t' ≤ D.len P a b :=
  curveLength_mono (D.pt ∘ P) hat ht'b

/-- **Geodesic contacts of the inner collar are path contacts** (same cost). -/
theorem s08pa_pathContact₁_of_geodesicContact {d : ℕ} (D : ExtMetric (Space d)) {R L : ℝ}
    {x : Space d} (hxR : cubicalRadius (x - 0) = R) (h : S08GeodesicContact D R L x) :
    S18PathContact₁ D R L x := by
  obtain ⟨a, b, P, hab, hgeo, hcont, hlen, hPa, hPb, t, ht, rfl⟩ := h
  have hR0 : 0 ≤ R := by
    have : 0 ≤ cubicalRadius ((P a : Space d) - 0) := norm_nonneg _
    linarith
  obtain ⟨t', ht', ht'R⟩ : 2 * R ∈ (fun s => cubicalRadius ((P s : Space d) - 0)) '' Icc t b :=
    intermediate_value_Icc ht.2 ((s08pa_radius_continuousOn hcont).mono (Icc_subset_Icc ht.1 le_rfl))
      ⟨by rw [hxR]; linarith, by rw [hPb]; linarith⟩
  have hcurve : D.IsCurve (fun s => (P s : Space d)) t t' :=
    ⟨ht'.1, hgeo.1.2.mono (Icc_subset_Icc ht.1 ht'.2)⟩
  refine ⟨P t', ht'R, (P t).2, (P t').2, ?_⟩
  exact (D.internal_le_len _ hcurve fun s _ => (P s).2).trans
    ((s08pa_len_sub_le D _ ht.1 ht'.2).trans hlen)

/-- **Geodesic contacts of the outer collar are path contacts** (same cost). -/
theorem s08pa_pathContact₂_of_geodesicContact {d : ℕ} (D : ExtMetric (Space d)) {R L : ℝ}
    {x : Space d} (hxR : cubicalRadius (x - 0) = 2 * R) (h : S08GeodesicContact D R L x) :
    S18PathContact₂ D R L x := by
  obtain ⟨a, b, P, hab, hgeo, hcont, hlen, hPa, hPb, t, ht, rfl⟩ := h
  have hR0 : 0 ≤ R := by
    have : 0 ≤ cubicalRadius ((P a : Space d) - 0) := norm_nonneg _
    linarith
  obtain ⟨t', ht', ht'R⟩ : R ∈ (fun s => cubicalRadius ((P s : Space d) - 0)) '' Icc a t :=
    intermediate_value_Icc ht.1 ((s08pa_radius_continuousOn hcont).mono (Icc_subset_Icc le_rfl ht.2))
      ⟨by rw [hPa]; linarith, by rw [hxR]; linarith⟩
  have hcurve : D.IsCurve (fun s => (P s : Space d)) t' t :=
    ⟨ht'.2, hgeo.1.2.mono (Icc_subset_Icc ht'.1 ht.2)⟩
  refine ⟨P t', ht'R, (P t').2, (P t).2, ?_⟩
  exact (D.internal_le_len _ hcurve fun s _ => (P s).2).trans
    ((s08pa_len_sub_le D _ ht'.1 ht.2).trans hlen)

/-- **Every point of a capped witness's parent is a geodesic contact** of cost `A_H s`: the
parent is a unit-speed `K_{0,R}`-geodesic from `{ρ = R/2}` to `{ρ = 3R}` with `b - a ≤ A_H s`
(the data of `CappedWitness D E 0 R u s AH`). The two collar crossings `P u'`, `P v'` accessed in
`capped_to_menu_nearmax_path` are such points. -/
theorem s08pa_geodesicContact_of_parent {d : ℕ} (D : ExtMetric (Space d)) {R s AH a b : ℝ}
    {P : ℝ → cappedConstraint (0 : Space d) R} (hab : a ≤ b)
    (hgeo : ConstrainedGeodesic D (cappedConstraint (0 : Space d) R) P a b)
    (hunit : HasUnitSpeedOn (D.pt ∘ fun t => (P t : Space d)) (Icc a b))
    (hcont : ContinuousOn (fun t => (P t : Space d)) (Icc a b)) (hlen : b - a ≤ AH * s)
    (hPa : cubicalRadius ((P a : Space d) - 0) = R / 2)
    (hPb : cubicalRadius ((P b : Space d) - 0) = 3 * R) {t : ℝ} (ht : t ∈ Icc a b) :
    S08GeodesicContact D R (AH * s) (P t : Space d) := by
  have hL : D.len (fun t => (P t : Space d)) a b = ENNReal.ofReal (b - a) :=
    curveLength_of_hasUnitSpeedOn_Icc hunit ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  exact ⟨a, b, P, hab, hgeo, hcont, hL.trans_le (ENNReal.ofReal_le_ofReal hlen), hPa, hPb,
    t, ht, rfl⟩

/-- `S18MeshCoreAttachmentInput` is antitone in the contact class. -/
theorem s08pa_meshAttach_mono {d : ℕ} {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {A : ι → Ω → ExtMetric (Space d)} {U : ι → Set (Space d)}
    {s : ι → Ω → ℝ} {Contact Contact' : ι → Ω → Space d → Prop} {nrm : ι → Space d → Space d}
    {pt : ι → (Fin d → ℚ) → Space d} (hsub : ∀ i ω x, Contact' i ω x → Contact i ω x)
    (h : S18MeshCoreAttachmentInput P A U s Contact nrm pt) :
    S18MeshCoreAttachmentInput P A U s Contact' nrm pt := by
  intro ζ hζ
  obtain ⟨c, a, C₁, C₂, K₁, C, c', Occ, Vloc, Att, hc, ha, hC₁, hC₂, hK₁, hC, hc', hOcc, hcard,
    hatt, htail⟩ := h ζ hζ
  exact ⟨c, a, C₁, C₂, K₁, C, c', Occ, Vloc, Att, hc, ha, hC₁, hC₂, hK₁, hC, hc', hOcc, hcard,
    fun i δ z m ω hO hA x hx => hatt i δ z m ω hO hA x (hsub i ω x hx), htail⟩

/-- **The attachment input at geodesic contacts**: `S18CollarPathMenuInput` with the two-sided
class `S08GeodesicContact` in place of the path contacts, at both collars and every cost. -/
def S08CollarGeodesicMenuInput (p : Parameters) (D : Rule p) (c : ℝ → ℝ)
    (pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d) (U₁ U₂ : ℝ → Set (Space p.d)) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ (nrm₁ nrm₂ : ℝ → Space p.d → Space p.d) (B : ℝ), 0 ≤ B ∧
    (∀ R ω x, (cubicalRadius (x - 0) = R ∧
      S08GeodesicContact (i11Metric D ω) R (A * i11RawUnit p c R 0 ω) x) →
      cubicalRadius (nrm₁ R x) ≤ B) ∧
    (∀ R ω x, (cubicalRadius (x - 0) = 2 * R ∧
      S08GeodesicContact (i11Metric D ω) R (A * i11RawUnit p c R 0 ω) x) →
      cubicalRadius (nrm₂ R x) ≤ B) ∧
    S18MeshCoreAttachmentInput (i11Law p) (fun _ ω => i11Metric D ω) U₁
      (fun R ω => i11RawUnit p c R 0 ω)
      (fun R ω x => cubicalRadius (x - 0) = R ∧
        S08GeodesicContact (i11Metric D ω) R (A * i11RawUnit p c R 0 ω) x) nrm₁ pt₁ ∧
    S18MeshCoreAttachmentInput (i11Law p) (fun _ ω => i11Metric D ω) U₂
      (fun R ω => i11RawUnit p c R 0 ω)
      (fun R ω x => cubicalRadius (x - 0) = 2 * R ∧
        S08GeodesicContact (i11Metric D ω) R (A * i11RawUnit p c R 0 ω) x) nrm₂ pt₂

/-- The geodesic-contact input is weaker than the path-contact input. -/
theorem s08pa_collarGeodesicMenuInput_of_path {p : Parameters} {D : Rule p} {c : ℝ → ℝ}
    {pt₁ pt₂ : ℝ → (Fin p.d → ℚ) → Space p.d} {U₁ U₂ : ℝ → Set (Space p.d)}
    (h : S18CollarPathMenuInput p D c pt₁ pt₂ U₁ U₂) :
    S08CollarGeodesicMenuInput p D c pt₁ pt₂ U₁ U₂ := by
  intro A hA
  obtain ⟨nrm₁, nrm₂, B, hB0, hB₁, hB₂, hin₁, hin₂⟩ := h A hA
  refine ⟨nrm₁, nrm₂, B, hB0, fun R ω x hx => hB₁ R ω x ⟨hx.1,
      s08pa_pathContact₁_of_geodesicContact _ hx.1 hx.2⟩,
    fun R ω x hx => hB₂ R ω x ⟨hx.1, s08pa_pathContact₂_of_geodesicContact _ hx.1 hx.2⟩,
    s08pa_meshAttach_mono (fun R ω x hx => ⟨hx.1,
      s08pa_pathContact₁_of_geodesicContact _ hx.1 hx.2⟩) hin₁,
    s08pa_meshAttach_mono (fun R ω x hx => ⟨hx.1,
      s08pa_pathContact₂_of_geodesicContact _ hx.1 hx.2⟩) hin₂⟩

end PositiveQMetric

#print axioms PositiveQMetric.s08pa_radius_continuousOn
#print axioms PositiveQMetric.s08pa_len_sub_le
#print axioms PositiveQMetric.s08pa_pathContact₁_of_geodesicContact
#print axioms PositiveQMetric.s08pa_pathContact₂_of_geodesicContact
#print axioms PositiveQMetric.s08pa_geodesicContact_of_parent
#print axioms PositiveQMetric.s08pa_meshAttach_mono
#print axioms PositiveQMetric.s08pa_collarGeodesicMenuInput_of_path
