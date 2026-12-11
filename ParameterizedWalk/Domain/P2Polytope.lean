import BouRabeeGwynne.PolytopeGaussGreen
import BouRabeeGwynne.NormalizedSupportPlanes

/-!
# The divergence theorem on closed convex polytopes (Paper Lemma 9.8, packet PW2-P2)

A closed polytope is BRG's `ConvexPolytope` (compact convex with nonempty interior, given by finitely many
halfspaces `⟪a, x⟫ ≤ b`). Its **facet planes** (`polytopeFacetPlanes`) are the constraints with `a ≠ 0`, normalized to
unit normals `(a/|a|, b/|a|)` and deduplicated; the **face** of a plane `u` is `P ∩ {⟪u.1, x⟫ = u.2}` (BRG
`supportFace`), and `u.1` is the outward unit normal there.

* `integral_coordinate_fderiv_eq_sum_facetPlanes` (coordinate Gauss–Green): for `f ∈ C¹` near `P`,
  `∫_P ∂_i f dx = ∑_u (u.1)_i ∫_{F_u} f dH^{d-1}`.
  Proof: BRG's fiber calculus (`integral_coordinate_fderiv_eq_endpoint_integral`) and partition of the projected
  base by the deduplicated planes (`integral_projectedBase_eq_sum_upper/lower`); each projected piece is turned
  back into a face integral by the perpendicular projection formula; the planes normalized along the axis are
  matched with the unit planes.
-/

open MeasureTheory Set
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-- The unit normalization `(a/|a|, b/|a|)` of a constraint `⟪a, x⟫ ≤ b`. -/
noncomputable def polytopeUnitPlane (p : Euc d × ℝ) : Euc d × ℝ := (‖p.1‖⁻¹ • p.1, p.2 / ‖p.1‖)

/-- The facet planes of a convex polytope: its nontrivial constraints, unit-normalized and deduplicated. -/
noncomputable def polytopeFacetPlanes (P : ConvexPolytope d) : Finset (Euc d × ℝ) := by
  classical
  exact (P.halfspaces.filter fun p => p.1 ≠ 0).image polytopeUnitPlane

section UnitPlane

theorem polytopeUnitPlane_smul {p : Euc d × ℝ} {c : ℝ} (hc : 0 < c) :
    polytopeUnitPlane (c • p.1, c * p.2) = polytopeUnitPlane p := by
  unfold polytopeUnitPlane
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  by_cases hp : ‖p.1‖ = 0
  · have : p.1 = 0 := norm_eq_zero.1 hp
    simp [this]
  · refine Prod.ext ?_ ?_
    · simp only
      rw [smul_smul, show (c * ‖p.1‖)⁻¹ * c = ‖p.1‖⁻¹ by field_simp]
    · simp only
      field_simp

theorem polytopeUnitPlane_smul_neg {p : Euc d × ℝ} {c : ℝ} (hc : c < 0) :
    polytopeUnitPlane (c • p.1, c * p.2) = (-(polytopeUnitPlane p).1, -(polytopeUnitPlane p).2) := by
  unfold polytopeUnitPlane
  rw [norm_smul, Real.norm_eq_abs, abs_of_neg hc]
  by_cases hp : ‖p.1‖ = 0
  · have : p.1 = 0 := norm_eq_zero.1 hp
    simp [this]
  · have hc0 : c ≠ 0 := hc.ne
    refine Prod.ext ?_ ?_
    · simp only
      rw [smul_smul, ← neg_smul, show (-c * ‖p.1‖)⁻¹ * c = -‖p.1‖⁻¹ by field_simp]
    · simp only
      field_simp

theorem norm_polytopeUnitPlane {p : Euc d × ℝ} (hp : p.1 ≠ 0) : ‖(polytopeUnitPlane p).1‖ = 1 := by
  simp only [polytopeUnitPlane, norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hp)

theorem polytopeUnitPlane_inner_iff {p : Euc d × ℝ} (hp : p.1 ≠ 0) (x : Euc d) :
    ⟪(polytopeUnitPlane p).1, x⟫ = (polytopeUnitPlane p).2 ↔ ⟪p.1, x⟫ = p.2 := by
  have hn : ‖p.1‖ ≠ 0 := norm_ne_zero_iff.2 hp
  simp only [polytopeUnitPlane, inner_smul_left, RCLike.conj_to_real]
  constructor
  · intro h
    field_simp at h
    linarith
  · intro h
    rw [h]
    field_simp

theorem polytopeUnitPlane_inner_le_iff {p : Euc d × ℝ} (hp : p.1 ≠ 0) (x : Euc d) :
    ⟪(polytopeUnitPlane p).1, x⟫ ≤ (polytopeUnitPlane p).2 ↔ ⟪p.1, x⟫ ≤ p.2 := by
  have hn : 0 < ‖p.1‖ := norm_pos_iff.2 hp
  simp only [polytopeUnitPlane, inner_smul_left, RCLike.conj_to_real]
  rw [inv_mul_eq_div, div_le_div_iff_of_pos_right hn]

theorem supportFace_polytopeUnitPlane (P : ConvexPolytope d) {p : Euc d × ℝ} (hp : p.1 ≠ 0) :
    P.supportFace (polytopeUnitPlane p) = P.supportFace p := by
  ext x
  simp only [ConvexPolytope.supportFace, mem_inter_iff, mem_ofPred_eq, polytopeUnitPlane_inner_iff hp]

theorem mem_polytopeFacetPlanes {P : ConvexPolytope d} {u : Euc d × ℝ} :
    u ∈ polytopeFacetPlanes P ↔ ∃ p ∈ P.halfspaces, p.1 ≠ 0 ∧ polytopeUnitPlane p = u := by
  classical
  simp only [polytopeFacetPlanes, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨p, ⟨hp, hp0⟩, rfl⟩
    exact ⟨p, hp, hp0, rfl⟩
  · rintro ⟨p, hp, hp0, rfl⟩
    exact ⟨p, ⟨hp, hp0⟩, rfl⟩

end UnitPlane

/-! ### Coordinate Gauss–Green -/

section GaussGreen

variable {n : ℕ} (P : ConvexPolytope (n + 1))

lemma integrableOn_upperEndpoint_poly (i : Fin (n + 1)) {f : Euc (n + 1) → ℝ} (hf : ContinuousOn f P.carrier) :
    IntegrableOn (fun y => f (P.upperEndpoint (coordinateAxis i) (coordinateAxis_ne_zero i) y))
      (P.projectedBase (coordinateAxis i) (coordinateAxis_ne_zero i)) (μHE[n]) := by
  have hcont : ContinuousOn (fun y => f (P.upperEndpoint (coordinateAxis i) (coordinateAxis_ne_zero i) y))
      (P.projectedBase (coordinateAxis i) (coordinateAxis_ne_zero i)) := by
    apply hf.comp (P.continuous_upperEndpoint (coordinateAxis_ne_zero i)).continuousOn
    intro y hy
    exact (P.mem_line_iff (coordinateAxis_ne_zero i) y _).mpr ⟨hy.2.1, hy.2.2, le_rfl⟩
  exact hcont.integrableOn_of_subset_isCompact (P.isCompact_projectedBase (coordinateAxis_ne_zero i))
    (P.isCompact_projectedBase (coordinateAxis_ne_zero i)).measurableSet Set.Subset.rfl
    (P.projectedBase_coordinate_measure_ne_top i)

lemma integrableOn_lowerEndpoint_poly (i : Fin (n + 1)) {f : Euc (n + 1) → ℝ} (hf : ContinuousOn f P.carrier) :
    IntegrableOn (fun y => f (P.lowerEndpoint (coordinateAxis i) (coordinateAxis_ne_zero i) y))
      (P.projectedBase (coordinateAxis i) (coordinateAxis_ne_zero i)) (μHE[n]) := by
  have hcont : ContinuousOn (fun y => f (P.lowerEndpoint (coordinateAxis i) (coordinateAxis_ne_zero i) y))
      (P.projectedBase (coordinateAxis i) (coordinateAxis_ne_zero i)) := by
    apply hf.comp (P.continuous_lowerEndpoint (coordinateAxis_ne_zero i)).continuousOn
    intro y hy
    exact (P.mem_line_iff (coordinateAxis_ne_zero i) y _).mpr ⟨hy.2.1, le_rfl, hy.2.2⟩
  exact hcont.integrableOn_of_subset_isCompact (P.isCompact_projectedBase (coordinateAxis_ne_zero i))
    (P.isCompact_projectedBase (coordinateAxis_ne_zero i)).measurableSet Set.Subset.rfl
    (P.projectedBase_coordinate_measure_ne_top i)

/-- An upper face, back from its projection: `∫_{F_p} (p_i/|p|) f dH = ∫_{UAR_p} f(upper endpoint)`. -/
lemma integral_supportFace_eq_upper (i : Fin (n + 1)) {p : Euc (n + 1) × ℝ} (hp : p ∈ P.halfspaces)
    (hn : 0 < p.1 i) (f : Euc (n + 1) → ℝ) :
    (∫ x in P.supportFace p, (p.1 i / ‖p.1‖) * f x ∂μHE[n]) =
      ∫ y in P.upperActiveRegion (coordinateAxis i) (coordinateAxis_ne_zero i) p,
        f (P.upperEndpoint (coordinateAxis i) (coordinateAxis_ne_zero i) y) ∂μHE[n] := by
  have hn' : 0 < inner ℝ p.1 (coordinateAxis i) := by rwa [inner_coordinateAxis_right]
  rw [coordinate_hyperplane_integral_perpendicular_projection i p.1 p.2 hn.ne' (fun x hx => hx.2) f,
    Real.sign_of_pos hn, one_mul, ← P.project_supportFace_eq_upperActiveRegion (coordinateAxis_ne_zero i) hp hn']
  have hK : IsCompact (hyperplaneProjection (coordinateAxis i) '' P.supportFace p) :=
    (P.isCompact_supportFace p).image (hyperplaneProjection (coordinateAxis i)).continuous
  refine setIntegral_congr_fun hK.measurableSet ?_
  rintro y ⟨z, hz, rfl⟩
  dsimp only
  rw [coordinateProjection_hyperplaneProjection, coordinatePlaneGraph_projection i p.1 p.2 hn.ne' hz.2,
    P.upperEndpoint_projection_of_mem_supportFace (coordinateAxis_ne_zero i) hp hn' hz]

/-- A lower face: `∫_{F_p} (p_i/|p|) f dH = -∫_{LAR_p} f(lower endpoint)`. -/
lemma integral_supportFace_eq_lower (i : Fin (n + 1)) {p : Euc (n + 1) × ℝ} (hp : p ∈ P.halfspaces)
    (hn : p.1 i < 0) (f : Euc (n + 1) → ℝ) :
    (∫ x in P.supportFace p, (p.1 i / ‖p.1‖) * f x ∂μHE[n]) =
      -∫ y in P.lowerActiveRegion (coordinateAxis i) (coordinateAxis_ne_zero i) p,
        f (P.lowerEndpoint (coordinateAxis i) (coordinateAxis_ne_zero i) y) ∂μHE[n] := by
  have hn' : inner ℝ p.1 (coordinateAxis i) < 0 := by rwa [inner_coordinateAxis_right]
  rw [coordinate_hyperplane_integral_perpendicular_projection i p.1 p.2 hn.ne (fun x hx => hx.2) f,
    Real.sign_of_neg hn, neg_one_mul, ← P.project_supportFace_eq_lowerActiveRegion (coordinateAxis_ne_zero i) hp hn']
  congr 1
  have hK : IsCompact (hyperplaneProjection (coordinateAxis i) '' P.supportFace p) :=
    (P.isCompact_supportFace p).image (hyperplaneProjection (coordinateAxis i)).continuous
  refine setIntegral_congr_fun hK.measurableSet ?_
  rintro y ⟨z, hz, rfl⟩
  dsimp only
  rw [coordinateProjection_hyperplaneProjection, coordinatePlaneGraph_projection i p.1 p.2 hn.ne hz.2,
    P.lowerEndpoint_projection_of_mem_supportFace (coordinateAxis_ne_zero i) hp hn' hz]

/-- The flux term of a facet plane in the coordinate direction `i`. -/
noncomputable def facetCoordinateTerm (i : Fin (n + 1)) (f : Euc (n + 1) → ℝ) (u : Euc (n + 1) × ℝ) : ℝ :=
  ∫ x in P.supportFace u, u.1 i * f x ∂μHE[n]

lemma normalizedPlane_eq_smul (e : Euc (n + 1)) (p : Euc (n + 1) × ℝ) :
    normalizedPlane e p = ((inner ℝ p.1 e)⁻¹ • p.1, (inner ℝ p.1 e)⁻¹ * p.2) := by
  simp only [normalizedPlane]
  congr 1
  rw [div_eq_inv_mul]

lemma facetCoordinateTerm_unitPlane (i : Fin (n + 1)) (f : Euc (n + 1) → ℝ) {p : Euc (n + 1) × ℝ}
    (hp0 : p.1 ≠ 0) :
    facetCoordinateTerm P i f (polytopeUnitPlane p) = ∫ x in P.supportFace p, (p.1 i / ‖p.1‖) * f x ∂μHE[n] := by
  rw [facetCoordinateTerm, supportFace_polytopeUnitPlane P hp0]
  congr 1
  funext x
  simp only [polytopeUnitPlane, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The upper half of the projected base, as a sum over the facet planes with `u_i > 0`. -/
lemma integral_projectedBase_upper_eq_sum (i : Fin (n + 1)) {f : Euc (n + 1) → ℝ}
    (hf : ContinuousOn f P.carrier) :
    (∫ y in P.projectedBase (coordinateAxis i) (coordinateAxis_ne_zero i),
        f (P.upperEndpoint (coordinateAxis i) (coordinateAxis_ne_zero i) y) ∂μHE[n]) =
      ∑ u ∈ (polytopeFacetPlanes P).filter (fun u => 0 < u.1 i), facetCoordinateTerm P i f u := by
  classical
  have he : coordinateAxis i ≠ 0 := coordinateAxis_ne_zero i
  have hsum := P.integral_projectedBase_eq_sum_upper he (integrableOn_upperEndpoint_poly P i hf)
  simp only [Nat.add_sub_cancel] at hsum
  rw [hsum]
  have hq : ∀ q ∈ P.normalizedUpperPlanes (coordinateAxis i),
      ∃ p ∈ P.halfspaces, 0 < p.1 i ∧ normalizedPlane (coordinateAxis i) p = q := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hp, hpos⟩ := Finset.mem_filter.mp hp
    exact ⟨p, hp, by rwa [inner_coordinateAxis_right] at hpos, rfl⟩
  have hterm : ∀ q ∈ P.normalizedUpperPlanes (coordinateAxis i),
      (∫ y in P.upperActiveRegion (coordinateAxis i) he q,
        f (P.upperEndpoint (coordinateAxis i) he y) ∂μHE[n]) =
        facetCoordinateTerm P i f (polytopeUnitPlane q) := by
    intro q hqm
    obtain ⟨p, hp, hpi, rfl⟩ := hq q hqm
    have hpe : 0 < inner ℝ p.1 (coordinateAxis i) := by rwa [inner_coordinateAxis_right]
    have hp0 : p.1 ≠ 0 := fun h => by simp [h] at hpi
    rw [P.upperActiveRegion_normalized he hpe.ne', ← integral_supportFace_eq_upper P i hp hpi f,
      normalizedPlane_eq_smul, polytopeUnitPlane_smul (inv_pos.2 hpe), facetCoordinateTerm_unitPlane P i f hp0]
  rw [Finset.sum_congr rfl hterm]
  have hinj : Set.InjOn polytopeUnitPlane
      (P.normalizedUpperPlanes (coordinateAxis i) : Set (Euc (n + 1) × ℝ)) := by
    intro q₁ hq₁ q₂ hq₂ heq
    have h₁ := P.mem_normalizedUpperPlanes_inner hq₁
    have h₂ := P.mem_normalizedUpperPlanes_inner hq₂
    have hn₂ : q₂.1 ≠ 0 := fun h => by simp [h] at h₂
    have hc := congrArg (fun u : Euc (n + 1) × ℝ => inner ℝ u.1 (coordinateAxis i)) heq
    simp only [polytopeUnitPlane, inner_smul_left, RCLike.conj_to_real, h₁, h₂, mul_one] at hc
    have hnorm : ‖q₁.1‖ = ‖q₂.1‖ := inv_injective hc
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    simp only [polytopeUnitPlane, hnorm] at h1 h2
    have hnz : ‖q₂.1‖ ≠ 0 := norm_ne_zero_iff.2 hn₂
    refine Prod.ext ?_ ?_
    · exact smul_right_injective _ (inv_ne_zero hnz) h1
    · exact (div_left_inj' hnz).1 h2
  rw [← Finset.sum_image hinj]
  congr 1
  ext u
  simp only [Finset.mem_image, Finset.mem_filter, mem_polytopeFacetPlanes]
  constructor
  · rintro ⟨q, hqm, rfl⟩
    obtain ⟨p, hp, hpi, rfl⟩ := hq q hqm
    have hpe : 0 < inner ℝ p.1 (coordinateAxis i) := by rwa [inner_coordinateAxis_right]
    have hp0 : p.1 ≠ 0 := fun h => by simp [h] at hpi
    rw [normalizedPlane_eq_smul, polytopeUnitPlane_smul (inv_pos.2 hpe)]
    refine ⟨⟨p, hp, hp0, rfl⟩, ?_⟩
    simp only [polytopeUnitPlane, PiLp.smul_apply, smul_eq_mul]
    exact mul_pos (inv_pos.2 (norm_pos_iff.2 hp0)) hpi
  · rintro ⟨⟨p, hp, hp0, rfl⟩, hpos⟩
    have hpi : 0 < p.1 i := by
      simp only [polytopeUnitPlane, PiLp.smul_apply, smul_eq_mul] at hpos
      exact pos_of_mul_pos_right hpos (inv_nonneg.2 (norm_nonneg _))
    have hpe : 0 < inner ℝ p.1 (coordinateAxis i) := by rwa [inner_coordinateAxis_right]
    refine ⟨normalizedPlane (coordinateAxis i) p,
      Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hpe⟩, rfl⟩, ?_⟩
    rw [normalizedPlane_eq_smul, polytopeUnitPlane_smul (inv_pos.2 hpe)]

/-- The lower half of the projected base, as a sum over the facet planes with `u_i < 0`. -/
lemma integral_projectedBase_lower_eq_sum (i : Fin (n + 1)) {f : Euc (n + 1) → ℝ}
    (hf : ContinuousOn f P.carrier) :
    -(∫ y in P.projectedBase (coordinateAxis i) (coordinateAxis_ne_zero i),
        f (P.lowerEndpoint (coordinateAxis i) (coordinateAxis_ne_zero i) y) ∂μHE[n]) =
      ∑ u ∈ (polytopeFacetPlanes P).filter (fun u => u.1 i < 0), facetCoordinateTerm P i f u := by
  classical
  have he : coordinateAxis i ≠ 0 := coordinateAxis_ne_zero i
  have hsum := P.integral_projectedBase_eq_sum_lower he (integrableOn_lowerEndpoint_poly P i hf)
  simp only [Nat.add_sub_cancel] at hsum
  rw [hsum, ← Finset.sum_neg_distrib]
  set ν : Euc (n + 1) × ℝ → Euc (n + 1) × ℝ := fun u => (-u.1, -u.2) with hν
  have hq : ∀ q ∈ P.normalizedLowerPlanes (coordinateAxis i),
      ∃ p ∈ P.halfspaces, p.1 i < 0 ∧ normalizedPlane (coordinateAxis i) p = q := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hp, hneg⟩ := Finset.mem_filter.mp hp
    exact ⟨p, hp, by rwa [inner_coordinateAxis_right] at hneg, rfl⟩
  have hunit : ∀ {p : Euc (n + 1) × ℝ}, p.1 i < 0 →
      ν (polytopeUnitPlane (normalizedPlane (coordinateAxis i) p)) = polytopeUnitPlane p := by
    intro p hpi
    have hpe : inner ℝ p.1 (coordinateAxis i) < 0 := by rwa [inner_coordinateAxis_right]
    rw [normalizedPlane_eq_smul, polytopeUnitPlane_smul_neg (inv_lt_zero.2 hpe)]
    simp [hν]
  have hterm : ∀ q ∈ P.normalizedLowerPlanes (coordinateAxis i),
      -(∫ y in P.lowerActiveRegion (coordinateAxis i) he q,
        f (P.lowerEndpoint (coordinateAxis i) he y) ∂μHE[n]) =
        facetCoordinateTerm P i f (ν (polytopeUnitPlane q)) := by
    intro q hqm
    obtain ⟨p, hp, hpi, rfl⟩ := hq q hqm
    have hpe : inner ℝ p.1 (coordinateAxis i) < 0 := by rwa [inner_coordinateAxis_right]
    have hp0 : p.1 ≠ 0 := fun h => by simp [h] at hpi
    rw [P.lowerActiveRegion_normalized he hpe.ne, hunit hpi, facetCoordinateTerm_unitPlane P i f hp0,
      integral_supportFace_eq_lower P i hp hpi f]
  rw [Finset.sum_congr rfl hterm]
  have hinj : Set.InjOn (fun q => ν (polytopeUnitPlane q))
      (P.normalizedLowerPlanes (coordinateAxis i) : Set (Euc (n + 1) × ℝ)) := by
    intro q₁ hq₁ q₂ hq₂ heq'
    have heq : polytopeUnitPlane q₁ = polytopeUnitPlane q₂ := by
      have := congrArg ν heq'
      simpa [hν] using this
    have h₁ := P.mem_normalizedLowerPlanes_inner hq₁
    have h₂ := P.mem_normalizedLowerPlanes_inner hq₂
    have hn₂ : q₂.1 ≠ 0 := fun h => by simp [h] at h₂
    have hc := congrArg (fun u : Euc (n + 1) × ℝ => inner ℝ u.1 (coordinateAxis i)) heq
    simp only [polytopeUnitPlane, inner_smul_left, RCLike.conj_to_real, h₁, h₂, mul_one] at hc
    have hnorm : ‖q₁.1‖ = ‖q₂.1‖ := inv_injective hc
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    simp only [polytopeUnitPlane, hnorm] at h1 h2
    have hnz : ‖q₂.1‖ ≠ 0 := norm_ne_zero_iff.2 hn₂
    refine Prod.ext ?_ ?_
    · exact smul_right_injective _ (inv_ne_zero hnz) h1
    · exact (div_left_inj' hnz).1 h2
  rw [← Finset.sum_image hinj]
  congr 1
  ext u
  simp only [Finset.mem_image, Finset.mem_filter, mem_polytopeFacetPlanes]
  constructor
  · rintro ⟨q, hqm, rfl⟩
    obtain ⟨p, hp, hpi, rfl⟩ := hq q hqm
    have hp0 : p.1 ≠ 0 := fun h => by simp [h] at hpi
    rw [hunit hpi]
    refine ⟨⟨p, hp, hp0, rfl⟩, ?_⟩
    simp only [polytopeUnitPlane, PiLp.smul_apply, smul_eq_mul]
    exact mul_neg_of_pos_of_neg (inv_pos.2 (norm_pos_iff.2 hp0)) hpi
  · rintro ⟨⟨p, hp, hp0, rfl⟩, hneg⟩
    have hpi : p.1 i < 0 := by
      simp only [polytopeUnitPlane, PiLp.smul_apply, smul_eq_mul] at hneg
      exact neg_of_mul_neg_right hneg (inv_nonneg.2 (norm_nonneg _))
    have hpe : inner ℝ p.1 (coordinateAxis i) < 0 := by rwa [inner_coordinateAxis_right]
    exact ⟨normalizedPlane (coordinateAxis i) p,
      Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hpe⟩, rfl⟩, hunit hpi⟩

/-- **Coordinate Gauss–Green on a convex polytope**: for `f ∈ C¹` on an open set containing `P`,
`∫_P ∂_i f dx = ∑_{u facet plane} (u.1)_i ∫_{F_u} f dH^{d-1}`. -/
theorem integral_fderiv_eq_sum_facetPlanes (i : Fin (n + 1)) {W : Set (Euc (n + 1))} (hW : IsOpen W)
    (hPW : P.carrier ⊆ W) {f : Euc (n + 1) → ℝ} (hf : ContDiffOn ℝ 1 f W) :
    (∫ x in P.carrier, fderiv ℝ f x (coordinateAxis i)) =
      ∑ u ∈ polytopeFacetPlanes P, u.1 i * ∫ x in P.supportFace u, f x ∂μHE[n] := by
  classical
  have hfP : ContinuousOn f P.carrier := hf.continuousOn.mono hPW
  rw [P.integral_coordinate_fderiv_eq_endpoint_integral i hW hPW hf,
    integral_sub (integrableOn_upperEndpoint_poly P i hfP) (integrableOn_lowerEndpoint_poly P i hfP),
    sub_eq_add_neg, integral_projectedBase_upper_eq_sum P i hfP, integral_projectedBase_lower_eq_sum P i hfP]
  have hT : ∀ u : Euc (n + 1) × ℝ, facetCoordinateTerm P i f u = u.1 i * ∫ x in P.supportFace u, f x ∂μHE[n] :=
    fun u => integral_const_mul _ _
  simp_rw [← hT]
  rw [← Finset.sum_filter_add_sum_filter_not (polytopeFacetPlanes P) (fun u => 0 < u.1 i)]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not ((polytopeFacetPlanes P).filter fun u => ¬ 0 < u.1 i)
    (fun u => u.1 i < 0), Finset.filter_filter]
  have hzero : ∑ u ∈ ((polytopeFacetPlanes P).filter fun u => ¬ 0 < u.1 i).filter (fun u => ¬ u.1 i < 0),
      facetCoordinateTerm P i f u = 0 := by
    refine Finset.sum_eq_zero fun u hu => ?_
    simp only [Finset.mem_filter] at hu
    have h0 : u.1 i = 0 := le_antisymm (not_lt.1 hu.1.2) (not_lt.1 hu.2)
    rw [hT, h0, zero_mul]
  rw [hzero, add_zero]
  congr 1
  ext u
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨h1, h3⟩
    exact ⟨h1, not_lt.2 h3.le, h3⟩
  · rintro ⟨h1, -, h3⟩
    exact ⟨h1, h3⟩

end GaussGreen

/-! ### The boundary: faces, outward normal and surface integrals -/

section Boundary

variable (P : ConvexPolytope d)

theorem inner_le_of_mem_polytopeFacetPlanes {u : Euc d × ℝ} (hu : u ∈ polytopeFacetPlanes P) {x : Euc d}
    (hx : x ∈ P.carrier) : ⟪u.1, x⟫ ≤ u.2 := by
  obtain ⟨p, hp, hp0, rfl⟩ := mem_polytopeFacetPlanes.1 hu
  rw [polytopeUnitPlane_inner_le_iff hp0]
  have := P.halfspace_rep ▸ hx
  exact this p hp

theorem norm_of_mem_polytopeFacetPlanes {u : Euc d × ℝ} (hu : u ∈ polytopeFacetPlanes P) : ‖u.1‖ = 1 := by
  obtain ⟨p, -, hp0, rfl⟩ := mem_polytopeFacetPlanes.1 hu
  exact norm_polytopeUnitPlane hp0

/-- A face lies on the boundary. -/
theorem supportFace_subset_frontier {u : Euc d × ℝ} (hu : u ∈ polytopeFacetPlanes P) :
    P.supportFace u ⊆ frontier P.carrier := by
  intro x hx
  rw [frontier, P.compact.isClosed.closure_eq]
  refine ⟨hx.1, fun hint => ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x hint
  have hu1 := norm_of_mem_polytopeFacetPlanes P hu
  have hmem : x + (r / 2) • u.1 ∈ P.carrier := by
    refine interior_subset (hball ?_)
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu1, mul_one, Real.norm_eq_abs,
      abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  have := inner_le_of_mem_polytopeFacetPlanes P hu hmem
  rw [inner_add_right, inner_smul_right, hx.2, real_inner_self_eq_norm_sq, hu1] at this
  linarith [half_pos hr]

/-- The boundary is the union of the faces of the facet planes. -/
theorem frontier_eq_iUnion_supportFace :
    frontier P.carrier = ⋃ u ∈ polytopeFacetPlanes P, P.supportFace u := by
  classical
  refine Subset.antisymm (fun x hx => ?_) (iUnion₂_subset fun u hu => supportFace_subset_frontier P hu)
  rw [frontier, P.compact.isClosed.closure_eq] at hx
  by_contra hno
  simp only [mem_iUnion, not_exists] at hno
  set O : Set (Euc d) := ⋂ u ∈ polytopeFacetPlanes P, {y | ⟪u.1, y⟫ < u.2} with hO
  have hOo : IsOpen O := isOpen_biInter_finset fun u _ =>
    isOpen_lt (continuous_const.inner continuous_id) continuous_const
  have hxO : x ∈ O := by
    simp only [hO, mem_iInter, mem_ofPred_eq]
    intro u hu
    exact lt_of_le_of_ne (inner_le_of_mem_polytopeFacetPlanes P hu hx.1) fun h => hno u hu ⟨hx.1, h⟩
  have hOP : O ⊆ P.carrier := by
    intro y hy
    rw [P.halfspace_rep]
    intro p hp
    by_cases hp0 : p.1 = 0
    · have := P.halfspace_rep ▸ hx.1
      have h := this p hp
      rw [hp0, inner_zero_left] at h ⊢
      exact h
    · have hu : polytopeUnitPlane p ∈ polytopeFacetPlanes P := mem_polytopeFacetPlanes.2 ⟨p, hp, hp0, rfl⟩
      simp only [hO, mem_iInter, mem_ofPred_eq] at hy
      exact ((polytopeUnitPlane_inner_le_iff hp0 y).1 (hy _ hu).le)
  exact hx.2 (interior_maximal hOP hOo hxO)

/-- A hyperplane has empty interior. -/
theorem interior_hyperplane_eq_empty {a : Euc d} (ha : a ≠ 0) (c : ℝ) :
    interior {x : Euc d | ⟪a, x⟫ = c} = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
  have hna : 0 < ‖a‖ := norm_pos_iff.2 ha
  set t : ℝ := r / (2 * ‖a‖) with ht
  have htpos : 0 < t := by positivity
  have h1 : x + t • a ∈ {x : Euc d | ⟪a, x⟫ = c} := by
    refine interior_subset (hball ?_)
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos htpos, ht,
      div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have h0 : x ∈ {x : Euc d | ⟪a, x⟫ = c} := interior_subset hx
  simp only [mem_ofPred_eq, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at h1 h0
  have : t * ‖a‖ ^ 2 = 0 := by linarith
  have : 0 < t * ‖a‖ ^ 2 := by positivity
  linarith

/-- **Distinct faces meet in an `H^{d-1}`-null set.** -/
theorem measure_supportFace_inter_eq_zero (hd : 1 ≤ d) {u v : Euc d × ℝ} (hu : u ∈ polytopeFacetPlanes P)
    (hv : v ∈ polytopeFacetPlanes P) (huv : u ≠ v) :
    μHE[d - 1] (P.supportFace u ∩ P.supportFace v) = 0 := by
  set s := P.supportFace u ∩ P.supportFace v with hs
  have hsc : IsCompact s := (P.isCompact_supportFace u).inter_right (P.isCompact_supportFace v).isClosed
  have hconv : Convex ℝ s := (P.convex_supportFace u).inter (P.convex_supportFace v)
  by_cases hne : s.Nonempty
  swap
  · simp only [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
  have hu1 := norm_of_mem_polytopeFacetPlanes P hu
  have hv1 := norm_of_mem_polytopeFacetPlanes P hv
  have hu0 : u.1 ≠ 0 := fun h => by simp [h] at hu1
  let f : Euc d →ₗ[ℝ] ℝ := (innerSL ℝ u.1).toLinearMap
  have hf : f ≠ 0 := by
    intro hzero
    have hh := congrArg (fun g : Euc d →ₗ[ℝ] ℝ => g u.1) hzero
    change ⟪u.1, u.1⟫ = 0 at hh
    exact hu0 (inner_self_eq_zero.mp hh)
  have hconst : ∀ (w : Euc d × ℝ), ∀ x ∈ s, ∀ y ∈ s, w = u ∨ w = v → ⟪w.1, x - y⟫ = 0 := by
    intro w x hx y hy hw
    rcases hw with rfl | rfl
    · rw [inner_sub_right, hx.1.2, hy.1.2, sub_self]
    · rw [inner_sub_right, hx.2.2, hy.2.2, sub_self]
  have hle : (affineSpan ℝ s).direction ≤ LinearMap.ker f := by
    rw [direction_affineSpan, vectorSpan_def]
    apply Submodule.span_le.mpr
    rintro z ⟨x, hx, y, hy, rfl⟩
    exact hconst u x hx y hy (Or.inl rfl)
  have hlev : (affineSpan ℝ s).direction ≤ LinearMap.ker (innerSL ℝ v.1).toLinearMap := by
    rw [direction_affineSpan, vectorSpan_def]
    apply Submodule.span_le.mpr
    rintro z ⟨x, hx, y, hy, rfl⟩
    exact hconst v x hx y hy (Or.inr rfl)
  have hker := Module.Dual.finrank_ker_add_one_of_ne_zero hf
  have hamb : Module.finrank ℝ (Euc d) = d := finrank_euclideanSpace_fin
  have hdimle : Module.finrank ℝ (affineSpan ℝ s).direction ≤ d - 1 := by
    have hm := Submodule.finrank_mono hle
    omega
  have hdimne : Module.finrank ℝ (affineSpan ℝ s).direction ≠ d - 1 := by
    intro hdim
    have hdir : (affineSpan ℝ s).direction = LinearMap.ker f := by
      apply Submodule.eq_of_le_of_finrank_eq hle
      omega
    -- every vector orthogonal to `u.1` is orthogonal to `v.1`
    set c : ℝ := ⟪v.1, u.1⟫ with hc
    have hw : v.1 - c • u.1 ∈ LinearMap.ker f := by
      change ⟪u.1, v.1 - c • u.1⟫ = 0
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu1, real_inner_comm]
      ring
    have hw' := hlev (hdir ▸ hw)
    change ⟪v.1, v.1 - c • u.1⟫ = 0 at hw'
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hv1] at hw'
    have hc2 : c * c = 1 := by nlinarith
    have hpar : v.1 = c • u.1 := by
      have hnorm : ‖v.1 - c • u.1‖ ^ 2 = 0 := by
        rw [@norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hu1, hv1, inner_smul_right, ← hc]
        nlinarith [hc2]
      exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hnorm))
    obtain ⟨x, hx⟩ := hne
    have hxu := hx.1.2
    have hxv := hx.2.2
    rcases mul_self_eq_one_iff.1 hc2 with hc1 | hc1
    · -- equal normals: equal offsets, so `u = v`
      rw [hc1, one_smul] at hpar
      refine huv (Prod.ext hpar.symm ?_)
      rw [← hxu, ← hxv, hpar]
    · -- opposite normals: `P` would lie in a hyperplane
      rw [hc1, neg_one_smul] at hpar
      have hv2 : v.2 = -u.2 := by rw [← hxv, hpar, inner_neg_left, hxu]
      have hsub : P.carrier ⊆ {y : Euc d | ⟪u.1, y⟫ = u.2} := by
        intro y hy
        have h1 := inner_le_of_mem_polytopeFacetPlanes P hu hy
        have h2 := inner_le_of_mem_polytopeFacetPlanes P hv hy
        rw [hpar, inner_neg_left] at h2
        simp only [mem_ofPred_eq]
        linarith
      obtain ⟨z, hz⟩ := P.interior_nonempty
      have := interior_mono hsub hz
      rw [interior_hyperplane_eq_empty hu0] at this
      exact this
  exact euclideanHausdorffMeasure_eq_zero_of_affineSpan_rank_lt hsc hconv hne (lt_of_le_of_ne hdimle hdimne)

/-- Faces have finite surface measure. -/
theorem measure_supportFace_lt_top (hd : 1 ≤ d) {u : Euc d × ℝ} (hu : u ∈ polytopeFacetPlanes P) :
    μHE[d - 1] (P.supportFace u) < ⊤ := by
  set s := P.supportFace u with hs
  have hsc : IsCompact s := P.isCompact_supportFace u
  have hconv : Convex ℝ s := P.convex_supportFace u
  by_cases hne : s.Nonempty
  swap
  · simp [Set.not_nonempty_iff_eq_empty.mp hne]
  have hu1 := norm_of_mem_polytopeFacetPlanes P hu
  have hu0 : u.1 ≠ 0 := fun h => by simp [h] at hu1
  let f : Euc d →ₗ[ℝ] ℝ := (innerSL ℝ u.1).toLinearMap
  have hf : f ≠ 0 := by
    intro hzero
    have hh := congrArg (fun g : Euc d →ₗ[ℝ] ℝ => g u.1) hzero
    change ⟪u.1, u.1⟫ = 0 at hh
    exact hu0 (inner_self_eq_zero.mp hh)
  have hle : (affineSpan ℝ s).direction ≤ LinearMap.ker f := by
    rw [direction_affineSpan, vectorSpan_def]
    apply Submodule.span_le.mpr
    rintro z ⟨x, hx, y, hy, rfl⟩
    change ⟪u.1, x - y⟫ = 0
    rw [inner_sub_right, hx.2, hy.2, sub_self]
  have hker := Module.Dual.finrank_ker_add_one_of_ne_zero hf
  have hamb : Module.finrank ℝ (Euc d) = d := finrank_euclideanSpace_fin
  have hdimle : Module.finrank ℝ (affineSpan ℝ s).direction ≤ d - 1 := by
    have hm := Submodule.finrank_mono hle
    omega
  rcases hdimle.lt_or_eq with hlt | heq
  · rw [euclideanHausdorffMeasure_eq_zero_of_affineSpan_rank_lt hsc hconv hne hlt]
    exact ENNReal.zero_lt_top
  · have := (euclideanHausdorffMeasure_affineSpan_pos_lt_top hsc hconv hne).2
    rwa [heq] at this

/-- The **outward unit normal** of `P` at a boundary point: the unit normal of a facet plane through the point (it
is unique off the `H^{d-1}`-null set where two faces meet, `polytopeOutwardNormal_ae_eq`). -/
noncomputable def polytopeOutwardNormal (P : ConvexPolytope d) (x : Euc d) : Euc d := by
  classical
  exact if h : ∃ u ∈ polytopeFacetPlanes P, x ∈ P.supportFace u then (Classical.choose h).1 else 0

/-- On each face, the outward normal is the face's unit normal `H^{d-1}`-almost everywhere. -/
theorem polytopeOutwardNormal_ae_eq (hd : 1 ≤ d) {u : Euc d × ℝ} (hu : u ∈ polytopeFacetPlanes P) :
    ∀ᵐ x ∂(μHE[d - 1]).restrict (P.supportFace u), polytopeOutwardNormal P x = u.1 := by
  classical
  set N : Set (Euc d) := ⋃ v ∈ (polytopeFacetPlanes P).erase u, P.supportFace u ∩ P.supportFace v with hN
  have hN0 : μHE[d - 1] N = 0 := by
    refine (measure_biUnion_null_iff (Finset.countable_toSet _)).2 fun v hv => ?_
    have hv' := Finset.mem_erase.1 hv
    exact measure_supportFace_inter_eq_zero P hd hu hv'.2 (Ne.symm hv'.1)
  have hae : ∀ᵐ x ∂(μHE[d - 1]).restrict (P.supportFace u), x ∉ N :=
    measure_eq_zero_iff_ae_notMem.1 (le_antisymm ((Measure.restrict_apply_le _ _).trans hN0.le) bot_le)
  have hmem : ∀ᵐ x ∂(μHE[d - 1]).restrict (P.supportFace u), x ∈ P.supportFace u :=
    ae_restrict_mem (P.isCompact_supportFace u).measurableSet
  filter_upwards [hae, hmem] with x hxN hxu
  have h : ∃ v ∈ polytopeFacetPlanes P, x ∈ P.supportFace v := ⟨u, hu, hxu⟩
  simp only [polytopeOutwardNormal, h, ↓reduceDIte]
  obtain ⟨hv, hxv⟩ := Classical.choose_spec h
  by_contra hne
  apply hxN
  exact mem_iUnion₂.2 ⟨Classical.choose h, Finset.mem_erase.2 ⟨fun heq => hne (by rw [heq]), hv⟩, hxu, hxv⟩

/-- **The surface integral over `∂P` with the outward normal is the sum over the faces**:
`∫_{∂P} ⟪Φ, n⟫ dH^{d-1} = ∑_u ∫_{F_u} ⟪Φ, u.1⟫ dH^{d-1}` for `Φ` continuous on `P`. -/
theorem integral_frontier_eq_sum_supportFace (hd : 1 ≤ d) {Φ : Euc d → Euc d} (hΦ : ContinuousOn Φ P.carrier) :
    ∫ x in frontier P.carrier, ⟪Φ x, polytopeOutwardNormal P x⟫ ∂μHE[d - 1] =
      ∑ u ∈ polytopeFacetPlanes P, ∫ x in P.supportFace u, ⟪Φ x, u.1⟫ ∂μHE[d - 1] := by
  classical
  set F := polytopeFacetPlanes P with hF
  have hrep : frontier P.carrier = ⋃ u : F, P.supportFace u := by
    rw [frontier_eq_iUnion_supportFace P]
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨u, hu, hx⟩
      exact ⟨⟨u, hu⟩, hx⟩
    · rintro ⟨u, hx⟩
      exact ⟨u.val, u.property, hx⟩
  have hdisj : Pairwise (fun u v : F => AEDisjoint (μHE[d - 1]) (P.supportFace u) (P.supportFace v)) := by
    intro u v huv
    exact measure_supportFace_inter_eq_zero P hd u.property v.property (fun h => huv (Subtype.ext h))
  have hmeas : (μHE[d - 1]).restrict (frontier P.carrier) = ∑ u ∈ F, (μHE[d - 1]).restrict (P.supportFace u) := by
    rw [hrep, Measure.restrict_iUnion_ae hdisj]
    · exact Measure.sum_coe_finset F (fun u => (μHE[d - 1]).restrict (P.supportFace u))
    · intro u
      exact (P.isCompact_supportFace u).isClosed.measurableSet.nullMeasurableSet
  have hint : ∀ u ∈ F, Integrable (fun x => ⟪Φ x, polytopeOutwardNormal P x⟫)
      ((μHE[d - 1]).restrict (P.supportFace u)) := by
    intro u hu
    have hfin : IsFiniteMeasure ((μHE[d - 1]).restrict (P.supportFace u)) :=
      isFiniteMeasure_restrict.2 (measure_supportFace_lt_top P hd hu).ne
    have hc : IntegrableOn (fun x => ⟪Φ x, u.1⟫) (P.supportFace u) (μHE[d - 1]) :=
      ((hΦ.mono fun x hx => hx.1).inner continuousOn_const).integrableOn_of_subset_isCompact
        (P.isCompact_supportFace u) (P.isCompact_supportFace u).measurableSet Set.Subset.rfl
        (measure_supportFace_lt_top P hd hu).ne
    refine hc.congr ?_
    filter_upwards [polytopeOutwardNormal_ae_eq P hd hu] with x hx
    rw [hx]
  rw [hmeas, integral_finsetSum_measure hint]
  refine Finset.sum_congr rfl fun u hu => integral_congr_ae ?_
  filter_upwards [polytopeOutwardNormal_ae_eq P hd hu] with x hx
  rw [hx]

end Boundary

end ParameterizedWalk
