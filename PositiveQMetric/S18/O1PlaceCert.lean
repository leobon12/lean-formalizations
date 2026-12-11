import PositiveQMetric.S18.O1PlaceTransport

/-!
# O1-Place, part 2: the image of a wall certificate under a homeomorphism scaling distances

§N4.1 of QAUDIT-9 (ruling Q72): "the affine image of a `S17.WallCertificate` and of `Valid`". For a homeomorphism
`φ` of the ambient space and a unit `k > 0`, `WallCertificate.o1place cert φ k` is the certificate whose
* regions, bodies, buffers, gates, contact locations and anchors are the images under `φ`;
* walls are the images (`CoordinateWall.o1place`: coordinate `coordinate ∘ φ⁻¹`, same levels);
* profile is `profile ∘ φ⁻¹` (so the weight bounds are unchanged);
* metric constants (span bound `A`, insertion charge `a`, budgets `ε₀`, `r_rest`, threshold `b`, cutoff `T`,
  thresholds `δ₀ < δ`, `η_cut`, `η₀`, `L_T`, wall bounds, stubs, cut lower bounds and mark upper bounds) are
  multiplied by `k`;
* ratios (`c*`, `C`, `ξ`, `c₁`, `c'`, the weight bounds `λ±`, `B±`) and indices are unchanged.

Every reserve (13.18)–(13.21) is homogeneous of degree one in the metric constants, so it survives.

`WallCertificate.valid_o1place`: if `D'(φ x, φ y) = k·A(x, y)` and `E'(φ x, φ y) = k·B(x, y)`, a certificate valid
for `(A, B)` with eligible pairs `eX` has its image valid for `(D', E')` with eligible pairs `(φ × φ)(eX)`. All ten
clauses of `Valid` transport: comparability, the three lower tests (internal distances scale,
`o1pl_internal_image`), the strict leaf charts and the cut charts (`o1pl_strictGateAccess`, `o1pl_gateAccess`,
with the closed contact tests mapped into the image tests, `o1pl_closedGate_image`), and the four route families
(mapped paths, `o1pl_pathLength_map`, `o1pl_pathWeightedLength_map`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology LQGMetric.MetricGeometry
open scoped ENNReal NNReal

namespace PositiveQMetric.S17

variable {X : Type*} [MetricSpace X]

/-! ## §1. Walls -/

/-- **The image of a coordinate wall**: coordinate `coordinate ∘ φ⁻¹`, the same levels, image region, constraint
and holes. -/
def CoordinateWall.o1place (wall : CoordinateWall X) (φ : X ≃ₜ X) : CoordinateWall X where
  coordinate := ⟨wall.coordinate ∘ φ.symm, wall.coordinate.continuous.comp φ.symm.continuous⟩
  low := wall.low
  high := wall.high
  low_lt_high := wall.low_lt_high
  region := φ '' wall.region
  constraint := φ '' wall.constraint
  holes := φ '' wall.holes
  compact_constraint := wall.compact_constraint.image φ.continuous
  slab_confinement := by
    rintro _ ⟨⟨x, hx, rfl⟩, hc⟩
    refine ⟨x, wall.slab_confinement ⟨hx, ?_⟩, rfl⟩
    simpa using hc

@[simp] theorem CoordinateWall.o1place_coordinate_apply (wall : CoordinateWall X) (φ : X ≃ₜ X) (x : X) :
    (wall.o1place φ).coordinate (φ x) = wall.coordinate x := by
  simp [CoordinateWall.o1place]

theorem CoordinateWall.o1place_coordinate_apply' (wall : CoordinateWall X) (φ : X ≃ₜ X) (x : X) :
    (wall.o1place φ).coordinate x = wall.coordinate (φ.symm x) := rfl

/-! ## §2. The image certificate -/

theorem o1pl_disjoint_image (φ : X ≃ₜ X) {S T : Set X} (h : Disjoint S T) : Disjoint (φ '' S) (φ '' T) :=
  (disjoint_image_iff φ.injective).mpr h

theorem o1pl_closure_image_sub (φ : X ≃ₜ X) {S T : Set X} (h : closure S ⊆ T) :
    closure (φ '' S) ⊆ φ '' T := by
  rw [← φ.image_closure]
  exact image_mono h

theorem o1pl_scale_lt {k a b a' b' : ℝ} (hk : 0 < k) (h : a < b) (ha : a' = k * a) (hb : b' = k * b) :
    a' < b' := by
  subst ha hb
  exact mul_lt_mul_of_pos_left h hk

theorem o1pl_scale_le {k a b a' b' : ℝ} (hk : 0 < k) (h : a ≤ b) (ha : a' = k * a) (hb : b' = k * b) :
    a' ≤ b' := by
  subst ha hb
  exact mul_le_mul_of_nonneg_left h hk.le

theorem o1pl_mem_image_iff (φ : X ≃ₜ X) (S : Set X) (x : X) : x ∈ φ '' S ↔ φ.symm x ∈ S := by
  rw [← φ.preimage_symm, mem_preimage]

/-- **The image of a wall certificate** under `φ`, with the metric constants multiplied by `k > 0`. -/
def WallCertificate.o1place (cert : WallCertificate X) (φ : X ≃ₜ X) (k : ℝ) (hk : 0 < k) :
    WallCertificate X where
  cstar := cert.cstar
  C := cert.C
  ξ := cert.ξ
  A := k * cert.A
  a := k * cert.a
  ε₀ := k * cert.ε₀
  c1 := cert.c1
  cprime := cert.cprime
  b := k * cert.b
  rRest := k * cert.rRest
  lamMinus := cert.lamMinus
  lamPlus := cert.lamPlus
  Bminus := cert.Bminus
  Bplus := cert.Bplus
  T := k * cert.T
  δ₀ := k * cert.δ₀
  δ := k * cert.δ
  ηcut := k * cert.ηcut
  η₀ := k * cert.η₀
  LT := k * cert.LT
  aWall := k * cert.aWall
  collector := φ '' cert.collector
  W := φ '' cert.W
  U := φ '' cert.U
  Ui := φ '' cert.Ui
  L := φ '' cert.L
  Lin := φ '' cert.Lin
  body := φ '' cert.body
  profile := cert.profile ∘ φ.symm
  Z := φ '' cert.Z
  buffers := fun n => φ '' cert.buffers n
  m := cert.m
  nr := cert.nr
  leafOuter := fun i => φ '' cert.leafOuter i
  leafHole := fun i => φ '' cert.leafHole i
  leafK := fun i => φ '' cert.leafK i
  leafJ := fun i => φ '' cert.leafJ i
  leafH := fun i => φ '' cert.leafH i
  stub := fun i => k * cert.stub i
  leafIndex := cert.leafIndex
  genIndex := cert.genIndex
  leafMark := cert.leafMark
  outerWall := cert.outerWall.o1place φ
  cutWall := fun R s => (cert.cutWall R s).o1place φ
  cutWallLow := fun R s => k * cert.cutWallLow R s
  cutOuter := fun R s => φ '' cert.cutOuter R s
  cutHole := fun R s => φ '' cert.cutHole R s
  cutKc := fun R s => φ '' cert.cutKc R s
  cutJ := fun R s => φ '' cert.cutJ R s
  cutH := fun R s => φ '' cert.cutH R s
  cutK := fun R => φ '' cert.cutK R
  cutLow := fun R => k * cert.cutLow R
  markUpper := fun R => k * cert.markUpper R
  upperTube := φ '' cert.upperTube
  cstar_pos := cert.cstar_pos
  A_nonneg := mul_nonneg hk.le cert.A_nonneg
  a_pos := mul_pos hk cert.a_pos
  lamMinus_pos := cert.lamMinus_pos
  lamPlus_pos := cert.lamPlus_pos
  Bminus_pos := cert.Bminus_pos
  Bplus_nonneg := cert.Bplus_nonneg
  δ₀_nonneg := mul_nonneg hk.le cert.δ₀_nonneg
  δ₀_lt_δ := mul_lt_mul_of_pos_left cert.δ₀_lt_δ hk
  ηcut_nonneg := mul_nonneg hk.le cert.ηcut_nonneg
  η₀_nonneg := mul_nonneg hk.le cert.η₀_nonneg
  LT_nonneg := mul_nonneg hk.le cert.LT_nonneg
  cprime_pos := cert.cprime_pos
  cprime_lt := cert.cprime_lt
  stub_nonneg := fun i => mul_nonneg hk.le (cert.stub_nonneg i)
  markUpper_nonneg := fun R => mul_nonneg hk.le (cert.markUpper_nonneg R)
  cutLow_pos := fun R => mul_pos hk (cert.cutLow_pos R)
  aWall_pos := mul_pos hk cert.aWall_pos
  cutWallLow_pos := fun R s => mul_pos hk (cert.cutWallLow_pos R s)
  reserve_wall := o1pl_scale_lt hk cert.reserve_wall (by ring) (by ring)
  reserve_cutWall := fun R s => o1pl_scale_lt hk (cert.reserve_cutWall R s) (by ring) (by ring)
  reserve_insertion := o1pl_scale_lt hk cert.reserve_insertion (by ring) (by ring)
  reserve_shortcut := fun R => o1pl_scale_lt hk (cert.reserve_shortcut R) (by ring) (by ring)
  reserve_threshold := fun R => o1pl_scale_lt hk (cert.reserve_threshold R) (by ring) (by ring)
  reserve_inactive := o1pl_scale_lt hk cert.reserve_inactive
    (by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring) rfl
  reserve_general := o1pl_scale_lt hk cert.reserve_general (by ring) rfl
  reserve_cutoff := o1pl_scale_le hk cert.reserve_cutoff (by ring) rfl
  weight_lower := fun x => cert.weight_lower _
  weight_upper := fun x => cert.weight_upper _
  weight_tube := by
    rintro _ ⟨x, hx, rfl⟩
    simpa using cert.weight_tube x hx
  profile_continuous := cert.profile_continuous.comp φ.symm.continuous
  profile_support := fun x hx => cert.profile_support _ fun h => hx ⟨_, h, φ.apply_symm_apply x⟩
  carrier_compact := cert.carrier_compact.image φ.continuous
  carrier_pos := fun x hx => ⟨φ.symm x, cert.carrier_pos _ hx, φ.apply_symm_apply x⟩
  carrier_sub := by
    rw [← image_iUnion, ← image_union]
    exact image_mono cert.carrier_sub
  wall_weight := by
    rintro _ ⟨x, hx, rfl⟩ hh hl hu
    have hl' : cert.outerWall.low ≤ cert.outerWall.coordinate x := by simpa [CoordinateWall.o1place] using hl
    have hu' : cert.outerWall.coordinate x ≤ cert.outerWall.high := by
      simpa [CoordinateWall.o1place] using hu
    simpa using cert.wall_weight x hx (fun h => hh ⟨x, h, rfl⟩) hl' hu'
  cutWall_weight := by
    rintro R s _ ⟨x, hx, rfl⟩ hh hl hu
    have hl' : (cert.cutWall R s).low ≤ (cert.cutWall R s).coordinate x := by
      simpa [CoordinateWall.o1place] using hl
    have hu' : (cert.cutWall R s).coordinate x ≤ (cert.cutWall R s).high := by
      simpa [CoordinateWall.o1place] using hu
    simpa using cert.cutWall_weight R s x hx (fun h => hh ⟨x, h, rfl⟩) hl' hu'
  Lin_sub_L := image_mono cert.Lin_sub_L
  L_sub_body := image_mono cert.L_sub_body
  L_sub_W := image_mono cert.L_sub_W
  outer_region := by
    intro x hx
    refine ⟨φ.symm x, cert.outer_region _ ?_, φ.apply_symm_apply x⟩
    rcases hx with hx | hx
    · exact Or.inl ((o1pl_mem_image_iff φ _ x).mp hx)
    · exact Or.inr hx
  outer_constraint_W := image_mono cert.outer_constraint_W
  outer_inner := by
    rintro _ ⟨x, hx, rfl⟩
    simpa [CoordinateWall.o1place] using cert.outer_inner x hx
  outer_exterior := fun x hx => cert.outer_exterior (φ.symm x) fun h => hx ⟨_, h, φ.apply_symm_apply x⟩
  outer_holes := by
    rw [← image_iUnion]
    exact image_mono cert.outer_holes
  leafOuter_open := fun i => φ.isOpenMap _ (cert.leafOuter_open i)
  leafHole_sub := fun i => image_mono (cert.leafHole_sub i)
  leafHole_body := fun i => image_mono (cert.leafHole_body i)
  leafOuter_W := fun i => o1pl_closure_image_sub φ (cert.leafOuter_W i)
  leafOuter_disjoint := fun i j hij => o1pl_disjoint_image φ (cert.leafOuter_disjoint hij)
  leafOuter_buffer := fun i => image_mono (cert.leafOuter_buffer i)
  leafOuter_gen := fun i => image_mono (cert.leafOuter_gen i)
  leafK_buffer := fun i => image_mono (cert.leafK_buffer i)
  leafK_gen := fun i => image_mono (cert.leafK_gen i)
  leafJ_K := fun i => image_mono (cert.leafJ_K i)
  leafH_K := fun i => image_mono (cert.leafH_K i)
  leafJ_outer := fun i => image_mono (cert.leafJ_outer i)
  leafJ_compact := fun i => (cert.leafJ_compact i).image φ.continuous
  leafK_compact := fun i => (cert.leafK_compact i).image φ.continuous
  leafH_compact := fun i => (cert.leafH_compact i).image φ.continuous
  leafMark_injective := cert.leafMark_injective
  cut_low := cert.cut_low
  cut_high := cert.cut_high
  cut_compatible := by
    rintro R _ ⟨x, hx, rfl⟩
    simpa using cert.cut_compatible R x hx
  leaf_own_side := by
    rintro i _ ⟨x, hx, rfl⟩
    simpa using cert.leaf_own_side i x hx
  leaf_other_side := by
    rintro i R _ hR ⟨x, hx, rfl⟩
    simpa using cert.leaf_other_side i R x hR hx
  cut_region := fun R s => image_mono (cert.cut_region R s)
  body_W := image_mono cert.body_W
  body_U := image_mono cert.body_U
  cutOuter_open := fun R s => φ.isOpenMap _ (cert.cutOuter_open R s)
  cutHole_sub := fun R s => image_mono (cert.cutHole_sub R s)
  cutOuter_W := fun R s => o1pl_closure_image_sub φ (cert.cutOuter_W R s)
  cut_holes := fun R s => image_mono (cert.cut_holes R s)
  leaf_cut_disjoint := fun i R s => o1pl_disjoint_image φ (cert.leaf_cut_disjoint i R s)
  body_cutK := fun R => image_mono (cert.body_cutK R)
  cutJ_K := fun R s => image_mono (cert.cutJ_K R s)
  cutH_K := fun R s => image_mono (cert.cutH_K R s)
  cutKc_U := fun R s => image_mono (cert.cutKc_U R s)

/-- The weight of the image certificate is the transported weight. -/
theorem WallCertificate.o1place_weight_apply (cert : WallCertificate X) (φ : X ≃ₜ X) (k : ℝ) (hk : 0 < k)
    (x : X) : (cert.o1place φ k hk).weight (φ x) = cert.weight x := by
  simp [WallCertificate.weight, WallCertificate.o1place]

theorem WallCertificate.o1place_weight (cert : WallCertificate X) (φ : X ≃ₜ X) (k : ℝ) (hk : 0 < k) :
    (cert.o1place φ k hk).weight = cert.weight ∘ φ.symm := by
  funext x
  simp [WallCertificate.weight, WallCertificate.o1place]

/-! ## §3. Validity of the image certificate -/

/-- **The image of a valid certificate is valid** for the transported metrics: if `D'(φ x, φ y) = k·A(x, y)` and
`E'(φ x, φ y) = k·B(x, y)`, validity for `(A, B)` with eligible pairs `eX` gives validity of
`cert.o1place φ k` for `(D', E')` with eligible pairs `(φ × φ)(eX)`. -/
theorem WallCertificate.valid_o1place (cert : WallCertificate X) (φ : X ≃ₜ X) {k : ℝ} (hk : 0 < k)
    {A B D' E' : LSCMetric X}
    (hA : ∀ x y, D'.toExtMetric (φ x, φ y) = ENNReal.ofReal k * A.toExtMetric (x, y))
    (hB : ∀ x y, E'.toExtMetric (φ x, φ y) = ENNReal.ofReal k * B.toExtMetric (x, y))
    {eX : Set (X × X)} (hv : cert.Valid A B eX) :
    (cert.o1place φ k hk).Valid D' E' (Prod.map φ φ '' eX) := by
  have hA' : ∀ x y, D'.toExtMetric (φ.toEquiv x, φ.toEquiv y) =
      ENNReal.ofReal k * A.toExtMetric (x, y) := hA
  have hB' : ∀ x y, E'.toExtMetric (φ.toEquiv x, φ.toEquiv y) =
      ENNReal.ofReal k * B.toExtMetric (x, y) := hB
  -- lower tests on image sets
  have hlow : ∀ (S : Set X) (a : ℝ) (x y : φ '' S),
      (∀ x₁ y₁ : S, (x : X) = φ x₁ → (y : X) = φ y₁ →
        ENNReal.ofReal a ≤ A.toExtMetric.internal S (x₁, y₁)) →
      ENNReal.ofReal (k * a) ≤ D'.toExtMetric.internal (φ '' S) (x, y) := by
    intro S a x y h
    obtain ⟨x₁, hx₁, hxe⟩ := x.2
    obtain ⟨y₁, hy₁, hye⟩ := y.2
    have e1 := o1pl_internal_image (φ := φ.toEquiv) hk hA' S ⟨x₁, hx₁⟩ ⟨y₁, hy₁⟩ x y hxe.symm hye.symm
    calc ENNReal.ofReal (k * a) ≤ ENNReal.ofReal k * A.toExtMetric.internal S (⟨x₁, hx₁⟩, ⟨y₁, hy₁⟩) :=
          o1pl_ofReal_le_mul hk (h ⟨x₁, hx₁⟩ ⟨y₁, hy₁⟩ hxe.symm hye.symm)
      _ = D'.toExtMetric.internal (φ '' S) (x, y) := e1.symm
  have hΓleaf : ∀ i, φ '' cert.leafΓ B.toExtMetric i ⊆
      (cert.o1place φ k hk).leafΓ E'.toExtMetric i := fun i =>
    o1pl_closedGate_image hk hB _ _ _ _
  have hΓcut : ∀ R s, φ '' cert.cutΓ B.toExtMetric R s ⊆
      (cert.o1place φ k hk).cutΓ E'.toExtMetric R s := fun R s =>
    o1pl_closedGate_image hk hB _ _ _ _
  refine ⟨o1pl_comparable (φ := φ.toEquiv) hA' hB' hv.comparable, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- outer wall
    intro x y hx hy
    refine hlow _ _ x y fun x₁ y₁ hxe hye => hv.outerLower x₁ y₁ ?_ ?_
    · have h : cert.outerWall.coordinate (φ.symm x) = cert.outerWall.low := hx
      rwa [hxe, φ.symm_apply_apply] at h
    · have h : cert.outerWall.coordinate (φ.symm y) = cert.outerWall.high := hy
      rwa [hye, φ.symm_apply_apply] at h
  · -- cut walls
    intro R s x y hx hy
    refine hlow _ _ x y fun x₁ y₁ hxe hye => hv.cutWallLower R s x₁ y₁ ?_ ?_
    · have h : (cert.cutWall R s).coordinate (φ.symm x) = (cert.cutWall R s).low := hx
      rwa [hxe, φ.symm_apply_apply] at h
    · have h : (cert.cutWall R s).coordinate (φ.symm y) = (cert.cutWall R s).high := hy
      rwa [hye, φ.symm_apply_apply] at h
  · -- cut neighbourhoods
    intro R x y hx hy hxJ hyJ
    refine hlow (cert.cutK R) (cert.cutLow R) ⟨x, hx⟩ ⟨y, hy⟩ fun x₁ y₁ hxe hye => ?_
    have hxe' : x = φ x₁ := hxe
    have hye' : y = φ y₁ := hye
    refine hv.cutLower R x₁ y₁ x₁.2 y₁.2 ?_ ?_
    · have h : x ∈ φ '' cert.cutJ R false := hxJ
      rwa [hxe', o1pl_mem_image_iff, φ.symm_apply_apply] at h
    · have h : y ∈ φ '' cert.cutJ R true := hyJ
      rwa [hye', o1pl_mem_image_iff, φ.symm_apply_apply] at h
  · -- strict leaf charts
    intro i
    exact o1pl_strictGateAccess hk hB (hΓleaf i) (hv.leafChart i)
  · -- cut charts
    intro R s
    exact o1pl_gateAccess hk hB (hΓcut R s) (hv.cutChart R s)
  · -- stub routes
    rintro i _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    obtain ⟨γ, hγ, hlen⟩ := hv.stubRoute i p q hp hq
    exact ⟨o1plPath hB' γ, o1plPath_mem_image hB' γ hγ,
      (o1pl_pathLength_map hB' γ).trans_le (o1pl_ofReal_mul_le hk hlen)⟩
  · -- network routes
    rintro i j _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    obtain ⟨γ, hγ, hlen⟩ := hv.networkRoute i j p q hp hq
    exact ⟨o1plPath hB' γ, o1plPath_mem_image hB' γ hγ,
      (o1pl_pathLength_map hB' γ).trans_le (o1pl_ofReal_mul_le hk hlen)⟩
  · -- cut middle routes
    rintro R _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    obtain ⟨γ, hγ, hlen⟩ := hv.cutMiddleRoute R p q hp hq
    refine ⟨o1plPath hB' γ, fun t => ?_, ?_⟩
    · rw [o1plPath_apply]
      exact ⟨mem_image_of_mem φ (hγ t).1, mem_image_of_mem φ (hγ t).2⟩
    · have h2 := (o1pl_pathLength_map hB' γ).trans_le (o1pl_ofReal_mul_le hk hlen)
      convert h2 using 2
      show k * cert.markUpper R + 2 * (k * cert.ηcut) = k * (cert.markUpper R + 2 * cert.ηcut)
      ring
  · -- insertion routes
    rintro x' y' ⟨⟨x, y⟩, hxy, heq⟩
    simp only [Prod.map, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    obtain ⟨p, q, left, right, tree, hlf, hrf, htree, hlc, hrc, htube, hlU, hrU, htU⟩ :=
      hv.insertionRoute x y hxy
    have hw : ∀ z, (cert.o1place φ k hk).weight (φ.toEquiv z) = cert.weight z :=
      cert.o1place_weight_apply φ k hk
    refine ⟨φ p, φ q, o1plPath hB' left, o1plPath hB' right, o1plPath hB' tree, ?_, ?_, ?_, ?_, ?_,
      fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_⟩
    · rw [o1pl_pathLength_map hB' left]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hlf
    · rw [o1pl_pathLength_map hB' right]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hrf
    · exact (o1pl_pathLength_map hB' tree).trans_le (o1pl_ofReal_mul_le hk htree)
    · exact (o1pl_pathWeightedLength_map hB' cert.weight _ hw left).trans_le
        (o1pl_ofReal_mul_le hk hlc)
    · exact (o1pl_pathWeightedLength_map hB' cert.weight _ hw right).trans_le
        (o1pl_ofReal_mul_le hk hrc)
    · rw [o1plPath_apply]; exact mem_image_of_mem φ (htube t)
    · rw [o1plPath_apply]; exact mem_image_of_mem φ (hlU t)
    · rw [o1plPath_apply]; exact mem_image_of_mem φ (hrU t)
    · rw [o1plPath_apply]; exact mem_image_of_mem φ (htU t)

end PositiveQMetric.S17

#print axioms PositiveQMetric.S17.WallCertificate.o1place
#print axioms PositiveQMetric.S17.WallCertificate.valid_o1place
