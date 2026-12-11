import PositiveQMetric.S11.E24SourceUnitFlat

/-!
# S11's events for the flat prelimit metric

Packet PR-SV-11 round 8. For the zero distribution the prelimit metric at every cutoff is
`a_s⁻¹ |x - y|` (`flat_dist`). If the unit template's menu meets the working set, S11's attachment
and connector events hold for it with one geometric constant `G` (`unit_flat_events`).
* Arms cross from the inner to the outer cube, so their length is at least `c (b0 - a0)`.
* Any two points of the working set's shell are joined inside it by a four-segment polygon through
  the corner `(b1, …, b1)`, of length at most `8 c R`.

This discharges the field `flat_events` of `S11UnitProp112PaperFlat`
(`S11UnitProp112PaperOsc.toPaperFlat`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal
open HigherDimLFPP (Rd ratPt)
open LQGMetric.MetricGeometry

namespace PositiveQMetric.S11

open Assembly

/-! ### The flat metric -/

theorem fieldLfpp_zero {d : ℕ} (ξ : ℝ) (x y : Rd d) :
    HigherDimLQGMetric.fieldLfpp ξ (⇑(0 : C(Rd d, ℝ))) (x, y) = ‖y - x‖ := by
  rw [HigherDimLQGMetric.fieldLfpp_eq_lfppDistOn (0 : C(Rd d, ℝ)).continuous]
  apply le_antisymm
  · have := HigherDimLFPP.lfppDistOn_le_of_segment (ζ := ξ) (φ := ⇑(0 : C(Rd d, ℝ)))
      (V := univ) (0 : C(Rd d, ℝ)).continuous (x := x) (y := y) (fun _ _ => mem_univ _)
      (B := 1) (fun u _ => by simp)
    simpa using this
  · have := HigherDimLFPP.exp_mul_le_lfppDistOn (ζ := ξ) (φ := ⇑(0 : C(Rd d, ℝ)))
      (0 : C(Rd d, ℝ)).continuous
      (HigherDimLFPP.PcwJoined.of_convex convex_univ (mem_univ x) (mem_univ y))
      (r := ‖y - x‖) (m := 0) le_rfl (fun z _ => by simp)
    simpa using this

/-- **The flat prelimit metric** is `a_s⁻¹ |x - y|`. -/
theorem flat_dist (p : Parameters) (s : Scale) (x y : Space p.d) :
    contExtMetric (prelimitMetric p s 0) (x, y) = ENNReal.ofReal ((a p s)⁻¹ * ‖x - y‖) := by
  rw [contExtMetric_apply]
  congr 1
  show (a p s)⁻¹ * (HigherDimLQGMetric.fieldLfppMetric p.ξ.1 (mollifiedField p.ρ s 0)).1 (x, y) = _
  rw [mollifiedField_zero, HigherDimLQGMetric.fieldLfppMetric_apply, fieldLfpp_zero, norm_sub_rev]

/-! ### Segments of a flat metric -/

section Flat

variable {d : ℕ} (D : ExtMetric (Space d)) {c : ℝ} (hc : 0 ≤ c)
  (hD : ∀ x y, D (x, y) = ENNReal.ofReal (c * ‖x - y‖))

include hc hD in
theorem flat_lipschitz (u v : Space d) :
    LipschitzWith (Real.toNNReal (c * ‖v - u‖)) (fun t : ℝ => D.pt (u + t • (v - u))) := by
  intro s t
  rw [ExtMetric.edist_pt, hD, edist_dist, Real.dist_eq]
  have e : u + s • (v - u) - (u + t • (v - u)) = (s - t) • (v - u) := by
    rw [sub_smul]; abel
  rw [e, norm_smul, Real.norm_eq_abs]
  show _ ≤ ENNReal.ofReal (c * ‖v - u‖) * ENNReal.ofReal |s - t|
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply le_of_eq
  congr 1
  ring

/-- The segment `[u, v]` as a path of a flat extended metric. -/
def flatSeg (u v : Space d) : Path (D.pt u) (D.pt v) where
  toFun t := D.pt (u + (t : ℝ) • (v - u))
  continuous_toFun := (flat_lipschitz D hc hD u v).continuous.comp continuous_subtype_val
  source' := by simp
  target' := by simp

theorem flatSeg_val (u v : Space d) (t : unitInterval) :
    D.val (flatSeg D hc hD u v t) = u + (t : ℝ) • (v - u) := rfl

theorem pathLength_flatSeg (u v : Space d) :
    pathLength (flatSeg D hc hD u v) ≤ ENNReal.ofReal (c * ‖v - u‖) := by
  have hlip : LipschitzOnWith (Real.toNNReal (c * ‖v - u‖)) (flatSeg D hc hD u v).extend
      (Icc 0 1) := by
    intro s hs t ht
    rw [Path.extend_apply _ hs, Path.extend_apply _ ht]
    exact flat_lipschitz D hc hD u v s t
  calc pathLength (flatSeg D hc hD u v)
      = eVariationOn ((flatSeg D hc hD u v).extend ∘ id) (Icc 0 1) := rfl
    _ ≤ Real.toNNReal (c * ‖v - u‖) * eVariationOn id (Icc (0 : ℝ) 1) :=
        hlip.comp_eVariationOn_le (mapsTo_id _)
    _ = ENNReal.ofReal (c * ‖v - u‖) := by rw [eVariationOn_id_Icc]; simp [ENNReal.ofReal]

end Flat

/-! ### The shell and its polygons -/

section Shell

variable {d : ℕ}

/-- The cubical shell `lo ≤ |x|_∞ ≤ hi` (coordinatewise form). -/
def CubeShell (lo hi : ℝ) (x : Space d) : Prop := (∀ k, |x k| ≤ hi) ∧ ∃ k, lo ≤ |x k|

theorem abs_seg_le {u v : Space d} {hi t : ℝ} (k : Fin d) (hu : |u k| ≤ hi) (hv : |v k| ≤ hi)
    (ht : t ∈ Icc (0 : ℝ) 1) : |(u + t • (v - u)) k| ≤ hi := by
  have e : (u + t • (v - u)) k = (1 - t) * u k + t * v k := by
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  rw [e]
  calc |(1 - t) * u k + t * v k| ≤ |(1 - t) * u k| + |t * v k| := abs_add_le _ _
    _ = (1 - t) * |u k| + t * |v k| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [ht.2]), abs_of_nonneg ht.1]
    _ ≤ (1 - t) * hi + t * hi := by
        gcongr
        · linarith [ht.2]
        · exact ht.1
    _ = hi := by ring

/-- A segment between two points bounded by `hi` that share a coordinate of size `≥ lo` stays in
the shell. -/
theorem seg_shell {u v : Space d} {lo hi t : ℝ} (hu : ∀ k, |u k| ≤ hi) (hv : ∀ k, |v k| ≤ hi)
    {k : Fin d} (hk : u k = v k) (hlo : lo ≤ |u k|) (ht : t ∈ Icc (0 : ℝ) 1) :
    CubeShell lo hi (u + t • (v - u)) := by
  refine ⟨fun j => abs_seg_le j (hu j) (hv j) ht, k, ?_⟩
  have : (u + t • (v - u)) k = u k := by
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hk, sub_self,
      mul_zero, add_zero]
  rw [this]
  exact hlo

/-- The point keeping coordinate `i` of `x` and putting `hi` elsewhere. -/
def keepCoord (hi : ℝ) (x : Space d) (i : Fin d) : Space d :=
  WithLp.toLp 2 (fun k => if k = i then x k else hi)

/-- The corner `(hi, …, hi)`. -/
def cubeCorner (hi : ℝ) : Space d := WithLp.toLp 2 (fun _ => hi)

theorem keepCoord_apply (hi : ℝ) (x : Space d) (i k : Fin d) :
    keepCoord hi x i k = if k = i then x k else hi := rfl

theorem cubeCorner_apply (hi : ℝ) (k : Fin d) : cubeCorner hi k = hi := rfl

end Shell

section Polygon

variable {d : ℕ} (D : ExtMetric (Space d)) {c : ℝ} (hc : 0 ≤ c)
  (hD : ∀ x y, D (x, y) = ENNReal.ofReal (c * ‖x - y‖))

theorem range_flatSeg_shell {u v : Space d} {lo hi : ℝ} (hu : ∀ k, |u k| ≤ hi)
    (hv : ∀ k, |v k| ≤ hi) {k : Fin d} (hk : u k = v k) (hlo : lo ≤ |u k|) :
    ∀ t, CubeShell lo hi (D.val (flatSeg D hc hD u v t)) := fun t =>
  seg_shell hu hv hk hlo t.2

include hc hD in
/-- **Polygons in the shell.** Two points of the shell `lo ≤ |·|_∞ ≤ hi` (`0 ≤ lo ≤ hi`, `d ≥ 2`)
are joined by a path inside it of length at most `8 c R`, where `R` bounds the Euclidean norm on
the cube `|·|_∞ ≤ hi`. -/
theorem shell_polygon (hd : 2 ≤ d) {lo hi R : ℝ} (hlohi : lo ≤ hi)
    (hR : ∀ z : Space d, (∀ k, |z k| ≤ hi) → ‖z‖ ≤ R)
    {x y : Space d} (hx : CubeShell lo hi x) (hy : CubeShell lo hi y) :
    ∃ γ : Path (D.pt x) (D.pt y), (∀ t, CubeShell lo hi (D.val (γ t))) ∧
      pathLength γ ≤ ENNReal.ofReal (8 * (c * R)) := by
  have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  obtain ⟨hxb, i, hxi⟩ := hx
  obtain ⟨hyb, i', hyi⟩ := hy
  obtain ⟨j, hj⟩ := exists_ne i
  obtain ⟨j', hj'⟩ := exists_ne i'
  have hlo0 : |hi| = hi := abs_of_nonneg ((abs_nonneg _).trans (hxb i))
  set zx := keepCoord hi x i
  set zy := keepCoord hi y i'
  set cc : Space d := cubeCorner hi
  have hzx : ∀ k, |zx k| ≤ hi := fun k => by
    rw [keepCoord_apply]; split_ifs
    · exact hxb k
    · exact hlo0.le
  have hzy : ∀ k, |zy k| ≤ hi := fun k => by
    rw [keepCoord_apply]; split_ifs
    · exact hyb k
    · exact hlo0.le
  have hcc : ∀ k, |cc k| ≤ hi := fun k => by rw [cubeCorner_apply]; exact hlo0.le
  have hR0 : ∀ z : Space d, (∀ k, |z k| ≤ hi) → ∀ w : Space d, (∀ k, |w k| ≤ hi) →
      ‖w - z‖ ≤ 2 * R := fun z hz w hw => by
    linarith [norm_sub_le w z, hR z hz, hR w hw]
  let γ₁ := flatSeg D hc hD x zx
  let γ₂ := flatSeg D hc hD zx cc
  let γ₃ := flatSeg D hc hD cc zy
  let γ₄ := flatSeg D hc hD zy y
  have s₁ := range_flatSeg_shell D hc hD (lo := lo) hxb hzx (k := i)
    (by simp [zx, keepCoord_apply]) hxi
  have s₂ := range_flatSeg_shell D hc hD (lo := lo) hzx hcc (k := j)
    (by simp [zx, cc, keepCoord_apply, cubeCorner_apply, hj]) (by
      simpa [zx, keepCoord_apply, hj, hlo0] using hlohi)
  have s₃ := range_flatSeg_shell D hc hD (lo := lo) hcc hzy (k := j')
    (by simp [zy, cc, keepCoord_apply, cubeCorner_apply, hj']) (by
      simpa [cc, cubeCorner_apply, hlo0] using hlohi)
  have s₄ := range_flatSeg_shell D hc hD (lo := lo) hzy hyb (k := i')
    (by simp [zy, keepCoord_apply]) (by simpa [zy, keepCoord_apply] using hyi)
  refine ⟨γ₁.trans (γ₂.trans (γ₃.trans γ₄)), fun t => ?_, ?_⟩
  · have hmem : (γ₁.trans (γ₂.trans (γ₃.trans γ₄))) t ∈
        range (γ₁.trans (γ₂.trans (γ₃.trans γ₄))) := mem_range_self t
    rw [Path.trans_range, Path.trans_range, Path.trans_range] at hmem
    rcases hmem with ⟨u, hu⟩ | ⟨u, hu⟩ | ⟨u, hu⟩ | ⟨u, hu⟩
    · rw [← hu]; exact s₁ u
    · rw [← hu]; exact s₂ u
    · rw [← hu]; exact s₃ u
    · rw [← hu]; exact s₄ u
  · rw [pathLength_trans, pathLength_trans, pathLength_trans]
    have hc2 : ∀ z w : Space d, (∀ k, |z k| ≤ hi) → (∀ k, |w k| ≤ hi) →
        ENNReal.ofReal (c * ‖w - z‖) ≤ ENNReal.ofReal (c * (2 * R)) := fun z w hz hw =>
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hR0 z hz w hw) hc)
    have h1 := (pathLength_flatSeg D hc hD x zx).trans (hc2 _ _ hxb hzx)
    have h2 := (pathLength_flatSeg D hc hD zx cc).trans (hc2 _ _ hzx hcc)
    have h3 := (pathLength_flatSeg D hc hD cc zy).trans (hc2 _ _ hcc hzy)
    have h4 := (pathLength_flatSeg D hc hD zy y).trans (hc2 _ _ hzy hyb)
    have hcR : 0 ≤ c * (2 * R) := by
      have := hR0 x hxb x hxb
      rw [sub_self, norm_zero] at this
      exact mul_nonneg hc (by linarith)
    calc pathLength γ₁ + (pathLength γ₂ + (pathLength γ₃ + pathLength γ₄))
        ≤ ENNReal.ofReal (c * (2 * R)) + (ENNReal.ofReal (c * (2 * R)) +
            (ENNReal.ofReal (c * (2 * R)) + ENNReal.ofReal (c * (2 * R)))) := by
          gcongr
      _ = ENNReal.ofReal (8 * (c * R)) := by
          rw [← ENNReal.ofReal_add hcR hcR, ← ENNReal.ofReal_add hcR (by positivity),
            ← ENNReal.ofReal_add hcR (by positivity)]
          congr 1
          ring

end Polygon

/-! ### The unit template in coordinates -/

section UnitCube

variable {d : ℕ}

theorem s11AnnularInner_unit (r : {r : ℚ // 0 < r}) :
    s11AnnularInner r (s11DyadicAnnulus (0 : Fin d → ℚ) 0) = ((0 : Fin d → ℚ), r) :=
  Prod.ext rfl (Subtype.ext (by
    show r.1 * ((2 : ℚ) ^ 0)⁻¹ = r.1
    simp))

theorem s11AnnularOuter_unit (r : {r : ℚ // 0 < r}) :
    s11AnnularOuter r (s11DyadicAnnulus (0 : Fin d → ℚ) 0) = ((0 : Fin d → ℚ), r) :=
  Prod.ext rfl (Subtype.ext (by
    show r.1 * ((2 : ℚ) ^ 0)⁻¹ = r.1
    simp))

theorem mem_openSet_zero (r : {r : ℚ // 0 < r}) (x : Space d) :
    x ∈ RationalCube.openSet ((0 : Fin d → ℚ), r) ↔ ∀ k, |x k| < (r.1 : ℝ) := by
  simp [RationalCube.openSet, HigherDimLFPP.DGZ.obox, ratPt]

theorem mem_closedSet_zero (r : {r : ℚ // 0 < r}) (x : Space d) :
    x ∈ RationalCube.closedSet ((0 : Fin d → ℚ), r) ↔ ∀ k, |x k| ≤ (r.1 : ℝ) := by
  simp [RationalCube.closedSet, HigherDimLFPP.DGZ.cbox, ratPt]

theorem frontier_openSet_zero {r : {r : ℚ // 0 < r}} {x : Space d}
    (hx : x ∈ frontier (RationalCube.openSet ((0 : Fin d → ℚ), r))) :
    (∀ k, |x k| ≤ (r.1 : ℝ)) ∧ ∃ k, (r.1 : ℝ) ≤ |x k| := by
  have hc := RationalCube.closure_subset_closedSet _ (frontier_subset_closure hx)
  rw [(RationalCube.isOpen _).frontier_eq] at hx
  refine ⟨(mem_closedSet_zero r x).1 hc, ?_⟩
  have hn := hx.2
  rw [mem_openSet_zero] at hn
  simp only [not_forall, not_lt] at hn
  exact hn

theorem mem_unit_band {a b : {r : ℚ // 0 < r}} {x : Space d} :
    x ∈ B_band (s11AnnularInner a (s11DyadicAnnulus (0 : Fin d → ℚ) 0))
      (s11AnnularOuter b (s11DyadicAnnulus (0 : Fin d → ℚ) 0)) ↔
      CubeShell (a.1 : ℝ) (b.1 : ℝ) x := by
  rw [s11AnnularInner_unit, s11AnnularOuter_unit, B_band, Set.mem_sdiff, mem_closedSet_zero,
    mem_openSet_zero]
  simp only [not_forall, not_lt, CubeShell]

theorem CubeShell.mono {lo hi lo' hi' : ℝ} {x : Space d} (hx : CubeShell lo hi x)
    (hlo : lo' ≤ lo) (hhi : hi ≤ hi') : CubeShell lo' hi' x :=
  ⟨fun k => (hx.1 k).trans hhi, hx.2.imp fun _ hk => hlo.trans hk⟩

end UnitCube

/-! ### The events for a flat metric -/

section FlatEvents

variable {d : ℕ} (D : ExtMetric (Space d)) {c : ℝ} (hc : 0 < c)
  (hD : ∀ x y, D (x, y) = ENNReal.ofReal (c * ‖x - y‖))

include hc hD in
/-- An arm of the unit annulus `a0 < |·|_∞ < b0` has flat length at least `c (b0 - a0)`. -/
theorem flat_arm_len {a0 b0 : {r : ℚ // 0 < r}} {P : ℝ → Space d} {a b : ℝ}
    (hP : B_IsArm D (s11AnnularInner a0 (s11DyadicAnnulus (0 : Fin d → ℚ) 0))
      (s11AnnularOuter b0 (s11DyadicAnnulus (0 : Fin d → ℚ) 0)) P a b) :
    ENNReal.ofReal (c * ((b0.1 : ℝ) - a0.1)) ≤ D.len P a b := by
  refine le_trans ?_ (D.le_len P hP.1.1)
  rw [hD]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ hc.le
  have key : ∀ u v : Space d, (∀ k, |u k| ≤ (a0.1 : ℝ)) → (∃ k, (b0.1 : ℝ) ≤ |v k|) →
      (b0.1 : ℝ) - a0.1 ≤ ‖u - v‖ := by
    rintro u v hu ⟨k, hk⟩
    have h1 : ‖(u - v) k‖ ≤ ‖u - v‖ := PiLp.norm_apply_le (u - v) k
    rw [PiLp.sub_apply, Real.norm_eq_abs, abs_sub_comm] at h1
    have h2 := abs_sub_abs_le_abs_sub (v k) (u k)
    linarith [hu k]
  rw [s11AnnularInner_unit, s11AnnularOuter_unit] at hP
  rcases hP.2.2.2 with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · exact key _ _ (frontier_openSet_zero ha).1 (frontier_openSet_zero hb).2
  · rw [norm_sub_rev]
    exact key _ _ (frontier_openSet_zero hb).1 (frontier_openSet_zero ha).2

include hc hD in
/-- **S11's events for a flat metric** on the unit template, with the geometric constant
`8 R / (b0 - a0)` (`R` bounds the Euclidean norm on the cube `|·|_∞ ≤ b1`), provided the menu
meets the working set. -/
theorem flat_events_of (hd : 2 ≤ d) {a1 a0 b0 b1 : {r : ℚ // 0 < r}}
    (h10 : (a1.1 : ℝ) ≤ a0.1) (h00 : (a0.1 : ℝ) < b0.1) (h01 : (b0.1 : ℝ) ≤ b1.1)
    {R : ℝ} (hR : ∀ z : Space d, (∀ k, |z k| ≤ (b1.1 : ℝ)) → ‖z‖ ≤ R)
    {F : Finset (Fin d → ℚ)}
    (hF : ∃ q ∈ F, ratPt q ∈ B_band (s11AnnularInner a1 (s11DyadicAnnulus (0 : Fin d → ℚ) 0))
      (s11AnnularOuter b1 (s11DyadicAnnulus (0 : Fin d → ℚ) 0))) :
    S11PrelimitAttachmentEvent D (s11AnnularInner a0 (s11DyadicAnnulus (0 : Fin d → ℚ) 0))
        (s11AnnularOuter b0 (s11DyadicAnnulus (0 : Fin d → ℚ) 0))
        (B_band (s11AnnularInner a1 (s11DyadicAnnulus (0 : Fin d → ℚ) 0))
          (s11AnnularOuter b1 (s11DyadicAnnulus (0 : Fin d → ℚ) 0))) F
        (Real.toNNReal (8 * R / ((b0.1 : ℝ) - a0.1))) ∧
      S11PrelimitConnectorEvent D (s11AnnularInner a0 (s11DyadicAnnulus (0 : Fin d → ℚ) 0))
        (s11AnnularOuter b0 (s11DyadicAnnulus (0 : Fin d → ℚ) 0))
        (B_band (s11AnnularInner a1 (s11DyadicAnnulus (0 : Fin d → ℚ) 0))
          (s11AnnularOuter b1 (s11DyadicAnnulus (0 : Fin d → ℚ) 0)))
        (Real.toNNReal (8 * R / ((b0.1 : ℝ) - a0.1))) := by
  have hgap : 0 < (b0.1 : ℝ) - a0.1 := sub_pos.mpr h00
  have hR0 : 0 ≤ R := by
    have := hR 0 (fun k => by simp [b1.2.le])
    exact (norm_nonneg _).trans this
  have h11 : (a1.1 : ℝ) ≤ b1.1 := by linarith
  -- every arm is long compared with the polygons
  have hkey : ∀ {P : ℝ → Space d} {a b : ℝ},
      B_IsArm D (s11AnnularInner a0 (s11DyadicAnnulus (0 : Fin d → ℚ) 0))
        (s11AnnularOuter b0 (s11DyadicAnnulus (0 : Fin d → ℚ) 0)) P a b →
      ENNReal.ofReal (8 * (c * R)) ≤
        (Real.toNNReal (8 * R / ((b0.1 : ℝ) - a0.1)) : ℝ≥0∞) * D.len P a b := by
    intro P a b hP
    have hl := flat_arm_len D hc hD hP
    calc ENNReal.ofReal (8 * (c * R))
        = (Real.toNNReal (8 * R / ((b0.1 : ℝ) - a0.1)) : ℝ≥0∞) *
            ENNReal.ofReal (c * ((b0.1 : ℝ) - a0.1)) := by
          show _ = ENNReal.ofReal (8 * R / ((b0.1 : ℝ) - a0.1)) * _
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
      _ ≤ _ := by gcongr
  -- arm points lie in the working shell
  have hshell : ∀ {P : ℝ → Space d} {a b : ℝ},
      B_IsArm D (s11AnnularInner a0 (s11DyadicAnnulus (0 : Fin d → ℚ) 0))
        (s11AnnularOuter b0 (s11DyadicAnnulus (0 : Fin d → ℚ) 0)) P a b →
      CubeShell (a1.1 : ℝ) (b1.1 : ℝ) (P a) := by
    intro P a b hP
    exact (mem_unit_band.1 (hP.2.2.1 ⟨le_rfl, hP.1.1⟩)).mono h10 h01
  constructor
  · intro P a b hP ε _
    obtain ⟨q, hqF, hqK⟩ := hF
    obtain ⟨γ, hγK, hγL⟩ :=
      shell_polygon D hc.le hD hd h11 hR (hshell hP) (mem_unit_band.1 hqK)
    refine ⟨a, ⟨le_rfl, hP.1.1⟩, q, hqF, γ, fun u => mem_unit_band.2 (hγK u), ?_⟩
    exact hγL.trans ((hkey hP).trans le_self_add)
  · intro P Q a b c' e hP hQ ε _
    obtain ⟨γ, hγK, hγL⟩ :=
      shell_polygon D hc.le hD hd h11 hR (hshell hP) (hshell hQ)
    refine ⟨a, ⟨le_rfl, hP.1.1⟩, c', ⟨le_rfl, hQ.1.1⟩, γ, fun u => mem_unit_band.2 (hγK u), ?_⟩
    refine hγL.trans ((hkey hP).trans (le_trans ?_ le_self_add))
    gcongr
    exact le_self_add

end FlatEvents

/-- **S11's unit-template events for the flat prelimit metric**, with one geometric constant at
every cutoff, provided the menu meets the working set. -/
theorem unit_flat_events (p : Parameters) {a1 a0 b0 b1 : {r : ℚ // 0 < r}}
    (h10 : a1.1 < a0.1) (h00 : a0.1 < b0.1) (h01 : b0.1 < b1.1)
    {F : Finset (Fin p.d → ℚ)}
    (hF : ∃ q ∈ F, ratPt q ∈ B_band (s11AnnularInner a1 (s11DyadicAnnulus (0 : Fin p.d → ℚ) 0))
      (s11AnnularOuter b1 (s11DyadicAnnulus (0 : Fin p.d → ℚ) 0))) :
    ∃ G : ℝ≥0, ∀ s : Scale, S11EventsAt p s 0
      (s11AnnularInner a0 (s11DyadicAnnulus 0 0)) (s11AnnularOuter b0 (s11DyadicAnnulus 0 0))
      (B_band (s11AnnularInner a1 (s11DyadicAnnulus 0 0))
        (s11AnnularOuter b1 (s11DyadicAnnulus 0 0))) F G := by
  obtain ⟨R, hR⟩ := (HigherDimLQGMetric.DGZ.isCompact_cbox (0 : Rd p.d)
    (b1.1 : ℝ)).isBounded.exists_norm_le
  have hR' : ∀ z : Space p.d, (∀ k, |z k| ≤ (b1.1 : ℝ)) → ‖z‖ ≤ R := fun z hz =>
    hR z (by simpa [HigherDimLFPP.DGZ.cbox] using hz)
  refine ⟨Real.toNNReal (8 * R / ((b0.1 : ℝ) - a0.1)), fun s => ?_⟩
  exact flat_events_of (contExtMetric (prelimitMetric p s 0)) (inv_pos.mpr (a_pos p s))
    (flat_dist p s) (by linarith [p.dimension]) (by exact_mod_cast h10.le)
    (by exact_mod_cast h00) (by exact_mod_cast h01.le) hR' hF

/-! ### The form without `flat_events` -/

/-- **Proposition 11.2 at unit scale, oscillation form.** `S11UnitProp112PaperFlat` with the field
`flat_events` replaced by the template condition `menu_meets` (the unit menu meets the working set);
the flat events are then proved (`unit_flat_events`). Remaining named inputs: `paper_small`
(owner PR-SV-10) and `osc_tight`. -/
structure S11UnitProp112PaperOsc (p : Parameters) where
  a1 : {r : ℚ // 0 < r}
  a0 : {r : ℚ // 0 < r}
  b0 : {r : ℚ // 0 < r}
  b1 : {r : ℚ // 0 < r}
  lt10 : a1.1 < a0.1
  lt00 : a0.1 < b0.1
  lt01 : b0.1 < b1.1
  menu : (Fin p.d → ℚ) → ℕ → Finset (Fin p.d → ℚ)
  Θ₀ : Type
  C0 : Θ₀ → ℝ≥0
  /-- S11's cutoff range at unit scale: cutoffs `s ≤ s₀`. -/
  s₀ : ℝ
  hs₀ : 0 < s₀
  menuSize : ℕ
  menu_card : ∀ z m, (menu z m).card ≤ menuSize
  menuRadius : ℝ
  menu_close : ∀ z m, ∀ v ∈ menu z m,
    dist (ratPt v) (ratPt z) ≤ menuRadius * (1 / 2 : ℝ) ^ m
  /-- Covariant menus: the menu at `(q, m)` contains the scaled, translated unit menu. -/
  menu_covariant : ∀ q m, ∀ v ∈ menu 0 0, ∃ w ∈ menu q m,
    (dyScale m).1 • ratPt v + ratPt q = ratPt w
  /-- Template condition: the unit menu meets the working set. -/
  menu_meets : ∃ q ∈ menu 0 0, ratPt q ∈ B_band (s11AnnularInner a1 (s11DyadicAnnulus 0 0))
    (s11AnnularOuter b1 (s11DyadicAnnulus 0 0))
  /-- Named input: **Proposition 11.2 at unit scale** as SV-10.16 states it: the cutoff threshold
  `s₁` may depend on the failure level. Owner: PR-SV-10. -/
  paper_small : ∀ qq : ℝ, 0 < qq → ∃ θ : Θ₀, ∃ s₁ : ℝ, 0 < s₁ ∧ ∀ s : Scale, s.1 ≤ s₁ →
    srcP.real {ω | ¬ S11EventsAt p s (srcField p.d ω)
      (s11AnnularInner a0 (s11DyadicAnnulus 0 0)) (s11AnnularOuter b0 (s11DyadicAnnulus 0 0))
      (B_band (s11AnnularInner a1 (s11DyadicAnnulus 0 0))
        (s11AnnularOuter b1 (s11DyadicAnnulus 0 0))) (menu 0 0) (C0 θ)} ≤ qq
  /-- Unbounded constants. -/
  C0_unbounded : ∀ C : ℝ≥0, ∃ θ : Θ₀, C ≤ C0 θ
  /-- Named input: the oscillation of the mollified source field on the template, relative to the
  centre, is tight uniformly over cutoffs in `[s₁, s₀]`. -/
  osc_tight : ∀ s₁ : ℝ, 0 < s₁ → ∀ qq : ℝ, 0 < qq → ∃ L : ℝ, ∀ s : Scale, s₁ ≤ s.1 → s.1 ≤ s₀ →
    srcP.real {ω | ∃ x ∈ B_band (s11AnnularInner a0 (s11DyadicAnnulus 0 0))
        (s11AnnularOuter b0 (s11DyadicAnnulus 0 0)) ∪
      B_band (s11AnnularInner a1 (s11DyadicAnnulus 0 0)) (s11AnnularOuter b1 (s11DyadicAnnulus 0 0)),
      L < |mollify p.ρ s (srcField p.d ω) x - mollify p.ρ s (srcField p.d ω) 0|} ≤ qq

namespace S11UnitProp112PaperOsc

variable {p : Parameters} (U : S11UnitProp112PaperOsc p)

/-- `S11UnitProp112PaperFlat` from the oscillation form: `flat_events` is `unit_flat_events`. -/
def toPaperFlat : S11UnitProp112PaperFlat p where
  a1 := U.a1
  a0 := U.a0
  b0 := U.b0
  b1 := U.b1
  lt10 := U.lt10
  lt00 := U.lt00
  lt01 := U.lt01
  menu := U.menu
  Θ₀ := U.Θ₀
  C0 := U.C0
  s₀ := U.s₀
  hs₀ := U.hs₀
  menuSize := U.menuSize
  menu_card := U.menu_card
  menuRadius := U.menuRadius
  menu_close := U.menu_close
  menu_covariant := U.menu_covariant
  paper_small := U.paper_small
  C0_unbounded := U.C0_unbounded
  flat_events := unit_flat_events p U.lt10 U.lt00 U.lt01 U.menu_meets
  osc_tight := U.osc_tight

include U in
/-- **`S11Prop112A` along every cutoff sequence** from the oscillation form. -/
theorem s11Prop112A_of_unitPaperOsc {ε : ℕ → Scale} (hε : Tendsto ε atTop smallScales) :
    Nonempty (S11Prop112A p ε) :=
  U.toPaperFlat.s11Prop112A_of_unitPaperFlat hε

end S11UnitProp112PaperOsc

end PositiveQMetric.S11

#print axioms PositiveQMetric.S11.flat_dist
#print axioms PositiveQMetric.S11.pathLength_flatSeg
#print axioms PositiveQMetric.S11.shell_polygon
#print axioms PositiveQMetric.S11.flat_arm_len
#print axioms PositiveQMetric.S11.flat_events_of
#print axioms PositiveQMetric.S11.unit_flat_events
#print axioms PositiveQMetric.S11.S11UnitProp112PaperOsc.toPaperFlat
#print axioms PositiveQMetric.S11.S11UnitProp112PaperOsc.s11Prop112A_of_unitPaperOsc
