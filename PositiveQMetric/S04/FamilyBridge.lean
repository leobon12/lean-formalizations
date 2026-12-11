import PositiveQMetric.S04.FamilyMoments
import PositiveQMetric.Prelim.E22BufferedFamily
import PositiveQMetric.S06.Inputs

/-!
# SV-04.15 for E-22 buffered families: S06's `S04PointMomentUpperInput`

Lemma 4.5, (4.10), paper pp. 21–22, source text lines 1113–1119, for every member of a
buffered family `Γ : E22BufferedFamily d ι` (arbitrary index type: common radius `R`,
clearance `c`, number of route segments `N`). Each member is a `BufferedPointGeometry`
(`e22Geometry`): its route region is the `c/2`-neighbourhood of the polygonal route
(path-connected, `e22_isPathConnected`), its cube clearance is `c/(2(√d+1))`, and its
Euclidean distance is at most `N·2R` (`e22_zero_distance_le`). So the uniform theorems of
`FamilyMoments` give S06's named input `S04PointMomentUpperInput` (`S06/Inputs.lean`) with no
named input:

* `s04PointMomentUpperInput_source`: convolution model, `Q = Q_p`, every `q ∈ (q₀,1)`;
* `s04PointMomentUpperInput_sharp`: sharp model (dyadic realization), `Q = (1+γ)/ξ` with `γ`
  the limit of the normalized log reference medians, exactly the form consumed by
  `s06_corollary63_bridged` (`S06/BridgedI03.lean`).
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
open HigherDimLFPP HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (IsDyadicRealization)

namespace PositiveQMetric

section Geometry

variable {d : ℕ} {ι : Type*} (Γ : E22BufferedFamily d ι)

/-- The `c/2`-neighbourhood of the polygonal route of member `i`. -/
def e22RouteNbhd (i : ι) : Set (Space d) :=
  ⋃ j ∈ Finset.range Γ.segments, ⋃ t ∈ Icc (0 : ℝ) 1,
    Metric.ball (AffineMap.lineMap (Γ.vertex i j) (Γ.vertex i (j + 1)) t) (Γ.clearance / 2)

/-- The common cube clearance of the family. -/
def e22CubeClearance : ℝ := Γ.clearance / (2 * (Real.sqrt d + 1))

theorem e22CubeClearance_pos : 0 < e22CubeClearance Γ := by
  unfold e22CubeClearance
  have := Γ.clearance_pos
  positivity

theorem e22_norm_lt_of_cbox {w z : Space d} (hz : z ∈ cbox w (e22CubeClearance Γ)) :
    ‖z - w‖ < Γ.clearance / 2 := by
  have h1 : ‖z - w‖ ≤ Real.sqrt d * e22CubeClearance Γ :=
    HigherDimLQGMetric.DGZ.norm_sub_le_of_forall_abs_le (fun i => hz i)
  have hc := Γ.clearance_pos
  have hs := Real.sqrt_nonneg (d : ℝ)
  have h2 : Real.sqrt d * e22CubeClearance Γ < Γ.clearance / 2 := by
    unfold e22CubeClearance
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

theorem e22_lineMap_mem_domain (i : ι) {j : ℕ} (hj : j < Γ.segments) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    AffineMap.lineMap (Γ.vertex i j) (Γ.vertex i (j + 1)) t ∈ Γ.domain i :=
  Γ.buffer i j hj t ht (Metric.mem_ball_self Γ.clearance_pos)

theorem e22_vertex_mem_domain (i : ι) {j : ℕ} (hj : j ≤ Γ.segments) :
    Γ.vertex i j ∈ Γ.domain i := by
  rcases Nat.lt_or_ge j Γ.segments with h | h
  · have := e22_lineMap_mem_domain Γ i h (left_mem_Icc.2 zero_le_one)
    simpa using this
  · have hj' : j = (j - 1) + 1 := by have := Γ.segments_pos; omega
    have := e22_lineMap_mem_domain Γ i (j := j - 1) (by omega) (right_mem_Icc.2 zero_le_one)
    rw [AffineMap.lineMap_apply_one] at this
    rwa [← hj'] at this

theorem e22_mem_routeNbhd (i : ι) {j : ℕ} (hj : j < Γ.segments) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {z : Space d}
    (hz : ‖z - AffineMap.lineMap (Γ.vertex i j) (Γ.vertex i (j + 1)) t‖ < Γ.clearance / 2) :
    z ∈ e22RouteNbhd Γ i :=
  mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj, mem_iUnion₂.mpr ⟨t, ht, by
    rw [Metric.mem_ball, dist_eq_norm]; exact hz⟩⟩

theorem e22_routeNbhd_subset (i : ι) : e22RouteNbhd Γ i ⊆ Γ.domain i := by
  intro z hz
  obtain ⟨j, hj, hz⟩ := mem_iUnion₂.mp hz
  obtain ⟨t, ht, hz⟩ := mem_iUnion₂.mp hz
  exact Γ.buffer i j (Finset.mem_range.mp hj) t ht
    (Metric.ball_subset_ball (by linarith [Γ.clearance_pos]) hz)

theorem e22_segment_subset (i : ι) {j : ℕ} (hj : j < Γ.segments) :
    segment ℝ (Γ.vertex i j) (Γ.vertex i (j + 1)) ⊆ e22RouteNbhd Γ i := by
  rw [segment_eq_image_lineMap]
  rintro _ ⟨t, ht, rfl⟩
  exact e22_mem_routeNbhd Γ i hj ht (by rw [sub_self, norm_zero]; linarith [Γ.clearance_pos])

theorem e22_vertex_zero_mem (i : ι) : Γ.vertex i 0 ∈ e22RouteNbhd Γ i :=
  e22_segment_subset Γ i Γ.segments_pos (left_mem_segment ℝ _ _)

theorem e22_joined_vertex (i : ι) :
    ∀ k ≤ Γ.segments, JoinedIn (e22RouteNbhd Γ i) (Γ.vertex i 0) (Γ.vertex i k) := by
  intro k
  induction k with
  | zero => intro _; exact JoinedIn.refl (e22_vertex_zero_mem Γ i)
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have hseg : JoinedIn (e22RouteNbhd Γ i) (Γ.vertex i k) (Γ.vertex i (k + 1)) :=
      (((convex_segment (Γ.vertex i k) (Γ.vertex i (k + 1))).isPathConnected
        ⟨_, left_mem_segment ℝ _ _⟩).joinedIn _ (left_mem_segment ℝ _ _) _
          (right_mem_segment ℝ _ _)).mono (e22_segment_subset Γ i (by omega))
    exact h1.trans hseg

theorem e22_isPathConnected (i : ι) : IsPathConnected (e22RouteNbhd Γ i) := by
  have hc := Γ.clearance_pos
  refine ⟨Γ.vertex i 0, e22_vertex_zero_mem Γ i, fun {w} hw => ?_⟩
  obtain ⟨j, hj, hw⟩ := mem_iUnion₂.mp hw
  obtain ⟨t, ht, hw⟩ := mem_iUnion₂.mp hw
  have hj' := Finset.mem_range.mp hj
  set s := AffineMap.lineMap (Γ.vertex i j) (Γ.vertex i (j + 1)) t with hsdef
  have hsseg : s ∈ segment ℝ (Γ.vertex i j) (Γ.vertex i (j + 1)) := by
    rw [segment_eq_image_lineMap]; exact ⟨t, ht, rfl⟩
  have h1 := e22_joined_vertex Γ i j hj'.le
  have h2 : JoinedIn (e22RouteNbhd Γ i) (Γ.vertex i j) s :=
    (((convex_segment (Γ.vertex i j) s).isPathConnected ⟨_, left_mem_segment ℝ _ _⟩).joinedIn
      _ (left_mem_segment ℝ _ _) _ (right_mem_segment ℝ _ _)).mono
      (((convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) hsseg).trans
        (e22_segment_subset Γ i hj'))
  have hs0 : s ∈ Metric.ball s (Γ.clearance / 2) := Metric.mem_ball_self (by linarith)
  have h3 : JoinedIn (e22RouteNbhd Γ i) s w :=
    (((convex_ball s (Γ.clearance / 2)).isPathConnected ⟨s, hs0⟩).joinedIn _ hs0 _ hw).mono
      (fun z hz => mem_iUnion₂.mpr ⟨j, hj, mem_iUnion₂.mpr ⟨t, ht, hz⟩⟩)
  exact (h1.trans h2).trans h3

theorem e22_domain_subset_cbox (i : ι) : Γ.domain i ⊆ cbox (0 : Space d) Γ.R := fun z hz j => by
  have := (HigherDimLFPP.DGZ.abs_apply_le_norm z j).trans (Γ.bounded i z hz)
  simpa using this

/-- Member `i` of an E-22 buffered family as a buffered point geometry. -/
def e22Geometry (i : ι) : BufferedPointGeometry d where
  x := Γ.x i
  y := Γ.y i
  U := Γ.domain i
  V := e22RouteNbhd Γ i
  isOpen_V := isOpen_biUnion fun _ _ => isOpen_biUnion fun _ _ => Metric.isOpen_ball
  joined := by
    have h := e22_joined_vertex Γ i Γ.segments le_rfl
    rwa [Γ.start i, Γ.finish i] at h
  R := Γ.R
  R_pos := Γ.R_pos
  U_sub := e22_domain_subset_cbox Γ i
  V_sub := (e22_routeNbhd_subset Γ i).trans (e22_domain_subset_cbox Γ i)
  β := e22CubeClearance Γ
  β_pos := e22CubeClearance_pos Γ
  x_box := fun z hz => by
    have h0 : AffineMap.lineMap (Γ.vertex i 0) (Γ.vertex i (0 + 1)) (0 : ℝ) = Γ.x i := by
      rw [AffineMap.lineMap_apply_zero, Γ.start i]
    refine e22_mem_routeNbhd Γ i Γ.segments_pos (left_mem_Icc.2 zero_le_one) ?_
    rw [h0]
    exact e22_norm_lt_of_cbox Γ hz
  y_box := fun z hz => by
    have hN : Γ.segments - 1 + 1 = Γ.segments := by have := Γ.segments_pos; omega
    have h1 : AffineMap.lineMap (Γ.vertex i (Γ.segments - 1))
        (Γ.vertex i (Γ.segments - 1 + 1)) (1 : ℝ) = Γ.y i := by
      rw [AffineMap.lineMap_apply_one, hN, Γ.finish i]
    refine e22_mem_routeNbhd Γ i (j := Γ.segments - 1) (by have := Γ.segments_pos; omega)
      (right_mem_Icc.2 zero_le_one) ?_
    rw [h1]
    exact e22_norm_lt_of_cbox Γ hz
  buffer := fun w hw z hz => by
    obtain ⟨j, hj, hw⟩ := mem_iUnion₂.mp hw
    obtain ⟨t, ht, hw⟩ := mem_iUnion₂.mp hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hzw := e22_norm_lt_of_cbox Γ hz
    apply Γ.buffer i j (Finset.mem_range.mp hj) t ht
    rw [Metric.mem_ball, dist_eq_norm]
    calc ‖z - AffineMap.lineMap (Γ.vertex i j) (Γ.vertex i (j + 1)) t‖
        ≤ ‖z - w‖ + ‖w - AffineMap.lineMap (Γ.vertex i j) (Γ.vertex i (j + 1)) t‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < Γ.clearance / 2 + Γ.clearance / 2 := add_lt_add hzw hw
      _ = Γ.clearance := by ring

/-- The Euclidean (zero-field) distance of each member is at most `N·2R`. -/
theorem e22_zero_distance_le (ξ : ℝ) (i : ι) :
    lfppDistOn ξ (fun _ => (0 : ℝ)) (Γ.domain i) (Γ.x i) (Γ.y i) ≤
      Γ.segments * (2 * Γ.R) := by
  have hsl : ∀ (P Q : Space d) (u : ℝ), segPath P Q u = AffineMap.lineMap P Q u := by
    intro P Q u
    rw [AffineMap.lineMap_apply]
    simp only [segPath, vsub_eq_sub, vadd_eq_add]
    abel
  have hγ := isPcwC1Path_polygonPath (Γ.vertex i) Γ.segments
  rw [Γ.start i, Γ.finish i] at hγ
  have hmaps : MapsTo (polygonPath (Γ.vertex i) Γ.segments) (Icc 0 1) (Γ.domain i) := by
    apply mapsTo_polygonPath _ _ (e22_vertex_mem_domain Γ i (Nat.zero_le _))
    intro j hj u hu
    rw [hsl]
    exact e22_lineMap_mem_domain Γ i hj hu
  calc lfppDistOn ξ (fun _ => (0 : ℝ)) (Γ.domain i) (Γ.x i) (Γ.y i)
      ≤ lfppLength ξ (fun _ => (0 : ℝ)) (polygonPath (Γ.vertex i) Γ.segments) :=
        lfppDistOn_le_lfppLength hγ hmaps
    _ = ∑ j ∈ Finset.range Γ.segments,
          lfppLength ξ (fun _ => (0 : ℝ)) (segPath (Γ.vertex i j) (Γ.vertex i (j + 1))) :=
        lfppLength_polygonPath continuous_const _ _
    _ ≤ ∑ _j ∈ Finset.range Γ.segments, 2 * Γ.R := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' := Finset.mem_range.mp hj
        refine (lfppLength_segPath_le continuous_const _ _ (B := 1)
          (fun u _ => by simp)).trans ?_
        rw [one_mul]
        have h1 := Γ.bounded i _ (e22_vertex_mem_domain Γ i (j := j + 1) (by omega))
        have h2 := Γ.bounded i _ (e22_vertex_mem_domain Γ i (j := j) hj'.le)
        have := norm_sub_le (Γ.vertex i (j + 1)) (Γ.vertex i j)
        linarith
    _ = Γ.segments * (2 * Γ.R) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end Geometry

section Inputs

variable {d : ℕ} [NeZero d]

/-- **S06's `S04PointMomentUpperInput` for F-0's convolution field**, every E-22 buffered
family, `Q = Q_p`, every level `q ∈ (q₀,1)` with `Q_p > 0`; no named input. -/
theorem s04PointMomentUpperInput_source (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Fd : Ω → Distribution d} (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ Fd)
    (ρ : Mollifier d) {Hs : ℝ≥0 → Space d → Ω → ℝ}
    (hH : ∀ k, IsSharpVersion P W K k (Hs k)) {R_K Rρ : ℝ}
    (hK : ∀ v, R_K ≤ ‖v‖ → K.1 v = 0) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) {ξ : ℝ} (hξ : 0 < ξ)
    {ι : Type*} (Γ : E22BufferedFamily d ι) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ q₀ < 1 ∧ ∀ q : ℝ, q₀ < q → q < 1 →
      0 < 1 + upperPointExponent P (fun k => sourceStationary ρ Fd k) ξ q →
      ∀ p : ℝ, 0 < p →
        p < 2 * ((1 + upperPointExponent P (fun k => sourceStationary ρ Fd k) ξ q) / ξ) / ξ →
      S04PointMomentUpperInput P
        (fun n i ω => lfppDistOn ξ (sourceStationary ρ Fd n ω) (Γ.domain i) (Γ.x i) (Γ.y i))
        p ξ ((1 + upperPointExponent P (fun k => sourceStationary ρ Fd k) ξ q) / ξ) := by
  have hL : (0 : ℝ) ≤ Γ.segments * (2 * Γ.R) := by have := Γ.R_pos; positivity
  obtain ⟨q₀, hq₀, hq₀1, h⟩ := point_moment_root_source_uniform hd hW K hF ρ hH hK hRρ hρ hξ
    Γ.R_pos (e22CubeClearance_pos Γ) hL
  refine ⟨q₀, hq₀, hq₀1, fun q hq hq1 hγ p hp hpQ => ⟨fun n i => ?_, fun δ hδ => ?_⟩⟩
  · obtain ⟨C, -, hb⟩ := h q hq hq1 hγ p hp hpQ 1 one_pos
    exact (hb (e22Geometry Γ i) rfl rfl (e22_isPathConnected Γ i).isConnected.isPreconnected
      (Γ.isOpen i) (e22_zero_distance_le Γ ξ i) n).1
  · obtain ⟨C, hC, hb⟩ := h q hq hq1 hγ p hp hpQ δ hδ
    refine ⟨C, hC, fun n i => ?_⟩
    have h' := (hb (e22Geometry Γ i) rfl rfl (e22_isPathConnected Γ i).isConnected.isPreconnected
      (Γ.isOpen i) (e22_zero_distance_le Γ ξ i) n).2
    have he : (-(1 - ξ * ((1 + upperPointExponent P (fun k => sourceStationary ρ Fd k) ξ q) / ξ))
        + δ) * (n : ℝ) = -(1 - ξ * ((1 + upperPointExponent P
          (fun k => sourceStationary ρ Fd k) ξ q) / ξ) - δ) * (n : ℝ) := by ring
    rw [he]
    exact h'

/-- **S06's `S04PointMomentUpperInput` for the sharp model**, every E-22 buffered family,
`Q = (1+γ)/ξ` with `γ` the limit of the normalized log reference medians (the form of
`s06_corollary63_bridged`), whenever `0 < 1 + γ`; no named input. The mollifier `ρ` is
auxiliary. -/
theorem s04PointMomentUpperInput_sharp (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (K : NoiseKernel d) (ρ : Mollifier d)
    {Y : ℕ → Space d → Ω → ℝ} (hY : IsDyadicRealization K.1 P W Y) {ξ : ℝ} (hξ : 0 < ξ)
    {ι : Type*} (Γ : E22BufferedFamily d ι) {γ : ℝ}
    (hγ : Tendsto (fun n : ℕ => Real.log (LQGMetric.lowerQuantile
        (P.map fun ω => HigherDimLFPP.lfppDistance d ξ (fun z => Y n z ω)) 2⁻¹) /
          Real.log 2 / n) atTop (𝓝 γ))
    (hQ : 0 < 1 + γ) {p : ℝ} (hp : 0 < p) (hpQ : p < 2 * ((1 + γ) / ξ) / ξ) :
    S04PointMomentUpperInput P
      (fun n i ω => lfppDistOn ξ (fun z => Y n z ω) (Γ.domain i) (Γ.x i) (Γ.y i))
      p ξ ((1 + γ) / ξ) := by
  have hL : (0 : ℝ) ≤ Γ.segments * (2 * Γ.R) := by have := Γ.R_pos; positivity
  obtain ⟨q₀, hq₀, hq₀1, h⟩ := point_moment_root_sharp_uniform hd K ρ hY hξ
    Γ.R_pos (e22CubeClearance_pos Γ) hL
  set q : ℝ := (q₀ + 1) / 2 with hqdef
  have hq : q₀ < q := by rw [hqdef]; linarith
  have hq1 : q < 1 := by rw [hqdef]; linarith
  have hq0 : 0 < q := hq₀.trans hq
  obtain ⟨γ', hγ'⟩ := sharp_point_quantile_tendsto hd K hξ
  obtain ⟨h1, h2⟩ := hγ' hq0 hq1 hY
  have hγeq : γ = γ' := tendsto_nhds_unique hγ h2
  have hup : upperPointExponent P (sharpPointField Y (dyadicRealization_continuous hY)) ξ q = γ := by
    rw [hγeq]; exact h1.limsup_eq
  have h' := h q hq hq1 (by rw [hup]; exact hQ) p hp (by rw [hup]; exact hpQ)
  rw [hup] at h'
  refine ⟨fun n i => ?_, fun δ hδ => ?_⟩
  · obtain ⟨C, -, hb⟩ := h' 1 one_pos
    exact (hb (e22Geometry Γ i) rfl rfl (e22_isPathConnected Γ i).isConnected.isPreconnected
      (Γ.isOpen i) (e22_zero_distance_le Γ ξ i) n).1
  · obtain ⟨C, hC, hb⟩ := h' δ hδ
    refine ⟨C, hC, fun n i => ?_⟩
    have hb' := (hb (e22Geometry Γ i) rfl rfl (e22_isPathConnected Γ i).isConnected.isPreconnected
      (Γ.isOpen i) (e22_zero_distance_le Γ ξ i) n).2
    have he : (-(1 - ξ * ((1 + γ) / ξ)) + δ) * (n : ℝ) =
        -(1 - ξ * ((1 + γ) / ξ) - δ) * (n : ℝ) := by ring
    rw [he]
    exact hb'

end Inputs

end PositiveQMetric

#print axioms PositiveQMetric.e22_isPathConnected
#print axioms PositiveQMetric.e22_zero_distance_le
#print axioms PositiveQMetric.s04PointMomentUpperInput_source
#print axioms PositiveQMetric.s04PointMomentUpperInput_sharp
