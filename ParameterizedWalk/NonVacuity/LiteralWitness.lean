import ParameterizedWalk.NonVacuity.DensityWitness
import ParameterizedWalk.NonVacuity.LiteralGraph
import ParameterizedWalk.NonVacuity.SegmentSingularSet

/-!
# Non-vacuity: `LiteralHypotheses` hold on tilings of an open cube (PW-NV-LITERAL)

`D = (-R, R)^d` is the open cube (`openCube`), and every tiling here tiles the closed cube, so every tile meets `D`. By
`literalHypotheses_iff`, the hypotheses of the literal `G_n` (ruling W15: `G_n` connected, `μ(P_v) > 0` for all `v`) then hold for
every admissible `μ`, in particular for `λ|_D` and `b · λ|_D` (`0 < b ≤ C`).

* `exists_literal_cubeGrid_witness`: `U = B(0,1)`, `D = (-2,2)^d`, the finite cube grids, with both the shape and the volume condition;
* `exists_literal_witness_of_hasThinCovers`: the same with **infinitely many tiles** and `X_n = X`, any compact nonempty `X ⊆ D` with
  empty interior and thin covers;
* `hasThinCovers_singleton`: `X = {0}` is one, for `d ≥ 2`; `axisSegment` is one, for `d ≥ 3` (not totally disconnected).

A ball would not do with cube grids: for `μ` living on `D`, a tile missing `D` has mass `0`, and the corner tiles of a fine cube grid of
a cube containing `D = B(0,2)` miss it. So the witnesses of `Hypotheses.lean` do not satisfy `LiteralHypotheses` for large `n`.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ParameterizedWalk

open BouRabeeGwynne ReflectedWalk

variable {d : ℕ}

/-! ## The open cube -/

section Cube

variable {R : ℝ}

/-- The open cube `(-R, R)^d`. -/
def openCube (d : ℕ) (R : ℝ) : Set (Euc d) := {x | ∀ i : Fin d, -R < x i ∧ x i < R}

lemma openCube_eq_interior (hR : 0 < R) : openCube d R = interior (centredBox d hR).carrier :=
  (interior_boxSet _ _).symm

lemma isOpen_openCube (hR : 0 < R) : IsOpen (openCube d R) := by
  rw [openCube_eq_interior hR]
  exact isOpen_interior

lemma openCube_subset_centredBox (hR : 0 < R) : openCube d R ⊆ (centredBox d hR).carrier := by
  rw [openCube_eq_interior hR]
  exact interior_subset

lemma isBounded_openCube (hR : 0 < R) : Bornology.IsBounded (openCube d R) :=
  (centredBox d hR).compact.isBounded.subset (openCube_subset_centredBox hR)

lemma isConnected_openCube (hR : 0 < R) : IsConnected (openCube d R) := by
  rw [openCube_eq_interior hR]
  exact ⟨(centredBox d hR).interior_nonempty, (centredBox d hR).convex.interior.isPreconnected⟩

/-- The closed cube lies in the closure of the open cube. -/
lemma centredBox_subset_closure_openCube (hR : 0 < R) : (centredBox d hR).carrier ⊆ closure (openCube d R) := by
  rw [openCube_eq_interior hR,
    (centredBox d hR).convex.closure_interior_eq_closure_of_nonempty_interior (centredBox d hR).interior_nonempty]
  exact subset_closure

lemma ball_subset_openCube : Metric.ball (0 : Euc d) R ⊆ openCube d R := by
  intro x hx i
  have h1 : |x i| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x i
  exact abs_lt.1 (h1.trans_lt (mem_ball_zero_iff.1 hx))

/-- The standing setting for the unit ball in the open cube. -/
theorem standingDomains_ball_openCube (hd : 2 ≤ d) : StandingDomains d (Metric.ball (0 : Euc d) 1) (openCube d 2) where
  two_le := hd
  lipschitz := isLipschitzDomain_ball (by omega) 0 one_pos
  bounded := Metric.isBounded_ball
  isOpen_D := isOpen_openCube two_pos
  bounded_D := isBounded_openCube two_pos
  closure_subset := by
    rw [closure_ball _ one_ne_zero]
    exact (Metric.closedBall_subset_ball one_lt_two).trans ball_subset_openCube

end Cube

/-! ## The tiling sequences -/

section Sequences

variable {G : ℕ → OrthogonalTiling d} {D : Set (Euc d)} {μ : Measure (Euc d)}

/-- `LiteralHypotheses` for a tiling sequence all of whose tiles meet the connected `D`. -/
theorem IsTilingSequenceFor.literalHypotheses_of_inter_nonempty (hG : IsTilingSequenceFor G D) (hd : 2 ≤ d) (hDo : IsOpen D)
    (hDb : Bornology.IsBounded D) (hDc : IsConnected D) (hμ : IsAdmissible D μ) (n : ℕ) (hnt : Nontrivial (G n).V)
    (hmeet : ∀ v, (((G n).cell v).carrier ∩ D).Nonempty) : LiteralHypotheses (G n) (hG.locallyFinite n) μ :=
  (literalHypotheses_iff hd (hG.locallyFinite n) (hG.covers n) hDo hDb hDc hμ).2 ⟨hnt, hmeet⟩

end Sequences

/-! ## Finite tilings: the cube grids -/

section Finite

variable {R : ℝ} {M : ℕ}

/-- The endpoints of the intervals of the grid lie in `[-R, R]`. -/
lemma neg_le_gridLo (hR : 0 < R) (hM : 0 < M) (j : Fin M) : -R ≤ gridLo R M j := by
  have := mul_nonneg (gridStep_pos hR hM).le (Nat.cast_nonneg (α := ℝ) (j : ℕ))
  simp only [gridLo]
  linarith

lemma gridHi_le (hR : 0 < R) (hM : 0 < M) (j : Fin M) : gridHi R M j ≤ R := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hj : ((j : ℕ) : ℝ) + 1 ≤ M := by exact_mod_cast j.2
  have hstep : gridStep R M * M = 2 * R := by
    unfold gridStep
    field_simp
  have := mul_le_mul_of_nonneg_left hj (gridStep_pos hR hM).le
  simp only [gridHi]
  linarith

/-- The tiles of the cube grid lie in the closed cube. -/
lemma gridCube_subset_centredBox (hR : 0 < R) (hM : 0 < M) (k : Fin d → Fin M) :
    gridCube R M k ⊆ (centredBox d hR).carrier := fun _ hx =>
  mem_centredBox.2 fun i =>
    ⟨(neg_le_gridLo hR hM (k i)).trans (hx i).1, (hx i).2.trans (gridHi_le hR hM (k i))⟩

/-- The cube grid has at least two tiles from the second one on. -/
lemma nontrivial_cubeGridSeq_V (hR : 0 < R) {D : Set (Euc d)} (hD : ∀ x ∈ D, ∀ i : Fin d, -R ≤ x i ∧ x i < R) (hd : 1 ≤ d) {n : ℕ}
    (hn : 1 ≤ n) : Nontrivial (cubeGridSeq hR hD n).V := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  exact inferInstanceAs (Nontrivial (Fin d → Fin (m + 1 + 1)))

end Finite

/-- **The hypotheses of the literal Theorems 1.8, 1.9, 1.10 are satisfiable on finite tilings**, for every `d ≥ 2`: `U = B(0,1)`,
`D = (-2,2)^d`, the finite cube grids of `[-2,2]^d`. These have the shape and volume conditions, and for every admissible `μ` (in particular
`λ|_D` and `b · λ|_D`), from `n = 1` on, `G_n` is connected and `μ(P_v) > 0` for all `v`. -/
theorem exists_literal_cubeGrid_witness (hd : 2 ≤ d) :
    ∃ (G : ℕ → OrthogonalTiling d) (hG : IsTilingSequenceFor G (openCube d 2))
      (s : (n : ℕ) → Euc d → closedCellsMeeting (G n) (Metric.ball (0 : Euc d) 1)),
      StandingDomains d (Metric.ball (0 : Euc d) 1) (openCube d 2) ∧ (∀ n, Finite (G n).V) ∧ ShapeCondition G ∧
      VolumeCondition G ∧ (∀ n, IsTotallyDisconnected (singularSet (G n))) ∧
      IsStartSelection G (Metric.ball (0 : Euc d) 1) s ∧
      ∀ μ, IsAdmissible (openCube d 2) μ → ∀ n, 1 ≤ n → LiteralHypotheses (G n) (hG.locallyFinite n) μ := by
  have h2 : (0 : ℝ) < 2 := two_pos
  have hcube : ∀ x ∈ openCube d 2, ∀ i : Fin d, -2 ≤ x i ∧ x i < 2 := fun x hx i => ⟨(hx i).1.le, (hx i).2⟩
  have hG := isTilingSequenceFor_cubeGridSeq h2 hcube
  obtain ⟨s, hs⟩ := exists_isStartSelection hG hd Metric.isOpen_ball ⟨0, Metric.mem_ball_self one_pos⟩
    ((Metric.ball_subset_ball one_le_two).trans ball_subset_openCube)
  refine ⟨cubeGridSeq h2 hcube, hG, s, standingDomains_ball_openCube hd, finite_cubeGridSeq_V h2 hcube,
    shapeCondition_cubeGridSeq h2 hcube (by omega), volumeCondition_cubeGridSeq h2 hcube (by omega),
    isTotallyDisconnected_singularSet_cubeGridSeq h2 hcube, hs, fun μ hμ n hn => ?_⟩
  refine hG.literalHypotheses_of_inter_nonempty hd (isOpen_openCube h2) (isBounded_openCube h2) (isConnected_openCube h2) hμ n
    (nontrivial_cubeGridSeq_V h2 hcube (by omega) hn) fun v => cell_inter_nonempty_of_subset_closure ?_
  exact (gridCube_subset_centredBox h2 n.succ_pos v).trans (centredBox_subset_closure_openCube h2)

/-! ## Infinite tilings -/

section Infinite

variable {R : ℝ} {X : Set (Euc d)}

/-- `exists_isTilingSequenceFor_shapeCondition_singularSet_eq_of_hasThinCovers` for the open cube `D` itself, with the box of the
construction equal to `closure D`: the tiling sequence **stays inside the closed cube**. -/
theorem exists_isTilingSequenceFor_openCube_of_hasThinCovers (hd : 1 ≤ d) (hR : 0 < R) (hXc : IsCompact X) (hXne : X.Nonempty)
    (hXi : interior X = ∅) (hX : HasThinCovers X) (hXD : X ⊆ openCube d R) :
    ∃ G : ℕ → OrthogonalTiling d, IsTilingSequenceFor G (openCube d R) ∧ ShapeCondition G ∧ (∀ n, singularSet (G n) = X) ∧
      ∀ n v, ((G n).cell v).carrier ⊆ (centredBox d hR).carrier := by
  have hDK := openCube_subset_centredBox (d := d) hR
  have hXK : X ⊆ interior (centredBox d hR).carrier := by rwa [← openCube_eq_interior hR]
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose S hS hsep using fun n : ℕ => exists_isSetNet_isSetSeparated (centredBox d hR) hXc hXne hXi hXK (hpos n)
  obtain ⟨B₀, hB₀⟩ := (centredBox d hR).compact.isBounded.exists_norm_le
  set B : ℝ := max B₀ 1 with hBdef
  have hB0 : 0 < B := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hB : ∀ y ∈ (centredBox d hR).carrier, ‖y‖ ≤ B := fun y hy => (hB₀ y hy).trans (le_max_left _ _)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hV0 : volume (centredBox d hR).carrier ≠ 0 := volume_carrier_ne_zero _
  have hVt : volume (centredBox d hR).carrier ≠ ⊤ := (centredBox d hR).compact.measure_lt_top.ne
  have hdinv : (0 : ℝ) < (d : ℝ)⁻¹ := by positivity
  have hW : 0 < (volume (centredBox d hR).carrier ^ (d : ℝ)⁻¹).toReal := by
    refine ENNReal.toReal_pos ?_ (ENNReal.rpow_ne_top_of_nonneg hdinv.le hVt)
    simp [ENNReal.rpow_eq_zero_iff, hV0, hVt, hdinv]
  refine ⟨fun n => (hS n).tiling _ hDK, isTilingSequenceFor_setNetTiling hS hX (fun n => (hpos n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat hDK, ?_, fun n => (hS n).singularSet_tiling hDK, fun n v x hx => hx.1⟩
  exact ⟨576 * B / (volume (centredBox d hR).carrier ^ (d : ℝ)⁻¹).toReal, (d : ℝ)⁻¹, by positivity, hdinv, fun n v =>
    (hS n).ediam_starCell_le_mul_volume_rpow hDK hd (hpos n) (hsep n) hB0 hB v⟩

/-- `{0}` has thin covers for `d ≥ 2`: one ball of small radius `r`, with `r^d ≤ ε r`. -/
theorem hasThinCovers_singleton (hd : 2 ≤ d) : HasThinCovers ({0} : Set (Euc d)) := by
  intro ε hε
  have hr0 : 0 < min ε 1 := lt_min hε one_pos
  refine ⟨1, min ε 1, fun _ => 0, hr0, fun _ _ => rfl, ?_, ?_⟩
  · rintro x rfl
    simp only [Finset.mem_range, mem_iUnion, exists_prop]
    exact ⟨0, one_pos, Metric.mem_ball_self (half_pos hr0)⟩
  · have hpow : min ε 1 ^ d ≤ min ε 1 ^ 2 := pow_le_pow_of_le_one hr0.le (min_le_right _ _) hd
    have hle : min ε 1 * min ε 1 ≤ ε * min ε 1 := mul_le_mul_of_nonneg_right (min_le_left _ _) hr0.le
    rw [pow_two] at hpow
    simpa using hpow.trans hle

/-- `{0}` has empty interior for `d ≥ 1`. -/
lemma interior_singleton_zero (hd : 1 ≤ d) : interior ({0} : Set (Euc d)) = ∅ := by
  have : Nontrivial (Euc d) := ⟨⟨EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ), 0, by simp⟩⟩
  have := Module.punctured_nhds_neBot ℝ (Euc d) (0 : Euc d)
  exact interior_singleton 0

/-- **The hypotheses of the literal Theorems 1.9, 1.10 are satisfiable with infinitely many tiles**, for every `d ≥ 2`: `U = B(0,1)`,
`D = (-2,2)^d`, with `X_n = X` any compact nonempty subset of `D` with empty interior and thin covers. For every admissible `μ`, and every `n`,
`G_n` is connected and `μ(P_v) > 0` for all `v`. -/
theorem exists_literal_witness_of_hasThinCovers (hd : 2 ≤ d) (hXc : IsCompact X) (hXne : X.Nonempty) (hXi : interior X = ∅)
    (hX : HasThinCovers X) (hXD : X ⊆ openCube d 2) :
    ∃ (G : ℕ → OrthogonalTiling d) (hG : IsTilingSequenceFor G (openCube d 2))
      (s : (n : ℕ) → Euc d → closedCellsMeeting (G n) (Metric.ball (0 : Euc d) 1)),
      StandingDomains d (Metric.ball (0 : Euc d) 1) (openCube d 2) ∧ (∀ n, Infinite (G n).V) ∧ ShapeCondition G ∧
      (∀ n, singularSet (G n) = X) ∧ IsStartSelection G (Metric.ball (0 : Euc d) 1) s ∧
      ∀ μ, IsAdmissible (openCube d 2) μ → ∀ n, LiteralHypotheses (G n) (hG.locallyFinite n) μ := by
  have h2 : (0 : ℝ) < 2 := two_pos
  obtain ⟨G, hG, hshape, hXn, hsub⟩ := exists_isTilingSequenceFor_openCube_of_hasThinCovers (by omega) h2 hXc hXne hXi hX hXD
  obtain ⟨s, hs⟩ := exists_isStartSelection hG hd Metric.isOpen_ball ⟨0, Metric.mem_ball_self one_pos⟩
    ((Metric.ball_subset_ball one_le_two).trans ball_subset_openCube)
  have hinf : ∀ n, Infinite (G n).V := fun n => infinite_V_of_singularSet_nonempty (by rwa [hXn n])
  refine ⟨G, hG, s, standingDomains_ball_openCube hd, hinf, hshape, hXn, hs, fun μ hμ n => ?_⟩
  have := hinf n
  exact hG.literalHypotheses_of_inter_nonempty hd (isOpen_openCube h2) (isBounded_openCube h2) (isConnected_openCube h2) hμ n
    inferInstance fun v => cell_inter_nonempty_of_subset_closure ((hsub n v).trans (centredBox_subset_closure_openCube h2))

end Infinite

/-! ## The density witness and the hypothesis sets of the statements -/

section Density

/-- The radial density is bounded on the open cube. -/
lemma exists_radialDensity_bound : ∃ C : ℝ≥0, ∀ x ∈ openCube d 2, radialDensity x ≤ C :=
  exists_bound_of_continuousOn_closure (isBounded_openCube two_pos) continuous_radialDensity.continuousOn

/-- `b · λ|_D` for `b = 1 + ‖x‖` on the open cube is admissible, with PCAF `densityPCAF`. -/
theorem radialDensityMeasure_openCube_properties :
    IsAdmissible (openCube d 2) (densityMeasure (openCube d 2) radialDensity) ∧
    IsRevuzPCAF (openCube d 2) (densityMeasure (openCube d 2) radialDensity) (densityPCAF (openCube d 2) radialDensity) ∧
    HasFullSupport (openCube d 2) (densityPCAF (openCube d 2) radialDensity) :=
  have hD := isOpen_openCube (d := d) (R := 2) two_pos
  have hb := continuous_radialDensity (d := d).measurable
  have ⟨_, hC⟩ := exists_radialDensity_bound (d := d)
  ⟨isAdmissible_densityMeasure hD hb (fun x _ => radialDensity_pos x) hC, isRevuzPCAF_densityPCAF hD hb hC,
    hasFullSupport_densityPCAF hD hb (fun x _ => radialDensity_pos x) hC⟩

/-- The density measure of `b(x) = 1 + ‖x‖` on the open cube is no multiple of Lebesgue measure. -/
theorem radialDensityMeasure_openCube_ne_smul_volume (hd : 1 ≤ d) (k : ℝ≥0∞) :
    densityMeasure (openCube d 2) radialDensity ≠ k • volume.restrict (openCube d 2) := by
  have h4 : (0 : ℝ) < 1 / 4 := by norm_num
  set p : Euc d := EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 : ℝ) with hp
  have hpn : ‖p‖ = 1 := by simp [hp]
  refine densityMeasure_ne_smul_volume (E₁ := Metric.ball 0 (1 / 4)) (E₂ := Metric.ball p (1 / 4))
    (a₁ := 5 / 4) (a₂ := 7 / 4) measurableSet_ball measurableSet_ball ?_ ?_
    (Metric.measure_ball_pos volume _ h4).ne' measure_ball_lt_top.ne
    (Metric.measure_ball_pos volume _ h4).ne' measure_ball_lt_top.ne ?_ ?_ ?_ k
  · exact (Metric.ball_subset_ball (by norm_num)).trans ball_subset_openCube
  · intro x hx
    have h1 := mem_ball_iff_norm.mp hx
    have h2 : ‖x‖ ≤ ‖x - p‖ + ‖p‖ := by simpa using norm_add_le (x - p) p
    exact ball_subset_openCube (mem_ball_zero_iff.mpr (by linarith))
  · rw [← NNReal.coe_lt_coe]
    push_cast
    norm_num
  · intro x hx
    have h1 := mem_ball_zero_iff.mp hx
    rw [← NNReal.coe_le_coe, coe_radialDensity]
    push_cast
    linarith
  · intro x hx
    have h1 := mem_ball_iff_norm.mp hx
    have h2 : ‖p‖ ≤ ‖p - x‖ + ‖x‖ := by simpa using norm_add_le (p - x) x
    rw [norm_sub_rev] at h2
    rw [← NNReal.coe_le_coe, coe_radialDensity]
    push_cast
    linarith

/-- **All hypotheses of the literal Theorem 1.8, in its shape case, for a measure that is no multiple of Lebesgue measure.** -/
theorem theorem18_literal_density_hypotheses (hd : 2 ≤ d) :
    ∃ (G : ℕ → OrthogonalTiling d) (hG : IsTilingSequenceFor G (openCube d 2))
      (s : (n : ℕ) → Euc d → closedCellsMeeting (G n) (Metric.ball (0 : Euc d) 1)),
      StandingDomains d (Metric.ball (0 : Euc d) 1) (openCube d 2) ∧
      IsAdmissible (openCube d 2) (densityMeasure (openCube d 2) radialDensity) ∧ (∀ n, Finite (G n).V) ∧ ShapeCondition G ∧
      IsStartSelection G (Metric.ball (0 : Euc d) 1) s ∧
      IsRevuzPCAF (openCube d 2) (densityMeasure (openCube d 2) radialDensity) (densityPCAF (openCube d 2) radialDensity) ∧
      HasFullSupport (openCube d 2) (densityPCAF (openCube d 2) radialDensity) ∧
      (∀ᶠ n in atTop, LiteralHypotheses (G n) (hG.locallyFinite n) (densityMeasure (openCube d 2) radialDensity)) ∧
      ∀ k : ℝ≥0∞, densityMeasure (openCube d 2) radialDensity ≠ k • volume.restrict (openCube d 2) := by
  obtain ⟨G, hG, s, hS, hfin, hshape, -, -, hs, hL⟩ := exists_literal_cubeGrid_witness (d := d) hd
  obtain ⟨hadm, hA, hF⟩ := radialDensityMeasure_openCube_properties (d := d)
  exact ⟨G, hG, s, hS, hadm, hfin, hshape, hs, hA, hF,
    eventually_atTop.2 ⟨1, hL _ hadm⟩, radialDensityMeasure_openCube_ne_smul_volume (by omega)⟩

end Density

section Lebesgue

/-- `λ|_D` on the open cube is admissible. -/
theorem isAdmissible_volume_openCube : IsAdmissible (openCube d 2) (volume.restrict (openCube d 2)) :=
  isAdmissible_volume_restrict (isOpen_openCube two_pos)

/-- **All hypotheses of the literal Theorem 1.9, in its shape case, on infinite tilings**: `μ = λ|_D`, `X_n = {0}`. -/
theorem theorem19_literal_infinite_hypotheses (hd : 2 ≤ d) :
    ∃ (G : ℕ → OrthogonalTiling d) (hG : IsTilingSequenceFor G (openCube d 2))
      (s : (n : ℕ) → Euc d → closedCellsMeeting (G n) (Metric.ball (0 : Euc d) 1)),
      StandingDomains d (Metric.ball (0 : Euc d) 1) (openCube d 2) ∧ ShapeCondition G ∧
      (∀ n, IsTotallyDisconnected (singularSet (G n))) ∧ IsStartSelection G (Metric.ball (0 : Euc d) 1) s ∧
      IsRevuzPCAF (openCube d 2) (volume.restrict (openCube d 2)) (lebesguePCAF (openCube d 2)) ∧
      HasFullSupport (openCube d 2) (lebesguePCAF (openCube d 2)) ∧
      (∀ᶠ n in atTop, LiteralHypotheses (G n) (hG.locallyFinite n) (volume.restrict (openCube d 2))) ∧
      (∀ n, Infinite (G n).V) ∧ ∀ n, singularSet (G n) = {0} := by
  have h2 : (0 : ℝ) < 2 := two_pos
  obtain ⟨G, hG, s, hS, hinf, hshape, hX, hs, hL⟩ := exists_literal_witness_of_hasThinCovers (d := d) hd isCompact_singleton
    (singleton_nonempty 0) (interior_singleton_zero (by omega)) (hasThinCovers_singleton hd)
    (singleton_subset_iff.2 (ball_subset_openCube (Metric.mem_ball_self h2)))
  refine ⟨G, hG, s, hS, hshape, fun n => ?_, hs, isRevuzPCAF_lebesguePCAF (isOpen_openCube h2),
    hasFullSupport_lebesguePCAF (isOpen_openCube h2), Eventually.of_forall (hL _ isAdmissible_volume_openCube), hinf, hX⟩
  rw [hX n]
  exact isTotallyDisconnected_singleton

/-- **All hypotheses of the literal Theorem 1.10 with a singular set which is not totally disconnected**, for every `d ≥ 3`:
`μ = λ|_D`, and `X_n` the same nontrivial segment for all `n`, inside `U`. -/
theorem theorem110_literal_nonTD_hypotheses (hd : 3 ≤ d) :
    ∃ (G : ℕ → OrthogonalTiling d) (hG : IsTilingSequenceFor G (openCube d 2))
      (s : (n : ℕ) → Euc d → closedCellsMeeting (G n) (Metric.ball (0 : Euc d) 1)),
      StandingDomains d (Metric.ball (0 : Euc d) 1) (openCube d 2) ∧ ShapeCondition G ∧
      IsStartSelection G (Metric.ball (0 : Euc d) 1) s ∧
      IsRevuzPCAF (openCube d 2) (volume.restrict (openCube d 2)) (lebesguePCAF (openCube d 2)) ∧
      HasFullSupport (openCube d 2) (lebesguePCAF (openCube d 2)) ∧
      (∀ᶠ n in atTop, LiteralHypotheses (G n) (hG.locallyFinite n) (volume.restrict (openCube d 2))) ∧
      (∀ n, Infinite (G n).V) ∧ ∀ n, ¬ IsTotallyDisconnected (singularSet (G n)) := by
  have h2 : (0 : ℝ) < 2 := two_pos
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  have hij : i ≠ j := fun e => by simpa [i, j] using congrArg Fin.val e
  obtain ⟨G, hG, s, hS, hinf, hshape, hX, hs, hL⟩ := exists_literal_witness_of_hasThinCovers (d := d) (by omega)
    (isCompact_axisSegment i) (nonempty_axisSegment i) (interior_axisSegment hij) (hasThinCovers_axisSegment hd i)
    ((axisSegment_subset_ball i).trans ((Metric.ball_subset_ball one_le_two).trans ball_subset_openCube))
  refine ⟨G, hG, s, hS, hshape, hs, isRevuzPCAF_lebesguePCAF (isOpen_openCube h2),
    hasFullSupport_lebesguePCAF (isOpen_openCube h2), Eventually.of_forall (hL _ isAdmissible_volume_openCube), hinf,
    fun n => ?_⟩
  rw [hX n]
  exact not_isTotallyDisconnected_axisSegment i

end Lebesgue

end ParameterizedWalk
