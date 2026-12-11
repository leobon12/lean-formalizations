import PositiveQMetric.S11.LFPPRealization
import PositiveQMetric.Field.Internal
import PositiveQMetric.S12.Inputs

/-!
# The retained rational-cube coordinates of SV-11.1/SV-11.2

SV-11.1–SV-11.2, paper §12.2, text lines 2217–2231: the enhanced extraction retains "every
rational-point actual internal distance in each rational polycubical buffer" along the same
diagonal subsequence. Consumers (SV-12.2, Proposition 13.19 in S16) need these coordinates for
single rational cubes, as `FiniteRationalCubeCoordinateInput`.

The round-2 array `lfppArray` already carries, for every finite set `F` of rational cubes and
rational points `p q`, the coordinate `internalVal = a_ε⁻¹ D_h^ε(p, q; ⋃ F)`. With `F = {c}` these
are the cube coordinates. This file

* identifies the prelimit internal distance `(contExtMetric D_n).internal c (p,q)` of the
  realization with that coordinate (`prelimit_internal_eq_internalVal`: bridge isometry,
  `ContMetric.internal_smul`, F-0's `lfppDistanceIn_eq_internal`);
* proves that every retained cube coordinate is finite almost surely
  (`S11LFPPCoupling.ae_cubeFin`). This comes from (12.1) in its source form, for internal
  distances in a connected buffer (`S11InternalPointMomentLFPP`), chained along the segment
  inside the convex cube;
* proves `FiniteRationalCubeCoordinateInput` for the realization of the actual coupling
  (`S11LFPPCoupling.cubeCoordinates`) and states the extended construction
  `s11_lfpp_construction_cubes`.

The source form of (12.1) also yields the global form `S11PointMomentLFPP` used in round 2
(`pointMoment_of_internal`), so the extended construction has the same five inputs.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric.S11

open Assembly HigherDimLQGMetric

local instance {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] : MeasurableSpace (Appendix.EpigraphFun X) := borel _

/-- (12.1) = Theorem 11.1(3) / (11.2) in its source form (producer SV-10.12): for every connected
open buffer `U` and compact `H ⊆ U`, small-point moments of the normalized INTERNAL distance
`a_ε⁻¹ D_h^ε(x, y; U)` for nearby distinct points of `H`, uniformly in sufficiently fine cutoffs
below their separation. -/
def S11InternalPointMomentLFPP (p : Parameters) : Prop :=
  ∀ (U H : Set (Space p.d)), IsOpen U → IsConnected U → IsCompact H → H ⊆ U →
    ∃ q β C δ₀ ε₀ : ℝ, 0 < q ∧ 0 < β ∧ 0 ≤ C ∧ 0 < δ₀ ∧ 0 < ε₀ ∧
      ∀ x ∈ H, ∀ y ∈ H, 0 < dist x y → dist x y ≤ δ₀ →
        ∀ ε : Scale, ε.1 < dist x y → ε.1 ≤ ε₀ →
          ∫⁻ h, (ENNReal.ofReal (a p ε)⁻¹ * lfppDistanceIn p.ξ.1 p.ρ ε h U x y) ^ q
            ∂fieldLaw p ≤ ENNReal.ofReal (C * dist x y ^ β)

variable {p : Parameters}

/-- The global form of (12.1) used in round 2 follows from the source form (`U = ℝ^d`). -/
theorem pointMoment_of_internal (I3 : S11InternalPointMomentLFPP p) : S11PointMomentLFPP p := by
  intro R
  obtain ⟨q, β, C, δ₀, ε₀, hq, hβ, hC, hδ₀, hε₀, hmom⟩ := I3 univ (Metric.closedBall 0 R)
    isOpen_univ isConnected_univ (isCompact_closedBall 0 R) (subset_univ _)
  refine ⟨q, β, C, δ₀, ε₀, hq, hβ, hC, hδ₀, hε₀, fun x y hx hy hxy hδ ε hε hε₀' => ?_⟩
  exact hmom x (by simpa [Metric.mem_closedBall] using hx) y
    (by simpa [Metric.mem_closedBall] using hy) hxy hδ ε hε hε₀'

/-- The bridge metric has the same internal distances as the smooth metric. -/
theorem contExtMetric_internal_eq {d : ℕ} (D : ContMetric d) (U : Set (Space d)) (x y : U) :
    (contExtMetric D).internal U (x, y) = D.internal U x y := by
  let e : (contExtMetric D).Space ≃ D.Space :=
    { toFun := fun z => D.pt ((contExtMetric D).val z)
      invFun := fun z => (contExtMetric D).pt (D.unpt z)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have he : ∀ a b, edist (e a) (e b) = 1 * edist a b := fun a b => by
    rw [one_mul]; exact D.edist_pt _ _
  have h := LQGMetric.MetricGeometry.internalEDist_image_of_edist_eq e one_ne_zero
    ENNReal.one_ne_top he ((contExtMetric D).pt '' U) ((contExtMetric D).pt x.1)
    ((contExtMetric D).pt y.1)
  have himg : e '' ((contExtMetric D).pt '' U) = D.pt '' U := by
    ext z
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨w, hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨_, ⟨w, hw, rfl⟩, rfl⟩
  rw [himg, one_mul] at h
  unfold ExtMetric.internal ContMetric.internal
  exact h.symm

/-- The realization's prelimit internal distance in a rational cube is the retained coordinate. -/
theorem prelimit_internal_eq_internalVal (ε : Scale) (h : Distribution p.d) (c : RationalCube p.d)
    (x y : Fin p.d → ℚ) (hx : HigherDimLFPP.ratPt x ∈ c.openSet)
    (hy : HigherDimLFPP.ratPt y ∈ c.openSet) :
    (contExtMetric (prelimitMetric p ε h)).internal c.openSet
        (⟨HigherDimLFPP.ratPt x, hx⟩, ⟨HigherDimLFPP.ratPt y, hy⟩) =
      internalVal p ε {c} x y h := by
  rw [contExtMetric_internal_eq, prelimitMetric, ContMetric.internal_smul,
    ← lfppDistanceIn_eq_internal p.ξ.1 p.ρ ε h c.isOpen]
  unfold internalVal
  congr 2
  simp

/-- The constrained LFPP distance satisfies the triangle inequality. -/
theorem lfppDistanceIn_triangle {d : ℕ} (ξ : ℝ) (ρ : Mollifier d) (ε : Scale)
    (h : Distribution d) (U : Set (Space d)) (x y z : Space d) :
    lfppDistanceIn ξ ρ ε h U x z ≤ lfppDistanceIn ξ ρ ε h U x y + lfppDistanceIn ξ ρ ε h U y z :=
  fieldDistIn_triangle (continuous_mollify ρ ε h) x y z

theorem lfppDistanceIn_self {d : ℕ} (ξ : ℝ) (ρ : Mollifier d) (ε : Scale)
    (h : Distribution d) {U : Set (Space d)} (hU : IsOpen U) {x : Space d} (hx : x ∈ U) :
    lfppDistanceIn ξ ρ ε h U x x = 0 := by
  rw [lfppDistanceIn_eq_internal ξ ρ ε h hU]
  unfold ContMetric.internal
  exact LQGMetric.MetricGeometry.internalEDist_self ⟨x, hx, rfl⟩

/-- Every fixed rational cube coordinate has a uniform positive moment ((12.1) chained along the
segment inside the convex cube). -/
theorem cube_moment_rational (I3 : S11InternalPointMomentLFPP p) (c : RationalCube p.d)
    (x y : Fin p.d → ℚ) (hx : HigherDimLFPP.ratPt x ∈ c.openSet)
    (hy : HigherDimLFPP.ratPt y ∈ c.openSet) :
    ∃ q : ℝ, 0 < q ∧ ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ᶠ ε in smallScales,
      ∫⁻ h, internalVal p ε {c} x y h ^ q ∂fieldLaw p ≤ K := by
  set X := HigherDimLFPP.ratPt x
  set Y := HigherDimLFPP.ratPt y
  set U := c.openSet
  have hUU : (⋃ c' ∈ ({c} : Finset (RationalCube p.d)), c'.openSet) = U := by simp [U]
  have hconv : Convex ℝ U := HigherDimLFPP.DGZ.convex_obox _ _
  have hseg : segment ℝ X Y ⊆ U := hconv.segment_subset hx hy
  have hsegc : IsCompact (segment ℝ X Y) := by
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨q, β, C, δ₀, ε₀, hq, hβ, hC, hδ₀, hε₀, hmom⟩ := I3 U (segment ℝ X Y) c.isOpen
    c.isConnected hsegc hseg
  refine ⟨q, hq, ?_⟩
  let f : Scale → Distribution p.d → Space p.d → Space p.d → ℝ≥0∞ := fun ε h u v =>
    ENNReal.ofReal (a p ε)⁻¹ * lfppDistanceIn p.ξ.1 p.ρ ε h U u v
  have hfval (ε : Scale) (h : Distribution p.d) : internalVal p ε {c} x y h = f ε h X Y := by
    simp only [internalVal, hUU, f, X, Y]
  by_cases hXY : X = Y
  · refine ⟨0, ENNReal.zero_ne_top, Eventually.of_forall fun ε => le_of_eq ?_⟩
    apply lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun h => ?_)
    simp only [Pi.zero_apply, hfval, f]
    rw [← hXY, lfppDistanceIn_self _ _ _ _ c.isOpen hx, mul_zero, ENNReal.zero_rpow_of_pos hq]
  have hdist : 0 < dist X Y := dist_pos.mpr hXY
  set k : ℕ := ⌈dist X Y / δ₀⌉₊ + 1 with hk
  have hk0 : (0 : ℝ) < k := by positivity
  let w : ℕ → Space p.d := fun i => X + ((i : ℝ) / k) • (Y - X)
  have hw0 : w 0 = X := by
    show X + (((0 : ℕ) : ℝ) / k) • (Y - X) = X
    simp
  have hwk : w k = Y := by
    show X + ((k : ℝ) / k) • (Y - X) = Y
    rw [div_self hk0.ne', one_smul, add_sub_cancel]
  have hwseg (i : ℕ) (hi : i ≤ k) : w i ∈ segment ℝ X Y := by
    have ht0 : (0 : ℝ) ≤ (i : ℝ) / k := by positivity
    have ht1 : (i : ℝ) / k ≤ 1 := (div_le_one hk0).mpr (by exact_mod_cast hi)
    refine ⟨1 - (i : ℝ) / k, (i : ℝ) / k, by linarith, ht0, by ring, ?_⟩
    simp only [w]
    module
  have hstep (i : ℕ) : dist (w i) (w (i + 1)) = dist X Y / k := by
    have hsub : w i - w (i + 1) = (-(1 / (k : ℝ))) • (Y - X) := by
      simp only [w]
      push_cast
      module
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (one_div_pos.mpr hk0), ← dist_eq_norm, dist_comm]
    ring
  have hstep_le : dist X Y / k ≤ δ₀ := by
    rw [div_le_iff₀ hk0]
    have := Nat.le_ceil (dist X Y / δ₀)
    rw [div_le_iff₀ hδ₀] at this
    have hk' : (⌈dist X Y / δ₀⌉₊ : ℝ) ≤ k := by rw [hk]; push_cast; linarith
    nlinarith
  set b : ℝ≥0∞ := ENNReal.ofReal (C * (dist X Y / k) ^ β) with hb
  refine ⟨(k : ℝ≥0∞) ^ q * ∑ _i ∈ Finset.range k, b, ?_, ?_⟩
  · exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq.le (ENNReal.natCast_ne_top k))
      (ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top)
  have hpos : 0 < min (dist X Y / k) ε₀ := lt_min (by positivity) hε₀
  filter_upwards [smallScales_lt hpos] with ε hε
  have hεlink : ε.1 < dist X Y / k := hε.trans_le (min_le_left _ _)
  have hε0 : ε.1 ≤ ε₀ := hε.le.trans (min_le_right _ _)
  have hlink (i : ℕ) (hi : i < k) :
      ∫⁻ h, f ε h (w i) (w (i + 1)) ^ q ∂fieldLaw p ≤ b := by
    have := hmom (w i) (hwseg i hi.le) (w (i + 1)) (hwseg (i + 1) hi)
      (by rw [hstep]; positivity) (by rw [hstep]; exact hstep_le) ε
      (by rw [hstep]; exact hεlink) hε0
    rwa [hstep] at this
  have hchain (h : Distribution p.d) :
      f ε h X Y ≤ ∑ i ∈ Finset.range k, f ε h (w i) (w (i + 1)) := by
    have hc : ∀ m : ℕ, f ε h (w 0) (w m) ≤ ∑ i ∈ Finset.range m, f ε h (w i) (w (i + 1)) := by
      intro m
      induction m with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, f, nonpos_iff_eq_zero]
        rw [lfppDistanceIn_self _ _ _ _ c.isOpen (hseg (hwseg 0 (Nat.zero_le _))), mul_zero]
      | succ m ih =>
        rw [Finset.sum_range_succ]
        refine le_trans ?_ (add_le_add ih le_rfl)
        simp only [f, ← mul_add]
        gcongr
        exact lfppDistanceIn_triangle _ _ _ _ _ _ _ _
    simpa only [hw0, hwk] using hc k
  have hptw (h : Distribution p.d) : internalVal p ε {c} x y h ^ q ≤
      (k : ℝ≥0∞) ^ q * ∑ i ∈ Finset.range k, f ε h (w i) (w (i + 1)) ^ q := by
    rw [hfval]
    have hsup : ∑ i ∈ Finset.range k, f ε h (w i) (w (i + 1)) ≤
        (k : ℝ≥0∞) * (Finset.range k).sup fun i => f ε h (w i) (w (i + 1)) := by
      have := Finset.sum_le_card_nsmul (Finset.range k) (fun i => f ε h (w i) (w (i + 1)))
        ((Finset.range k).sup fun i => f ε h (w i) (w (i + 1)))
        (fun i hi => Finset.le_sup (f := fun i => f ε h (w i) (w (i + 1))) hi)
      simpa [nsmul_eq_mul] using this
    calc f ε h X Y ^ q
        ≤ ((k : ℝ≥0∞) * (Finset.range k).sup fun i => f ε h (w i) (w (i + 1))) ^ q :=
          ENNReal.rpow_le_rpow ((hchain h).trans hsup) hq.le
      _ = (k : ℝ≥0∞) ^ q * ((Finset.range k).sup fun i => f ε h (w i) (w (i + 1))) ^ q :=
          ENNReal.mul_rpow_of_nonneg _ _ hq.le
      _ ≤ _ := by
          gcongr
          exact s11_finite_menu_power_le_sum _ _ hq
  have hmeas (u v : Space p.d) : Measurable fun h => f ε h u v :=
    measurable_const.mul (measurable_lfppDistanceIn p.ξ.1 p.ρ ε c.isOpen u v)
  calc ∫⁻ h, internalVal p ε {c} x y h ^ q ∂fieldLaw p
      ≤ ∫⁻ h, (k : ℝ≥0∞) ^ q *
          ∑ i ∈ Finset.range k, f ε h (w i) (w (i + 1)) ^ q ∂fieldLaw p := lintegral_mono hptw
    _ = (k : ℝ≥0∞) ^ q * ∑ i ∈ Finset.range k,
          ∫⁻ h, f ε h (w i) (w (i + 1)) ^ q ∂fieldLaw p := by
        rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => (hmeas _ _).pow_const q),
          lintegral_finsetSum _ fun i _ => (hmeas _ _).pow_const q]
    _ ≤ (k : ℝ≥0∞) ^ q * ∑ _i ∈ Finset.range k, b := by
        gcongr with i hi
        exact hlink i (Finset.mem_range.mp hi)

namespace S11LFPPCoupling

variable {ε : ℕ → Scale} {I2 : S11Prop112 p ε} {I8 : S11Prop82 p ε}
variable (C : S11LFPPCoupling p ε I2 I8)

/-- Index of the retained cube coordinate `(c, x, y)` (the polycube `{c}`). -/
abbrev iIdx (c : RationalCube p.d) (x y : Fin p.d → ℚ) : S11ScalarIndex p.d I8.Core :=
  .inr (.inr (.inr (.inl ({c}, x, y))))

/-- (12.1): every retained rational cube coordinate is finite almost surely. -/
theorem ae_cubeFin (I3 : S11InternalPointMomentLFPP p) (hε : Tendsto ε atTop smallScales) :
    ∀ᵐ ω ∂C.P, ∀ (c : RationalCube p.d) (x y : Fin p.d → ℚ),
      HigherDimLFPP.ratPt x ∈ c.openSet → HigherDimLFPP.ratPt y ∈ c.openSet →
        C.scalLim (iIdx c x y) ω < ∞ := by
  have hall : ∀ t : RationalCube p.d × (Fin p.d → ℚ) × (Fin p.d → ℚ), ∀ᵐ ω ∂C.P,
      HigherDimLFPP.ratPt t.2.1 ∈ t.1.openSet → HigherDimLFPP.ratPt t.2.2 ∈ t.1.openSet →
        C.scalLim (iIdx t.1 t.2.1 t.2.2) ω < ∞ := by
    rintro ⟨c, x, y⟩
    by_cases hx : HigherDimLFPP.ratPt x ∈ c.openSet
    · by_cases hy : HigherDimLFPP.ratPt y ∈ c.openSet
      · obtain ⟨q, hq, K, hK, hev⟩ := cube_moment_rational I3 c x y hx hy
        have h := s11_retained_scalar_finite C.P (fun k => C.scal k (iIdx c x y)) (C.scalLim _)
          (fun k => C.measurable_scal k _) (C.measurable_scalLim _)
          (C.conv.mono fun _ h => h (.inr (.inl (iIdx c x y)))) hq hK (by
            filter_upwards [(C.tendsto_cutoff hε).eventually hev] with k hk
            rw [C.lintegral_scal k _ (ENNReal.continuous_rpow_const.measurable)]
            exact hk)
        exact h.mono fun _ h _ _ => h
      · exact Eventually.of_forall fun _ _ h => (hy h).elim
    · exact Eventually.of_forall fun _ h => (hx h).elim
  filter_upwards [ae_all_iff.mpr hall] with ω hω c x y hx hy
  exact hω (c, x, y) hx hy

/-- The good event of round 2 together with finiteness of every retained cube coordinate. -/
def CubeGood (k₀ : ℕ) (ω : C.Ω) : Prop :=
  C.Good k₀ ω ∧ ∀ (c : RationalCube p.d) (x y : Fin p.d → ℚ),
    HigherDimLFPP.ratPt x ∈ c.openSet → HigherDimLFPP.ratPt y ∈ c.openSet →
      C.scalLim (iIdx c x y) ω < ∞

theorem ae_cubeGood (hQ : 0 < Q p) (hε : Tendsto ε atTop smallScales)
    (I1 : S11NormalizerRatioLFPP p) (I2c : S11InverseCrossingLFPP p)
    (I3 : S11InternalPointMomentLFPP p) : ∃ k₀ : ℕ, ∀ᵐ ω ∂C.P, C.CubeGood k₀ ω := by
  obtain ⟨k₀, hk₀⟩ := C.ae_good hQ hε I1 I2c (pointMoment_of_internal I3)
  exact ⟨k₀, by filter_upwards [hk₀, C.ae_cubeFin I3 hε] with ω h1 h2; exact ⟨h1, h2⟩⟩

/-- SV-11.1/SV-11.2: the realization of the actual coupling keeps finite rational cube
coordinates, i.e. `FiniteRationalCubeCoordinateInput` holds for its prelimit metrics. -/
theorem cubeCoordinates (k₀ : ℕ) (ω : C.Ω) (hω : C.CubeGood k₀ ω) :
    FiniteRationalCubeCoordinateInput (C.realizationAt k₀ ω hω.1).Dext := by
  intro c x y hx hy
  refine ⟨C.scalLim (iIdx c x y) ω, hω.2 c x y hx hy, ?_⟩
  refine (hω.1.2.1 (.inr (.inl (iIdx c x y)))).congr fun k => ?_
  change C.scal k (iIdx c x y) ω = (contExtMetric (prelimitMetric p (ε (C.φ k)) (C.hk k ω))).internal
    c.openSet (⟨HigherDimLFPP.ratPt x, hx⟩, ⟨HigherDimLFPP.ratPt y, hy⟩)
  rw [C.scal_eq_of_graph hω.1.1 k, prelimit_internal_eq_internalVal]
  rfl

end S11LFPPCoupling

/-- §§12.1–12.4 for the actual LFPP with the retained rational cube coordinates: the round-2
construction, now from (12.1) in its source form, plus `FiniteRationalCubeCoordinateInput` for the
realization's prelimit metrics. -/
theorem s11_lfpp_construction_cubes {ε : ℕ → Scale} (hQ : 0 < Q p)
    (hε : Tendsto ε atTop smallScales) (I1 : S11NormalizerRatioLFPP p)
    (I2c : S11InverseCrossingLFPP p) (I3 : S11InternalPointMomentLFPP p)
    (I2 : S11Prop112 p ε) (I8 : S11Prop82 p ε) :
    ∃ (C : S11LFPPCoupling p ε I2 I8) (k₀ : ℕ),
      (∀ k, Measurable (C.hk k) ∧ C.P.map (C.hk k) = fieldLaw p) ∧
      Measurable C.hlim ∧ C.P.map C.hlim = fieldLaw p ∧ Measurable C.epiLim ∧
      ∀ᵐ ω ∂C.P, ∃ hω : C.CubeGood k₀ ω,
        (∀ k, (C.realizationAt k₀ ω hω.1).Dn k = prelimitMetric p (ε (C.φ k)) (C.hk k ω)) ∧
        (∀ z, (C.realizationAt k₀ ω hω.1).metric (by have := p.dimension; omega) z =
          C.epiLim ω z) ∧
        FiniteRationalCubeCoordinateInput (C.realizationAt k₀ ω hω.1).Dext ∧
        ∀ c : I8.Core,
          B_PrelimitCoreNetworkInput (C.realizationAt k₀ ω hω.1).Dext (I8.Ipre c) (I8.Opre c)
            (I8.K c) (fun k => I8.α c (C.φ k)) (fun k => C.scal k (S11LFPPCoupling.cIdx c) ω) := by
  obtain ⟨C⟩ := exists_lfppCoupling I2 I8
  obtain ⟨k₀, hk₀⟩ := C.ae_cubeGood hQ hε I1 I2c I3
  refine ⟨C, k₀, fun k => ⟨C.measurable_hk k, C.hk_law k⟩, C.measurable_hlim, C.hlim_law,
    C.measurable_epiLim, ?_⟩
  filter_upwards [hk₀] with ω hω
  exact ⟨hω, fun k => rfl, C.realizationAt_metric k₀ ω hω.1 _, C.cubeCoordinates k₀ ω hω,
    fun c => C.realizationAt_core k₀ ω hω.1 c⟩

end PositiveQMetric.S11

#print axioms PositiveQMetric.S11.pointMoment_of_internal
#print axioms PositiveQMetric.S11.prelimit_internal_eq_internalVal
#print axioms PositiveQMetric.S11.cube_moment_rational
#print axioms PositiveQMetric.S11.S11LFPPCoupling.cubeCoordinates
#print axioms PositiveQMetric.S11.s11_lfpp_construction_cubes
