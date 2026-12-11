import PositiveQMetric.Field.FineSphere
import PositiveQMetric.Field.Geometry
import PositiveQMetric.Field.FineLocal
import PositiveQMetric.Field.CoarseSmooth
import PositiveQMetric.Appendix.A12Field
import PositiveQMetric.S01.FineVectors
import PositiveQMetric.S01.FieldLaw

/-!
# The source field (2.1)–(2.3) and Lemma 2.1

SV-01.6–SV-01.11; paper §2, text lines 192–247 (PDF pp. 5–6): the fine
distribution `H_{0,∞}`, the anchored large-scale field `g` of (2.2), the
sphere-pinned field `h` of (2.3), covariance (2.4), the spherical pairing and
its joint Gaussian tail, and the law statements (2.5).

All constructions are F-0's (`PositiveQMetric/Field/`), for an arbitrary
admissible kernel and an arbitrary white noise on an arbitrary probability
space. This module adds: fine versions at every positive cutoff, almost-sure
uniqueness through A.1's countable determining coordinates, the joint
construction with an everywhere smooth `g`, and the source-facing forms of
SV-01.6–.11. No conclusion is assumed.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open HigherDimLQGMetric

namespace PositiveQMetric.S01

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}

/-- A continuous version of the point-anchored white-noise field at any cutoff. -/
theorem exists_wnsPt_version (hW : IsWhiteNoise P W) (K : NoiseKernel d) (b : Scale) :
    ∃ Y : Space d → Ω → ℝ, (∀ ω, Continuous fun x => Y x ω) ∧ (∀ x, Measurable (Y x)) ∧
      ∀ x, Y x =ᵐ[P] W (KernelBand.wnsPt K b.1 x) := by
  obtain ⟨L, hL0, hL⟩ := exists_norm_coarseVector_sub_sq_le K
  have hb2 : 0 < b.1 ^ 2 := pow_pos b.2 2
  refine HigherDimLQGMetric.wns_exists_version hW (c := L / b.1 ^ 2)
    (div_nonneg hL0 hb2.le) fun x y => ?_
  have he : KernelBand.wnsPt K b.1 x - KernelBand.wnsPt K b.1 y =
      coarseVector K b x - coarseVector K b y := by
    rw [← KernelBand.wnsPt_sub_origin K b x, ← KernelBand.wnsPt_sub_origin K b y]
    abel
  rw [he]
  calc _ ≤ L * ‖x - y‖ ^ 2 / b.1 ^ 2 := hL b x y
    _ = L / b.1 ^ 2 * ‖x - y‖ ^ 2 := by ring

/-- SV-01.6, existence: for every positive cutoff `b` the literal fine scale integral
`∫_0^b ∫ u^{-(d+1)/2} K((x-y)/u) φ(x) dx W(dy,du)` has a version which is a genuine
measurable random distribution on the given white-noise space. -/
theorem exists_fineVersion [NeZero d] (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (b : Scale) : ∃ F : Ω → Distribution d, IsFineVersion P W K b F := by
  obtain ⟨H, hH, hp⟩ := exists_smoothPinned_realization hW K
  obtain ⟨Y, hYc, hYm, hYW⟩ := exists_wnsPt_version hW K b
  refine ⟨fun ω => H ω - ofCont ⟨fun x => Y x ω, hYc ω⟩,
    wns_measurable_sub_ofCont hH hYc hYm, fun φ => ?_⟩
  rw [fineVector_eq_wnsFine]
  exact KernelBand.ae_fine_apply K hW hp b hYc hYm hYW φ

/-- SV-01.6, consistent determining coordinates: two fine versions agree as random
distributions on one probability-one event (A.1's countable coordinates). -/
theorem fineVersion_ae_eq [NeZero d] {K : NoiseKernel d} {b : Scale}
    {F F' : Ω → Distribution d} (hF : IsFineVersion P W K b F)
    (hF' : IsFineVersion P W K b F') : ∀ᵐ ω ∂P, F ω = F' ω := by
  have h : ∀ᵐ ω ∂P, ∀ j : ℕ × ℕ, F ω (distGen ⊤ j) = F' ω (distGen ⊤ j) :=
    ae_all_iff.2 fun j => (hF.ae_pairing _).trans (hF'.ae_pairing _).symm
  filter_upwards [h] with ω hω
  exact Appendix.lemmaA1_retain_entire_field ⊤ (fun _ => F ω) (fun _ => F' ω) univ
    (fun _ _ => hω) ω (mem_univ ω)

/-- SV-01.6, localization: a test pairing of a fine version below `b` is measurable for the
completed white noise in `(0,b] × (U + B(0,R b))`, where `K` vanishes off `B(0,R)`. -/
theorem fineVersion_local [NeZero d] {K : NoiseKernel d} {b : Scale} {F : Ω → Distribution d}
    (hF : IsFineVersion P W K b F) {R : ℝ} (hR : ∀ v, R ≤ ‖v‖ → K.1 v = 0)
    (φ : Test d) {U : Set (Space d)} (hφ : tsupport (φ : Space d → ℝ) ⊆ U) :
    Measurable[HigherDimLQGMetric.wnsSigma P W (noiseNeighborhood U (R * b.1)) b.1]
      (fun ω => F ω φ) :=
  hF.measurable_pairing_local hR φ hφ

/-- SV-01.6, independence: the whole fine distribution below a positive cutoff `r` is
independent of the whole sharp band field between `r` and `1`. -/
theorem fineVersion_indep_band [NeZero d] (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    (r : Scale) {F : Ω → Distribution d} (hF : IsFineVersion P W K r F) :
    IndepFun (fun ω (φ : Test d) => F ω φ)
      (fun ω (x : Space d) => bandIntegral W K r ⟨1, zero_lt_one⟩ x ω) P := by
  apply hW.indepFun_of_ae_eq (fineVector K r) (fun x => bandVector K r ⟨1, zero_lt_one⟩ x)
  · intro φ x
    rw [fineVector_eq_wnsFine, KernelBand.wnsFine, bandVector_eq_bandVec,
      ← HigherDimLFPP.bandVecM_dirac_zero r.1 1 x]
    apply HigherDimLFPP.inner_bandVecM_eq_zero_of_disjoint
    exact disjoint_left.mpr fun s hs hs' => (not_lt_of_ge hs.2.le) hs'.1
  · exact hF.ae_pairing
  · intro x
    exact Filter.EventuallyEq.rfl

/-- SV-01.6 in the source's form at cutoff one: the fine integrand of every test is the
literal square-integrable `v_φ`, and the realization exists, is unique and is local. -/
theorem sv01_6_fineField [NeZero d] (hW : IsWhiteNoise P W)
    (K : NoiseKernel d) :
    (∀ φ : Test d, MemLp (KernelBand.wnsFn K (Ioo 0 1) φ) 2 volume) ∧
    (∀ φ : Test d, (fineVector K ⟨1, zero_lt_one⟩ φ : ℝ × Space d → ℝ) =ᵐ[volume]
      (fun p => (Ioo (0 : ℝ) 1).indicator
        (fun u => u ^ (-((d : ℝ) + 1) / 2) * ∫ x, φ x * K.1 (u⁻¹ • (x - p.2))) p.1)) ∧
    (∃ F : Ω → Distribution d, IsFineVersion P W K ⟨1, zero_lt_one⟩ F) ∧
    (∀ F F' : Ω → Distribution d, IsFineVersion P W K ⟨1, zero_lt_one⟩ F →
      IsFineVersion P W K ⟨1, zero_lt_one⟩ F' → ∀ᵐ ω ∂P, F ω = F' ω) ∧
    (∀ r : Scale, ∀ F : Ω → Distribution d, IsFineVersion P W K r F →
      IndepFun (fun ω (φ : Test d) => F ω φ)
        (fun ω (x : Space d) => bandIntegral W K r ⟨1, zero_lt_one⟩ x ω) P) :=
  ⟨fun φ => fineIntegrand_memLp K ⟨1, zero_lt_one⟩ φ,
    fun φ => fineVector_source_formula K ⟨1, zero_lt_one⟩ φ,
    exists_fineVersion hW K _, fun _ _ hF hF' => fineVersion_ae_eq hF hF',
    fun r _ hF => fineVersion_indep_band hW K r hF⟩

/-- SV-01.7: the integrand of (2.2) at each point is the literal anchored kernel difference
on scales `u ≥ 1`, and the field has a version that is smooth for every sample, vanishes at
the origin almost surely, is jointly measurable, and has a Gaussian supremum tail on
every compact set. -/
theorem sv01_7_largeScaleCorrection (hW : IsWhiteNoise P W) (K : NoiseKernel d) :
    (∀ x : Space d, (coarseVector K ⟨1, zero_lt_one⟩ x : ℝ × Space d → ℝ) =ᵐ[volume]
      coarseRepresentative K ⟨1, zero_lt_one⟩ x) ∧
    ∃ g : Space d → Ω → ℝ, IsCoarseVersion P W K g ∧
      (∀ ω, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => g x ω)) ∧
      Measurable (Function.uncurry g) ∧ g 0 =ᵐ[P] 0 ∧
      ∀ V : Set (Space d), IsCompact V → ∃ (L r : ℝ), 0 ≤ L ∧ 0 ≤ r ∧ ∀ t : ℝ, 0 ≤ t →
        P {ω | ∃ x ∈ V, HigherDimLFPP.Osc.blockConst d L r + t < |g x ω|} ≤
          ENNReal.ofReal (2 * Real.exp (-t ^ 2 / (2 * (r ^ 2 * L)))) := by
  refine ⟨fun x => coeFn_coarseVector K _ x, ?_⟩
  obtain ⟨g, hg, hs⟩ := exists_smooth_coarseVersion hW K
  exact ⟨g, hg, hs, hg.measurable_uncurry, hg.ae_zero hW,
    fun V hV => hg.exists_compact_sup_tail hW hV⟩

/-- Replace the coarse part of a fine/coarse pair by another version without changing
their sum at any sample. -/
private theorem fineVersion_shift [NeZero d] {K : NoiseKernel d} {F : Ω → Distribution d}
    (hF : IsFineVersion P W K ⟨1, zero_lt_one⟩ F) {g g' : Ω → C(Space d, ℝ)}
    (hgm : Measurable g) (hg'm : Measurable g') (hgg' : ∀ᵐ ω ∂P, g ω = g' ω) :
    IsFineVersion P W K ⟨1, zero_lt_one⟩ (fun ω => F ω + ofCont (g ω - g' ω)) := by
  refine ⟨?_, fun φ => ?_⟩
  · have hm : Measurable fun ω => g' ω - g ω := by
      refine ContinuousMap.measurable_iff_eval.2 fun x => ?_
      exact ((ContinuousMap.measurable_iff_eval.1 hg'm) x).sub
        ((ContinuousMap.measurable_iff_eval.1 hgm) x)
    have he : (fun ω => F ω + ofCont (g ω - g' ω)) =
        fun ω => F ω - ofCont ⟨fun x => (g' ω - g ω) x, (g' ω - g ω).continuous⟩ := by
      funext ω
      have hneg : g ω - g' ω = -(g' ω - g ω) := by abel
      rw [hneg, ofCont_neg, ← sub_eq_add_neg]
      rfl
    rw [he]
    exact wns_measurable_sub_ofCont hF.measurable (fun ω => (g' ω - g ω).continuous)
      (fun x => (ContinuousMap.measurable_iff_eval.1 hm) x)
  · filter_upwards [hF.ae_pairing φ, hgg'] with ω h1 h2
    rw [h2, sub_self]
    simp only [ofCont_zero, add_zero]
    exact h1

/-- SV-01.6–SV-01.9 jointly: on the given white-noise space there are a fine random
distribution `F = H_{0,∞}` and an everywhere smooth version `g` of (2.2) such that `F + g`
has the source pairings and the sphere-pinned field `h = F + g − (F + g)(σ)` of (2.3) is a
normalized whole-space LGF with the unique normalized law. -/
theorem exists_sourceField (dim : Dimension) {W : WhiteNoiseIndex dim.1 → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel dim.1) :
    ∃ (F : Ω → Distribution dim.1) (g : Ω → C(Space dim.1, ℝ)),
      IsFineVersion P W K ⟨1, zero_lt_one⟩ F ∧ Measurable g ∧
      IsCoarseVersion P W K (fun x ω => g ω x) ∧
      (∀ ω, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g ω)) ∧
      IsPrePinnedVersion P W K (fineCoarseSum F g) ∧
      IsNormalizedLGF (spherePinnedField F g) P ∧
      P.map (spherePinnedField F g) = wholeSpaceLaw dim := by
  have hd2 : 2 ≤ dim.1 := by have := dim.2; omega
  obtain ⟨F₀, g₀, hF₀, hg₀m, hg₀, hp₀, hh₀⟩ := exists_source_field hd2 hW K
  obtain ⟨g₁, hg₁, hs⟩ := exists_smooth_coarseVersion hW K
  let g : Ω → C(Space dim.1, ℝ) := fun ω => ⟨fun x => g₁ x ω, hg₁.continuous ω⟩
  have hgm : Measurable g := ContinuousMap.measurable_iff_eval.2 hg₁.measurable
  have hgg : ∀ᵐ ω ∂P, g₀ ω = g ω := by
    filter_upwards [hg₀.ae_eq_forall hg₁] with ω hω
    ext x
    exact hω x
  let F : Ω → Distribution dim.1 := fun ω => F₀ ω + ofCont (g₀ ω - g ω)
  have hsum : fineCoarseSum F g = fineCoarseSum F₀ g₀ := by
    funext ω
    change F₀ ω + ofCont (g₀ ω - g ω) + ofCont (g ω) = F₀ ω + ofCont (g₀ ω)
    rw [add_assoc, ← ofCont_add, sub_add_cancel]
  have hpin : spherePinnedField F g = spherePinnedField F₀ g₀ := by
    funext ω
    simp only [spherePinnedField, hsum]
  refine ⟨F, g, fineVersion_shift hF₀ hg₀m hgm hgg, hgm, hg₁, fun ω => hs ω, ?_, ?_, ?_⟩
  · rw [hsum]; exact hp₀
  · rw [hpin]; exact hh₀
  · rw [hpin]; exact spherePinnedField_law dim hW hp₀

/-- SV-01.8: the unpinned sum `Y = F + g` is a whole-space LGF: its zero-mass test pairings
are centered jointly Gaussian with covariance `logCovRd` (2.4); adding any random scalar
leaves every zero-mass coordinate unchanged. -/
theorem sv01_8_unpinned_covariance [NeZero d] {K : NoiseKernel d} {Y : Ω → Distribution d}
    (hW : IsWhiteNoise P W) (hY : IsPrePinnedVersion P W K Y) :
    IsWholeSpaceLGF Y P ∧
      ∀ (c : Ω → ℝ) (φ : TestRd0 d) (ω : Ω), addConst (Y ω) (c ω) φ.1 = Y ω φ.1 :=
  ⟨hY.isWholeSpaceLGF hW, fun c φ ω => addConst_apply_testRd0 (Y ω) (c ω) φ⟩

/-- SV-01.9: the spherical pairing of `Y = F + g` exists as an almost-sure limit of smooth
sphere averages, is centered Gaussian with finite second moment; the pinned field has zero
unit-sphere average almost surely and is a normalized LGF. -/
theorem sv01_9_spherePinning (dim : Dimension) {W : WhiteNoiseIndex dim.1 → Ω → ℝ}
    {K : NoiseKernel dim.1} {F : Ω → Distribution dim.1} {g : Ω → C(Space dim.1, ℝ)}
    (hW : IsWhiteNoise P W) (hY : IsPrePinnedVersion P W K (fineCoarseSum F g)) :
    (∀ᵐ ω ∂P, Tendsto (sphereAvgSeq (fineCoarseSum F g ω) 1 0) atTop
      (𝓝 (sphereAvg (fineCoarseSum F g ω) 1 0))) ∧
    HasGaussianLaw (fun ω => sphereAvg (fineCoarseSum F g ω) 1 0) P ∧
    (∫ ω, sphereAvg (fineCoarseSum F g ω) 1 0 ∂P) = 0 ∧
    MemLp (fun ω => sphereAvg (fineCoarseSum F g ω) 1 0) 2 P ∧
    (∀ᵐ ω ∂P, sphereAvg (spherePinnedField F g ω) 1 0 = 0) ∧
    IsNormalizedLGF (spherePinnedField F g) P := by
  have hd2 : 2 ≤ dim.1 := by have := dim.2; omega
  have hs := hY.isWholeSpaceLGF hW
  have hnorm : IsNormalizedLGF (spherePinnedField F g) P :=
    hs.isNormalizedLGF_normalize (by omega)
      (hs.ae_exists_tendsto_sphereAvgSeq hd2 zero_lt_one 0)
  obtain ⟨h1, h2, h3, h4⟩ := hY.sphere_pairing hW hd2 ⟨1, zero_lt_one⟩ 0
  exact ⟨h1, h2, h3, h4, hnorm.2, hnorm⟩

/-- SV-01.10 for the constructed field: its law is the unique normalized law, so the affine
law identity and both variance estimates (2.5) of `FieldLaw` apply to it. -/
theorem sv01_10_sourceField_law (dim : Dimension) {W : WhiteNoiseIndex dim.1 → Ω → ℝ}
    {K : NoiseKernel dim.1} {F : Ω → Distribution dim.1} {g : Ω → C(Space dim.1, ℝ)}
    (hW : IsWhiteNoise P W) (hY : IsPrePinnedVersion P W K (fineCoarseSum F g)) :
    P.map (spherePinnedField F g) = wholeSpaceLaw dim :=
  spherePinnedField_law dim hW hY

/-- The shifted Gaussian tail gives the source form `C exp(-c u²)` for all `u ≥ 0`. -/
theorem gaussianTail_of_shifted {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → ℝ) {A v : ℝ} (hv : 0 < v)
    (htail : ∀ t : ℝ, 0 ≤ t → P {ω | A + 2 * t < X ω} ≤
      ENNReal.ofReal (4 * Real.exp (-t ^ 2 / (2 * v)))) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ u : ℝ, 0 ≤ u →
      P {ω | u < X ω} ≤ ENNReal.ofReal (C * Real.exp (-c * u ^ 2)) := by
  set c : ℝ := 1 / (32 * v) with hc
  have hc0 : 0 < c := by positivity
  refine ⟨c, max 4 (Real.exp (c * (2 * A) ^ 2)), hc0, by positivity, fun u hu => ?_⟩
  by_cases hbig : 2 * A ≤ u
  · have ht : 0 ≤ (u - A) / 2 := by linarith
    have hsub : {ω | u < X ω} = {ω | A + 2 * ((u - A) / 2) < X ω} := by
      ext ω; simp only [Set.mem_setOf]; constructor <;> intro h <;> linarith
    rw [hsub]
    refine (htail _ ht).trans (ENNReal.ofReal_le_ofReal ?_)
    have hu4 : u / 4 ≤ (u - A) / 2 := by linarith
    have hsq : (u / 4) ^ 2 ≤ ((u - A) / 2) ^ 2 := pow_le_pow_left₀ (by linarith) hu4 2
    have key : c * u ^ 2 ≤ ((u - A) / 2) ^ 2 / (2 * v) := by
      rw [hc, show 1 / (32 * v) * u ^ 2 = (u / 4) ^ 2 / (2 * v) by field_simp; ring]
      gcongr
    have hexp : Real.exp (-((u - A) / 2) ^ 2 / (2 * v)) ≤ Real.exp (-c * u ^ 2) := by
      apply Real.exp_le_exp.mpr
      rw [neg_div, neg_mul]
      exact neg_le_neg key
    calc 4 * Real.exp (-((u - A) / 2) ^ 2 / (2 * v)) ≤ 4 * Real.exp (-c * u ^ 2) :=
          mul_le_mul_of_nonneg_left hexp (by norm_num)
      _ ≤ max 4 (Real.exp (c * (2 * A) ^ 2)) * Real.exp (-c * u ^ 2) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · push Not at hbig
    refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have hsq : u ^ 2 ≤ (2 * A) ^ 2 := pow_le_pow_left₀ hu hbig.le 2
    calc (1 : ℝ) = Real.exp (c * (2 * A) ^ 2) * Real.exp (-c * (2 * A) ^ 2) := by
          rw [← Real.exp_add]; simp
      _ ≤ Real.exp (c * (2 * A) ^ 2) * Real.exp (-c * u ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          apply Real.exp_le_exp.mpr
          nlinarith
      _ ≤ max 4 (Real.exp (c * (2 * A) ^ 2)) * Real.exp (-c * u ^ 2) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-- SV-01.11: on every deterministic compact `V`, the supremum of `|g|` on `V` plus the
absolute spherical pairing `|(F+g)(σ)|` has a Gaussian upper tail `C exp(-c u²)`. The
actual coupling is kept; the empty compact set has supremum zero. -/
theorem sv01_11_correction_gaussianTail [NeZero d] (hd : 2 ≤ d) {K : NoiseKernel d}
    {F : Ω → Distribution d} {g : Ω → C(Space d, ℝ)}
    (hW : IsWhiteNoise P W) (hY : IsPrePinnedVersion P W K (fineCoarseSum F g))
    (hg : IsCoarseVersion P W K (fun x ω => g ω x))
    {V : Set (Space d)} (hV : IsCompact V) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ u : ℝ, 0 ≤ u →
      P {ω | u < compactCoarseSup (fun x ω => g ω x) hg.continuous V hV ω +
        |sphereAvg (fineCoarseSum F g ω) 1 0|} ≤
        ENNReal.ofReal (C * Real.exp (-c * u ^ 2)) := by
  have := hW.isProbabilityMeasure
  obtain ⟨A, v, _hA, hv, htail⟩ := hY.joint_coarse_sphere_tail hW hd hg hV
  exact gaussianTail_of_shifted P _ hv htail

/-- The compact supremum used in SV-01.11 is the supremum of `|g|` on `V` (zero for empty `V`). -/
theorem compactCoarseSup_eq_sSup {K : NoiseKernel d} {g : Ω → C(Space d, ℝ)}
    (hg : IsCoarseVersion P W K (fun x ω => g ω x)) {V : Set (Space d)} (hV : IsCompact V)
    (ω : Ω) :
    compactCoarseSup (fun x ω => g ω x) hg.continuous V hV ω =
      sSup ((fun x => |g ω x|) '' V) := by
  letI : CompactSpace V := isCompact_iff_compactSpace.mp hV
  rw [compactCoarseSup, ContinuousMap.norm_eq_iSup_norm]
  rw [sSup_image']
  rfl

#print axioms exists_fineVersion
#print axioms fineVersion_ae_eq
#print axioms fineVersion_indep_band
#print axioms sv01_6_fineField
#print axioms sv01_7_largeScaleCorrection
#print axioms exists_sourceField
#print axioms sv01_8_unpinned_covariance
#print axioms sv01_9_spherePinning
#print axioms sv01_10_sourceField_law
#print axioms sv01_11_correction_gaussianTail
#print axioms compactCoarseSup_eq_sSup

end PositiveQMetric.S01
