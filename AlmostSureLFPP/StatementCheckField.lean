import AlmostSureLFPP.StatementCutoffs
import HigherDimLQGMetric.Frozen.NormLGFLawSpec
import HigherDimLQGMetric.LGF.Normalized

/-!
# Tests of the field, the cutoff `h ∗ ϱ_ε`, the distance and the medians

* `continuous_mollify_joint`: for EVERY distribution `(h ∗ ϱ_ε)(x)` is continuous in `(ε, x) ∈ (0,∞) × ℝ^d`.
* `nonempty_mollifier`, `exists_isNormalizedLGF`, `map_eq_normLGFLaw`: the pinned field exists, and its law is `normLGFLaw d`.
* `lfppDist_eq_polygonal`: polygonal paths give the same distance.
* `mem_boundary_iff`: `lsph 0 r` is the topological boundary `∂C_r`.
* `medianNormalizer_pos`, `ofReal_medianNormalizer`: for each allowed normalizer the median is in `(0,∞)`; `aEps_pos`, `ofReal_aEps`, `aEps_eq`: `a_ε`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Filter Topology Set
open PositiveQMetric NonposCharge
open HigherDimLQGMetric (normLGFLaw IsNormalizedLGF addFun)
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ (lsph)
open scoped ENNReal

namespace AlmostSureLFPP.ST

variable {d : ℕ}

/-! ### Joint continuity of `h ∗ ϱ_ε` -/

/-- The derivatives in `y` of a jointly smooth function are jointly continuous. -/
theorem continuous_iteratedFDeriv_snd {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {Ψ : E → F → ℝ}
    (hΨ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry Ψ)) (i : ℕ) : Continuous fun p : E × F => iteratedFDeriv ℝ i (Ψ p.1) p.2 := by
  let ι : F →L[ℝ] E × F := ContinuousLinearMap.inr ℝ E F
  have key : ∀ p : E × F, iteratedFDeriv ℝ i (Ψ p.1) p.2 = (iteratedFDeriv ℝ i (Function.uncurry Ψ) p).compContinuousLinearMap fun _ => ι := by
    intro p
    have h1 : Ψ p.1 = (fun w => Function.uncurry Ψ (w + (p.1, 0))) ∘ ι := by funext y; simp [ι]
    have hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun w => Function.uncurry Ψ (w + (p.1, 0)) := hΨ.comp (contDiff_id.add contDiff_const)
    rw [h1, ι.iteratedFDeriv_comp_right hg _ (by exact_mod_cast le_top), iteratedFDeriv_comp_add_right]
    congr 2
    simp [ι]
  simp_rw [key]
  let L := ContinuousMultilinearMap.compContinuousLinearMapL (𝕜 := ℝ) (E := fun _ : Fin i => F) (E₁ := fun _ : Fin i => E × F) (F := ℝ) (fun _ => ι)
  exact L.continuous.comp (hΨ.continuous_iteratedFDeriv (by exact_mod_cast le_top))

/-- `(s, x) ↦ ϱ_{e^s}(x - ·)` is continuous into the test functions. -/
theorem continuous_mollifierTest_exp (ϱ : Mollifier d) : Continuous fun p : ℝ × Space d => mollifierTest ϱ ⟨Real.exp p.1, Real.exp_pos _⟩ p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨s₀, x₀⟩
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Space d)).1 ϱ.1.hasCompactSupport.isCompact.isBounded
  let S : Set (ℝ × Space d) := Iio (s₀ + 1) ×ˢ Metric.ball x₀ 1
  have hS : IsOpen S := isOpen_Iio.prod Metric.isOpen_ball
  have : LocallyCompactSpace S := hS.locallyCompactSpace
  let K : Compacts (Space d) := ⟨Metric.closedBall 0 (‖x₀‖ + 1 + Real.exp (s₀ + 1) * max R 0), isCompact_closedBall _ _⟩
  let Ψ : ℝ × Space d → Space d → ℝ := fun p y => (Real.exp p.1 ^ d)⁻¹ * ϱ.1 ((Real.exp p.1)⁻¹ • (p.2 - y))
  have hΨ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry Ψ) := by
    have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun q : (ℝ × Space d) × Space d => Real.exp q.1.1 := Real.contDiff_exp.comp (contDiff_fst.comp contDiff_fst)
    refine ((h1.pow d).inv fun q => (pow_pos (Real.exp_pos _) d).ne').mul (ϱ.1.contDiff.comp ?_)
    exact (h1.inv fun q => (Real.exp_pos _).ne').smul ((contDiff_snd.comp contDiff_fst).sub contDiff_snd)
  have hs : ∀ p : S, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Ψ p.1) := fun p => hΨ.comp (contDiff_const.prodMk contDiff_id)
  have hK : ∀ p : S, ∀ y ∉ (K : Set (Space d)), Ψ p.1 y = 0 := by
    rintro ⟨⟨s, x⟩, hsS, hxS⟩ y hy
    refine mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport fun hmem => hy ?_)
    have h1 : ‖(Real.exp s)⁻¹ • (x - y)‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hR hmem
    have he := Real.exp_pos s
    rw [norm_smul, norm_inv, Real.norm_of_nonneg he.le, inv_mul_le_iff₀ he] at h1
    have h2 : Real.exp s * R ≤ Real.exp (s₀ + 1) * max R 0 :=
      (mul_le_mul_of_nonneg_left (le_max_left R 0) he.le).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (le_of_lt hsS)) (le_max_right R 0))
    have h3 : ‖x - x₀‖ < 1 := by rw [← dist_eq_norm]; exact hxS
    have h4 : ‖y‖ ≤ ‖x₀‖ + ‖x - x₀‖ + ‖x - y‖ := by
      calc ‖y‖ = ‖x₀ + (x - x₀) - (x - y)‖ := by congr 1; abel
        _ ≤ ‖x₀ + (x - x₀)‖ + ‖x - y‖ := norm_sub_le _ _
        _ ≤ _ := by gcongr; exact norm_add_le _ _
    change y ∈ Metric.closedBall (0 : Space d) _
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith
  have hD : ∀ i : ℕ, Continuous fun p : S × Space d => iteratedFDeriv ℝ i (Ψ p.1.1) p.2 := fun i =>
    (continuous_iteratedFDeriv_snd hΨ i).comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hc := HigherDimLQGMetric.continuous_testFamK K (fun p : S => Ψ p.1) hs hK hD
  have hl : Continuous fun p : S => mollifierTest ϱ ⟨Real.exp p.1.1, Real.exp_pos _⟩ p.1.2 := by
    have he : (fun p : S => mollifierTest ϱ ⟨Real.exp p.1.1, Real.exp_pos _⟩ p.1.2) = HigherDimLQGMetric.ofSuppRd K ∘ HigherDimLQGMetric.testFamK K _ hs hK :=
      funext fun p => TestFunction.ext fun y => rfl
    rw [he]
    exact (HigherDimLQGMetric.ofSuppRd K).continuous.comp hc
  exact (continuousOn_iff_continuous_domRestrict.mpr hl).continuousAt (hS.mem_nhds ⟨lt_add_one s₀, Metric.mem_ball_self one_pos⟩)

/-- **"The version continuous in space and real depth" costs nothing for the compact convolution**: for every distribution `h`, `(ε, x) ↦ (h ∗ ϱ_ε)(x)` is continuous on `(0,∞) × ℝ^d`. -/
theorem continuous_mollify_joint (ϱ : Mollifier d) (h : Distribution d) : Continuous fun p : Scale × Space d => mollify ϱ p.1 h p.2 := by
  have h1 : Continuous fun p : Scale × Space d => (Real.log p.1.1, p.2) :=
    (continuous_iff_continuousAt.2 fun p => (Real.continuousAt_log p.1.2.ne').comp (continuous_subtype_val.comp continuous_fst).continuousAt).prodMk continuous_snd
  have h2 := h.continuous.comp ((continuous_mollifierTest_exp ϱ).comp h1)
  convert h2 using 2 with p
  have : (⟨Real.exp (Real.log p.1.1), Real.exp_pos _⟩ : Scale) = p.1 := Subtype.ext (Real.exp_log p.1.2)
  simp only [Function.comp_apply, this]; rfl

/-! ### The field -/

/-- Mollifiers exist in every dimension `d ≥ 1`: the square of a kernel of the library. -/
theorem nonempty_mollifier (hd : 1 ≤ d) : Nonempty (Mollifier d) := by
  obtain ⟨κ, hκ⟩ := (HigherDimLFPP.field_exists_impl d hd).1
  refine ⟨⟨⟨fun x => κ x ^ 2, hκ.contDiff.pow 2, hκ.hasCompactSupport.comp_left (g := fun t : ℝ => t ^ 2) (by simp), subset_univ _⟩, fun x => sq_nonneg _, fun x y h => ?_, hκ.integral_sq⟩⟩
  change κ x ^ 2 = κ y ^ 2
  rw [hκ.radial x y h]

/-- The pinned field exists in every dimension `d ≥ 2`. -/
theorem exists_isNormalizedLGF (hd : 2 ≤ d) : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (h : Ω → Distribution d), IsNormalizedLGF h P := by
  have h := HigherDimLQGMetric.normLGFLaw_spec d hd
  exact ⟨_, _, normLGFLaw d, h.1, id, h.2.1⟩

/-- Its law is `normLGFLaw d`, on every probability space. -/
theorem map_eq_normLGFLaw (hd : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Distribution d} (hh : IsNormalizedLGF h P) : P.map h = normLGFLaw d := by
  have H := HigherDimLQGMetric.normLGFLaw_spec d hd
  have := H.1
  have h1 := hh.map_eq (by omega) H.2.1 (hh.1.ae_exists_tendsto_sphereAvgSeq hd zero_lt_one 0) (H.2.1.1.ae_exists_tendsto_sphereAvgSeq hd zero_lt_one 0)
  rwa [Measure.map_id] at h1

/-- Adding the function `0` changes nothing, so `ConvergesAlmostSurely.perturbed` at `f = 0` speaks about `h` itself. -/
theorem mollify_addFun_zero (ϱ : Mollifier d) (ε : Scale) (h : Distribution d) : mollify ϱ ε (addFun h 0) = mollify ϱ ε h := by rw [HigherDimLQGMetric.addFun_zero]

/-! ### The distance -/

/-- **"The paths in this formula can be taken polygonal."** -/
theorem lfppDist_eq_polygonal (ψ : ℝ) {φ : Space d → ℝ} (hφ : Continuous φ) (x y : Space d) : lfppDist ψ φ (x, y) = plDist ψ φ x y := (plDist_eq ψ hφ x y).symm

theorem continuous_lfppDist (ψ : ℝ) {φ : Space d → ℝ} (hφ : Continuous φ) : Continuous (lfppDist ψ φ) := by
  have h : lfppDist ψ φ = fun p => plDist ψ φ p.1 p.2 := funext fun p => lfppDist_eq_polygonal ψ hφ p.1 p.2
  rw [h]; exact continuous_plDist ψ hφ

theorem lfppDist_pos (ψ : ℝ) {φ : Space d → ℝ} (hφ : Continuous φ) {x y : Space d} (h : x ≠ y) : 0 < lfppDist ψ φ (x, y) := by
  rw [lfppDist_eq_polygonal ψ hφ]; exact plDist_pos ψ hφ h

theorem lfppDist_lt_top (ψ : ℝ) {φ : Space d → ℝ} (hφ : Continuous φ) (p : Space d × Space d) : lfppDist ψ φ p < ∞ := by
  rw [← Prod.mk.eta (p := p), lfppDist_eq_polygonal ψ hφ]; exact plDist_lt_top ψ hφ _ _

/-- **`lsph 0 r = ∂C_r`** is the topological boundary of the closed cube `C_r`, `r > 0`. -/
theorem mem_boundary_iff {r : ℝ} (hr : 0 < r) : frontier (cbox (0 : Space d) r) = lsph 0 r := by
  have ho : IsOpen {x : Space d | ∀ i, |x i| < r} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
  ext x
  rw [(isCompact_cbox (0 : Space d) r).isClosed.frontier_eq, mem_lsph_iff]
  have e : ∀ (y : Space d) (i : Fin d), y i - (0 : Space d) i = y i := fun y i => sub_zero _
  simp only [e]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : ∀ i, |x i| ≤ r := fun i => by simpa only [e] using h1 i
    refine ⟨h1', ?_⟩
    by_contra h
    push Not at h
    refine h2 (mem_interior.2 ⟨_, fun y hy i => ?_, ho, fun i => (h1' i).lt_of_ne (h i)⟩)
    simpa only [e] using (hy i).le
  · rintro ⟨h1, i, hi⟩
    refine ⟨fun j => by simpa only [e] using h1 j, fun h2 => ?_⟩
    have h3 : Tendsto (fun s : ℝ => s • x) (𝓝[>] 1) (𝓝 x) := by
      have h : Tendsto (fun s : ℝ => s • x) (𝓝 1) (𝓝 ((1 : ℝ) • x)) := (continuous_id.smul continuous_const).tendsto 1
      rw [one_smul] at h; exact h.mono_left nhdsWithin_le_nhds
    obtain ⟨s, h4, h5⟩ := ((h3.eventually (mem_interior_iff_mem_nhds.1 h2)).and self_mem_nhdsWithin).exists
    have h6 : |(s • x) i| ≤ r := by simpa only [e] using h4 i
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, hi, abs_of_pos (zero_lt_one.trans h5)] at h6
    exact h6.not_gt (lt_mul_of_one_lt_left hr h5)

/-! ### The medians -/

section Median
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem lowerMed_mono {X Y : Ω → ℝ≥0∞} (h : ∀ ω, X ω ≤ Y ω) : lowerMed P X ≤ lowerMed P Y :=
  sInf_le_sInf fun _ hm => le_trans hm (measure_mono fun ω hω => (h ω).trans hω)

/-- The distance of two sets for a random continuous field is a random variable. -/
theorem measurable_setDist_lfppDist (ψ : ℝ) (A B : Set (Space d)) : Measurable fun φ : C(Space d, ℝ) => setDist (lfppDist ψ φ) A B := by
  obtain ⟨t, hts, htc, hst⟩ := (IsSeparable.of_separableSpace (A ×ˢ B)).exists_countable_dense_subset
  have h : ∀ φ : C(Space d, ℝ), setDist (lfppDist ψ φ) A B = ⨅ p ∈ t, lfppDist ψ φ p := fun φ => by
    rw [setDist_eq_iInf_prod]
    refine le_antisymm (le_iInf₂ fun p hp => iInf₂_le p (hts hp)) (le_iInf₂ fun p hp => ?_)
    have hcl : IsClosed {q : Space d × Space d | ⨅ p ∈ t, lfppDist ψ φ p ≤ lfppDist ψ φ q} := isClosed_le continuous_const (continuous_lfppDist ψ φ.continuous)
    exact closure_minimal (fun q hq => iInf₂_le (f := fun p (_ : p ∈ t) => lfppDist ψ φ p) q hq) hcl (hst hp)
  simp only [h]
  refine Measurable.biInf t htc fun p _ => ?_
  have h2 : (fun φ : C(Space d, ℝ) => lfppDist ψ φ p) = fun φ : C(Space d, ℝ) => ENNReal.ofReal (HigherDimLFPP.lfppDistOn ψ φ univ p.1 p.2) :=
    funext fun φ => (lfppDist_eq_polygonal ψ φ.continuous p.1 p.2).trans (plDist_eq_ofReal ψ φ.continuous p.1 p.2)
  rw [h2]
  exact (HigherDimLFPP.measurable_lfppDistOn_continuousMap isOpen_univ ψ p.1 p.2).ennreal_ofReal

theorem setDist_lfppDist_pos (ψ : ℝ) {φ : Space d → ℝ} (hφ : Continuous φ) {A B : Set (Space d)} (hA : IsCompact A) (hB : IsCompact B) (hA' : A.Nonempty) (hB' : B.Nonempty)
    (h : Disjoint A B) : 0 < setDist (lfppDist ψ φ) A B := by
  obtain ⟨x, hx, y, hy, he⟩ := exists_setDist_eq (continuous_lfppDist ψ hφ).lowerSemicontinuous hA hB hA' hB'
  rw [he]
  exact lfppDist_pos ψ hφ fun hxy => Set.disjoint_left.1 h hx (hxy ▸ hy)

/-- The unit square and its left and right sides. -/
def unitSquare : Set (Space 2) := {z | ∀ i, z i ∈ Icc (0 : ℝ) 1}
def leftEdge : Set (Space 2) := {z | z 0 = 0 ∧ z 1 ∈ Icc (0 : ℝ) 1}
def rightEdge : Set (Space 2) := {z | z 0 = 1 ∧ z 1 ∈ Icc (0 : ℝ) 1}

theorem convex_unitSquare : Convex ℝ unitSquare := fun z hz w hw a b ha hb hab i => by
  have h := (convex_Icc (0 : ℝ) 1) (hz i) (hw i) ha hb hab
  simpa using h

theorem isCompact_unitSquare : IsCompact unitSquare := by
  refine (isCompact_cbox (0 : Space 2) 1).of_isClosed_subset ?_ fun z hz i => ?_
  · simp only [unitSquare, ofPred_forall]
    exact isClosed_iInter fun i => isClosed_Icc.preimage (by fun_prop)
  · have h := hz i
    change |z i - 0| ≤ 1
    rw [sub_zero, abs_of_nonneg h.1]; exact h.2

theorem isCompact_leftEdge : IsCompact leftEdge :=
  isCompact_unitSquare.of_isClosed_subset ((isClosed_eq (by fun_prop) continuous_const).inter (isClosed_Icc.preimage (by fun_prop))) fun z hz i => by
    fin_cases i
    · change z 0 ∈ _; rw [hz.1]; exact ⟨le_rfl, zero_le_one⟩
    · exact hz.2

theorem isCompact_rightEdge : IsCompact rightEdge :=
  isCompact_unitSquare.of_isClosed_subset ((isClosed_eq (by fun_prop) continuous_const).inter (isClosed_Icc.preimage (by fun_prop))) fun z hz i => by
    fin_cases i
    · change z 0 ∈ _; rw [hz.1]; exact ⟨zero_le_one, le_rfl⟩
    · exact hz.2

/-- **Every allowed normalizer is finite and bounded below by the distance of two disjoint compact sets**, for every continuous field. -/
theorem normalizer_bounds (hd : 0 < d) {q : ℝ} {N : InternalDist d → ℝ≥0∞} (hN : IsNormalizer q N) : ∃ A B : Set (Space d), IsCompact A ∧ IsCompact B ∧ A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
    ∀ (ψ : ℝ) (φ : Space d → ℝ), Continuous φ → setDist (lfppDist ψ φ) A B ≤ N (weightedDistanceIn ψ φ) ∧ N (weightedDistanceIn ψ φ) < ∞ := by
  cases hN with
  | @shell _ a ha ha' =>
    have h1 := cbox_nonempty (d := d) ha.le
    have h2 := lsph_nonempty (d := d) hd (b := 2 * a) (by positivity)
    refine ⟨cbox 0 a, lsph 0 (2 * a), isCompact_cbox 0 a, isCompact_lsph 0 _, h1, h2, disjoint_cbox_lsph (by linarith), fun ψ φ hφ => ⟨le_rfl, ?_⟩⟩
    exact (iInf₂_le_of_le h1.some h1.some_mem (iInf₂_le h2.some h2.some_mem)).trans_lt (lfppDist_lt_top ψ hφ (h1.some, h2.some))
  | @point _ hq =>
    have hne : (0 : Space d) ≠ HigherDimLFPP.e₁ d := (HigherDimLFPP.e₁_ne_zero hd).symm
    refine ⟨{0}, {HigherDimLFPP.e₁ d}, isCompact_singleton, isCompact_singleton, singleton_nonempty _, singleton_nonempty _, disjoint_singleton.2 hne, fun ψ φ hφ => ⟨?_, ?_⟩⟩
    · simp only [setDist, iInf_singleton]
      exact weightedDistanceIn_anti ψ φ (subset_univ _) _ _
    · have hj : HigherDimLFPP.PcwJoined (obox (0 : Space d) 2) 0 (HigherDimLFPP.e₁ d) := by
        have h := HigherDimLFPP.pcwJoined_cube d
        have e : HigherDimLFPP.cube d = obox (0 : Space d) 2 := by
          ext z; exact forall_congr' fun i => by change |z i| < 2 ↔ |z i - 0| < 2; rw [sub_zero]
        rwa [e] at h
      change weightedDistanceIn ψ φ _ _ _ < ∞
      rw [weightedDistanceIn_eq_ofReal ψ hφ hj]; exact ENNReal.ofReal_lt_top
  | square =>
    have h0 : (0 : Space 2) ∈ leftEdge := ⟨rfl, ⟨le_rfl, zero_le_one⟩⟩
    have h1 : (EuclideanSpace.single 0 1 : Space 2) ∈ rightEdge := ⟨by simp, by simp⟩
    refine ⟨leftEdge, rightEdge, isCompact_leftEdge, isCompact_rightEdge, ⟨_, h0⟩, ⟨_, h1⟩, Set.disjoint_left.2 fun z hz hz' => zero_ne_one (hz.1.symm.trans hz'.1), fun ψ φ hφ => ⟨?_, ?_⟩⟩
    · exact iInf₂_mono fun x _ => iInf₂_mono fun y _ => weightedDistanceIn_anti ψ φ (subset_univ _) x y
    · refine (iInf₂_le_of_le _ h0 (iInf₂_le _ h1)).trans_lt ?_
      have hj : HigherDimLFPP.PcwJoined unitSquare 0 (EuclideanSpace.single 0 1) :=
        .of_convex convex_unitSquare (fun i => by simp) (fun i => by fin_cases i <;> simp)
      change weightedDistanceIn ψ φ unitSquare _ _ < ∞
      rw [weightedDistanceIn_eq_ofReal ψ hφ hj]; exact ENNReal.ofReal_lt_top

variable [IsProbabilityMeasure P]

/-- `toReal` in `medianNormalizer` loses nothing. -/
theorem ofReal_medianNormalizer (hd : 0 < d) {q : ℝ} {N : InternalDist d → ℝ≥0∞} (hN : IsNormalizer q N) (ψ : ℝ) (φ : Ω → C(Space d, ℝ)) :
    ENNReal.ofReal (medianNormalizer P ψ N fun ω => φ ω) = lowerMed P fun ω => N (weightedDistanceIn ψ (φ ω)) := by
  obtain ⟨A, B, -, -, -, -, -, h⟩ := normalizer_bounds hd hN
  exact ENNReal.ofReal_toReal (lowerMed_lt_top (ae_of_all _ fun ω => (h ψ _ (φ ω).continuous).2)).ne

/-- **The median normalizer is a positive real number**, for every allowed `N` and every random continuous field. -/
theorem medianNormalizer_pos (hd : 0 < d) {q : ℝ} {N : InternalDist d → ℝ≥0∞} (hN : IsNormalizer q N) (ψ : ℝ) {φ : Ω → C(Space d, ℝ)} (hφ : AEMeasurable φ P) :
    0 < medianNormalizer P ψ N fun ω => φ ω := by
  obtain ⟨A, B, hA, hB, hA', hB', hAB, h⟩ := normalizer_bounds hd hN
  refine ENNReal.toReal_pos (ne_of_gt ?_) (lowerMed_lt_top (ae_of_all _ fun ω => (h ψ _ (φ ω).continuous).2)).ne
  refine lt_of_lt_of_le ?_ (lowerMed_mono fun ω => (h ψ _ (φ ω).continuous).1)
  obtain ⟨Y, hY, he⟩ := hφ
  have he' : (fun ω => setDist (lfppDist ψ (φ ω)) A B) =ᵐ[P] fun ω => setDist (lfppDist ψ (Y ω)) A B := he.mono fun ω hω => by simp only [hω]
  rw [lowerMed_congr he']
  exact lowerMed_pos ((measurable_setDist_lfppDist ψ A B).comp hY) (ae_of_all _ fun ω => setDist_lfppDist_pos ψ (Y ω).continuous hA hB hA' hB' hAB)

end Median

/-- For the shell and the compact convolution the normalizer of Corollary 1.1 is `a_ε`. -/
theorem medianNormalizer_shell (ψ : ℝ) (ϱ : Mollifier d) (a : ℝ) (ε : Scale) : medianNormalizer (normLGFLaw d) ψ (shell a) (mollify ϱ ε) = aEps ψ ϱ a ε := rfl

/-- **`0 < a_ε`**. (The bound on `a` is that of the theorem; only `a > 0` matters.) -/
theorem aEps_pos (hd : 2 ≤ d) (ψ : ℝ) (ϱ : Mollifier d) {a : ℝ} (ha : 0 < a) (ha' : a < 1 / (100 * √d)) (ε : Scale) : 0 < aEps ψ ϱ a ε := by
  have := (HigherDimLQGMetric.normLGFLaw_spec d hd).1
  exact medianNormalizer_pos (P := normLGFLaw d) (φ := mollifiedField ϱ ε) (by omega) (q := 0) (.shell ha ha') ψ (measurable_mollifiedField ϱ ε).aemeasurable

/-- **`a_ε < ∞`**: `a_ε` is the median in `[0,∞]`. -/
theorem ofReal_aEps (hd : 2 ≤ d) (ψ : ℝ) (ϱ : Mollifier d) {a : ℝ} (ha : 0 < a) (ha' : a < 1 / (100 * √d)) (ε : Scale) :
    ENNReal.ofReal (aEps ψ ϱ a ε) = lowerMed (normLGFLaw d) fun h => crossT (lfppDist ψ (mollify ϱ ε h)) a (2 * a) := by
  have := (HigherDimLQGMetric.normLGFLaw_spec d hd).1
  exact ofReal_medianNormalizer (P := normLGFLaw d) (φ := mollifiedField ϱ ε) (by omega) (q := 0) (.shell ha ha') ψ

/-- `h ↦ T(D_h^ε)` is a Borel function on the space of distributions. -/
theorem measurable_crossT_lfppDist (ψ : ℝ) (ϱ : Mollifier d) (a : ℝ) (ε : Scale) : Measurable fun g : Distribution d => crossT (lfppDist ψ (mollify ϱ ε g)) a (2 * a) := by
  have h1 := measurable_setDist_lfppDist (d := d) ψ (cbox 0 a) (lsph 0 (2 * a))
  exact Measurable.comp (g := fun φ : C(Space d, ℝ) => setDist (lfppDist ψ φ) (cbox 0 a) (lsph 0 (2 * a))) (f := mollifiedField ϱ ε) h1 (measurable_mollifiedField ϱ ε)

/-- The median under the law of `h` is the median under `normLGFLaw d`. -/
theorem lowerMed_normLGFLaw (hd : 2 ≤ d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Distribution d} (hh : IsNormalizedLGF h P)
    {T : Distribution d → ℝ≥0∞} (hT : Measurable T) : lowerMed (normLGFLaw d) T = lowerMed P fun ω => T (h ω) := by
  have hm : ∀ m, normLGFLaw d {g | T g ≤ m} = P {ω | T (h ω) ≤ m} := fun m => by
    rw [← map_eq_normLGFLaw hd hh]; exact Measure.map_apply hh.1.measurable (hT measurableSet_Iic)
  unfold lowerMed
  simp only [hm]

/-- **`a_ε = Med T(D_h^ε)` for every pinned field `h`, on every probability space.** -/
theorem aEps_eq (hd : 2 ≤ d) (ψ : ℝ) (ϱ : Mollifier d) (a : ℝ) (ε : Scale) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Distribution d} (hh : IsNormalizedLGF h P) :
    aEps ψ ϱ a ε = (lowerMed P fun ω => crossT (lfppDist ψ (mollify ϱ ε (h ω))) a (2 * a)).toReal := by
  unfold aEps
  rw [lowerMed_normLGFLaw hd hh (measurable_crossT_lfppDist ψ ϱ a ε)]

end AlmostSureLFPP.ST
