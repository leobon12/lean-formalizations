import ParameterizedWalk.LInfty.Convergence
import ParameterizedWalk.Analysis.BallGreenPotential
import ParameterizedWalk.Analysis.GreenIdentity
import ParameterizedWalk.Analysis.Weyl
import ParameterizedWalk.Analysis.HolderLocal

/-!
# Interior regularity for bounded densities (blueprint W3, Thm 5.5 "Regularity"; W5 Cor 9.7.A)

`BoundedDensityRegularity` from Weyl's lemma for continuous weakly harmonic functions (`Analysis/Weyl.lean`, PW-WP5B):

* `integral_mul_neg_laplacian_eq_of_isWeakSolution`: a `C¹` weak solution with bounded densities solves
  `∫ u (-Δφ) = ∫ (f - b u) φ` for `φ ∈ C_c^∞(D)`;
* `isC1HolderOn_ball_of_isWeakSolution`: on a ball, `u = h + G_B(f - b u)` with `h` smooth (Weyl's lemma);
* `boundedDensityRegularity`: `C^{1,a}_loc` is local (`isC1HolderOn_of_locally`);
* `linftyConvergence_finiteTilings_proof : Theorem113Statement`.
-/

open Filter Topology Set MeasureTheory Metric
open scoped ENNReal NNReal ContDiff InnerProductSpace
open InnerProductSpace Laplacian

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ} {D : Set (Euc d)} {μ ν₁ ν₂ : Measure (Euc d)} {uC : Euc d → ℝ}

/-- The signed density in integrated form: `∫ φ dν₁ - ∫ φ dν₂ = ∫_D f φ`, for `φ` continuous with compact support in `D`. -/
theorem integral_sub_integral_eq_of_signedDensity {f : Euc d → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M)
    (hν : ∀ s, MeasurableSet s → Bornology.IsBounded s → (ν₁ s).toReal - (ν₂ s).toReal = ∫ x in s ∩ D, f x)
    (hD : MeasurableSet D) {φ : Euc d → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hν₁ : ν₁ (tsupport φ) < ⊤) (hν₂ : ν₂ (tsupport φ) < ⊤) :
    (∫ x, φ x ∂ν₁) - ∫ x, φ x ∂ν₂ = ∫ x in D, f x * φ x := by
  set K := tsupport φ with hK
  have hKc : IsCompact K := hφc
  have hKm : MeasurableSet K := hKc.measurableSet
  have hvolK : volume K < ⊤ := hKc.measure_lt_top
  have hfint : ∀ s : Set (Euc d), s ⊆ K → IntegrableOn f s := fun s hs => by
    refine Measure.integrableOn_of_bounded (M := M) (measure_mono hs |>.trans_lt hvolK).ne
      hf.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    simpa using hM x
  -- the two sides as measures
  set vD := (volume : Measure (Euc d)).restrict (K ∩ D) with hvD
  set p : Euc d → ℝ≥0∞ := fun x => ENNReal.ofReal (f x) with hp
  set n : Euc d → ℝ≥0∞ := fun x => ENNReal.ofReal (-f x) with hn
  have hpm : Measurable p := hf.ennreal_ofReal
  have hnm : Measurable n := hf.neg.ennreal_ofReal
  have hmeas : (ν₁.restrict K) + vD.withDensity n = (ν₂.restrict K) + vD.withDensity p := by
    refine Measure.ext fun s hs => ?_
    simp only [Measure.add_apply]
    rw [Measure.restrict_apply hs, Measure.restrict_apply hs, withDensity_apply _ hs, withDensity_apply _ hs,
      Measure.restrict_restrict hs]
    have ht : MeasurableSet (s ∩ K) := hs.inter hKm
    have hb : Bornology.IsBounded (s ∩ K) := hKc.isBounded.subset inter_subset_right
    have hid := hν _ ht hb
    have hset : s ∩ K ∩ D = s ∩ (K ∩ D) := inter_assoc _ _ _
    rw [hset] at hid
    have hsub : s ∩ (K ∩ D) ⊆ K := fun x hx => hx.2.1
    have hint := hfint _ hsub
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint] at hid
    have hν₁' : ν₁ (s ∩ K) ≠ ⊤ := ((measure_mono inter_subset_right).trans_lt hν₁).ne
    have hν₂' : ν₂ (s ∩ K) ≠ ⊤ := ((measure_mono inter_subset_right).trans_lt hν₂).ne
    have hpos : ∫⁻ x in s ∩ (K ∩ D), p x ≠ ⊤ := hint.lintegral_lt_top.ne
    have hneg : ∫⁻ x in s ∩ (K ∩ D), n x ≠ ⊤ := hint.neg.lintegral_lt_top.ne
    rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.2 ⟨hν₁', hneg⟩) (ENNReal.add_ne_top.2 ⟨hν₂', hpos⟩),
      ENNReal.toReal_add hν₁' hneg, ENNReal.toReal_add hν₂' hpos]
    linarith
  have hφK : ∀ m : Measure (Euc d), ∫ x, φ x ∂m = ∫ x in K, φ x ∂m := fun m =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => image_eq_zero_of_notMem_tsupport hx).symm
  have hφb : ∃ C, ∀ x, ‖φ x‖ ≤ C := hφ.bounded_above_of_compact_support hφc
  obtain ⟨C, hC⟩ := hφb
  have hint_of : ∀ m : Measure (Euc d), m K < ⊤ → Integrable φ (m.restrict K) := fun m hm => by
    have : IsFiniteMeasure (m.restrict K) := ⟨by rwa [Measure.restrict_apply_univ]⟩
    exact Integrable.of_bound hφ.aestronglyMeasurable C (Eventually.of_forall hC)
  -- integrating `φ` against the identity of measures
  have hvDfin : IsFiniteMeasure vD := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono inter_subset_left).trans_lt hvolK⟩
  have hfφ : Integrable (fun x => f x * φ x) vD := by
    refine Integrable.of_bound (hf.aestronglyMeasurable.mul hφ.aestronglyMeasurable) (M * C)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul (hM x) (hC x) (norm_nonneg _) ((abs_nonneg _).trans (hM x))
  have hposφ : Integrable (fun x => (p x).toReal * φ x) vD := by
    refine Integrable.of_bound ((hpm.ennreal_toReal.aestronglyMeasurable).mul hφ.aestronglyMeasurable) (M * C)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs, hp, ENNReal.toReal_ofReal', abs_of_nonneg (le_max_right _ _)]
    exact mul_le_mul (max_le ((le_abs_self _).trans (hM x)) ((abs_nonneg _).trans (hM x))) (hC x) (norm_nonneg _)
      ((abs_nonneg _).trans (hM x))
  have hnegφ : Integrable (fun x => (n x).toReal * φ x) vD := by
    refine Integrable.of_bound ((hnm.ennreal_toReal.aestronglyMeasurable).mul hφ.aestronglyMeasurable) (M * C)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs, hn, ENNReal.toReal_ofReal', abs_of_nonneg (le_max_right _ _)]
    exact mul_le_mul (max_le ((neg_le_abs _).trans (hM x)) ((abs_nonneg _).trans (hM x))) (hC x) (norm_nonneg _)
      ((abs_nonneg _).trans (hM x))
  have hwd : ∀ q : Euc d → ℝ≥0∞, Measurable q → (∀ x, q x < ⊤) →
      ∫ x, φ x ∂(vD.withDensity q) = ∫ x, (q x).toReal * φ x ∂vD := fun q hq hqt => by
    rw [integral_withDensity_eq_integral_toReal_smul hq (Eventually.of_forall hqt)]
    rfl
  have hpt : ∀ x, p x < ⊤ := fun _ => ENNReal.ofReal_lt_top
  have hnt : ∀ x, n x < ⊤ := fun _ => ENNReal.ofReal_lt_top
  have hintwd : ∀ q : Euc d → ℝ≥0∞, Measurable q → (∀ x, q x < ⊤) →
      Integrable (fun x => (q x).toReal * φ x) vD → Integrable φ (vD.withDensity q) := fun q hq hqt hi => by
    refine (integrable_withDensity_iff_integrable_smul' hq (Eventually.of_forall hqt)).2 ?_
    simpa [smul_eq_mul] using hi
  have hkey : ∫ x, φ x ∂((ν₁.restrict K) + vD.withDensity n) = ∫ x, φ x ∂((ν₂.restrict K) + vD.withDensity p) := by
    rw [hmeas]
  rw [integral_add_measure (hint_of ν₁ hν₁) (hintwd n hnm hnt hnegφ),
    integral_add_measure (hint_of ν₂ hν₂) (hintwd p hpm hpt hposφ), hwd n hnm hnt, hwd p hpm hpt] at hkey
  have hdiff : ∫ x, f x * φ x ∂vD = ∫ x, (p x).toReal * φ x ∂vD - ∫ x, (n x).toReal * φ x ∂vD := by
    rw [← integral_sub hposφ hnegφ]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hp, hn, ENNReal.toReal_ofReal']
    rcases le_total (f x) 0 with h | h
    · simp [max_eq_right h, max_eq_left (neg_nonneg.2 h)]
    · simp [max_eq_left h, max_eq_right (neg_nonpos.2 h)]
  have hright : ∫ x in D, f x * φ x = ∫ x, f x * φ x ∂vD := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD inter_subset_right fun x hx => ?_
    have hxK : x ∉ K := fun h => hx.2 ⟨h, hx.1⟩
    rw [image_eq_zero_of_notMem_tsupport hxK, mul_zero]
  rw [hφK ν₁, hφK ν₂, hright, hdiff]
  linarith

/-- A continuous-on-`O` function times a function with compact support in `O` is continuous. -/
lemma continuous_mul_of_tsupport_subset {O : Set (Euc d)} (hO : IsOpen O) {u φ : Euc d → ℝ} (hu : ContinuousOn u O)
    (hφ : Continuous φ) (hφO : tsupport φ ⊆ O) : Continuous fun x => u x * φ x := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ O
  · exact (hu.continuousAt (hO.mem_nhds hx)).mul hφ.continuousAt
  · have hxs : x ∉ tsupport φ := fun h => hx (hφO h)
    have h0 : (fun y => u y * φ y) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hxs] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
    exact continuousAt_const.congr h0.symm

/-- **The distributional equation** (blueprint W3, Thm 5.5, "Regularity"): a `C¹` weak solution of `-Δu + b u = f` satisfies
`∫ u (-Δφ) = ∫ (f - b u) φ` for `φ ∈ C_c^∞(D)`. -/
theorem integral_mul_neg_laplacian_eq_of_isWeakSolution (hD : IsOpen D) {u b f : Euc d → ℝ} (hu : ContDiffOn ℝ 1 u D)
    (hbm : Measurable b) (hb0 : ∀ x, 0 ≤ b x) {Mb : ℝ} (hbM : ∀ x, b x ≤ Mb) (hfm : Measurable f) {Mf : ℝ}
    (hfM : ∀ x, |f x| ≤ Mf)
    (hν : ∀ s, MeasurableSet s → Bornology.IsBounded s → (ν₁ s).toReal - (ν₂ s).toReal = ∫ x in s ∩ D, f x)
    (hν₁ : ∀ K ⊆ D, IsCompact K → ν₁ K < ⊤) (hν₂ : ∀ K ⊆ D, IsCompact K → ν₂ K < ⊤)
    (hw : IsWeakSolution D ((volume.restrict D).withDensity fun x => ENNReal.ofReal (b x)) ν₁ ν₂ u)
    {φ : Euc d → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφD : tsupport φ ⊆ D) :
    ∫ x, u x * -Δ φ x = ∫ x, (f x - b x * u x) * φ x := by
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have hφcont : Continuous φ := hφ.continuous
  have hgreen := integral_mul_laplacian_eq_neg_integral_inner hD hu hφ2 hφc hφD
  have hset : ∫ x in D, ⟪gradient u x, gradient φ x⟫_ℝ = ∫ x, ⟪gradient u x, gradient φ x⟫_ℝ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [gradient_eq_zero_of_notMem_tsupport (fun h => hx (hφD h)), inner_zero_right]
  have hweak := hw φ hφ hφc hφD
  have hdens : ∫ x, u x * φ x ∂((volume.restrict D).withDensity fun x => ENNReal.ofReal (b x)) =
      ∫ x in D, b x * (u x * φ x) := by
    rw [integral_withDensity_eq_integral_toReal_smul hbm.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [ENNReal.toReal_ofReal (hb0 x), smul_eq_mul]
  have hsigned := integral_sub_integral_eq_of_signedDensity hfm hfM hν hD.measurableSet hφcont hφc
    (hν₁ _ hφD hφc) (hν₂ _ hφD hφc)
  rw [hset, hdens, hsigned] at hweak
  -- integrability
  have huφc : Continuous fun x => u x * φ x := continuous_mul_of_tsupport_subset hD hu.continuousOn hφcont hφD
  have huφi : Integrable fun x => u x * φ x := huφc.integrable_of_hasCompactSupport hφc.mul_left
  have hbi : Integrable fun x => b x * (u x * φ x) := by
    refine Integrable.mono' (huφi.norm.const_mul Mb) (hbm.aestronglyMeasurable.mul huφc.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_of_nonneg (hb0 x)]
    exact mul_le_mul_of_nonneg_right (hbM x) (norm_nonneg _)
  have hfi : Integrable fun x => f x * φ x := by
    have hφi : Integrable φ := hφcont.integrable_of_hasCompactSupport hφc
    refine Integrable.mono' (hφi.norm.const_mul Mf) (hfm.aestronglyMeasurable.mul hφcont.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hfM x) (norm_nonneg _)
  have hext : ∀ g : Euc d → ℝ, (∀ x, x ∉ D → g x = 0) → ∫ x in D, g x = ∫ x, g x := fun g hg =>
    setIntegral_eq_integral_of_forall_compl_eq_zero hg
  have hzero : ∀ x, x ∉ D → φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hφD h)
  rw [hext _ (fun x hx => by rw [hzero x hx, mul_zero, mul_zero]),
    hext _ (fun x hx => by rw [hzero x hx, mul_zero])] at hweak
  have hsplit : ∫ x, (f x - b x * u x) * φ x = (∫ x, f x * φ x) - ∫ x, b x * (u x * φ x) := by
    refine Eq.trans ?_ (integral_sub hfi hbi)
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  have hneg : ∫ x, u x * -Δ φ x = -∫ x, u x * Δ φ x := by
    rw [← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  rw [hsplit, hneg, hgreen]
  linarith

/-- **Regularity on a ball** (blueprint W3, Thm 5.5 "Regularity", W5 Cor 9.7.A): on `B = B_R(q)` with `B̄ ⊆ D`, `u = h + G_B(f - b u)` with `h`
smooth (Weyl's lemma), so `u ∈ C^{1,a}_loc(B)` for every `a < 1`. -/
theorem isC1HolderOn_ball_of_isWeakSolution (hd : 2 ≤ d) (hD : IsOpen D) {u b f : Euc d → ℝ} (hu : ContDiffOn ℝ 1 u D)
    (hbm : Measurable b) (hb0 : ∀ x, 0 ≤ b x) {Mb : ℝ} (hbM : ∀ x, b x ≤ Mb) (hfm : Measurable f) {Mf : ℝ}
    (hfM : ∀ x, |f x| ≤ Mf)
    (hν : ∀ s, MeasurableSet s → Bornology.IsBounded s → (ν₁ s).toReal - (ν₂ s).toReal = ∫ x in s ∩ D, f x)
    (hν₁ : ∀ K ⊆ D, IsCompact K → ν₁ K < ⊤) (hν₂ : ∀ K ⊆ D, IsCompact K → ν₂ K < ⊤)
    (hw : IsWeakSolution D ((volume.restrict D).withDensity fun x => ENNReal.ofReal (b x)) ν₁ ν₂ u)
    {q : Euc d} {R : ℝ} (hR : 0 < R) (hB : closedBall q R ⊆ D) {a : ℝ≥0} (ha : a < 1) :
    IsC1HolderOn u (ball q R) a := by
  classical
  have hballD : ball q R ⊆ D := ball_subset_closedBall.trans hB
  have hcont : ContinuousOn u D := hu.continuousOn
  obtain ⟨Mu, hMu⟩ := (isCompact_closedBall q R).exists_bound_of_continuousOn (hcont.mono hB)
  have hMu0 : 0 ≤ Mu := (norm_nonneg _).trans (hMu q (mem_closedBall_self hR.le))
  -- the source
  set ut : Euc d → ℝ := (ball q R).indicator u with hut
  have hutm : Measurable ut := by
    have h := ContinuousOn.measurable_piecewise (f := u) (g := fun _ => (0 : ℝ)) (s := ball q R)
      (hcont.mono hballD) continuousOn_const measurableSet_ball
    convert h using 1
    funext x
    by_cases hx : x ∈ ball q R <;> simp [hut, hx, Set.piecewise]
  set g : Euc d → ℝ := (ball q R).indicator fun x => f x - b x * ut x with hg
  have hgm : Measurable g := (hfm.sub (hbm.mul hutm)).indicator measurableSet_ball
  have hMb0 : 0 ≤ Mb := (hb0 q).trans (hbM q)
  have hMf0 : 0 ≤ Mf := (abs_nonneg _).trans (hfM q)
  have hgM : ∀ y, |g y| ≤ Mf + Mb * Mu := fun y => by
    by_cases hy : y ∈ ball q R
    · simp only [hg, indicator_of_mem hy, hut]
      have h1 : |b y * u y| ≤ Mb * Mu := by
        rw [abs_mul, abs_of_nonneg (hb0 y)]
        exact mul_le_mul (hbM y) (by simpa using hMu y (ball_subset_closedBall hy)) (abs_nonneg _) hMb0
      calc |f y - b y * u y| ≤ |f y| + |b y * u y| := abs_sub _ _
        _ ≤ _ := add_le_add (hfM y) h1
    · simp only [hg, indicator_of_notMem hy, abs_zero]
      positivity
  set w := ballGreenPotential d q R g with hwdef
  have hwC1 : ContDiffOn ℝ 1 w (ball q R) := contDiffOn_ballGreenPotential hd hR hgm hgM
  -- `u - w` is weakly harmonic
  set h : Euc d → ℝ := fun x => u x - w x with hh
  have hhcont : ContinuousOn h (ball q R) := (hcont.mono hballD).sub hwC1.continuousOn
  have hharm : IsWeaklyHarmonicOn h (ball q R) := by
    intro φ hφ hφc hφB
    have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
    have h1 := integral_mul_neg_laplacian_eq_of_isWeakSolution hD hu hbm hb0 hbM hfm hfM hν hν₁ hν₂ hw hφ hφc
      (hφB.trans hballD)
    have h2 := integral_ballGreenPotential_mul_neg_laplacian hd hR hgm hgM hφ2 hφc hφB
    have h3 : ∫ x, (f x - b x * u x) * φ x = ∫ x, g x * φ x := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ ball q R
      · simp only [hg, hut, indicator_of_mem hx]
      · have hx0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hs => hx (hφB hs)
        simp [hx0]
    have hΔc : Continuous (Δ φ) := continuous_laplacian hφ2
    have hsub : tsupport (Δ φ) ⊆ ball q R := (tsupport_laplacian_subset φ).trans hφB
    have hΔs : HasCompactSupport (Δ φ) := hasCompactSupport_laplacian hφc
    have hui : Integrable fun x => u x * Δ φ x :=
      (continuous_mul_of_tsupport_subset isOpen_ball (hcont.mono hballD) hΔc hsub).integrable_of_hasCompactSupport
        hΔs.mul_left
    have hwi : Integrable fun x => w x * Δ φ x :=
      (continuous_mul_of_tsupport_subset isOpen_ball hwC1.continuousOn hΔc hsub).integrable_of_hasCompactSupport
        hΔs.mul_left
    have hsplit : ∫ x, h x * Δ φ x = (∫ x, u x * Δ φ x) - ∫ x, w x * Δ φ x := by
      refine Eq.trans ?_ (integral_sub hui hwi)
      exact integral_congr_ae (Eventually.of_forall fun x => by simp only [hh]; ring)
    have hneg : ∀ v : Euc d → ℝ, ∫ x, v x * -Δ φ x = -∫ x, v x * Δ φ x := fun v => by
      rw [← integral_neg]
      exact integral_congr_ae (Eventually.of_forall fun x => by ring)
    rw [hneg] at h1 h2
    rw [hsplit]
    linarith
  have hsmooth : ContDiffOn ℝ ∞ h (ball q R) := contDiffOn_of_isWeaklyHarmonicOn hd isOpen_ball hhcont hharm
  have hC2 : ContDiffOn ℝ 2 h (ball q R) := hsmooth.of_le (by simp)
  have hsum := (isC1HolderOn_of_contDiffOn isOpen_ball hC2 ha.le).add isOpen_ball
    (isC1HolderOn_ballGreenPotential hd hR hgm hgM ha)
  refine hsum.congr isOpen_ball fun x _ => ?_
  simp only [Pi.add_apply, hh, hwdef]
  ring

/-- **The interior regularity of Thm 5.5** (blueprint W3, Thm 5.5 "Regularity"; W5 Cor 9.7.A with bounded densities). -/
theorem boundedDensityRegularity : BoundedDensityRegularity := by
  intro d D hd hD hDb μ ν₁ ν₂ uC hμ hν hu hν₁ hν₂ hw a ha0 ha1
  obtain ⟨b, hbm, hb0, ⟨Mb, hbM⟩, rfl⟩ := hμ
  obtain ⟨f, hfm, ⟨Mf, hfM⟩, hνf⟩ := hν
  obtain ⟨δ₁, C₁, hd₁⟩ := hν₁
  obtain ⟨δ₂, C₂, hd₂⟩ := hν₂
  have ha : a.toNNReal < 1 := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal a ha0.le]
    simpa using ha1
  refine isC1HolderOn_of_locally hD fun x hx => ?_
  obtain ⟨ε, hε, hεD⟩ := Metric.isOpen_iff.1 hD x hx
  have hcb : closedBall x (ε / 2) ⊆ D := (closedBall_subset_ball (half_lt_self hε)).trans hεD
  exact ⟨ε / 2, half_pos hε, ball_subset_closedBall.trans hcb,
    isC1HolderOn_ball_of_isWeakSolution hd hD hu hbm hb0 hbM hfm hfM hνf
      (fun K hK _ => measure_lt_top_of_subset hd₁ hDb hK) (fun K hK _ => measure_lt_top_of_subset hd₂ hDb hK) hw
      (half_pos hε) hcb ha⟩

/-- **Paper Theorem 1.13** (`L^∞` convergence for finite tilings): case (1) is Prop 5.2, case (2) is Thm 5.5 (with `b ∈ L^∞`, ruling W23), case (3) is
Thm 5.4. -/
theorem linftyConvergence_finiteTilings_proof : Theorem113Statement :=
  linftyConvergence_finiteTilings_of_regularity boundedDensityRegularity

end ParameterizedWalk
