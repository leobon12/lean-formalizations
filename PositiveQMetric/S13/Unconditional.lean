import PositiveQMetric.S13.Lemma13_2
import PositiveQMetric.Field.Fine
import PositiveQMetric.Field.FineSphere
import PositiveQMetric.Field.GaussianPairing
import PositiveQMetric.Prelim.E21BandConcentration
import PositiveQMetric.Prelim.E21SharpMoment
import PositiveQMetric.Prelim.E21TailMoment
import HigherDimLFPP.Field.BandVec
import HigherDimLQGMetric.Sharp.W2Gaussian

/-!
# Lemma 13.2 for the actual field, with no remaining input

Blueprint SV-13.12–SV-13.17, paper Lemma 13.2, text lines 2817–2853, and the
field formulas (2.1)–(2.3), text lines 190–220.

The three §2 inputs of `lemma13_2` are discharged for the actual source field:

* `FineDecompositionInput`: from F-0's pre-pinned realization `H` (pairings
  `W(testNoiseVector K (smoothPinnedTest φ))`), the point field above every
  cutoff `b` has a continuous version `Y_b`; `F_b := H − Y_b` is a fine version
  below `b` (F-0's stochastic Fubini `KernelBand.ae_fine_apply`), the source
  field is `h := H − H_1(0)` (sphere pinning of (2.3)), and `G_b := Y_b − H_1(0)`
  is the whole smooth correction, including the pinning scalar. The identity
  `h = F_b + G_b` holds at every outcome.
* `SmoothCorrectionGaussianInput`: `Y_{2^{-m}} − Y_1` is a band version of
  `(2^{-m},1)` (an exact `L²` identity `wnsPt_sub_wnsPt_one`), so E-21's band
  concentration (Lemma 2.4) and supremum moments (Lemma 2.5(1)) give the
  variance and mean `O(m+1)`; the fixed scale-one part `Y_1 − H_1(0)` has the
  Lemma 2.1 tails (F-0's coarse supremum tail, the Gaussian point value and
  the sphere average).
* `SmoothCorrectionMomentInput`: E-21's tail-to-exponential-moment conversion
  for the same three fixed terms.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal
open HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)

namespace PositiveQMetric.S13

section Construction

variable {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {W : WhiteNoiseIndex d → Ω → ℝ}

omit [NeZero d] in
/-- A continuous version of the point field above the cutoff `b` (the
integrand `wnsPt K b x`), at every positive cutoff. -/
theorem exists_pointVersion (hW : IsWhiteNoise P W) (K : NoiseKernel d) (b : Scale) :
    ∃ Y : Space d → Ω → ℝ, (∀ ω, Continuous fun x => Y x ω) ∧ (∀ x, Measurable (Y x)) ∧
      ∀ x, Y x =ᵐ[P] W (KernelBand.wnsPt K b.1 x) := by
  obtain ⟨L, hL0, hL⟩ := exists_norm_coarseVector_sub_sq_le K
  have h1 : ∀ x y : Space d, ‖coarseVector K b x - coarseVector K b y‖ ^ 2 ≤
      (L / b.1 ^ 2) * ‖x - y‖ ^ 2 := by
    intro x y
    refine (hL b x y).trans_eq ?_
    ring
  obtain ⟨G, hGc, hGm, hGe⟩ :=
    HigherDimLQGMetric.wns_exists_version hW (by positivity) h1
  refine ⟨fun x ω => G x ω + W (KernelBand.wnsPt K b.1 0) ω,
    fun ω => (hGc ω).add continuous_const, fun x => (hGm x).add (hW.measurable _),
    fun x => ?_⟩
  have he : KernelBand.wnsPt K b.1 x = coarseVector K b x + KernelBand.wnsPt K b.1 0 := by
    rw [← KernelBand.wnsPt_sub_origin K b, sub_add_cancel]
  rw [he]
  exact ((hGe x).add Filter.EventuallyEq.rfl).trans (hW.add_ae _ _).symm

/-- Pointwise identity of the band integrands: the point integrand above `b`
minus the one above `1` is the band integrand of `(b,1)`, except at `t = b`. -/
theorem indicator_band_identity {b t : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) (htb : t ≠ b)
    (f g : ℝ → ℝ) :
    ((Ici b).indicator f t - (Ici b).indicator g t - (Ioo 0 b).indicator g t) -
      ((Ici 1).indicator f t - (Ici 1).indicator g t - (Ioo 0 1).indicator g t) =
      (Ioo b 1).indicator f t := by
  rcases lt_or_gt_of_ne htb with h | h
  · by_cases h0 : 0 < t
    · have h1 : t < 1 := h.trans_le hb1
      simp [not_le.mpr h, not_le.mpr h1, h0, h, h1, not_lt.mpr h.le]
    · have h1 : t < 1 := h.trans_le hb1
      simp [not_le.mpr h, not_le.mpr h1, h0, not_lt.mpr h.le]
  · have h0 : 0 < t := hb0.trans h
    by_cases h1 : t < 1
    · simp [h.le, not_le.mpr h1, h0, h1, h, not_lt.mpr h.le]
    · have h1' : 1 ≤ t := not_lt.mp h1
      simp [h.le, h1', h1, not_lt.mpr h.le]

/-- The point field above `b` minus the point field above `1` is exactly the
band field of `(b,1)`, as an element of `L²`. -/
theorem wnsPt_sub_wnsPt_one (K : NoiseKernel d) {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    (x : Space d) :
    KernelBand.wnsPt K b x - KernelBand.wnsPt K 1 x = HigherDimLFPP.bandVec K.1 b 1 x := by
  apply Lp.ext
  have hnull : ∀ᵐ p : ℝ × Space d ∂volume, p.1 ≠ b := by
    rw [ae_iff]
    have he : {p : ℝ × Space d | ¬ p.1 ≠ b} = {b} ×ˢ univ := by
      ext p
      simp
    rw [he, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  filter_upwards [Lp.coeFn_sub (KernelBand.wnsPt K b x) (KernelBand.wnsPt K 1 x),
    KernelBand.coeFn_wnsPt K hb x, KernelBand.coeFn_wnsPt K one_pos x,
    HigherDimLFPP.coeFn_bandVec K.2 hb 1 x, hnull] with p h1 h2 h3 h4 h5
  rw [h1, Pi.sub_apply, h2, h3, h4]
  simp only [KernelBand.wnsPtRep, KernelBand.wnsFn, HigherDimLFPP.bandKernel]
  exact indicator_band_identity hb hb1 h5 _ _

/-! ## The actual source objects at every cutoff -/

/-- The pinning scalar `H_1(0)`: the unit-sphere average of the pre-pinned field. -/
def srcPin (H : Ω → Distribution d) (ω : Ω) : ℝ := sphereAvg (H ω) 1 0

/-- The source field (2.3): the pre-pinned field minus its unit-sphere average. -/
def srcField (H : Ω → Distribution d) : Ω → Distribution d :=
  fun ω => addConst (H ω) (-srcPin H ω)

/-- The fine distribution below the cutoff `b`. -/
def srcFine (H : Ω → Distribution d) (Y : Scale → Space d → Ω → ℝ)
    (hYc : ∀ b ω, Continuous fun x => Y b x ω) : Scale → Ω → Distribution d :=
  fun b ω => H ω - ofCont ⟨fun x => Y b x ω, hYc b ω⟩

/-- The whole smooth correction above the cutoff `b`, pinning scalar included. -/
def srcCorr (H : Ω → Distribution d) (Y : Scale → Space d → Ω → ℝ)
    (hYc : ∀ b ω, Continuous fun x => Y b x ω) : Scale → Ω → C(Space d, ℝ) :=
  fun b ω => ⟨fun x => Y b x ω, hYc b ω⟩ - ContinuousMap.const (Space d) (srcPin H ω)

omit [NeZero d] [MeasurableSpace Ω] in
theorem srcCorr_apply (H : Ω → Distribution d) (Y : Scale → Space d → Ω → ℝ)
    (hYc : ∀ b ω, Continuous fun x => Y b x ω) (b : Scale) (ω : Ω) (x : Space d) :
    srcCorr H Y hYc b ω x = Y b x ω - srcPin H ω := rfl

/-- The fine distributions are fine versions at every cutoff (stochastic Fubini). -/
theorem srcFine_isFineVersion (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {H : Ω → Distribution d} (hHm : Measurable H)
    (hp : ∀ φ : Test d, (fun ω => H ω φ) =ᵐ[P] W (testNoiseVector K (smoothPinnedTest φ)))
    {Y : Scale → Space d → Ω → ℝ} (hYc : ∀ b ω, Continuous fun x => Y b x ω)
    (hYm : ∀ b x, Measurable (Y b x)) (hYW : ∀ b x, Y b x =ᵐ[P] W (KernelBand.wnsPt K b.1 x))
    (b : Scale) : IsFineVersion P W K b (srcFine H Y hYc b) := by
  refine ⟨wns_measurable_sub_ofCont hHm (hYc b) (hYm b), fun φ => ?_⟩
  rw [fineVector_eq_wnsFine]
  exact KernelBand.ae_fine_apply K hW hp b (hYc b) (hYm b) (hYW b) φ

/-- The source field is a normalized whole-space field. -/
theorem srcField_isNormalizedLGF (hd : 2 ≤ d) (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {H : Ω → Distribution d} (hHm : Measurable H)
    (hp : ∀ φ : Test d, (fun ω => H ω φ) =ᵐ[P] W (testNoiseVector K (smoothPinnedTest φ))) :
    IsNormalizedLGF (srcField H) P := by
  have hs := isWholeSpaceLGF_of_smoothPinned_realization hW K hHm hp
  exact hs.isNormalizedLGF_normalize (by omega) (hs.ae_exists_tendsto_sphereAvgSeq hd zero_lt_one 0)

omit [NeZero d] in
/-- (2.1)–(2.3): the source field is the fine distribution plus the smooth
correction at every cutoff and every outcome. -/
theorem srcDecomposition {H : Ω → Distribution d} (hHm : Measurable H)
    {Y : Scale → Space d → Ω → ℝ} (hYc : ∀ b ω, Continuous fun x => Y b x ω)
    (hYm : ∀ b x, Measurable (Y b x)) :
    FineDecompositionInput P (srcField H) (srcFine H Y hYc) (srcCorr H Y hYc) := by
  intro b
  refine ⟨?_, Filter.Eventually.of_forall fun ω => ?_⟩
  · apply ContinuousMap.measurable_iff_eval.2
    intro x
    exact (hYm b x).sub ((measurable_sphereAvg_left 1 0).comp hHm)
  · have hn : ContinuousMap.const (Space d) (-srcPin H ω) =
        -(ContinuousMap.const (Space d) (srcPin H ω)) := rfl
    simp only [srcField, srcFine, srcCorr, addFun_def, addConst_def, hn, sub_eq_add_neg,
      ofCont_add, ofCont_neg]
    abel

end Construction

/-! ## Generic helpers -/

/-- The supremum of the absolute value on a nonempty compact set is a
sup-Lipschitz functional with constant one. -/
theorem isSupLipschitzOn_supAbs {d : ℕ} {K : Set (Space d)} (hK : IsCompact K)
    (hne : K.Nonempty) :
    HigherDimLQGMetric.DGZ.IsSupLipschitzOn K 1 (fun f => ⨆ z : K, |f z|) := by
  intro φ ψ hφ hψ M hM hle
  have : Nonempty K := hne.to_subtype
  have hb : ∀ f : Space d → ℝ, Continuous f → BddAbove (range fun z : K => |f z|) := by
    intro f hf
    have hc : IsCompact (range fun z : K => |f z|) := by
      have : CompactSpace K := isCompact_iff_compactSpace.mp hK
      exact isCompact_range ((hf.comp continuous_subtype_val).abs)
    exact hc.bddAbove
  have h1 : (⨆ z : K, |φ z|) ≤ (⨆ z : K, |ψ z|) + M := by
    refine ciSup_le fun z => ?_
    have := hle z z.2
    have h2 : |ψ z| ≤ ⨆ z : K, |ψ z| := le_ciSup (hb ψ hψ) z
    have h3 : |φ z| ≤ |ψ z| + |φ z - ψ z| := by
      have := abs_add_le (ψ z) (φ z - ψ z)
      simpa using this
    linarith
  have h1' : (⨆ z : K, |ψ z|) ≤ (⨆ z : K, |φ z|) + M := by
    refine ciSup_le fun z => ?_
    have := hle z z.2
    have h2 : |φ z| ≤ ⨆ z : K, |φ z| := le_ciSup (hb φ hφ) z
    have h3 : |ψ z| ≤ |φ z| + |ψ z - φ z| := by
      have := abs_add_le (φ z) (ψ z - φ z)
      simpa using this
    rw [abs_sub_comm] at h3
    linarith
  rw [one_mul, abs_le]
  constructor <;> linarith

/-- A probability bounded by one and by `C e^{-x}` with `C ≤ 8` is at most `2 e^{-x/4}`. -/
theorem le_two_exp_of_le {q : ℝ≥0∞} {C x : ℝ} (hq1 : q ≤ 1) (hC : C ≤ 8) (_hx : 0 ≤ x)
    (hq : q ≤ ENNReal.ofReal (C * Real.exp (-x))) :
    q ≤ ENNReal.ofReal (2 * Real.exp (-(x / 4))) := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  by_cases hsmall : x ≤ 4 * Real.log 2
  · refine hq1.trans ?_
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have h2 : Real.exp (-Real.log 2) = 1 / 2 := by
      rw [Real.exp_neg, Real.exp_log two_pos]; norm_num
    have : Real.exp (-Real.log 2) ≤ Real.exp (-(x / 4)) := Real.exp_le_exp.mpr (by linarith)
    linarith
  · refine hq.trans (ENNReal.ofReal_le_ofReal ?_)
    push Not at hsmall
    have h8 : C * Real.exp (-x) ≤ 8 * Real.exp (-x) :=
      mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le
    have hkey : 8 * Real.exp (-x) ≤ 2 * Real.exp (-(x / 4)) := by
      have h4 : Real.exp (2 * Real.log 2) = 4 := by
        rw [two_mul, Real.exp_add, Real.exp_log two_pos]; norm_num
      have : 4 * Real.exp (-x) ≤ Real.exp (-(x / 4)) := by
        calc 4 * Real.exp (-x) = Real.exp (2 * Real.log 2) * Real.exp (-x) := by rw [h4]
          _ = Real.exp (2 * Real.log 2 + -x) := (Real.exp_add _ _).symm
          _ ≤ Real.exp (-(x / 4)) := Real.exp_le_exp.mpr (by linarith)
      linarith
    linarith

/-- Jensen for the exponential: an exponential moment bound bounds the mean. -/
theorem integral_le_of_exp_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Integrable f P)
    (hexp : Integrable (fun ω => Real.exp (f ω)) P) {c : ℝ}
    (hc : ∫ ω, Real.exp (f ω) ∂P ≤ Real.exp c) : ∫ ω, f ω ∂P ≤ c := by
  have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Filter.Eventually.of_forall fun _ => mem_univ _) hf hexp
  exact Real.exp_le_exp.mp (hj.trans hc)

/-- The supremum over a compact set of a measurable family of continuous
functions is measurable (it is a supremum over a countable dense subset). -/
theorem measurable_sSup_image_compact {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (f : Ω → C(Space d, ℝ)) (hf : ∀ x, Measurable fun ω => f ω x)
    {K : Set (Space d)} (hK : IsCompact K) :
    Measurable fun ω => sSup ((f ω) '' K) := by
  obtain ⟨s, hsc, hsd⟩ := TopologicalSpace.exists_countable_dense K
  let D : Set (Space d) := Subtype.val '' s
  have hDK : D ⊆ K := by rintro _ ⟨x, -, rfl⟩; exact x.2
  have hKD : K ⊆ closure D := by
    intro x hx
    have hx' : (⟨x, hx⟩ : K) ∈ closure s := by rw [hsd.closure_eq]; exact mem_univ _
    exact image_closure_subset_closure_image continuous_subtype_val ⟨_, hx', rfl⟩
  have hDc : D.Countable := hsc.image _
  have : Countable D := hDc.to_subtype
  have heq : ∀ ω, sSup ((f ω) '' K) = ⨆ x : D, f ω x := by
    intro ω
    rw [show (⨆ x : D, f ω x) = sSup ((f ω) '' D) by rw [Set.image_eq_range]; rfl]
    rcases K.eq_empty_or_nonempty with hK0 | hKne
    · have hD0 : D = ∅ := Set.subset_eq_empty hDK hK0
      rw [hK0, hD0]
    · have hDne : D.Nonempty := by
        by_contra hD
        rw [Set.not_nonempty_iff_eq_empty] at hD
        obtain ⟨x, hx⟩ := hKne
        have := hKD hx
        rw [hD, closure_empty] at this
        exact this
      have hbdd : BddAbove ((f ω) '' K) := (hK.image (f ω).continuous).bddAbove
      have hbddD : BddAbove ((f ω) '' D) := hbdd.mono (image_mono hDK)
      apply le_antisymm
      · refine csSup_le (hKne.image _) ?_
        rintro _ ⟨x, hx, rfl⟩
        have hcl : IsClosed {y : Space d | f ω y ≤ sSup ((f ω) '' D)} :=
          isClosed_le (f ω).continuous continuous_const
        have hsub : D ⊆ {y | f ω y ≤ sSup ((f ω) '' D)} :=
          fun y hy => le_csSup hbddD ⟨y, hy, rfl⟩
        exact hcl.closure_subset_iff.mpr hsub (hKD hx)
      · exact csSup_le_csSup hbdd (hDne.image _) (image_mono hDK)
  simp_rw [heq]
  exact Measurable.iSup fun x => hf x

/-! ## The depth-`m` band part -/

/-- Lemmas 2.4 and 2.5(1) for the band `(a,1)`, `a ≤ 1`, on a closed box:
the supremum of the absolute band field exceeds `C(log(1/a)+1) + u` with
probability at most `2 exp(-u²/(2 log(1/a)))`, uniformly in the realization. -/
theorem band_sup_upper_tail {d : ℕ} [NeZero d] (K : NoiseKernel d) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {W : WhiteNoiseIndex d → Ω → ℝ}, IsWhiteNoise P W → ∀ {a : ℝ}, 0 < a → a ≤ 1 →
      ∀ {B : Space d → Ω → ℝ}, HigherDimLFPP.IsBandVersion P W K.1 a 1 B →
      ∀ u : ℝ, 0 ≤ u →
        P {ω | C * (Real.log (1 / a) + 1) + u ≤ ⨆ z : cbox (0 : Space d) R, |B z ω|} ≤
          ENNReal.ofReal (2 * Real.exp (-u ^ 2 / (2 * Real.log (1 / a)))) := by
  obtain ⟨C, hC, hmom⟩ := sharp_field_exp_sup_abs K.2 hR one_pos
  refine ⟨C, hC, fun {Ω} _ {P W} hW {a} ha ha1 {B} hB u hu => ?_⟩
  have := hW.isProbabilityMeasure
  have hK : IsCompact (cbox (0 : Space d) R) := HigherDimLQGMetric.DGZ.isCompact_cbox 0 R
  have hne : (cbox (0 : Space d) R).Nonempty := ⟨0, fun i => by simpa using hR⟩
  obtain ⟨hint, hbd⟩ := hmom hW ha ha1 hB 0
  have hsupint := hB.integrable_iSup_abs_of_isCompact K.2 hW ha hK
  have hmean : ∫ ω, (⨆ z : cbox (0 : Space d) R, |B z ω|) ∂P ≤ C * (Real.log (1 / a) + 1) := by
    simp only [one_mul] at hint hbd
    exact integral_le_of_exp_moment hsupint hint hbd
  have hconc := gaussian_concentration_band K.2 hW ha ha1 hB hK
    (isSupLipschitzOn_supAbs hK hne) hu
  refine (measure_mono ?_).trans (hconc.trans (le_of_eq ?_))
  · intro ω hω
    change C * (Real.log (1 / a) + 1) + u ≤ ⨆ z : cbox (0 : Space d) R, |B z ω| at hω
    change u ≤ |(⨆ z : cbox (0 : Space d) R, |B z ω|) -
      ∫ ω', (⨆ z : cbox (0 : Space d) R, |B z ω'|) ∂P|
    rw [le_abs]
    left
    linarith
  · congr 3
    ring

/-! ## The scale-one part: Lemma 2.1 tails -/

section ScaleOne

variable {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {W : WhiteNoiseIndex d → Ω → ℝ}

/-- The scale-one cutoff. -/
abbrev oneScale : Scale := ⟨1, one_pos⟩

omit [NeZero d] in
/-- The point field above `1`, recentered at the origin, is a coarse version (2.2). -/
theorem coarse_of_pointVersion (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {Y : Space d → Ω → ℝ} (hYc : ∀ ω, Continuous fun x => Y x ω)
    (hYm : ∀ x, Measurable (Y x)) (hYW : ∀ x, Y x =ᵐ[P] W (KernelBand.wnsPt K 1 x)) :
    IsCoarseVersion P W K (fun x ω => Y x ω - Y 0 ω) := by
  refine ⟨fun ω => (hYc ω).sub continuous_const, fun x => (hYm x).sub (hYm 0), fun x => ?_⟩
  have he : KernelBand.wnsPt K 1 x - KernelBand.wnsPt K 1 0 =
      coarseVector K ⟨1, zero_lt_one⟩ x := KernelBand.wnsPt_sub_origin K ⟨1, zero_lt_one⟩ x
  filter_upwards [hYW x, hYW 0, hW.sub_ae (KernelBand.wnsPt K 1 x) (KernelBand.wnsPt K 1 0)]
    with ω h1 h2 h3
  change Y x ω - Y 0 ω = W (coarseVector K ⟨1, zero_lt_one⟩ x) ω
  rw [h1, h2, ← he, h3]

/-- The pre-pinned sum of (2.3): the realization shifted by the point value at the origin. -/
theorem prePinned_of_realization (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {H : Ω → Distribution d} (hHm : Measurable H)
    (hp : ∀ φ : Test d, (fun ω => H ω φ) =ᵐ[P] W (testNoiseVector K (smoothPinnedTest φ))) :
    IsPrePinnedVersion P W K (fun ω => addConst (H ω) (-W (KernelBand.wnsPt K 1 0) ω)) := by
  refine ⟨Measurable.addConst hHm (hW.measurable _).neg, fun φ => ?_⟩
  filter_upwards [hp φ,
    hW.sub_ae (testNoiseVector K (smoothPinnedTest φ)) ((∫ x, φ x) • KernelBand.wnsPt K 1 0),
    hW.smul_ae (∫ x, φ x) (KernelBand.wnsPt K 1 0)] with ω h1 h2 h3
  simp only [prePinnedVector, h2, h3, addConst_apply]
  rw [h1]
  ring

/-- The fixed scale-one bound: almost surely the scale-one correction is
dominated on a closed box by a variable `S₁` with a Gaussian upper tail and
finite exponential moments of every positive order. -/
theorem scaleOne_bound (hd : 2 ≤ d) (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {H : Ω → Distribution d} (hHm : Measurable H)
    (hp : ∀ φ : Test d, (fun ω => H ω φ) =ᵐ[P] W (testNoiseVector K (smoothPinnedTest φ)))
    {Y : Scale → Space d → Ω → ℝ} (hYc : ∀ b ω, Continuous fun x => Y b x ω)
    (hYm : ∀ b x, Measurable (Y b x)) (hYW : ∀ b x, Y b x =ᵐ[P] W (KernelBand.wnsPt K b.1 x))
    (R : ℝ) :
    ∃ (S₁ : Ω → ℝ) (A v : ℝ), 0 ≤ A ∧ 0 < v ∧ Measurable S₁ ∧ (∀ ω, 0 ≤ S₁ ω) ∧
      (∀ᵐ ω ∂P, ∀ x ∈ cbox (0 : Space d) R, |srcCorr H Y hYc oneScale ω x| ≤ S₁ ω) ∧
      (∀ t : ℝ, 0 ≤ t → P {ω | A + 2 * t < S₁ ω} ≤
        ENNReal.ofReal (4 * Real.exp (-t ^ 2 / (2 * v)))) := by
  have := hW.isProbabilityMeasure
  let c₁ : Ω → ℝ := W (KernelBand.wnsPt K 1 0)
  let H' : Ω → Distribution d := fun ω => addConst (H ω) (-c₁ ω)
  have hH' : IsPrePinnedVersion P W K H' := prePinned_of_realization hW K hHm hp
  have hg := coarse_of_pointVersion hW K (Y := Y oneScale) (hYc oneScale) (hYm oneScale)
    (hYW oneScale)
  let V := cbox (0 : Space d) R
  have hV : IsCompact V := HigherDimLQGMetric.DGZ.isCompact_cbox 0 R
  obtain ⟨A, v, hA, hv, htail⟩ := hH'.joint_coarse_sphere_tail hW hd hg hV
  let S₁ : Ω → ℝ := fun ω => compactCoarseSup (fun x ω => Y oneScale x ω - Y oneScale 0 ω)
    hg.continuous V hV ω + |sphereAvg (H' ω) 1 0|
  have hcs0 : ∀ ω, 0 ≤ compactCoarseSup (fun x ω => Y oneScale x ω - Y oneScale 0 ω)
      hg.continuous V hV ω := by
    intro ω
    let : CompactSpace V := isCompact_iff_compactSpace.mp hV
    exact norm_nonneg _
  refine ⟨S₁, A, v, hA, hv, ?_, fun ω => add_nonneg (hcs0 ω) (abs_nonneg _), ?_, htail⟩
  · exact (measurable_compactCoarseSup _ hg.continuous hg.measurable V hV).add
      ((measurable_sphereAvg_left 1 0).comp hH'.measurable).abs
  · have hs := isWholeSpaceLGF_of_smoothPinned_realization hW K hHm hp
    filter_upwards [hs.ae_exists_tendsto_sphereAvgSeq hd zero_lt_one 0, hYW oneScale 0]
      with ω hconv h0 x hx
    have hsph : sphereAvg (H' ω) 1 0 = srcPin H ω - c₁ ω :=
      (sphereAvg_addConst_of_mem_convSet (by omega) hconv (-c₁ ω)).trans (by
        simp only [srcPin, sub_eq_add_neg])
    have hcoe : |Y oneScale x ω - Y oneScale 0 ω| ≤
        compactCoarseSup (fun x ω => Y oneScale x ω - Y oneScale 0 ω) hg.continuous V hV ω := by
      let : CompactSpace V := isCompact_iff_compactSpace.mp hV
      exact ContinuousMap.norm_coe_le_norm
        (⟨fun x : V => Y oneScale x.1 ω - Y oneScale 0 ω,
          (hg.continuous ω).comp continuous_subtype_val⟩ : C(V, ℝ)) ⟨x, hx⟩
    rw [srcCorr_apply]
    have he : Y oneScale x ω - srcPin H ω =
        (Y oneScale x ω - Y oneScale 0 ω) - sphereAvg (H' ω) 1 0 := by
      rw [hsph]
      rw [show Y oneScale 0 ω = c₁ ω from h0]
      ring
    rw [he]
    calc |(Y oneScale x ω - Y oneScale 0 ω) - sphereAvg (H' ω) 1 0|
        ≤ |Y oneScale x ω - Y oneScale 0 ω| + |sphereAvg (H' ω) 1 0| := abs_sub _ _
      _ ≤ S₁ ω := by simp only [S₁]; linarith [hcoe]

end ScaleOne

/-! ## The two §2 inputs for the actual correction -/

section Inputs

variable {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {W : WhiteNoiseIndex d → Ω → ℝ}

/-- `SmoothCorrectionMomentInput` (Lemma 2.1) for the actual correction. -/
theorem srcCorr_momentInput (hd : 2 ≤ d) (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {H : Ω → Distribution d} (hHm : Measurable H)
    (hp : ∀ φ : Test d, (fun ω => H ω φ) =ᵐ[P] W (testNoiseVector K (smoothPinnedTest φ)))
    {Y : Scale → Space d → Ω → ℝ} (hYc : ∀ b ω, Continuous fun x => Y b x ω)
    (hYm : ∀ b x, Measurable (Y b x)) (hYW : ∀ b x, Y b x =ᵐ[P] W (KernelBand.wnsPt K b.1 x)) :
    SmoothCorrectionMomentInput P (srcCorr H Y hYc) := by
  have := hW.isProbabilityMeasure
  intro R hR
  obtain ⟨S₁, A, v, hA, hv, hSm, hS0, hdom, htail⟩ :=
    scaleOne_bound hd hW K hHm hp hYc hYm hYW R
  have hK : IsCompact (cbox (0 : Space d) R) := HigherDimLQGMetric.DGZ.isCompact_cbox 0 R
  have hne : (cbox (0 : Space d) R).Nonempty := ⟨0, fun i => by simpa using hR.le⟩
  refine ⟨(measurable_sSup_image_compact (srcCorr H Y hYc ⟨1, one_pos⟩) (fun x => ?_) hK).aemeasurable,
    fun t ht => ?_⟩
  · exact (hYm _ x).sub ((measurable_sphereAvg_left 1 0).comp hHm)
  · have hgt : ∀ s : ℝ, 0 ≤ s → P.real {ω | A + 1 + s ≤ S₁ ω} ≤
        2 * Real.exp (-s ^ 2 / (2 * (16 * v))) := by
      intro s hs
      have hsub : {ω | A + 1 + s ≤ S₁ ω} ⊆ {ω | A + 2 * (s / 2) < S₁ ω} := by
        intro ω hω
        change A + 1 + s ≤ S₁ ω at hω
        change A + 2 * (s / 2) < S₁ ω
        linarith
      have h4 : P {ω | A + 1 + s ≤ S₁ ω} ≤
          ENNReal.ofReal (4 * Real.exp (-((s / 2) ^ 2 / (2 * v)))) := by
        refine (measure_mono hsub).trans ((htail (s / 2) (by positivity)).trans_eq ?_)
        rw [neg_div]
      have h2 := le_two_exp_of_le prob_le_one (by norm_num) (by positivity) h4
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) (h2.trans_eq ?_)
      congr 2
      field_simp
      ring
    obtain ⟨hint, -⟩ := exp_moment_of_gaussian_upper_tail hS0 hSm.aemeasurable
      (by linarith : 0 ≤ A + 1) (by positivity : 0 < 16 * v) ht hgt
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) hint.lintegral_lt_top
    filter_upwards [hdom] with ω hω
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ ht.le
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (le_abs_self _).trans (hω x hx)

/-- `SmoothCorrectionGaussianInput` (Lemmas 2.1, 2.4, 2.5) for the actual correction. -/
theorem srcCorr_gaussianInput (hd : 2 ≤ d) (hW : IsWhiteNoise P W) (K : NoiseKernel d)
    {H : Ω → Distribution d} (hHm : Measurable H)
    (hp : ∀ φ : Test d, (fun ω => H ω φ) =ᵐ[P] W (testNoiseVector K (smoothPinnedTest φ)))
    {Y : Scale → Space d → Ω → ℝ} (hYc : ∀ b ω, Continuous fun x => Y b x ω)
    (hYm : ∀ b x, Measurable (Y b x)) (hYW : ∀ b x, Y b x =ᵐ[P] W (KernelBand.wnsPt K b.1 x)) :
    SmoothCorrectionGaussianInput P (srcCorr H Y hYc) := by
  have := hW.isProbabilityMeasure
  intro R hR
  obtain ⟨S₁, A, v, hA, hv, -, -, hdom, htail⟩ := scaleOne_bound hd hW K hHm hp hYc hYm hYW R
  obtain ⟨CB, hCB, hband⟩ := band_sup_upper_tail K hR.le
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog1 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2); linarith
  set K₀ : ℝ := max (8 * Real.log 2) (32 * v) with hK₀
  have hK₀pos : 0 < K₀ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨CB + A + 1, 4 * K₀, by positivity, by positivity, fun m u hu => ?_⟩
  set b : Scale := ⟨(2 : ℝ) ^ (-(m : ℝ)), Real.rpow_pos_of_pos two_pos _⟩ with hb
  have hb1 : b.1 ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by simp)
  have hlogb : Real.log (1 / b.1) = m * Real.log 2 := by
    rw [one_div, Real.log_inv, hb, Real.log_rpow two_pos]; ring
  let V := cbox (0 : Space d) R
  have hV : IsCompact V := HigherDimLQGMetric.DGZ.isCompact_cbox 0 R
  have hne : V.Nonempty := ⟨0, fun i => by simpa using hR.le⟩
  let B : Space d → Ω → ℝ := fun x ω => Y b x ω - Y oneScale x ω
  have hBc : ∀ ω, Continuous fun x => B x ω := fun ω => (hYc b ω).sub (hYc oneScale ω)
  have hBband : HigherDimLFPP.IsBandVersion P W K.1 b.1 1 B := by
    refine ⟨hBc, fun x => (hYm b x).sub (hYm oneScale x), fun x => ?_⟩
    have h1 := hYW oneScale x
    change Y oneScale x =ᵐ[P] W (KernelBand.wnsPt K 1 x) at h1
    filter_upwards [hYW b x, h1,
      hW.sub_ae (KernelBand.wnsPt K b.1 x) (KernelBand.wnsPt K 1 x)] with ω e1 e2 e3
    change Y b x ω - Y oneScale x ω = W (HigherDimLFPP.bandVec K.1 b.1 1 x) ω
    rw [e1, e2, ← wnsPt_sub_wnsPt_one K b.2 hb1 x, e3]
  -- the three exceptional sets
  let Eb : Set Ω := {ω | CB * (Real.log (1 / b.1) + 1) + u / 2 ≤ ⨆ z : V, |B z ω|}
  let Es : Set Ω := {ω | A + 2 * (u / 4) < S₁ ω}
  let N : Set Ω := {ω | ¬ ∀ x ∈ V, |srcCorr H Y hYc oneScale ω x| ≤ S₁ ω}
  have hN : P N = 0 := ae_iff.mp hdom
  have hsub : {ω | sInf ((srcCorr H Y hYc b ω) '' cbox 0 R) < -(CB + A + 1) * ((m : ℝ) + 1) - u} ⊆
      (Eb ∪ Es) ∪ N := by
    intro ω hω
    by_contra hn
    simp only [mem_union, not_or] at hn
    obtain ⟨⟨hEb, hEs⟩, hNω⟩ := hn
    have hdomω : ∀ x ∈ V, |srcCorr H Y hYc oneScale ω x| ≤ S₁ ω := not_not.mp hNω
    have hEb' : (⨆ z : V, |B z ω|) < CB * (Real.log (1 / b.1) + 1) + u / 2 := lt_of_not_ge hEb
    have hEs' : S₁ ω ≤ A + 2 * (u / 4) := le_of_not_gt hEs
    have hbdd : BddAbove (range fun z : V => |B z ω|) := by
      have : CompactSpace V := isCompact_iff_compactSpace.mp hV
      exact (isCompact_range ((hBc ω).comp continuous_subtype_val).abs).bddAbove
    have hlow : -(CB + A + 1) * ((m : ℝ) + 1) - u ≤ sInf ((srcCorr H Y hYc b ω) '' cbox 0 R) := by
      refine le_csInf (hne.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      have hsplit : srcCorr H Y hYc b ω x = B x ω + srcCorr H Y hYc oneScale ω x := by
        simp only [srcCorr_apply, B]; ring
      have hBx : |B x ω| ≤ ⨆ z : V, |B z ω| := le_ciSup hbdd ⟨x, hx⟩
      have hm : Real.log (1 / b.1) ≤ m := by rw [hlogb]; nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
      have h1 := neg_abs_le (B x ω)
      have h2 := neg_abs_le (srcCorr H Y hYc oneScale ω x)
      have h3 := hdomω x hx
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      rw [hsplit]
      nlinarith [mul_le_mul_of_nonneg_left hm hCB.le]
    exact (not_lt_of_ge hlow) hω
  -- probability bounds
  set x₀ : ℝ := u ^ 2 / (K₀ * ((m : ℝ) + 1)) with hx₀
  have hx₀0 : 0 ≤ x₀ := by positivity
  have hEb : P Eb ≤ ENNReal.ofReal (2 * Real.exp (-x₀)) := by
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · have hbone : b = oneScale := by
        apply Subtype.ext
        simp [hb, hm0]
      have hB0 : ∀ z ω, B z ω = 0 := by
        intro z ω
        simp only [B, hbone, sub_self]
      have hempty : Eb = ∅ := by
        ext ω
        simp only [Eb, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le, hB0, abs_zero]
        have : Nonempty V := hne.to_subtype
        rw [ciSup_const]
        have : 0 ≤ Real.log (1 / b.1) := by rw [hlogb]; positivity
        positivity
      rw [hempty, measure_empty]
      exact bot_le
    · refine (hband hW b.2 hb1 hBband (u / 2) (by positivity)).trans
        (ENNReal.ofReal_le_ofReal ?_)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.mpr
      rw [hlogb, neg_div, neg_le_neg_iff, hx₀]
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hmpos
      have hden : 2 * (m * Real.log 2) * 4 ≤ K₀ * ((m : ℝ) + 1) := by
        have := le_max_left (8 * Real.log 2) (32 * v)
        nlinarith
      rw [div_pow, div_div]
      exact div_le_div_of_nonneg_left (sq_nonneg u) (by positivity) (by nlinarith)
  have hEs : P Es ≤ ENNReal.ofReal (4 * Real.exp (-x₀)) := by
    refine (htail (u / 4) (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_le_neg_iff, hx₀, div_pow]
    have hden : 2 * v * 4 ^ 2 ≤ K₀ * ((m : ℝ) + 1) := by
      have := le_max_right (8 * Real.log 2) (32 * v)
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith
    rw [div_div]
    exact div_le_div_of_nonneg_left (sq_nonneg u) (by positivity) (by linarith)
  have htot : P {ω | sInf ((srcCorr H Y hYc b ω) '' cbox 0 R) <
      -(CB + A + 1) * ((m : ℝ) + 1) - u} ≤ ENNReal.ofReal (6 * Real.exp (-x₀)) := by
    refine (measure_mono hsub).trans ?_
    calc P ((Eb ∪ Es) ∪ N) ≤ P (Eb ∪ Es) + P N := measure_union_le _ _
      _ ≤ (P Eb + P Es) + 0 := add_le_add (measure_union_le _ _) hN.le
      _ ≤ ENNReal.ofReal (2 * Real.exp (-x₀)) + ENNReal.ofReal (4 * Real.exp (-x₀)) := by
          rw [add_zero]; exact add_le_add hEb hEs
      _ = ENNReal.ofReal (6 * Real.exp (-x₀)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  refine (le_two_exp_of_le prob_le_one (by norm_num) hx₀0 htot).trans_eq ?_
  congr 2
  rw [hx₀]
  field_simp

end Inputs

/-! ## Lemma 13.2 with no input -/

/-- (2.1)–(2.3) and Lemmas 2.1/2.4/2.5 for the actual source field on any
probability space carrying a white noise: the normalized source field, its
fine versions at every cutoff, and the whole smooth corrections satisfy the
three named §2 inputs of `lemma13_2`. -/
theorem exists_source_decomposition {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (K : NoiseKernel d) :
    ∃ (h : Ω → Distribution d) (F : Scale → Ω → Distribution d)
      (G : Scale → Ω → C(Space d, ℝ)),
      IsNormalizedLGF h P ∧ (∀ s, IsFineVersion P W K s (F s)) ∧
      FineDecompositionInput P h F G ∧ SmoothCorrectionGaussianInput P G ∧
      SmoothCorrectionMomentInput P G := by
  obtain ⟨H, hHm, hp⟩ := exists_smoothPinned_realization hW K
  choose Y hYc hYm hYW using fun b : Scale => exists_pointVersion hW K b
  exact ⟨srcField H, srcFine H Y hYc, srcCorr H Y hYc,
    srcField_isNormalizedLGF hd hW K hHm hp, srcFine_isFineVersion hW K hHm hp hYc hYm hYW,
    srcDecomposition hHm hYc hYm, srcCorr_gaussianInput hd hW K hHm hp hYc hYm hYW,
    srcCorr_momentInput hd hW K hHm hp hYc hYm hYW⟩

local instance (p : Assembly.Parameters) : NeZero p.d := ⟨by have := p.dimension; omega⟩

/-- **Lemma 13.2** (with Lemma 13.1), paper text lines 2787–2853, with **no
remaining input**: for every strong assignment at arbitrary `Q > 0` and every
probability space carrying a white noise `W`, the actual source field `h` of
(2.3) and its actual unpinned fine versions `F s` (all built from `W`) satisfy
the geometry and local-version clauses (`SV13_11Input`), every negative moment
of the normalized base crossings and of the own-scale fine crossings uniformly
in scale and center (`SV13_15Input`), and the deterministic inverse Hölder
bound on all compact sets on one event (`SV13_16Input`). -/
theorem lemma13_2_unconditional (p : Assembly.Parameters) (D : Assembly.Rule p)
    (hD : Assembly.PreStrong p D) {Q : ℝ} (hQ : 0 < Q) (hc : StrongCovarianceAt p Q D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : WhiteNoiseIndex p.d → Ω → ℝ) (hW : IsWhiteNoise P W) (K : NoiseKernel p.d) :
    ∃ (h : Ω → Distribution p.d) (F : Scale → Ω → Distribution p.d),
      IsNormalizedLGF h P ∧ (∀ s, IsFineVersion P W K s (F s)) ∧
      SV13_11Input P (fun ω => D (h ω)) h ∧
      (∀ a b : ℝ, 0 < a → a < b → SV13_15Input P D h F p.ξ.1 Q a b) ∧
      SV13_16Input P (fun ω => D (h ω)) := by
  obtain ⟨h, F, G, hh, hF, hdec, hgauss, hmom⟩ :=
    exists_source_decomposition (by have := p.dimension; omega) hW K
  exact ⟨h, F, hh, hF, lemma13_2 p D hD hQ hc P W hW K h hh F hF G hdec hgauss hmom⟩

/-- The backward prover's `lemmas13_1_13_2_of_predecessors` with its three
predecessor families discharged: the same conclusion for the actual source
field and fine versions, with no input. -/
theorem lemmas13_1_13_2_unconditional (p : Assembly.Parameters) (D : Assembly.Rule p)
    (hD : Assembly.PreStrong p D) {Q : ℝ} (hQ : 0 < Q) (hc : StrongCovarianceAt p Q D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : WhiteNoiseIndex p.d → Ω → ℝ) (hW : IsWhiteNoise P W) (K : NoiseKernel p.d) :
    ∃ (h : Ω → Distribution p.d) (fine : Scale → Ω → Distribution p.d),
      IsNormalizedLGF h P ∧ (∀ s, IsFineVersion P W K s (fine s)) ∧
      SV13_11Input P (fun ω => D (h ω)) h ∧
      (∀ a b : ℝ, 0 < a → a < b → SV13_15Input P D h fine p.ξ.1 Q a b) ∧
      SV13_16Input P (fun ω => D (h ω)) :=
  lemma13_2_unconditional p D hD hQ hc P W hW K

/-- The base inverse crossing moments of Lemma 13.2 hold on **every**
probability space carrying a normalized field (law transfer from a white-noise
space; no white noise is needed on the given space). -/
theorem lemma13_2_base_moments (p : Assembly.Parameters) (D : Assembly.Rule p)
    (hD : Assembly.PreStrong p D) {Q : ℝ} (hQ : 0 < Q) (hc : StrongCovarianceAt p Q D)
    (K : NoiseKernel p.d) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (h' : Ω' → Distribution p.d) (hh' : IsNormalizedLGF h' P') :
    ∀ q : ℝ, 0 < q → ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ r : Scale, ∀ z : Space p.d,
      ∫⁻ ω, (ENNReal.ofReal (crossingUnit p.ξ.1 Q (h' ω) r z) /
        cross (D (h' ω)).toExtMetric z (a * r.1) (b * r.1)) ^ q ∂P' ≤ C := by
  obtain ⟨W₀, hW₀⟩ := HigherDimLFPP.exists_isWhiteNoise p.d
  have := hW₀.isProbabilityMeasure
  obtain ⟨h, F, hh, -, -, h15, -⟩ :=
    lemma13_2_unconditional p D hD hQ hc LQGDimension.ExistAsm.stdP W₀ hW₀ K
  intro q hq
  obtain ⟨C, hC, hbd⟩ := (h15 a b ha hab).1 q hq
  refine ⟨C, hC, fun r z => ?_⟩
  let f : Distribution p.d → ℝ≥0∞ := fun g =>
    (ENNReal.ofReal (crossingUnit p.ξ.1 Q g r z) /
      cross (D g).toExtMetric z (a * r.1) (b * r.1)) ^ q
  have hf : Measurable f := by
    refine (Measurable.div (ENNReal.measurable_ofReal.comp ?_)
      (measurable_cross_rule p D hD.borel z _ _)).pow_const q
    exact measurable_const.mul (Real.measurable_exp.comp
      (measurable_const.mul (measurable_sphereAvg_left r.1 z)))
  have hmap' : P'.map h' = LQGDimension.ExistAsm.stdP.map h :=
    (wholeSpaceLaw_bridge ⟨p.d, p.dimension⟩ P' hh').trans
      (wholeSpaceLaw_bridge ⟨p.d, p.dimension⟩ _ hh).symm
  calc ∫⁻ ω, f (h' ω) ∂P' = ∫⁻ g, f g ∂(P'.map h') :=
        (lintegral_map hf hh'.1.measurable).symm
    _ = ∫⁻ g, f g ∂(LQGDimension.ExistAsm.stdP.map h) := by rw [hmap']
    _ = ∫⁻ ω, f (h ω) ∂LQGDimension.ExistAsm.stdP := lintegral_map hf hh.1.measurable
    _ ≤ C := hbd r z

end PositiveQMetric.S13

#print axioms PositiveQMetric.S13.wnsPt_sub_wnsPt_one
#print axioms PositiveQMetric.S13.srcCorr_gaussianInput
#print axioms PositiveQMetric.S13.srcCorr_momentInput
#print axioms PositiveQMetric.S13.exists_source_decomposition
#print axioms PositiveQMetric.S13.lemma13_2_unconditional
#print axioms PositiveQMetric.S13.lemmas13_1_13_2_unconditional
#print axioms PositiveQMetric.S13.lemma13_2_base_moments
