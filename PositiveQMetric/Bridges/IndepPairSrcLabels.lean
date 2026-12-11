import PositiveQMetric.Bridges.IndepPinFreeLabels
import PositiveQMetric.S14.BridgedPairSrc
import PositiveQMetric.S13.WeylShell
import PositiveQMetric.Prelim.E24Noise
import PositiveQMetric.Field.FineLocal

/-!
# INDEP-1 round 5: `PairSrcInputs.hind` on F-0's source model

PR-SV-14's `PairSrcInputs p D E cD cE` (round 6) asks for separated independence, under `srcP`, of
the pin-free labels `fineEdgeNorm (ruleVerPF E) ξ (srcPairG p.d) cE` of a canonical rule. They are
functions of the fine noise near each site:

1. **Pin-free = pinned** (`fineEdgeNorm_scaleR_shift`): `ruleVerPF E = e^{ξπ}·ruleVer E` and
   `srcPairG = srcCoarse + π` (both are versions of the coarse point noise `srcY`), so the label is
   the pinned label of `E(h)`, `h = srcField`, against the pinned coarse correction `srcCoarse`.
2. **Weyl** (`PreStrong.weyl` with `f = -srcCoarse`) and `S13.weighted_internal_eq`: the pinned
   label is the internal distance of `E(pfFine s)` in the site's edge cube, where
   `pfFine s = h − srcCoarse s` is the fine field below `2^{-s}` (`pfFine_eq`: it is `srcFine s`).
3. **Locality** (`PreStrong.locality` for `pfFine s`, an LGF plus a continuous function): that
   internal distance is a measurable function of `pfFine s` restricted to the cube.
4. **Compact kernel support** (`measurable_restrictTo_fine`, from `IsFineVersion` and
   `measurable_pairing_local`): the restriction is measurable in the completed fine noise of the
   `srcR·2^{-s}`-neighbourhood of the cube, which lies in the site's footprint `siteFoot`.
5. **Independence** (`e24_independent_fine_labels`): footprints of `sepR`-separated sites are
   disjoint (`siteFoot_disjoint`), so the local labels are independent; the literal events agree
   with the local ones almost surely (`iIndepSet_of_ae_eq`).

`pairSrc_hind` is `PairSrcInputs.hind` verbatim, with `R = sepR d`, for every canonical `PreStrong`
rule `E` and every profile `cE`, from `XferS11Inputs p`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal
open HigherDimLFPP.Perc (Zd WithinInf)

namespace PositiveQMetric.Bridges

open Assembly S11 S14 Interfaces HigherDimLQGMetric

/-! ### Local measurability of a fine version -/

/-- **The restriction of a fine version to an open set is measurable in the completed fine noise of
the kernel-support neighbourhood of the set.** -/
theorem measurable_restrictTo_fine {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} {K : NoiseKernel d} {b : Scale}
    {F : Ω → Distribution d} (hF : IsFineVersion P W K b F) {R : ℝ}
    (hR : ∀ v, R ≤ ‖v‖ → K.1 v = 0) (U : Opens (Space d)) :
    Measurable[wnsSigma P W (noiseNeighborhood U (R * b.1)) b.1]
      (fun ω => restrictTo U (F ω)) := by
  have key : ∀ φ : TestOn U, Measurable[wnsSigma P W (noiseNeighborhood U (R * b.1)) b.1]
      (fun ω => restrictTo U (F ω) φ) := fun φ => by
    simp only [restrictTo_apply]
    exact hF.measurable_pairing_local hR (testIncl U φ)
      (by rw [coe_testIncl]; exact φ.tsupport_subset)
  exact (@measurable_distOn_iff d U Ω (wnsSigma P W (noiseNeighborhood U (R * b.1)) b.1)
    (fun ω => restrictTo U (F ω))).mpr key

/-! ### The fine field in Weyl form -/

variable {p : Parameters} [NeZero p.d]

/-- The fine field below `2^{-s}` in Weyl form: the source field minus its coarse correction. -/
def pfFine (p : Parameters) [NeZero p.d] (s : ℕ) (ω : SrcΩ) : Distribution p.d :=
  addFun (S11.srcField p.d ω) (-S11.srcCoarse p.d s ω)

theorem pfFine_eq (s : ℕ) : pfFine p s = S11.srcFine p.d s := by
  funext ω
  have hc : ContinuousMap.const (Space p.d) (-S13.srcPin (S11.srcH p.d) ω) + -S11.srcCoarse p.d s ω =
      -(⟨fun x => S11.srcY p.d (dyScale s) x ω, S11.srcY_continuous p.d (dyScale s) ω⟩ : C(Space p.d, ℝ)) := by
    ext x
    simp only [ContinuousMap.add_apply, ContinuousMap.const_apply, ContinuousMap.neg_apply,
      ContinuousMap.coe_mk]
    rw [show S11.srcCoarse p.d s ω x = S11.srcY p.d (dyScale s) x ω - S13.srcPin (S11.srcH p.d) ω from rfl]
    ring
  rw [pfFine, show S11.srcField p.d ω = addConst (S11.srcH p.d ω) (-S13.srcPin (S11.srcH p.d) ω) from rfl,
    addConst, addFun_addFun, hc, addFun, ofCont_neg, ← sub_eq_add_neg]
  rfl

theorem pfFine_isFineVersion (s : ℕ) :
    IsFineVersion srcP (srcW p.d) (srcKernel p.d) (dyScale s) (pfFine p s) := by
  rw [pfFine_eq]
  exact srcFine_isFineVersion p.d s

theorem srcField_isLGFPlusCont : IsLGFPlusCont (S11.srcField p.d) srcP := by
  have hs := isWholeSpaceLGF_of_smoothPinned_realization (srcW_spec p.d) (srcKernel p.d)
    (S11.srcH_measurable p.d) (S11.srcH_pairing p.d)
  exact hs.isLGFPlusCont.addConst
    ((HigherDimLQGMetric.measurable_sphereAvg_left 1 0).comp (S11.srcH_measurable p.d)).neg

theorem pfFine_isLGFPlusCont (s : ℕ) : IsLGFPlusCont (pfFine p s) srcP :=
  (srcField_isLGFPlusCont (p := p)).addFun (srcCoarse_measurable p.d s).neg

/-! ### Local labels -/

/-- The edge cube of a site, as an open set. -/
def edgeOpen {d : ℕ} (zq : Fin d → ℚ) (n m : ℕ) (b : Zd d) : Opens (Space d) :=
  ⟨(cubePoly (edgeCube zq n m b)).openSet, by rw [cubePoly_openSet]; exact RationalCube.isOpen _⟩

/-- The locality function of `E` for the fine field `pfFine s` on `V`. -/
def locF (E : Rule p) (hEpre : PreStrong p E) (s : ℕ) (V : Opens (Space p.d)) :
    DistOn V → (V × V → ℝ≥0∞) :=
  (hEpre.locality srcP (pfFine p s) (pfFine_isLGFPlusCont s) V).choose

theorem measurable_locF (E : Rule p) (hEpre : PreStrong p E) (s : ℕ) (V : Opens (Space p.d)) :
    Measurable (locF E hEpre s V) :=
  (hEpre.locality srcP (pfFine p s) (pfFine_isLGFPlusCont s) V).choose_spec.1

theorem ae_locF (E : Rule p) (hEpre : PreStrong p E) (s : ℕ) (V : Opens (Space p.d)) :
    ∀ᵐ ω ∂srcP, ∀ z : V × V,
      internal (E (pfFine p s ω)) V z.1 z.2 = locF E hEpre s V (restrictTo V (pfFine p s ω)) z :=
  (hEpre.locality srcP (pfFine p s) (pfFine_isLGFPlusCont s) V).choose_spec.2

/-- **The local label**: the internal distance of `E(pfFine)` in the site's edge cube, read from the
restricted fine field, normalized by the profile. -/
def locLabel (E : Rule p) (hEpre : PreStrong p E) (cE : ℝ → ℝ) (zq : Fin p.d → ℚ) (n m : ℕ)
    (b : Zd p.d) (i : Fin p.d) (neg : Bool) (ω : SrcΩ) : ℝ≥0∞ :=
  locF E hEpre (n + m) (edgeOpen zq n m b) (restrictTo (edgeOpen zq n m b) (pfFine p (n + m) ω))
      (⟨HigherDimLFPP.ratPt (siteCtr zq n m b), center_mem_edgeCube zq n m b⟩,
        ⟨HigherDimLFPP.ratPt (siteCtr zq n m (coreEdgeTarget b i neg)),
          edgeTarget_mem zq n m b i neg⟩) /
    ENNReal.ofReal (cE ((1 / 2 : ℝ) ^ n * rscale m))

/-- The pre-pinned coarse point noise is the pinned coarse correction plus the pin, at every point,
almost surely. -/
theorem ae_srcPairG_eq (zq : Fin p.d → ℚ) (n m : ℕ) :
    ∀ᵐ ω ∂srcP, ∀ x, srcPairG p.d (fun i => (zq i : ℝ)) ((1 / 2 : ℝ) ^ n) m x ω =
      S11.srcCoarse p.d (n + m) ω x + S13.srcPin (S11.srcH p.d) ω := by
  have hr : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
  have hspec := srcPairG_spec p.d (fun i => (zq i : ℝ)) hr m
  have hb : (1 / 2 : ℝ) ^ n * rscale m = (dyScale (n + m)).1 := by
    simp only [dyScale, rscale, pow_add, one_div]
  have hpt : ∀ x, ∀ᵐ ω ∂srcP, srcPairG p.d (fun i => (zq i : ℝ)) ((1 / 2 : ℝ) ^ n) m x ω =
      S11.srcCoarse p.d (n + m) ω x + S13.srcPin (S11.srcH p.d) ω := by
    intro x
    filter_upwards [hspec.2.2 x, S11.srcY_ae p.d (dyScale (n + m)) x] with ω e1 e2
    rw [e1, hb, ← e2, show S11.srcCoarse p.d (n + m) ω x =
      S11.srcY p.d (dyScale (n + m)) x ω - S13.srcPin (S11.srcH p.d) ω from rfl]
    ring
  obtain ⟨T, hTc, hTd⟩ := TopologicalSpace.exists_countable_dense (Space p.d)
  have hT := (ae_ball_iff hTc).mpr fun x (_ : x ∈ T) => hpt x
  filter_upwards [hT] with ω hω
  have hc1 : Continuous fun x => srcPairG p.d (fun i => (zq i : ℝ)) ((1 / 2 : ℝ) ^ n) m x ω :=
    hspec.1 ω
  have hc2 : Continuous fun x => S11.srcCoarse p.d (n + m) ω x + S13.srcPin (S11.srcH p.d) ω :=
    (ContinuousMap.continuous _).add continuous_const
  intro x
  exact congrFun (Continuous.ext_on hTd hc1 hc2 fun y hy => hω y hy) x

/-- **The literal pin-free labels are the local labels**, almost surely, at every level and site. -/
theorem ae_pairSrc_label (H : XferS11Inputs p) {E : Rule p} (hE : Canonical p E)
    (hEpre : PreStrong p E) (cE : ℝ → ℝ) (zq : Fin p.d → ℚ) (n : ℕ) :
    ∀ᵐ ω ∂srcP, ∀ m b i neg,
      fineEdgeNorm (ruleVerPF E) p.ξ.1 (srcPairG p.d) cE (fun i => (zq i : ℝ)) ((1 / 2 : ℝ) ^ n)
          m b i neg ω = locLabel E hEpre cE zq n m b i neg ω := by
  have hG := ae_all_iff.mpr fun m => ae_srcPairG_eq (p := p) zq n m
  have hW := hEpre.weyl srcP (S11.srcField p.d) srcField_isLGFPlusCont
  have hL := ae_all_iff.mpr fun m => ae_all_iff.mpr fun b =>
    ae_locF E hEpre (n + m) (edgeOpen zq n m b)
  filter_upwards [ruleVer_ae H hE, hG, hW, ae_ruleGood H hE, hL] with ω hv hGω hWω hBω hLω
  intro m b i neg
  -- pin-free = pinned
  rw [show ruleVerPF E = fun ω => (ruleVer E ω).scaleR (pinFactor_pos p (S11.srcH p.d) ω) from rfl,
    fineEdgeNorm_scaleR_shift (ruleVer E) (pinFactor p (S11.srcH p.d))
      (pinFactor_pos p (S11.srcH p.d)) p.ξ.1 (srcPairG p.d)
      (fun _ r m x ω => S11.srcCoarse p.d (radIdx r + m) ω x) (S13.srcPin (S11.srcH p.d)) cE
      (fun i => (zq i : ℝ)) ((1 / 2 : ℝ) ^ n) m b i neg ω
      (fun x => by simp only [radIdx_pow]; exact hGω m x) rfl]
  -- the Weyl metric of the source field, in the edge cube
  set V := edgeOpen zq n m b with hV
  set w : Space p.d → ℝ := fun x => Real.exp (-p.ξ.1 * S11.srcCoarse p.d (n + m) ω x) with hw
  have hval : Continuous (E (S11.srcField p.d ω)).toExtMetric.val :=
    LSCMetric.continuous_val_of_bounded_balls _ fun x => by
      refine (hBω x 1 ENNReal.one_lt_top).subset fun y hy => ?_
      change (E (S11.srcField p.d ω)).toExtMetric (y, x) ≤ 1 at hy
      change (E (S11.srcField p.d ω)).toExtMetric (x, y) ≤ 1
      rwa [(E (S11.srcField p.d ω)).toExtMetric.comm x y]
  have hwc : Continuous w :=
    Real.continuous_exp.comp (continuous_const.mul (ContinuousMap.continuous _))
  have heq : ∀ x y, (E (pfFine p (n + m) ω)) (x, y) =
      (E (S11.srcField p.d ω)).toExtMetric.weightedDistOn w univ (x, y) := by
    intro x y
    have h := hWω (-S11.srcCoarse p.d (n + m) ω) x y
    have hfun : (fun z => Real.exp (p.ξ.1 * (-S11.srcCoarse p.d (n + m) ω) z)) = w := by
      funext z
      simp only [hw, ContinuousMap.neg_apply]
      ring_nf
    rw [hfun] at h
    exact h
  have hu := center_mem_edgeCube zq n m b
  have hv' := edgeTarget_mem zq n m b i neg
  have hint := S13.weighted_internal_eq (E (S11.srcField p.d ω)) (E (pfFine p (n + m) ω)) hval w hwc
    (fun _ => Real.exp_pos _) heq V ⟨_, hu⟩ ⟨_, hv'⟩
  have hloc := hLω m b (⟨_, hu⟩, ⟨_, hv'⟩)
  unfold fineEdgeNorm locLabel
  congr 1
  rw [hv, edgeBuffer_eq]
  have e := weightedDistOn_toFin (E (S11.srcField p.d ω)) w (cubePoly (edgeCube zq n m b)).openSet
    (latNode (fun i => (zq i : ℝ)) ((1 / 2 : ℝ) ^ n) m b)
    (latNode (fun i => (zq i : ℝ)) ((1 / 2 : ℝ) ^ n) m (coreEdgeTarget b i neg))
  have hw' : (fun y : Fin p.d → ℝ => Real.exp (-p.ξ.1 *
      S11.srcCoarse p.d (radIdx ((1 / 2 : ℝ) ^ n) + m) ω (coordEquiv p.d y))) =
      fun y => w (coordEquiv p.d y) := by
    funext y
    simp only [hw, radIdx_pow]
  rw [hw', e, coordEquiv_latNode, coordEquiv_latNode]
  rw [← hloc]
  exact hint.symm

/-! ### Measurability in the site's fine noise -/

section Generic

variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_eval_div {X Y : Type*} [MeasurableSpace X] (F : X → (Y → ℝ≥0∞))
    (hF : Measurable F) {g : Ω → X} (hg : Measurable g) (y : Y) (c : ℝ≥0∞) :
    Measurable fun ω => F (g ω) y / c :=
  (((measurable_pi_apply y).comp hF).comp hg).div_const c

theorem measurableSet_goodSet {d : ℕ} (P : Prop) (L : Fin d → Bool → Ω → ℝ≥0∞)
    (hL : ∀ i neg, Measurable (L i neg)) (T : ℝ≥0∞) :
    MeasurableSet {ω | P ∨ ∀ i neg, L i neg ω ≤ T} := by
  have e : {ω | P ∨ ∀ i neg, L i neg ω ≤ T} =
      {_ω | P} ∪ ⋂ i, ⋂ neg, {ω | L i neg ω ≤ T} := by
    ext ω
    simp only [mem_ofPred_eq, mem_union, mem_iInter]
  rw [e]
  exact (MeasurableSet.const _).union (MeasurableSet.iInter fun i => MeasurableSet.iInter
    fun neg => measurableSet_le (hL i neg) measurable_const)

theorem measurableSet_compl_goodSet {d : ℕ} (P : Prop) (L : Fin d → Bool → Ω → ℝ≥0∞)
    (hL : ∀ i neg, Measurable (L i neg)) (T : ℝ≥0∞) :
    MeasurableSet {ω | P ∨ ∀ i neg, L i neg ω ≤ T}ᶜ :=
  (measurableSet_goodSet P L hL T).compl

theorem measurableSet_compl_niceSet {ι : Type*} [Countable ι] (G : Set Ω) (hG : MeasurableSet G)
    (Q : ι → Prop) (G' : ι → Set Ω) (hG' : ∀ w, Q w → MeasurableSet (G' w)) :
    MeasurableSet (G ∩ ⋂ w, ({_ω | ¬ Q w} ∪ G' w))ᶜ := by
  refine (hG.inter (MeasurableSet.iInter fun w => ?_)).compl
  by_cases hw : Q w
  · exact (MeasurableSet.const _).union (hG' w hw)
  · have e : ({_ω : Ω | ¬ Q w} ∪ G' w) = univ := by
      ext ω
      simp [hw]
    rw [e]
    exact MeasurableSet.univ

end Generic

theorem dyScale_le_of_le {s t : ℕ} (h : s ≤ t) : (dyScale t).1 ≤ (dyScale s).1 := by
  change (1 / 2 : ℝ) ^ t ≤ (1 / 2 : ℝ) ^ s
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h

/-- The kernel-support neighbourhood of a buffer inside a selection box lies in the site's
footprint (at the same or a finer level). -/
theorem noiseNeighborhood_subset_siteFoot (zq : Fin p.d → ℚ) (n m₀ m : ℕ) (hm : m₀ ≤ m)
    (b₀ b : Zd p.d) (hb : closure (edgeCube zq n m b).openSet ⊆ selBox zq n m₀ b₀) :
    noiseNeighborhood (edgeOpen zq n m b) (srcR p.d * (dyScale (n + m)).1) ⊆
      siteFoot p.d zq n m₀ b₀ := by
  rintro y ⟨x, hx, hxy⟩
  have hx' : x ∈ (edgeCube zq n m b).openSet := by
    have : x ∈ (cubePoly (edgeCube zq n m b)).openSet := hx
    rwa [cubePoly_openSet] at this
  have hxS : x ∈ selBox zq n m₀ b₀ := hb (subset_closure hx')
  refine Metric.mem_thickening_iff.mpr ⟨x, hxS, ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  have hle := dyScale_le_of_le (show n + m₀ ≤ n + m by omega)
  have hR := srcR_pos p.d
  have hpos : 0 < (dyScale (n + m₀)).1 := (dyScale (n + m₀)).2
  calc ‖x - y‖ < srcR p.d * (dyScale (n + m)).1 := hxy
    _ ≤ srcR p.d * (dyScale (n + m₀)).1 := by gcongr
    _ < srcR p.d * (dyScale (n + m₀)).1 + (dyScale (n + m₀)).1 / 8 := by linarith

/-- **A local label is measurable in the completed fine noise of the footprint** of any site whose
selection box contains the label's buffer (level `m₀` or `m₀ + 1`). -/
theorem measurable_locLabel (E : Rule p) (hEpre : PreStrong p E) (cE : ℝ → ℝ) (zq : Fin p.d → ℚ)
    (n m₀ m : ℕ) (hm : m = m₀ ∨ m = m₀ + 1) (b₀ b : Zd p.d)
    (hb : closure (edgeCube zq n m b).openSet ⊆ selBox zq n m₀ b₀) (i : Fin p.d) (neg : Bool) :
    Measurable[wnsSigma srcP (srcW p.d) (siteFoot p.d zq n m₀ b₀) (dyScale (n + m₀)).1]
      (locLabel E hEpre cE zq n m b i neg) := by
  have hm' : m₀ ≤ m := by omega
  have hle := dyScale_le_of_le (show n + m₀ ≤ n + m by omega)
  have h1 := measurable_restrictTo_fine (pfFine_isFineVersion (p := p) (n + m)) (srcR_spec p.d)
    (edgeOpen zq n m b)
  have h2 := h1.mono (wnsSigma_mono' (noiseNeighborhood_subset_siteFoot zq n m₀ m hm' b₀ b hb) hle)
    le_rfl
  exact @measurable_eval_div SrcΩ
    (wnsSigma srcP (srcW p.d) (siteFoot p.d zq n m₀ b₀) (dyScale (n + m₀)).1) _ _ _
    (locF E hEpre (n + m) (edgeOpen zq n m b)) (measurable_locF E hEpre (n + m) _) _ h2 _ _

/-! ### The separated independence -/

/-- **`PairSrcInputs.hind`, verbatim, with `R = sepR d`.** For every canonical `PreStrong` rule `E`
and every profile `cE`, the bad good-label and bad nice-label events of the pin-free labels of `E`
at pairwise `R`-separated sites are mutually independent under `srcP`, on rational annuli. Input:
`XferS11Inputs p` (bounded balls and the version `ruleVer`). -/
theorem pairSrc_hind (H : XferS11Inputs p) {E : Rule p} (hE : Canonical p E)
    (hEpre : PreStrong p E) (cE : ℝ → ℝ) :
    ∀ T z r, RatDyadic z r → ∀ m,
      SeparatedLabelIndependence srcP (fun b => (literalGood
        (fineEdgeNorm (ruleVerPF E) p.ξ.1 (srcPairG p.d) cE) T z r m b)ᶜ) (sepR p.d) ∧
      SeparatedLabelIndependence srcP (fun b => (niceEvent (literalGood
        (fineEdgeNorm (ruleVerPF E) p.ξ.1 (srcPairG p.d) cE) T z r) m b)ᶜ) (sepR p.d) := by
  intro T z r hA m
  obtain ⟨hz, n, rfl⟩ := hA
  choose zq hzq using hz
  have hzeq : z = fun i => (zq i : ℝ) := funext hzq
  subst hzeq
  let σ : Zd p.d → MeasurableSpace SrcΩ := fun b₀ =>
    wnsSigma srcP (srcW p.d) (siteFoot p.d zq n m b₀) (dyScale (n + m)).1
  let LG : ℕ → Zd p.d → Set SrcΩ := fun m' w =>
    {ω | ¬ WithinInf ((3 * 2 ^ m' : ℕ) : ℤ) w 0 ∨ ∀ i neg, locLabel E hEpre cE zq n m' w i neg ω ≤ T}
  have hLGm : ∀ b₀ m' w, (m' = m ∨ m' = m + 1) →
      closure (edgeCube zq n m' w).openSet ⊆ selBox zq n m b₀ → MeasurableSet[σ b₀] (LG m' w) :=
    fun b₀ m' w hm' hb => @measurableSet_goodSet SrcΩ (σ b₀) p.d _
      (fun i neg => locLabel E hEpre cE zq n m' w i neg)
      (fun i neg => measurable_locLabel E hEpre cE zq n m m' hm' b₀ w hb i neg) T
  have hlab := ae_pairSrc_label H hE hEpre cE zq n
  have hgood : ∀ᵐ ω ∂srcP, ∀ m' w,
      (ω ∈ literalGood (fineEdgeNorm (ruleVerPF E) p.ξ.1 (srcPairG p.d) cE) T
        (fun i => (zq i : ℝ)) ((1 / 2 : ℝ) ^ n) m' w ↔ ω ∈ LG m' w) := by
    filter_upwards [hlab] with ω hω m' w
    simp only [literalGood, LG, mem_ofPred_eq, hω]
  have hdisj : ∀ S : Finset (Zd p.d),
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ WithinInf (sepR p.d : ℤ) x y) →
      Pairwise fun a b : S => Disjoint (siteFoot p.d zq n m a.1) (siteFoot p.d zq n m b.1) := by
    intro S hS a b hab
    exact siteFoot_disjoint zq n m (hS a.1 a.2 b.1 b.2 fun h => hab (Subtype.ext h))
  constructor
  · intro S hS
    have hi : iIndepSet (fun b : S => (LG m b.1)ᶜ) srcP :=
      e24_independent_fine_labels (srcW_spec p.d) (fun b : S => siteFoot p.d zq n m b.1)
        (hdisj S hS) (fun _ => (dyScale (n + m)).1) _ fun b =>
          @measurableSet_compl_goodSet SrcΩ (σ b.1) p.d _
            (fun i neg => locLabel E hEpre cE zq n m b.1 i neg)
            (fun i neg => measurable_locLabel E hEpre cE zq n m m (Or.inl rfl) b.1 b.1
              (closure_edgeCube_subset zq n m b.1) i neg) T
    refine iIndepSet_of_ae_eq hi fun b => ?_
    filter_upwards [hgood] with ω hω
    exact propext (not_congr (hω m b.1))
  · intro S hS
    have hi : iIndepSet (fun b : S => (LG m b.1 ∩
        ⋂ w : Zd p.d, ({_ω | ¬ WithinInf 6 w (2 • b.1)} ∪ LG (m + 1) w))ᶜ) srcP :=
      e24_independent_fine_labels (srcW_spec p.d) (fun b : S => siteFoot p.d zq n m b.1)
        (hdisj S hS) (fun _ => (dyScale (n + m)).1) _ fun b =>
          @measurableSet_compl_niceSet SrcΩ (σ b.1) (Zd p.d) _ (LG m b.1)
            (hLGm b.1 m b.1 (Or.inl rfl) (closure_edgeCube_subset zq n m b.1))
            (fun w => WithinInf 6 w (2 • b.1)) (LG (m + 1))
            (fun w hw => hLGm b.1 (m + 1) w (Or.inr rfl)
              (closure_edgeCube_succ_subset zq n m b.1 w hw))
    refine iIndepSet_of_ae_eq hi fun b => ?_
    filter_upwards [hgood] with ω hω
    refine propext (not_congr ?_)
    rw [niceEvent_eq']
    simp only [mem_inter_iff, mem_iInter, mem_union, mem_ofPred_eq, hω]

end PositiveQMetric.Bridges

#print axioms PositiveQMetric.Bridges.measurable_restrictTo_fine
#print axioms PositiveQMetric.Bridges.ae_pairSrc_label
#print axioms PositiveQMetric.Bridges.measurable_locLabel
#print axioms PositiveQMetric.Bridges.pairSrc_hind
