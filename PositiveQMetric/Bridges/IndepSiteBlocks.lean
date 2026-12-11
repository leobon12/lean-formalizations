import PositiveQMetric.Bridges.IndepNoiseInstance
import PositiveQMetric.S14.BridgedSrcFinal

/-!
# INDEP-1 round 4: per-site fine blocks of one mesh level on the noise-keeping coupling

SV-14.11's labels at level `m` of the annulus `(z, r)` (rational `z`, `r = 2^{-n}`) are fine edge
distances in the edge buffers `‖y - z - r 2^{-m} b‖∞ < 2 r 2^{-m}` (`fineEdgeNorm`); the nice label
of a site `b` also reads the level-`m+1` labels of the sites `w` with `|w - 2b|∞ ≤ 6`.

* `selBox zq n m b`: the open coordinate box of half-width `5ρ` (`ρ = 2^{-(n+m)}`) around the
  lattice node; it contains the closures of all these buffers (`closure_edgeCube_subset`,
  `closure_edgeCube_succ_subset`).
* `siteSel s B`: the block code of a site; it holds the retained fine coordinates at the two scales
  `2^{-s}`, `2^{-(s+1)}` (`s = n + m`) of polycubes whose closure lies in `B`.
* `site_noise_local`: each coordinate is measurable for the completed white noise on
  `thickening (R 2^{-s} + δ) B × (0, 2^{-s}]` (`wnsSigma_mono'` merges the two scales).
* `siteFoot_disjoint`: sites at sup distance more than `sepR d = ⌈2 srcR⌉ + 10` have disjoint
  footprints, uniformly in `zq, n, m`.
* `SrcCoupling.siteBlocks`: the resulting `FineBlockLimit` on the coupling
  (`fineBlockLimitOfNoiseCoupling`); its limit code reads the limiting fine coordinates
  (`siteBlocks_Y`, `siteSel_encode`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Metric Classical
open scoped ENNReal NNReal
open HigherDimLFPP.Perc (Zd WithinInf)

namespace PositiveQMetric.Bridges

open Assembly S11 S14

/-! ### Monotonicity of the completed noise σ-fields -/

/-- The completed fine-noise σ-field is monotone in the region and in the scale cutoff. -/
theorem wnsSigma_mono' {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : HigherDimLFPP.WN d → Ω → ℝ} {S S' : Set (Space d)} (hSS' : S ⊆ S') {b b' : ℝ}
    (hb : b ≤ b') :
    HigherDimLQGMetric.wnsSigma P W S b ≤ HigherDimLQGMetric.wnsSigma P W S' b' := by
  have hsub : ∀ f : HigherDimLQGMetric.wnsNoiseSpace S b,
      (f : HigherDimLFPP.WN d) ∈ HigherDimLQGMetric.wnsNoiseSpace S' b' := by
    intro f
    have := f.2
    simp only [HigherDimLQGMetric.wnsNoiseSpace, Set.mem_ofPred_eq] at this ⊢
    filter_upwards [this] with q hq hqn
    exact hq fun h => hqn ⟨⟨h.1.1, lt_of_lt_of_le h.1.2 hb⟩, hSS' h.2⟩
  have hmeas : Measurable[HigherDimLQGMetric.wnsSigma0 W S' b']
      (fun ω (f : HigherDimLQGMetric.wnsNoiseSpace S b) => W f ω) := by
    let _ : MeasurableSpace Ω := HigherDimLQGMetric.wnsSigma0 W S' b'
    exact Measurable.of_eval fun f => HigherDimLQGMetric.measurable_wnsSigma0 W (hsub f)
  have h0 : HigherDimLQGMetric.wnsSigma0 W S b ≤ HigherDimLQGMetric.wnsSigma0 W S' b' :=
    hmeas.comap_le
  intro A hA
  obtain ⟨hA1, B, hB, hAB⟩ := hA
  exact ⟨hA1, B, h0 B hB, hAB⟩

/-! ### Site geometry -/

variable {d : ℕ}

/-- The level-`m` lattice spacing `2^{-(n+m)}` of the annulus of radius `2^{-n}`. -/
def siteRad (n m : ℕ) : ℚ := (1 / 2 : ℚ) ^ (n + m)

theorem siteRad_pos (n m : ℕ) : 0 < siteRad n m := by unfold siteRad; positivity

theorem siteRad_cast (n m : ℕ) : ((siteRad n m : ℚ) : ℝ) = (1 / 2 : ℝ) ^ n * rscale m := by
  unfold siteRad rscale
  push_cast
  rw [pow_add]
  norm_num

/-- The rational lattice node of site `b`. -/
def siteCtr (zq : Fin d → ℚ) (n m : ℕ) (b : Zd d) : Fin d → ℚ :=
  fun i => zq i + siteRad n m * (b i : ℚ)

theorem coordEquiv_latNode (zq : Fin d → ℚ) (n m : ℕ) (b : Zd d) :
    coordEquiv d (latNode (fun i => (zq i : ℝ)) ((1 / 2 : ℝ) ^ n) m b) =
      HigherDimLFPP.ratPt (siteCtr zq n m b) := by
  ext i
  simp only [coordEquiv, HigherDimLFPP.ratPt, siteCtr]
  change (zq i : ℝ) + (1 / 2 : ℝ) ^ n * (rscale m * (b i : ℝ)) = ((zq i + siteRad n m * (b i : ℚ) : ℚ) : ℝ)
  push_cast
  rw [siteRad_cast]
  ring

/-- The edge buffer of a site, as a rational coordinate cube. -/
def edgeCube (zq : Fin d → ℚ) (n m : ℕ) (b : Zd d) : RationalCube d :=
  (siteCtr zq n m b, ⟨2 * siteRad n m, by have := siteRad_pos n m; positivity⟩)

/-- The selection box of a site: half-width `5ρ`. -/
def selBox (zq : Fin d → ℚ) (n m : ℕ) (b : Zd d) : Set (Space d) :=
  HigherDimLFPP.DGZ.obox (HigherDimLFPP.ratPt (siteCtr zq n m b)) (5 * (siteRad n m : ℝ))

theorem mem_edgeCube_iff (zq : Fin d → ℚ) (n m : ℕ) (b : Zd d) (x : Space d) :
    x ∈ (edgeCube zq n m b).openSet ↔
      ∀ i, |x i - (siteCtr zq n m b i : ℝ)| < 2 * (siteRad n m : ℝ) := by
  unfold edgeCube RationalCube.openSet
  simp only [HigherDimLQGMetric.DGZ.mem_obox]
  push_cast
  rfl

theorem closure_edgeCube_subset_cbox (zq : Fin d → ℚ) (n m : ℕ) (b : Zd d) :
    closure (edgeCube zq n m b).openSet ⊆
      {x : Space d | ∀ i, |x i - (siteCtr zq n m b i : ℝ)| ≤ 2 * (siteRad n m : ℝ)} := by
  refine (RationalCube.closure_subset_closedSet _).trans ?_
  intro x hx i
  have := hx i
  unfold edgeCube at this
  push_cast at this
  exact this

/-- The level-`m` buffer of a site lies in its selection box. -/
theorem closure_edgeCube_subset (zq : Fin d → ℚ) (n m : ℕ) (b : Zd d) :
    closure (edgeCube zq n m b).openSet ⊆ selBox zq n m b := by
  intro x hx i
  have h := closure_edgeCube_subset_cbox zq n m b hx i
  have hρ : (0 : ℝ) < siteRad n m := by exact_mod_cast siteRad_pos n m
  change |x i - (HigherDimLFPP.ratPt (siteCtr zq n m b)) i| < 5 * (siteRad n m : ℝ)
  simp only [HigherDimLFPP.ratPt, PiLp.toLp_apply]
  linarith

/-- The level-`(m+1)` buffers of the sites `w` with `|w - 2b|∞ ≤ 6` lie in the selection box. -/
theorem closure_edgeCube_succ_subset (zq : Fin d → ℚ) (n m : ℕ) (b w : Zd d)
    (hw : WithinInf 6 w (2 • b)) :
    closure (edgeCube zq n (m + 1) w).openSet ⊆ selBox zq n m b := by
  intro x hx i
  have h := closure_edgeCube_subset_cbox zq n (m + 1) w hx i
  have hρ : (0 : ℝ) < siteRad n m := by exact_mod_cast siteRad_pos n m
  have hhalf : (siteRad n (m + 1) : ℝ) = siteRad n m / 2 := by
    unfold siteRad
    push_cast
    rw [show n + (m + 1) = (n + m) + 1 by ring, pow_succ]
    ring
  have hwi : |(w i : ℝ) - 2 * (b i : ℝ)| ≤ 6 := by
    have := hw i
    simp only [Pi.smul_apply] at this
    exact_mod_cast this
  have hc : |(siteCtr zq n (m + 1) w i : ℝ) - (siteCtr zq n m b i : ℝ)| ≤ 3 * (siteRad n m : ℝ) := by
    simp only [siteCtr]
    push_cast
    rw [hhalf]
    rw [show (zq i : ℝ) + (siteRad n m : ℝ) / 2 * (w i : ℝ) - ((zq i : ℝ) + (siteRad n m : ℝ) * (b i : ℝ))
        = (siteRad n m : ℝ) / 2 * ((w i : ℝ) - 2 * (b i : ℝ)) by ring, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < (siteRad n m : ℝ) / 2)]
    nlinarith
  change |x i - (HigherDimLFPP.ratPt (siteCtr zq n m b)) i| < 5 * (siteRad n m : ℝ)
  simp only [HigherDimLFPP.ratPt, PiLp.toLp_apply]
  rw [hhalf] at h
  have := abs_sub_le (x i) (siteCtr zq n (m + 1) w i : ℝ) (siteCtr zq n m b i : ℝ)
  linarith

/-! ### Block selection -/

/-- A fixed encoding of the retained fine indices. -/
@[instance_reducible] def fidxEnc (d : ℕ) : Encodable (FIdx d) := Encodable.ofCountable _

/-- The block code of a site: retained fine coordinates at scales `s` and `s + 1` whose polycube
has closure in `B`; other indices are replaced by the empty polycube at scale `s`. -/
def siteSel (s : ℕ) (B : Set (Space d)) (k : ℕ) : FIdx d :=
  match @Encodable.decode _ (fidxEnc d) k with
  | some t => if (t.1 = s ∨ t.1 = s + 1) ∧ closure t.2.2.1.openSet ⊆ B then t
      else (s, t.2.1, ∅, t.2.2.2)
  | none => (s, 0, ∅, 0, 0)

theorem siteSel_encode (s : ℕ) (B : Set (Space d)) (t : FIdx d) (hs : t.1 = s ∨ t.1 = s + 1)
    (ht : closure t.2.2.1.openSet ⊆ B) : siteSel s B (@Encodable.encode _ (fidxEnc d) t) = t := by
  simp only [siteSel, @Encodable.encodek _ (fidxEnc d), hs, ht, and_self, ↓reduceIte]

theorem siteSel_spec (s : ℕ) (B : Set (Space d)) (k : ℕ) :
    (siteSel s B k).2.2.1.openSet ⊆ B ∧ ((siteSel s B k).1 = s ∨ (siteSel s B k).1 = s + 1) := by
  unfold siteSel
  rcases (@Encodable.decode _ (fidxEnc d) k) with _ | t
  · simp [RationalPolycube.openSet]
  · simp only
    split_ifs with h
    · exact ⟨subset_closure.trans h.2, h.1⟩
    · simp [RationalPolycube.openSet]

/-! ### Footprints and separation -/

/-- The footprint of a site: the `R ρ + ρ/8`-thickening of its selection box. -/
def siteFoot (dd : ℕ) (zq : Fin dd → ℚ) (n m : ℕ) (b : Zd dd) : Set (Space dd) :=
  thickening (srcR dd * (dyScale (n + m)).1 + (dyScale (n + m)).1 / 8) (selBox zq n m b)

/-- The separation constant (in lattice units), uniform in the annulus and the level. -/
def sepR (dd : ℕ) : ℕ := ⌈2 * srcR dd⌉₊ + 10

theorem dyScale_eq_siteRad (n m : ℕ) : (dyScale (n + m)).1 = (siteRad n m : ℝ) := by
  change (1 / 2 : ℝ) ^ (n + m) = _
  unfold siteRad
  push_cast
  rfl

/-- A point of a footprint is coordinatewise close to the node. -/
theorem siteFoot_coord (zq : Fin d → ℚ) (n m : ℕ) (b : Zd d) {x : Space d}
    (hx : x ∈ siteFoot d zq n m b) (i : Fin d) :
    |x i - (siteCtr zq n m b i : ℝ)| <
      srcR d * (siteRad n m : ℝ) + (siteRad n m : ℝ) / 8 + 5 * (siteRad n m : ℝ) := by
  obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.mp hx
  rw [dyScale_eq_siteRad] at hxy
  have h1 : |x i - y i| < srcR d * (siteRad n m : ℝ) + (siteRad n m : ℝ) / 8 := by
    have := PiLp.norm_apply_le (x - y) i
    rw [dist_eq_norm] at hxy
    simp only [PiLp.sub_apply, Real.norm_eq_abs] at this
    linarith
  have h2 : |y i - (siteCtr zq n m b i : ℝ)| < 5 * (siteRad n m : ℝ) := by
    have := hy i
    simpa [HigherDimLFPP.ratPt] using this
  have := abs_sub_le (x i) (y i) (siteCtr zq n m b i : ℝ)
  linarith

/-- **Separated sites have disjoint footprints.** -/
theorem siteFoot_disjoint (zq : Fin d → ℚ) (n m : ℕ) {b b' : Zd d}
    (h : ¬ WithinInf (sepR d : ℤ) b b') :
    Disjoint (siteFoot d zq n m b) (siteFoot d zq n m b') := by
  rw [Set.disjoint_left]
  intro x hx hx'
  simp only [WithinInf, not_forall, not_le] at h
  obtain ⟨i, hi⟩ := h
  have hρ : (0 : ℝ) < siteRad n m := by exact_mod_cast siteRad_pos n m
  have h1 := siteFoot_coord zq n m b hx i
  have h2 := siteFoot_coord zq n m b' hx' i
  have hc : |(siteCtr zq n m b i : ℝ) - (siteCtr zq n m b' i : ℝ)| =
      (siteRad n m : ℝ) * |((b i - b' i : ℤ) : ℝ)| := by
    simp only [siteCtr]
    push_cast
    rw [show (zq i : ℝ) + (siteRad n m : ℝ) * (b i : ℝ) - ((zq i : ℝ) + (siteRad n m : ℝ) * (b' i : ℝ))
        = (siteRad n m : ℝ) * ((b i : ℝ) - (b' i : ℝ)) by ring, abs_mul, abs_of_pos hρ]
  have hbig : ((sepR d : ℤ) : ℝ) + 1 ≤ |((b i - b' i : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast hi
  have hsep : 2 * srcR d + 11 ≤ ((sepR d : ℤ) : ℝ) + 1 := by
    have := Nat.le_ceil (2 * srcR d)
    simp only [sepR]
    push_cast
    linarith
  have htri := abs_sub_le (siteCtr zq n m b i : ℝ) (x i) (siteCtr zq n m b' i : ℝ)
  rw [abs_sub_comm (siteCtr zq n m b i : ℝ) (x i)] at htri
  rw [hc] at htri
  have : (siteRad n m : ℝ) * (2 * srcR d + 11) ≤ (siteRad n m : ℝ) * |((b i - b' i : ℤ) : ℝ)| :=
    mul_le_mul_of_nonneg_left (hsep.trans hbig) hρ.le
  nlinarith

/-! ### Locality and model independence -/

variable {p : Parameters} {ε : ℕ → Scale}

/-- **SV-12.16 locality of a site coordinate** (both scales). -/
theorem site_noise_local (s : ℕ) (B : Set (Space p.d)) {Rρ δ : ℝ}
    (hRρ : ∀ z ∈ tsupport (p.ρ.1 : Space p.d → ℝ), ‖z‖ ≤ Rρ) {N : ℕ}
    (hcut : (ε N).1 * Rρ < δ) (k : ℕ) :
    Measurable[HigherDimLQGMetric.wnsSigma srcP (srcW p.d)
        (thickening (srcR p.d * (dyScale s).1 + δ) B) (dyScale s).1]
      (srcFineVal p ε N (siteSel s B k)) := by
  obtain ⟨hsub, hs⟩ := siteSel_spec s B k
  unfold srcFineVal
  apply measurable_const_mul_explicit
  rcases hs with hs | hs
  · rw [hs]
    exact IsFineVersion.measurable_lfppDistanceIn_addFun_on_buffer
      (srcFine_isFineVersion p.d s) (ε N) p.ρ (srcR_spec p.d) hRρ hcut
      (siteSel s B k).2.2.1.isOpen hsub _ _ _ _
  · rw [hs]
    have h := IsFineVersion.measurable_lfppDistanceIn_addFun_on_buffer
      (srcFine_isFineVersion p.d (s + 1)) (ε N) p.ρ (srcR_spec p.d) hRρ hcut
      (siteSel s B k).2.2.1.isOpen hsub (coarseDense p.d (siteSel s B k).2.1) p.ξ.1
      (HigherDimLFPP.ratPt (siteSel s B k).2.2.2.1) (HigherDimLFPP.ratPt (siteSel s B k).2.2.2.2)
    have hle : (dyScale (s + 1)).1 ≤ (dyScale s).1 := by
      change (1 / 2 : ℝ) ^ (s + 1) ≤ (1 / 2 : ℝ) ^ s
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ s)
    refine h.mono (wnsSigma_mono' (thickening_mono ?_ B) hle) le_rfl
    have := srcR_pos p.d
    nlinarith

/-- **Model independence of separated site blocks.** -/
theorem srcModel_site_indep (hε : Tendsto ε atTop smallScales) (zq : Fin p.d → ℚ) (n m : ℕ)
    (M : ℕ) (κ : Fin M → Zd p.d)
    (hdisj : Pairwise fun j k => Disjoint (siteFoot p.d zq n m (κ j)) (siteFoot p.d zq n m (κ k))) :
    ∀ᶠ N in atTop, iIndepFun
      (fun j ω (k : ℕ) => srcFineVal p ε N (siteSel (n + m) (selBox zq n m (κ j)) k) ω) srcP := by
  obtain ⟨Rρ, hRρ⟩ := exists_mollifier_radius p.ρ
  set Rρ' := max Rρ 0 with hRρ'def
  have hRρ' : ∀ z ∈ tsupport (p.ρ.1 : Space p.d → ℝ), ‖z‖ ≤ Rρ' :=
    fun z hz => (hRρ z hz).trans (le_max_left _ _)
  have hε0 : Tendsto (fun N => (ε N).1 * Rρ') atTop (𝓝 0) := by
    have := (tendsto_comap_iff.mp hε).mul_const Rρ'
    simpa using this
  have hpos : (0 : ℝ) < (dyScale (n + m)).1 / 8 := by
    have := (dyScale (n + m)).2
    positivity
  filter_upwards [hε0.eventually (gt_mem_nhds hpos)] with N hN
  refine iIndepFun_of_noise_local (srcW_spec p.d) (fun j => siteFoot p.d zq n m (κ j)) hdisj
    (fun _ => (dyScale (n + m)).1)
    (fun j ω (k : ℕ) => srcFineVal p ε N (siteSel (n + m) (selBox zq n m (κ j)) k) ω) fun j => ?_
  exact measurable_pi_explicit _ fun k => site_noise_local (n + m) _ hRρ' hN k

variable {I2 : S11Prop112 p ε} {I8 : S11Prop82 p ε}

/-- **Per-site fine blocks of one mesh level on the noise-keeping coupling.** -/
def SrcCoupling.siteBlocks (C : SrcCoupling p ε I2 I8) (hε : Tendsto ε atTop smallScales)
    (zq : Fin p.d → ℚ) (n m : ℕ) : FineBlockLimit C.P (siteFoot p.d zq n m) :=
  fineBlockLimitOfNoiseCoupling C _ (fun b => siteSel (n + m) (selBox zq n m b))
    fun M κ hdisj => srcModel_site_indep hε zq n m M κ hdisj

theorem SrcCoupling.siteBlocks_Y (C : SrcCoupling p ε I2 I8) (hε : Tendsto ε atTop smallScales)
    (zq : Fin p.d → ℚ) (n m : ℕ) (b : Zd p.d) (x) (k : ℕ) :
    (SrcCoupling.siteBlocks C hε zq n m).Y b x k =
      C.fineLim x (siteSel (n + m) (selBox zq n m b) k) := rfl

/-- **Independence of the blocks of pairwise separated sites** (any finite set of sites). -/
theorem SrcCoupling.siteBlocks_iIndepFun (C : SrcCoupling p ε I2 I8)
    (hε : Tendsto ε atTop smallScales) (zq : Fin p.d → ℚ) (n m : ℕ) (S : Finset (Zd p.d))
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ WithinInf (sepR p.d : ℤ) x y) :
    iIndepFun (fun b : S => (SrcCoupling.siteBlocks C hε zq n m).Y b.1) C.P := by
  have := C.prob
  let e := S.equivFin
  have hdisj : Pairwise fun j k => Disjoint (siteFoot p.d zq n m (e.symm j).1)
      (siteFoot p.d zq n m (e.symm k).1) := by
    intro j k hjk
    apply siteFoot_disjoint
    refine hS _ (e.symm j).2 _ (e.symm k).2 fun h => hjk ?_
    exact e.symm.injective (Subtype.ext h)
  have h := (SrcCoupling.siteBlocks C hε zq n m).iIndepFun (fun j => (e.symm j).1) hdisj
  have h2 := h.precomp (g := e) e.injective
  simpa using h2

end PositiveQMetric.Bridges

#print axioms PositiveQMetric.Bridges.wnsSigma_mono'
#print axioms PositiveQMetric.Bridges.closure_edgeCube_succ_subset
#print axioms PositiveQMetric.Bridges.siteFoot_disjoint
#print axioms PositiveQMetric.Bridges.site_noise_local
#print axioms PositiveQMetric.Bridges.SrcCoupling.siteBlocks_iIndepFun
