import PositiveQMetric.Bridges.IndepSiteBlocks

/-!
# INDEP-1 round 4: separated-label independence of ONE sample, with the pinned coarse field

PR-SV-14's `SrcMeshOpen C` asks (fields `R`, `hind`) for separated-label independence of the
literal SV-14.11 labels of one sample `ws = (noise, sample)` under `i09P1 C`, on rational annuli.
Its labels use the mesh coarse fields `srcGm1 C`: continuous versions of the white-noise coarse field
`W(wnsPt K (r 2^{-n}) x)` of the PRE-pinned field `H`. The limit metric is the metric of the pinned
field `h = H - H_1(0)`, so `e^{-ξ srcGm}·D = e^{-ξ H_1(0)}·(fine metric)`: every label carries the
common random factor `e^{-ξ H_1(0)}` (report, finding F14).

Here the same statement is proved for the **pinned** coarse field `pinGm1 C`: the source model's
retained coarse correction above `r 2^{-n}`, pin included (`coarseDec (encPart (n' + n) w)`, which is
`C.Glim` of the coupling read off the noise coordinate). With it every label is a measurable
function of its site's own limiting fine block (`ae_siteLabel`, `codeLabel_siteBlock`), and the
blocks of separated sites are independent (`SrcCoupling.siteBlocks_iIndepFun`).

* `srcMesh_hind_pinned`: for every source coupling and every profile `c`, with `R = sepR d`,
  `∀ T z r, RatDyadic z r → ∀ m, SeparatedLabelIndependence … ∧ SeparatedLabelIndependence …`
  exactly as in `SrcMeshOpen.hind`, with `ξ = p.ξ` and `pinGm1 C` in place of `srcGm1 C`.
  Inputs: `XferS11Inputs p` (only through `ae_cubeGood`, §10's Theorem 11.1 inputs) and
  `Tendsto ε atTop smallScales`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Metric Classical
open scoped ENNReal NNReal
open HigherDimLFPP.Perc (Zd WithinInf)

namespace PositiveQMetric.Bridges

open Assembly S11 S14 Interfaces

variable {p : Parameters} {ε : ℕ → Scale} {I2 : S11Prop112 p ε} {I8 : S11Prop82 p ε}

/-! ### The pinned mesh coarse fields -/

/-- **The pinned mesh coarse fields**: the source model's retained coarse correction above
`r 2^{-n}` (pin included), read off the noise coordinate of the single-replica space. -/
def pinGm1 (_C : SrcCoupling p ε I2 I8) :
    (Fin p.d → ℝ) → ℝ → ℕ → Space p.d → (ℕ → ℝ) × S11NSpace p.d I8.Core (srcModel p ε).J → ℝ :=
  fun _z r n x ws => coarseDec p.d (encPart p.d (radIdx r + n) ws.1) x

theorem radIdx_pow (n : ℕ) : radIdx ((1 / 2 : ℝ) ^ n) = n :=
  radIdx_radius (d := 1) ((0 : Fin 1 → ℚ), n)

/-! ### Single-cube polycubes and edge buffers -/

variable {d : ℕ}

/-- A rational cube as a polycube. -/
def cubePoly (c : RationalCube d) : RationalPolycube d := {c}

theorem cubePoly_openSet (c : RationalCube d) : (cubePoly c).openSet = c.openSet := by
  simp [cubePoly, RationalPolycube.openSet]

theorem coordEquiv_apply' (y : Fin d → ℝ) (i : Fin d) : (coordEquiv d y) i = y i := rfl

theorem latNode_coord (zq : Fin d → ℚ) (n m : ℕ) (b : Zd d) (i : Fin d) :
    latNode (fun i => (zq i : ℝ)) ((1 / 2 : ℝ) ^ n) m b i = (siteCtr zq n m b i : ℝ) := by
  have h := congrArg (fun v : Space d => v i) (coordEquiv_latNode zq n m b)
  simpa [coordEquiv_apply', HigherDimLFPP.ratPt] using h

/-- The edge buffer of `fineEdgeNorm` is the coordinate preimage of the edge cube. -/
theorem edgeBuffer_eq (zq : Fin d → ℚ) (n m : ℕ) (b : Zd d) :
    {y : Fin d → ℝ | ‖y - latNode (fun i => (zq i : ℝ)) ((1 / 2 : ℝ) ^ n) m b‖ <
        2 * ((1 / 2 : ℝ) ^ n) * rscale m} =
      coordEquiv d ⁻¹' (cubePoly (edgeCube zq n m b)).openSet := by
  have hρ : (0 : ℝ) < 2 * ((1 / 2 : ℝ) ^ n) * rscale m := by
    unfold rscale; positivity
  ext y
  simp only [mem_ofPred_eq, mem_preimage, cubePoly_openSet, mem_edgeCube_iff, coordEquiv_apply']
  rw [pi_norm_lt_iff hρ]
  apply forall_congr' fun i => ?_
  rw [Pi.sub_apply, Real.norm_eq_abs, latNode_coord, siteRad_cast]
  constructor <;> intro h <;> linarith

theorem edgeTarget_mem (zq : Fin d → ℚ) (n m : ℕ) (b : Zd d) (i : Fin d) (neg : Bool) :
    HigherDimLFPP.ratPt (siteCtr zq n m (coreEdgeTarget b i neg)) ∈
      (cubePoly (edgeCube zq n m b)).openSet := by
  rw [cubePoly_openSet, mem_edgeCube_iff]
  intro j
  have hρ : (0 : ℝ) < siteRad n m := by exact_mod_cast siteRad_pos n m
  have hstep : |((coreEdgeTarget b i neg j : ℤ) : ℝ) - (b j : ℝ)| ≤ 1 := by
    unfold coreEdgeTarget
    cases neg <;> by_cases hij : j = i <;>
      simp [hij]
  simp only [HigherDimLFPP.ratPt, PiLp.toLp_apply, siteCtr]
  push_cast
  rw [show (zq j : ℝ) + (siteRad n m : ℝ) * ((coreEdgeTarget b i neg j : ℤ) : ℝ) -
      ((zq j : ℝ) + (siteRad n m : ℝ) * (b j : ℝ)) =
      (siteRad n m : ℝ) * (((coreEdgeTarget b i neg j : ℤ) : ℝ) - (b j : ℝ)) by ring,
    abs_mul, abs_of_pos hρ]
  nlinarith

theorem center_mem_edgeCube (zq : Fin d → ℚ) (n m : ℕ) (b : Zd d) :
    HigherDimLFPP.ratPt (siteCtr zq n m b) ∈ (cubePoly (edgeCube zq n m b)).openSet := by
  rw [cubePoly_openSet]
  exact RationalCube.center_mem _

/-- The nice event of two consecutive levels, unfolded. -/
theorem niceEvent_eq' {Ω : Type*} (GoodEv : ℕ → Zd d → Set Ω) (m : ℕ) (a : Zd d) :
    niceEvent GoodEv m a = GoodEv m a ∩
      ⋂ w : Zd d, ({_ω : Ω | ¬ WithinInf 6 w (2 • a)} ∪ GoodEv (m + 1) w) := by
  ext ω
  simp only [niceEvent, NiceSitesOf, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union,
    imp_iff_not_or]

/-! ### Code-level labels on the coupling -/

section Coupling

variable (C : SrcCoupling p ε I2 I8)

/-- Read a site block code at the retained fine indices. -/
def decF (code : FineBlockCode) : FIdx p.d → ℝ≥0∞ :=
  fun idx => code (@Encodable.encode _ (fidxEnc p.d) idx)

theorem measurable_decF : Measurable (decF (p := p)) :=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _

/-- The fine edge value of a site, read from a fine-coordinate array. -/
def edgeArr (Y : FIdx p.d → ℝ≥0∞) (zq : Fin p.d → ℚ) (n m : ℕ) (b : Zd p.d) (i : Fin p.d)
    (neg : Bool) : ℝ≥0∞ :=
  fineArrayLim Y (n + m) (cubePoly (edgeCube zq n m b)).openSet
    (polyBound (cubePoly (edgeCube zq n m b)))
    (siteCtr zq n m b, siteCtr zq n m (coreEdgeTarget b i neg))

/-- The normalized label of a site, read from a block code. -/
def codeLabel (c : ℝ → ℝ) (zq : Fin p.d → ℚ) (n m : ℕ) (b : Zd p.d) (i : Fin p.d) (neg : Bool)
    (code : FineBlockCode) : ℝ≥0∞ :=
  edgeArr (decF code) zq n m b i neg / ENNReal.ofReal (c ((1 / 2 : ℝ) ^ n * rscale m))

theorem measurable_codeLabel (c : ℝ → ℝ) (zq : Fin p.d → ℚ) (n m : ℕ) (b : Zd p.d)
    (i : Fin p.d) (neg : Bool) : Measurable (codeLabel (p := p) c zq n m b i neg) :=
  ((measurable_fineArrayLim _ _ _ _).comp measurable_decF).div_const _

/-- The decoded block of a site reads the limiting fine coordinates of every buffer inside its
selection box, at both scales. -/
theorem edgeArr_siteBlock (hε : Tendsto ε atTop smallScales) (zq : Fin p.d → ℚ) (n m₀ : ℕ)
    (b₀ : Zd p.d) (x : S11NSpace p.d I8.Core (srcModel p ε).J) {m : ℕ} (hm : m = m₀ ∨ m = m₀ + 1)
    (b : Zd p.d) (hb : closure (edgeCube zq n m b).openSet ⊆ selBox zq n m₀ b₀) (i : Fin p.d)
    (neg : Bool) :
    edgeArr (decF ((SrcCoupling.siteBlocks C hε zq n m₀).Y b₀ x)) zq n m b i neg =
      edgeArr (C.fineLim x) zq n m b i neg := by
  unfold edgeArr fineArrayLim fineArrayAt
  congr 1
  funext k
  refine iInf_congr fun V => ?_
  change (SrcCoupling.siteBlocks C hε zq n m₀).Y b₀ x (@Encodable.encode _ (fidxEnc p.d) _) = _
  rw [SrcCoupling.siteBlocks_Y]
  refine congrArg (C.fineLim x) (siteSel_encode _ _ _ ?_ ?_)
  · rcases hm with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · refine V.2.2.2.2.trans ?_
    rw [cubePoly_openSet]
    exact subset_closure.trans hb

/-- **SV-12.13 for the pinned labels**: at a good outcome, every pinned literal label of every
rational annulus is the normalized fine edge value of the limiting fine coordinates. -/
theorem ae_siteLabel (H : XferS11Inputs p) (hε : Tendsto ε atTop smallScales) :
    ∀ᵐ x ∂C.P, ∀ (zq : Fin p.d → ℚ) (n m : ℕ) (b : Zd p.d) (i : Fin p.d) (neg : Bool),
      ∀ c : ℝ → ℝ, ∀ ws : (ℕ → ℝ) × S11NSpace p.d I8.Core (srcModel p ε).J,
        ws.1 = C.noiseLim x → ws.2 = x →
        fineEdgeNorm (i09E1 C) p.ξ.1 (pinGm1 C) c (fun i => (zq i : ℝ)) ((1 / 2 : ℝ) ^ n) m b i
            neg ws =
          edgeArr (C.fineLim x) zq n m b i neg / ENNReal.ofReal (c ((1 / 2 : ℝ) ^ n * rscale m)) := by
  obtain ⟨k₀, hk₀⟩ := C.toPairing.base.ae_cubeGood H.hQ hε H.I1 H.I2c H.I3
  have hgood : ∀ᵐ x ∂C.P, C.toPairing.base.Good k₀ x := hk₀.mono fun _ h => h.1
  filter_upwards [PositiveQMetric.Bridges.SrcCoupling.ae_fineArray C hε k₀ hgood] with
    x hfa zq n m b i neg c ws hw1 hw2
  unfold fineEdgeNorm
  congr 1
  set U := cubePoly (edgeCube zq n m b) with hU
  have hlim := hfa (n + m) U (polyBound U) (polyBound_spec U)
    (siteCtr zq n m b, siteCtr zq n m (coreEdgeTarget b i neg)) (center_mem_edgeCube zq n m b)
    (edgeTarget_mem zq n m b i neg)
  unfold edgeArr fineArrayLim
  rw [← hU, hlim.liminf_eq]
  have hw : (fun y : Fin p.d → ℝ => Real.exp (-p.ξ.1 * pinGm1 C (fun i => (zq i : ℝ))
      ((1 / 2 : ℝ) ^ n) m (coordEquiv p.d y) ws)) =
      fun y => (fun z => Real.exp (-p.ξ.1 * C.Glim (n + m) x z)) (coordEquiv p.d y) := by
    funext y
    simp only [pinGm1, radIdx_pow, hw1]
    rfl
  rw [hw, edgeBuffer_eq, i09E1, hw2]
  have e := weightedDistOn_toFin (i09CloseCode C x) (fun z => Real.exp (-p.ξ.1 * C.Glim (n + m) x z))
    U.openSet (latNode (fun i => (zq i : ℝ)) ((1 / 2 : ℝ) ^ n) m b)
    (latNode (fun i => (zq i : ℝ)) ((1 / 2 : ℝ) ^ n) m (coreEdgeTarget b i neg))
  rw [e, coordEquiv_latNode, coordEquiv_latNode]
  rfl

/-! ### Transfer to the single-replica law -/

theorem isProbabilityMeasure_i09P1 : IsProbabilityMeasure (i09P1 C) := by
  have := C.prob
  have hf : Measurable fun s => (C.noiseLim s, s) := C.measurable_noiseLim.prodMk measurable_id
  constructor
  rw [i09P1, Measure.map_apply hf MeasurableSet.univ, preimage_univ, measure_univ]

theorem i09P1_map_snd : (i09P1 C).map Prod.snd = C.P := by
  have hf : Measurable fun s => (C.noiseLim s, s) := C.measurable_noiseLim.prodMk measurable_id
  rw [i09P1, Measure.map_map measurable_snd hf]
  exact Measure.map_id

/-- An almost-sure property of the coupling holds for the sample of the single-replica law, whose
noise coordinate is the sample's limiting noise. -/
theorem i09P1_ae_of_ae {Q : S11NSpace p.d I8.Core (srcModel p ε).J → Prop}
    (h : ∀ᵐ x ∂C.P, Q x) : ∀ᵐ ws ∂i09P1 C, ws.1 = C.noiseLim ws.2 ∧ Q ws.2 := by
  have hf : Measurable fun s => (C.noiseLim s, s) := C.measurable_noiseLim.prodMk measurable_id
  set M := (toMeasurable C.P {x | Q x}ᶜ)ᶜ with hMdef
  have hMm : MeasurableSet M := (measurableSet_toMeasurable _ _).compl
  have hMsub : M ⊆ {x | Q x} := fun x hx => by
    by_contra h'
    exact hx (subset_toMeasurable _ _ h')
  have hMae : ∀ᵐ x ∂C.P, x ∈ M := by
    have h0 : C.P {x | Q x}ᶜ = 0 := ae_iff.mp h
    rw [ae_iff]
    simpa [M, measure_toMeasurable] using h0
  have hE : MeasurableSet {ws : (ℕ → ℝ) × S11NSpace p.d I8.Core (srcModel p ε).J |
      C.noiseLim ws.2 = ws.1 ∧ ws.2 ∈ M} :=
    (measurableSet_eq_fun (C.measurable_noiseLim.comp measurable_snd) measurable_fst).inter
      (measurable_snd hMm)
  have h1 : ∀ᵐ ws ∂i09P1 C, C.noiseLim ws.2 = ws.1 ∧ ws.2 ∈ M := by
    rw [i09P1, ae_map_iff hf.aemeasurable hE]
    filter_upwards [hMae] with x hx
    exact ⟨rfl, hx⟩
  filter_upwards [h1] with ws hws
  exact ⟨hws.1.symm, hMsub hws.2⟩

/-- Independence of the site blocks of separated sites under the single-replica law. -/
theorem siteBlocks_iIndepFun_i09P1 (hε : Tendsto ε atTop smallScales) (zq : Fin p.d → ℚ)
    (n m : ℕ) (S : Finset (Zd p.d))
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ WithinInf (sepR p.d : ℤ) x y) :
    iIndepFun (fun (b : S) (ws : (ℕ → ℝ) × S11NSpace p.d I8.Core (srcModel p ε).J) =>
      (SrcCoupling.siteBlocks C hε zq n m).Y b.1 ws.2) (i09P1 C) := by
  have := isProbabilityMeasure_i09P1 C
  have := C.prob
  have hlaw : (i09P1 C).map Prod.snd = C.P.map id := by rw [i09P1_map_snd, Measure.map_id]
  have h' : iIndepFun (fun (b : S) (x : S11NSpace p.d I8.Core (srcModel p ε).J) =>
      (SrcCoupling.siteBlocks C hε zq n m).Y b.1 (id x)) C.P :=
    SrcCoupling.siteBlocks_iIndepFun C hε zq n m S hS
  exact iIndepFun_of_map_eq measurable_snd measurable_id hlaw
    (fun (b : S) => (SrcCoupling.siteBlocks C hε zq n m).Y b.1)
    (fun b => (SrcCoupling.siteBlocks C hε zq n m).measurable_Y b.1) h'

/-! ### Code-level good labels -/

/-- The good label of site `w` at level `m`, read from a block code. -/
def codeGood (c : ℝ → ℝ) (T : ℝ≥0∞) (zq : Fin p.d → ℚ) (n m : ℕ) (w : Zd p.d) :
    Set FineBlockCode :=
  {code | ¬ WithinInf ((3 * 2 ^ m : ℕ) : ℤ) w 0 ∨ ∀ i neg, codeLabel c zq n m w i neg code ≤ T}

theorem measurableSet_codeGood (c : ℝ → ℝ) (T : ℝ≥0∞) (zq : Fin p.d → ℚ) (n m : ℕ)
    (w : Zd p.d) : MeasurableSet (codeGood (p := p) c T zq n m w) := by
  have e : codeGood (p := p) c T zq n m w = {_code | ¬ WithinInf ((3 * 2 ^ m : ℕ) : ℤ) w 0} ∪
      ⋂ i, ⋂ neg, {code | codeLabel c zq n m w i neg code ≤ T} := by
    ext code
    simp only [codeGood, mem_ofPred_eq, mem_union, mem_iInter]
  rw [e]
  exact (MeasurableSet.const _).union (MeasurableSet.iInter fun i => MeasurableSet.iInter
    fun neg => measurableSet_le (measurable_codeLabel c zq n m w i neg) measurable_const)

/-- At a good sample, a pinned good label inside a site's selection box is read from the site
block. -/
theorem mem_literalGood_iff (hε : Tendsto ε atTop smallScales) (c : ℝ → ℝ) (T : ℝ≥0∞)
    (zq : Fin p.d → ℚ) (n m₀ : ℕ) (b₀ : Zd p.d)
    (ws : (ℕ → ℝ) × S11NSpace p.d I8.Core (srcModel p ε).J)
    (hlab : ∀ (zq : Fin p.d → ℚ) (n m : ℕ) (b : Zd p.d) (i : Fin p.d) (neg : Bool),
      ∀ c : ℝ → ℝ, ∀ ws' : (ℕ → ℝ) × S11NSpace p.d I8.Core (srcModel p ε).J,
        ws'.1 = C.noiseLim ws.2 → ws'.2 = ws.2 →
        fineEdgeNorm (i09E1 C) p.ξ.1 (pinGm1 C) c (fun i => (zq i : ℝ)) ((1 / 2 : ℝ) ^ n) m b i
            neg ws' =
          edgeArr (C.fineLim ws.2) zq n m b i neg / ENNReal.ofReal (c ((1 / 2 : ℝ) ^ n * rscale m)))
    (hw1 : ws.1 = C.noiseLim ws.2) {m : ℕ} (hm : m = m₀ ∨ m = m₀ + 1) (w : Zd p.d)
    (hb : closure (edgeCube zq n m w).openSet ⊆ selBox zq n m₀ b₀) :
    ws ∈ literalGood (fineEdgeNorm (i09E1 C) p.ξ.1 (pinGm1 C) c) T (fun i => (zq i : ℝ))
        ((1 / 2 : ℝ) ^ n) m w ↔
      (SrcCoupling.siteBlocks C hε zq n m₀).Y b₀ ws.2 ∈ codeGood c T zq n m w := by
  have e : ∀ i neg, fineEdgeNorm (i09E1 C) p.ξ.1 (pinGm1 C) c (fun i => (zq i : ℝ))
      ((1 / 2 : ℝ) ^ n) m w i neg ws =
      codeLabel c zq n m w i neg ((SrcCoupling.siteBlocks C hε zq n m₀).Y b₀ ws.2) := by
    intro i neg
    rw [hlab zq n m w i neg c ws hw1 rfl, codeLabel,
      edgeArr_siteBlock C hε zq n m₀ b₀ ws.2 hm w hb]
  simp only [literalGood, codeGood, mem_ofPred_eq, e]

/-! ### The separated-label independence -/

/-- **`SrcMeshOpen`'s fields `R` and `hind` for the pinned coarse field.** For every source
coupling and every profile `c`, with `R = sepR d` (uniform in the threshold, annulus and level),
the bad good-label events and the bad nice-label events of pairwise `R`-separated sites of one
sample are mutually independent under `i09P1 C`, on rational annuli. Inputs: §10's Theorem 11.1
inputs (`XferS11Inputs`, through the coupling's good event) and the cutoff sequence. -/
theorem srcMesh_hind_pinned (H : XferS11Inputs p) (hε : Tendsto ε atTop smallScales)
    (c : ℝ → ℝ) :
    ∀ T z r, RatDyadic z r → ∀ m,
      SeparatedLabelIndependence (i09P1 C)
        (fun b => (literalGood (fineEdgeNorm (i09E1 C) p.ξ.1 (pinGm1 C) c) T z r m b)ᶜ)
        (sepR p.d) ∧
      SeparatedLabelIndependence (i09P1 C)
        (fun b => (niceEvent (literalGood (fineEdgeNorm (i09E1 C) p.ξ.1 (pinGm1 C) c) T z r)
          m b)ᶜ) (sepR p.d) := by
  intro T z r hA m
  obtain ⟨hz, n, rfl⟩ := hA
  choose zq hzq using hz
  have hzeq : z = fun i => (zq i : ℝ) := funext hzq
  subst hzeq
  have := isProbabilityMeasure_i09P1 C
  have := C.prob
  have hgood := i09P1_ae_of_ae C (ae_siteLabel C H hε)
  have hindS := fun S hS => siteBlocks_iIndepFun_i09P1 C hε zq n m S hS
  constructor
  · intro S hS
    refine iIndepSet_of_ae_preimage (hindS S hS) _ (fun b => (codeGood c T zq n m b.1)ᶜ)
      (fun b => (measurableSet_codeGood c T zq n m b.1).compl) fun b => ?_
    filter_upwards [hgood] with ws hws
    have h : ws ∈ (literalGood (fineEdgeNorm (i09E1 C) p.ξ.1 (pinGm1 C) c) T (fun i => (zq i : ℝ))
        ((1 / 2 : ℝ) ^ n) m b.1)ᶜ ↔
        ws ∈ (fun ws => (SrcCoupling.siteBlocks C hε zq n m).Y b.1 ws.2) ⁻¹'
          (codeGood c T zq n m b.1)ᶜ := by
      simp only [mem_compl_iff, mem_preimage]
      rw [mem_literalGood_iff C hε c T zq n m b.1 ws hws.2 hws.1 (Or.inl rfl) b.1
        (closure_edgeCube_subset zq n m b.1)]
    exact propext h
  · intro S hS
    refine iIndepSet_of_ae_preimage (hindS S hS) _
      (fun b => (codeGood c T zq n m b.1 ∩
        ⋂ w : Zd p.d, ({_code | ¬ WithinInf 6 w (2 • b.1)} ∪ codeGood c T zq n (m + 1) w))ᶜ)
      (fun b => ((measurableSet_codeGood c T zq n m b.1).inter (MeasurableSet.iInter fun w =>
        (MeasurableSet.const _).union (measurableSet_codeGood c T zq n (m + 1) w))).compl)
      fun b => ?_
    filter_upwards [hgood] with ws hws
    have h : ws ∈ (niceEvent (literalGood (fineEdgeNorm (i09E1 C) p.ξ.1 (pinGm1 C) c) T
        (fun i => (zq i : ℝ)) ((1 / 2 : ℝ) ^ n)) m b.1)ᶜ ↔
        ws ∈ (fun ws => (SrcCoupling.siteBlocks C hε zq n m).Y b.1 ws.2) ⁻¹'
          (codeGood c T zq n m b.1 ∩
            ⋂ w : Zd p.d, ({_code | ¬ WithinInf 6 w (2 • b.1)} ∪ codeGood c T zq n (m + 1) w))ᶜ := by
      rw [niceEvent_eq']
      simp only [mem_compl_iff, mem_preimage, mem_inter_iff, mem_iInter, mem_union, mem_ofPred_eq]
      rw [mem_literalGood_iff C hε c T zq n m b.1 ws hws.2 hws.1 (Or.inl rfl) b.1
        (closure_edgeCube_subset zq n m b.1)]
      refine not_congr (and_congr_right' (forall_congr' fun w => ?_))
      by_cases hw : WithinInf 6 w (2 • b.1)
      · rw [mem_literalGood_iff C hε c T zq n m b.1 ws hws.2 hws.1 (Or.inr rfl) w
          (closure_edgeCube_succ_subset zq n m b.1 w hw)]
      · simp only [hw, not_false_eq_true, true_or]
    exact propext h

end Coupling

end PositiveQMetric.Bridges

#print axioms PositiveQMetric.Bridges.ae_siteLabel
#print axioms PositiveQMetric.Bridges.i09P1_ae_of_ae
#print axioms PositiveQMetric.Bridges.srcMesh_hind_pinned
