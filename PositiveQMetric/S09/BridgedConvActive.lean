import PositiveQMetric.S09.BridgedConvLocality
import PositiveQMetric.S09.BridgedActive

/-!
# The per-ε clause of the convolution objective reduced to active cells (bridged)

The convolution analogue of `BridgedGoodSet`/`BridgedActive`:
* `convGoodSet`/`convActiveGood`: configurations good for every kernel (sharp and convolution) before and
  after every refresh, with regular fine coordinates; measurable and of full measure;
* `convFootprint`/`convFree`: the footprint of a cell for the convolution objective (radius
  `s R_κ + 2^{-n} R_ρ` at scale `s`);
* `S09ConvBlockDataActive`: the block data with the increment required only at active cells of good
  configurations, for every near-minimizer selection; `blockDataAE_of_convActive` gives
  `S09CellBlockDataAE`;
* `network_bernstein_conv_cellActive`: Proposition 9.3 for the convolution objective with this
  remaining hypothesis.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open GaussianLQG GaussianLQG.GaussLp
open PositiveQMetric.Bridges
open scoped NNReal Classical

namespace PositiveQMetric

variable {d : ℕ} [NeZero d]

/-- The old fields of a copy-space configuration (regularized convolution realization). -/
def convOldFields (Kn : NoiseKernel d) (ρ : Mollifier d) (Mb n K : ℕ)
    (p : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord)) :
    (ℕ → C(Space d, ℝ)) × C(Space d, ℝ) :=
  convRcR Kn ρ Mb n K (p.1, blockMerge (cellEnum d K Mb) (fun j => copyZ j p.2))

/-- The footprint of a cell for the convolution objective. -/
def convFootprint (d K Mb : ℕ) (Rk a : ℝ) (S : CellIdx d K Mb) : Set (Space d) :=
  {t | ∃ p ∈ cellRegion d K Mb S, 0 < p.1 ∧ ‖t - p.2‖ < p.1 * Rk + a}

/-- The open set of points that the refresh of a cell does not reach. -/
def convFree (d K Mb : ℕ) (Rk a : ℝ) (S : CellIdx d K Mb) : Set (Space d) :=
  (closure (convFootprint d K Mb Rk a S))ᶜ

omit [NeZero d] in
theorem isOpen_convFree (d K Mb : ℕ) (Rk a : ℝ) (S : CellIdx d K Mb) :
    IsOpen (convFree d K Mb Rk a S) :=
  isClosed_closure.isOpen_compl

omit [NeZero d] in
theorem convFree_foot {K Mb : ℕ} {Rk a : ℝ} {S : CellIdx d K Mb} {t : Space d}
    (ht : t ∈ convFree d K Mb Rk a S) :
    ∀ p ∈ cellRegion d K Mb S, 0 < p.1 → p.1 * Rk + a ≤ ‖t - p.2‖ := by
  intro p hp hp0
  by_contra hlt
  exact ht (subset_closure ⟨p, hp, hp0, lt_of_not_ge hlt⟩)

/-- Configurations good for every kernel before and after every refresh. -/
def convGoodSet (Kn : NoiseKernel d) (ρ : Mollifier d) (K Mb : ℕ) :
    Set (Coord × CopySpace (fun _ : CellIdx d K Mb => Coord)) :=
  {p | (∀ c, CoordGood (cellSplitBasis d K Mb) (allKernels Kn (convKernelMap Kn ρ) c)
      (cellOld d K Mb p)) ∧
    ∀ S c, CoordGood (cellSplitBasis d K Mb) (allKernels Kn (convKernelMap Kn ρ) c)
      (cellNew d K Mb S p)}

theorem convGoodSet_full (Kn : NoiseKernel d) (ρ : Mollifier d) (K Mb : ℕ) :
    MeasurableSet (convGoodSet Kn ρ K Mb) ∧
      (stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))) (convGoodSet Kn ρ K Mb)ᶜ = 0 := by
  have hs := cellSplit_spec d K Mb
  obtain ⟨h𝒢, h𝒢c⟩ := coordGoodT_full hs.orth hs.complete Kn (termCanonical_conv Kn ρ)
  have hg : ∀ᵐ y ∂stdP, ∀ c, CoordGood (cellSplitBasis d K Mb)
      (allKernels Kn (convKernelMap Kn ρ) c) y := by
    have : ∀ᵐ y ∂stdP, y ∈ {y : Coord | ∀ c, CoordGood (splitBasis (coarseBasis d (cutoffScale K))
        (cellFineBasis d K Mb)) (allKernels Kn (convKernelMap Kn ρ) c) y} := mem_ae_iff.2 h𝒢c
    exact this
  have hold := measurePreserving_cellOld d K Mb
  have hnew := measurePreserving_cellNew d K Mb
  have h1 : ∀ᵐ p ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))),
      ∀ c, CoordGood (cellSplitBasis d K Mb) (allKernels Kn (convKernelMap Kn ρ) c)
        (cellOld d K Mb p) :=
    ae_of_ae_map hold.measurable.aemeasurable (by rw [hold.map_eq]; exact hg)
  have h2 : ∀ S, ∀ᵐ p ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))),
      ∀ c, CoordGood (cellSplitBasis d K Mb) (allKernels Kn (convKernelMap Kn ρ) c)
        (cellNew d K Mb S p) :=
    fun S => ae_of_ae_map (hnew S).measurable.aemeasurable (by rw [(hnew S).map_eq]; exact hg)
  have hmeasG : ∀ c, MeasurableSet {y : Coord |
      CoordGood (cellSplitBasis d K Mb) (allKernels Kn (convKernelMap Kn ρ) c) y} := fun c =>
    measurableSet_coordGood _ _
  refine ⟨?_, ?_⟩
  · have e : convGoodSet Kn ρ K Mb = (⋂ c, cellOld d K Mb ⁻¹' {y : Coord |
        CoordGood (cellSplitBasis d K Mb) (allKernels Kn (convKernelMap Kn ρ) c) y}) ∩
        ⋂ S, ⋂ c, cellNew d K Mb S ⁻¹' {y : Coord |
          CoordGood (cellSplitBasis d K Mb) (allKernels Kn (convKernelMap Kn ρ) c) y} := by
      ext p
      simp [convGoodSet]
    rw [e]
    exact (MeasurableSet.iInter fun c => hold.measurable (hmeasG c)).inter
      (MeasurableSet.iInter fun S => MeasurableSet.iInter fun c => (hnew S).measurable (hmeasG c))
  · have hall : ∀ᵐ p ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))),
        p ∈ convGoodSet Kn ρ K Mb := by
      filter_upwards [h1, ae_all_iff.2 h2] with p hp1 hp2
      exact ⟨hp1, hp2⟩
    exact ae_iff.1 hall

/-- The good set for the per-ε clause of the convolution objective. -/
def convActiveGood (Kn : NoiseKernel d) (ρ : Mollifier d) (K Mb : ℕ) :
    Set (Coord × CopySpace (fun _ : CellIdx d K Mb => Coord)) :=
  convGoodSet Kn ρ K Mb ∩ {p | blockMerge (cellEnum d K Mb) (fun j => copyZ j p.2) ∈
    convFineGood Kn ρ K Mb ∧ ∀ S, blockMerge (cellEnum d K Mb)
      (Function.update (fun j => copyZ j p.2) S (copyZ' S p.2)) ∈ convFineGood Kn ρ K Mb}

theorem convActiveGood_full (Kn : NoiseKernel d) (ρ : Mollifier d) (K Mb : ℕ) :
    MeasurableSet (convActiveGood Kn ρ K Mb) ∧
      (stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))) (convActiveGood Kn ρ K Mb)ᶜ = 0 := by
  obtain ⟨hGm, hGc⟩ := convGoodSet_full Kn ρ K Mb
  have hFG := measurableSet_convFineGood Kn ρ K Mb
  have hq : MeasurePreserving (fun ω : CopySpace (fun _ : CellIdx d K Mb => Coord) =>
      blockMerge (cellEnum d K Mb) (copyFst ω)) (copyLaw (fun _ : CellIdx d K Mb => stdP)) stdP :=
    (measurePreserving_blockMerge (cellEnum d K Mb)).comp
      (copySpace_fst_measurePreserving (fun _ : CellIdx d K Mb => stdP))
  have hsnd := measurePreserving_snd (μ := stdP) (ν := copyLaw (fun _ : CellIdx d K Mb => stdP))
  have hold : MeasurePreserving (fun p : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) =>
      blockMerge (cellEnum d K Mb) (fun j => copyZ j p.2))
      (stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))) stdP := hq.comp hsnd
  have hnew : ∀ S, MeasurePreserving (fun p : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) =>
      blockMerge (cellEnum d K Mb) (Function.update (fun j => copyZ j p.2) S (copyZ' S p.2)))
      (stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))) stdP := by
    intro S
    have h := (hq.comp (measurePreserving_copySwap S)).comp hsnd
    have hfun : ((fun ω : CopySpace (fun _ : CellIdx d K Mb => Coord) =>
        blockMerge (cellEnum d K Mb) (copyFst ω)) ∘ copySwap S) ∘ Prod.snd =
        fun p : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) =>
          blockMerge (cellEnum d K Mb) (Function.update (fun j => copyZ j p.2) S (copyZ' S p.2)) := by
      funext p
      simp only [Function.comp_apply]
      rw [update_eq_copySwap]
    rwa [hfun] at h
  have hFGae := ae_convFineGood Kn ρ K Mb
  have h1 : ∀ᵐ p ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))),
      blockMerge (cellEnum d K Mb) (fun j => copyZ j p.2) ∈ convFineGood Kn ρ K Mb :=
    ae_of_ae_map hold.measurable.aemeasurable (by rw [hold.map_eq]; exact hFGae)
  have h2 : ∀ S, ∀ᵐ p ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))),
      blockMerge (cellEnum d K Mb) (Function.update (fun j => copyZ j p.2) S (copyZ' S p.2)) ∈
        convFineGood Kn ρ K Mb :=
    fun S => ae_of_ae_map (hnew S).measurable.aemeasurable (by rw [(hnew S).map_eq]; exact hFGae)
  have hG' : ∀ᵐ p ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))),
      p ∈ convGoodSet Kn ρ K Mb := by
    rw [ae_iff]
    exact hGc
  have hall : ∀ᵐ p ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))),
      p ∈ convActiveGood Kn ρ K Mb := by
    filter_upwards [hG', h1, ae_all_iff.2 h2] with p hp1 hp2 hp3
    exact ⟨hp1, hp2, hp3⟩
  have e : convActiveGood Kn ρ K Mb = convGoodSet Kn ρ K Mb ∩
      ((fun p : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) =>
        blockMerge (cellEnum d K Mb) (fun j => copyZ j p.2)) ⁻¹' convFineGood Kn ρ K Mb ∩
      ⋂ S, (fun p : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) =>
        blockMerge (cellEnum d K Mb) (Function.update (fun j => copyZ j p.2) S (copyZ' S p.2))) ⁻¹'
          convFineGood Kn ρ K Mb) := by
    ext p
    simp [convActiveGood]
  refine ⟨?_, ae_iff.1 hall⟩
  rw [e]
  exact hGm.inter ((hold.measurable hFG).inter
    (MeasurableSet.iInter fun S => (hnew S).measurable hFG))

/-- The per-ε block data of the convolution objective with the increment required only at active
cells of good configurations. -/
def S09ConvBlockDataActive (Kn : NoiseKernel d) (ρ : Mollifier d) (Mb n K : ℕ)
    (T : NetworkGeometry d) (α : ℝ) (Cs : Scale) (lamP : NetworkPenaltyParameter) (Rk Rρ : ℝ)
    (G : Coord → ℝ) (X : CellIdx d K Mb → Coord → ℝ) (R s : ℝ)
    (m L : ℕ) (C aT ξ k Eexp Θ carm Dδ Bx Cent Aco : ℝ) (q : ℕ) : Prop :=
  ∃ (Fx : CellIdx d K Mb → CopySpace (fun _ : CellIdx d K Mb => Coord) → ℝ)
    (Pc : Fin 2 → CellIdx d K Mb → Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) → ℝ)
    (M : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) → ℝ),
    (∀ S, Measurable (Fx S)) ∧ (∀ ω S, 0 ≤ Fx S ω) ∧
    (∀ S, Integrable (fun ω => Fx S ω ^ (2 * q)) (copyLaw (fun _ : CellIdx d K Mb => stdP))) ∧
    (∀ S, (∫ ω, Fx S ω ^ (2 * q) ∂(copyLaw (fun _ : CellIdx d K Mb => stdP))) ≤ Real.exp (Eexp * L)) ∧
    Integrable (fun p => M p ^ 2) (stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))) ∧
    (∫ p, M p ^ 2 ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP)))) ≤ (Aco * ((K : ℝ) + s + L + 1)) ^ 2 ∧
    (∀ p i S, 1 ≤ Pc i S p) ∧ (∀ p i S, Pc i S p ≤ M p) ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ 2 * Cs.val →
      ∀ NM : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) → MarkedPolygonalNetwork T,
      (∀ p, (NM p).objective (s06_fieldDensity ξ (convOldFields Kn ρ Mb n K p).2)
          (fun i => s06_fieldBarrier (convOldFields Kn ρ Mb n K p).1 m n (T.center i) α) Cs lamP ≤
        networkF T (s06_fieldDensity ξ (convOldFields Kn ρ Mb n K p).2)
          (fun i => s06_fieldBarrier (convOldFields Kn ρ Mb n K p).1 m n (T.center i) α) Cs lamP +
            ε) →
      ∃ (u θ : CellIdx d K Mb → Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) → ℝ) (xf dd : Fin 2 → CellIdx d K Mb → Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) → ℝ),
        (∀ S, Measurable (u S)) ∧ (∀ S p, 0 ≤ u S p) ∧
        (∀ S h ω, u S (h, ω) ≤ (k * R * Fx S ω) *
          (Real.exp (C * G h) * min 1 ((2 : ℝ) ^ (-aT * (K : ℝ)) * Real.exp (ξ * X S h)))) ∧
        (∀ h ω, ∑ S, u S (h, ω) ≤
          k * R * (Finset.univ.sup' Finset.univ_nonempty fun S' => Fx S' ω) *
            Real.exp (C * G h)) ∧
        (∀ S, Measurable (θ S)) ∧ (∀ p S, 0 ≤ θ S p) ∧ (∀ p, ∑ S, θ S p ≤ Θ) ∧
        (∀ i S, Measurable (dd i S)) ∧
        (∀ S ω, Integrable (fun h => dd 0 S (h, ω) + dd 1 S (h, ω)) stdP) ∧
        (∀ p i S, 0 ≤ xf i S p) ∧ (∀ p i S, xf i S p ≤ Dδ * (2 : ℝ) ^ ((m : ℝ) - K)) ∧
        (∀ p i, ∑ S, xf i S p ≤ Bx) ∧ (∀ p i S, 0 ≤ dd i S p) ∧
        (∀ p i S, xf i S p = 0 → dd i S p = 0) ∧
        (∀ p i S, 0 < xf i S p → dd i S p ≤ Cent * xf i S p *
          (Pc i S p + Real.log (Dδ * (2 : ℝ) ^ ((m : ℝ) - K) / xf i S p))) ∧
        (∀ S h ω, (h, ω) ∈ convActiveGood Kn ρ K Mb →
          ¬ (NM (h, ω)).graph.trace ⊆ convFree d K Mb Rk ((dyadicScale (n : ℝ≥0)).1 * Rρ) S →
          max (s06_logRatioF T ξ α m n Cs lamP (convRcR Kn ρ Mb n K
            (h, blockMerge (cellEnum d K Mb) (Function.update (fun j => copyZ j ω) S (copyZ' S ω))))
            - s06_logRatioF T ξ α m n Cs lamP (convRcR Kn ρ Mb n K
              (h, blockMerge (cellEnum d K Mb) (fun j => copyZ j ω)))) 0 ≤
            u S (h, ω) + (R * (2 : ℝ) ^ (-carm * L)) * Real.exp (C * G h) * θ S (h, ω) +
              lamP.val * (dd 0 S (h, ω) + dd 1 S (h, ω)) + Real.log (1 + ε / (2 * Cs.val)))

/-- **The per-ε clause from active cells (convolution objective).** -/
theorem blockDataAE_of_convActive (Kn : NoiseKernel d) {Rk : ℝ}
    (hK : ∀ v : Space d, Rk ≤ ‖v‖ → Kn.1 v = 0) (ρ : Mollifier d) {Rρ : ℝ} (hRρ : 0 ≤ Rρ)
    (hρ : tsupport (ρ.1 : Space d → ℝ) ⊆ Metric.closedBall 0 Rρ) {Mb n K m : ℕ} (hmK : m ≤ K)
    (T : NetworkGeometry d) (ξ α : ℝ) (Cs : Scale) (lamP : NetworkPenaltyParameter)
    {G : Coord → ℝ} {X : CellIdx d K Mb → Coord → ℝ} {R s : ℝ} {L : ℕ}
    {C aT k N gc Eexp Θ carm Dδ Bx Cent Aco : ℝ} {q : ℕ} (hR : 0 ≤ R)
    (h : S09ConvBlockDataActive Kn ρ Mb n K T α Cs lamP Rk Rρ G X R s m L C aT ξ k Eexp Θ carm Dδ
      Bx Cent Aco q) :
    S09CellBlockDataAE (fun _ : CellIdx d K Mb => stdP)
      (fun p => s06_logRatioF T ξ α m n Cs lamP
        (convRcR Kn ρ Mb n K (p.1, blockMerge (cellEnum d K Mb) p.2)))
      G X R s lamP.val m K L Cs.val C aT ξ k N gc Eexp Θ carm Dδ Bx Cent Aco q := by
  obtain ⟨Fx, Pc, M, hFm, hF0, hFi, hFmom, hM2, hMmom, hP1, hPM, hε⟩ := h
  obtain ⟨hAm, hAc⟩ := convActiveGood_full Kn ρ K Mb
  refine ⟨Fx, Pc, M, convActiveGood Kn ρ K Mb, hAm, hAc, hFm, hF0, hFi, hFmom, hM2, hMmom, hP1,
    hPM, fun ε hε0 hε2 => ?_⟩
  obtain ⟨Gs, hGs⟩ := exists_network_enumeration T
  let w : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) → NetworkDensity d := fun p =>
    s06_fieldDensity ξ (convOldFields Kn ρ Mb n K p).2
  let Z : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) → Fin 2 → NetworkBarrier d :=
    fun p i => s06_fieldBarrier (convOldFields Kn ρ Mb n K p).1 m n (T.center i) α
  let obj : ℕ → Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) → ℝ := fun j p =>
    (Gs j).objective (w p) (Z p) Cs lamP
  let F : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) → ℝ := fun p =>
    networkF T (w p) (Z p) Cs lamP
  have hF : ∀ p, F p = ⨅ j, obj j p := fun p => hGs _ _ _ _
  let NM : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) → MarkedPolygonalNetwork T :=
    fun p => Gs (countableNearMinIndex obj F hF hε0 p)
  have hNM : ∀ p, (NM p).objective (w p) (Z p) Cs lamP ≤ F p + ε := fun p =>
    (countableNearMinIndex_spec obj F hF hε0 p).le
  obtain ⟨u, θ, xf, dd, hum, hu0, hub, husum, hθm, hθ0, hθs, hdm, hdi, hxf0, hxfle, hxfs, hd0,
    hxd, hdxf, hinc⟩ := hε ε hε0 hε2 NM hNM
  refine ⟨u, θ, xf, dd, hum, hu0, hub, husum, hθm, hθ0, hθs, hdm, hdi, hxf0, hxfle, hxfs, hd0,
    hxd, hdxf, ?_⟩
  intro S h ω hA
  by_cases hact : (NM (h, ω)).graph.trace ⊆ convFree d K Mb Rk ((dyadicScale (n : ℝ≥0)).1 * Rρ) S
  · have e1 : convRcR Kn ρ Mb n K (h, blockMerge (cellEnum d K Mb) (fun j => copyZ j ω)) =
        convRc Kn ρ Mb n K (h, blockMerge (cellEnum d K Mb) (fun j => copyZ j ω)) :=
      convRcR_of_mem _ hA.2.1
    have e2 : convRcR Kn ρ Mb n K (h, blockMerge (cellEnum d K Mb)
        (Function.update (fun j => copyZ j ω) S (copyZ' S ω))) =
        convRc Kn ρ Mb n K (h, blockMerge (cellEnum d K Mb)
          (Function.update (fun j => copyZ j ω) S (copyZ' S ω))) :=
      convRcR_of_mem _ (hA.2.2 S)
    have hnear := hNM (h, ω)
    simp only [w, Z, F, convOldFields] at hnear
    rw [e1] at hnear
    have hinc' := conv_inactive_increment Kn hK ρ hRρ hρ hmK T ξ α Cs lamP h (fun j => copyZ j ω) S
      (copyZ' S ω) (isOpen_convFree d K Mb Rk ((dyadicScale (n : ℝ≥0)).1 * Rρ) S) (fun t ht => convFree_foot ht) hA.1.1 (hA.1.2 S)
      hε0.le (NM (h, ω)) hnear hact
    show max (s06_logRatioF T ξ α m n Cs lamP (convRcR Kn ρ Mb n K (h, blockMerge (cellEnum d K Mb)
        (Function.update (fun j => copyZ j ω) S (copyZ' S ω)))) -
      s06_logRatioF T ξ α m n Cs lamP (convRcR Kn ρ Mb n K
        (h, blockMerge (cellEnum d K Mb) (fun j => copyZ j ω)))) 0 ≤ _
    rw [e1, e2]
    have hθt : 0 ≤ (R * (2 : ℝ) ^ (-carm * L)) * Real.exp (C * G h) * θ S (h, ω) :=
      mul_nonneg (mul_nonneg (mul_nonneg hR (Real.rpow_pos_of_pos two_pos _).le)
        (Real.exp_pos _).le) (hθ0 _ S)
    have hlam : 0 ≤ lamP.val := le_trans zero_le_one lamP.property
    have hdt : 0 ≤ lamP.val * (dd 0 S (h, ω) + dd 1 S (h, ω)) :=
      mul_nonneg hlam (add_nonneg (hd0 _ 0 S) (hd0 _ 1 S))
    have hu := hu0 S (h, ω)
    linarith
  · exact hinc S h ω hA hact

end PositiveQMetric

#print axioms PositiveQMetric.convActiveGood_full
#print axioms PositiveQMetric.blockDataAE_of_convActive
