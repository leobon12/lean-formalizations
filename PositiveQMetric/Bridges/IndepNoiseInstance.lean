import PositiveQMetric.Bridges.IndepTransport
import PositiveQMetric.Bridges.IndepAnnulusBlocks
import PositiveQMetric.Bridges.IndepArrayConsumers
import PositiveQMetric.S11.NoiseKeepingHstageFinal
import PositiveQMetric.S12.BridgedGeometry

/-!
# INDEP-1: the repaired input `ArrayBlocks` proved on the noise-keeping coupling

On PR-SV-11's noise-keeping coupling `C : SrcCoupling p ε I2 I8` of the white-noise source model:

* the canonical metric is `D x = toFin (lfppBorelMetric x)` (Proposition 12.3's limit, Borel
  version, on S14's carrier);
* the fine metric of the rational annulus `a = (z, n)` (radius `r = 2^{-n}`) is
  `e^{-ξ G}·D`, where `G = Glim (n + g)` is the coupling's limiting coarse correction at scale
  `r 2^{-g}` (`fineMetric`).

`arrayBlocks_noiseCoupling`: `ArrayBlocks C.P fineMetric fineMetric (e24WorkRegion d) (1/64)` holds
with no input beyond the coupling's good event. That event comes from §10's Theorem 11.1 inputs and
§8 through `ae_cubeGood`. The assembly:

* blocks: `SrcCoupling.annulusBlocks` (per-annulus white-noise locality, independence);
* open sets: polycubes `ratExhaust (annRegion a) k` containing the test band, resp. the compact
  `workingExhaustion j` (`exists_ratExhaust_superset`);
* decoders: `fineArrayLim` of the block code (dense indices near `0`, polycubes inside the set);
* identification:
  `SrcCoupling.ae_fineArray` (SV-12.13 for the coarse-deleted metric),
  then `internal_weighted`, `weightedDistOn_toFin` (carrier),
  `bridged_weighted_intrinsic_eq_rationalEnvelope` (Proposition 12.11 / (12.6) on the
  realization), and `envArr_eq_rationalEnvelope`.

The pair is `(D, D)`: the coupling carries one canonical metric (finding F9 in the report).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Metric Classical
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric.Bridges

open Assembly S11 S14
open PositiveQMetric.S11.SrcCoupling (ratExhaust closure_ratExhaust_subset monotone_ratExhaust
  iUnion_ratExhaust)

variable {d : ℕ}

/-! ### Polycubes between compact and open sets -/

theorem exists_ratExhaust_superset {K O : Set (Space d)} (hK : IsCompact K) (hO : IsOpen O)
    (hKO : K ⊆ O) : ∃ k, K ⊆ (ratExhaust O k).openSet := by
  have hcov : K ⊆ ⋃ k, (ratExhaust O k).openSet := by
    rw [iUnion_ratExhaust hO]; exact hKO
  obtain ⟨k, hk⟩ := hK.elim_directed_cover (fun k => (ratExhaust O k).openSet)
    (fun k => (ratExhaust O k).isOpen) hcov (monotone_ratExhaust O).directed_le
  exact ⟨k, hk⟩

/-- The test band of an annulus in `Space d` coordinates. -/
def bandS (a : RatAnnulus d) : Set (Space d) := coordEquiv d '' testBand (WithLp.ofLp a.center) a.radius

/-- The compact exhaustion in `Space d` coordinates. -/
def exS (a : RatAnnulus d) (j : ℕ) : Set (Space d) :=
  coordEquiv d '' workingExhaustion (WithLp.ofLp a.center) a.radius j

theorem isCompact_coordImage {S : Set (Fin d → ℝ)} (hS : IsCompact S) :
    IsCompact (coordEquiv d '' S) := hS.image (continuous_coordEquiv d)

theorem isCompact_testBand (z : Fin d → ℝ) (r : ℝ) : IsCompact (testBand z r) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · unfold testBand
    exact (isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))).inter
      (isClosed_le (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const)
  · refine (Metric.isBounded_closedBall (x := z) (r := 2 * r)).subset fun x hx => ?_
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hx.2

theorem isCompact_workingExhaustion (z : Fin d → ℝ) (r : ℝ) (j : ℕ) :
    IsCompact (workingExhaustion z r j) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · unfold workingExhaustion
    exact (isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))).inter
      (isClosed_le (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const)
  · refine (Metric.isBounded_closedBall (x := z) (r := 4 * |r|)).subset fun x hx => ?_
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h3 : -(r / ((j : ℝ) + 3)) ≤ |r| := by
      have h4 : |r / ((j : ℝ) + 3)| ≤ |r| := by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (j : ℝ) + 3)]
        exact div_le_self (abs_nonneg r) (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
      exact (neg_le_abs _).trans h4
    linarith [hx.2, le_abs_self r]

theorem coordEquiv_mem_annRegion {a : RatAnnulus d} {x : Fin d → ℝ} :
    coordEquiv d x ∈ annRegion a ↔ x ∈ workingAnnulus (WithLp.ofLp a.center) a.radius :=
  Iff.rfl

theorem bandS_subset (a : RatAnnulus d) : bandS a ⊆ annRegion a := by
  rintro _ ⟨x, hx, rfl⟩
  have hr := a.radius.2
  exact coordEquiv_mem_annRegion.mpr (testBand_subset_workingAnnulus _ hr hx)

theorem exS_subset (a : RatAnnulus d) (j : ℕ) : exS a j ⊆ annRegion a := by
  rintro _ ⟨x, hx, rfl⟩
  exact coordEquiv_mem_annRegion.mpr (workingExhaustion_subset _ a.radius.2 j hx)

theorem isOpen_annRegion (a : RatAnnulus d) : IsOpen (annRegion a) := by
  have hc : Continuous fun x : Space d => ‖WithLp.ofLp x - WithLp.ofLp a.center‖ :=
    continuous_norm.comp ((PiLp.continuous_ofLp 2 _).sub continuous_const)
  exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)

/-- The polycube around the test band. -/
def U0S (a : RatAnnulus d) : RationalPolycube d :=
  ratExhaust (annRegion a) (exists_ratExhaust_superset (isCompact_coordImage
    (isCompact_testBand (WithLp.ofLp a.center) a.radius)) (isOpen_annRegion a) (bandS_subset a)).choose

/-- The polycube around the `j`-th compact set. -/
def UjS (a : RatAnnulus d) (j : ℕ) : RationalPolycube d :=
  ratExhaust (annRegion a) (exists_ratExhaust_superset (isCompact_coordImage
    (isCompact_workingExhaustion (WithLp.ofLp a.center) a.radius j)) (isOpen_annRegion a)
      (exS_subset a j)).choose

theorem bandS_subset_U0S (a : RatAnnulus d) : bandS a ⊆ (U0S a).openSet :=
  (exists_ratExhaust_superset (isCompact_coordImage
    (isCompact_testBand (WithLp.ofLp a.center) a.radius)) (isOpen_annRegion a)
      (bandS_subset a)).choose_spec

theorem exS_subset_UjS (a : RatAnnulus d) (j : ℕ) : exS a j ⊆ (UjS a j).openSet :=
  (exists_ratExhaust_superset (isCompact_coordImage
    (isCompact_workingExhaustion (WithLp.ofLp a.center) a.radius j)) (isOpen_annRegion a)
      (exS_subset a j)).choose_spec

theorem polycube_subset_annRegion (a : RatAnnulus d) (k : ℕ) :
    (ratExhaust (annRegion a) k).openSet ⊆ annRegion a :=
  subset_closure.trans (closure_ratExhaust_subset _ k)

/-- A natural bound for a polycube. -/
def polyBound (V : RationalPolycube d) : ℕ := (exists_nat_bound_polycube V).choose

theorem polyBound_spec (V : RationalPolycube d) : ∀ x ∈ V.openSet, ‖x‖ < polyBound V :=
  (exists_nat_bound_polycube V).choose_spec

/-! ### Decoding a block code -/

/-- Read a block code at the fine indices of an annulus. -/
def decodeY (c : FineBlockCode) : FIdx d → ℝ≥0∞ :=
  fun j => c (Encodable.encode (j.2 : BlkIdx d))

theorem measurable_decodeY : Measurable (decodeY (d := d)) :=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _

/-- The radius index: `radIdx (2^{-n}) = n`. -/
def radIdx (r : ℝ) : ℕ := Nat.floor (Real.logb 2 r⁻¹)

theorem radIdx_radius (a : RatAnnulus d) : radIdx (a.radius : ℝ) = a.2 := by
  unfold radIdx
  change Nat.floor (Real.logb 2 (((1 / 2 : ℝ) ^ a.2)⁻¹)) = a.2
  rw [one_div, inv_pow, inv_inv, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  exact Nat.floor_natCast a.2

section Coupling

variable {p : Parameters} {ε : ℕ → Scale} {I2 : S11Prop112 p ε} {I8 : S11Prop82 p ε}

/-- The decoded array of a polycube, at the annulus' fine scale. -/
def blockArray (g : ℕ) (a : RatAnnulus p.d) (V : RationalPolycube p.d) (c : FineBlockCode) :
    RatArr p.d :=
  fun pq => fineArrayLim (decodeY c) (a.2 + g) V.openSet (polyBound V) pq

theorem measurable_blockArray (g : ℕ) (a : RatAnnulus p.d) (V : RationalPolycube p.d) :
    Measurable (blockArray g a V) :=
  measurable_pi_iff.mpr fun pq => (measurable_fineArrayLim _ _ _ pq).comp measurable_decodeY

/-- The coupling's coarse correction at the annulus scale, on S14's carrier. -/
def Gfin (C : SrcCoupling p ε I2 I8) (g : ℕ) (r : ℝ) (x : S11NSpace p.d I8.Core (FIdx p.d))
    (y : Fin p.d → ℝ) : ℝ :=
  C.Glim (radIdx r + g) x (coordEquiv p.d y)

/-- The canonical metric on S14's carrier. -/
def Dfin (C : SrcCoupling p ε I2 I8) (x : S11NSpace p.d I8.Core (FIdx p.d)) :
    LSCMetric (Fin p.d → ℝ) :=
  S14.LSCMetric.toFin (C.toPairing.base.lfppBorelMetric x)

/-- The decoded block array agrees with the coupling's limiting fine coordinates. -/
theorem blockArray_eq (C : SrcCoupling p ε I2 I8) (hε : Tendsto ε atTop smallScales) {g : ℕ}
    (hg : srcR p.d * (1 / 2 : ℝ) ^ g ≤ 1 / 8) (a : RatAnnulus p.d) (V : RationalPolycube p.d)
    (hV : V.openSet ⊆ annRegion a) (x : S11NSpace p.d I8.Core (FIdx p.d)) (pq : RatPair p.d) :
    blockArray g a V ((SrcCoupling.annulusBlocks C hε hg).Y a x) pq =
      fineArrayLim (C.fineLim x) (a.2 + g) V.openSet (polyBound V) pq := by
  unfold blockArray fineArrayLim fineArrayAt
  congr 1
  funext m
  refine iInf_congr fun V' => ?_
  exact congrArg (C.fineLim x) (blkSel_encode g a
    ((coarseIdx (0 : C(Space p.d, ℝ)) (polyBound V) m, V'.1, pq.1, pq.2) : BlkIdx p.d)
    (V'.2.2.2.2.trans hV))

/-- **The identification on one polycube, at a good outcome.** -/
theorem blockArray_ident (C : SrcCoupling p ε I2 I8) (hε : Tendsto ε atTop smallScales) {g : ℕ}
    (hg : srcR p.d * (1 / 2 : ℝ) ^ g ≤ 1 / 8) {k₀ : ℕ} (x : S11NSpace p.d I8.Core (FIdx p.d))
    (hx : C.toPairing.base.Good k₀ x)
    (hfa : ∀ (s : ℕ) (U : RationalPolycube p.d) (N : ℕ), (∀ y ∈ U.openSet, ‖y‖ < N) →
      ∀ (pq : (Fin p.d → ℚ) × (Fin p.d → ℚ)), HigherDimLFPP.ratPt pq.1 ∈ U.openSet →
        HigherDimLFPP.ratPt pq.2 ∈ U.openSet →
        Tendsto (fun m => fineArrayAt (C.fineLim x) s U.openSet N pq m) atTop
          (𝓝 ((C.toPairing.base.lfppBorelMetric x).toExtMetric.weightedDistOn
            (fun z => Real.exp (-p.ξ.1 * C.Glim s x z)) U.openSet
            (HigherDimLFPP.ratPt pq.1, HigherDimLFPP.ratPt pq.2))))
    (M : LSCMetric (Fin p.d → ℝ)) (hM : M = Dfin C x)
    (a : RatAnnulus p.d)
    (hGx : Continuous ((fun y => Real.exp (-p.ξ.1 * Gfin C g a.radius x y)) ∘ M.toExtMetric.val))
    (V : RationalPolycube p.d) (hV : V.openSet ⊆ annRegion a) (x' y' : Fin p.d → ℝ)
    (hx' : coordEquiv p.d x' ∈ V.openSet) (hy' : coordEquiv p.d y' ∈ V.openSet) :
    envArr (blockArray g a V ((SrcCoupling.annulusBlocks C hε hg).Y a x)) x' y' =
      internalEDist ((M.toExtMetric.weighted _ hGx (fun _ => Real.exp_pos _)).pt ''
          (coordEquiv p.d ⁻¹' V.openSet))
        ((M.toExtMetric.weighted _ hGx (fun _ => Real.exp_pos _)).pt x')
        ((M.toExtMetric.weighted _ hGx (fun _ => Real.exp_pos _)).pt y') := by
  have hd3 : 3 ≤ p.d := p.dimension
  have hd : 0 < p.d := by omega
  set s := a.2 + g with hs
  set ρr := C.toPairing.base.realizationAt k₀ x hx with hρr
  have hB : C.toPairing.base.lfppBorelMetric x = ρr.metric hd :=
    C.toPairing.base.lfppBorelMetric_eq hx hd
  set w : Space p.d → ℝ := fun z => Real.exp (-p.ξ.1 * C.Glim s x z) with hwdef
  have hwc : Continuous w := Real.continuous_exp.comp (continuous_const.mul (C.Glim s x).continuous)
  have hwpos : ∀ z, 0 < w z := fun z => Real.exp_pos _
  have hval := sv12_continuous_val (ρr.metric hd) (ρr.metricBallsBoundedInput hd)
  set f : V.openSet × V.openSet → ℝ≥0∞ :=
    ((ρr.limit hd).weighted w (hwc.comp hval) hwpos).internal V.openSet with hfdef
  -- the weight on S14's carrier is `w ∘ coordEquiv`
  have hw' : (fun y => Real.exp (-p.ξ.1 * Gfin C g a.radius x y)) =
      fun y => w (coordEquiv p.d y) := by
    funext y
    simp only [Gfin, hwdef, hs, radIdx_radius]
  -- right-hand side
  have hR : internalEDist ((M.toExtMetric.weighted _ hGx (fun _ => Real.exp_pos _)).pt ''
        (coordEquiv p.d ⁻¹' V.openSet))
        ((M.toExtMetric.weighted _ hGx (fun _ => Real.exp_pos _)).pt x')
        ((M.toExtMetric.weighted _ hGx (fun _ => Real.exp_pos _)).pt y') =
      f (⟨coordEquiv p.d x', hx'⟩, ⟨coordEquiv p.d y', hy'⟩) := by
    have e1 := M.toExtMetric.internal_weighted _ hGx (fun _ => Real.exp_pos _)
      (coordEquiv p.d ⁻¹' V.openSet) ⟨x', hx'⟩ ⟨y', hy'⟩
    change (M.toExtMetric.weighted _ hGx _).internal _ (⟨x', hx'⟩, ⟨y', hy'⟩) = _
    rw [e1, hw', hM]
    unfold Dfin
    rw [weightedDistOn_toFin, hB]
    have e2 := (ρr.limit hd).internal_weighted w (hwc.comp hval) hwpos V.openSet
      ⟨coordEquiv p.d x', hx'⟩ ⟨coordEquiv p.d y', hy'⟩
    rw [hfdef, e2]
  -- left-hand side
  have hL : envArr (blockArray g a V ((SrcCoupling.annulusBlocks C hε hg).Y a x)) x' y' =
      rationalEnvelope V.openSet f (⟨coordEquiv p.d x', hx'⟩, ⟨coordEquiv p.d y', hy'⟩) := by
    refine envArr_eq_rationalEnvelope V.isOpen f _ (fun pq hp hq => ?_) x' y' hx' hy'
    rw [blockArray_eq C hε hg a V hV x pq]
    have ht := hfa s V (polyBound V) (polyBound_spec V) pq hp hq
    unfold fineArrayLim
    rw [ht.liminf_eq, hB]
    exact ((ρr.limit hd).internal_weighted w (hwc.comp hval) hwpos V.openSet
      ⟨_, hp⟩ ⟨_, hq⟩).symm
  rw [hL, hR]
  exact (bridged_weighted_intrinsic_eq_rationalEnvelope hd3 ρr w hwc hwpos V.isOpen _).symm

/-- **`ArrayBlocks` proved on the noise-keeping coupling** for any version `D` of the canonical
metric (equal to `Dfin C` almost surely), with the coupling's coarse correction at the annulus
scale deleted. -/
def arrayBlocks_noiseCoupling (C : SrcCoupling p ε I2 I8) (hε : Tendsto ε atTop smallScales)
    {g : ℕ} (hg : srcR p.d * (1 / 2 : ℝ) ^ g ≤ 1 / 8) {k₀ : ℕ}
    (hgood : ∀ᵐ x ∂C.P, C.toPairing.base.Good k₀ x)
    (D : S11NSpace p.d I8.Core (FIdx p.d) → LSCMetric (Fin p.d → ℝ))
    (hD : ∀ᵐ x ∂C.P, D x = Dfin C x)
    (hGD : ∀ r x, Continuous ((fun y => Real.exp (-p.ξ.1 * Gfin C g r x y)) ∘
      (D x).toExtMetric.val)) :
    ArrayBlocks C.P
      (fun a x => (D x).toExtMetric.weighted _ (hGD a.radius x) (fun _ => Real.exp_pos _))
      (fun a x => (D x).toExtMetric.weighted _ (hGD a.radius x) (fun _ => Real.exp_pos _))
      (e24WorkRegion p.d) (1 / 64) where
  blocks := SrcCoupling.annulusBlocks C hε hg
  U0 a := coordEquiv p.d ⁻¹' (U0S a).openSet
  Uj a j := coordEquiv p.d ⁻¹' (UjS a j).openSet
  band_sub a := fun y hy => bandS_subset_U0S a ⟨y, hy, rfl⟩
  U0_sub a := fun y hy => coordEquiv_mem_annRegion.mp (polycube_subset_annRegion a _ hy)
  K_sub a j := fun y hy => exS_subset_UjS a j ⟨y, hy, rfl⟩
  Uj_sub a j := fun y hy => coordEquiv_mem_annRegion.mp (polycube_subset_annRegion a _ hy)
  ΦD0 a := blockArray g a (U0S a)
  ΦE0 a := blockArray g a (U0S a)
  ΦE a j := blockArray g a (UjS a j)
  meas_ΦD0 a := measurable_blockArray g a _
  meas_ΦE0 a := measurable_blockArray g a _
  meas_ΦE a j := measurable_blockArray g a _
  ident a := by
    filter_upwards [hgood, PositiveQMetric.Bridges.SrcCoupling.ae_fineArray C hε k₀ hgood, hD] with
      x hx hfa hDx
    have key := fun (V : RationalPolycube p.d) (hV : V.openSet ⊆ annRegion a) =>
      blockArray_ident C hε hg x hx hfa (D x) hDx a (hGD a.radius x) V hV
    exact ⟨fun x' hx' y' hy' => key _ (polycube_subset_annRegion a _) x' y' hx' hy',
      fun x' hx' y' hy' => key _ (polycube_subset_annRegion a _) x' y' hx' hy',
      fun j x' hx' y' hy' => key _ (polycube_subset_annRegion a _) x' y' hx' hy'⟩

end Coupling

end PositiveQMetric.Bridges

#print axioms PositiveQMetric.Bridges.blockArray_ident
#print axioms PositiveQMetric.Bridges.arrayBlocks_noiseCoupling
