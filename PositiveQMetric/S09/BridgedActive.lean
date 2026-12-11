import PositiveQMetric.S09.BridgedGoodSet

/-!
# The per-ε clause reduced to active cells (bridged, SV-09.19)

For a configuration `p` of the copy space, the old fields are `cellOldFields` (the regularized
realization at the old blocks). Given any `ε`-near-minimizing marked network `NM p` of the old
configuration, a cell `S` is *inactive* at `p` if `NM p` lies in the open set `cellFree d K Mb Rk S`
(the complement of the closure of the kernel footprint of the cell). On the good set
`cellActiveGood` (good configurations before and after every refresh, fine coordinates in
`cellFineGood`), refreshing an inactive cell raises `log(F/Cₙ)` by at most `log(1+ε/2Cₙ)`
(`cell_inactive_increment`), so the increment inequality holds there with any nonnegative data.

`S09CellBlockDataActive` asks for the increment inequality only at active cells and good
configurations, for every near-minimizer selection; `blockDataAE_of_active` gives
`S09CellBlockDataAE` with `A = cellActiveGood`, and `network_bernstein_actual_cellActive` is
Proposition 9.3 with this remaining hypothesis.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open GaussianLQG GaussianLQG.GaussLp
open PositiveQMetric.Bridges
open scoped NNReal Classical

namespace PositiveQMetric

variable {d : ℕ}

/-- The old fields of a copy-space configuration (regularized realization). -/
def cellOldFields (Kn : NoiseKernel d) (Mb n K : ℕ)
    (p : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord)) :
    (ℕ → C(Space d, ℝ)) × C(Space d, ℝ) :=
  cellRcR Kn Mb n K (p.1, blockMerge (cellEnum d K Mb) (fun j => copyZ j p.2))

/-- The kernel footprint of a cell. -/
def cellFootprint (d K Mb : ℕ) (Rk : ℝ) (S : CellIdx d K Mb) : Set (Space d) :=
  {t | ∃ p ∈ cellRegion d K Mb S, 0 < p.1 ∧ ‖t - p.2‖ < p.1 * Rk}

/-- The open set of points that the refresh of a cell does not reach. -/
def cellFree (d K Mb : ℕ) (Rk : ℝ) (S : CellIdx d K Mb) : Set (Space d) :=
  (closure (cellFootprint d K Mb Rk S))ᶜ

theorem isOpen_cellFree (d K Mb : ℕ) (Rk : ℝ) (S : CellIdx d K Mb) :
    IsOpen (cellFree d K Mb Rk S) :=
  isClosed_closure.isOpen_compl

theorem cellFree_foot {K Mb : ℕ} {Rk : ℝ} {S : CellIdx d K Mb} {t : Space d}
    (ht : t ∈ cellFree d K Mb Rk S) :
    ∀ p ∈ cellRegion d K Mb S, 0 < p.1 → p.1 * Rk ≤ ‖t - p.2‖ := by
  intro p hp hp0
  by_contra hlt
  exact ht (subset_closure ⟨p, hp, hp0, lt_of_not_ge hlt⟩)

/-- The good set for the per-ε clause. -/
def cellActiveGood (Kn : NoiseKernel d) (K Mb : ℕ) :
    Set (Coord × CopySpace (fun _ : CellIdx d K Mb => Coord)) :=
  cellGoodSet Kn K Mb ∩ {p | blockMerge (cellEnum d K Mb) (fun j => copyZ j p.2) ∈
    cellFineGood Kn K Mb ∧ ∀ S, blockMerge (cellEnum d K Mb)
      (Function.update (fun j => copyZ j p.2) S (copyZ' S p.2)) ∈ cellFineGood Kn K Mb}

theorem cellActiveGood_full [NeZero d] (Kn : NoiseKernel d) (K Mb : ℕ) :
    MeasurableSet (cellActiveGood Kn K Mb) ∧
      (stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))) (cellActiveGood Kn K Mb)ᶜ = 0 := by
  obtain ⟨hGm, hGc⟩ := cellGoodSet_full Kn K Mb
  have hFG := measurableSet_cellFineGood Kn K Mb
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
  have hFGae := ae_cellFineGood Kn K Mb
  have h1 : ∀ᵐ p ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))),
      blockMerge (cellEnum d K Mb) (fun j => copyZ j p.2) ∈ cellFineGood Kn K Mb :=
    ae_of_ae_map hold.measurable.aemeasurable (by rw [hold.map_eq]; exact hFGae)
  have h2 : ∀ S, ∀ᵐ p ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))),
      blockMerge (cellEnum d K Mb) (Function.update (fun j => copyZ j p.2) S (copyZ' S p.2)) ∈
        cellFineGood Kn K Mb :=
    fun S => ae_of_ae_map (hnew S).measurable.aemeasurable (by rw [(hnew S).map_eq]; exact hFGae)
  have hG' : ∀ᵐ p ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))),
      p ∈ cellGoodSet Kn K Mb := by
    rw [ae_iff]
    exact hGc
  have hall : ∀ᵐ p ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))),
      p ∈ cellActiveGood Kn K Mb := by
    filter_upwards [hG', h1, ae_all_iff.2 h2] with p hp1 hp2 hp3
    exact ⟨hp1, hp2, hp3⟩
  have e : cellActiveGood Kn K Mb = cellGoodSet Kn K Mb ∩
      ((fun p : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) =>
        blockMerge (cellEnum d K Mb) (fun j => copyZ j p.2)) ⁻¹' cellFineGood Kn K Mb ∩
      ⋂ S, (fun p : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) =>
        blockMerge (cellEnum d K Mb) (Function.update (fun j => copyZ j p.2) S (copyZ' S p.2))) ⁻¹'
          cellFineGood Kn K Mb) := by
    ext p
    simp [cellActiveGood]
  refine ⟨?_, ?_⟩
  · rw [e]
    exact hGm.inter ((hold.measurable hFG).inter
      (MeasurableSet.iInter fun S => (hnew S).measurable hFG))
  · exact ae_iff.1 hall

/-- The per-ε block data with the increment required only at active cells and good
configurations. -/
def S09CellBlockDataActive (Kn : NoiseKernel d) (Mb n K : ℕ) (T : NetworkGeometry d)
    (α : ℝ) (Cs : Scale) (lamP : NetworkPenaltyParameter) (Rk : ℝ)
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
      (∀ p, (NM p).objective (s06_fieldDensity ξ (cellOldFields Kn Mb n K p).2)
          (fun i => s06_fieldBarrier (cellOldFields Kn Mb n K p).1 m n (T.center i) α) Cs lamP ≤
        networkF T (s06_fieldDensity ξ (cellOldFields Kn Mb n K p).2)
          (fun i => s06_fieldBarrier (cellOldFields Kn Mb n K p).1 m n (T.center i) α) Cs lamP +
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
        (∀ S h ω, (h, ω) ∈ cellActiveGood Kn K Mb →
          ¬ (NM (h, ω)).graph.trace ⊆ cellFree d K Mb Rk S →
          max (s06_logRatioF T ξ α m n Cs lamP (cellRcR Kn Mb n K
            (h, blockMerge (cellEnum d K Mb) (Function.update (fun j => copyZ j ω) S (copyZ' S ω))))
            - s06_logRatioF T ξ α m n Cs lamP (cellRcR Kn Mb n K
              (h, blockMerge (cellEnum d K Mb) (fun j => copyZ j ω)))) 0 ≤
            u S (h, ω) + (R * (2 : ℝ) ^ (-carm * L)) * Real.exp (C * G h) * θ S (h, ω) +
              lamP.val * (dd 0 S (h, ω) + dd 1 S (h, ω)) + Real.log (1 + ε / (2 * Cs.val)))

/-- **The per-ε clause from active cells.** -/
theorem blockDataAE_of_active [NeZero d] (Kn : NoiseKernel d) {Rk : ℝ}
    (hK : ∀ v : Space d, Rk ≤ ‖v‖ → Kn.1 v = 0) {Mb n K m : ℕ} (hmK : m ≤ K)
    (T : NetworkGeometry d) (ξ α : ℝ) (Cs : Scale) (lamP : NetworkPenaltyParameter)
    {G : Coord → ℝ} {X : CellIdx d K Mb → Coord → ℝ} {R s : ℝ} {L : ℕ}
    {C aT k N gc Eexp Θ carm Dδ Bx Cent Aco : ℝ} {q : ℕ} (hR : 0 ≤ R)
    (h : S09CellBlockDataActive Kn Mb n K T α Cs lamP Rk G X R s m L C aT ξ k Eexp Θ carm Dδ Bx
      Cent Aco q) :
    S09CellBlockDataAE (fun _ : CellIdx d K Mb => stdP)
      (fun p => s06_logRatioF T ξ α m n Cs lamP
        (cellRcR Kn Mb n K (p.1, blockMerge (cellEnum d K Mb) p.2)))
      G X R s lamP.val m K L Cs.val C aT ξ k N gc Eexp Θ carm Dδ Bx Cent Aco q := by
  obtain ⟨Fx, Pc, M, hFm, hF0, hFi, hFmom, hM2, hMmom, hP1, hPM, hε⟩ := h
  obtain ⟨hAm, hAc⟩ := cellActiveGood_full Kn K Mb
  refine ⟨Fx, Pc, M, cellActiveGood Kn K Mb, hAm, hAc, hFm, hF0, hFi, hFmom, hM2, hMmom, hP1,
    hPM, fun ε hε0 hε2 => ?_⟩
  obtain ⟨Gs, hGs⟩ := exists_network_enumeration T
  let w : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) → NetworkDensity d := fun p =>
    s06_fieldDensity ξ (cellOldFields Kn Mb n K p).2
  let Z : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) → Fin 2 → NetworkBarrier d :=
    fun p i => s06_fieldBarrier (cellOldFields Kn Mb n K p).1 m n (T.center i) α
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
  by_cases hact : (NM (h, ω)).graph.trace ⊆ cellFree d K Mb Rk S
  · have e1 : cellRcR Kn Mb n K (h, blockMerge (cellEnum d K Mb) (fun j => copyZ j ω)) =
        cellRc Kn Mb n K (h, blockMerge (cellEnum d K Mb) (fun j => copyZ j ω)) :=
      cellRcR_of_mem _ hA.2.1
    have e2 : cellRcR Kn Mb n K (h, blockMerge (cellEnum d K Mb)
        (Function.update (fun j => copyZ j ω) S (copyZ' S ω))) =
        cellRc Kn Mb n K (h, blockMerge (cellEnum d K Mb)
          (Function.update (fun j => copyZ j ω) S (copyZ' S ω))) :=
      cellRcR_of_mem _ (hA.2.2 S)
    have hnear := hNM (h, ω)
    simp only [w, Z, F, cellOldFields] at hnear
    rw [e1] at hnear
    have hinc' := cell_inactive_increment Kn hK hmK T ξ α Cs lamP h (fun j => copyZ j ω) S
      (copyZ' S ω) (isOpen_cellFree d K Mb Rk S) (fun t ht => cellFree_foot ht) hA.1.1 (hA.1.2 S)
      hε0.le (NM (h, ω)) hnear hact
    show max (s06_logRatioF T ξ α m n Cs lamP (cellRcR Kn Mb n K (h, blockMerge (cellEnum d K Mb)
        (Function.update (fun j => copyZ j ω) S (copyZ' S ω)))) -
      s06_logRatioF T ξ α m n Cs lamP (cellRcR Kn Mb n K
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

/-- **Proposition 9.3, (9.8), for the actual sharp fields on the paper's probability space.**
Built: the full-field realization, the coarse × fine split at `2^{-K}`, the spatial cell blocks with
independent Gaussian block coordinates, the regularized realization (`cellRcR`), the coarse-field
clauses, measurability, `L²` and integrable sections. Remaining hypothesis: `S09CellBlockDataActive`
(exterior-product and penalty-coefficient clauses, and the per-ε surgery clause with the increment
required only at active cells of good configurations, for every near-minimizer selection). -/
theorem network_bernstein_actual_cellActive [NeZero d] (Kn : NoiseKernel d) (Mb : ℕ)
    {CW cI ξ α : ℝ} (hCW : 0 ≤ CW) (hcI : 0 < cI)
    (R : ℕ → ℝ) (hR : ∀ n, 1 ≤ R n) (Cs : ℕ → Scale)
    (InFamily : ℕ → NetworkGeometry d → Prop)
    (hfam : ∀ m T, InFamily m T →
      (∀ i, ∀ x ∈ T.target i, ‖x - T.center i‖ ≤ CW * (2 : ℝ) ^ (-(m : ℝ))) ∧
      (∀ i, cI * (2 : ℝ) ^ (-(m : ℝ)) ≤ T.right i - T.left i))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W)
    (H : ℕ → Ω → C(Space d, ℝ))
    (hsharp : ∀ k : ℕ, IsSharpVersion P W Kn (k : ℝ≥0) (fun x ω => H k ω x))
    (x₀ : ℕ → NetworkGeometry d → Space d) {Sbox Rosc : ℝ} (hSbox : 0 ≤ Sbox) (hRosc : 0 ≤ Rosc)
    (pt : (K : ℕ) → CellIdx d K Mb → Space d) {Rk : ℝ}
    (hKr : ∀ v : Space d, Rk ≤ ‖v‖ → Kn.1 v = 0)
    {C aT k N gc Eexp Θ carm Dδ Bx Cent Aco : ℝ} {qo : ℕ} (C₀ L₀ : ℕ) (hC : 0 < C)
    (haT : 0 < aT) (hξ : 0 < ξ) (hqo : 1 ≤ qo) (hN : 0 ≤ N) (hk : 0 ≤ k)
    (hqrate : gc / (qo : ℝ) ≤ gaussianTruncationRate aT ξ / 4)
    (hcarm : 0 < carm) (hΘ : 0 ≤ Θ) (hDδ : 0 < Dδ) (hBx : 0 < Bx) (hAco : 1 ≤ Aco)
    (hEexp : 0 ≤ Eexp) (hCent : 0 < Cent) (hNbox : (1 + (2 * Mb + 3 : ℝ) ^ d) ≤ N)
    (hgc : (d : ℝ) * Real.log 2 ≤ gc)
    (hdata : ∀ n m T (lam : NetworkPenaltyParameter) (K L : ℕ), InFamily m T →
      m ≤ n → m + C₀ ≤ K → K ≤ n → L₀ ≤ L →
      S09CellBlockDataActive Kn Mb n K T α (Cs n) lam Rk
        (coarseBufferOsc (cellCoarseField Kn K Mb) (x₀ m T) Sbox Rosc K)
        (fun S => cellCoarseField Kn K Mb (pt K S))
        (R n) (1 + Real.log (R n)) m L C aT ξ k Eexp Θ carm Dδ Bx Cent Aco qo) :
    ∃ C c κ₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < κ₀ ∧
      ∀ (n m : ℕ) (T : NetworkGeometry d) (lam : NetworkPenaltyParameter),
        InFamily m T → m ≤ n → (m : ℝ) ≤ κ₀ * (1 + Real.log (R n)) →
        ∀ t : ℝ, 0 ≤ t →
          P {ω | t < |Real.log (s06_fieldF T ξ α (fun k => H k ω) (H n ω) m n (Cs n) lam) -
              ∫ ω', Real.log (s06_fieldF T ξ α (fun k => H k ω') (H n ω') m n (Cs n) lam) ∂P|} ≤
            ENNReal.ofReal (C * Real.exp
              (-c * t ^ 2 / (1 + Real.log (R n) + lam.val ^ 2 + t))) := by
  refine network_bernstein_actual_cellAE (C := C) (Cent := Cent) Kn Mb hCW hcI R hR Cs InFamily
    hfam hW H hsharp x₀ hSbox hRosc pt C₀ L₀ hC haT hξ hqo hN hk hqrate hcarm hΘ hDδ hBx hAco
    hEexp hCent hNbox hgc ?_
  intro n m T lam K L hT hmn hK hKn hL
  exact blockDataAE_of_active Kn hKr (by omega) T ξ α (Cs n) lam (le_trans zero_le_one (hR n))
    (hdata n m T lam K L hT hmn hK hKn hL)

end PositiveQMetric

#print axioms PositiveQMetric.cellActiveGood_full
#print axioms PositiveQMetric.blockDataAE_of_active
#print axioms PositiveQMetric.network_bernstein_actual_cellActive
