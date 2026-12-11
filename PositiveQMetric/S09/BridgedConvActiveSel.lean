import PositiveQMetric.S09.BridgedConvActiveAE

/-!
# Active-cell block data for measurable near-minimizer selections (bridged)

`S09ConvBlockDataActiveSel` is `S09ConvBlockDataActiveSel` with the per-ε clause required only for
near-minimizer selections of the form `p ↦ Gs (idx p)` with `idx` **measurable** (the countable selection
`countableNearMinIndex` used in the proof is of this form). Reason (flaw found in round 6): with an
arbitrary selection `NM`, the activity pattern `p ↦ [NM p active at S]` need not be measurable, while the
`u_S` of SV-09.20 must be measurable and must vanish at inactive cells (otherwise the sum clause
`Σ_S u_S ≤ k R max Fx e^{CG}` fails). With a measurable index, `{p | Gs (idx p) active at S} =
idx⁻¹' {j | Gs j active at S}` is measurable.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open GaussianLQG GaussianLQG.GaussLp
open PositiveQMetric.Bridges
open scoped NNReal

namespace PositiveQMetric

variable {d : ℕ} [NeZero d]

/-- **Active-cell block data on an a.s. good set.** -/
def S09ConvBlockDataActiveSel (Kn : NoiseKernel d) (ρ : Mollifier d) (Mb n K : ℕ)
    (T : NetworkGeometry d) (α : ℝ) (Cs : Scale) (lamP : NetworkPenaltyParameter) (Rk Rρ : ℝ)
    (G : Coord → ℝ) (X : CellIdx d K Mb → Coord → ℝ) (R s : ℝ)
    (m L : ℕ) (C aT ξ k Eexp Θ carm Dδ Bx Cent Aco : ℝ) (q : ℕ) : Prop :=
  ∃ (Ag : Set (Coord × CopySpace (fun _ : CellIdx d K Mb => Coord)))
    (Fx : CellIdx d K Mb → CopySpace (fun _ : CellIdx d K Mb => Coord) → ℝ)
    (Pc : Fin 2 → CellIdx d K Mb → Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) → ℝ)
    (M : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) → ℝ),
    MeasurableSet Ag ∧ (stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))) Agᶜ = 0 ∧
    (∀ S, Measurable (Fx S)) ∧ (∀ ω S, 0 ≤ Fx S ω) ∧
    (∀ S, Integrable (fun ω => Fx S ω ^ (2 * q)) (copyLaw (fun _ : CellIdx d K Mb => stdP))) ∧
    (∀ S, (∫ ω, Fx S ω ^ (2 * q) ∂(copyLaw (fun _ : CellIdx d K Mb => stdP))) ≤ Real.exp (Eexp * L)) ∧
    Integrable (fun p => M p ^ 2) (stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))) ∧
    (∫ p, M p ^ 2 ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP)))) ≤ (Aco * ((K : ℝ) + s + L + 1)) ^ 2 ∧
    (∀ p i S, 1 ≤ Pc i S p) ∧ (∀ p i S, Pc i S p ≤ M p) ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ 2 * Cs.val →
      ∀ (Gs : ℕ → MarkedPolygonalNetwork T)
        (idx : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) → ℕ), Measurable idx →
      (∀ p, (Gs (idx p)).objective (s06_fieldDensity ξ (convOldFields Kn ρ Mb n K p).2)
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
        (∀ S h ω, (h, ω) ∈ Ag → (h, ω) ∈ convActiveGood Kn ρ K Mb →
          ¬ (Gs (idx (h, ω))).graph.trace ⊆ convFree d K Mb Rk ((dyadicScale (n : ℝ≥0)).1 * Rρ) S →
          max (s06_logRatioF T ξ α m n Cs lamP (convRcR Kn ρ Mb n K
            (h, blockMerge (cellEnum d K Mb) (Function.update (fun j => copyZ j ω) S (copyZ' S ω))))
            - s06_logRatioF T ξ α m n Cs lamP (convRcR Kn ρ Mb n K
              (h, blockMerge (cellEnum d K Mb) (fun j => copyZ j ω)))) 0 ≤
            u S (h, ω) + (R * (2 : ℝ) ^ (-carm * L)) * Real.exp (C * G h) * θ S (h, ω) +
              lamP.val * (dd 0 S (h, ω) + dd 1 S (h, ω)) + Real.log (1 + ε / (2 * Cs.val)))

/-- **The per-ε clause from active cells (convolution objective).** -/
theorem blockDataAE_of_convActiveSel (Kn : NoiseKernel d) {Rk : ℝ}
    (hK : ∀ v : Space d, Rk ≤ ‖v‖ → Kn.1 v = 0) (ρ : Mollifier d) {Rρ : ℝ} (hRρ : 0 ≤ Rρ)
    (hρ : tsupport (ρ.1 : Space d → ℝ) ⊆ Metric.closedBall 0 Rρ) {Mb n K m : ℕ} (hmK : m ≤ K)
    (T : NetworkGeometry d) (ξ α : ℝ) (Cs : Scale) (lamP : NetworkPenaltyParameter)
    {G : Coord → ℝ} {X : CellIdx d K Mb → Coord → ℝ} {R s : ℝ} {L : ℕ}
    {C aT k N gc Eexp Θ carm Dδ Bx Cent Aco : ℝ} {q : ℕ} (hR : 0 ≤ R)
    (h : S09ConvBlockDataActiveSel Kn ρ Mb n K T α Cs lamP Rk Rρ G X R s m L C aT ξ k Eexp Θ carm Dδ
      Bx Cent Aco q) :
    S09CellBlockDataAE (fun _ : CellIdx d K Mb => stdP)
      (fun p => s06_logRatioF T ξ α m n Cs lamP
        (convRcR Kn ρ Mb n K (p.1, blockMerge (cellEnum d K Mb) p.2)))
      G X R s lamP.val m K L Cs.val C aT ξ k N gc Eexp Θ carm Dδ Bx Cent Aco q := by
  obtain ⟨Ag, Fx, Pc, M, hAgm, hAgc, hFm, hF0, hFi, hFmom, hM2, hMmom, hP1, hPM, hε⟩ := h
  obtain ⟨hAm, hAc⟩ := convActiveGood_full Kn ρ K Mb
  have hAc' : (stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP)))
      (Ag ∩ convActiveGood Kn ρ K Mb)ᶜ = 0 := by
    rw [Set.compl_inter]
    exact measure_union_null hAgc hAc
  refine ⟨Fx, Pc, M, Ag ∩ convActiveGood Kn ρ K Mb, hAgm.inter hAm, hAc', hFm, hF0, hFi, hFmom,
    hM2, hMmom, hP1, hPM, fun ε hε0 hε2 => ?_⟩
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
  have hold : Measurable (convOldFields Kn ρ Mb n K) :=
    (measurable_convRcR Kn ρ Mb n K).comp (measurable_fst.prodMk ((measurable_blockMerge _).comp
      (measurable_pi_iff.2 fun j => (measurable_copyZ j).comp measurable_snd)))
  have hw : Measurable w := measurable_s06_fieldDensity ξ (measurable_snd.comp hold)
  have hZ : ∀ i, Measurable (fun p => Z p i) := fun i =>
    measurable_s06_fieldBarrier (H := fun k p => (convOldFields Kn ρ Mb n K p).1 k)
      (fun k => (measurable_pi_apply k).comp (measurable_fst.comp hold)) m n (T.center i) α
  have hobj : ∀ j, Measurable (obj j) := fun j =>
    MarkedPolygonalNetwork.measurable_objective (Gs j) hw hZ Cs lamP
  have hFm : Measurable F := measurable_networkF T hw hZ Cs lamP
  have hidx := measurable_countableNearMinIndex obj F hF hobj hFm hε0
  let NM : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) → MarkedPolygonalNetwork T :=
    fun p => Gs (countableNearMinIndex obj F hF hε0 p)
  have hNM : ∀ p, (NM p).objective (w p) (Z p) Cs lamP ≤ F p + ε := fun p =>
    (countableNearMinIndex_spec obj F hF hε0 p).le
  obtain ⟨u, θ, xf, dd, hum, hu0, hub, husum, hθm, hθ0, hθs, hdm, hdi, hxf0, hxfle, hxfs, hd0,
    hxd, hdxf, hinc⟩ := hε ε hε0 hε2 Gs (countableNearMinIndex obj F hF hε0) hidx hNM
  refine ⟨u, θ, xf, dd, hum, hu0, hub, husum, hθm, hθ0, hθs, hdm, hdi, hxf0, hxfle, hxfs, hd0,
    hxd, hdxf, ?_⟩
  intro S h ω hA'
  have hA : (h, ω) ∈ convActiveGood Kn ρ K Mb := hA'.2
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
  · exact hinc S h ω hA'.1 hA hact

/-- **Proposition 9.3, (9.8), for the convolution objective, from the per-ε data at active cells of an a.s. good set.** -/
theorem network_bernstein_conv_cellActiveSel (Kn : NoiseKernel d) (ρ : Mollifier d) (Mb : ℕ)
    {CW cI ξ α : ℝ} (hCW : 0 ≤ CW) (hcI : 0 < cI)
    (Cs : ℕ → Scale) (Rr : ℕ → ℝ) (hRr : ∀ n, 1 ≤ Rr n)
    (InFamily : ℕ → NetworkGeometry d → Prop)
    (hfam : ∀ m T, InFamily m T →
      (∀ i, ∀ x ∈ T.target i, ‖x - T.center i‖ ≤ CW * (2 : ℝ) ^ (-(m : ℝ))) ∧
      (∀ i, cI * (2 : ℝ) ^ (-(m : ℝ)) ≤ T.right i - T.left i))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ}
    (hW : IsWhiteNoise P W) {Fd : Ω → Distribution d}
    (hF : IsFineVersion P W Kn ⟨1, zero_lt_one⟩ Fd)
    {Hs : ℝ≥0 → Space d → Ω → ℝ} (hH : ∀ k, IsSharpVersion P W Kn k (Hs k))
    (x₀ : ℕ → NetworkGeometry d → Space d) {Sbox Rosc : ℝ} (hSbox : 0 ≤ Sbox) (hRosc : 0 ≤ Rosc)
    (pt : (K : ℕ) → CellIdx d K Mb → Space d) {Rk Rρ : ℝ}
    (hKr : ∀ v : Space d, Rk ≤ ‖v‖ → Kn.1 v = 0) (hRρ : 0 ≤ Rρ)
    (hρ : tsupport (ρ.1 : Space d → ℝ) ⊆ Metric.closedBall 0 Rρ)
    {C aT k N gc Eexp Θ carm Dδ Bx Cent Aco : ℝ} {qo : ℕ} (C₀ L₀ : ℕ) (hC : 0 < C)
    (haT : 0 < aT) (hξ : 0 < ξ) (hqo : 1 ≤ qo) (hN : 0 ≤ N) (hk : 0 ≤ k)
    (hqrate : gc / (qo : ℝ) ≤ gaussianTruncationRate aT ξ / 4)
    (hcarm : 0 < carm) (hΘ : 0 ≤ Θ) (hDδ : 0 < Dδ) (hBx : 0 < Bx) (hAco : 1 ≤ Aco)
    (hEexp : 0 ≤ Eexp) (hCent : 0 < Cent) (hNbox : (1 + (2 * Mb + 3 : ℝ) ^ d) ≤ N)
    (hgc : (d : ℝ) * Real.log 2 ≤ gc)
    (hdata : ∀ n m T (lam : NetworkPenaltyParameter) (K L : ℕ), InFamily m T →
      m ≤ n → m + C₀ ≤ K → K ≤ n → L₀ ≤ L →
      S09ConvBlockDataActiveSel Kn ρ Mb n K T α (Cs n) lam Rk Rρ
        (coarseBufferOsc (cellCoarseField Kn K Mb) (x₀ m T) Sbox Rosc K)
        (fun S => cellCoarseField Kn K Mb (pt K S))
        (Rr n) (1 + Real.log (Rr n)) m L C aT ξ k Eexp Θ carm Dδ Bx Cent Aco qo) :
    ∃ C c κ₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < κ₀ ∧
      ∀ (n m : ℕ) (T : NetworkGeometry d) (lam : NetworkPenaltyParameter),
        InFamily m T → m ≤ n → (m : ℝ) ≤ κ₀ * (1 + Real.log (Rr n)) →
        ∀ t : ℝ, 0 ≤ t →
          P {ω | t < |Real.log (s06_fieldF T ξ α
              (fun k => srcH Hs (fun k => (hH k).continuous) k ω) (srcX ρ Fd n ω) m n (Cs n) lam) -
              ∫ ω', Real.log (s06_fieldF T ξ α
                (fun k => srcH Hs (fun k => (hH k).continuous) k ω') (srcX ρ Fd n ω') m n (Cs n)
                lam) ∂P|} ≤
            ENNReal.ofReal (C * Real.exp
              (-c * t ^ 2 / (1 + Real.log (Rr n) + lam.val ^ 2 + t))) := by
  refine network_bernstein_conv_cellAE (C := C) (Cent := Cent) Kn ρ Mb hCW hcI Cs Rr hRr InFamily
    hfam hW hF hH x₀ hSbox hRosc pt C₀ L₀ hC haT hξ hqo hN hk hqrate hcarm hΘ hDδ hBx hAco hEexp
    hCent hNbox hgc ?_
  intro n m T lam K L hT hmn hK hKn hL
  exact blockDataAE_of_convActiveSel Kn hKr ρ hRρ hρ (by omega) T ξ α (Cs n) lam
    (le_trans zero_le_one (hRr n)) (hdata n m T lam K L hT hmn hK hKn hL)

end PositiveQMetric

#print axioms PositiveQMetric.blockDataAE_of_convActiveSel
#print axioms PositiveQMetric.network_bernstein_conv_cellActiveSel
