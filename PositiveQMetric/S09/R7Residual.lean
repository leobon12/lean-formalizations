import PositiveQMetric.S09.BridgedConvActiveSel
import PositiveQMetric.S09.BridgedConvUSel
import PositiveQMetric.S09.BridgedConvPenaltySel
import PositiveQMetric.S09.BridgedConvU
import PositiveQMetric.S09.BridgedConvFx

/-!
# Round 7 (item 4): the active-cell block data from one per-cell residual

`S09ConvCellResidual` is the per-cell increment bound at the active cells of an a.s. set, for every
`ε`-near-minimizer, in the form the surgery machinery of rounds 6/6b produces once the core is placed
(cell centre or a moved centre) and the marks are operated on:

`max(Δ_S, 0) ≤ log(1 + (C_coef rr 2^{-cL} e^{2ξG} · (old mass in a fixed box around the cell)
  + e^{ξG} · coreTerm_S)/F) + λ(dpen₀ + dpen₁) + log(1 + ε/2C)`,

with `dpen_i ≤ ddMaj Cent D (affected fraction of mark i) (Pc_{i,S})`.

`blockDataActiveSel_of_residual` turns it into the instance `S09ConvBlockDataActiveSel` of
`network_bernstein_conv_cellActiveSel` (the `u`, `θ`, `Fx`, `xf`, `dd`, `Ag` clauses are round 6's
`conv_u_clauses`, `conv_u_sel`, `conv_theta_clauses`, `cellFx_*`, `selected_penalty_clauses`; the extra
factor `e^{ξG}` of a moved centre is absorbed by `C ≥ 3ξ`).
-/

noncomputable section

open Set MeasureTheory ProbabilityTheory
open GaussianLQG GaussianLQG.GaussLp
open PositiveQMetric.Bridges
open HigherDimLFPP (Osc.box)
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ} [NeZero d]

/-- The old barrier of mark `i`, as a function on the copy space. -/
def r7Bar (Kn : NoiseKernel d) (ρ : Mollifier d) (Mb n K m : ℕ) (T : NetworkGeometry d) (α : ℝ)
    (i : Fin 2) (p : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord)) : Space d → ℝ :=
  fun x => (s06_fieldBarrier (convOldFields Kn ρ Mb n K p).1 m n (T.center i) α).val x

/-- The affected fraction of mark `i` of a network `G` at cell `z` (box radius `2^{-K} Rb`). -/
def r7Frac (Kn : NoiseKernel d) (ρ : Mollifier d) (Mb n K m : ℕ) (T : NetworkGeometry d) (α : ℝ)
    (G : MarkedPolygonalNetwork T) (Rb : ℝ) (i : Fin 2) (z : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb})
    (p : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord)) : ℝ :=
  volume.real {t | t ∈ Icc (T.left i) (T.right i) ∧
      (G.mark i).minSection (T.coordinate i) (r7Bar Kn ρ Mb n K m T α i p) t ∈
        HigherDimLFPP.DGZ.obox (cellCenter K z.1) ((dyadicScale (K : ℝ≥0)).1 * Rb)} /
    (T.right i - T.left i)

/-- **The per-cell residual** (round 7): a.s. on the copy space, at every cell of the working box and
every `ε`-near-minimizer `G` active at the cell, the refresh increment is bounded by the band term (old
mass in `cbox(c, 2^{-K}Rs) \ obox(c, 2^{-K}Rs0)`), the core term `e^{ξG} coreTerm` and the penalty terms
`dpen_i ≤ ddMaj Cent D (fraction) Pc`. -/
def S09ConvCellResidual (Kn : NoiseKernel d) (ρ : Mollifier d) (Mb n K : ℕ) (T : NetworkGeometry d)
    (ξ α : ℝ) (Cs : Scale) (lam : NetworkPenaltyParameter) (m L : ℕ) (Rk Rρ : ℝ)
    (x₀ : Space d) (Sbox Rosc Rs0 Rs Rb Ccoef c rr bB Cent D : ℝ)
    (Yb : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb} →
      CopySpace (fun _ : CellIdx d K Mb => Coord) → ℝ≥0∞)
    (Pc : Fin 2 → CellIdx d K Mb → Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) → ℝ) :
    Prop :=
  ∀ᵐ p ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))),
    ∀ z : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb}, cellCenter K z.1 ∈ Osc.box x₀ Sbox →
    ∀ {ε : ℝ} (G : MarkedPolygonalNetwork T), 0 < ε → ε ≤ 2 * Cs.val →
      G.objective (s06_fieldDensity ξ (convOldFields Kn ρ Mb n K p).2)
          (fun i => s06_fieldBarrier (convOldFields Kn ρ Mb n K p).1 m n (T.center i) α) Cs lam ≤
        networkF T (s06_fieldDensity ξ (convOldFields Kn ρ Mb n K p).2)
          (fun i => s06_fieldBarrier (convOldFields Kn ρ Mb n K p).1 m n (T.center i) α) Cs lam + ε →
      ¬ G.graph.trace ⊆ convFree d K Mb Rk ((dyadicScale (n : ℝ≥0)).1 * Rρ) (some z) →
      ∃ dpen : Fin 2 → ℝ,
        (∀ i, 0 ≤ dpen i ∧
          dpen i ≤ ddMaj Cent D (r7Frac Kn ρ Mb n K m T α G Rb i z p) (Pc i (some z) p)) ∧
        max (s06_logRatioF T ξ α m n Cs lam (convRcR Kn ρ Mb n K
              (p.1, blockMerge (cellEnum d K Mb)
                (Function.update (fun j => copyZ j p.2) (some z) (copyZ' (some z) p.2))))
            - s06_logRatioF T ξ α m n Cs lam (convRcR Kn ρ Mb n K
              (p.1, blockMerge (cellEnum d K Mb) (fun j => copyZ j p.2)))) 0 ≤
          Real.log (1 + (Ccoef * rr * (2 : ℝ) ^ (-c * (L : ℝ)) *
              Real.exp (2 * ξ * coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K p.1) *
              (∫⁻ y in G.graph.trace ∩ (cbox (cellCenter K z.1) ((dyadicScale (K : ℝ≥0)).1 * Rs) \
                  obox (cellCenter K z.1) ((dyadicScale (K : ℝ≥0)).1 * Rs0)),
                ENNReal.ofReal ((s06_fieldDensity ξ (convOldFields Kn ρ Mb n K p).2).val y)
                ∂(Measure.hausdorffMeasure 1)).toReal +
            Real.exp (ξ * coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K p.1) *
              convCoreTerm Kn K Mb x₀ Sbox Rosc ξ bB Yb z p) /
            networkF T (s06_fieldDensity ξ (convOldFields Kn ρ Mb n K p).2)
              (fun i => s06_fieldBarrier (convOldFields Kn ρ Mb n K p).1 m n (T.center i) α) Cs lam) +
          lam.val * (dpen 0 + dpen 1) + Real.log (1 + ε / (2 * Cs.val))

/-- **The active-cell block data from the per-cell residual.** -/
theorem blockDataActiveSel_of_residual (Kn : NoiseKernel d) (ρ : Mollifier d)
    {Rk Rρ : ℝ} (hRk : 0 ≤ Rk) (hρ : tsupport ρ.1 ⊆ Metric.closedBall 0 Rρ) (hRρ : 0 ≤ Rρ)
    {Mb n K m L : ℕ} (hKn : K ≤ n) (hL1 : 1 ≤ L) (T : NetworkGeometry d) {ξ α : ℝ} (hξ : 0 < ξ)
    (Cs : Scale) (lam : NetworkPenaltyParameter)
    (x₀ : Space d) {Sbox Rosc ρi ρo : ℝ} (hρio : ρi < ρo) (hRosc : ρo + Rρ ≤ Rosc)
    (hinner : 1 / 2 + Rk + Rρ < ρi)
    {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1) {R : ℕ} (hR : 0 < R) (chiA eta : ℝ)
    {bB Rn Kr Q δ : ℝ} (hbB : 0 ≤ bB) (hKr : 0 < Kr) (hRn : 0 ≤ Rn)
    (hbenv : bB / crossingEnvelope (lowCrossingQuantile stdP (convField ρ (refFine Kn)) ξ p₀ R)
      (chiA - eta) (n - K) ≤ Rn)
    (hbC : bB / Cs.val ≤ Kr * pow2 ((1 - ξ * Q + δ) * K) * Rn)
    {C k Θ Eexp Dδ Bx Cent Aco s : ℝ} {qo : ℕ}
    (hCξ : 3 * ξ ≤ C) (hk1 : max 1 (Kr / 2) ≤ k) (hkN : ((((⌈2 * ρo⌉₊ + 1) ^ d : ℕ)) : ℝ) ≤ k)
    {Rs0 Rs Rb Ccoef c rr : ℝ} (hCcoef : 0 ≤ Ccoef) (hrr0 : 0 ≤ rr) (hrr : rr ≤ Rn)
    (hΘ : Ccoef * (((⌈2 * Rs⌉₊ + 1) ^ d : ℕ) : ℝ) ≤ Θ)
    (hRb : 0 ≤ Rb) (hCent : 0 ≤ Cent)
    (hDlong : ∀ i, 2 * ((dyadicScale (K : ℝ≥0)).1 * Rb) ≤
      (Dδ * (2 : ℝ) ^ ((m : ℝ) - K)) * (T.right i - T.left i))
    (hBx : (((⌈2 * Rb⌉₊ + 1) ^ d : ℕ) : ℝ) ≤ Bx)
    (hlong : ∀ i : Fin 2, 2 * ((dyadicScale (K : ℝ≥0)).1 * ρo) ≤ T.right i - T.left i)
    {Yb : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb} →
      CopySpace (fun _ : CellIdx d K Mb => Coord) → ℝ≥0∞} (hYbm : ∀ z, Measurable (Yb z))
    {Cq Mmom : ℝ} (hCq : 0 ≤ Cq) (hMmom : 0 ≤ Mmom)
    (hYm : ∀ z, ∫⁻ ω, Yb z ω ^ ((4 * qo : ℕ) : ℝ) ∂(copyLaw (fun _ : CellIdx d K Mb => stdP)) ≤
      ENNReal.ofReal (Real.exp (Cq * L)))
    (hZi : ∀ z : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb}, Integrable (fun ω =>
      cellZconv Kn ρ ξ p₀ R chiA eta 0 ρo ρi K Mb n (cellCenter K z.1) ω ^ ((4 * qo : ℕ) : ℝ))
      (copyLaw (fun _ : CellIdx d K Mb => stdP)))
    (hZm : ∀ z : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb}, (∫ ω, cellZconv Kn ρ ξ p₀ R chiA eta 0
      ρo ρi K Mb n (cellCenter K z.1) ω ^ ((4 * qo : ℕ) : ℝ)
        ∂(copyLaw (fun _ : CellIdx d K Mb => stdP))) ≤ Mmom)
    (hEexp : Cq / 2 + Real.log (Real.sqrt ((2 : ℝ) ^ (4 * qo) * (1 + Mmom))) ≤ Eexp)
    {Pc : Fin 2 → CellIdx d K Mb → Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) → ℝ}
    {M : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) → ℝ}
    (hPm : ∀ i S, Measurable (Pc i S)) (hMm : Measurable M) (hP1 : ∀ p i S, 1 ≤ Pc i S p)
    (hPM : ∀ p i S, Pc i S p ≤ M p)
    (hMi : Integrable M (stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))))
    (hM2i : Integrable (fun p => M p ^ 2) (stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))))
    (hM2 : (∫ p, M p ^ 2 ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP)))) ≤
      (Aco * ((K : ℝ) + s + L + 1)) ^ 2)
    (hamb : T.ambient ⊆ obox (0 : Space d) ((Mb : ℝ) + 1 - Rk - (dyadicScale (n : ℝ≥0)).1 * Rρ))
    (hout : ∀ z : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb}, cellCenter K z.1 ∉ Osc.box x₀ Sbox →
      T.ambient ⊆ convFree d K Mb Rk ((dyadicScale (n : ℝ≥0)).1 * Rρ) (some z))
    (hres : S09ConvCellResidual Kn ρ Mb n K T ξ α Cs lam m L Rk Rρ x₀ Sbox Rosc Rs0 Rs Rb Ccoef c
      rr bB Cent (Dδ * (2 : ℝ) ^ ((m : ℝ) - K)) Yb Pc)
    (pt : CellIdx d K Mb → Space d) (hpt : ∀ z, pt (some z) = cellCenter K z.1) :
    S09ConvBlockDataActiveSel Kn ρ Mb n K T α Cs lam Rk Rρ
      (coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K)
      (fun S => cellCoarseField Kn K Mb (pt S)) Rn s m L C (ξ * Q - δ) ξ k Eexp Θ c Dδ Bx Cent Aco
      qo := by
  classical
  set μ := stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP)) with hμ
  set Gq := coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K with hGq
  have hGq0 : ∀ h, 0 ≤ Gq h := fun h => coarseBufferOsc_nonneg _ _ _ _ _ _
  have hcont : ∀ h' : Coord, Continuous fun x => cellCoarseField Kn K Mb x h' := fun h' =>
    (coordField (cellSplitBasis d K Mb) (sharpKernelMap Kn K) (splitEquiv.symm (h', 0))).continuous
  have hGqm : Measurable Gq :=
    measurable_coarseBufferOsc (fun x => measurable_cellCoarseField Kn K Mb x) hcont x₀ Sbox Rosc K
  -- the good set
  obtain ⟨Agu, hAgum, hAguc, hAguG, hU⟩ := conv_u_clauses Kn ρ hRk hρ hRρ (K := K) (Mb := Mb)
    hKn hξ x₀ (Sbox := Sbox) hρio hRosc hinner hp₀ hp₁ hR chiA eta
  obtain ⟨Agr, hAgrm, hAgrc, hAgrQ⟩ := exists_measurable_good_set hres
  set Ag := (Agu ∩ Agr) ∩ {p : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) |
    p.2 ∈ sliceGood stdP M} with hAg
  have hAgm : MeasurableSet Ag :=
    (hAgum.inter hAgrm).inter ((measurableSet_sliceGood (μ := stdP) hMm).preimage measurable_snd)
  have hAgc : μ Agᶜ = 0 := by
    rw [hAg, Set.compl_inter, Set.compl_inter]
    refine measure_union_null (measure_union_null hAguc hAgrc) ?_
    have := prod_not_sliceGood_null (μ := stdP) (ν := copyLaw (fun _ : CellIdx d K Mb => stdP)) hMi
    simpa [Set.compl_ofPred] using this
  -- `Fx`
  obtain ⟨hFm, hF0, hFYZ⟩ := cellFx_basic Kn ρ (ξ := ξ) hp₀ hp₁ hR chiA eta ρo ρi K Mb n hYbm
  obtain ⟨hFi, hFmom⟩ := cellFx_moment Kn ρ hp₀ hp₁ hR chiA eta ρo ρi K Mb n hYbm qo hCq hMmom hL1
    hYm hZi hZm
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  refine ⟨Ag, cellFx Kn ρ ξ p₀ R chiA eta ρo ρi K Mb n Yb, Pc, M, hAgm, hAgc, hFm,
    fun ω S => hF0 S ω, hFi, fun S => (hFmom S).trans (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right hEexp hL0)), hM2i, hM2, hP1, hPM, ?_⟩
  intro ε hε0 hε2 Gs idx hidx hNM
  -- `u`
  obtain ⟨u, hum, hu0, hunone, hudom, hule, huloc, husum⟩ := hU T α m Cs lam hε2 hlong Gs idx hidx
    hNM bB Yb (cellFx Kn ρ ξ p₀ R chiA eta ρo ρi K Mb n Yb) hbB hYbm (fun S ω => hF0 S ω) hFYZ
  -- `θ`
  obtain ⟨θ, hθm, hθ0, hθsum, hθdom⟩ := conv_theta_clauses Kn ρ (K := K) (Mb := Mb) (n := n)
    (ξ := ξ) x₀ Sbox (Rk := Rk) (Rρ := Rρ) (r₀ := Rs0) (r₁ := Rs) Ag hAgm T α m Cs lam hε2 Gs idx
    hidx hNM hCcoef
  -- `xf`, `dd`
  have hold : Measurable (convOldFields Kn ρ Mb n K) :=
    (measurable_convRcR Kn ρ Mb n K).comp (measurable_fst.prodMk ((measurable_blockMerge _).comp
      (measurable_pi_iff.2 fun j => (measurable_copyZ j).comp measurable_snd)))
  have hZb : ∀ i : Fin 2, Measurable (fun p : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) =>
      s06_fieldBarrier (convOldFields Kn ρ Mb n K p).1 m n (T.center i) α) := fun i =>
    measurable_s06_fieldBarrier (H := fun k p => (convOldFields Kn ρ Mb n K p).1 k)
      (fun k => (measurable_pi_apply k).comp (measurable_fst.comp hold)) m n (T.center i) α
  have hFb : ∀ i, Measurable (fun q : (Coord × CopySpace (fun _ : CellIdx d K Mb => Coord)) ×
      Space d => r7Bar Kn ρ Mb n K m T α i q.1 q.2) := fun i => measurable_barrier_eval (hZb i)
  obtain ⟨hxm, hdm, hdi, hx0, hxD, hxsum, hd0, hdz, hdent, -⟩ :=
    selected_penalty_clauses (μ := stdP) (K := K) (Mb := Mb) T Gs hidx hFb hRb hCent hDlong hPm hMm
      hP1 hPM
  set Fx := cellFx Kn ρ ξ p₀ R chiA eta ρo ρi K Mb n Yb with hFx
  have hCs : 0 < Cs.val := Cs.property
  refine ⟨fun S p => Real.exp (ξ * Gq p.1) * u S p, θ,
    fun i S => selXf T Gs idx (fun i p => r7Bar Kn ρ Mb n K m T α i p) Rb i S,
    selDd stdP T Gs idx (fun i p => r7Bar Kn ρ Mb n K m T α i p) Rb Cent
      (Dδ * (2 : ℝ) ^ ((m : ℝ) - K)) Pc M,
    fun S => ((hGqm.comp measurable_fst).const_mul ξ).exp.mul (hum S),
    fun S p => mul_nonneg (Real.exp_pos _).le (hu0 S p), ?_, ?_, hθm, hθ0,
    fun p => (hθsum p).trans hΘ, hdm, hdi, hx0, hxD, fun p i => (hxsum p i).trans hBx, hd0, hdz,
    hdent, ?_⟩
  · -- the `u` bound
    intro S h ω
    have hsel := conv_u_sel Kn ρ (K := K) (Mb := Mb) (n := n) x₀ Sbox Rosc hp₀ hp₁ hR chiA eta ρo ρi
      (fun p => networkF T (s06_fieldDensity ξ (convOldFields Kn ρ Mb n K p).2)
        (fun i => s06_fieldBarrier (convOldFields Kn ρ Mb n K p).1 m n (T.center i) α) Cs lam)
      (C := C - ξ) hξ.le hbB hCs hKr hRn (by linarith)
      (fun p => networkF_ge_two _ _ _ _ _) Yb hbenv hbC u hunone hule huloc pt hpt S h ω
    have hmin0 : 0 ≤ min 1 ((2 : ℝ) ^ (-(ξ * Q - δ) * (K : ℝ)) *
        Real.exp (ξ * cellCoarseField Kn K Mb (pt S) h)) :=
      le_min zero_le_one (by positivity)
    have hFx0 := hF0 S ω
    have hk' : max 1 (Kr / 2) * Rn * Fx S ω ≤ k * Rn * Fx S ω :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk1 hRn) hFx0
    have he : Real.exp (ξ * Gq h) * Real.exp ((C - ξ) * Gq h) = Real.exp (C * Gq h) := by
      rw [← Real.exp_add]; ring_nf
    show Real.exp (ξ * Gq h) * u S (h, ω) ≤ _
    calc Real.exp (ξ * Gq h) * u S (h, ω)
        ≤ Real.exp (ξ * Gq h) * ((max 1 (Kr / 2) * Rn * Fx S ω) *
            (Real.exp ((C - ξ) * Gq h) * min 1 ((2 : ℝ) ^ (-(ξ * Q - δ) * (K : ℝ)) *
              Real.exp (ξ * cellCoarseField Kn K Mb (pt S) h)))) :=
          mul_le_mul_of_nonneg_left hsel (Real.exp_pos _).le
      _ = (max 1 (Kr / 2) * Rn * Fx S ω) * ((Real.exp (ξ * Gq h) * Real.exp ((C - ξ) * Gq h)) *
            min 1 ((2 : ℝ) ^ (-(ξ * Q - δ) * (K : ℝ)) *
              Real.exp (ξ * cellCoarseField Kn K Mb (pt S) h))) := by ring
      _ = (max 1 (Kr / 2) * Rn * Fx S ω) * (Real.exp (C * Gq h) *
            min 1 ((2 : ℝ) ^ (-(ξ * Q - δ) * (K : ℝ)) *
              Real.exp (ξ * cellCoarseField Kn K Mb (pt S) h))) := by rw [he]
      _ ≤ (k * Rn * Fx S ω) * (Real.exp (C * Gq h) *
            min 1 ((2 : ℝ) ^ (-(ξ * Q - δ) * (K : ℝ)) *
              Real.exp (ξ * cellCoarseField Kn K Mb (pt S) h))) :=
          mul_le_mul_of_nonneg_right hk' (mul_nonneg (Real.exp_pos _).le hmin0)
  · -- the sum clause
    intro h ω
    set Fm := Finset.univ.sup' Finset.univ_nonempty fun S' => Fx S' ω with hFm_def
    set env := crossingEnvelope (lowCrossingQuantile stdP (convField ρ (refFine Kn)) ξ p₀ R)
      (chiA - eta) (n - K) with henv_def
    have hd0' : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
    have henv : 0 < env := crossingEnvelope_pos (fun N => lowCrossingQuantile_pos hd0' stdP
      (convField ρ (refFine Kn)) (fun N => measurable_sourceStationary ρ (refFine_spec Kn).measurable
        (N : ℝ≥0)) ξ hp₀ hp₁ hR N) _ _
    have hFm0 : 0 ≤ Fm := (hF0 none ω).trans (Finset.le_sup' (fun S' => Fx S' ω) (Finset.mem_univ _))
    have hbe : 0 ≤ bB / env := div_nonneg hbB henv.le
    have hs := husum (h, ω)
    have hNd0 : (0 : ℝ) ≤ (((⌈2 * ρo⌉₊ + 1) ^ d : ℕ) : ℝ) := Nat.cast_nonneg _
    have hsum' : ∑ S, Real.exp (ξ * Gq h) * u S (h, ω) =
        Real.exp (ξ * Gq h) * ∑ S, u S (h, ω) := by rw [Finset.mul_sum]
    show ∑ S, Real.exp (ξ * Gq h) * u S (h, ω) ≤ k * Rn * Fm * Real.exp (C * Gq h)
    rw [hsum']
    have he3 : Real.exp (ξ * Gq h) * Real.exp (2 * ξ * Gq h) ≤ Real.exp (C * Gq h) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith [hGq0 h])
    calc Real.exp (ξ * Gq h) * ∑ S, u S (h, ω)
        ≤ Real.exp (ξ * Gq h) * ((((⌈2 * ρo⌉₊ + 1) ^ d : ℕ) : ℝ) *
            (Real.exp (2 * ξ * Gq h) * (bB / env) * Fm)) :=
          mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le
      _ = (((⌈2 * ρo⌉₊ + 1) ^ d : ℕ) : ℝ) * (bB / env) * Fm *
            (Real.exp (ξ * Gq h) * Real.exp (2 * ξ * Gq h)) := by ring
      _ ≤ k * Rn * Fm * Real.exp (C * Gq h) := by
          have h1 : (((⌈2 * ρo⌉₊ + 1) ^ d : ℕ) : ℝ) * (bB / env) ≤ k * Rn :=
            mul_le_mul hkN hbenv hbe (hNd0.trans hkN)
          have h2 : (((⌈2 * ρo⌉₊ + 1) ^ d : ℕ) : ℝ) * (bB / env) * Fm ≤ k * Rn * Fm :=
            mul_le_mul_of_nonneg_right h1 hFm0
          exact mul_le_mul h2 he3 (by positivity)
            (mul_nonneg (mul_nonneg (hNd0.trans hkN) hRn) hFm0)
  · -- the per-ε clause
    intro S h ω hA hAc hact
    rcases S with _ | z
    · exfalso
      exact hact ((Gs (idx (h, ω))).graph_subset.trans
        (hamb.trans (fun x hx => subset_convFree_none hRk (fun y hy => hy) hx)))
    · by_cases hz : cellCenter K z.1 ∈ Osc.box x₀ Sbox
      · obtain ⟨dpen, hdpen, hinc⟩ := hAgrQ (h, ω) hA.1.2 z hz (Gs (idx (h, ω))) hε0 hε2
          (hNM (h, ω)) hact
        set F := networkF T (s06_fieldDensity ξ (convOldFields Kn ρ Mb n K (h, ω)).2)
          (fun i => s06_fieldBarrier (convOldFields Kn ρ Mb n K (h, ω)).1 m n (T.center i) α)
          Cs lam with hF_def
        have hFpos : 0 < F := networkF_pos _ _ _ _ _
        set I := (∫⁻ y in (Gs (idx (h, ω))).graph.trace ∩
            (cbox (cellCenter K z.1) ((dyadicScale (K : ℝ≥0)).1 * Rs) \
              obox (cellCenter K z.1) ((dyadicScale (K : ℝ≥0)).1 * Rs0)),
            ENNReal.ofReal ((s06_fieldDensity ξ (convOldFields Kn ρ Mb n K (h, ω)).2).val y)
            ∂(Measure.hausdorffMeasure 1)).toReal with hI
        have hI0 : 0 ≤ I := ENNReal.toReal_nonneg
        set CT := convCoreTerm Kn K Mb x₀ Sbox Rosc ξ bB Yb z (h, ω) with hCT
        have hCT0 : 0 ≤ CT := ENNReal.toReal_nonneg
        have hθz := hθdom z (h, ω) hA hz hact
        have huz := hudom z (h, ω) hA.1.1 hz hact
        have h2c : (0 : ℝ) ≤ (2 : ℝ) ^ (-c * (L : ℝ)) := by positivity
        have hA0 : 0 ≤ Ccoef * rr * (2 : ℝ) ^ (-c * (L : ℝ)) * Real.exp (2 * ξ * Gq h) * I := by
          positivity
        have hB0 : 0 ≤ Real.exp (ξ * Gq h) * CT := by positivity
        have hlog := log_one_add_le_self' (div_nonneg (add_nonneg hA0 hB0) hFpos.le)
        -- the band term
        have hband : (Ccoef * rr * (2 : ℝ) ^ (-c * (L : ℝ)) * Real.exp (2 * ξ * Gq h) * I) / F ≤
            (Rn * (2 : ℝ) ^ (-c * (L : ℝ))) * Real.exp (C * Gq h) * θ (some z) (h, ω) := by
          have he : Real.exp (2 * ξ * Gq h) ≤ Real.exp (C * Gq h) :=
            Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) (hGq0 h))
          have hq0 : 0 ≤ Ccoef * I / F := div_nonneg (mul_nonneg hCcoef hI0) hFpos.le
          calc (Ccoef * rr * (2 : ℝ) ^ (-c * (L : ℝ)) * Real.exp (2 * ξ * Gq h) * I) / F
              = (rr * (2 : ℝ) ^ (-c * (L : ℝ))) * Real.exp (2 * ξ * Gq h) * (Ccoef * I / F) := by
                ring
            _ ≤ (Rn * (2 : ℝ) ^ (-c * (L : ℝ))) * Real.exp (C * Gq h) * θ (some z) (h, ω) := by
                apply mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hrr h2c) he
                  (Real.exp_pos _).le (by positivity)) hθz hq0 (by positivity)
        -- the core term
        have hcore : Real.exp (ξ * Gq h) * CT / F ≤ Real.exp (ξ * Gq h) * u (some z) (h, ω) := by
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left huz (Real.exp_pos _).le
        -- the penalty terms
        have hsg : ω ∈ sliceGood stdP M := hA.2
        have hdd : ∀ i, dpen i ≤ selDd stdP T Gs idx (fun i p => r7Bar Kn ρ Mb n K m T α i p) Rb
            Cent (Dδ * (2 : ℝ) ^ ((m : ℝ) - K)) Pc M i (some z) (h, ω) := by
          intro i
          unfold selDd
          rw [ite_eq_left hsg]
          exact (hdpen i).2
        have hlam : 0 ≤ lam.val := le_trans zero_le_one lam.property
        have hpen : lam.val * (dpen 0 + dpen 1) ≤ lam.val * (selDd stdP T Gs idx
            (fun i p => r7Bar Kn ρ Mb n K m T α i p) Rb Cent (Dδ * (2 : ℝ) ^ ((m : ℝ) - K)) Pc M 0
              (some z) (h, ω) + selDd stdP T Gs idx (fun i p => r7Bar Kn ρ Mb n K m T α i p) Rb
            Cent (Dδ * (2 : ℝ) ^ ((m : ℝ) - K)) Pc M 1 (some z) (h, ω)) :=
          mul_le_mul_of_nonneg_left (add_le_add (hdd 0) (hdd 1)) hlam
        have hsplit : (Ccoef * rr * (2 : ℝ) ^ (-c * (L : ℝ)) * Real.exp (2 * ξ * Gq h) * I +
            Real.exp (ξ * Gq h) * CT) / F =
            (Ccoef * rr * (2 : ℝ) ^ (-c * (L : ℝ)) * Real.exp (2 * ξ * Gq h) * I) / F +
              Real.exp (ξ * Gq h) * CT / F := add_div _ _ _
        show _ ≤ Real.exp (ξ * Gq h) * u (some z) (h, ω) +
          (Rn * (2 : ℝ) ^ (-c * (L : ℝ))) * Real.exp (C * Gq h) * θ (some z) (h, ω) +
          lam.val * (selDd stdP T Gs idx (fun i p => r7Bar Kn ρ Mb n K m T α i p) Rb Cent
              (Dδ * (2 : ℝ) ^ ((m : ℝ) - K)) Pc M 0 (some z) (h, ω) +
            selDd stdP T Gs idx (fun i p => r7Bar Kn ρ Mb n K m T α i p) Rb Cent
              (Dδ * (2 : ℝ) ^ ((m : ℝ) - K)) Pc M 1 (some z) (h, ω)) +
          Real.log (1 + ε / (2 * Cs.val))
        linarith
      · exfalso
        exact hact ((Gs (idx (h, ω))).graph_subset.trans (hout z hz))

end PositiveQMetric

#print axioms PositiveQMetric.blockDataActiveSel_of_residual
