import PositiveQMetric.S09.T092iiMoments

/-!
# T09-2ii (assembly): the section, the tail and `1 + log A ≤ Pc` with the core in §8's output form

`t092ii_penalty_section_Pc` combines `t092ii_penalty_section` and `t092ii_one_add_log_amp_le_Pc`.
The core `K'` is taken with its mass bound **exactly** in the form `s08_cell_nets_cross` outputs
(`ofReal 2^{-K} · (ofReal e^{ξ(c'+G)} · (ofReal refB_{n-K} · cellBudget))`, with
`G = coarseBufferOsc …`). The conclusion is the `(hs, htail)` input of `penalty_data_section`, with an
amplitude `A ≥ 1` and `1 + log A ≤ Pc_{i,S}` for the coefficient `t092iiPc … (C0 + c + 3) s`. The
a.s. finiteness of the cell budgets comes from any finite moment (`t092ii_cellBudget_ae_ne_top`).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open HigherDimLFPP HigherDimLFPP.Perc HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (latPt cbox obox)
open GaussianLQG GaussianLQG.GaussLp
open PositiveQMetric.Bridges
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
/-- **The cell budgets are a.s. finite** at every cell, given one finite moment. -/
theorem t092ii_cellBudget_ae_ne_top (K Mb : ℕ) {Yf : Coord → ℝ≥0∞} (hY : Measurable Yf)
    {a : ℝ} (ha : 0 < a)
    (hmom : ∀ z : Space d, ∫⁻ ω, cellBudget K Mb z Yf ω ^ a
      ∂(copyLaw (fun _ : CellIdx d K Mb => stdP)) ≠ ⊤) :
    ∀ᵐ q ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))),
      ∀ z : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb},
        cellBudget K Mb (cellCenter K z.1) Yf q.2 ≠ ⊤ := by
  rw [ae_all_iff]
  intro z
  have h1 : ∀ᵐ ω ∂(copyLaw (fun _ : CellIdx d K Mb => stdP)),
      cellBudget K Mb (cellCenter K z.1) Yf ω ^ a < ⊤ :=
    ae_lt_top ((measurable_cellBudget K Mb _ hY).pow_const a) (hmom _)
  have h2 : ∀ᵐ ω ∂(copyLaw (fun _ : CellIdx d K Mb => stdP)),
      cellBudget K Mb (cellCenter K z.1) Yf ω ≠ ⊤ := by
    filter_upwards [h1] with ω hω
    intro htop
    rw [htop, ENNReal.top_rpow_of_pos ha] at hω
    exact lt_irrefl _ hω
  exact Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd h2

/-- **The penalty inputs for the convolution field at cell scale, with `Pc`.** For every active cell
`S = some z`, mark `i` and core `K'` as output by `s08_cell_nets_cross`: a section of `K'` over the window
`J = Ioo(z_j ∓ 2^{-K} r₁)`, the level tail of the **new** barrier with amplitude `A ≥ 1`, and
`1 + log A ≤ Pc_{i,S}` where `Pc = t092iiPc … (C0 + c + 3) s = c₁(1 + s + log⁺Y_S + Z*_S + B_S)`. -/
theorem t092ii_penalty_section_Pc (Kn : NoiseKernel d) (ρ : Mollifier d)
    {R_K : ℝ} (hRK0 : 0 ≤ R_K) (hK : ∀ v, R_K ≤ ‖v‖ → Kn.1 v = 0)
    {Rρ : ℝ} (hRρ0 : 0 ≤ Rρ) (hRρ : ∀ v, Rρ ≤ ‖v‖ → ρ.1 v = 0)
    {Rρ' : ℝ} (hRρ'0 : 0 ≤ Rρ') (hρ : tsupport (ρ.1 : Space d → ℝ) ⊆ Metric.closedBall 0 Rρ')
    {xi : ℝ} (hxi : 0 < xi) {R : ℕ} (hR : 0 < R) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {theta : ℝ≥0∞} (htheta : theta ≤ 1) (hcount : (3 : ℝ≥0∞) ^ d * theta ≤ 2⁻¹)
    (hsmall : ENNReal.ofReal p₀ ≤ theta ^ ((⌈2 * (2 * (R : ℝ) + (R_K + Rρ))⌉₊ + 1) ^ d))
    {r₀ r₁ η : ℝ} (hr₁ : 0 < r₁) (hη : 0 ≤ η) (hbig : 1 / 2 + R_K + Rρ' < r₀ - η)
    {delta alpha η₇ c : ℝ} (hdelta : 0 < delta) (hα : 0 ≤ alpha)
    (hγ : 0 < 1 + xi * alpha - xi * annularQ Kn xi - delta) (hη₇ : 0 < η₇)
    (hη₇δ : η₇ ≤ delta / 3) (hc : 0 < c) (hcξ : c ≤ xi) :
    ∃ (Mdep : ℕ → Coord → ℕ) (C0 : ℝ), 1 ≤ C0 ∧
      (∀ N, Measurable (t092iiRefZ Kn Mdep (r₁ + η) N)) ∧
      (∀ q : ℝ, 0 < q → ∃ Dq : ℝ, 0 ≤ Dq ∧ ∀ N : ℕ,
        Integrable (fun y => Real.exp (q * t092iiRefZ Kn Mdep (r₁ + η) N y)) stdP ∧
        (∫ y, Real.exp (q * t092iiRefZ Kn Mdep (r₁ + η) N y) ∂stdP) ≤ Dq) ∧
      ∀ (K Mb n m : ℕ), m ≤ K → K ≤ n →
      ∀ (p : ℝ) (x₀ : Space d) (Sbox Rosc : ℝ) {s : ℝ},
        Real.posLog (refRR Kn ρ xi p R η₇ p₀ (n - K)) ≤ s →
      ∀ {Yf : Coord → ℝ≥0∞}, Measurable Yf → ∀ {aY : ℝ}, 0 < aY →
        (∀ z : Space d, ∫⁻ ω, cellBudget K Mb z Yf ω ^ aY
          ∂(copyLaw (fun _ : CellIdx d K Mb => stdP)) ≠ ⊤) →
      ∀ᵐ q ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))),
        q ∈ convActiveGood Kn ρ K Mb ∧
        ∀ (z : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb}) (c₀ : Space d) (Sb : ℝ) (j : Fin d)
          (c' : ℝ) (K' : PolygonalTrace (Space d)),
        c₀ ∈ Osc.box (0 : Space d) Sb → K'.trace ⊆ Osc.box (0 : Space d) Sb →
        (∀ u ∈ cbox (0 : Space d) (r₁ + η),
          |coarseMollification ρ (n : ℝ≥0)
              (coordField (cellSplitBasis d K Mb) (sharpKernelMap Kn K) (splitEquiv.symm (q.1, 0)))
              (cellCenter K z.1 + (dyadicScale (K : ℝ≥0)).1 • u) - c'| ≤
            coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K q.1) →
        IsPreconnected K'.trace →
        K'.trace ⊆ blockHomothety (cellCenter K z.1) (dyadicScale (K : ℝ≥0)).1 ''
            ((fun x => cellCenter K z.1 + x) '' s08Band (r₀ - η) (r₁ + η)) →
        Ioo (cellCenter K z.1 j - (dyadicScale (K : ℝ≥0)).1 * r₁)
            (cellCenter K z.1 j + (dyadicScale (K : ℝ≥0)).1 * r₁) ⊆
          (fun x : Space d => x j) '' K'.trace →
        K'.mass (fun x => ENNReal.ofReal
            ((s06_fieldDensity xi (convOldFields Kn ρ Mb n K q).2).val x)) ≤
          ENNReal.ofReal (dyadicScale (K : ℝ≥0)).1 *
            (ENNReal.ofReal (Real.exp (xi * (c' +
                coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K q.1))) *
              (ENNReal.ofReal (refB Kn ρ xi p R η₇ p₀ (n - K)) *
                cellBudget K Mb (cellCenter K z.1) Yf q.2)) →
        ∃ A : ℝ, 1 ≤ A ∧
          (∀ i : Fin 2, 1 + Real.log A ≤
            t092iiPc Kn Mdep (r₁ + η) K Mb n Yf xi x₀ Sbox Rosc Sb (C0 + c + 3) s i (some z) q) ∧
          ∃ sec : ℝ → Space d,
            (∀ t ∈ Ioo (cellCenter K z.1 j - (dyadicScale (K : ℝ≥0)).1 * r₁)
                (cellCenter K z.1 j + (dyadicScale (K : ℝ≥0)).1 * r₁), sec t ∈ K'.trace ∧ sec t j = t) ∧
            ∀ u : ℝ, 0 ≤ u →
              volume.real {t | t ∈ Ioo (cellCenter K z.1 j - (dyadicScale (K : ℝ≥0)).1 * r₁)
                  (cellCenter K z.1 j + (dyadicScale (K : ℝ≥0)).1 * r₁) ∧
                  u < (s06_fieldBarrier (convNew Kn ρ Mb n K (some z) q).1 m n c₀ alpha).val (sec t)} ≤
                volume.real (Ioo (cellCenter K z.1 j - (dyadicScale (K : ℝ≥0)).1 * r₁)
                  (cellCenter K z.1 j + (dyadicScale (K : ℝ≥0)).1 * r₁)) *
                  min 1 (A * Real.exp (-c * u)) := by
  obtain ⟨Mdep, C0, hC0, hZm, hZmom, hmain⟩ := t092ii_penalty_section Kn ρ hRK0 hK hRρ0 hRρ hRρ'0 hρ
    hxi hR hp₀ hp₁ htheta hcount hsmall hr₁ hη hbig hdelta hα hγ hη₇ hη₇δ hc hcξ
  refine ⟨Mdep, C0, hC0, hZm, hZmom, ?_⟩
  intro K Mb n m hmK hKn p x₀ Sbox Rosc s hs Yf hY aY haY hYmom
  filter_upwards [hmain K Mb n m hmK hKn, t092ii_cellBudget_ae_ne_top K Mb hY haY hYmom]
    with q hq hfin
  refine ⟨hq.1, ?_⟩
  intro z c₀ Sb j c' K' hc₀ hK'b hosc hpre hband hwin hmass
  have hG : 0 ≤ coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K q.1 :=
    coarseBufferOsc_nonneg _ _ _ _ _ _
  have hrefB : 0 < refB Kn ρ xi p R η₇ p₀ (n - K) := t092ii_refB_pos Kn ρ p hR η₇ hp₀ hp₁ (n - K)
  have hL : 0 ≤ refB Kn ρ xi p R η₇ p₀ (n - K) *
      (cellBudget K Mb (cellCenter K z.1) Yf q.2).toReal :=
    mul_nonneg hrefB.le ENNReal.toReal_nonneg
  have hmass' : K'.mass (fun x => ENNReal.ofReal
        ((s06_fieldDensity xi (convOldFields Kn ρ Mb n K q).2).val x)) ≤
      ENNReal.ofReal (dyadicScale (K : ℝ≥0)).1 *
        (ENNReal.ofReal (Real.exp (xi * (c' +
            coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K q.1))) *
          ENNReal.ofReal (refB Kn ρ xi p R η₇ p₀ (n - K) *
            (cellBudget K Mb (cellCenter K z.1) Yf q.2).toReal)) := by
    rw [ENNReal.ofReal_mul hrefB.le, ENNReal.ofReal_toReal (hfin z)]
    exact hmass
  have hres := hq.2 z c₀ Sb j c' (coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K q.1)
    (refB Kn ρ xi p R η₇ p₀ (n - K) * (cellBudget K Mb (cellCenter K z.1) Yf q.2).toReal) K'
    hc₀ hK'b hL hG hosc hpre hband hwin hmass'
  obtain ⟨h1A, -, sec, hsec, htail⟩ := hres
  refine ⟨_, h1A, fun i => ?_, sec, hsec, htail⟩
  have hB₁ := t092ii_depthSupMax_nonneg (t092iiOldH Kn K Mb) 0 Sb n K q
  exact t092ii_one_add_log_amp_le_Pc Kn ρ hxi.le x₀ (by linarith) hc.le p hR η₇ hp₀ hp₁ hs z q i
    (by linarith)

end PositiveQMetric

#print axioms PositiveQMetric.t092ii_cellBudget_ae_ne_top
#print axioms PositiveQMetric.t092ii_penalty_section_Pc
