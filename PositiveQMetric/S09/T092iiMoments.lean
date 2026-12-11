import PositiveQMetric.S09.T092iiPenalty
import PositiveQMetric.S09.BridgedCellClauses
import PositiveQMetric.S09.BridgedConvCoef

/-!
# T09-2ii (10): the coefficient `Pc` and the three exponential moments of `coefficient_clauses`

* `t092iiCellZ`: `Z*_S`, the reference correction read at the coordinates of cell `S`;
  `t092ii_cellZ_moments`: every fixed exponential moment is bounded uniformly in `K, Mb, n, S`
  (the reference moments of `t092ii_ref_level_tail` and `measurePreserving_cellPoint`).
* `t092ii_depthSup_moment_uniform`: E-21's sharp suprema (`sharp_field_exp_sup_abs`) through depth `m`,
  `∫ e^{a T_{N,m}} ≤ e^{C(m+1)}`, with `C` chosen before the noise space (the uniform form of
  `s02DepthSupMomentInput_sharp`).
* `t092iiCellB`: `B = 2ξG + 2T_{n,K}` (`G` the coarse buffer oscillation of the consumer, `T_{n,K}` the old
  sharp suprema over the box); `t092ii_cellB_moments`: `∫ e^{aB} ≤ e^{C_B(K+1)}` uniformly in `Mb, n, x₀`.
* `t092iiPc`: `Pc = c₁(1 + s + Yl_S + Z*_S + B)`, measurable; `t092ii_one_add_log_amp_le_Pc`:
  `1 + log A_{i,S} ≤ Pc` for §8's core bound `L = refB_{n-K} Y_S` when `log⁺ refRR_{n-K} ≤ s`.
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

/-- `Z*_S`: the reference correction at the coordinates of cell `S`. -/
def t092iiCellZ (Kn : NoiseKernel d) (Mdep : ℕ → Coord → ℕ) (Sref : ℝ) (K Mb n : ℕ) :
    CellIdx d K Mb → Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) → ℝ
  | none => fun _ => 0
  | some z => fun q => t092iiRefZ Kn Mdep Sref (n - K) (cellPoint K Mb (cellCenter K z.1) q)

theorem t092iiCellZ_nonneg (Kn : NoiseKernel d) (Mdep : ℕ → Coord → ℕ) (Sref : ℝ) (K Mb n : ℕ)
    (S : CellIdx d K Mb) (q) : 0 ≤ t092iiCellZ Kn Mdep Sref K Mb n S q := by
  cases S with
  | none => exact le_rfl
  | some z => exact t092iiRefZ_nonneg Kn Mdep Sref _ _

/-- **Moments of `Z*_S`**, uniform in `K, Mb, n, S`. -/
theorem t092ii_cellZ_moments (Kn : NoiseKernel d) {Mdep : ℕ → Coord → ℕ} {Sref : ℝ}
    (hZm : ∀ N, Measurable (t092iiRefZ Kn Mdep Sref N))
    (hZmom : ∀ q : ℝ, 0 < q → ∃ Dq : ℝ, 0 ≤ Dq ∧ ∀ N : ℕ,
      Integrable (fun y => Real.exp (q * t092iiRefZ Kn Mdep Sref N y)) stdP ∧
      (∫ y, Real.exp (q * t092iiRefZ Kn Mdep Sref N y) ∂stdP) ≤ Dq)
    {a : ℝ} (ha : 0 < a) :
    ∃ DZ : ℝ, 0 ≤ DZ ∧ ∀ (K Mb n : ℕ) (S : CellIdx d K Mb),
      Measurable (t092iiCellZ Kn Mdep Sref K Mb n S) ∧
      Integrable (fun q => Real.exp (a * t092iiCellZ Kn Mdep Sref K Mb n S q))
        (stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))) ∧
      (∫ q, Real.exp (a * t092iiCellZ Kn Mdep Sref K Mb n S q)
        ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP)))) ≤ DZ := by
  obtain ⟨Dq, hDq, hmom⟩ := hZmom a ha
  refine ⟨max Dq 1, le_trans zero_le_one (le_max_right _ _), fun K Mb n S => ?_⟩
  cases S with
  | none =>
    have h0 : (fun q : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) =>
        Real.exp (a * t092iiCellZ Kn Mdep Sref K Mb n none q)) = fun _ => 1 := by
      funext q; simp [t092iiCellZ]
    refine ⟨measurable_const, ?_, ?_⟩
    · rw [h0]; exact integrable_const 1
    · rw [h0, integral_const, probReal_univ, smul_eq_mul, mul_one]
      exact le_max_right _ _
  | some z =>
    have hmp := measurePreserving_cellPoint (d := d) K Mb (cellCenter K z.1)
    have hf : Measurable (fun y => Real.exp (a * t092iiRefZ Kn Mdep Sref (n - K) y)) :=
      (measurable_const.mul (hZm _)).exp
    refine ⟨(hZm _).comp hmp.measurable, ?_, ?_⟩
    · exact (hmp.integrable_comp hf.aestronglyMeasurable).2 (hmom (n - K)).1
    · have h := integral_map (μ := stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP)))
        hmp.measurable.aemeasurable (f := fun y => Real.exp (a * t092iiRefZ Kn Mdep Sref (n - K) y))
        (by rw [hmp.map_eq]; exact hf.aestronglyMeasurable)
      rw [hmp.map_eq] at h
      change (∫ q, (fun y => Real.exp (a * t092iiRefZ Kn Mdep Sref (n - K) y))
        (cellPoint K Mb (cellCenter K z.1) q) ∂_) ≤ _
      rw [← h]
      exact (hmom (n - K)).2.trans (le_max_left _ _)

omit [NeZero d] in
/-- **The sharp suprema through depth `m`**, with a constant chosen before the noise space. -/
theorem t092ii_depthSup_moment_uniform {κ : Rd d → ℝ} [NeZero d] (hκ : IsLFPPKernel κ)
    {R q : ℝ} (hR : 0 ≤ R) (hq : 0 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ},
      IsWhiteNoise P W → ∀ {H : ℕ → Rd d → Ω → ℝ},
      (∀ j : ℕ, IsBandVersion P W κ ((2 : ℝ) ^ (-(j : ℝ))) 1 (H j)) → ∀ (x₀ : Space d) (N m : ℕ),
      Integrable (fun ω => Real.exp (q * depthSupMax H x₀ R N m ω)) P ∧
      (∫ ω, Real.exp (q * depthSupMax H x₀ R N m ω) ∂P) ≤ Real.exp (C * ((m : ℝ) + 1)) := by
  obtain ⟨C, hC, hmom⟩ := sharp_field_exp_sup_abs.{0} hκ hR hq
  refine ⟨C + 1, by linarith, ?_⟩
  intro Ω _ P W hW H hH x₀ N m
  have := hW.isProbabilityMeasure
  set s := Finset.range (min m N + 1) with hsdef
  have hS : ∀ j, Integrable (fun ω => Real.exp (q * ⨆ z : Osc.box x₀ R, |H j z ω|)) P ∧
      (∫ ω, Real.exp (q * ⨆ z : Osc.box x₀ R, |H j z ω|) ∂P) ≤
        Real.exp (C * ((j : ℝ) * Real.log 2 + 1)) := by
    intro j
    have ha : (0 : ℝ) < (2 : ℝ) ^ (-(j : ℝ)) := by positivity
    have ha1 : (2 : ℝ) ^ (-(j : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp)
    obtain ⟨hi, hb⟩ := hmom hW ha ha1 (hH j) x₀
    refine ⟨hi, hb.trans_eq ?_⟩
    congr 2
    rw [one_div, ← Real.rpow_neg (by norm_num), neg_neg, Real.log_rpow (by norm_num)]
  have hT : Measurable (depthSupMax H x₀ R N m) :=
    measurable_depthSupMax (fun j z => (hH j).measurable z) (fun j ω => (hH j).continuous ω) x₀ R N m
  have hfm : Measurable (fun ω => Real.exp (q * depthSupMax H x₀ R N m ω)) :=
    (measurable_const.mul hT).exp
  have hpoint : ∀ ω, Real.exp (q * depthSupMax H x₀ R N m ω) ≤
      ∑ j ∈ s, Real.exp (q * ⨆ z : Osc.box x₀ R, |H j z ω|) := fun ω =>
    exp_mul_sup'_le_sum s Finset.nonempty_range_add_one _ hq.le
  have hsumi : Integrable (fun ω => ∑ j ∈ s, Real.exp (q * ⨆ z : Osc.box x₀ R, |H j z ω|)) P :=
    integrable_finset_sum s fun j _ => (hS j).1
  have hint : Integrable (fun ω => Real.exp (q * depthSupMax H x₀ R N m ω)) P :=
    hsumi.mono' hfm.aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact hpoint ω)
  refine ⟨hint, ?_⟩
  calc (∫ ω, Real.exp (q * depthSupMax H x₀ R N m ω) ∂P)
      ≤ ∫ ω, ∑ j ∈ s, Real.exp (q * ⨆ z : Osc.box x₀ R, |H j z ω|) ∂P :=
        integral_mono hint hsumi hpoint
    _ = ∑ j ∈ s, ∫ ω, Real.exp (q * ⨆ z : Osc.box x₀ R, |H j z ω|) ∂P :=
        integral_finset_sum s fun j _ => (hS j).1
    _ ≤ ∑ _j ∈ s, Real.exp (C * ((m : ℝ) * Real.log 2 + 1)) := by
        apply Finset.sum_le_sum
        intro j hj
        have hjm : j ≤ m := by
          have := Finset.mem_range.mp hj
          omega
        refine (hS j).2.trans (Real.exp_le_exp.mpr ?_)
        have : (j : ℝ) ≤ m := by exact_mod_cast hjm
        have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        exact mul_le_mul_of_nonneg_left (by nlinarith) hC.le
    _ ≤ Real.exp ((C + 1) * ((m : ℝ) + 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
        have hmin : ((min m N + 1 : ℕ) : ℝ) ≤ (m : ℝ) + 1 := by
          push_cast; exact_mod_cast (by omega : min m N + 1 ≤ m + 1)
        have hm1 : (m : ℝ) + 1 ≤ Real.exp (m : ℝ) := by
          have := Real.add_one_le_exp (m : ℝ); linarith
        have hl : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
        have hexp : Real.exp (C * ((m : ℝ) * Real.log 2 + 1)) ≤ Real.exp (C * ((m : ℝ) + 1)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
            hC.le)
        calc ((min m N + 1 : ℕ) : ℝ) * Real.exp (C * ((m : ℝ) * Real.log 2 + 1))
            ≤ Real.exp (m : ℝ) * Real.exp (C * ((m : ℝ) + 1)) :=
              mul_le_mul (hmin.trans hm1) hexp (Real.exp_pos _).le (Real.exp_pos _).le
          _ ≤ Real.exp ((C + 1) * ((m : ℝ) + 1)) := by
              rw [← Real.exp_add]
              exact Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) m])

/-- `B = 2ξG + 2T_{n,K}`: the coarse oscillation of the consumer and the old sharp suprema. -/
def t092iiCellB (Kn : NoiseKernel d) (K Mb n : ℕ) (xi : ℝ) (x₀ : Space d) (Sbox Rosc Sb : ℝ)
    (q : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord)) : ℝ :=
  2 * xi * coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K q.1 +
    2 * depthSupMax (t092iiOldH Kn K Mb) 0 Sb n K q

theorem measurable_t092iiOldH_sup (Kn : NoiseKernel d) (K Mb : ℕ) (Sb : ℝ) (n m : ℕ) :
    Measurable (depthSupMax (t092iiOldH Kn K Mb) 0 Sb n m) := by
  have hs := cellSplit_spec d K Mb
  have hmp := measurePreserving_t092iiSplitPoint (d := d) K Mb
  have hHm : ∀ j z, Measurable (t092iiOldH Kn K Mb j z) := fun j z =>
    ((splitField_isBandVersion hs.orth hs.complete Kn j).measurable z).comp hmp.measurable
  exact measurable_depthSupMax hHm (fun j ω => (coordField (cellSplitBasis d K Mb)
    (sharpKernelMap Kn j) (copyOldPoint ω)).continuous) 0 Sb n m

/-- **Moments of `B`**, uniform in `Mb, n, x₀`. -/
theorem t092ii_cellB_moments (Kn : NoiseKernel d) {xi Sbox Rosc Sb a : ℝ} (hxi : 0 ≤ xi)
    (hSbox : 0 ≤ Sbox) (hRosc : 0 ≤ Rosc) (hSb : 0 ≤ Sb) (ha : 0 < a) :
    ∃ CB : ℝ, 0 ≤ CB ∧ ∀ (K Mb n : ℕ) (x₀ : Space d), K ≤ n →
      Measurable (t092iiCellB Kn K Mb n xi x₀ Sbox Rosc Sb) ∧
      Integrable (fun q => Real.exp (a * t092iiCellB Kn K Mb n xi x₀ Sbox Rosc Sb q))
        (stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP))) ∧
      (∫ q, Real.exp (a * t092iiCellB Kn K Mb n xi x₀ Sbox Rosc Sb q)
        ∂(stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP)))) ≤ Real.exp (CB * ((K : ℝ) + 1)) := by
  obtain ⟨H₀, hH₀, hosc⟩ := cell_oscillation_clauses Kn hRosc hSbox
    (C := 2 * a * (2 * xi) + 1) (by positivity)
  obtain ⟨C, hC, hsup⟩ := t092ii_depthSup_moment_uniform (d := d) Kn.2 hSb
    (q := 2 * a * 2) (by positivity)
  refine ⟨2 * H₀ + C + 1, by positivity, fun K Mb n x₀ hKn => ?_⟩
  set μ := stdP.prod (copyLaw (fun _ : CellIdx d K Mb => stdP)) with hμ
  set G : Coord → ℝ := coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K with hG
  obtain ⟨hGm, -, -, hGi2, hGb2⟩ := hosc K Mb x₀
  set T := depthSupMax (t092iiOldH Kn K Mb) 0 Sb n K with hT
  have hTm : Measurable T := measurable_t092iiOldH_sup Kn K Mb Sb n K
  have hBm : Measurable (t092iiCellB Kn K Mb n xi x₀ Sbox Rosc Sb) :=
    ((measurable_const.mul (hGm.comp measurable_fst)).add (measurable_const.mul hTm))
  refine ⟨hBm, ?_⟩
  -- the `G` part on the product space
  have hfst := measurePreserving_fst (μ := stdP) (ν := copyLaw (fun _ : CellIdx d K Mb => stdP))
  set c₂ : ℝ := 2 * a * (2 * xi) + 1 with hc₂
  have hGexp : Measurable (fun h => Real.exp ((2 * c₂) * G h)) :=
    (measurable_const.mul hGm).exp
  have hGi : Integrable (fun q : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) =>
      Real.exp ((2 * c₂) * G q.1)) μ :=
    (hfst.integrable_comp hGexp.aestronglyMeasurable).2 hGi2
  have hGint : ∫ q, Real.exp ((2 * c₂) * G q.1) ∂μ = ∫ h, Real.exp ((2 * c₂) * G h) ∂stdP := by
    have h := integral_map (μ := μ) hfst.measurable.aemeasurable
      (f := fun h => Real.exp ((2 * c₂) * G h)) (by rw [hfst.map_eq]; exact hGexp.aestronglyMeasurable)
    rw [hfst.map_eq] at h
    exact h.symm
  -- the `T` part, through the split space
  have hs := cellSplit_spec d K Mb
  have hW2 : IsWhiteNoise (stdP.prod stdP) (splitNoise (cellSplitBasis d K Mb)) :=
    isWhiteNoise_splitNoise hs.orth hs.complete
  obtain ⟨hTi', hTb'⟩ := hsup hW2 (H := fun j z p => coordField (cellSplitBasis d K Mb)
    (sharpKernelMap Kn j) (splitEquiv.symm p) z)
    (fun j => splitField_isBandVersion hs.orth hs.complete Kn j) 0 n K
  have hmp := measurePreserving_t092iiSplitPoint (d := d) K Mb
  have hTexp' : Measurable (fun p : Coord × Coord => Real.exp ((2 * a * 2) *
      depthSupMax (fun j z p => coordField (cellSplitBasis d K Mb) (sharpKernelMap Kn j)
        (splitEquiv.symm p) z) 0 Sb n K p)) :=
    (measurable_const.mul (measurable_depthSupMax (fun j z =>
      (splitField_isBandVersion hs.orth hs.complete Kn j).measurable z)
      (fun j p => (coordField (cellSplitBasis d K Mb) (sharpKernelMap Kn j)
        (splitEquiv.symm p)).continuous) 0 Sb n K)).exp
  have hTcomp : (fun q : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) =>
      Real.exp ((2 * a * 2) * T q)) = (fun p : Coord × Coord => Real.exp ((2 * a * 2) *
      depthSupMax (fun j z p => coordField (cellSplitBasis d K Mb) (sharpKernelMap Kn j)
        (splitEquiv.symm p) z) 0 Sb n K p)) ∘ t092iiSplitPoint := rfl
  have hTi : Integrable (fun q => Real.exp ((2 * a * 2) * T q)) μ := by
    rw [hTcomp]
    exact (hmp.integrable_comp hTexp'.aestronglyMeasurable).2 hTi'
  have hTint : ∫ q, Real.exp ((2 * a * 2) * T q) ∂μ ≤ Real.exp (C * ((K : ℝ) + 1)) := by
    rw [hTcomp]
    have h := integral_map (μ := μ) hmp.measurable.aemeasurable
      (f := fun p : Coord × Coord => Real.exp ((2 * a * 2) *
        depthSupMax (fun j z p => coordField (cellSplitBasis d K Mb) (sharpKernelMap Kn j)
          (splitEquiv.symm p) z) 0 Sb n K p))
      (by rw [hmp.map_eq]; exact hTexp'.aestronglyMeasurable)
    rw [hmp.map_eq] at h
    rw [Function.comp_def, ← h]
    exact hTb'
  -- `e^{aB} ≤ (e^{2c₂ G} + e^{4a T}) / 2`
  have hpt : ∀ q : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord),
      Real.exp (a * t092iiCellB Kn K Mb n xi x₀ Sbox Rosc Sb q) ≤
        (Real.exp ((2 * c₂) * G q.1) + Real.exp ((2 * a * 2) * T q)) / 2 := by
    intro q
    have hG0 : 0 ≤ G q.1 := coarseBufferOsc_nonneg _ _ _ _ _ _
    set x := Real.exp (c₂ * G q.1)
    set y := Real.exp (a * 2 * T q)
    have hx2 : x ^ 2 = Real.exp ((2 * c₂) * G q.1) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hy2 : y ^ 2 = Real.exp ((2 * a * 2) * T q) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hle : Real.exp (a * t092iiCellB Kn K Mb n xi x₀ Sbox Rosc Sb q) ≤ x * y := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      unfold t092iiCellB
      rw [← hG]
      have : a * (2 * xi * G q.1) ≤ c₂ * G q.1 := by
        rw [hc₂]; nlinarith [mul_nonneg ha.le hxi]
      nlinarith
    rw [← hx2, ← hy2]
    nlinarith [sq_nonneg (x - y)]
  have hdom : Integrable (fun q : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) =>
      (Real.exp ((2 * c₂) * G q.1) + Real.exp ((2 * a * 2) * T q)) / 2) μ :=
    (hGi.add hTi).div_const 2
  have hBi : Integrable (fun q => Real.exp (a * t092iiCellB Kn K Mb n xi x₀ Sbox Rosc Sb q)) μ :=
    hdom.mono' (measurable_const.mul hBm).exp.aestronglyMeasurable (ae_of_all _ fun q => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact hpt q)
  refine ⟨hBi, ?_⟩
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  calc (∫ q, Real.exp (a * t092iiCellB Kn K Mb n xi x₀ Sbox Rosc Sb q) ∂μ)
      ≤ ∫ q, (Real.exp ((2 * c₂) * G q.1) + Real.exp ((2 * a * 2) * T q)) / 2 ∂μ :=
        integral_mono hBi hdom hpt
    _ = ((∫ q, Real.exp ((2 * c₂) * G q.1) ∂μ) + ∫ q, Real.exp ((2 * a * 2) * T q) ∂μ) / 2 := by
        rw [integral_div, integral_add hGi hTi]
    _ ≤ (H₀ * Real.exp (H₀ * Real.sqrt K) + Real.exp (C * ((K : ℝ) + 1))) / 2 := by
        rw [hGint]
        have := hGb2
        rw [show 2 * (2 * a * (2 * xi) + 1) = 2 * c₂ by rw [hc₂]] at this
        linarith
    _ ≤ Real.exp ((2 * H₀ + C + 1) * ((K : ℝ) + 1)) := by
        have hsq : Real.sqrt K ≤ (K : ℝ) + 1 := by
          rw [Real.sqrt_le_left (by positivity)]
          nlinarith
        have hH1 : H₀ ≤ Real.exp (H₀ * ((K : ℝ) + 1)) := by
          have := Real.add_one_le_exp (H₀ * ((K : ℝ) + 1))
          nlinarith [mul_nonneg hH₀ hK0]
        have h1 : H₀ * Real.exp (H₀ * Real.sqrt K) ≤ Real.exp ((2 * H₀ + C + 1) * ((K : ℝ) + 1)) := by
          calc H₀ * Real.exp (H₀ * Real.sqrt K)
              ≤ Real.exp (H₀ * ((K : ℝ) + 1)) * Real.exp (H₀ * ((K : ℝ) + 1)) :=
                mul_le_mul hH1 (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsq hH₀))
                  (Real.exp_pos _).le (Real.exp_pos _).le
            _ = Real.exp (2 * H₀ * ((K : ℝ) + 1)) := by rw [← Real.exp_add]; ring_nf
            _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)
        have h2 : Real.exp (C * ((K : ℝ) + 1)) ≤ Real.exp ((2 * H₀ + C + 1) * ((K : ℝ) + 1)) :=
          Real.exp_le_exp.mpr (by nlinarith)
        linarith

omit [NeZero d] in
theorem t092ii_depthSupMax_nonneg {Ω : Type*} (H : ℕ → Space d → Ω → ℝ) (x₀ : Space d) (R : ℝ)
    (N m : ℕ) (ω : Ω) : 0 ≤ depthSupMax H x₀ R N m ω := by
  unfold depthSupMax
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' Finset.nonempty_range_add_one
    (fun j => ⨆ z : Osc.box x₀ R, |H j z ω|)
  rw [hj]
  exact Real.iSup_nonneg fun _ => abs_nonneg _

theorem t092iiCellB_nonneg (Kn : NoiseKernel d) (K Mb n : ℕ) {xi : ℝ} (hxi : 0 ≤ xi) (x₀ : Space d)
    (Sbox Rosc Sb : ℝ) (q : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord)) :
    0 ≤ t092iiCellB Kn K Mb n xi x₀ Sbox Rosc Sb q := by
  unfold t092iiCellB
  have h1 := coarseBufferOsc_nonneg (cellCoarseField Kn K Mb) x₀ Sbox Rosc K q.1
  have h2 := t092ii_depthSupMax_nonneg (t092iiOldH Kn K Mb) 0 Sb n K q
  positivity

/-- **The penalty coefficient** `Pc = c₁(1 + s + Yl_S + Z*_S + B)`. -/
def t092iiPc (Kn : NoiseKernel d) (Mdep : ℕ → Coord → ℕ) (Sref : ℝ) (K Mb n : ℕ)
    (Yf : Coord → ℝ≥0∞) (xi : ℝ) (x₀ : Space d) (Sbox Rosc Sb c₁ s : ℝ) :
    Fin 2 → CellIdx d K Mb → Coord × CopySpace (fun _ : CellIdx d K Mb => Coord) → ℝ :=
  fun _ S q => c₁ * (1 + s + cellYl K Mb Yf S q + t092iiCellZ Kn Mdep Sref K Mb n S q +
    t092iiCellB Kn K Mb n xi x₀ Sbox Rosc Sb q)

theorem measurable_t092iiPc (Kn : NoiseKernel d) {Mdep : ℕ → Coord → ℕ} {Sref : ℝ}
    (hZm : ∀ N, Measurable (t092iiRefZ Kn Mdep Sref N)) (K Mb n : ℕ) {Yf : Coord → ℝ≥0∞}
    (hY : Measurable Yf) (xi : ℝ) (x₀ : Space d) {Sbox Rosc Sb : ℝ} (hSbox : 0 ≤ Sbox)
    (hRosc : 0 ≤ Rosc) (c₁ s : ℝ) (i : Fin 2) (S : CellIdx d K Mb) :
    Measurable (t092iiPc Kn Mdep Sref K Mb n Yf xi x₀ Sbox Rosc Sb c₁ s i S) := by
  have hZ : Measurable (t092iiCellZ Kn Mdep Sref K Mb n S) := by
    cases S with
    | none => exact measurable_const
    | some z => exact (hZm _).comp (measurable_cellPoint K Mb _)
  obtain ⟨H₀, -, hosc⟩ := cell_oscillation_clauses Kn hRosc hSbox (C := 1) one_pos
  have hGm := (hosc K Mb x₀).1
  have hB : Measurable (t092iiCellB Kn K Mb n xi x₀ Sbox Rosc Sb) :=
    (measurable_const.mul (hGm.comp measurable_fst)).add
      (measurable_const.mul (measurable_t092iiOldH_sup Kn K Mb Sb n K))
  exact measurable_const.mul ((((measurable_const.add (measurable_cellYl K Mb hY S)).add hZ).add
    hB))

/-- **`1 ≤ Pc`** (`c₁ ≥ 1`, `s ≥ 0`). -/
theorem one_le_t092iiPc (Kn : NoiseKernel d) (Mdep : ℕ → Coord → ℕ) (Sref : ℝ) (K Mb n : ℕ)
    (Yf : Coord → ℝ≥0∞) {xi : ℝ} (hxi : 0 ≤ xi) (x₀ : Space d) (Sbox Rosc Sb : ℝ) {c₁ s : ℝ}
    (hc₁ : 1 ≤ c₁) (hs : 0 ≤ s) (i : Fin 2) (S : CellIdx d K Mb) (q) :
    1 ≤ t092iiPc Kn Mdep Sref K Mb n Yf xi x₀ Sbox Rosc Sb c₁ s i S q := by
  unfold t092iiPc
  have h1 := cellYl_nonneg K Mb Yf S q
  have h2 := t092iiCellZ_nonneg Kn Mdep Sref K Mb n S q
  have h3 := t092iiCellB_nonneg Kn K Mb n hxi x₀ Sbox Rosc Sb q
  have h4 : 1 ≤ 1 + s + cellYl K Mb Yf S q + t092iiCellZ Kn Mdep Sref K Mb n S q +
      t092iiCellB Kn K Mb n xi x₀ Sbox Rosc Sb q := by linarith
  nlinarith

/-- §8's reference core envelope is positive. -/
theorem t092ii_refB_pos (Kn : NoiseKernel d) (ρ : Mollifier d) {xi : ℝ} (p : ℝ) {R : ℕ} (hR : 0 < R)
    (η₇ : ℝ) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1) (N : ℕ) :
    0 < refB Kn ρ xi p R η₇ p₀ N := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have henv : 0 < crossingEnvelope (lowCrossingQuantile stdP (convField ρ (refFine Kn)) xi p₀ R)
      ((1 - xi * annularQ Kn xi) - η₇) N :=
    crossingEnvelope_pos (fun N => lowCrossingQuantile_pos hd stdP (convField ρ (refFine Kn))
      (fun N => measurable_sourceStationary ρ (refFine_spec Kn).measurable (N : ℝ≥0)) xi hp₀ hp₁ hR N)
      _ _
  unfold refB combinedEnvelope
  rw [s08SrcC_eq_conv]
  exact mul_pos (recordRatio_pos _ _ _) henv

/-- **`1 + log A_{i,S} ≤ Pc_{i,S}`** for §8's core bound `L = refB_{n-K} Y_S`. -/
theorem t092ii_one_add_log_amp_le_Pc (Kn : NoiseKernel d) (ρ : Mollifier d) {Mdep : ℕ → Coord → ℕ}
    {Sref : ℝ} {K Mb n : ℕ} {Yf : Coord → ℝ≥0∞} {xi : ℝ} (hxi : 0 ≤ xi) (x₀ : Space d)
    {Sbox Rosc Sb : ℝ} {C0 c : ℝ} (hC0 : 0 ≤ C0) (hc : 0 ≤ c) (p : ℝ) {R : ℕ} (hR : 0 < R)
    (η₇ : ℝ) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1) {s : ℝ}
    (hs : Real.posLog (refRR Kn ρ xi p R η₇ p₀ (n - K)) ≤ s)
    (z : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb})
    (q : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord)) (i : Fin 2)
    (hB₁ : 0 ≤ 2 * depthSupMax (t092iiOldH Kn K Mb) 0 Sb n K q) :
    1 + Real.log (t092iiAmp C0 c xi (coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K q.1)
        (refB Kn ρ xi p R η₇ p₀ (n - K) *
          (cellBudget K Mb (cellCenter K z.1) Yf q.2).toReal)
        (t092iiEnv Kn ρ xi p₀ R η₇ (n - K))
        (t092iiRefZ Kn Mdep Sref (n - K) (cellPoint K Mb (cellCenter K z.1) q))
        (2 * depthSupMax (t092iiOldH Kn K Mb) 0 Sb n K q)) ≤
      t092iiPc Kn Mdep Sref K Mb n Yf xi x₀ Sbox Rosc Sb (C0 + c + 3) s i (some z) q := by
  have hCenv : 0 < t092iiEnv Kn ρ xi p₀ R η₇ (n - K) :=
    crossingEnvelope_pos (fun n => lowCrossingQuantile_pos (Nat.pos_of_ne_zero (NeZero.ne d)) stdP _
      (measurable_convField (refFine_spec Kn) ρ) xi hp₀ hp₁ hR n) _ _
  have hG0 : 0 ≤ coarseBufferOsc (cellCoarseField Kn K Mb) x₀ Sbox Rosc K q.1 :=
    coarseBufferOsc_nonneg _ _ _ _ _ _
  have hL : 0 ≤ refB Kn ρ xi p R η₇ p₀ (n - K) *
      (cellBudget K Mb (cellCenter K z.1) Yf q.2).toReal := mul_nonneg (t092ii_refB_pos Kn ρ p hR η₇ hp₀ hp₁ (n - K)).le ENNReal.toReal_nonneg
  have hlog := t092ii_log_amp_le hC0 hc hxi hG0 hL hCenv (t092iiRefZ_nonneg Kn Mdep Sref (n - K) (cellPoint K Mb (cellCenter K z.1) q)) hB₁
  have hpl := t092ii_posLog_refB_le Kn ρ (xi := xi) p hR η₇ hp₀ hp₁ (n - K)
    ((cellBudget K Mb (cellCenter K z.1) Yf q.2).toReal)
  refine hlog.trans ?_
  unfold t092iiPc t092iiCellB t092iiCellZ cellYl
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  simp only
  linarith

end PositiveQMetric

#print axioms PositiveQMetric.t092ii_cellZ_moments
#print axioms PositiveQMetric.t092ii_depthSup_moment_uniform
#print axioms PositiveQMetric.t092ii_cellB_moments
#print axioms PositiveQMetric.measurable_t092iiPc
#print axioms PositiveQMetric.one_le_t092iiPc
#print axioms PositiveQMetric.t092ii_refB_pos
#print axioms PositiveQMetric.t092ii_one_add_log_amp_le_Pc
