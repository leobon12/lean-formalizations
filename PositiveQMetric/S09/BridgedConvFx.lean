import PositiveQMetric.S09.BridgedConvU

/-!
# The exterior product `Fx_S = Y_S (1 + Z_S)` and its moments (bridged)

* `one_add_pow_le` : `(1 + z)^n ≤ 2^n (1 + z^n)` for `z ≥ 0`;
* `moment_mul_one_add` : Hölder (`p = q = 2`): `E[(Y(1+Z))^{2q}] ≤ √E[Y^{4q}] · √(2^{4q}(1 + E Z^{4q}))`,
  with integrability;
* `cellFx_moment` : the moment clause of `S09ConvBlockDataActiveSel` for
  `Fx (some z) = cellBudget_z · (1 + cellZconv_z)`, from `s08_cell_nets`'s cell-budget moments and
  `cellZconv_moment`: `∫ Fx^{2q} ≤ e^{E L}` for every `L ≥ max L₀ 1`, uniformly in `K ≤ n`, `Mb`, `z`.
-/

noncomputable section

open MeasureTheory
open GaussianLQG GaussianLQG.GaussLp
open PositiveQMetric.Bridges
open scoped ENNReal NNReal

namespace PositiveQMetric

theorem one_add_pow_le {z : ℝ} (hz : 0 ≤ z) (n : ℕ) : (1 + z) ^ n ≤ 2 ^ n * (1 + z ^ n) := by
  have h1 : 1 + z ≤ 2 * max 1 z := by
    rcases le_total 1 z with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have h2 : (max 1 z) ^ n ≤ 1 + z ^ n := by
    rcases le_total 1 z with h | h
    · rw [max_eq_right h]; linarith [pow_nonneg hz n]
    · rw [max_eq_left h, one_pow]; linarith [pow_nonneg hz n]
  calc (1 + z) ^ n ≤ (2 * max 1 z) ^ n := pow_le_pow_left₀ (by linarith) h1 n
    _ = 2 ^ n * (max 1 z) ^ n := mul_pow _ _ _
    _ ≤ 2 ^ n * (1 + z ^ n) := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- **Moments of `Y(1+Z)`** (Hölder with `p = q = 2`). -/
theorem moment_mul_one_add {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {B : α → ℝ≥0∞} {Z : α → ℝ} (hB : Measurable B) (hZ : Measurable Z) (hZ0 : ∀ ω, 0 ≤ Z ω)
    (q : ℕ) {cB cZ : ℝ} (hcB : 0 ≤ cB) (hcZ : 0 ≤ cZ)
    (hBm : ∫⁻ ω, B ω ^ ((4 * q : ℕ) : ℝ) ∂μ ≤ ENNReal.ofReal cB)
    (hZi : Integrable (fun ω => Z ω ^ ((4 * q : ℕ) : ℝ)) μ)
    (hZm : ∫ ω, Z ω ^ ((4 * q : ℕ) : ℝ) ∂μ ≤ cZ) :
    Integrable (fun ω => ((B ω).toReal * (1 + Z ω)) ^ (2 * q)) μ ∧
      ∫ ω, ((B ω).toReal * (1 + Z ω)) ^ (2 * q) ∂μ ≤
        Real.sqrt cB * Real.sqrt ((2 : ℝ) ^ (4 * q) * (1 + cZ)) := by
  set f : α → ℝ := fun ω => ((B ω).toReal * (1 + Z ω)) ^ (2 * q) with hf_def
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω =>
    pow_nonneg (mul_nonneg ENNReal.toReal_nonneg (by linarith [hZ0 ω])) _
  have hfm : Measurable f := ((hB.ennreal_toReal).mul (measurable_const.add hZ)).pow_const _
  set g1 : α → ℝ≥0∞ := fun ω => B ω ^ ((2 * q : ℕ) : ℝ)
  set g2 : α → ℝ≥0∞ := fun ω => ENNReal.ofReal ((1 + Z ω) ^ (2 * q))
  have hg1 : Measurable g1 := hB.pow_const _
  have hg2 : Measurable g2 := ((measurable_const.add hZ).pow_const _).ennreal_ofReal
  have hpt : ∀ ω, ENNReal.ofReal (f ω) ≤ g1 ω * g2 ω := by
    intro ω
    simp only [f, g1, g2]
    rw [mul_pow, ENNReal.ofReal_mul (pow_nonneg ENNReal.toReal_nonneg _)]
    gcongr
    calc ENNReal.ofReal ((B ω).toReal ^ (2 * q)) = ENNReal.ofReal (B ω).toReal ^ (2 * q) :=
          ENNReal.ofReal_pow ENNReal.toReal_nonneg _
      _ ≤ B ω ^ (2 * q) := pow_le_pow_left' ENNReal.ofReal_toReal_le _
      _ = B ω ^ ((2 * q : ℕ) : ℝ) := (ENNReal.rpow_natCast _ _).symm
  have hg1sq : ∀ ω, g1 ω ^ (2 : ℝ) = B ω ^ ((4 * q : ℕ) : ℝ) := by
    intro ω
    simp only [g1]
    rw [← ENNReal.rpow_mul]
    congr 1
    push_cast; ring
  have hg2sq : ∀ ω, g2 ω ^ (2 : ℝ) = ENNReal.ofReal ((1 + Z ω) ^ (4 * q)) := by
    intro ω
    simp only [g2]
    have h1 : 0 ≤ (1 + Z ω) ^ (2 * q) := pow_nonneg (by linarith [hZ0 ω]) _
    rw [ENNReal.ofReal_rpow_of_nonneg h1 zero_le_two]
    congr 1
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    ring_nf
  have hZpow : ∀ ω, Z ω ^ ((4 * q : ℕ) : ℝ) = Z ω ^ (4 * q) := fun ω => Real.rpow_natCast _ _
  have hZi' : Integrable (fun ω => Z ω ^ (4 * q)) μ := by
    simpa only [hZpow] using hZi
  have hZm' : ∫ ω, Z ω ^ (4 * q) ∂μ ≤ cZ := by
    simpa only [hZpow] using hZm
  have hW : ∫⁻ ω, g2 ω ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal ((2 : ℝ) ^ (4 * q) * (1 + cZ)) := by
    simp_rw [hg2sq]
    have hint : Integrable (fun ω => (2 : ℝ) ^ (4 * q) * (1 + Z ω ^ (4 * q))) μ :=
      ((integrable_const 1).add hZi').const_mul _
    calc ∫⁻ ω, ENNReal.ofReal ((1 + Z ω) ^ (4 * q)) ∂μ
        ≤ ∫⁻ ω, ENNReal.ofReal ((2 : ℝ) ^ (4 * q) * (1 + Z ω ^ (4 * q))) ∂μ :=
          lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (one_add_pow_le (hZ0 ω) _)
      _ = ENNReal.ofReal (∫ ω, (2 : ℝ) ^ (4 * q) * (1 + Z ω ^ (4 * q)) ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal hint
            (Filter.Eventually.of_forall fun ω => by
              have := pow_nonneg (hZ0 ω) (4 * q)
              positivity)).symm
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (4 * q) * (1 + cZ)) := by
          apply ENNReal.ofReal_le_ofReal
          rw [integral_const_mul, integral_add (integrable_const 1) hZi', integral_const]
          simp only [probReal_univ, smul_eq_mul, one_mul]
          gcongr
  have hHold := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    hg1.aemeasurable hg2.aemeasurable
  have hBm' : ∫⁻ ω, g1 ω ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal cB := by
    simp_rw [hg1sq]; exact hBm
  have hbound : ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ ≤
      ENNReal.ofReal (Real.sqrt cB) * ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ (4 * q) * (1 + cZ))) := by
    calc ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ ≤ ∫⁻ ω, (g1 * g2) ω ∂μ := lintegral_mono hpt
      _ ≤ (∫⁻ ω, g1 ω ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) * (∫⁻ ω, g2 ω ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) :=
          hHold
      _ ≤ (ENNReal.ofReal cB) ^ (1 / (2 : ℝ)) *
            (ENNReal.ofReal ((2 : ℝ) ^ (4 * q) * (1 + cZ))) ^ (1 / (2 : ℝ)) := by
          gcongr
      _ = _ := by
          rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
            ENNReal.ofReal_rpow_of_nonneg hcB (by norm_num),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
  have hlt : ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ < ∞ :=
    hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hint : Integrable f μ := by
    refine ⟨hfm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hf0)]
    exact hlt
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf0)
    hfm.aestronglyMeasurable]
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    hbound
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at h2
  exact h2

variable {d : ℕ} [NeZero d]

/-- **The exterior factor at a cell**: `Fx_z = Y_z (1 + Z_z)`, and `0` at the outer cell. -/
def cellFx (Kn : NoiseKernel d) (ρ : Mollifier d) (ξ p₀ : ℝ) (R : ℕ) (chiA eta ρo ρi : ℝ)
    (K Mb n : ℕ) (Yb : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb} →
      CopySpace (fun _ : CellIdx d K Mb => Coord) → ℝ≥0∞)
    (S : CellIdx d K Mb) (ω : CopySpace (fun _ : CellIdx d K Mb => Coord)) : ℝ :=
  match S with
  | none => 0
  | some z => (Yb z ω).toReal *
      (1 + cellZconv Kn ρ ξ p₀ R chiA eta 0 ρo ρi K Mb n (cellCenter K z.1) ω)

theorem cellFx_none (Kn : NoiseKernel d) (ρ : Mollifier d) (ξ p₀ : ℝ) (R : ℕ) (chiA eta ρo ρi : ℝ)
    (K Mb n : ℕ) (Yb : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb} →
      CopySpace (fun _ : CellIdx d K Mb => Coord) → ℝ≥0∞) (ω) :
    cellFx Kn ρ ξ p₀ R chiA eta ρo ρi K Mb n Yb none ω = 0 := rfl

theorem cellFx_some (Kn : NoiseKernel d) (ρ : Mollifier d) (ξ p₀ : ℝ) (R : ℕ) (chiA eta ρo ρi : ℝ)
    (K Mb n : ℕ) (Yb : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb} →
      CopySpace (fun _ : CellIdx d K Mb => Coord) → ℝ≥0∞) (z) (ω) :
    cellFx Kn ρ ξ p₀ R chiA eta ρo ρi K Mb n Yb (some z) ω = (Yb z ω).toReal *
      (1 + cellZconv Kn ρ ξ p₀ R chiA eta 0 ρo ρi K Mb n (cellCenter K z.1) ω) := rfl

theorem cellZconv_nonneg (Kn : NoiseKernel d) (ρ : Mollifier d) {ξ p₀ : ℝ} {R : ℕ}
    (hp₀ : 0 < p₀) (hp₁ : p₀ < 1) (hR : 0 < R) (chiA eta : ℝ) (zA : Space d) (ρo ρi : ℝ)
    (K Mb n : ℕ) (z : Space d) (ω : CopySpace (fun _ : CellIdx d K Mb => Coord)) :
    0 ≤ cellZconv Kn ρ ξ p₀ R chiA eta zA ρo ρi K Mb n z ω := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  refine integral_nonneg fun h' => div_nonneg (crossingEnvelope_pos (fun N =>
    lowCrossingQuantile_pos hd stdP (convField ρ (refFine Kn))
      (fun N => measurable_sourceStationary ρ (refFine_spec Kn).measurable (N : ℝ≥0))
      ξ hp₀ hp₁ hR N) _ _).le (HigherDimLQGMetric.DGZ.acrossDist_nonneg _ _ _ _ _)

/-- **The structural clauses for `Fx`.** -/
theorem cellFx_basic (Kn : NoiseKernel d) (ρ : Mollifier d) {ξ p₀ : ℝ} {R : ℕ}
    (hp₀ : 0 < p₀) (hp₁ : p₀ < 1) (hR : 0 < R) (chiA eta ρo ρi : ℝ) (K Mb n : ℕ)
    {Yb : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb} →
      CopySpace (fun _ : CellIdx d K Mb => Coord) → ℝ≥0∞} (hYb : ∀ z, Measurable (Yb z)) :
    (∀ S, Measurable (cellFx Kn ρ ξ p₀ R chiA eta ρo ρi K Mb n Yb S)) ∧
      (∀ S ω, 0 ≤ cellFx Kn ρ ξ p₀ R chiA eta ρo ρi K Mb n Yb S ω) ∧
      ∀ z ω, (Yb z ω).toReal *
          cellZconv Kn ρ ξ p₀ R chiA eta 0 ρo ρi K Mb n (cellCenter K z.1) ω ≤
        cellFx Kn ρ ξ p₀ R chiA eta ρo ρi K Mb n Yb (some z) ω := by
  refine ⟨fun S => ?_, fun S ω => ?_, fun z ω => ?_⟩
  · rcases S with _ | z
    · exact measurable_const
    · exact (hYb z).ennreal_toReal.mul (measurable_const.add
        (measurable_cellZconv Kn ρ ξ p₀ R chiA eta 0 ρo ρi K Mb n _))
  · rcases S with _ | z
    · exact le_rfl
    · rw [cellFx_some]
      have h0 := cellZconv_nonneg Kn ρ (ξ := ξ) hp₀ hp₁ hR chiA eta 0 ρo ρi K Mb n
        (cellCenter K z.1) ω
      exact mul_nonneg ENNReal.toReal_nonneg (by linarith)
  · rw [cellFx_some]
    exact mul_le_mul_of_nonneg_left (by linarith) ENNReal.toReal_nonneg

/-- **The moment clause for `Fx`**: from `∫ Y_z^{4q} ≤ e^{C_q L}` and `E Z_z^{4q} ≤ M`,
`E Fx_S^{2q} ≤ e^{E L}` with `E = C_q/2 + log √(2^{4q}(1+M))`, for every `L ≥ 1`. -/
theorem cellFx_moment (Kn : NoiseKernel d) (ρ : Mollifier d) {ξ p₀ : ℝ} {R : ℕ}
    (hp₀ : 0 < p₀) (hp₁ : p₀ < 1) (hR : 0 < R) (chiA eta ρo ρi : ℝ) (K Mb n : ℕ)
    {Yb : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb} →
      CopySpace (fun _ : CellIdx d K Mb => Coord) → ℝ≥0∞} (hYb : ∀ z, Measurable (Yb z))
    (q : ℕ) {Cq Mmom : ℝ} (hCq : 0 ≤ Cq) (hM : 0 ≤ Mmom) {L : ℕ} (hL : 1 ≤ L)
    (hYm : ∀ z, ∫⁻ ω, Yb z ω ^ ((4 * q : ℕ) : ℝ) ∂(copyLaw (fun _ : CellIdx d K Mb => stdP)) ≤
      ENNReal.ofReal (Real.exp (Cq * L)))
    (hZi : ∀ z : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb}, Integrable (fun ω =>
      cellZconv Kn ρ ξ p₀ R chiA eta 0 ρo ρi K Mb n (cellCenter K z.1) ω ^ ((4 * q : ℕ) : ℝ))
      (copyLaw (fun _ : CellIdx d K Mb => stdP)))
    (hZm : ∀ z : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb}, (∫ ω, cellZconv Kn ρ ξ p₀ R chiA eta 0 ρo ρi K Mb n (cellCenter K z.1) ω ^
      ((4 * q : ℕ) : ℝ) ∂(copyLaw (fun _ : CellIdx d K Mb => stdP))) ≤ Mmom) :
    (∀ S, Integrable (fun ω => cellFx Kn ρ ξ p₀ R chiA eta ρo ρi K Mb n Yb S ω ^ (2 * q))
      (copyLaw (fun _ : CellIdx d K Mb => stdP))) ∧
    ∀ S, (∫ ω, cellFx Kn ρ ξ p₀ R chiA eta ρo ρi K Mb n Yb S ω ^ (2 * q)
      ∂(copyLaw (fun _ : CellIdx d K Mb => stdP))) ≤
        Real.exp ((Cq / 2 + Real.log (Real.sqrt ((2 : ℝ) ^ (4 * q) * (1 + Mmom)))) * L) := by
  set A := Real.sqrt ((2 : ℝ) ^ (4 * q) * (1 + Mmom)) with hA
  have hA1 : 1 ≤ A := by
    rw [hA, Real.one_le_sqrt]
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (2 : ℝ) ^ (4 * q) * (1 + Mmom) :=
        mul_le_mul (one_le_pow₀ (by norm_num)) (by linarith) zero_le_one (by positivity)
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA1
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hE0 : 0 ≤ (Cq / 2 + Real.log A) * L := by positivity
  have key : ∀ z : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb}, Integrable (fun ω => cellFx Kn ρ ξ p₀ R chiA eta ρo ρi K Mb n Yb (some z) ω ^
      (2 * q)) (copyLaw (fun _ : CellIdx d K Mb => stdP)) ∧
      (∫ ω, cellFx Kn ρ ξ p₀ R chiA eta ρo ρi K Mb n Yb (some z) ω ^ (2 * q)
        ∂(copyLaw (fun _ : CellIdx d K Mb => stdP))) ≤ Real.exp ((Cq / 2 + Real.log A) * L) := by
    intro z
    obtain ⟨hi, hle⟩ := moment_mul_one_add (hYb z)
      (measurable_cellZconv Kn ρ ξ p₀ R chiA eta 0 ρo ρi K Mb n (cellCenter K z.1))
      (cellZconv_nonneg Kn ρ hp₀ hp₁ hR chiA eta 0 ρo ρi K Mb n (cellCenter K z.1)) q
      (Real.exp_pos _).le hM (hYm z) (hZi z) (hZm z)
    refine ⟨hi, hle.trans ?_⟩
    rw [← Real.exp_half, ← hA]
    calc Real.exp (Cq * L / 2) * A = Real.exp (Cq * L / 2) * Real.exp (Real.log A) := by
          rw [Real.exp_log (by linarith)]
      _ ≤ Real.exp (Cq * L / 2) * Real.exp (Real.log A * L) := by
          gcongr
          nlinarith
      _ = Real.exp ((Cq / 2 + Real.log A) * L) := by
          rw [← Real.exp_add]; ring_nf
  refine ⟨fun S => ?_, fun S => ?_⟩
  · rcases S with _ | z
    · show Integrable (fun _ => (0 : ℝ) ^ (2 * q)) (copyLaw (fun _ : CellIdx d K Mb => stdP))
      exact integrable_const _
    · exact (key z).1
  · rcases S with _ | z
    · simp only [cellFx_none, integral_const, probReal_univ, smul_eq_mul, one_mul]
      rcases Nat.eq_zero_or_pos q with hq | hq
      · subst hq; simpa using Real.one_le_exp hE0
      · rw [zero_pow (by omega)]; exact (Real.exp_pos _).le
    · exact (key z).2

end PositiveQMetric

namespace PositiveQMetric

variable {d : ℕ} [NeZero d]

/-- **`Fx` for the convolution field, all clauses**: with the cell budgets `Y_z = cellBudget_z(Y N L)`
of `s08_cell_nets` (moment clause `hYmom`) and the cell crossing variables of `cellZconv_moment`,
`Fx = cellFx …` is measurable, nonnegative, dominates `Y_z Z_z`, and has
`E Fx_S^{2q} ≤ e^{E L}` uniformly in `K ≤ n`, `Mb`, `N`, `S`, `L ≥ max L₀ 1`. -/
theorem cellFx_clauses_conv (Kn : NoiseKernel d) (ρ : Mollifier d) {R_K : ℝ} (hRK0 : 0 ≤ R_K)
    (hK : ∀ v, R_K ≤ ‖v‖ → Kn.1 v = 0) {Rρ : ℝ} (hRρ0 : 0 ≤ Rρ) (hRρ : ∀ v, Rρ ≤ ‖v‖ → ρ.1 v = 0)
    {xi : ℝ} (hxi : 0 < xi) {R : ℕ} (hR : 0 < R) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {theta : ℝ≥0∞} (htheta : theta ≤ 1) (hcount : (3 : ℝ≥0∞) ^ d * theta ≤ 2⁻¹)
    (hsmall : ENNReal.ofReal p₀ ≤ theta ^ ((⌈2 * (2 * (R : ℝ) + (R_K + Rρ))⌉₊ + 1) ^ d))
    {M : ℕ} (hM : 1 ≤ M) {ρi ρo : ℝ} (hρi : 0 ≤ ρi) (hρ : ρi < ρo)
    (hA : HigherDimLFPP.DGZ.cbox (0 : Space d) ρo ⊆ HigherDimLFPP.DGZ.obox (0 : Space d) M)
    (chiA eta : ℝ) {L₀ : ℕ} {Y : ℕ → ℕ → Coord → ℝ≥0∞} (hYm : ∀ N L, Measurable (Y N L))
    (hYmom : ∀ q : ℝ, 1 < q → ∃ Cq : ℝ, 0 < Cq ∧ ∀ (K Mb N L : ℕ) (z : Space d), L₀ ≤ L →
      ∫⁻ ω, cellBudget K Mb z (Y N L) ω ^ q ∂(copyLaw (fun _ : CellIdx d K Mb => stdP)) ≤
        ENNReal.ofReal (Real.exp (Cq * L)))
    (q : ℕ) (hq : 1 ≤ q) :
    ∃ Eexp : ℝ, 0 ≤ Eexp ∧ ∀ (K Mb n N L : ℕ), K ≤ n → L₀ ≤ L → 1 ≤ L →
      let Fx := cellFx Kn ρ xi p₀ R chiA eta ρo ρi K Mb n
        (fun z => cellBudget K Mb (cellCenter K z.1) (Y N L))
      (∀ S, Measurable (Fx S)) ∧ (∀ ω S, 0 ≤ Fx S ω) ∧
      (∀ S, Integrable (fun ω => Fx S ω ^ (2 * q)) (copyLaw (fun _ : CellIdx d K Mb => stdP))) ∧
      (∀ S, (∫ ω, Fx S ω ^ (2 * q) ∂(copyLaw (fun _ : CellIdx d K Mb => stdP))) ≤
        Real.exp (Eexp * L)) ∧
      ∀ z ω, (cellBudget K Mb (cellCenter K z.1) (Y N L) ω).toReal *
          cellZconv Kn ρ xi p₀ R chiA eta 0 ρo ρi K Mb n (cellCenter K z.1) ω ≤ Fx (some z) ω := by
  have hq4 : (1 : ℝ) < ((4 * q : ℕ) : ℝ) := by
    have : (4 : ℕ) ≤ 4 * q := by omega
    exact_mod_cast (show 1 < 4 * q by omega)
  obtain ⟨Cq, hCq, hY⟩ := hYmom _ hq4
  obtain ⟨Mmom, hMpos, hZ⟩ := cellZconv_moment Kn ρ hRK0 hK hRρ0 hRρ hxi hR hp₀ hp₁ htheta hcount
    hsmall hM 0 hρi hρ hA chiA eta (s := ((4 * q : ℕ) : ℝ)) (by linarith)
  refine ⟨Cq / 2 + Real.log (Real.sqrt ((2 : ℝ) ^ (4 * q) * (1 + Mmom))), ?_, ?_⟩
  · have hA1 : 1 ≤ Real.sqrt ((2 : ℝ) ^ (4 * q) * (1 + Mmom)) := by
      rw [Real.one_le_sqrt]
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ (2 : ℝ) ^ (4 * q) * (1 + Mmom) :=
          mul_le_mul (one_le_pow₀ (by norm_num)) (by linarith) zero_le_one (by positivity)
    have := Real.log_nonneg hA1
    positivity
  intro K Mb n N L hKn hL hL1
  have hYb : ∀ z : {z : Fin d → ℤ // z ∈ fineBlockBox d K Mb},
      Measurable (cellBudget K Mb (cellCenter K z.1) (Y N L)) :=
    fun z => measurable_cellBudget K Mb _ (hYm N L)
  obtain ⟨h1, h2, h3⟩ := cellFx_basic Kn ρ (ξ := xi) hp₀ hp₁ hR chiA eta ρo ρi K Mb n hYb
  obtain ⟨h4, h5⟩ := cellFx_moment Kn ρ hp₀ hp₁ hR chiA eta ρo ρi K Mb n hYb q hCq.le hMpos.le hL1
    (fun z => hY K Mb N L (cellCenter K z.1) hL) (fun z => (hZ K Mb n hKn _).1)
    (fun z => (hZ K Mb n hKn _).2)
  exact ⟨h1, fun ω S => h2 S ω, h4, h5, h3⟩

end PositiveQMetric

#print axioms PositiveQMetric.moment_mul_one_add
#print axioms PositiveQMetric.cellFx_moment
#print axioms PositiveQMetric.cellFx_clauses_conv
