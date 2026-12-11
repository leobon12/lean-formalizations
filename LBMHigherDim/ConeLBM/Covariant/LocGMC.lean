import LBMHigherDim.ConeLBM.Covariant.SeqSelect

/-!
# The local vague limit of a sequence of measures, made exactly covariant (blueprint L6, Definition L6.3 (b))

For a sequence `μ_k` of locally finite measures on `ℝ^d` (here the mollified GMC `gmcApprox α f (δ k)` of a field `f`), the
blueprint's GMC functional is the vague limit of `μ_k` on the largest open set where it exists, with its atoms removed. We
realise it **without choosing balls**, by averaging over all windows (so the translation covariance is a change of variables):

* `winCut y j x = (2^{-j} − |x − y|)⁺` (the window of centre `y` and radius `2^{-j}`), `locSeq μs y j k = winCut y j · μ_k`,
  `locLim μs y j` its vague limit (`0` if none), `winGood μs j` the centres where it exists;
* `winAvg μs = Σ_j ∫ locLim μs y j dy`, `winWeight μs x = Σ_j ∫_{winGood} winCut y j x dy`,
  `locGlue μs = winAvg μs / winWeight μs`; `covLim μs` = its atom-free part, set to `0` unless it is finite on balls.

Where `μ_k → μ` vaguely on all of `ℝ^d` and `μ` has no atoms, `covLim μs = μ` (**`covLim_of_isVagueLimitSeq`**): every window
converges, `winAvg = C μ` and `winWeight ≡ C` with `C = Σ_j ∫ winCut 0 j ∈ (0, ∞)`. Near a point where the sequence does not
converge only the windows avoiding it count, which is what makes the construction local (blueprint Lemma L6.5 (b)).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

namespace LBMHigherDim

open HigherDimLQGMetric GMCTilings
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-! ### Windows -/

/-- The window cutoff `(2^{-j} − |x − y|)⁺`. -/
def winCut (y : Rd d) (j : ℕ) (x : Rd d) : ℝ := max ((2 : ℝ)⁻¹ ^ j - ‖x - y‖) 0

theorem winCut_nonneg (y : Rd d) (j : ℕ) (x : Rd d) : 0 ≤ winCut y j x := le_max_right _ _

theorem winCut_le_pow (y : Rd d) (j : ℕ) (x : Rd d) : winCut y j x ≤ (2 : ℝ)⁻¹ ^ j :=
  max_le (by linarith [norm_nonneg (x - y)]) (by positivity)

theorem continuous_winCut_uncurry (j : ℕ) : Continuous fun p : Rd d × Rd d => winCut p.1 j p.2 :=
  (continuous_const.sub (continuous_snd.sub continuous_fst).norm).max continuous_const

theorem continuous_winCut (y : Rd d) (j : ℕ) : Continuous (winCut y j) :=
  (continuous_const.sub (continuous_id.sub continuous_const).norm).max continuous_const

theorem winCut_eq_zero {y : Rd d} {j : ℕ} {x : Rd d} (hx : (2 : ℝ)⁻¹ ^ j ≤ ‖x - y‖) : winCut y j x = 0 :=
  max_eq_right (by linarith)

theorem hasCompactSupport_winCut (y : Rd d) (j : ℕ) : HasCompactSupport (winCut y j) :=
  HasCompactSupport.intro (isCompact_closedBall y ((2 : ℝ)⁻¹ ^ j)) fun x hx => by
    refine winCut_eq_zero ?_
    rw [mem_closedBall, dist_eq_norm, not_le] at hx
    exact hx.le

theorem winCut_comm (y : Rd d) (j : ℕ) (x : Rd d) : winCut y j x = winCut x j y := by
  simp only [winCut, norm_sub_rev]

theorem winCut_sub (y : Rd d) (j : ℕ) (x z : Rd d) : winCut y j (x - z) = winCut (y + z) j x := by
  simp only [winCut, sub_sub, add_comm z y]

/-- `c_j = ∫ winCut 0 j`. -/
def winMass (d : ℕ) (j : ℕ) : ℝ≥0∞ := ∫⁻ u, ENNReal.ofReal (winCut (0 : Rd d) j u)

theorem lintegral_winCut (j : ℕ) (x : Rd d) :
    ∫⁻ y, ENNReal.ofReal (winCut y j x) = winMass d j := by
  simp_rw [winCut_comm _ j x]
  have e : ∀ y : Rd d, winCut x j y = winCut 0 j (y - x) := fun y => by
    rw [winCut_sub, zero_add]
  simp_rw [e]
  exact lintegral_sub_right_eq_self (fun u => ENNReal.ofReal (winCut (0 : Rd d) j u)) x

/-- `C = Σ_j c_j`. -/
def winConst (d : ℕ) : ℝ≥0∞ := ∑' j, winMass d j

theorem winMass_le (j : ℕ) : winMass d j ≤ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ j) * volume (closedBall (0 : Rd d) 1) := by
  rw [winMass, ← lintegral_indicator_const measurableSet_closedBall]
  refine lintegral_mono fun u => ?_
  by_cases hu : u ∈ closedBall (0 : Rd d) 1
  · rw [indicator_of_mem hu]
    exact ENNReal.ofReal_le_ofReal (winCut_le_pow 0 j u)
  · rw [indicator_of_notMem hu, winCut_eq_zero, ENNReal.ofReal_zero]
    rw [mem_closedBall, dist_eq_norm, not_le] at hu
    exact (pow_le_one₀ (by norm_num) (by norm_num)).trans hu.le

theorem winConst_lt_top : winConst d < ⊤ := by
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum winMass_le) ?_
  rw [ENNReal.tsum_mul_right]
  refine ENNReal.mul_lt_top ?_ measure_closedBall_lt_top
  have e : ∀ j : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ j) = (2⁻¹ : ℝ≥0∞) ^ j := fun j => by
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  simp_rw [e, ENNReal.tsum_geometric]
  norm_num

theorem winConst_pos (hd : 1 ≤ d) : 0 < winConst d := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  refine lt_of_lt_of_le ?_ (ENNReal.le_tsum 0)
  rw [winMass]
  have h1 : (ball (0 : Rd d) (1 / 2)).indicator (fun _ => ENNReal.ofReal (1 / 2)) ≤
      fun u => ENNReal.ofReal (winCut (0 : Rd d) 0 u) := by
    intro u
    by_cases hu : u ∈ ball (0 : Rd d) (1 / 2)
    · rw [indicator_of_mem hu]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mem_ball, dist_eq_norm] at hu
      simp only [winCut, pow_zero]
      exact le_max_of_le_left (by linarith)
    · rw [indicator_of_notMem hu]
      exact bot_le
  refine lt_of_lt_of_le ?_ (lintegral_mono h1)
  rw [lintegral_indicator_const measurableSet_ball]
  exact ENNReal.mul_pos (by norm_num) (measure_ball_pos _ _ (by norm_num)).ne'

/-! ### The construction -/

/-- `winCut y j · μ_k`. -/
def locSeq (μs : ℕ → Measure (Rd d)) (y : Rd d) (j : ℕ) (k : ℕ) : Measure (Rd d) :=
  (μs k).withDensity fun x => ENNReal.ofReal (winCut y j x)

/-- The vague limit of the localized sequence (`0` if none). -/
def locLim (μs : ℕ → Measure (Rd d)) (y : Rd d) (j : ℕ) : Measure (Rd d) := vagueLim (locSeq μs y j)

/-- The centres of the convergent windows of radius `2^{-j}`. -/
def winGood (μs : ℕ → Measure (Rd d)) (j : ℕ) : Set (Rd d) := {y | ∃ ν, IsVagueLimitSeq (locSeq μs y j) ν}

/-- `Σ_j ∫ locLim μs y j dy`. -/
def winAvg (μs : ℕ → Measure (Rd d)) : Measure (Rd d) :=
  Measure.sum fun j => (volume : Measure (Rd d)).bind fun y => locLim μs y j

/-- `Σ_j ∫_{winGood} winCut y j x dy`. -/
def winWeight (μs : ℕ → Measure (Rd d)) (x : Rd d) : ℝ≥0∞ :=
  ∑' j, ∫⁻ y, (winGood μs j).indicator (fun y => ENNReal.ofReal (winCut y j x)) y

/-- The glued local limit `winAvg / winWeight`. -/
def locGlue (μs : ℕ → Measure (Rd d)) : Measure (Rd d) := (winAvg μs).withDensity fun x => (winWeight μs x)⁻¹

/-- The atom-free part of a measure. -/
def atomFree (ν : Measure (Rd d)) : Measure (Rd d) := ν.restrict {x | ν {x} = 0}

open Classical in
/-- `ν` if it is finite on the balls `B(0, m)`, `0` otherwise. -/
def locFinPart (ν : Measure (Rd d)) : Measure (Rd d) := if ∀ m : ℕ, ν (ball 0 m) < ⊤ then ν else 0

/-- **The covariant local limit**: the atom-free part of the glued local limit, made locally finite. -/
def covLim (μs : ℕ → Measure (Rd d)) : Measure (Rd d) := locFinPart (atomFree (locGlue μs))

theorem isLocallyFiniteMeasure_locFinPart (ν : Measure (Rd d)) : IsLocallyFiniteMeasure (locFinPart ν) := by
  unfold locFinPart
  split_ifs with h
  · refine ⟨fun x => ?_⟩
    obtain ⟨m, hm⟩ := exists_nat_gt (‖x‖ + 1)
    exact ⟨ball 0 m, isOpen_ball.mem_nhds (by rw [mem_ball, dist_zero_right]; linarith), h m⟩
  · infer_instance

theorem isLocallyFiniteMeasure_covLim (μs : ℕ → Measure (Rd d)) : IsLocallyFiniteMeasure (covLim μs) :=
  isLocallyFiniteMeasure_locFinPart _

theorem integral_withDensity_ofReal_cont {ν : Measure (Rd d)} {χ : Rd d → ℝ} (hχ : Continuous χ)
    (hχ0 : ∀ x, 0 ≤ χ x) (ψ : Rd d → ℝ) :
    ∫ x, ψ x ∂(ν.withDensity fun x => ENNReal.ofReal (χ x)) = ∫ x, χ x * ψ x ∂ν := by
  rw [integral_withDensity_eq_integral_toReal_smul hχ.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hχ0 _), smul_eq_mul]

/-- **Identification** (blueprint L6, Lemma L6.5 (c) ⇒ (b) with `φ = 0`): if `μ_k → μ` vaguely on `ℝ^d` and `μ` has no atoms,
then `covLim μs = μ`. -/
theorem covLim_of_isVagueLimitSeq (hd : 1 ≤ d) {μs : ℕ → Measure (Rd d)} {μ : Measure (Rd d)}
    (hμ : IsVagueLimitSeq μs μ) (hatom : ∀ x, μ {x} = 0) : covLim μs = μ := by
  have := hμ.1
  have hloc : ∀ y j, IsVagueLimitSeq (locSeq μs y j) (μ.withDensity fun x => ENNReal.ofReal (winCut y j x)) := by
    intro y j
    refine ⟨IsLocallyFiniteMeasure.withDensity_ofReal (continuous_winCut y j), fun ψ hψ hψc => ?_⟩
    have h := hμ.2 (fun x => winCut y j x * ψ x) ((continuous_winCut y j).mul hψ) hψc.mul_left
    rw [integral_withDensity_ofReal_cont (continuous_winCut y j) (winCut_nonneg y j)]
    refine h.congr fun k => ?_
    rw [locSeq, integral_withDensity_ofReal_cont (continuous_winCut y j) (winCut_nonneg y j)]
  have hgood : ∀ j, winGood μs j = univ := fun j => eq_univ_of_forall fun y => ⟨_, hloc y j⟩
  have hlim : ∀ y j, locLim μs y j = μ.withDensity fun x => ENNReal.ofReal (winCut y j x) := fun y j =>
    vagueLim_eq (hloc y j)
  have hweight : ∀ x, winWeight μs x = winConst d := by
    intro x
    simp only [winWeight, hgood, indicator_univ, lintegral_winCut, winConst]
  have hmeas : ∀ j, Measurable fun y => locLim μs y j := by
    intro j
    simp_rw [hlim]
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    simp_rw [withDensity_apply _ hA]
    exact Measurable.lintegral_prod_right' (f := fun p : Rd d × Rd d => ENNReal.ofReal (winCut p.1 j p.2))
      (continuous_winCut_uncurry j).measurable.ennreal_ofReal
  have hwin : winAvg μs = winConst d • μ := by
    ext A hA
    rw [winAvg, Measure.sum_apply _ hA, Measure.smul_apply, smul_eq_mul, winConst, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun j => ?_
    rw [Measure.bind_apply hA (hmeas j).aemeasurable]
    simp_rw [hlim, withDensity_apply _ hA]
    rw [lintegral_lintegral_swap ((continuous_winCut_uncurry j).measurable.ennreal_ofReal.aemeasurable)]
    simp_rw [lintegral_winCut]
    rw [setLIntegral_const, mul_comm]
  have hglue : locGlue μs = μ := by
    rw [locGlue, hwin]
    simp_rw [hweight]
    rw [withDensity_const, smul_smul, ENNReal.inv_mul_cancel (winConst_pos hd).ne' winConst_lt_top.ne, one_smul]
  have hat : atomFree μ = μ := by
    rw [atomFree]
    have : {x | μ {x} = 0} = univ := eq_univ_of_forall hatom
    rw [this, Measure.restrict_univ]
  rw [covLim, hglue, hat, locFinPart, if_pos fun m => measure_ball_lt_top]

end LBMHigherDim
