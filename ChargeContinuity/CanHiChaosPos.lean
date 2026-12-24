import ChargeContinuity.CanHiChaosMean

/-!
# The chaos charges every open set; change of the starting depth (paper, page 7)

* `ae_chaosK_eq_withDensity`: `μ^{(k)} = exp(-β H_{k,k+m} - β² m (log 2)/2) · μ^{(k+m)}` almost surely; every real `β`.
* `measure_null_zero_or_one`: `{μ(U) = 0}` is a tail event in the scales, so its probability is `0` or `1`.
* `ae_chaosK_pos`: for `β² < 2d`, almost surely every nonempty open set has positive mass.
* `ae_ae_thick_chaosK`: (2.3) for the points of `μ^{(k)}`.
* `ae_chaos_facts`: the summary for the chaos of the statement file, `0 ≤ β < √(2d)`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open PositiveQMetric NonposCharge NonposCharge.Proofs
open scoped ENNReal NNReal

namespace ChargeContinuity.CanHi

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-! ### The starting depth -/

theorem ae_densR_add (S : Setup K P) (β k : ℝ) (m : ℕ) : ∀ᵐ ω ∂P, ∀ (n : ℕ) (x : Space d), densR S β k (n + m) x ω = densR S β (k + m) n x ω * densR S β k m x ω := by
  rw [ae_all_iff]; intro n
  filter_upwards [ae_band_add S (le_add_nat k m) (le_add_nat (k + m) n)] with ω h x
  have e : k + ((n + m : ℕ) : ℝ) = k + m + n := by push_cast; ring
  rw [densR, densR, densR, ← Real.exp_add, e, h x]
  congr 1; push_cast; ring

/-- **Change of the starting depth.** -/
theorem ae_chaosK_eq_withDensity (S : Setup K P) (β k : ℝ) (m : ℕ) : ∀ᵐ ω ∂P, chaosK S β k ω = (chaosK S β (k + m) ω).withDensity fun x => ENNReal.ofReal (densR S β k m x ω) := by
  filter_upwards [ae_isVagueLimitSeq_apxK S β k, ae_isVagueLimitSeq_apxK S β (k + m), ae_densR_add S β k m] with ω h1 h2 h3
  have h4 : LBMHigherDim.IsVagueLimitSeq (fun n => apxK S β k (n + m) ω) (chaosK S β k ω) := ⟨h1.1, fun f hf hfc => (h1.2 f hf hfc).comp (tendsto_add_atTop_nat m)⟩
  refine h4.unique ?_
  convert h2.withDensity_ofReal (continuous_densR' S β k m ω) (fun x => (densR_pos S β k m x ω).le) using 2 with n
  rw [apxK, apxK, ← withDensity_mul _ (continuous_densR' S β (k + m) n ω).measurable.ennreal_ofReal (continuous_densR' S β k m ω).measurable.ennreal_ofReal]
  congr 1; funext x
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (densR_pos S β (k + m) n x ω).le, h3 n x]

theorem ae_null_iff (S : Setup K P) (β k : ℝ) (m : ℕ) : ∀ᵐ ω ∂P, ∀ A : Set (Space d), chaosK S β k ω A = 0 ↔ chaosK S β (k + m) ω A = 0 := by
  filter_upwards [ae_chaosK_eq_withDensity S β k m] with ω h A
  constructor
  · intro h0
    rw [h] at h0
    exact withDensity_absolutelyContinuous' (continuous_densR' S β k m ω).measurable.ennreal_ofReal.aemeasurable (ae_of_all _ fun x => (ENNReal.ofReal_pos.2 (densR_pos S β k m x ω)).ne') h0
  · intro h0
    rw [h]
    exact withDensity_absolutelyContinuous _ _ h0

/-! ### The tail event -/

/-- the completed `σ`-algebra of the noise of all scales below `2^{-s}` -/
@[instance_reducible] def Nt (S : Setup K P) (s : ℝ) : MeasurableSpace Ω := noiseBlockSigma P S.W (Ioc 0 ((2 : ℝ) ^ (-s)) ×ˢ (univ : Set (Space d)))

theorem Nz_le_Nt (S : Setup K P) (s t : ℝ) : Nz S s t ≤ Nt S s := noiseBlockSigma_mono (prod_mono_left (Ioc_subset_Ioc_left (scale_pos _).le))

theorem indep_Nz_Nt (S : Setup K P) (r s : ℝ) : Indep (Nz S r s) (Nt S s) P :=
  two_blocks S.whiteNoise (disjoint_left.2 fun _ h1 h2 => (h1.1.1.trans_le h2.1.2).false)

theorem measurable_chaosK_Nt (S : Setup K P) (β s : ℝ) : Measurable[Nt S s] (chaosK S β s) :=
  gen_vagueLim (Nt S s) (u := fun n x ω => S.H s (s + n) x ω) (fun n => S.continuous_H (le_add_nat s n)) (fun n x => (measurable_H_Nz S (le_add_nat s n) x).mono (Nz_le_Nt S _ _) le_rfl) β
    fun n => β ^ 2 / 2 * (n * Real.log 2)

theorem measurable_chaosK_iSup (S : Setup K P) (β k : ℝ) : Measurable[⨆ n : ℕ, Nz S k (k + n)] (chaosK S β k) :=
  gen_vagueLim (⨆ n : ℕ, Nz S k (k + n)) (u := fun n x ω => S.H k (k + n) x ω) (fun n => S.continuous_H (le_add_nat k n))
    (fun n x => (measurable_H_Nz S (le_add_nat k n) x).mono (le_iSup (fun n : ℕ => Nz S k (k + n)) n) le_rfl) β fun n => β ^ 2 / 2 * (n * Real.log 2)

/-- **The 0-1 law** for `{μ^{(k)}(U) = 0}`. -/
theorem measure_null_zero_or_one (S : Setup K P) (β k : ℝ) {U : Set (Space d)} (hU : MeasurableSet U) : P {ω | chaosK S β k ω U = 0} = 0 ∨ P {ω | chaosK S β k ω U = 0} = 1 := by
  have := S.isProbabilityMeasure
  set A := {ω | chaosK S β k ω U = 0} with hA
  have hAm : MeasurableSet A := (Measure.measurable_coe hU).comp (measurable_chaosK S β k) (measurableSet_singleton 0)
  have hAs : MeasurableSet[⨆ n : ℕ, Nz S k (k + n)] A := (Measure.measurable_coe hU).comp (measurable_chaosK_iSup S β k) (measurableSet_singleton 0)
  have hAn : ∀ n : ℕ, MeasurableSet[Nt S (k + n)] A := fun n => by
    have h1 : MeasurableSet[Nt S (k + n)] {ω | chaosK S β (k + n) ω U = 0} := (Measure.measurable_coe hU).comp (measurable_chaosK_Nt S β (k + n)) (measurableSet_singleton 0)
    obtain ⟨-, B, hB, h2⟩ := h1
    refine ⟨hAm, B, hB, EventuallyEqSet.trans ?_ h2⟩
    filter_upwards [ae_null_iff S β k n] with ω h
    exact propext (h U)
  have hind : Indep (⨆ n : ℕ, Nz S k (k + n)) (MeasurableSpace.generateFrom {A}) P := by
    refine indep_iSup_of_monotone (fun n => indep_of_indep_of_le_right (indep_Nz_Nt S k (k + n)) ?_) (fun n => Nz_le S _ _) ?_ (fun _ _ h => (filK S k).mono h)
    · exact MeasurableSpace.generateFrom_le fun B hB => by rw [mem_singleton_iff.1 hB]; exact hAn n
    · exact MeasurableSpace.generateFrom_le fun B hB => by rw [mem_singleton_iff.1 hB]; exact hAm
  refine measure_eq_zero_or_one_of_indepSet_self ((indepSet_iff_measure_inter_eq_mul hAm hAm P).2 ?_)
  exact (Indep_iff _ _ P).1 hind A A hAs (MeasurableSpace.measurableSet_generateFrom rfl)

/-! ### Positive mass -/

theorem ae_chaosK_pos_one (S : Setup K P) {β k : ℝ} (hk : 0 ≤ k) (hβ : β ^ 2 < 2 * d) {U : Set (Space d)} (hU : IsOpen U) (hne : U.Nonempty) : ∀ᵐ ω ∂P, 0 < chaosK S β k ω U := by
  have := S.isProbabilityMeasure
  have hAm : MeasurableSet {ω | chaosK S β k ω U = 0} := (Measure.measurable_coe hU.measurableSet).comp (measurable_chaosK S β k) (measurableSet_singleton 0)
  rcases measure_null_zero_or_one S β k hU.measurableSet with h | h
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with ω hω using pos_iff_ne_zero.2 hω
  · have h1 : ∀ᵐ ω ∂P, chaosK S β k ω U = 0 := (mem_ae_iff_prob_eq_one hAm).2 h
    have h2 := lintegral_chaosK S hk hβ hU.measurableSet
    rw [lintegral_congr_ae h1, lintegral_zero] at h2
    exact ((hU.measure_pos volume hne).ne h2).elim

/-- **Almost surely the chaos charges every nonempty open set.** -/
theorem ae_chaosK_pos (S : Setup K P) {β k : ℝ} (hk : 0 ≤ k) (hβ : β ^ 2 < 2 * d) : ∀ᵐ ω ∂P, ∀ U : Set (Space d), IsOpen U → U.Nonempty → 0 < chaosK S β k ω U := by
  have hb := TopologicalSpace.isBasis_countableBasis (Space d)
  have h : ∀ᵐ ω ∂P, ∀ V ∈ TopologicalSpace.countableBasis (Space d), 0 < chaosK S β k ω V :=
    (ae_ball_iff (TopologicalSpace.countable_countableBasis _)).2 fun V hV => ae_chaosK_pos_one S hk hβ (hb.isOpen hV) (TopologicalSpace.nonempty_of_mem_countableBasis hV)
  filter_upwards [h] with ω hω U hU ⟨x, hx⟩
  obtain ⟨V, hV, -, hVU⟩ := hb.exists_subset_of_mem_open hx hU
  exact (hω V hV).trans_le (measure_mono hVU)

/-- **(2.3) for the starting depth `m`**: almost every point of `μ^{(m)}` has `H_i(x)/(i log 2) → -β`; every real `β`. -/
theorem ae_ae_thick_chaosK (S : Setup K P) (β : ℝ) (m : ℕ) : ∀ᵐ ω ∂P, ∀ᵐ x ∂(chaosK S β m ω), Tendsto (fun i : ℕ => S.H 0 i x ω / (i * Real.log 2)) atTop (𝓝 (-β)) := by
  filter_upwards [ae_ae_thick S β, ae_null_iff S β 0 m] with ω h1 h2
  rw [← chaosK_zero, ae_iff, h2, zero_add] at h1
  exact ae_iff.2 h1

/-! ### Summary for the chaos of the statement file -/

omit [NeZero d] in
theorem sq_lt_of_lt_sqrt {β : ℝ} (h0 : 0 ≤ β) (h1 : β < √(2 * d)) : β ^ 2 < 2 * d := (Real.lt_sqrt h0).1 h1

/-- **The chaos facts of page 7**, for `0 ≤ β < √(2d)`: almost surely the vague limit exists, every closed ball of positive radius has positive finite mass, and almost every point has `H_i(x)/(i log 2) → -β`. -/
theorem ae_chaos_facts (S : Setup K P) {β : ℝ} (h0 : 0 ≤ β) (h1 : β < √(2 * d)) : ∀ᵐ ω ∂P, LBMHigherDim.IsVagueLimitSeq (fun n => chaosApprox S β n ω) (chaos S β ω) ∧
    (∀ (z : Space d) (r : ℝ), 0 < r → 0 < chaos S β ω (Metric.closedBall z r) ∧ chaos S β ω (Metric.closedBall z r) < ∞) ∧
    ∀ᵐ x ∂(chaos S β ω), Tendsto (fun i : ℕ => S.H 0 i x ω / (i * Real.log 2)) atTop (𝓝 (-β)) := by
  filter_upwards [ae_isVagueLimitSeq_apxK S β 0, ae_chaosK_pos S le_rfl (sq_lt_of_lt_sqrt h0 h1), ae_ae_thick S β] with ω h2 h3 h4
  simp only [apxK_zero, chaosK_zero] at h2 h3
  have := h2.1
  exact ⟨h2, fun z r hr => ⟨(h3 _ Metric.isOpen_ball ⟨z, Metric.mem_ball_self hr⟩).trans_le (measure_mono Metric.ball_subset_closedBall), (isCompact_closedBall z r).measure_lt_top⟩, h4⟩

/-- **`E μ(A) = |A|`** for the chaos of the statement file. -/
theorem lintegral_chaos (S : Setup K P) {β : ℝ} (h0 : 0 ≤ β) (h1 : β < √(2 * d)) {A : Set (Space d)} (hA : MeasurableSet A) : ∫⁻ ω, chaos S β ω A ∂P = volume A := by
  simp only [← chaosK_zero]; exact lintegral_chaosK S le_rfl (sq_lt_of_lt_sqrt h0 h1) hA

end ChargeContinuity.CanHi
