import ChargeContinuity.CanHiChaosPos
import ChargeContinuity.SkelA

/-!
# `A2xMain`, statement 3: locality of the chaos

`main_loc : Skel.StCHloc d K`: the chaos of `-X_k` in a Borel set `A ⊆ U`, `U` open, is almost surely a function of the noise of the scales `< 2^{-k}` within `c2^{-k}` of `U`. Every real `β`, every dimension.

Route: for `χ ≥ 0` continuous with compact support and `χ = 0` off `U`, the measures `χ e^{-βH_{k,k+n} - …} dx` use `H_{k,k+n}` on `U` only, and converge vaguely to `χ μ` (`measurable_cutChaos`, `ae_cutChaos`).
Take `χ_j = 1` on compact sets `C_j ↑ U` and put the pieces of `A` in `C_j \ C_{j-1}` together.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory TopologicalSpace Set Filter Topology
open PositiveQMetric NonposCharge NonposCharge.Proofs StrongConfluence
open scoped ENNReal NNReal

namespace ChargeContinuity.A2x

section Gen
variable {d : ℕ} {Ω : Type*} (m : MeasurableSpace Ω)

/-- the vague limit of continuous densities `v_n(x,ω) ≥ 0` which are measurable for `m` at every `x` is measurable for `m` -/
theorem gen_vagueLim {v : ℕ → Space d → Ω → ℝ} (hc : ∀ n ω, Continuous fun x => v n x ω) (hm : ∀ n x, Measurable (v n x)) (h0 : ∀ n x ω, 0 ≤ v n x ω) :
    Measurable fun ω => LBMHigherDim.vagueLim fun n => (volume : Measure (Space d)).withDensity fun x => ENNReal.ofReal (v n x ω) := by
  refine LBMHigherDim.measurable_vagueLim (μs := fun n ω => (volume : Measure (Space d)).withDensity fun x => ENNReal.ofReal (v n x ω))
    (fun n ω => IsLocallyFiniteMeasure.withDensity_ofReal (hc n ω)) fun n f hf _ => ?_
  have h : ∀ ω, ∫ y, f y ∂((volume : Measure (Space d)).withDensity fun x => ENNReal.ofReal (v n x ω)) = ∫ y, v n y ω * f y := fun ω => by
    rw [integral_withDensity_eq_integral_toReal_smul (hc n ω).measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (ae_of_all _ fun x => by simp only [ENNReal.toReal_ofReal (h0 n x ω), smul_eq_mul])
  simp only [h]
  have h2 : Measurable fun p : Ω × Space d => v n p.2 p.1 * f p.2 := (CanHi.gen_uncurry m (hc n) (hm n)).mul (hf.measurable.comp measurable_snd)
  exact h2.stronglyMeasurable.integral_prod_right'.measurable

/-- measures put together from pieces -/
theorem gen_sum {ξ : ℕ → Ω → Measure (Space d)} (hξ : ∀ j, Measurable (ξ j)) {A : ℕ → Set (Space d)} (hA : ∀ j, MeasurableSet (A j)) :
    Measurable fun ω => Measure.sum fun j => (ξ j ω).restrict (A j) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have e : ∀ ω, (Measure.sum fun j => (ξ j ω).restrict (A j)) s = ∑' j, ξ j ω (s ∩ A j) := fun ω => by
    rw [Measure.sum_apply _ hs]
    exact tsum_congr fun j => Measure.restrict_apply hs
  simp only [e]
  exact Measurable.tsum fun j => (Measure.measurable_coe (hs.inter (hA j))).comp (hξ j)

end Gen

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- `H_{k,k+n}(x)`, `x ∈ U`, is a function of the noise of the scales `< 2^{-k}` near `U` -/
theorem measurable_H_near (S : Setup K P) {c : ℝ} (hc : IsKernelRadius K c) (k n : ℕ) {U : Set (Space d)} {x : Space d} (hx : x ∈ U) :
    Measurable[Skel.nearSigma S c U (Skel.msh k)] (S.H k (k + n) x) := by
  have hst := CanHi.le_add_nat (k : ℝ) n
  refine measurable_noiseBlockSigma (S.measurable_H hst x) ?_ ((S.band_le hst).ae_eq x)
  filter_upwards [HigherDimLFPP.coeFn_bandVec K.2 (scaleOf ((k : ℝ) + n)).2 ((2 : ℝ) ^ (-(k : ℝ))) x] with p hp hpn
  refine hp.trans ?_
  rw [HigherDimLFPP.bandKernel]
  by_cases ht : p.1 ∈ Ioo ((2 : ℝ) ^ (-((k : ℝ) + n))) ((2 : ℝ) ^ (-(k : ℝ)))
  · have h0 : 0 < p.1 := (scaleOf ((k : ℝ) + n)).2.trans ht.1
    have h1 : (2 : ℝ) ^ (-(k : ℝ)) = Skel.msh k := by rw [Skel.msh, Real.rpow_neg two_pos.le, Real.rpow_natCast, inv_pow]
    refine (indicator_of_mem ht _).trans ?_
    have h2 : c < ‖p.1⁻¹ • (x - p.2)‖ := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg h0.le, inv_mul_eq_div, lt_div_iff₀ h0]
      exact not_le.1 fun h => hpn ⟨⟨h0, h1 ▸ ht.2⟩, x, hx, h⟩
    rw [HigherDimLFPP.scaleKernel, hc.2 _ h2, mul_zero]
  · exact indicator_of_notMem ht _

/-- the chaos with the cutoff `χ` -/
def cutChaos (S : Setup K P) (β : ℝ) (k : ℕ) (χ : Space d → ℝ) (ω : Ω) : Measure (Space d) :=
  LBMHigherDim.vagueLim fun n => (volume : Measure (Space d)).withDensity fun x => ENNReal.ofReal (χ x * CanHi.densR S β k n x ω)

theorem measurable_cutChaos (S : Setup K P) (β : ℝ) {c : ℝ} (hc : IsKernelRadius K c) (k : ℕ) {U : Set (Space d)} {χ : Space d → ℝ} (hχ : Continuous χ) (h0 : ∀ x, 0 ≤ χ x) (hU : ∀ x, x ∉ U → χ x = 0) :
    Measurable[Skel.nearSigma S c U (Skel.msh k)] (cutChaos S β k χ) := by
  refine gen_vagueLim (Skel.nearSigma S c U (Skel.msh k)) (v := fun n x ω => χ x * CanHi.densR S β k n x ω) (fun n ω => hχ.mul (CanHi.continuous_densR' S β k n ω)) (fun n x => ?_)
    fun n x ω => mul_nonneg (h0 x) (CanHi.densR_pos S β k n x ω).le
  by_cases hx : x ∈ U
  · exact (((measurable_H_near S hc k n hx).const_mul (-β)).sub_const _).exp.const_mul (χ x)
  · simp only [hU x hx, zero_mul]; exact measurable_const

theorem ae_cutChaos (S : Setup K P) (β : ℝ) (k : ℕ) {χ : Space d → ℝ} (hχ : Continuous χ) (h0 : ∀ x, 0 ≤ χ x) :
    ∀ᵐ ω ∂P, cutChaos S β k χ ω = (Skel.chaosK S β k ω).withDensity fun x => ENNReal.ofReal (χ x) := by
  filter_upwards [CanHi.ae_isVagueLimitSeq_apxK S β k] with ω h
  have : IsLocallyFiniteMeasure (Skel.chaosK S β k ω) := h.1
  refine LBMHigherDim.vagueLim_eq ⟨IsLocallyFiniteMeasure.withDensity_ofReal hχ, fun f hf hfc => ?_⟩
  have h1 := h.2 (fun x => χ x * f x) (hχ.mul hf) hfc.mul_left
  have e1 : ∫ x, f x ∂((Skel.chaosK S β k ω).withDensity fun x => ENNReal.ofReal (χ x)) = ∫ x, χ x * f x ∂(CanHi.chaosK S β k ω) := by
    rw [integral_withDensity_eq_integral_toReal_smul hχ.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (ae_of_all _ fun x => by simp only [ENNReal.toReal_ofReal (h0 x), smul_eq_mul])
  rw [e1]
  refine h1.congr fun n => ?_
  have hd := CanHi.continuous_densR' S β k n ω
  have hd' : Continuous fun x => χ x * CanHi.densR S β k n x ω := hχ.mul hd
  change ∫ x, χ x * f x ∂(CanHi.apxK S β k n ω) = ∫ x, f x ∂((volume : Measure (Space d)).withDensity fun x => ENNReal.ofReal (χ x * CanHi.densR S β k n x ω))
  rw [CanHi.apxK, integral_withDensity_eq_integral_toReal_smul hd.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul hd'.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [ENNReal.toReal_ofReal (CanHi.densR_pos S β k n x ω).le, ENNReal.toReal_ofReal (mul_nonneg (h0 x) (CanHi.densR_pos S β k n x ω).le), smul_eq_mul]
  ring

omit [NeZero d] in
/-- an open set is an increasing union of compact sets -/
theorem exists_compact_exhaustion {U : Set (Space d)} (hU : IsOpen U) : ∃ C : ℕ → Set (Space d), (∀ j, IsCompact (C j)) ∧ (∀ j, C j ⊆ U) ∧ ⋃ j, C j = U := by
  obtain ⟨F, h1, h2, h3, h4⟩ := hU.exists_iUnion_isClosed
  refine ⟨fun j => F j ∩ Metric.closedBall 0 j, fun j => (isCompact_closedBall _ _).inter_left (h1 j), fun j => inter_subset_left.trans (h2 j), ?_⟩
  refine (iUnion_subset fun j => inter_subset_left.trans (h2 j)).antisymm fun x hx => ?_
  rw [← h3] at hx
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
  refine mem_iUnion.2 ⟨max i n, h4 (le_max_left i n) hi, ?_⟩
  rw [mem_closedBall_zero_iff]
  exact hn.trans (Nat.cast_le.2 (le_max_right i n))

theorem main_loc (K : NoiseKernel d) : Skel.StCHloc d K := by
  intro Ω _ P S β c hc k A U hA hAU
  obtain ⟨C, hC, hCU, hUn⟩ := exists_compact_exhaustion U.isOpen
  have hχ : ∀ j, ∃ χ : Space d → ℝ, Continuous χ ∧ (∀ x, 0 ≤ χ x) ∧ (∀ x, x ∉ (U : Set (Space d)) → χ x = 0) ∧ ∀ x ∈ C j, χ x = 1 := fun j => by
    obtain ⟨f, hf1, hf0, -, hf⟩ := exists_continuous_one_zero_of_isCompact (hC j) U.isOpen.isClosed_compl (disjoint_compl_right_iff_subset.2 (hCU j))
    exact ⟨f, f.continuous, fun x => (hf x).1, fun x hx => hf0 hx, fun x hx => hf1 hx⟩
  choose χ h1 h2 h3 h4 using hχ
  let B : ℕ → Set (Space d) := fun j => A ∩ disjointed C j
  have hB : ∀ j, MeasurableSet (B j) := fun j => hA.inter (MeasurableSet.disjointed (fun i => (hC i).measurableSet) j)
  have hBC : ∀ j, B j ⊆ C j := fun j => inter_subset_right.trans (disjointed_subset C j)
  have hBA : ⋃ j, B j = A := by rw [← inter_iUnion, iUnion_disjointed, hUn, inter_eq_left.2 hAU]
  have hBd : Pairwise (Function.onFun Disjoint B) := fun i j hij => (disjoint_disjointed C hij).mono inter_subset_right inter_subset_right
  refine ⟨fun ω => Measure.sum fun j => (cutChaos S β k (χ j) ω).restrict (B j), gen_sum (Skel.nearSigma S c U (Skel.msh k)) (fun j => measurable_cutChaos S β hc k (h1 j) (h2 j) (h3 j)) hB, ?_⟩
  filter_upwards [ae_all_iff.2 fun j => ae_cutChaos S β k (h1 j) (h2 j)] with ω h
  rw [← hBA, Measure.restrict_iUnion hBd hB]
  congr 1; funext j
  rw [h j, restrict_withDensity (hB j)]
  conv_lhs => rw [← withDensity_one (μ := (Skel.chaosK S β k ω).restrict (B j))]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem (hB j)] with x hx
  rw [h4 j x (hBC j hx), ENNReal.ofReal_one, Pi.one_apply]

end ChargeContinuity.A2x
