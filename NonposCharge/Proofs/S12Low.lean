import NonposCharge.Defs.S12b
import HigherDimLQGMetric.Sphere.Avg
import HigherDimLQGMetric.Sphere.Var
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Lemma 12.7 (`lem:lowvalues`): low values at large scales

The proof does not use a zero-one law. The variables `X_i = h_{2^i}(0)` are centered and jointly Gaussian with `Var X_i = i log 2 + O(1)`, and `Cov(X_i, X_j)` is bounded in `i` for fixed `j`.
Along a sparse sequence `i_k` one subtracts from `X_{i_{k+1}}` its projection to the span of `X_0, …, X_{i_k}`. The remainders are independent, so by the second Borel-Cantelli lemma infinitely many of
them are at most `-2 i^{1/4}`; the projections are at most `i^{1/4}` for all large `k` by Chebyshev and the first Borel-Cantelli lemma.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal RealInnerProductSpace

namespace NonposCharge.Proofs

/-! ### Projections in a Hilbert space -/

theorem exists_bounded_proj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (φ : ℕ → H)
    (hb : ∀ j, ∃ C : ℝ, ∀ i, |⟪φ i, φ j⟫| ≤ C) (n : ℕ) :
    ∃ C : ℝ, ∀ i, ∃ w : ℕ →₀ ℝ, w ∈ Finsupp.supported ℝ ℝ (Iic n) ∧
      (∀ a ∈ Finsupp.supported ℝ ℝ (Iic n), ⟪φ i - Finsupp.linearCombination ℝ φ w, Finsupp.linearCombination ℝ φ a⟫ = 0) ∧
      ‖Finsupp.linearCombination ℝ φ w‖ ^ 2 ≤ C := by
  set V : Submodule ℝ H := Submodule.span ℝ (φ '' Iic n) with hV
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ ((finite_Iic n).image φ)
  have hspan : ∀ v ∈ V, ∃ C : ℝ, ∀ i, |⟪φ i, v⟫| ≤ C := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx => obtain ⟨j, -, rfl⟩ := hx; exact hb j
    | zero => exact ⟨0, fun i => by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨A, hA⟩ := hx
      obtain ⟨B, hB⟩ := hy
      exact ⟨A + B, fun i => by rw [inner_add_right]; exact (abs_add_le _ _).trans (add_le_add (hA i) (hB i))⟩
    | smul c x _ hx =>
      obtain ⟨A, hA⟩ := hx
      exact ⟨|c| * A, fun i => by
        rw [inner_smul_right, abs_mul]; exact mul_le_mul_of_nonneg_left (hA i) (abs_nonneg c)⟩
  let b := stdOrthonormalBasis ℝ V
  choose C hC using fun j => hspan (b j : H) (b j).2
  refine ⟨∑ j, C j ^ 2, fun i => ?_⟩
  obtain ⟨w, hw, hwv⟩ := (Finsupp.mem_span_image_iff_linearCombination ℝ).1 (V.orthogonalProjectionOnto (φ i)).2
  refine ⟨w, hw, fun a ha => ?_, ?_⟩
  · rw [hwv]
    exact V.starProjection_inner_eq_zero (φ i) _ ((Finsupp.mem_span_image_iff_linearCombination ℝ).2 ⟨a, ha, rfl⟩)
  · rw [hwv, Submodule.norm_coe, ← b.sum_sq_norm_inner_right]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 : ⟪b j, V.orthogonalProjectionOnto (φ i)⟫ = ⟪(b j : H), φ i⟫ := by
      rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    rw [h1, real_inner_comm, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC j i) 2

/-! ### Linear combinations of a centered Gaussian sequence -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}

/-- `∑ a_m X_m` -/
abbrev comb (X : ℕ → Ω → ℝ) (a : ℕ →₀ ℝ) : Ω → ℝ := Finsupp.linearCombination ℝ X a

theorem comb_toLp (hX : ∀ i, MemLp (X i) 2 P) (a : ℕ →₀ ℝ) :
    ∃ h : MemLp (comb X a) 2 P, h.toLp = Finsupp.linearCombination ℝ (fun i => (hX i).toLp) a := by
  induction a using Finsupp.induction_linear with
  | zero => exact ⟨by simp [comb], by simp [comb]⟩
  | add a b ha hb =>
    obtain ⟨h1, h1'⟩ := ha
    obtain ⟨h2, h2'⟩ := hb
    have h : comb X (a + b) = comb X a + comb X b := map_add _ _ _
    refine ⟨h ▸ h1.add h2, ?_⟩
    rw [map_add, ← h1', ← h2', ← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (by rw [h])
  | single i c =>
    have h : comb X (Finsupp.single i c) = c • X i := Finsupp.linearCombination_single _ _ _
    refine ⟨h ▸ (hX i).const_smul c, ?_⟩
    rw [Finsupp.linearCombination_single, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (by rw [h])

theorem integral_comb [IsFiniteMeasure P] (hX : ∀ i, MemLp (X i) 2 P) (h0 : ∀ i, ∫ ω, X i ω ∂P = 0) (a : ℕ →₀ ℝ) :
    ∫ ω, comb X a ω ∂P = 0 := by
  induction a using Finsupp.induction_linear with
  | zero => simp [comb]
  | add a b ha hb =>
    have h : comb X (a + b) = comb X a + comb X b := map_add _ _ _
    rw [h, integral_add' ((comb_toLp hX a).1.integrable one_le_two) ((comb_toLp hX b).1.integrable one_le_two), ha, hb, add_zero]
  | single i c =>
    have h : comb X (Finsupp.single i c) = c • X i := Finsupp.linearCombination_single _ _ _
    rw [h]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [integral_const_mul, h0, mul_zero]

theorem cov_comb [IsProbabilityMeasure P] (hX : ∀ i, MemLp (X i) 2 P) (h0 : ∀ i, ∫ ω, X i ω ∂P = 0) (a b : ℕ →₀ ℝ) :
    cov[comb X a, comb X b; P] = ⟪Finsupp.linearCombination ℝ (fun i => (hX i).toLp) a,
      Finsupp.linearCombination ℝ (fun i => (hX i).toLp) b⟫ := by
  obtain ⟨h1, h1'⟩ := comb_toLp hX a
  obtain ⟨h2, h2'⟩ := comb_toLp hX b
  rw [covariance_eq_sub h1 h2, integral_comb hX h0, zero_mul, sub_zero, ← h1', ← h2', L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h1.coeFn_toLp, h2.coeFn_toLp] with ω e1 e2
  rw [e1, e2, Pi.mul_apply]
  exact mul_comm _ _

theorem comb_gaussian (hG : IsGaussianProcess X P) : IsGaussianProcess (comb X) P := by
  refine hG.of_isGaussianProcess fun a => ⟨a.support, ∑ m : a.support, a m • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : a.support => ℝ) m, fun ω => ?_⟩
  simp only [comb, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, _root_.sum_apply,
    _root_.smul_apply, ContinuousLinearMap.proj_apply, Finset.restrict]
  exact (Finset.sum_coe_sort a.support fun m => a m • X m ω).symm

/-- A centered Gaussian variable with standard deviation at least `s` is at most `-s` with a probability bounded below. -/
theorem gaussian_low {Y : Ω → ℝ} (hY : HasGaussianLaw Y P) (h0 : ∫ ω, Y ω ∂P = 0) {s : ℝ} (hs : 0 ≤ s) (hv : s ^ 2 ≤ Var[Y; P]) :
    gaussianReal 0 1 (Iic (-1)) ≤ P {ω | Y ω ≤ -s} := by
  have h1 : P {ω | Y ω ≤ -s} = P.map Y (Iic (-s)) := (Measure.map_apply_of_aemeasurable hY.aemeasurable measurableSet_Iic).symm
  have h2 : gaussianReal 0 (Var[Y; P]).toNNReal = (gaussianReal 0 1).map (√(Var[Y; P]) * ·) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    simp [Real.sq_sqrt, variance_nonneg]
  rw [h1, hY.map_eq_gaussianReal, h0, h2, Measure.map_apply (by fun_prop) measurableSet_Iic]
  refine measure_mono fun x (hx : x ≤ -1) => ?_
  have h3 : s ≤ √(Var[Y; P]) := Real.le_sqrt_of_sq_le hv
  change √(Var[Y; P]) * x ≤ -s
  nlinarith

/-! ### The abstract statement -/

/-- One step of the construction. -/
theorem exists_step [IsProbabilityMeasure P] (hX : ∀ i, MemLp (X i) 2 P) (h0 : ∀ i, ∫ ω, X i ω ∂P = 0) {c C₀ : ℝ} (hc : 0 < c)
    (hvar : ∀ i : ℕ, c * i - C₀ ≤ Var[X i; P]) (hcov : ∀ j, ∃ C : ℝ, ∀ i, |cov[X i, X j; P]| ≤ C) (n : ℕ) :
    ∃ i > n, ∃ w ∈ Finsupp.supported ℝ ℝ (Iic n),
      (∀ a ∈ Finsupp.supported ℝ ℝ (Iic n), cov[comb X (Finsupp.single i 1 - w), comb X a; P] = 0) ∧
      (2 * (i : ℝ) ^ (1 / 4 : ℝ)) ^ 2 ≤ Var[comb X (Finsupp.single i 1 - w); P] ∧
      Var[comb X w; P] / ((i : ℝ) ^ (1 / 4 : ℝ)) ^ 2 ≤ (1 / 2) ^ n := by
  set φ : ℕ → Lp ℝ 2 P := fun i => (hX i).toLp with hφ
  have hs : ∀ i, comb X (Finsupp.single i 1) = X i := fun i => by simp [comb]
  have hs' : ∀ i, Finsupp.linearCombination ℝ φ (Finsupp.single i 1) = φ i := fun i => by simp
  have hvn : ∀ a, Var[comb X a; P] = ‖Finsupp.linearCombination ℝ φ a‖ ^ 2 := fun a => by
    rw [← covariance_self (comb_toLp hX a).1.aemeasurable, cov_comb hX h0, real_inner_self_eq_norm_sq]
  have hin : ∀ i j, ⟪φ i, φ j⟫ = cov[X i, X j; P] := fun i j => by
    rw [← hs i, ← hs j, cov_comb hX h0, hs', hs']
  obtain ⟨C, hC⟩ := exists_bounded_proj φ (fun j => by simpa only [hin] using hcov j) n
  have hlim : Tendsto (fun i : ℕ => (i : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  obtain ⟨i, hi1, hi2, hi3, hi4⟩ := ((eventually_gt_atTop n).and ((hlim.eventually_ge_atTop (C * 2 ^ n)).and
    ((hlim.eventually_ge_atTop ((4 + |C₀| + |C|) / c)).and (hlim.eventually_ge_atTop 1)))).exists
  have hsq : ((i : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = (i : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg i)]; norm_num
  have hsq' : (i : ℝ) = (i : ℝ) ^ (1 / 2 : ℝ) * (i : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add (by exact_mod_cast (Nat.zero_le n).trans_lt hi1)]; norm_num
  obtain ⟨w, hw, hw1, hw2⟩ := hC i
  refine ⟨i, hi1, w, hw, fun a ha => ?_, ?_, ?_⟩
  · rw [cov_comb hX h0, map_sub, hs']; exact hw1 a ha
  · have h1 := hvar i
    rw [← hs i, hvn, hs'] at h1
    have h2 : ‖φ i‖ ^ 2 = ‖φ i - Finsupp.linearCombination ℝ φ w‖ ^ 2 + ‖Finsupp.linearCombination ℝ φ w‖ ^ 2 := by
      have h3 := norm_add_sq_real (φ i - Finsupp.linearCombination ℝ φ w) (Finsupp.linearCombination ℝ φ w)
      rw [hw1 w hw, sub_add_cancel] at h3
      linarith
    rw [hvn, map_sub, hs', mul_pow, hsq]
    rw [div_le_iff₀ hc] at hi3
    set r := (i : ℝ) ^ (1 / 2 : ℝ)
    have h4 := le_abs_self C₀
    have h5 := le_abs_self C
    have h6 : (4 + |C₀| + |C|) * r ≤ c * i := by
      rw [hsq']; nlinarith
    nlinarith [abs_nonneg C₀, abs_nonneg C]
  · rw [hvn, hsq, div_le_iff₀ (by linarith), one_div_pow, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right hw2 (by positivity)).trans hi2

/-- A centered Gaussian sequence with variances at least `c i - C₀`, whose covariances `Cov(X_i, X_j)` are bounded in `i` for fixed `j`, is at most `-i^{1/4}` infinitely often. -/
theorem gaussian_low_values (hG : IsGaussianProcess X P) (h0 : ∀ i, ∫ ω, X i ω ∂P = 0) {c C₀ : ℝ} (hc : 0 < c)
    (hvar : ∀ i : ℕ, c * i - C₀ ≤ Var[X i; P]) (hcov : ∀ j, ∃ C : ℝ, ∀ i, |cov[X i, X j; P]| ≤ C) :
    ∀ᵐ ω ∂P, ∃ᶠ i : ℕ in atTop, X i ω ≤ -(i : ℝ) ^ (1 / 4 : ℝ) := by
  have := hG.isProbabilityMeasure
  have hX : ∀ i, MemLp (X i) 2 P := fun i => (hG.hasGaussianLaw_eval i).memLp_two
  choose g hg w hw horth hbig hsmall using exists_step hX h0 hc hvar hcov
  let q : ℕ → ℕ := fun k => g^[k] 0
  have hq : ∀ k, q (k + 1) = g (q k) := fun k => Function.iterate_succ_apply' g k 0
  have hqm : StrictMono q := strictMono_nat_of_lt_succ fun k => by rw [hq]; exact hg _
  let u : ℕ → ℕ →₀ ℝ := fun k => Finsupp.single (g (q k)) 1 - w (q k)
  let β : ℕ → ℝ := fun k => ((g (q k) : ℕ) : ℝ) ^ (1 / 4 : ℝ)
  have hβ : ∀ k, 0 < β k := fun k => Real.rpow_pos_of_pos (by exact_mod_cast (Nat.zero_le _).trans_lt (hg (q k))) _
  have hCG := comb_gaussian hG
  have hu : ∀ k l, k < l → u k ∈ Finsupp.supported ℝ ℝ (Iic (q l)) := fun k l hkl => by
    have h1 : g (q k) ≤ q l := by rw [← hq]; exact hqm.monotone hkl
    exact Submodule.sub_mem _ (Finsupp.single_mem_supported ℝ _ h1)
      (Finsupp.supported_mono (Iic_subset_Iic.2 ((hg _).le.trans h1)) (hw (q k)))
  have hcov0 : ∀ k l, k ≠ l → cov[comb X (u k), comb X (u l); P] = 0 := fun k l hkl => by
    rcases hkl.lt_or_gt with h | h
    · rw [covariance_comm]; exact horth (q l) _ (hu k l h)
    · exact horth (q k) _ (hu l k h)
  -- measurable versions
  have hm : ∀ k, AEMeasurable (comb X (u k)) P := fun k => (hCG.hasGaussianLaw_eval _).aemeasurable
  let Y : ℕ → Ω → ℝ := fun k => (hm k).mk
  have hYe : ∀ k, comb X (u k) =ᵐ[P] Y k := fun k => (hm k).ae_eq_mk
  have hind : iIndepFun (fun k => comb X (u k)) P := by
    have h1 := (hCG.comp_right fun p : (_ : ℕ) × Unit => u p.1).iIndepFun_of_covariance_eq_zero
      (X := fun k (_ : Unit) => comb X (u k)) (fun k _ => hm k) (fun k l hkl _ _ => hcov0 k l hkl)
    exact h1.comp (fun _ f => f ()) fun _ => measurable_pi_apply _
  have hindY : iIndepFun Y P := hind.congr hYe
  let A : ℕ → Set Ω := fun k => Y k ⁻¹' Iic (-(2 * β k))
  have hAm : ∀ k, MeasurableSet (A k) := fun k => (hm k).measurable_mk measurableSet_Iic
  have hAi : iIndepSet A P := by
    rw [iIndepSet_iff_meas_biInter hAm]
    exact fun s => hindY.measure_inter_preimage_eq_mul s fun k _ => measurableSet_Iic
  have hAp : ∀ k, gaussianReal 0 1 (Iic (-1)) ≤ P (A k) := fun k => by
    refine (gaussian_low (hCG.hasGaussianLaw_eval (u k)) (integral_comb hX h0 _) (by linarith [hβ k]) (hbig (q k))).trans_eq
      (measure_congr ?_)
    filter_upwards [hYe k] with ω hω
    exact propext (by change _ ≤ _ ↔ Y k ω ≤ _; rw [hω])
  have hp : gaussianReal 0 1 (Iic (-1)) ≠ 0 := fun h => by
    have h1 := gaussianReal_absolutelyContinuous' 0 one_ne_zero h
    simp at h1
  have hlow : ∀ᵐ ω ∂P, ∃ᶠ k in atTop, ω ∈ A k := by
    have h1 := measure_limsup_eq_one hAm hAi (top_unique ((ENNReal.tsum_const_eq_top_of_ne_zero hp).ge.trans (ENNReal.tsum_le_tsum hAp)))
    have h2 : ∀ᵐ ω ∂P, ω ∈ limsup A atTop := (prob_compl_eq_zero_iff (MeasurableSet.measurableSet_limsup hAm)).2 h1
    filter_upwards [h2] with ω hω
    exact mem_limsup_iff_frequently_mem.1 hω
  have hproj : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ¬ β k ≤ |comb X (w (q k)) ω| := by
    refine ae_eventually_notMem (μ := P) (s := fun k => {ω | β k ≤ |comb X (w (q k)) ω|})
      (ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum (g := fun k => ENNReal.ofReal ((1 / 2) ^ k)) fun k => ?_))
    · exact (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) summable_geometric_two) ▸ ENNReal.ofReal_ne_top
    · have h1 := meas_ge_le_variance_div_sq (comb_toLp hX (w (q k))).1 (hβ k)
      simp only [integral_comb hX h0, sub_zero] at h1
      refine h1.trans (ENNReal.ofReal_le_ofReal ((hsmall (q k)).trans ?_))
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (hqm.id_le k)
  filter_upwards [hlow, hproj, ae_all_iff.2 hYe] with ω h1 h2 h3
  have h4 : ∃ᶠ k in atTop, X (g (q k)) ω ≤ -((g (q k) : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
    refine (h1.and_eventually h2).mono fun k hk => ?_
    have h5 : Y k ω ≤ -(2 * β k) := hk.1
    have h6 : comb X (u k) ω = X (g (q k)) ω - comb X (w (q k)) ω := by
      simp [u, comb, map_sub]
    have h7 := (abs_lt.1 (not_le.1 hk.2)).2
    rw [← h3 k, h6] at h5
    change _ ≤ -β k
    linarith
  exact (hqm.tendsto_atTop.comp (tendsto_add_atTop_nat 1)).congr hq |>.frequently h4

/-! ### The sphere averages -/

open PositiveQMetric HigherDimLQGMetric

variable {d : ℕ} [NeZero d] {K : NoiseKernel d}

/-- **Lemma 12.7** (`lem:lowvalues`), low values at large scales. -/
theorem low_values_large_scales (hd : 3 ≤ d) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) :
    ∀ᵐ ω ∂P, ∃ᶠ i : ℕ in atTop, sphereAvg (S.h ω) ((2 : ℝ) ^ i) 0 ≤ -(i : ℝ) ^ (1 / 4 : ℝ) := by
  have hd2 : 2 ≤ d := by omega
  obtain ⟨hh, hpin⟩ := S.isNormalizedLGF_h hd
  have hpos : ∀ i : ℕ, (0 : ℝ) < 2 ^ i := fun i => by positivity
  let X : ℕ → Ω → ℝ := fun i ω => sphereAvg (S.h ω) (2 ^ i) 0 - sphereAvg (S.h ω) 1 0
  have hG : IsGaussianProcess X P := (hh.isGaussianProcess_sphereAvg_sub hd2).comp_right
    fun i : ℕ => .inl ⟨((2 ^ i, 0), (1, 0)), hpos i, one_pos⟩
  have := hG.isProbabilityMeasure
  have hL : ∀ i, MemLp (X i) 2 P := fun i => (hG.hasGaussianLaw_eval i).memLp_two
  obtain ⟨C, hC⟩ := exists_abs_variance_sphereAvg_sub_sub_log_le hd2 0
  have hV : ∀ i j : ℕ, j ≤ i → |Var[X i - X j; P] - (i - j) * Real.log 2| ≤ C := fun i j hij => by
    have h1 := hC hh (hpos j) (pow_le_pow_right₀ one_le_two hij) 0 0 (by simp)
    have h2 : X i - X j = -fun ω => sphereAvg (S.h ω) (2 ^ j) 0 - sphereAvg (S.h ω) (2 ^ i) 0 := by
      funext ω; simp [X]
    rw [h2, variance_neg]
    rwa [Real.log_div (hpos i).ne' (hpos j).ne', Real.log_pow, Real.log_pow, ← sub_mul] at h1
  have hX0 : X 0 = 0 := by funext ω; simp [X]
  have hV0 : ∀ i : ℕ, |Var[X i; P] - i * Real.log 2| ≤ C := fun i => by
    simpa [hX0] using hV i 0 (Nat.zero_le i)
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hmain := gaussian_low_values hG (fun i => (hh.hasGaussianLaw_sphereAvg_sub hd2 (hpos i) one_pos 0 0).2) hlog (C₀ := C)
    (fun i => by linarith [(abs_le.1 (hV0 i)).1]) fun j => by
      have hfar : ∀ i, j ≤ i → |cov[X i, X j; P]| ≤ 2 * C + j * Real.log 2 := fun i hij => by
        have h1 := variance_sub (hL i) (hL j)
        have h2 := abs_le.1 (hV i j hij)
        have h3 := abs_le.1 (hV0 i)
        have h4 := abs_le.1 (hV0 j)
        have h5 : (0 : ℝ) ≤ j * Real.log 2 := by positivity
        rw [abs_le]
        constructor <;> nlinarith
      refine ⟨(2 * C + j * Real.log 2) + ∑ i ∈ Finset.range j, |cov[X i, X j; P]|, fun i => ?_⟩
      rcases le_or_gt j i with h | h
      · exact (hfar i h).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _))
      · exact (Finset.single_le_sum (f := fun i => |cov[X i, X j; P]|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 h)).trans
          (le_add_of_nonneg_left ((abs_nonneg _).trans (hfar j le_rfl)))
  filter_upwards [hmain, hpin] with ω h1 h2
  exact h1.mono fun i hi => by simpa only [X, h2, sub_zero] using hi

end NonposCharge.Proofs
