import NonposCharge.Defs.S15
import NonposCharge.Proofs.S03Low
import NonposCharge.Proofs.S03Inv
import NonposCharge.Proofs.S02Lip

/-!
# Lemma 15.3 (`lem:exp1`): lower bound for the distance of two sets

Also here: `ε = 2^{-t}` with `t = cutT ε → ∞`, and the tightness of `sup |G^p|` on a cube.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

/-- `t = log₂(1/ε) → ∞` as `ε ↓ 0`. -/
theorem tendsto_cutT : Tendsto (fun ε : ℝ => (cutT ε : ℝ)) (𝓝[>] 0) atTop := by
  refine tendsto_atTop_mono (f := fun ε : ℝ => Real.logb 2 (1 / ε)) (fun ε => Real.le_coe_toNNReal _) ?_
  simp only [one_div]
  exact (Real.tendsto_logb_atTop one_lt_two).comp tendsto_inv_nhdsGT_zero

/-- `ε^s = 2^{-ts}`. -/
theorem rpow_eq_cutT {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) (s : ℝ) : ε ^ s = (2 : ℝ) ^ (-(cutT ε : ℝ) * s) := by
  rw [Real.rpow_mul two_pos.le, two_rpow_cutT h0 h1]

/-- `0 < ε ≤ 1` for small `ε`. -/
theorem eventually_unit : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε ≤ 1 := by
  filter_upwards [Ioc_mem_nhdsGT one_pos] with ε hε using hε

/-- Convergence to zero in `[0,∞]`, tested with real numbers. -/
theorem tendsto_zero_of_real {ι : Type*} {l : Filter ι} {f : ι → ℝ≥0∞} (h : ∀ η : ℝ, 0 < η → ∀ᶠ i in l, f i ≤ ENNReal.ofReal η) :
    Tendsto f l (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun e he => ?_
  obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_real_btwn.1 he
  filter_upwards [h r (ENNReal.ofReal_pos.1 hr.1)] with i hi using hi.trans hr.2.le

/-- A path from `x ∈ A` to `B` leaves `C°_ϱ(x)`: `D_{H+G}(A,B) ≥ e^{-ξ sup|G|} Λ_H(A,ϱ)`. -/
theorem escape_le_setDist {ξ : ℝ} (hξ : 0 ≤ ξ) (H G : C(Space d, ℝ)) {A B : Set (Space d)} {ϱ M m : ℝ} (hϱ : 0 < ϱ)
    (hAB : ∀ x ∈ A, ∀ y ∈ B, y ∉ obox x ϱ) (hbox : ∀ x ∈ A, cbox x ϱ ⊆ cbox 0 M) (hG : ∀ x ∈ cbox (0 : Space d) M, |G x| ≤ m) :
    ENNReal.ofReal (Real.exp (-(ξ * m))) * escape ξ H A ϱ ≤ setDist (fun p => plDist ξ (H + G : C(Space d, ℝ)) p.1 p.2) A B := by
  refine le_iInf₂ fun x hx => le_iInf₂ fun y hy => ?_
  change _ ≤ plDist ξ (H + G : C(Space d, ℝ)) x y
  rw [plDist_eq ξ (H + G : C(Space d, ℝ)).continuous]
  refine le_iInf fun Q => ?_
  have hQ := Q.2.1
  obtain ⟨τ, hτ, hτ0, hs, hin⟩ := exists_exit_cube hϱ hQ.continuousOn hQ.source (by rw [hQ.target]; exact hAB x hx y hy)
  have h := hQ.subPath le_rfl hτ0.le hτ.2
  rw [hQ.source] at h
  have hmap : MapsTo (HigherDimLFPP.subPath Q.1 0 τ) (Icc 0 1) (cbox 0 M) := fun t ht =>
    hbox x hx (hin (HigherDimLFPP.affine_mem_Icc hτ0.le ht))
  have h1 : escape ξ H A ϱ ≤ ENNReal.ofReal (Real.exp (ξ * m)) * PositiveQMetric.weightedLength ξ (H + G : C(Space d, ℝ)) Q.1 := by
    refine (escape_le_weightedLength h hx hs).trans ((weightedLength_le_of_abs_le (g := (H + G : C(Space d, ℝ))) hξ (fun z hz => ?_) hmap).trans
      (mul_le_mul_right ((weightedLength_subPath_le ξ _ Q.1 hτ0).trans (lintegral_mono_set (Icc_subset_Icc_right hτ.2))) _))
    rw [ContinuousMap.add_apply, sub_add_cancel_left, abs_neg]
    exact hG z hz
  refine (mul_le_mul_right h1 _).trans (le_of_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]

variable [NeZero d] {K : NoiseKernel d}

/-- `sup_{C_M} |G^p|` is a finite random variable, so it is tight. -/
theorem exists_Gp_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (pin : Pinning d) (M : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ m : ℝ, 0 ≤ m ∧ P {ω | ∃ x ∈ cbox (0 : Space d) M, m < |S.Gp pin ω x|} ≤ ENNReal.ofReal η := by
  have := S.isProbabilityMeasure
  have : CompactSpace (cbox (0 : Space d) M) := isCompact_iff_compactSpace.1 (isCompact_cbox _ _)
  set X : Ω → ℝ := fun ω => ‖(S.Gp pin ω).restrict (cbox (0 : Space d) M)‖ with hX
  have hXm : Measurable X :=
    ((ContinuousMap.continuous_restrict (cbox (0 : Space d) M)).norm.measurable).comp (S.measurable_Gp pin)
  have hlim := tendsto_measure_iInter_atTop (μ := P) (s := fun n : ℕ => {ω | (n : ℝ) < X ω})
    (fun n => (measurableSet_lt measurable_const hXm).nullMeasurableSet) (fun m n hmn ω (h : (n : ℝ) < X ω) => (Nat.cast_le.2 hmn).trans_lt h)
    ⟨0, measure_ne_top _ _⟩
  have hempty : ⋂ n : ℕ, {ω | (n : ℝ) < X ω} = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun ω hω => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (X ω)
    exact absurd (mem_iInter.1 hω n : (n : ℝ) < X ω) (not_lt.2 hn)
  rw [hempty, measure_empty] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually_lt_const (ENNReal.ofReal_pos.2 hη)).exists
  refine ⟨n, n.cast_nonneg, (measure_mono ?_).trans hn.le⟩
  rintro ω ⟨x, hx, h⟩
  exact h.trans_le (((S.Gp pin ω).restrict (cbox (0 : Space d) M)).norm_coe_le_norm ⟨x, hx⟩)

/-- `a_t ≥ 2^{-(χ+δ)t}` for large `t = log₂(1/ε)`. -/
theorem eventually_a_ge (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, (2 : ℝ) ^ (-(cutT ε : ℝ) * (chi K ξ + δ)) ≤ S.a ξ (cutT ε) := by
  have h := ((normalizer_lower_ratio.{0, _, 0} hd K hξ).2.1 S).comp tendsto_cutT
  filter_upwards [h.eventually_const_lt (show -(chi K ξ + δ) < -chi K ξ by linarith), tendsto_cutT.eventually_gt_atTop 0] with ε h1 h2
  simp only [Function.comp_apply, Real.toNNReal_coe] at h1
  rw [lt_div_iff₀ h2, Real.lt_logb_iff_rpow_lt one_lt_two (S.a_pos hξ _)] at h1
  rw [neg_mul, mul_comm, ← neg_mul]
  exact h1.le

/-- **Lemma 15.3** (`lem:exp1`). -/
theorem setDist_lower_exponent (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (pin : Pinning d)
    {A B : Set (Space d)} (hA : IsCompact A) (hB : IsCompact B) (hA' : A.Nonempty) (hB' : B.Nonempty) (hAB : Disjoint A B) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun ε : ℝ => P {ω | setDist (S.distE pin ξ ε ω) A B < ENNReal.ofReal (ε ^ (chi K ξ + δ))}) (𝓝[>] 0) (𝓝 0) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- the distance `ϱ`
  obtain ⟨r, hr, hdis⟩ := hAB.exists_cthickenings hA hB.isClosed
  set ϱ : ℝ := r / (Real.sqrt d + 1) with hϱdef
  have hϱ : 0 < ϱ := by positivity
  have hsep : ∀ x ∈ A, ∀ y ∈ B, y ∉ obox x ϱ := fun x hx y hy h => by
    have h1 := HigherDimLQGMetric.DGZ.norm_sub_le_of_forall_abs_le (x := y) (y := x) (s := ϱ) fun i => (h i).le
    have h2 : Real.sqrt d * ϱ ≤ r := by
      rw [hϱdef, mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [Real.sqrt_nonneg (d : ℝ)]
    refine disjoint_left.1 hdis (Metric.closedBall_subset_cthickening hx r ?_) (Metric.self_subset_cthickening B hy)
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact h1.trans h2
  obtain ⟨M, -, hM⟩ := exists_box hA.isBounded ϱ
  obtain ⟨c, C, hc, hC, htail⟩ := escape_tail hd K hξ A ϱ hA.isBounded hϱ
  refine tendsto_zero_of_real fun η hη => ?_
  obtain ⟨m, hm, hGm⟩ := exists_Gp_bound S pin M (half_pos hη)
  -- a fixed level `v` for the tail of the escape distance
  obtain ⟨v, hv1, hv⟩ : ∃ v : ℝ, 1 ≤ v ∧ C * Real.exp (-c * v ^ 2 / Real.log (v + 2)) ≤ η / 2 := by
    have h1 : Tendsto (fun v : ℝ => C * Real.exp (-(c / 2 * v))) atTop (𝓝 (C * 0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (half_pos hc))).const_mul C
    rw [mul_zero] at h1
    obtain ⟨v, hv, hv1⟩ := ((h1.eventually_lt_const (half_pos hη)).and (eventually_ge_atTop 1)).exists
    refine ⟨v, hv1, le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC.le) hv.le⟩
    have hl0 : 0 < Real.log (v + 2) := Real.log_pos (by linarith)
    have hl1 : Real.log (v + 2) ≤ 2 * v := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < v + 2 by linarith)
      linarith
    rw [div_le_iff₀ hl0]
    nlinarith [mul_le_mul_of_nonneg_left hl1 (show 0 ≤ c / 2 * v by positivity)]
  filter_upwards [eventually_unit, eventually_a_ge hd hξ S (half_pos hδ), tendsto_cutT.eventually_ge_atTop ((ξ * m + v) / (Real.log 2 * (δ / 2)))]
    with ε hε ha hT
  have hsub : {ω | setDist (S.distE pin ξ ε ω) A B < ENNReal.ofReal (ε ^ (chi K ξ + δ))} ⊆
      {ω | ∃ x ∈ cbox (0 : Space d) M, m < |S.Gp pin ω x|} ∪
        {ω | escape ξ (S.sharp (cutT ε) ω) A ϱ < ENNReal.ofReal (Real.exp (-v) * S.a ξ (cutT ε))} := by
    intro ω hω
    by_contra hno
    simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at hno
    have h1 : ENNReal.ofReal (Real.exp (-(ξ * m))) * escape ξ (S.sharp (cutT ε) ω) A ϱ ≤ setDist (S.distE pin ξ ε ω) A B :=
      escape_le_setDist hξ.le (S.sharp (cutT ε) ω) (S.Gp pin ω) hϱ hsep
        (fun x hx => (hM x hx).trans (HigherDimLFPP.DGZ.obox_subset_cbox _ _)) hno.1
    refine absurd (hω : _ < _) (not_lt.2 (le_trans ?_ ((mul_le_mul_right hno.2 _).trans h1)))
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ (by positivity)] at hT
    have h2 : (2 : ℝ) ^ (-(cutT ε : ℝ) * (δ / 2)) ≤ Real.exp (-(ξ * m)) * Real.exp (-v) := by
      rw [Real.rpow_def_of_pos two_pos, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    calc ε ^ (chi K ξ + δ) = (2 : ℝ) ^ (-(cutT ε : ℝ) * (δ / 2)) * (2 : ℝ) ^ (-(cutT ε : ℝ) * (chi K ξ + δ / 2)) := by
          rw [rpow_eq_cutT hε.1 hε.2, ← Real.rpow_add two_pos]; congr 1; ring
      _ ≤ Real.exp (-(ξ * m)) * Real.exp (-v) * S.a ξ (cutT ε) := mul_le_mul h2 ha (Real.rpow_pos_of_pos two_pos _).le (by positivity)
      _ = _ := by ring
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add hGm ((htail S (cutT ε) v (by linarith)).trans
    (ENNReal.ofReal_le_ofReal hv))).trans (le_of_eq ?_)))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

end NonposCharge.Proofs
