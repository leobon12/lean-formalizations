import GMCTilings.GMC.NullSets

/-!
# The measurable invariant set of fields with good ball bounds

`IsBallBound μ e ℓ R` for all `R : ℕ` is a countable condition on `μ` (rational radii, a dense sequence of centres), so the set of `f` with an
existing GMC limit and these bounds is measurable (`measurableSet_gmcGood`). It is stable under the dilations and constants of the radial
decomposition (`gmcGood_invariant`), which is what `ae_mem_of_invariant` needs.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

namespace GMCTilings

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- The countable form of `IsBallBound`. -/
def IsBallBoundD (μ : Measure (Rd d)) (e : ℝ) (ℓ : ℕ) (R : ℕ) : Prop :=
  ∃ C c : ℕ, ∀ k : ℕ, ‖TopologicalSpace.denseSeq (Rd d) k‖ ≤ R → ∀ ρ : ℚ, 0 < ρ → ρ ≤ 1 →
    μ (ball (TopologicalSpace.denseSeq (Rd d) k) (ρ : ℝ)) ≤ ENNReal.ofReal (((C : ℝ) + 1) * (ρ : ℝ) ^ e) ∧
    ENNReal.ofReal (((c : ℝ) + 1)⁻¹ * (ρ : ℝ) ^ ℓ) ≤ μ (ball (TopologicalSpace.denseSeq (Rd d) k) (ρ : ℝ))

theorem IsBallBound.isBallBoundD {μ : Measure (Rd d)} {e : ℝ} {ℓ R : ℕ} (hb : IsBallBound μ e ℓ R) : IsBallBoundD μ e ℓ R := by
  obtain ⟨C, c, hC, hc, h⟩ := hb
  refine ⟨⌈C⌉₊, ⌈c⁻¹⌉₊, fun k hk ρ hρ hρ1 => ?_⟩
  have hρ' : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hρ1' : (ρ : ℝ) ≤ 1 := by exact_mod_cast hρ1
  obtain ⟨h1, h2⟩ := h _ hk _ hρ' hρ1'
  refine ⟨h1.trans (ENNReal.ofReal_le_ofReal ?_), le_trans (ENNReal.ofReal_le_ofReal ?_) h2⟩
  · refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hρ'.le _)
    linarith [Nat.le_ceil C]
  · refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hρ'.le _)
    have h3 : c⁻¹ ≤ (⌈c⁻¹⌉₊ : ℝ) + 1 := by linarith [Nat.le_ceil c⁻¹]
    exact inv_le_of_inv_le₀ hc h3

theorem IsBallBoundD.isBallBound {μ : Measure (Rd d)} [IsLocallyFiniteMeasure μ] {e : ℝ} (he : 0 ≤ e) {ℓ R : ℕ}
    (hb : IsBallBoundD μ e ℓ (R + 1)) : IsBallBound μ e ℓ R := by
  obtain ⟨C, c, h⟩ := hb
  set q := TopologicalSpace.denseSeq (Rd d) with hq
  have hdense : ∀ (z : Rd d) {ε : ℝ}, 0 < ε → ∃ k, ‖z - q k‖ < ε := by
    intro z ε hε
    obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq (Rd d)).exists_mem_open (isOpen_ball (x := z) (ε := ε)) ⟨z, mem_ball_self hε⟩
    refine ⟨k, ?_⟩
    rw [mem_ball, dist_comm, dist_eq_norm] at hk
    exact hk
  set M : ℝ := (μ (closedBall 0 ((R : ℝ) + 2))).toReal with hM
  have hMfin : μ (closedBall 0 ((R : ℝ) + 2)) ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  have h2e : (0 : ℝ) < 2 ^ e := Real.rpow_pos_of_pos two_pos _
  have hc1 : (0 : ℝ) < (c : ℝ) + 1 := by positivity
  refine ⟨((C : ℝ) + 1 + M) * 2 ^ e, ((c : ℝ) + 1)⁻¹ * (1 / 4) ^ ℓ, by positivity, by positivity, fun z hz r hr hr1 => ⟨?_, ?_⟩⟩
  · rcases le_or_gt r (1 / 2) with hr2 | hr2
    · -- a rational radius in `(3r/2, 2r)`
      obtain ⟨ρ, hρ1, hρ2⟩ := exists_rat_btwn (show 3 * r / 2 < 2 * r by linarith)
      obtain ⟨k, hk⟩ := hdense z (show 0 < r / 2 by linarith)
      have hρ0' : (0 : ℝ) < ρ := by linarith
      have hρ0 : 0 < ρ := by exact_mod_cast hρ0'
      have hρle : (ρ : ℝ) ≤ 1 := by linarith
      have hqk : ‖q k‖ ≤ ((R + 1 : ℕ) : ℝ) := by
        have := norm_le_norm_add_norm_sub (q k) z
        have h3 : ‖z - q k‖ = ‖q k - z‖ := norm_sub_rev _ _
        have h4 := norm_le_norm_add_norm_sub' (q k) z
        push_cast
        linarith
      obtain ⟨hu, -⟩ := h k hqk ρ hρ0 (by exact_mod_cast hρle)
      have hsub : ball z r ⊆ ball (q k) (ρ : ℝ) := by
        intro x hx
        rw [mem_ball, dist_eq_norm] at hx ⊢
        have h3 := norm_le_norm_add_norm_sub' (x - q k) (x - z)
        have e1 : x - q k - (x - z) = z - q k := by abel
        rw [e1] at h3
        linarith
      refine (measure_mono hsub).trans (hu.trans (ENNReal.ofReal_le_ofReal ?_))
      have h5 : (ρ : ℝ) ^ e ≤ (2 * r) ^ e := Real.rpow_le_rpow hρ0'.le hρ2.le he
      rw [Real.mul_rpow (by norm_num) hr.le] at h5
      have h6 : 0 ≤ (2 : ℝ) ^ e * r ^ e := by positivity
      calc ((C : ℝ) + 1) * (ρ : ℝ) ^ e ≤ ((C : ℝ) + 1) * (2 ^ e * r ^ e) := mul_le_mul_of_nonneg_left h5 (by positivity)
        _ ≤ ((C : ℝ) + 1 + M) * (2 ^ e * r ^ e) := mul_le_mul_of_nonneg_right (by linarith) h6
        _ = _ := by ring
    · have hsub : ball z r ⊆ closedBall 0 ((R : ℝ) + 2) := by
        intro x hx
        rw [mem_ball, dist_eq_norm] at hx
        rw [mem_closedBall_zero_iff]
        have := norm_le_norm_add_norm_sub' x z
        linarith
      refine (measure_mono hsub).trans ?_
      rw [← ENNReal.ofReal_toReal hMfin]
      refine ENNReal.ofReal_le_ofReal ?_
      have h5 : (1 / 2 : ℝ) ^ e ≤ r ^ e := Real.rpow_le_rpow (by norm_num) hr2.le he
      have h6 : (2 : ℝ) ^ e * (1 / 2 : ℝ) ^ e = 1 := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num)]
        norm_num
      have h7 : 1 ≤ (2 : ℝ) ^ e * r ^ e := by
        rw [← h6]
        exact mul_le_mul_of_nonneg_left h5 h2e.le
      have h8 : 0 ≤ (C : ℝ) + 1 := by positivity
      calc M = M * 1 := by ring
        _ ≤ M * (2 ^ e * r ^ e) := mul_le_mul_of_nonneg_left h7 hM0
        _ ≤ ((C : ℝ) + 1 + M) * (2 ^ e * r ^ e) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by ring
  · -- a rational radius in `(r/4, r/2)`
    obtain ⟨ρ, hρ1, hρ2⟩ := exists_rat_btwn (show r / 4 < r / 2 by linarith)
    obtain ⟨k, hk⟩ := hdense z (show 0 < r / 4 by linarith)
    have hρ0' : (0 : ℝ) < ρ := by linarith
    have hρ0 : 0 < ρ := by exact_mod_cast hρ0'
    have hρle : (ρ : ℝ) ≤ 1 := by linarith
    have hqk : ‖q k‖ ≤ ((R + 1 : ℕ) : ℝ) := by
      have h4 := norm_le_norm_add_norm_sub' (q k) z
      have h3 : ‖z - q k‖ = ‖q k - z‖ := norm_sub_rev _ _
      push_cast
      linarith
    obtain ⟨-, hl⟩ := h k hqk ρ hρ0 (by exact_mod_cast hρle)
    have hsub : ball (q k) (ρ : ℝ) ⊆ ball z r := by
      intro x hx
      rw [mem_ball, dist_eq_norm] at hx ⊢
      have h3 := norm_le_norm_add_norm_sub' (x - z) (x - q k)
      have e1 : x - z - (x - q k) = q k - z := by abel
      rw [e1, norm_sub_rev (q k) z] at h3
      linarith
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hl.trans (measure_mono hsub))
    have h5 : (r / 4) ^ ℓ ≤ (ρ : ℝ) ^ ℓ := pow_le_pow_left₀ (by linarith) hρ1.le ℓ
    have e1 : (r / 4) ^ ℓ = (1 / 4 : ℝ) ^ ℓ * r ^ ℓ := by
      rw [← mul_pow]
      congr 1
      ring
    rw [e1] at h5
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h5 (by positivity)

/-- The bounds for all `R` are the countable bounds for all `R`. -/
theorem forall_isBallBound_iff {μ : Measure (Rd d)} [IsLocallyFiniteMeasure μ] {e : ℝ} (he : 0 ≤ e) {ℓ : ℕ} :
    (∀ R : ℕ, IsBallBound μ e ℓ R) ↔ ∀ R : ℕ, IsBallBoundD μ e ℓ R :=
  ⟨fun h R => (h R).isBallBoundD, fun h R => (h (R + 1)).isBallBound he⟩

theorem measurableSet_isBallBoundD (β e : ℝ) (ℓ R : ℕ) : MeasurableSet {f : DistRd d | IsBallBoundD (gmc β f) e ℓ R} := by
  have e1 : {f : DistRd d | IsBallBoundD (gmc β f) e ℓ R} =
      ⋃ C : ℕ, ⋃ c : ℕ, ⋂ k : ℕ, ⋂ _ : ‖TopologicalSpace.denseSeq (Rd d) k‖ ≤ R, ⋂ ρ : ℚ, ⋂ _ : 0 < ρ, ⋂ _ : ρ ≤ 1,
        {f : DistRd d | gmc β f (ball (TopologicalSpace.denseSeq (Rd d) k) (ρ : ℝ)) ≤ ENNReal.ofReal (((C : ℝ) + 1) * (ρ : ℝ) ^ e) ∧
          ENNReal.ofReal (((c : ℝ) + 1)⁻¹ * (ρ : ℝ) ^ ℓ) ≤ gmc β f (ball (TopologicalSpace.denseSeq (Rd d) k) (ρ : ℝ))} := by
    ext f
    simp only [IsBallBoundD, mem_ofPred_eq, mem_iUnion, mem_iInter]
  rw [e1]
  refine MeasurableSet.iUnion fun C => MeasurableSet.iUnion fun c => MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun ρ => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ?_
  have hm : Measurable fun f : DistRd d => gmc β f (ball (TopologicalSpace.denseSeq (Rd d) k) (ρ : ℝ)) :=
    Measure.measurable_coe isOpen_ball.measurableSet |>.comp (measurable_gmc β)
  exact (measurableSet_le hm measurable_const).inter (measurableSet_le measurable_const hm)

/-- A dilation by `s ≤ 1` with a constant factor keeps the ball bounds. -/
theorem IsBallBound.smul_map_dilate {μ : Measure (Rd d)} {e : ℝ} {ℓ : ℕ} {R : ℝ} (hb : IsBallBound μ e ℓ R) {s K : ℝ} (hs : 0 < s)
    (hs1 : s ≤ 1) (hK : 0 < K) :
    IsBallBound ((ENNReal.ofReal K) • μ.map (fun x => s⁻¹ • (x - (0 : Rd d)))) e ℓ R := by
  obtain ⟨C, c, hC, hc, h⟩ := hb
  have hg : Measurable fun x : Rd d => s⁻¹ • (x - (0 : Rd d)) := by fun_prop
  have hpre : ∀ (z : Rd d) (r : ℝ), (fun x : Rd d => s⁻¹ • (x - (0 : Rd d))) ⁻¹' ball z r = ball (s • z) (s * r) := by
    intro z r
    ext x
    simp only [mem_preimage, mem_ball, dist_eq_norm, sub_zero]
    have e1 : x - s • z = s • (s⁻¹ • x - z) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    rw [e1, norm_smul, Real.norm_of_nonneg hs.le]
    exact (mul_lt_mul_iff_right₀ hs).symm
  have hse : 0 < s ^ e := Real.rpow_pos_of_pos hs _
  refine ⟨K * (C * s ^ e), K * (c * s ^ ℓ), by positivity, by positivity, fun z hz r hr hr1 => ?_⟩
  have hsr : 0 < s * r := mul_pos hs hr
  have hsr1 : s * r ≤ 1 := by nlinarith
  have hsz : ‖s • z‖ ≤ R := by
    rw [norm_smul, Real.norm_of_nonneg hs.le]
    nlinarith [norm_nonneg z]
  obtain ⟨h1, h2⟩ := h (s • z) hsz (s * r) hsr hsr1
  have hval : ((ENNReal.ofReal K) • μ.map (fun x => s⁻¹ • (x - (0 : Rd d)))) (ball z r) = ENNReal.ofReal K * μ (ball (s • z) (s * r)) := by
    rw [Measure.smul_apply, Measure.map_apply hg isOpen_ball.measurableSet, hpre, smul_eq_mul]
  rw [hval]
  constructor
  · have e1 : K * (C * s ^ e) * r ^ e = K * (C * (s * r) ^ e) := by
      rw [Real.mul_rpow hs.le hr.le]
      ring
    rw [e1, ENNReal.ofReal_mul hK.le]
    exact mul_le_mul' le_rfl h1
  · have e1 : K * (c * s ^ ℓ) * r ^ ℓ = K * (c * (s * r) ^ ℓ) := by
      rw [mul_pow]
      ring
    rw [e1, ENNReal.ofReal_mul hK.le]
    exact mul_le_mul' le_rfl h2

/-- A lower exponent is a weaker upper bound. -/
theorem IsBallBound.mono_exponent {μ : Measure (Rd d)} {e e' : ℝ} {ℓ : ℕ} {R : ℝ} (hb : IsBallBound μ e ℓ R) (he : e' ≤ e) :
    IsBallBound μ e' ℓ R := by
  obtain ⟨C, c, hC, hc, h⟩ := hb
  refine ⟨C, c, hC, hc, fun z hz r hr hr1 => ⟨(h z hz r hr hr1).1.trans (ENNReal.ofReal_le_ofReal ?_), (h z hz r hr hr1).2⟩⟩
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr hr1 he) hC.le

/-- The fields with an existing GMC limit and ball bounds at every radius. -/
def gmcGood (β e : ℝ) (ℓ : ℕ) : Set (DistRd d) :=
  {f | (∃ μ, IsGMCLimit β f μ) ∧ ∀ R : ℕ, IsBallBound (gmc β f) e ℓ R}

theorem measurableSet_gmcGood (β : ℝ) {e : ℝ} (he : 0 ≤ e) (ℓ : ℕ) : MeasurableSet (gmcGood (d := d) β e ℓ) := by
  have e1 : gmcGood (d := d) β e ℓ = {f : DistRd d | ∃ μ, IsGMCLimit β f μ} ∩ ⋂ R : ℕ, {f : DistRd d | IsBallBoundD (gmc β f) e ℓ R} := by
    ext f
    have := isLocallyFiniteMeasure_gmc β f
    simp only [gmcGood, mem_ofPred_eq, mem_inter_iff, mem_iInter, forall_isBallBound_iff he]
  rw [e1]
  exact (measurableSet_gmcExists β).inter (MeasurableSet.iInter fun R => measurableSet_isBallBoundD β e ℓ R)

/-- The radial moves preserve the good set. -/
theorem gmcGood_invariant (β e : ℝ) (ℓ : ℕ) {f : DistRd d} (hf : f ∈ gmcGood (d := d) β e ℓ) {s : ℝ} (hs : 0 < s)
    (hs1 : s ≤ 1) (c : ℝ) : HigherDimLQGMetric.addConst (affineComp s 0 f) c ∈ gmcGood (d := d) β e ℓ := by
  have e1 : HigherDimLQGMetric.addConst (affineComp s 0 f) c = GMCTilings.coneMove 0 0 s c f := by
    simp only [GMCTilings.coneMove, zero_mul, zero_add]
  rw [e1]
  have hlim := isGMCLimit_coneMove (β := β) (Q := 0) (0 : Rd d) hs c f hf.1
  refine ⟨⟨_, hlim⟩, fun R => ?_⟩
  rw [gmc_eq_of_isGMCLimit hlim]
  exact (hf.2 R).smul_map_dilate hs hs1 (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hs _))

end GMCTilings
