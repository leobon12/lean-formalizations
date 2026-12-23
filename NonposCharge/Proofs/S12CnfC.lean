import NonposCharge.Proofs.S12CnfB
import NonposCharge.Proofs.S12LocE
import NonposCharge.Proofs.S02Pin

/-!
# Lemma 12.8 (`lem:confine`), third part: large labels (Step 1), one outcome, and the numbers of Step 3
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Cnf12

variable {d : ℕ}

/-- `σ_{i,t} = 2^i e^{ξ h_{2^i}(0)} a_{t+i} / a_t`, with `v = h_{2^i}(0)`. -/
def sg (ξ : ℝ) (i : ℕ) (v a a' : ℝ) : PosReal := (toPos a)⁻¹ * twoPow i * expPos (ξ * v) * toPos a'

theorem coe_sg {ξ : ℝ} {i : ℕ} {v a a' : ℝ} (ha : 0 < a) (ha' : 0 < a') : (sg ξ i v a a' : ℝ) = (2 : ℝ) ^ i * (a' / a) * Real.exp (ξ * v) := by
  rw [sg, Positive.val_mul, Positive.val_mul, Positive.val_mul, Positive.coe_inv, coe_toPos ha, coe_toPos ha']
  change a⁻¹ * (2 : ℝ) ^ (i : ℝ) * Real.exp (ξ * v) * a' = _
  rw [Real.rpow_natCast]; ring

/-- **Step 1.** `d̃_t(2^i x, 2^i y) = σ_{i,t} d̃^{(i)}_{t+i}(x,y)`. -/
theorem exists_large_label [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (hd : 3 ≤ d) (S : Setup K P) (ξ : ℝ) (i : ℕ) :
    ∃ S' : Setup K P, ∀ t : ℝ≥0, ∀ᵐ ω ∂P, affMet 1 (twoPow i) 0 (S.dTilde ξ t ω) =
      smulMet (sg ξ i (sphereAvg (S.h ω) ((2 : ℝ) ^ i) 0) (S.a ξ t) (S.a ξ (t + i))) (S'.dTilde ξ (t + i) ω) := by
  obtain ⟨S', hS', -⟩ := Loc12.exists_scaled_real S (-(i : ℝ))
  refine ⟨S', fun t => ?_⟩
  filter_upwards [(pinned_scaling hd S (-(i : ℝ)) 0 S' hS').2 t (t + i) (by push_cast; ring)] with ω h
  rw [neg_neg, Real.rpow_natCast] at h
  set v := sphereAvg (S.h ω) ((2 : ℝ) ^ i) 0
  have e : ∀ x, S.ht t ω (0 + ((twoPow i : PosReal) : ℝ) • x) = (S'.ht (t + i) ω + ContinuousMap.const (Space d) v : C(Space d, ℝ)) x := fun x => by
    change S.ht t ω (0 + (2 : ℝ) ^ (i : ℝ) • x) = S'.ht (t + i) ω x + v
    rw [Real.rpow_natCast, h x]
  have ha : S'.a ξ (t + i) = S.a ξ (t + i) := S'.a_eq S ξ _
  rw [Setup.dTilde, Nor.affMet_smulMet, Apx.affMet_pathMet ξ _ _ _ _ 0 e, pathMet_add_const, Setup.dTilde, Nor.smulMet_smulMet, Nor.smulMet_smulMet, ha, sg]
  congr 1
  generalize toPos (S.a ξ t) = A; generalize toPos (S.a ξ (t + i)) = B; generalize twoPow (i : ℝ) = R; generalize expPos (ξ * v) = E
  rw [one_mul, mul_inv_cancel_right]

/-- **Step 3** for one outcome. -/
theorem confine_of_good {D D' : ExtMetric (Space d)} {r σ : PosReal} (h : affMet 1 r 0 D = smulMet σ D') {a b : ℝ} (hb : 0 ≤ b)
    (hsc : ∀ x ∈ cbox (0 : Space d) 1, ∀ y ∈ cbox (0 : Space d) 1,
      intDist D' (cbox 0 8) x y ≤ D' (x, y) + ENNReal.ofReal a + ENNReal.ofReal b * D' (x, y))
    {R A m : ℕ} {ε : ℝ} (ha : 0 ≤ a) (hR : (R : ℝ) ≤ r) (hm : 8 * (r : ℝ) ≤ (2 : ℝ) ^ m) (hε : σ * a + b * A ≤ ε) :
    ∀ x ∈ cbox (0 : Space d) R, ∀ y ∈ cbox (0 : Space d) R, D (x, y) ≤ A →
      intDist D (cbox 0 ((2 : ℝ) ^ m)) x y ≤ D (x, y) + ENNReal.ofReal ε := by
  intro x hx y hy hxy
  have hr := r.2
  obtain ⟨x, rfl⟩ := (affE r 0).surjective x
  obtain ⟨y, rfl⟩ := (affE r 0).surjective y
  have hin : ∀ z : Space d, affE r 0 z ∈ cbox (0 : Space d) R → z ∈ cbox (0 : Space d) 1 := fun z hz =>
    (affE_mem_cbox (r := r) (z := 0)).1 fun i => (hz i).trans (by rw [one_mul]; exact hR)
  have hsub : affE r 0 '' cbox (0 : Space d) 8 ⊆ cbox 0 ((2 : ℝ) ^ m) := by
    rintro _ ⟨z, hz, rfl⟩ i
    exact ((affE_mem_cbox (r := r) (z := 0)).2 hz i).trans hm
  have hone : ENNReal.ofReal ((1 : PosReal) : ℝ) = 1 := ENNReal.ofReal_one
  have h1 : intDist D (affE r 0 '' cbox (0 : Space d) 8) (affE r 0 x) (affE r 0 y) = ENNReal.ofReal σ * intDist D' (cbox 0 8) x y := by
    rw [← Apx.intDist_smulMet, ← h, affMet_intDist, hone, one_mul]
  have h2 : ENNReal.ofReal σ * D' (x, y) = D (affE r 0 x, affE r 0 y) := by
    rw [← smulMet_apply, ← h, affMet_apply, hone, one_mul]; rfl
  calc _ ≤ ENNReal.ofReal σ * intDist D' (cbox 0 8) x y := (Bind.intDist_anti D hsub _ _).trans h1.le
    _ ≤ ENNReal.ofReal σ * (D' (x, y) + ENNReal.ofReal a + ENNReal.ofReal b * D' (x, y)) := mul_le_mul' le_rfl (hsc x (hin x hx) y (hin y hy))
    _ = D (affE r 0 x, affE r 0 y) + (ENNReal.ofReal σ * ENNReal.ofReal a + ENNReal.ofReal b * D (affE r 0 x, affE r 0 y)) := by rw [← h2]; ring
    _ ≤ D (affE r 0 x, affE r 0 y) + (ENNReal.ofReal σ * ENNReal.ofReal a + ENNReal.ofReal b * A) := by gcongr
    _ ≤ _ := by
        refine add_le_add le_rfl (le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal hε))
        rw [ENNReal.ofReal_add (mul_nonneg σ.2.le ha) (by positivity), ENNReal.ofReal_mul σ.2.le, ENNReal.ofReal_mul hb, ENNReal.ofReal_natCast]

/-! ### Numbers -/

theorem tendsto_lam : Tendsto lam atTop atTop :=
  tendsto_nat_ceil_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp tendsto_natCast_atTop_atTop)

theorem lam_bounds : ∀ᶠ i : ℕ in atTop, (lam i : ℝ) ≤ 2 * ((i : ℝ) ^ (1 / 20 : ℝ)) ^ 2 ∧ lam i + 20 ≤ i := by
  have h1 : Tendsto (fun i : ℕ => (i : ℝ) ^ (9 / 10 : ℝ)) atTop atTop := (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h1.eventually_ge_atTop 22, eventually_ge_atTop 1] with i h1 hi
  have hi0 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have h2 : (1 : ℝ) ≤ (i : ℝ) ^ (1 / 10 : ℝ) := Real.one_le_rpow hi0 (by norm_num)
  have h3 : ((i : ℝ) ^ (1 / 20 : ℝ)) ^ 2 = (i : ℝ) ^ (1 / 10 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have h4 : (lam i : ℝ) ≤ (i : ℝ) ^ (1 / 10 : ℝ) + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  refine ⟨by rw [h3]; linarith, ?_⟩
  have h5 : (i : ℝ) ^ (1 / 10 : ℝ) * (i : ℝ) ^ (9 / 10 : ℝ) = i := by rw [← Real.rpow_add (by linarith)]; norm_num
  have h6 : ((lam i + 20 : ℕ) : ℝ) ≤ i := by push_cast; nlinarith
  exact_mod_cast h6

theorem small_connection {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (fun i : ℕ => 2 * Real.exp (ξ * -(i : ℝ) ^ (1 / 4 : ℝ)) * (2 : ℝ) ^ ((lam i : ℝ) * (lam i + 20 : ℕ))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun i : ℕ => (i : ℝ) ^ (1 / 20 : ℝ)) atTop atTop := (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun i : ℕ => 2 * Real.exp (-(i : ℝ) ^ (1 / 20 : ℝ))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul 2
  refine squeeze_zero' (Eventually.of_forall fun i => by positivity) ?_ h2
  filter_upwards [lam_bounds, h1.eventually_ge_atTop (max 1 (45 / ξ)), eventually_ge_atTop 1] with i h3 h4 hi
  replace h3 := h3.1
  set y := (i : ℝ) ^ (1 / 20 : ℝ) with hy
  have hy1 : 1 ≤ y := (le_max_left _ _).trans h4
  have hy2 : 45 ≤ ξ * y := by have := (le_max_right _ _).trans h4; rwa [div_le_iff₀' hξ] at this
  have h5 : (i : ℝ) ^ (1 / 4 : ℝ) = y ^ 5 := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
  have hl : (0 : ℝ) ≤ lam i := Nat.cast_nonneg _
  have h6 : (lam i : ℝ) * (lam i + 20 : ℕ) ≤ 44 * y ^ 4 := by
    push_cast
    have h7 : (lam i : ℝ) + 20 ≤ 22 * y ^ 2 := by nlinarith
    calc (lam i : ℝ) * (lam i + 20) ≤ (2 * y ^ 2) * (22 * y ^ 2) := mul_le_mul h3 h7 (by positivity) (by positivity)
      _ = _ := by ring
  have h8 : (2 : ℝ) ^ ((lam i : ℝ) * (lam i + 20 : ℕ)) ≤ Real.exp (44 * y ^ 4) := by
    rw [Real.rpow_def_of_pos two_pos]
    refine Real.exp_le_exp.2 (le_trans ?_ h6)
    have h9 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    exact mul_le_of_le_one_left (by positivity) h9
  rw [h5]
  calc _ ≤ 2 * Real.exp (ξ * -y ^ 5) * Real.exp (44 * y ^ 4) := by gcongr
    _ = 2 * Real.exp (ξ * -y ^ 5 + 44 * y ^ 4) := by rw [mul_assoc, ← Real.exp_add]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) two_pos.le
        have h10 : 45 * y ^ 4 ≤ ξ * y * y ^ 4 := mul_le_mul_of_nonneg_right hy2 (by positivity)
        have h11 : y ≤ y ^ 4 := le_self_pow₀ hy1 (by norm_num)
        nlinarith

theorem small_error (C : ℝ) :
    Tendsto (fun i : ℕ => C * (lam i : ℝ) ^ 2 * (2 : ℝ) ^ (-(9 / 10 : ℝ) * (lam i + 20 : ℕ))) atTop (𝓝 0) := by
  have h1 : |(2 : ℝ) ^ (-(9 / 10 : ℝ))| < 1 := by
    rw [abs_of_pos (by positivity)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have h2 := ((tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 h1).comp tendsto_lam).const_mul (C * (2 : ℝ) ^ (-(18 : ℝ)))
  rw [mul_zero] at h2
  refine h2.congr fun i => ?_
  simp only [Function.comp_apply]
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(9 / 10 : ℝ))), ← Real.rpow_mul (by norm_num),
    show -(9 / 10 : ℝ) * ((lam i + 20 : ℕ) : ℝ) = -(18 : ℝ) + -(9 / 10 : ℝ) * (lam i : ℝ) by push_cast; ring, Real.rpow_add (by norm_num)]
  ring

end NonposCharge.Proofs.Cnf12
