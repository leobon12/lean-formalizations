import NonposCharge.Proofs.S13Gdf
import NonposCharge.Proofs.S15Sca
import NonposCharge.Proofs.S12Glo
import NonposCharge.Proofs.S02Pin

/-!
# Theorem 13.8 (`thm:exist`), part C: scaling of `D_h`, for (A4)

`h_scaling`: `h(r·+z) = h'' + m` and `D_h(z + r·, z + r·) = e^{ξ(m + q log r)} D_{h''}`, for the field `h''` of the scaled noise. This is the limit of the same identity for `a_t^{-1}D_{h_t}`, along a sequence for which both sides converge
almost surely.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Exi13

variable {d : ℕ}

/-- `φ(z + r·, z + r·)`. -/
def pull (r : PosReal) (z : Space d) (φ : LSC d) : LSC d :=
  ⟨fun p => φ (affE r z p.1, affE r z p.2), fun p c hc =>
    ((((Clo12.continuous_affE r z).comp continuous_fst).prodMk ((Clo12.continuous_affE r z).comp continuous_snd)).tendsto p).eventually (φ.2 _ c hc)⟩

theorem tendsto_pull (r : PosReal) (z : Space d) {φ : ℕ → LSC d} {φ₀ : LSC d} (h : Tendsto φ atTop (𝓝 φ₀)) :
    Tendsto (fun n => pull r z (φ n)) atTop (𝓝 (pull r z φ₀)) := by
  obtain ⟨h1, h2⟩ := (lsc_tendsto_iff _ _).1 h
  have hc : Continuous fun p : Space d × Space d => (affE r z p.1, affE r z p.2) :=
    ((Clo12.continuous_affE r z).comp continuous_fst).prodMk ((Clo12.continuous_affE r z).comp continuous_snd)
  have hs : Continuous (affE r z).symm := by
    change Continuous fun y : Space d => (r : ℝ)⁻¹ • (y - z)
    fun_prop
  refine (lsc_tendsto_iff _ _).2 ⟨fun p q hp => h1 _ _ ((hc.tendsto q).comp hp), fun q => ?_⟩
  obtain ⟨p, hp, hp'⟩ := h2 (affE r z q.1, affE r z q.2)
  refine ⟨fun n => ((affE r z).symm (p n).1, (affE r z).symm (p n).2), ?_, ?_⟩
  · have h3 := (((hs.comp continuous_fst).prodMk (hs.comp continuous_snd)).tendsto (affE r z q.1, affE r z q.2)).comp hp
    simpa only [Function.comp_def, Equiv.symm_apply_apply] using h3
  · refine hp'.congr fun n => ?_
    change _ = φ n (affE r z ((affE r z).symm (p n).1), affE r z ((affE r z).symm (p n).2))
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- A subsequence with almost sure convergence. -/
theorem exists_ae_subseq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → LSC d} {X₀ : Ω → LSC d} (h : TendstoInProb P X atTop X₀) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂P, Tendsto (fun n => X (φ n) ω) atTop (𝓝 (X₀ ω)) := by
  have : CompactSpace (LSC d) := (Appendix.epigraph_topology (Space d × Space d)).1
  have : MetrizableSpace (LSC d) := (Appendix.epigraph_topology (Space d × Space d)).2.1
  let _ : MetricSpace (LSC d) := metrizableSpaceMetric (LSC d)
  exact ((tendstoInProb_iff P _ _ _).1 h).exists_seq_tendsto_ae

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ}

/-- `d̃_t(z + r·, z + r·)` for the scaled noise. -/
theorem dTilde_scaling (hξ : 0 < ξ) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S S' : Setup K P) (r : PosReal) (z : Space d) (t t' : ℝ≥0) {ω : Ω} {m : ℝ}
    (h : ∀ x : Space d, S.ht t ω (z + (r : ℝ) • x) = S'.ht t' ω x + m) (p : Space d × Space d) :
    pull r z (S.approx ξ t ω) p = ENNReal.ofReal (r * Real.exp (ξ * m) * (S.a ξ t' / S.a ξ t)) * S'.approx ξ t' ω p := by
  have e : ∀ x, S.ht t ω (z + (r : ℝ) • x) = (S'.ht t' ω + ContinuousMap.const (Space d) m : C(Space d, ℝ)) x := h
  have h1 : affMet 1 r z (S.dTilde ξ t ω) = smulMet (r * expPos (ξ * m) * (toPos (S.a ξ t') * (toPos (S.a ξ t))⁻¹)) (S'.dTilde ξ t' ω) := by
    have ha : S'.a ξ t' = S.a ξ t' := S'.a_eq S ξ _
    rw [Setup.dTilde, Nor.affMet_smulMet, Apx.affMet_pathMet ξ _ _ _ _ z e, pathMet_add_const, Setup.dTilde, Nor.smulMet_smulMet, Nor.smulMet_smulMet, ha]
    congr 1
    generalize toPos (S.a ξ t) = A; generalize toPos (S.a ξ t') = B; generalize expPos (ξ * m) = E
    rw [one_mul, mul_comm B, ← mul_assoc, mul_inv_cancel_right, mul_comm A⁻¹ r, mul_right_comm]
  have h2 := congrArg (fun D : ExtMetric (Space d) => D p) h1
  obtain ⟨x, y⟩ := p
  simp only [affMet_apply, smulMet_apply, Positive.val_one, ENNReal.ofReal_one, one_mul, S.dTilde_apply hξ, S'.dTilde_apply hξ] at h2
  refine h2.trans ?_
  congr 2
  rw [Positive.val_mul, Positive.val_mul, Positive.val_mul, Positive.coe_inv, coe_toPos (S.a_pos hξ _), coe_toPos (S.a_pos hξ _), ← div_eq_mul_inv]
  rfl

/-- Scaling of `D_h`. -/
theorem h_scaling (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {D : Distribution d → LSCMetric (Space d)}
    (hconv : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P), TendstoInProb P (fun t : ℝ≥0 => S.approx ξ t) atTop fun ω => (D (S.h ω)).toEpigraph)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (r : PosReal) (z : Space d) :
    ∃ S' : Setup K P, ∀ᵐ ω ∂P, ∃ m : ℝ, affineComp (r : ℝ) z (S.h ω) = HigherDimLQGMetric.addConst (S'.h ω) m ∧
      affMet 1 r z (D (S.h ω)).toExtMetric = smulMet (expPos (ξ * (m + charge K ξ * Real.log r))) (D (S'.h ω)).toExtMetric := by
  set c : ℝ := -Real.logb 2 r with hc
  have hr : (2 : ℝ) ^ (-c) = r := by rw [hc, neg_neg, Real.rpow_logb two_pos (by norm_num) r.2]
  obtain ⟨S', hS'⟩ := Setup.exists_setup (S.whiteNoise.comp_linearIsometryEquiv (noiseSim c z (LinearIsometryEquiv.refl ℝ (Space d)))) K
  refine ⟨S', ?_⟩
  obtain ⟨h1, h2⟩ := pinned_scaling hd S c z S' hS'
  rw [hr] at h1
  simp only [hr] at h2
  let T : ℕ → ℝ := fun n => n + |c|
  have hT0 : ∀ n, 0 ≤ T n := fun n => add_nonneg (Nat.cast_nonneg n) (abs_nonneg c)
  have hTc : ∀ n, 0 ≤ T n - c := fun n => by
    have := le_abs_self c; have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    simp only [T]; linarith
  have hT : Tendsto T atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hT' : Tendsto (fun n => T n - c) atTop atTop := by simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-c) hT
  obtain ⟨φ, hφ, h3⟩ := exists_ae_subseq (X := fun n => S.approx ξ (T n).toNNReal) fun U hU hd => (hconv S U hU hd).comp (tendsto_real_toNNReal_atTop.comp hT)
  obtain ⟨ψ, hψ, h4⟩ := exists_ae_subseq (X := fun n => S'.approx ξ (T (φ n) - c).toNNReal)
    fun U hU hd => (hconv S' U hU hd).comp (tendsto_real_toNNReal_atTop.comp (hT'.comp hφ.tendsto_atTop))
  have ha := (((local_convergence hd hξ hq).2 S (-c)).comp hT).comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop)
  have h5 : ∀ᵐ ω ∂P, ∀ n, ∀ x : Space d, S.ht (T (φ (ψ n))).toNNReal ω (z + (r : ℝ) • x) =
      S'.ht (T (φ (ψ n)) - c).toNNReal ω x + sphereAvg (S.h ω) r z :=
    ae_all_iff.2 fun n => h2 _ _ (by rw [Real.coe_toNNReal _ (hTc _), Real.coe_toNNReal _ (hT0 _)])
  filter_upwards [h1, h3, h4, h5] with ω k1 k3 k4 k5
  refine ⟨sphereAvg (S.h ω) r z, k1, ?_⟩
  set m := sphereAvg (S.h ω) r z
  have : MetrizableSpace (LSC d) := (Appendix.epigraph_topology (Space d × Space d)).2.1
  have hlim1 := tendsto_pull r z (k3.comp hψ.tendsto_atTop)
  have hC : Tendsto (fun n => (r : ℝ) * Real.exp (ξ * m) * (S.a ξ (T (φ (ψ n)) - c).toNNReal / S.a ξ (T (φ (ψ n))).toNNReal)) atTop
      (𝓝 (Real.exp (ξ * (m + charge K ξ * Real.log r)))) := by
    have h6 := ha.const_mul ((r : ℝ) * Real.exp (ξ * m))
    have e : (r : ℝ) * Real.exp (ξ * m) * (2 : ℝ) ^ (-(chi K ξ * -c)) = Real.exp (ξ * (m + charge K ξ * Real.log r)) := by
      have e1 : (2 : ℝ) ^ (-(chi K ξ * -c)) = Real.exp (-(chi K ξ) * Real.log r) := by
        rw [show -(chi K ξ * -c) = -c * -(chi K ξ) by ring, Real.rpow_mul two_pos.le, hr, Real.rpow_def_of_pos r.2, mul_comm]
      rw [e1]
      nth_rewrite 1 [← Real.exp_log r.2]
      rw [← Real.exp_add, ← Real.exp_add, chi]
      congr 1; ring
    rw [e] at h6
    exact h6
  have hlim2 := tendsto_scaleE (Real.exp_pos _) hC k4
  have e : pull r z (D (S.h ω)).toEpigraph = scaleE (Real.exp (ξ * (m + charge K ξ * Real.log r))) (D (S'.h ω)).toEpigraph := by
    refine tendsto_nhds_unique (hlim1.congr fun n => ?_) hlim2
    exact Appendix.EpigraphFun.ext fun p => dTilde_scaling hξ S S' r z _ _ (k5 n) p
  refine ExtMetric.ext fun p => ?_
  obtain ⟨x, y⟩ := p
  rw [affMet_apply, smulMet_apply, Positive.val_one, ENNReal.ofReal_one, one_mul]
  exact congrArg (fun φ : LSC d => φ (x, y)) e

end NonposCharge.Proofs.Exi13
