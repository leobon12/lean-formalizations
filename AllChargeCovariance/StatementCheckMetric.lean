import AllChargeCovariance.StatementCheckField
import NonposCharge.Proofs.S16Mai
import NonposCharge.Proofs.S15ThA
import NonposCharge.Proofs.S14Ax
import PositiveQMetric.S01.Theorem12
import PositiveQMetric.S07.Final
import PositiveQMetric.S10.B2_Final
import PositiveQMetric.Frozen.Theorem12
import PositiveQMetric.StatementProvider.UpperExponentFinite

/-!
# Checks of `StatementDefs.lean`: the charge and the strong metric assignments, `d ≥ 3`

* The charge: `setCharge_kernel` (independent of the kernel), `setCharge_eq_charge` (the limit in Theorem A of `NonposCharge`, every sign), `setCharge_pos_iff`, `setCharge_eq_Q` (equal to the point-to-point
  exponent `Q` of `PositiveQMetric` as soon as one of the two is positive).
* The assignments: `isStrongMetric_iff_of_nonpos`, `isStrongMetric_iff_of_pos`: for `q ≤ 0` the notion of `NonposCharge`, for `q > 0` the one of `PositiveQMetric`.
* **Existence for every `ψ > 0`**: `exists_isStrongMetric`; **uniqueness up to a deterministic factor**: `isStrongMetric_unique`. So "fix one metric normalization" is "take a `D` with `IsStrongMetric`".
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory TopologicalSpace Set Filter Topology
open PositiveQMetric LQGMetric.MetricGeometry
open HigherDimLQGMetric (IsLGFPlusCont IsNormalizedLGF addFun)
open scoped ENNReal

namespace AllChargeCovariance.ST

variable {d : ℕ}

/-! ## The charge -/

theorem setCharge_kernel (hd : 3 ≤ d) (K K' : NoiseKernel d) {ψ : ℝ} (hψ : 0 < ψ) : setCharge K' ψ = setCharge K ψ :=
  have : NeZero d := ⟨by omega⟩
  NonposCharge.Proofs.charge_kernel hd K K' hψ

/-- The charge of Theorem A of `NonposCharge`, for every sign. -/
theorem setCharge_eq_charge [NeZero d] (hd : 3 ≤ d) {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : NonposCharge.Setup K P)
    (pin : NonposCharge.Pinning d) {ρ ψ : ℝ} (hρ : 0 < ρ) (hψ : 0 < ψ) : S.charge pin ρ ψ = setCharge K ψ :=
  NonposCharge.Proofs.S15ThA.charge_eq hd S pin hρ hψ

/-- The set-to-set charge is positive exactly when the point-to-point exponent is. -/
theorem setCharge_pos_iff (p : Assembly.Parameters) (K : NoiseKernel p.d) : 0 < setCharge K p.ξ.1 ↔ 0 < Assembly.Q p := by
  obtain ⟨W, hW⟩ := HigherDimLFPP.exists_isWhiteNoise p.d
  choose Hs hH using fun t : NNReal => exists_sharpVersion hW K t
  obtain ⟨γ, hγ, h⟩ := s07_annularQ_pos_iff p.dimension hW K hH p.ξ.2
  rw [← Interfaces.i03_pointIdent_holds p K (sharp_isDyadicRealization hW hH) γ hγ]
  exact h

/-- When they are positive they are equal. -/
theorem setCharge_eq_Q (p : Assembly.Parameters) (K : NoiseKernel p.d) (h : 0 < setCharge K p.ξ.1) : setCharge K p.ξ.1 = Assembly.Q p :=
  s10b2_annularQIdentification p K ((setCharge_pos_iff p K).1 h)

/-! ## Strong assignments -/

/-- For charge `≤ 0` the notion is the one of `NonposCharge`. -/
theorem isStrongMetric_iff_of_nonpos {ψ q : ℝ} (hq : q ≤ 0) (D : Distribution d → LSCMetric (Space d)) :
    IsStrongMetric ψ q D ↔ NonposCharge.IsStrongExpMetric ψ q D :=
  ⟨fun h => h.strong, fun h => ⟨h, fun h0 => absurd h0 (not_lt.2 hq)⟩⟩

/-- If `E = w · D` with a positive continuous weight and `D`-convergence implies Euclidean convergence, the same holds for `E`. -/
theorem continuous_val_of_weighted {D E : ExtMetric (Space d)} (hD : Continuous D.val) {w : Space d → ℝ} (hw : Continuous w) (hpos : ∀ x, 0 < w x)
    (h : ∀ x y, E (x, y) = D.weightedDistOn w univ (x, y)) : Continuous E.val := by
  obtain rfl : E = D.weighted w (hw.comp hD) hpos := ExtMetric.ext fun p => h p.1 p.2
  exact hD.comp (D.continuous_from_weighted w (hw.comp hD) hpos)

/-- For the strong assignments of `PositiveQMetric`, `D`-paths are Euclidean continuous. -/
theorem continuous_val_of_strong (p : Assembly.Parameters) {E : Assembly.Rule p} (hE : Assembly.Strong p E) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (g : Ω → Distribution p.d) (hg : IsLGFPlusCont g P) : ∀ᵐ ω ∂P, Continuous (E (g ω)).toExtMetric.val := by
  have hQ : 0 < STMTREC.upperExponent p := by
    have h : STMTREC.upperExponent p = ((Assembly.Q p : ℝ) : EReal) := StatementProvider.upperExponentBody_eq p
    rw [h]; exact_mod_cast hE.1
  obtain ⟨q, hq, -, -, D, -, -, -, -, -, hU, hG⟩ := STMTREC.theorem12 p hQ
  have hqQ : q.1 = Assembly.Q p := EReal.coe_injective (hq.symm.trans (StatementProvider.upperExponentBody_eq p))
  have hE' : STMTREC.IsStrongAssignment p q E := ⟨hE.2.1, by rw [hqQ]; exact hE.2.2⟩
  obtain ⟨⟨c, hc, hw⟩, -⟩ := hU E hE'
  obtain ⟨h', f, hn, hf, he⟩ := hg.exists_normalized p.dimension
  have hn' : IsLGFPlusCont h' P := by
    refine ⟨hn.1.measurable, 0, measurable_const, ?_⟩
    have h0 : (fun ω => h' ω - HigherDimLQGMetric.ofCont ((0 : Ω → C(Space p.d, ℝ)) ω)) = h' := funext fun ω => by
      change h' ω - Distribution.ofFun ⊤ (0 : Space p.d → ℝ) volume ⊤ = h' ω
      rw [Distribution.ofFun_zero, sub_zero]
    rw [h0]; exact hn.1
  filter_upwards [hw P h' hn, (hG P h' hn).1, hE.2.1.weyl P h' hn'] with ω h1 h2 h3
  have h4 : ∀ x y, E (h' ω) (x, y) = ENNReal.ofReal c * D (h' ω) (x, y) := fun x y => by
    have h5 := h1 0 x y
    have h6 : addFun (h' ω) 0 = h' ω := by
      change h' ω + Distribution.ofFun ⊤ (0 : Space p.d → ℝ) volume ⊤ = h' ω
      rw [Distribution.ofFun_zero, add_zero]
    rwa [h6] at h5
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
  have hbd : ∀ x, Bornology.IsBounded {y | E (h' ω) (y, x) ≤ 1} := fun x => by
    refine h2.2 _ ⟨((ENNReal.ofReal c)⁻¹ + (ENNReal.ofReal c)⁻¹).toNNReal, fun y hy z hz => ?_⟩
    have hfin : (ENNReal.ofReal c)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hc0
    have h7 : ∀ y, E (h' ω) (y, x) ≤ 1 → D (h' ω) (y, x) ≤ (ENNReal.ofReal c)⁻¹ := fun y hy => by
      rw [h4] at hy
      rw [ENNReal.le_inv_iff_mul_le, mul_comm]; exact hy
    rw [ENNReal.coe_toNNReal (ENNReal.add_ne_top.2 ⟨hfin, hfin⟩)]
    refine ((D (h' ω)).toExtMetric.triangle y x z).trans (add_le_add (h7 y hy) ?_)
    exact ((D (h' ω)).toExtMetric.comm x z).trans_le (h7 z hz)
  rw [he ω]
  exact continuous_val_of_weighted ((E (h' ω)).continuous_val_of_bounded_balls hbd) (by fun_prop) (fun x => Real.exp_pos _) (h3 (f ω))

/-- **For positive charge the notion is Definition 1.1 of `PositiveQMetric`.** -/
theorem isStrongMetric_iff_of_pos (hd : 3 ≤ d) (K : NoiseKernel d) {ψ : ℝ} (hψ : 0 < ψ) (hq : 0 < setCharge K ψ) (D : Distribution d → LSCMetric (Space d)) :
    IsStrongMetric ψ (setCharge K ψ) D ↔ PositiveQMetric.IsStrongAssignment d ψ (setCharge K ψ) D := by
  have hne : NeZero d := ⟨by omega⟩
  have hnt : Nontrivial (Space d) := by
    have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    infer_instance
  let p : Assembly.Parameters := ⟨d, hd, ⟨ψ, hψ⟩, s07Mollifier d⟩
  have hQ : setCharge K ψ = Assembly.Q p := setCharge_eq_Q p K hq
  constructor
  · intro h
    refine ⟨hψ, hq, h.strong.measurable, h.strong.length, h.strong.locality, fun P _ g hg => ?_, h.strong.covariance, h.continuum_finite hq⟩
    filter_upwards [h.strong.weyl P g hg, NonposCharge.Proofs.axioms_locallyRegular hd hψ h.strong P g hg] with ω h1 h2 f x y
    rw [h1 f x y]
    exact NonposCharge.weyl_eq_weightedDistOn _ (Continuous.comp (by fun_prop) h2.continuous_val) (fun x => Real.exp_pos _) _
  · intro h
    have hS : Assembly.Strong p D := (S01.strong_iff_isStrongAssignment p D).2 (hQ ▸ h)
    refine ⟨⟨h.measurable, h.length, h.locality, fun P _ g hg => ?_, h.covariance, fun P _ g hg U hU z₁ z₂ r₁ r₂ hr₁ hr₂ h1 h2 h3 => ?_⟩, fun _ => h.continuum_finite⟩
    · filter_upwards [h.weyl P g hg, continuous_val_of_strong p hS P g hg] with ω h1 h2 f x y
      rw [h1 f x y]
      exact (NonposCharge.weyl_eq_weightedDistOn _ (Continuous.comp (by fun_prop) h2) (fun x => Real.exp_pos _) _).symm
    · have hb : ∀ (z : Space d) {r : ℝ}, 0 < r → IsConnected (Metric.closedBall z r) ∧ (Metric.closedBall z r).Nontrivial := fun z r hr => by
        refine ⟨(convex_closedBall z r).isConnected ⟨z, Metric.mem_closedBall_self hr.le⟩, ?_⟩
        obtain ⟨y, hy⟩ := (NormedSpace.sphere_nonempty (x := z)).2 hr.le
        refine ⟨y, Metric.sphere_subset_closedBall hy, z, Metric.mem_closedBall_self hr.le, fun hyz => hr.ne ?_⟩
        rw [Metric.mem_sphere, hyz, dist_self] at hy; exact hy
      exact h.continuum_finite P g hg U hU _ _ (isCompact_closedBall _ _) (isCompact_closedBall _ _) (hb _ hr₁).1 (hb _ hr₂).1 (hb _ hr₁).2 (hb _ hr₂).2 h1 h2 h3

/-- **A strong assignment exists for every `ψ > 0`**, whatever the sign of the charge: `coordinate_change` is not void. -/
theorem exists_isStrongMetric (hd : 3 ≤ d) (K : NoiseKernel d) {ψ : ℝ} (hψ : 0 < ψ) : ∃ D : Distribution d → LSCMetric (Space d), IsStrongMetric ψ (setCharge K ψ) D := by
  have hne : NeZero d := ⟨by omega⟩
  rcases le_or_gt (setCharge K ψ) 0 with hq | hq
  · obtain ⟨D, hD⟩ := NonposCharge.Proofs.main_exists hd K hψ hq
    exact ⟨D, (isStrongMetric_iff_of_nonpos hq D).2 hD⟩
  · let p : Assembly.Parameters := ⟨d, hd, ⟨ψ, hψ⟩, s07Mollifier d⟩
    have hQ : setCharge K ψ = Assembly.Q p := setCharge_eq_Q p K hq
    have hU : 0 < STMTREC.upperExponent p := by
      have h : STMTREC.upperExponent p = ((Assembly.Q p : ℝ) : EReal) := StatementProvider.upperExponentBody_eq p
      rw [h]; exact_mod_cast hQ ▸ hq
    obtain ⟨q, hqe, -, -, D, hD, -⟩ := STMTREC.theorem12 p hU
    have hqQ : q.1 = Assembly.Q p := EReal.coe_injective (hqe.symm.trans (StatementProvider.upperExponentBody_eq p))
    have hS : Assembly.Strong p D := ⟨hQ ▸ hq, hD.1, by unfold Assembly.ExactCovariance; rw [← hqQ]; exact hD.2⟩
    refine ⟨D, (isStrongMetric_iff_of_pos hd K hψ hq D).2 ?_⟩
    have h := (S01.strong_iff_isStrongAssignment p D).1 hS
    rwa [← hQ] at h

/-- **Uniqueness**: two strong assignments with the same parameters differ by one deterministic factor. -/
theorem isStrongMetric_unique (hd : 3 ≤ d) (K : NoiseKernel d) {ψ : ℝ} (hψ : 0 < ψ) {D E : Distribution d → LSCMetric (Space d)}
    (hD : IsStrongMetric ψ (setCharge K ψ) D) (hE : IsStrongMetric ψ (setCharge K ψ) E) :
    ∃ c : ℝ, 0 < c ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (g : Ω → Distribution d), IsLGFPlusCont g P →
      ∀ᵐ ω ∂P, ∀ x y : Space d, E (g ω) (x, y) = ENNReal.ofReal c * D (g ω) (x, y) := by
  have hne : NeZero d := ⟨by omega⟩
  rcases le_or_gt (setCharge K ψ) 0 with hq | hq
  · exact NonposCharge.Proofs.main_unique hd K hψ hq D E hD.strong hE.strong
  · let p : Assembly.Parameters := ⟨d, hd, ⟨ψ, hψ⟩, s07Mollifier d⟩
    have hQ : setCharge K ψ = Assembly.Q p := setCharge_eq_Q p K hq
    have hU : 0 < STMTREC.upperExponent p := by
      have h : STMTREC.upperExponent p = ((Assembly.Q p : ℝ) : EReal) := StatementProvider.upperExponentBody_eq p
      rw [h]; exact_mod_cast hQ ▸ hq
    obtain ⟨q, hqe, -, -, D₀, -, -, -, -, -, hun, -⟩ := STMTREC.theorem12 p hU
    have hqQ : q.1 = Assembly.Q p := EReal.coe_injective (hqe.symm.trans (StatementProvider.upperExponentBody_eq p))
    have hS : ∀ {F : Distribution d → LSCMetric (Space d)}, IsStrongMetric ψ (setCharge K ψ) F → STMTREC.IsStrongAssignment p q F := fun {F} hF => by
      have h := (S01.strong_iff_isStrongAssignment p F).2 (hQ ▸ (isStrongMetric_iff_of_pos hd K hψ hq F).1 hF)
      exact ⟨h.2.1, by rw [hqQ]; exact h.2.2⟩
    obtain ⟨⟨a, ha, hDa⟩, -⟩ := hun D (hS hD)
    obtain ⟨⟨b, hb, hEb⟩, -⟩ := hun E (hS hE)
    refine ⟨b / a, div_pos hb ha, fun P _ g hg => ?_⟩
    obtain ⟨h', f, hn, -, he⟩ := hg.exists_normalized hd
    filter_upwards [hDa P h' hn, hEb P h' hn] with ω h1 h2 x y
    rw [he ω, h1 (f ω) x y, h2 (f ω) x y, ← mul_assoc, ← ENNReal.ofReal_mul (div_pos hb ha).le, div_mul_cancel₀ _ ha.ne']

end AllChargeCovariance.ST
