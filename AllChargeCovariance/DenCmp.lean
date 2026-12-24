import AllChargeCovariance.DenLab
import AllChargeCovariance.DenRep
import AllChargeCovariance.SkeAll

/-!
# The metrics at one label and one outcome

* `zm_eq_smul`: the metric seen from the label, as a multiple of `D(z + r·, z + r·)`.
* `bar_label`: `D̄` seen from the label, tilted by `G`, is `X` of the normalized field `h(z + r·) + q log r`.
* `pull_label`: `M` seen from the label, tilted by `G`, dominates `X` of the normalized representing field.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric NonposCharge NonposCharge.Proofs
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal Distributions

namespace AllChargeCovariance.Den
open AllChargeCovariance.Coa

attribute [local instance] cylinder

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ}

/-- `h̄ = a + q log 2^{-j}`. -/
def hb (q a : ℝ) (j : ℕ) : ℝ := a + q * Real.log ((2 : ℝ) ^ (-(j : ℝ)))

theorem zm_eq_smul (a : ℝ) (D : ExtMetric (Space d)) (z : Space d) (j : ℕ) :
    zm ξ (Cer.kapX K ξ) a D z j = smulMet (expPos (ξ * -hb (charge K ξ) a j)) (affMet 1 (twoPow (-(j : ℝ))) z D) := by
  refine ExtMetric.ext fun ⟨x, y⟩ => ?_
  rw [zm, labelMet_apply, smulMet_apply, affMet_apply, Positive.val_one, ENNReal.ofReal_one, one_mul]
  congr 2
  change ((2 : ℝ) ^ (-(j : ℝ)) * (2 : ℝ) ^ (chi K ξ * j) * Real.exp (ξ * a))⁻¹ = Real.exp (ξ * -hb (charge K ξ) a j)
  rw [hb, Real.log_rpow two_pos, Real.rpow_def_of_pos two_pos, Real.rpow_def_of_pos two_pos, ← Real.exp_add, ← Real.exp_add, ← Real.exp_neg, chi]
  congr 1; ring

variable {X : Distribution d → LSCMetric (Space d)}

/-- `X` of a normalized field, for all constants at once. -/
theorem ae_shift (hd : 3 ≤ d) (hξ : 0 < ξ) {q : ℝ} (hX : IsStrongExpMetric ξ q X) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {η : Ω → Distribution d}
    (hη : IsLGFPlusCont η P) : ∀ᵐ ω ∂P, IsLocallyRegular (X (η ω)).toExtMetric ∧ ∀ a : ℝ, (X (addConst (η ω) a)).toExtMetric = smulMet (expPos (ξ * a)) (X (η ω)).toExtMetric := by
  filter_upwards [Ske.ae_weylMet_adm hd hξ hX P hη] with ω h
  refine ⟨h.1, fun a => ?_⟩
  rw [addConst, h.2]
  exact Nor.weylMet_const h.1 (expPos (ξ * a))

/-- The field seen from the label. -/
def zf (q : ℝ) (h : Distribution d) (z : Space d) (j : ℕ) : Distribution d := addConst (affineComp ((2 : ℝ) ^ (-(j : ℝ))) z h) (q * Real.log ((2 : ℝ) ^ (-(j : ℝ))))

/-- The number `b`: the average of `h` near `z`, minus `G z`. -/
def bb (ρ₀ : Test d) (h : Distribution d) (G : C(Space d, ℝ)) (z : Space d) (j : ℕ) : ℝ := affineComp ((2 : ℝ) ^ (-(j : ℝ))) z h ρ₀ - G z

omit [NeZero d] in
theorem zf_pair {ρ₀ : Test d} (hρ : ∫ x, ρ₀ x = 1) (q : ℝ) (h : Distribution d) (G : C(Space d, ℝ)) (z : Space d) (j : ℕ) : zf q h z j ρ₀ = hb q (bb ρ₀ h G z j + G z) j := by
  rw [zf, addConst_apply, hρ, hb, bb]; ring

theorem isLGF_h (hd : 3 ≤ d) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) : IsLGFPlusCont S.h P := (isLGFPlusCont_Hfine hd S).addFun (Glo12.measurable_G S)

theorem bar_label (hd : 3 ≤ d) (hξ : 0 < ξ) (hX : IsStrongExpMetric ξ (charge K ξ) X) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {ρ₀ : Test d} (hρ : ∫ x, ρ₀ x = 1)
    (z : Space d) (j : ℕ) : ∀ᵐ ω ∂P, (X (nz ρ₀ (zf (charge K ξ) (S.h ω) z j))).toExtMetric =
      zm ξ (Cer.kapX K ξ) (bb ρ₀ (S.h ω) (S.G ω) z j + S.G ω z) (weylMet (S.barMet X ω) fun x => Real.exp (ξ * S.G ω x)) z j := by
  have := S.isProbabilityMeasure
  have hh := isLGF_h hd S
  have hr : (0 : ℝ) < (2 : ℝ) ^ (-(j : ℝ)) := tpos _
  have hz : IsLGFPlusCont (fun ω => zf (charge K ξ) (S.h ω) z j) P := hh.affine hr z _
  filter_upwards [ae_shift hd hξ hX hz, hX.covariance P _ hh _ hr z, ae_weylMet hd hξ hX S] with ω h1 h2 h3
  rw [nz, h1.2, zf_pair hρ (charge K ξ) (S.h ω) (S.G ω) z j, zm_eq_smul]
  congr 1
  refine ExtMetric.ext fun ⟨x, y⟩ => ?_
  rw [affMet_apply, Positive.val_one, ENNReal.ofReal_one, one_mul, ← h3 (S.G ω)]
  have := h2 x y
  rw [add_comm z, add_comm z]
  exact this.symm

/-- The deterministic comparison: `N = pull ψ W X(G' + c + q u)`, seen from the label. -/
theorem pull_label (hξ : 0 < ξ) {Y : ExtMetric (Space d)} (hY : IsLocallyRegular Y) {ψ : Space d → Space d} {W F : Set (Space d)} {v : C(Space d, ℝ)} {h δ : ℝ}
    (hv : ∀ y ∈ ψ '' F, |v y - h| ≤ δ) (x y : Space d) :
    intDist Y (ψ '' F) (ψ x) (ψ y) ≤ ENNReal.ofReal (Real.exp (ξ * δ)) *
      intDist (smulMet (expPos (ξ * -h)) (Pul.pull ψ W (weylMet Y fun x => Real.exp (ξ * v x)))) F x y := by
  have h1 := mul_le_intDist_weylMet hY (w := fun x => Real.exp (ξ * v x)) (by fun_prop) (fun _ => Real.exp_pos _) (U := ψ '' F) (m := Real.exp (ξ * (h - δ)))
    (fun u hu => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 (hv u hu)).1]) hξ.le)) (ψ x) (ψ y)
  have h2 := h1.trans (pull_ge W (weylMet Y fun x => Real.exp (ξ * v x)) F x y)
  have h3 : intDist (smulMet (expPos (ξ * -h)) (Pul.pull ψ W (weylMet Y fun x => Real.exp (ξ * v x)))) F x y =
      ENNReal.ofReal (Real.exp (ξ * -h)) * intDist (Pul.pull ψ W (weylMet Y fun x => Real.exp (ξ * v x))) F x y := Apx.intDist_smulMet _ _ _ _ _
  rw [h3]
  calc intDist Y (ψ '' F) (ψ x) (ψ y) = ENNReal.ofReal (Real.exp (ξ * δ)) * (ENNReal.ofReal (Real.exp (ξ * -h)) * (ENNReal.ofReal (Real.exp (ξ * (h - δ))) * intDist Y (ψ '' F) (ψ x) (ψ y))) := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add, ← Real.exp_add,
          show ξ * δ + ξ * -h + ξ * (h - δ) = 0 by ring, Real.exp_zero, ENNReal.ofReal_one, one_mul]
    _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' le_rfl h2)

end AllChargeCovariance.Den
