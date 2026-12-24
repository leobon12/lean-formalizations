import AllChargeCovariance.DenDefs
import AllChargeCovariance.PulDet
import NonposCharge.Proofs.S11ConReg
import NonposCharge.Proofs.S09StaA
import NonposCharge.Proofs.S11FinC

/-!
# Change of label, and the comparison of the metrics at one outcome

* `labelMet_comp`, `labelEta_comp`, `centerAt_comp`: labels in the coordinates of the label `(z, j)`, with the unit replaced by `2^{-j} κ_j e^{ξb}`, `b` any number.
* `pull_ge`: the internal distances of `pull ψ W Y` in ANY set `F` are at least those of `Y` in `ψ(F)`.
* `tilt_label`: tilting by a continuous `G` changes the internal distances at a label by the oscillation of `G` only.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open PositiveQMetric HigherDimLQGMetric NonposCharge NonposCharge.Proofs NonposCharge.Proofs.Con
open HigherDimLFPP.DGZ (cbox obox latPt)
open scoped NNReal ENNReal

namespace AllChargeCovariance.Den

variable {d : ℕ}

theorem tpos (x : ℝ) : (0 : ℝ) < (2 : ℝ) ^ x := Real.rpow_pos_of_pos two_pos x

/-- The fields seen from the label `(z, j)`, minus `b`. -/
def lev (f : ℕ → Space d → ℝ) (z : Space d) (j : ℕ) (b : ℝ) : ℕ → Space d → ℝ := fun l y => f (j + l) (z + (2 : ℝ) ^ (-(j : ℝ)) • y) - b

/-- The metric seen from the label `(z, j)`, in the unit `2^{-j} κ_j e^{ξb}`. -/
def zm (ξ : ℝ) (κ : ℕ → PosReal) (b : ℝ) (D : ExtMetric (Space d)) (z : Space d) (j : ℕ) : ExtMetric (Space d) := labelMet ξ κ (fun _ _ => b) D z j

theorem pt_comp (z x u : Space d) (j l : ℕ) :
    z + (2 : ℝ) ^ (-(j : ℝ)) • (x + (2 : ℝ) ^ (-(l : ℝ)) • u) = z + (2 : ℝ) ^ (-(j : ℝ)) • x + (2 : ℝ) ^ (-((j + l : ℕ) : ℝ)) • u := by
  have e : (2 : ℝ) ^ (-(j : ℝ)) * (2 : ℝ) ^ (-(l : ℝ)) = (2 : ℝ) ^ (-((j + l : ℕ) : ℝ)) := by
    rw [← Real.rpow_add two_pos]; congr 1; push_cast; ring
  rw [smul_add, smul_smul, e, add_assoc]

theorem labelMet_comp {ξ : ℝ} {κ : ℕ → PosReal} (hκ : ∀ a b, κ (a + b) = κ a * κ b) (f : ℕ → Space d → ℝ) (b : ℝ) (D : ExtMetric (Space d)) (z x : Space d) (j l : ℕ) :
    labelMet ξ κ (lev f z j b) (zm ξ κ b D z j) x l = labelMet ξ κ f D (z + (2 : ℝ) ^ (-(j : ℝ)) • x) (j + l) := by
  refine ExtMetric.ext fun ⟨u, v⟩ => ?_
  have hj := (κ j).2; have hl := (κ l).2; have h1 := tpos (-(j : ℝ)); have h2 := tpos (-(l : ℝ))
  rw [zm, labelMet_apply, labelMet_apply, labelMet_apply, pt_comp, pt_comp, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [hκ, Positive.val_mul, ← mul_inv, lev]
  congr 1
  have e1 : (2 : ℝ) ^ (-((j + l : ℕ) : ℝ)) = (2 : ℝ) ^ (-(l : ℝ)) * (2 : ℝ) ^ (-(j : ℝ)) := by
    rw [← Real.rpow_add two_pos]; congr 1; push_cast; ring
  have e2 : Real.exp (ξ * f (j + l) (z + (2 : ℝ) ^ (-(j : ℝ)) • x)) = Real.exp (ξ * (f (j + l) (z + (2 : ℝ) ^ (-(j : ℝ)) • x) - b)) * Real.exp (ξ * b) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e1, e2]; ring

theorem labelEta_comp (f : ℕ → Space d → ℝ) (b : ℝ) (z x : Space d) (j l : ℕ) :
    labelEta (lev f z j b) x l = labelEta f (z + (2 : ℝ) ^ (-(j : ℝ)) • x) (j + l) := by
  funext n u
  simp only [labelEta, lev]
  rw [pt_comp, add_assoc]; ring_nf

theorem certified_comp {ξ q : ℝ} {κ : ℕ → PosReal} (hκ : ∀ a b, κ (a + b) = κ a * κ b) (f : ℕ → Space d → ℝ) (b : ℝ) (D E : ExtMetric (Space d)) (z x : Space d) (j l L : ℕ) :
    LabelCertified ξ q κ κ (lev f z j b) (zm ξ κ b D z j) (zm ξ κ b E z j) L ⊤ x l ↔ LabelCertified ξ q κ κ f D E L ⊤ (z + (2 : ℝ) ^ (-(j : ℝ)) • x) (j + l) := by
  rw [LabelCertified, LabelCertified, labelMet_comp hκ, labelMet_comp hκ, labelEta_comp]

theorem centerAt_comp (y x : Space d) (j l : ℕ) :
    centerAt (j : ℤ) y + (2 : ℝ) ^ (-(j : ℝ)) • centerAt (l : ℤ) x = centerAt ((j + l : ℕ) : ℤ) (centerAt (j : ℤ) y + (2 : ℝ) ^ (-(j : ℝ)) • x) := by
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, centerAt, HigherDimLFPP.DGZ.latPt_apply, Int.cast_natCast]
  set n : ℤ := ⌈(2 : ℝ) ^ ((j : ℝ) + 9) * y i - 1 / 2⌉
  have e1 : (2 : ℝ) ^ (((j + l : ℕ) : ℝ) + 9) * ((2 : ℝ) ^ (-(j : ℝ) - 9) * (n : ℝ) + (2 : ℝ) ^ (-(j : ℝ)) * x i) - 1 / 2 = ((2 ^ l * n : ℤ) : ℝ) + ((2 : ℝ) ^ ((l : ℝ) + 9) * x i - 1 / 2) := by
    have a1 : (2 : ℝ) ^ (((j + l : ℕ) : ℝ) + 9) * (2 : ℝ) ^ (-(j : ℝ) - 9) = 2 ^ l := by
      rw [← Real.rpow_add two_pos, ← Real.rpow_natCast]; congr 1; push_cast; ring
    have a2 : (2 : ℝ) ^ (((j + l : ℕ) : ℝ) + 9) * (2 : ℝ) ^ (-(j : ℝ)) = (2 : ℝ) ^ ((l : ℝ) + 9) := by
      rw [← Real.rpow_add two_pos]; congr 1; push_cast; ring
    rw [mul_add, ← mul_assoc, ← mul_assoc, a1, a2]
    push_cast; ring
  rw [e1, Int.ceil_intCast_add]
  have a3 : (2 : ℝ) ^ (-((j + l : ℕ) : ℝ) - 9) * 2 ^ l = (2 : ℝ) ^ (-(j : ℝ) - 9) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add two_pos]; congr 1; push_cast; ring
  have a4 : (2 : ℝ) ^ (-(j : ℝ)) * (2 : ℝ) ^ (-(l : ℝ) - 9) = (2 : ℝ) ^ (-((j + l : ℕ) : ℝ) - 9) := by
    rw [← Real.rpow_add two_pos]; congr 1; push_cast; ring
  rw [Int.cast_add, mul_add, ← mul_assoc, a4, Int.cast_mul, ← mul_assoc]
  push_cast at a3 ⊢
  rw [a3]

theorem kap_add (K : NoiseKernel d) (ξ : ℝ) (a b : ℕ) : Cer.kapX K ξ (a + b) = Cer.kapX K ξ a * Cer.kapX K ξ b := Subtype.ext (by
  change (2 : ℝ) ^ (chi K ξ * ((a + b : ℕ) : ℝ)) = (2 : ℝ) ^ (chi K ξ * (a : ℝ)) * (2 : ℝ) ^ (chi K ξ * (b : ℝ))
  rw [← Real.rpow_add two_pos]; congr 1; push_cast; ring)

theorem pull_ge {ψ : Space d → Space d} (W : Set (Space d)) (Y : ExtMetric (Space d)) (F : Set (Space d)) (x y : Space d) :
    intDist Y (ψ '' F) (ψ x) (ψ y) ≤ intDist (Pul.pull ψ W Y) F x y := by
  refine Plane.intDist_le_of_le ψ (mapsTo_image ψ F) (fun u _ v _ => ?_) x y
  rw [Pul.pull_apply, Pul.pullFun]
  split_ifs with h1 h2
  · have h1 : u = v := h1
    rw [h1]; exact (Y.self _).le
  · exact Plane.le_intDist_self _ _ _ _
  · exact le_top

theorem zm_regular {ξ b : ℝ} {κ : ℕ → PosReal} {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) (z : Space d) (j : ℕ) : IsLocallyRegular (zm ξ κ b D z j) := affMet_isLocallyRegular hD _ _ _

theorem zm_tilt {ξ : ℝ} (κ : ℕ → PosReal) (b : ℝ) {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) (G : C(Space d, ℝ)) (z : Space d) (j : ℕ) :
    zm ξ κ (b + G z) (weylMet D fun x => Real.exp (ξ * G x)) z j = weylMet (zm ξ κ b D z j) fun x => Real.exp (ξ * (G (z + (2 : ℝ) ^ (-(j : ℝ)) • x) - G z)) := by
  have h := labelMet_tilt ξ κ (fun _ _ => b) hD G.continuous z j
  exact h

/-- The internal distances of the tilted metric at a label. -/
theorem zm_tilt_le {ξ : ℝ} (hξ : 0 < ξ) (κ : ℕ → PosReal) (b : ℝ) {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) (G : C(Space d, ℝ)) (z : Space d) (j : ℕ) {F : Set (Space d)} {δ : ℝ}
    (hG : ∀ x ∈ F, |G (z + (2 : ℝ) ^ (-(j : ℝ)) • x) - G z| ≤ δ) (x y : Space d) :
    intDist (zm ξ κ (b + G z) (weylMet D fun x => Real.exp (ξ * G x)) z j) F x y ≤ ENNReal.ofReal (Real.exp (ξ * δ)) * intDist (zm ξ κ b D z j) F x y ∧
      intDist (zm ξ κ b D z j) F x y ≤ ENNReal.ofReal (Real.exp (ξ * δ)) * intDist (zm ξ κ (b + G z) (weylMet D fun x => Real.exp (ξ * G x)) z j) F x y := by
  rw [zm_tilt κ b hD G z j]
  have hr := zm_regular (ξ := ξ) (b := b) (κ := κ) hD z j
  have hw : Continuous fun x : Space d => Real.exp (ξ * (G (z + (2 : ℝ) ^ (-(j : ℝ)) • x) - G z)) := by fun_prop
  refine ⟨intDist_weylMet_le_mul hr hw (fun _ => Real.exp_pos _) (Real.exp_pos _) (fun u hu => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (abs_le.1 (hG u hu)).2 hξ.le)) x y, ?_⟩
  have h1 := mul_le_intDist_weylMet hr hw (fun _ => Real.exp_pos _) (U := F) (m := Real.exp (ξ * -δ)) (fun u hu => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (abs_le.1 (hG u hu)).1 hξ.le)) x y
  calc _ = ENNReal.ofReal (Real.exp (ξ * δ)) * (ENNReal.ofReal (Real.exp (ξ * -δ)) * intDist (zm ξ κ b D z j) F x y) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, show ξ * δ + ξ * -δ = 0 by ring, Real.exp_zero, ENNReal.ofReal_one, one_mul]
    _ ≤ _ := mul_le_mul' le_rfl h1

end AllChargeCovariance.Den
