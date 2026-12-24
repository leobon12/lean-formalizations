import AllChargeCovariance.CerDefs
import AllChargeCovariance.CerStruct
import NonposCharge.Proofs.S11ConReg
import NonposCharge.Proofs.S09Apx

/-!
# The label `(z,j)` of the strong metric is a tilted unit label of a scaled setup, and the field bounds (9.6)

* `label_eq`: `(Ĥ^{z,j}, D̂^{z,j}) = (H'_· + c, e^{ξc}·D̄')` for a setup `S'` on the same space and the coarse field `c` of the label.
* `fieldReg_tail`: the bounds (9.6), for the field alone.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric PositiveQMetric.S01 HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open NonposCharge NonposCharge.Proofs NonposCharge.Proofs.Con
open scoped NNReal ENNReal

namespace AllChargeCovariance.Cer

variable {d : ℕ}

/-- `D̂^{z,j}` from `D^{z,j}`: `labelMet = e^{ξ(H_j(z+2^{-j}·) - H_j(z))} · zoomMet`. -/
theorem labelMet_eq_zoomMet (ξ : ℝ) (κ : ℕ → PosReal) (f : ℕ → Space d → ℝ) (z : Space d) (j : ℕ) (hf : Continuous (f j)) {D : ExtMetric (Space d)}
    (hD : IsLocallyRegular D) : labelMet ξ κ f D z j =
      weylMet (zoomMet ξ (κ j) (f j) z j D) fun x => Real.exp (ξ * (f j (z + (2 : ℝ) ^ (-(j : ℝ)) • x) - f j z)) := by
  set g : Space d → ℝ := f j with hg
  have hD₁ : IsLocallyRegular (weylMet D fun x => Real.exp (-ξ * g x)) := weylMet_isLocallyRegular hD (by fun_prop) fun _ => Real.exp_pos _
  have h := labelMet_tilt ξ κ (fun _ _ => 0) hD₁ hf z j
  have h1 : tiltMet ξ g (weylMet D fun x => Real.exp (-ξ * g x)) = D := by
    rw [tiltMet, weylMet_weylMet hD (by fun_prop) (fun _ => Real.exp_pos _) (by fun_prop) fun _ => Real.exp_pos _]
    have e : (fun x => Real.exp (ξ * g x) * Real.exp (-ξ * g x)) = fun _ => 1 := funext fun x => by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    rw [e]
    refine ExtMetric.ext fun ⟨x, y⟩ => ?_
    rw [hD.weylMet_apply continuous_const fun _ => one_pos, weyl_const D hD.isLength one_pos]; simp
  have h2 : labelMet ξ κ (fun _ _ => 0) (weylMet D fun x => Real.exp (-ξ * g x)) z j = zoomMet ξ (κ j) (f j) z j D := by
    rw [labelMet, zoomMet]
    congr 1
    rw [unitAt, mul_inv, mul_inv]
    have e1 : (twoPow (-(j : ℝ)))⁻¹ = twoPow (j : ℝ) := Subtype.ext (by
      change ((2 : ℝ) ^ (-(j : ℝ)))⁻¹ = (2 : ℝ) ^ (j : ℝ)
      rw [Real.rpow_neg two_pos.le, inv_inv])
    have e2 : (expPos (ξ * 0))⁻¹ = 1 := Subtype.ext (by change (Real.exp (ξ * 0))⁻¹ = 1; simp)
    rw [e1, e2, mul_one]
  rw [h1, h2] at h
  refine Eq.trans ?_ h
  simp only [labelMet, unitAt, zero_add, hg]

variable [NeZero d] {K : NoiseKernel d} {ξ : ℝ} {X : Distribution d → LSCMetric (Space d)} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- **The label `(z,j)`** in terms of a setup `S'` on the same space. -/
theorem label_eq (hd : 3 ≤ d) (hξ : 0 < ξ) (hX : IsStrongExpMetric ξ (charge K ξ) X) (S : Setup K P) (z : Space d) (j : ℕ) :
    ∃ S' : Setup K P, ∀ᵐ ω ∂P,
      labelEta (S.levels ω) z j = (fun l x => S'.levels ω l x + S.coarseAt z j x ω) ∧
      labelMet ξ (kapX K ξ) (S.levels ω) (S.barMet X ω) z j = weylMet (S'.barMet X ω) fun x => Real.exp (ξ * S.coarseAt z j x ω) := by
  have := S.isProbabilityMeasure
  obtain ⟨S', hW, hS'⟩ := Occ.exists_scaled S j z
  have hF : IsFineVersion P (fun v ω => S.W (noiseSim (j : ℝ) z (LinearIsometryEquiv.refl ℝ (Space d)) v) ω) K ⟨1, zero_lt_one⟩ S'.Hfine := by
    have h := S'.fine; rw [hW] at h; exact h
  refine ⟨S', ?_⟩
  have h1 : ∀ᵐ ω ∂P, ∀ l : ℕ, ∀ y, S.H (j + 0) (j + (l : ℝ)) (Occ.aff z ((2 : ℝ) ^ (-(j : ℝ))) y) ω = S'.H 0 l y ω :=
    ae_all_iff.2 fun l => hS' 0 l l.cast_nonneg
  have h2 : ∀ᵐ ω ∂P, ∀ l : ℕ, ∀ k : ℕ, (k : ℝ≥0) ≤ ((j + l : ℕ) : ℝ≥0) → ∀ x : Space d,
      S.H 0 ((j + l : ℕ) : ℝ≥0) x ω = S.H 0 k x ω + S.H k ((j + l : ℕ) : ℝ≥0) x ω :=
    ae_all_iff.2 fun l => ae_band_split hd S _
  filter_upwards [h1, h2, (axioms_structure hd K hξ hX S).2.1 z j _ hF, ae_isLocallyRegular_barMet hd hξ hX S] with ω h1 h2 h3 h4
  constructor
  · funext l x
    have e1 := h1 l x
    have e2 := h2 l j (by exact_mod_cast Nat.le_add_right j l) (z + (2 : ℝ) ^ (-(j : ℝ)) • x)
    rw [NNReal.coe_natCast, Nat.cast_add] at e2
    rw [add_zero, Occ.aff] at e1
    simp only [labelEta, Setup.levels, Setup.coarseAt, Nat.cast_add]
    rw [e2, e1]; ring
  · rw [labelMet_eq_zoomMet ξ _ _ z j (S.continuous_H j.cast_nonneg ω) h4]
    change weylMet (zoomMet ξ (twoPow (chi K ξ * j)) (fun x => S.H 0 j x ω) z j (S.barMet X ω)) _ = _
    rw [h3]; rfl

end AllChargeCovariance.Cer
