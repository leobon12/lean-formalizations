import NonposCharge.Proofs.S09ApxA
import NonposCharge.Checks.S09

/-!
# Corollary 9.12 (`cor:certapprox`), part 3: the band fields of a label

`bf S c j z l x = H_{c,j+l}(z + 2^{-j}x) - H_{c,j}(z)` with `c = j - b` is the field `Ĥ'_l` of the text. By scaling it is the field of the label `(0,b)` in another setup, so it is certified with large
probability (`good_prob`); and `Ĥ^{z,j}_l = Ĥ'_l + g_j` almost surely (`label_eq_bf`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Cor

universe u

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `Ĥ'_l(x) = H_{c,j+l}(z + 2^{-j}x) - H_{c,j}(z)`. -/
def bf (S : Setup K P) (c j : ℕ) (z : Space d) (l : ℝ) (x : Space d) (ω : Ω) : ℝ :=
  S.H (c : ℝ) ((j : ℝ) + l) (z + (2 : ℝ) ^ (-(j : ℝ)) • x) ω - S.H (c : ℝ) (j : ℝ) z ω

theorem continuous_bf (S : Setup K P) {c j : ℕ} (h : c ≤ j) (z : Space d) (l : ℝ≥0) (ω : Ω) : Continuous fun x => bf S c j z l x ω :=
  ((S.continuous_H (by have : (c : ℝ) ≤ j := Nat.cast_le.2 h
                       linarith [l.2] : (c : ℝ) ≤ (j : ℝ) + l) ω).comp
    (by fun_prop : Continuous fun x : Space d => z + (2 : ℝ) ^ (-(j : ℝ)) • x)).sub continuous_const

/-- `Ĥ'_l` as a continuous function. -/
def bfC (S : Setup K P) {c j : ℕ} (h : c ≤ j) (z : Space d) (l : ℝ≥0) (ω : Ω) : C(Space d, ℝ) := ⟨_, continuous_bf S h z l ω⟩

/-- `d̂_t^{z,j} = a_{t-j}^{-1} D_Φ` with `Φ(x) = H_t(z + 2^{-j}x) - H_j(z)`. -/
theorem labelMet_dMet (S : Setup K P) (ξ : ℝ) (z : Space d) (j : ℕ) (t : ℝ≥0) (ω : Ω) (Φ : C(Space d, ℝ))
    (h : ∀ x, S.sharp t ω (z + (2 : ℝ) ^ (-(j : ℝ)) • x) = Φ x + S.H 0 j z ω) :
    labelMet ξ (S.kap ξ t) (S.levels ω) (S.dMet ξ t ω) z j = smulMet (toPos (S.a ξ (t - j)))⁻¹ (pathMet ξ Φ) := by
  have e : ∀ x, S.sharp t ω (z + ((twoPow (-(j : ℝ)) : PosReal) : ℝ) • x) = (Φ + ContinuousMap.const (Space d) (S.H 0 j z ω) : C(Space d, ℝ)) x := h
  rw [labelMet, Setup.dMet, Nor.affMet_smulMet, Apx.affMet_pathMet ξ _ _ _ _ z e, pathMet_add_const, Nor.smulMet_smulMet, unitAt, Setup.kap]
  congr 1
  change (twoPow (-(j : ℝ)) * (toPos (S.a ξ (t - j)) * (toPos (S.a ξ t))⁻¹) * expPos (ξ * S.H 0 j z ω))⁻¹ * (toPos (S.a ξ t))⁻¹ * twoPow (-(j : ℝ)) * expPos (ξ * S.H 0 j z ω) = _
  generalize twoPow (-(j : ℝ)) = A; generalize toPos (S.a ξ (t - j)) = B; generalize toPos (S.a ξ t) = C; generalize expPos (ξ * S.H 0 j z ω) = E
  simp only [mul_inv, inv_inv]
  calc A⁻¹ * (B⁻¹ * C) * E⁻¹ * C⁻¹ * A * E = (A⁻¹ * A) * (C * C⁻¹) * (E⁻¹ * E) * B⁻¹ := by ac_rfl
    _ = B⁻¹ := by simp

/-- The label `(z,j)` is the band field plus `g_j`. -/
theorem label_eq_bf (hd : 3 ≤ d) (S : Setup K P) (b : ℕ) (z : Space d) (j : ℕ) (t : ℝ≥0) (hjt : (j : ℝ≥0) ≤ t) :
    ∀ᵐ ω ∂P, (∀ l : ℕ, ∀ x, labelEta (S.levels ω) z j l x = bf S (j - b) j z l x ω + S.coarseIncr b z j ω x) ∧
      ∀ x, S.sharp t ω (z + (2 : ℝ) ^ (-(j : ℝ)) • x) = (bf S (j - b) j z (t - j : ℝ≥0) x ω + S.coarseIncr b z j ω x) + S.H 0 j z ω := by
  have h1 : ∀ᵐ ω ∂P, ∀ l : ℕ, ∀ k : ℕ, (k : ℝ≥0) ≤ ((j + l : ℕ) : ℝ≥0) → ∀ x : Space d,
      S.H 0 ((j + l : ℕ) : ℝ≥0) x ω = S.H 0 k x ω + S.H k ((j + l : ℕ) : ℝ≥0) x ω :=
    ae_all_iff.2 fun l => ae_band_split hd S _
  have hsub : ((t - j : ℝ≥0) : ℝ) = t - j := by rw [NNReal.coe_sub hjt, NNReal.coe_natCast]
  filter_upwards [h1, ae_band_split hd S t] with ω h1 h2
  have h3 := h1 0 (j - b) (Nat.cast_le.2 (by omega)) z
  rw [NNReal.coe_natCast, add_zero] at h3
  constructor
  · intro l x
    have h4 := h1 l (j - b) (Nat.cast_le.2 (by omega)) (z + (2 : ℝ) ^ (-(j : ℝ)) • x)
    rw [NNReal.coe_natCast, Nat.cast_add] at h4
    simp only [labelEta, Setup.levels, bf, Setup.coarseIncr, Nat.cast_add]
    rw [h4, h3]; ring
  · intro x
    have h4 := h2 (j - b) ((Nat.cast_le.2 (Nat.sub_le j b)).trans hjt) (z + (2 : ℝ) ^ (-(j : ℝ)) • x)
    simp only [Setup.sharp_apply, bf, Setup.coarseIncr]
    rw [hsub, add_sub_cancel, h4, h3]; ring

/-- The band field is the field of the label `(0,b)` in the setup of the scaled noise. -/
theorem bf_eq_label (S : Setup K P) {b c j : ℕ} (hcb : c + b = j) (z : Space d) (t : ℝ≥0) (hjt : (j : ℝ≥0) ≤ t) :
    ∃ S' : Setup K P, ∀ᵐ ω ∂P, labelEta (S'.levels ω) 0 b = (fun (l : ℕ) x => bf S c j z l x ω) ∧
      ∀ x, S'.sharp (t - c) ω (0 + (2 : ℝ) ^ (-(b : ℝ)) • x) = bf S c j z (t - j : ℝ≥0) x ω + S'.H 0 b 0 ω := by
  obtain ⟨S', -, hS'⟩ := Occ.exists_scaled S c z
  have h1 : ∀ᵐ ω ∂P, ∀ l : ℕ, ∀ y, S.H (c + 0) (c + (l : ℝ)) (Occ.aff z ((2 : ℝ) ^ (-(c : ℝ))) y) ω = S'.H 0 l y ω :=
    ae_all_iff.2 fun l => hS' 0 l l.cast_nonneg
  have hct : (c : ℝ≥0) ≤ t := (Nat.cast_le.2 (by omega)).trans hjt
  have hsub : ((t - j : ℝ≥0) : ℝ) = t - j := by rw [NNReal.coe_sub hjt, NNReal.coe_natCast]
  have hsub' : ((t - c : ℝ≥0) : ℝ) = t - c := by rw [NNReal.coe_sub hct, NNReal.coe_natCast]
  have hj : (j : ℝ) = c + b := by rw [← hcb, Nat.cast_add]
  have hx : ∀ x : Space d, Occ.aff z ((2 : ℝ) ^ (-(c : ℝ))) (0 + (2 : ℝ) ^ (-(b : ℝ)) • x) = z + (2 : ℝ) ^ (-(j : ℝ)) • x := fun x => by
    rw [Occ.aff, zero_add, smul_smul, ← Real.rpow_add two_pos, hj, neg_add]
  have h0 : Occ.aff z ((2 : ℝ) ^ (-(c : ℝ))) (0 : Space d) = z := by rw [Occ.aff, smul_zero, add_zero]
  refine ⟨S', ?_⟩
  filter_upwards [h1, hS' 0 ((t - c : ℝ≥0) : ℝ) (t - c : ℝ≥0).2] with ω h1 h2
  have h3 := h1 b 0
  rw [h0, add_zero, ← hj] at h3
  constructor
  · funext l x
    have h4 := h1 (b + l) (0 + (2 : ℝ) ^ (-(b : ℝ)) • x)
    rw [hx, add_zero, Nat.cast_add, ← add_assoc, ← hj] at h4
    simp only [labelEta, Setup.levels, bf, Nat.cast_add]
    rw [← h4, ← h3]
  · intro x
    have h4 := h2 (0 + (2 : ℝ) ^ (-(b : ℝ)) • x)
    rw [hx, add_zero, hsub', add_sub_cancel] at h4
    rw [Setup.sharp_apply, hsub', ← h3, bf, hsub, add_sub_cancel, h4]
    ring

/-- The outcomes for which the band field is `Λ`-certified. -/
def good (S : Setup K P) (ξ : ℝ) {c j : ℕ} (h : c ≤ j) (z : Space d) (t : ℝ≥0) (L : ℕ) : Set Ω :=
  {ω | Certified ξ (charge K ξ) L ((⌊t⌋₊ - j : ℕ) : ℕ∞) (fun (l : ℕ) x => bf S c j z l x ω)
    (smulMet (toPos (S.a ξ (t - j)))⁻¹ (pathMet ξ (bfC S h z (t - j) ω))) (smulMet (toPos (S.a ξ (t - j)))⁻¹ (pathMet ξ (bfC S h z (t - j) ω)))}

theorem good_prob (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    ∃ L : ℕ, ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {b c j : ℕ} (hcj : c ≤ j) (_ : c + b = j) (z : Space d)
      (t : ℝ≥0), ((j + L : ℕ) : ℝ≥0) ≤ t → P (good S ξ hcj z t L)ᶜ ≤ ENNReal.ofReal p := by
  obtain ⟨Λ, -, hΛ⟩ := Apx.part_a.{u} hd K hξ hq
  refine ⟨Λ p, fun {Ω _ P} S {b c j} hcj hcb z t ht => ?_⟩
  have hjt : (j : ℝ≥0) ≤ t := (Nat.cast_le.2 (Nat.le_add_right _ _)).trans ht
  obtain ⟨S', hS'⟩ := bf_eq_label S hcb z t hjt
  have ht' : ((b + Λ p : ℕ) : ℝ≥0) ≤ t - c := by
    refine le_tsub_of_add_le_left (le_trans ?_ ht)
    rw [← Nat.cast_add]; exact Nat.cast_le.2 (by omega)
  refine le_trans (measure_mono_ae ?_) (hΛ p hp S' 0 b (t - c) ht')
  filter_upwards [hS'] with ω hω h
  intro hcert
  refine h ?_
  have h1 := (CertifiedM.certified hcert)
  have e1 : (t - c : ℝ≥0) - b = t - j := by rw [tsub_tsub, ← Nat.cast_add, hcb]
  have e2 : ⌊(t - c : ℝ≥0)⌋₊ - b = ⌊t⌋₊ - j := by rw [Nat.floor_sub_natCast]; omega
  rw [hω.1, labelMet_dMet S' ξ 0 b (t - c) ω (bfC S hcj z (t - j) ω) hω.2, e1, e2, S'.a_eq S ξ _] at h1
  exact h1

end NonposCharge.Proofs.Cor
