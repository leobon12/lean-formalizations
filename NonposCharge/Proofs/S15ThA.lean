import NonposCharge.Proofs.S15Ato
import NonposCharge.Proofs.S15AtoQua
import NonposCharge.Proofs.S15EpiCross
import NonposCharge.Proofs.S15Exp
import NonposCharge.Proofs.S15Ker
import NonposCharge.Proofs.S15Med
import NonposCharge.Proofs.S15Pin
import NonposCharge.Proofs.S15PinLev
import NonposCharge.Proofs.S15Sca
import NonposCharge.Proofs.S16Mai

/-!
# Theorem A (`thm:A`, Theorem 15.23)

`NonposCharge.Proofs.TheoremA` has all clauses of Theorem A of the paper, in the order of the paper.
The clauses are the theorems `S15ThA.thmA_*`; they hold for EVERY normalized assignment, as Theorem B needs them.

| clause | from |
|---|---|
| limit, solid targets, charge of the paper = charge of the text | `median_exponents` |
| independence of `K`, `p`, `ρ` | `median_exponents`, `charge_kernel` |
| existence | `Mai16.exists_contactLimit`, `normalizer_ratio`, `IsStrongExpMetric.exists_scale` |
| other strong assignments, uniqueness | `main_unique`, (A3), `weyl_scale` |
| convergence in `LSC` | `pinned_convergence`, `normalizer_ratio`, `tendstoInProb_scale_lsc` |
| convergence of crossings, balls, cubes | `crossing_convergence`, `normalizer_ratio`, `tendstoInProb_scale` |
| law of the crossing | `crossing_pos_finite`, `crossing_no_atom`, `crossing_unique_quantile` |
| `𝔞_{λε}/𝔞_ε` | `normalizer_ratio`, `main_convergence` (second part) |
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox)
open HigherDimLQGMetric.DGZ
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

universe u

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}

namespace S15ThA

/-! ## The charge -/

theorem tendsto_aeps (hd : 3 ≤ d) (S : Setup K P) (pin : Pinning d) {ρ ξ : ℝ} (hρ : 0 < ρ) (hξ : 0 < ξ) :
    Tendsto (fun ε : ℝ => Real.log (S.aeps pin ρ ξ ε) / Real.log (1 / ε)) (𝓝[>] 0) (𝓝 (ξ * charge K ξ - 1)) :=
  (median_exponents hd hξ S pin).2 ρ (2 * ρ) hρ (by linarith)

/-- The charge (1.2) of the paper is the charge of Definition 1.4 of the text. -/
theorem charge_eq (hd : 3 ≤ d) (S : Setup K P) (pin : Pinning d) {ρ ξ : ℝ} (hρ : 0 < ρ) (hξ : 0 < ξ) :
    S.charge pin ρ ξ = charge K ξ := by
  rw [Setup.charge, (tendsto_aeps hd S pin hρ hξ).limsup_eq]
  field_simp
  ring

theorem thmA_limit (hd : 3 ≤ d) (S : Setup K P) (pin : Pinning d) {ρ ξ : ℝ} (hρ : 0 < ρ) (_hρ' : ρ < 1 / (100 * √d)) (hξ : 0 < ξ) :
    Tendsto (fun ε : ℝ => Real.log (S.aeps pin ρ ξ ε) / Real.log (1 / ε)) (𝓝[>] 0) (𝓝 (ξ * S.charge pin ρ ξ - 1)) := by
  rw [charge_eq hd S pin hρ hξ]; exact tendsto_aeps hd S pin hρ hξ

theorem thmA_kernel (hd : 3 ≤ d) {K' : NoiseKernel d} {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} (S : Setup K P) (S' : Setup K' P')
    (pin pin' : Pinning d) {ρ ρ' ξ : ℝ} (hρ : 0 < ρ) (_hρ1 : ρ < 1 / (100 * √d)) (hρ' : 0 < ρ') (_hρ1' : ρ' < 1 / (100 * √d)) (hξ : 0 < ξ) :
    S'.charge pin' ρ' ξ = S.charge pin ρ ξ := by
  rw [charge_eq hd S pin hρ hξ, charge_eq hd S' pin' hρ' hξ, charge_kernel hd K K' hξ]

theorem thmA_targets (hd : 3 ≤ d) (S : Setup K P) (pin : Pinning d) {ρ ξ : ℝ} (hρ : 0 < ρ) (_hρ' : ρ < 1 / (100 * √d)) (hξ : 0 < ξ)
    {A B : Set (Space d)} (hA : IsSolid A) (hB : IsSolid B) (hAB : Disjoint A B) :
    Tendsto (fun ε : ℝ => Real.log (S.medDist pin ξ ε A B) / Real.log (1 / ε)) (𝓝[>] 0) (𝓝 (ξ * S.charge pin ρ ξ - 1)) := by
  rw [charge_eq hd S pin hρ hξ]; exact (median_exponents hd hξ S pin).1 A B hA hB hAB

/-! ## Uniqueness -/

/-- For every strong assignment `E` and every other one `D`, on all probability spaces: `E_{η+f} = c D_{η+f}` for all `f` simultaneously. -/
theorem scalar_all (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {D E : Distribution d → LSCMetric (Space d)}
    (hD : IsStrongExpMetric ξ (charge K ξ) D) (hE : IsStrongExpMetric ξ (charge K ξ) E) :
    ∃ c : ℝ, 0 < c ∧ ∀ {Ω₁ : Type} [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁] (η : Ω₁ → Distribution d),
      IsLGFPlusCont η P₁ → ∀ᵐ ω ∂P₁, ∀ (f : C(Space d, ℝ)) (x y : Space d),
        E (addFun (η ω) f) (x, y) = ENNReal.ofReal c * D (addFun (η ω) f) (x, y) := by
  obtain ⟨c, hc, h⟩ := main_unique hd K hξ hq D E hD hE
  refine ⟨c, hc, fun P₁ _ η hη => ?_⟩
  filter_upwards [h P₁ η hη, hD.weyl P₁ η hη, hE.weyl P₁ η hη] with ω h1 h2 h3 f x y
  rw [h2 f x y, h3 f x y]
  exact weyl_scale hc (fun p => h1 p.1 p.2) _ _

theorem thmA_scalar (hd : 3 ≤ d) (S : Setup K P) (pin : Pinning d) {ρ ξ : ℝ} (hρ : 0 < ρ) (_hρ' : ρ < 1 / (100 * √d)) (hξ : 0 < ξ)
    (hq : S.charge pin ρ ξ ≤ 0) {D E : Distribution d → LSCMetric (Space d)} (hD : S.IsNormalizedAssignment pin ρ ξ D)
    (hE : IsStrongExpMetric ξ (S.charge pin ρ ξ) E) :
    ∃ c : ℝ, 0 < c ∧ ∀ {Ω₁ : Type} [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁] (η : Ω₁ → Distribution d),
      IsLGFPlusCont η P₁ → ∀ᵐ ω ∂P₁, ∀ (f : C(Space d, ℝ)) (x y : Space d),
        E (addFun (η ω) f) (x, y) = ENNReal.ofReal c * D (addFun (η ω) f) (x, y) := by
  have h1 := hD.strong
  rw [charge_eq hd S pin hρ hξ] at hq h1 hE
  exact scalar_all hd K hξ hq h1 hE

theorem thmA_normalized_setup (hd : 3 ≤ d) {K' : NoiseKernel d} {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} (S : Setup K P)
    (S' : Setup K' P') (pin : Pinning d) {ρ ξ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / (100 * √d)) (hξ : 0 < ξ)
    {D : Distribution d → LSCMetric (Space d)} (hD : S.IsNormalizedAssignment pin ρ ξ D) : S'.IsNormalizedAssignment pin ρ ξ D := by
  refine ⟨?_, ?_⟩
  · rw [thmA_kernel hd S S' pin pin hρ hρ' hρ hρ' hξ]; exact hD.strong
  · rw [← Setup.median_eq hd S S' pin hD.strong.measurable]; exact hD.median

omit [NeZero d] in
/-- The value of `M = Med D_{h^p}(C_ρ,S_{2ρ})` for a multiple. -/
theorem lowerMed_crossT_scale {F G : Ω → LSCMetric (Space d)} {c : ℝ} (hc : 0 < c) (h : ∀ᵐ ω ∂P, ∀ p, F ω p = ENNReal.ofReal c * G ω p) (a b : ℝ) :
    lowerMed P (fun ω => crossT (F ω) a b) = ENNReal.ofReal c * lowerMed P (fun ω => crossT (G ω) a b) := by
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
  rw [← lowerMed_mul hc0 ENNReal.ofReal_ne_top]
  refine lowerMed_congr ?_
  filter_upwards [h] with ω hω
  simp only [crossT]
  rw [← setDist_mul _ hc0 ENNReal.ofReal_ne_top]
  exact congrArg (fun F => setDist F _ _) (funext hω)

/-- Almost sure equality on spaces in `Type` gives almost sure equality for the pinned field of every setup. -/
theorem scalar_hp (hd : 3 ≤ d) (S : Setup K P) (pin : Pinning d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {D E : Distribution d → LSCMetric (Space d)}
    (hD : IsStrongExpMetric ξ (charge K ξ) D) (hE : IsStrongExpMetric ξ (charge K ξ) E) :
    ∃ c : ℝ, 0 < c ∧ ∀ᵐ ω ∂P, ∀ p, E (S.hp pin ω) p = ENNReal.ofReal c * D (S.hp pin ω) p := by
  obtain ⟨c, hc, h⟩ := main_unique hd K hξ hq D E hD hE
  have := S.isProbabilityMeasure
  refine ⟨c, hc, ?_⟩
  have h1 := IsLGFPlusCont.of_type hd K (fun g => ∀ x y : Space d, E g (x, y) = ENNReal.ofReal c * D g (x, y)) h P (S.hp pin) (S.isLGFPlusCont_hp pin)
  filter_upwards [h1] with ω hω p
  exact hω p.1 p.2

theorem thmA_unique (hd : 3 ≤ d) (S : Setup K P) (pin : Pinning d) {ρ ξ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / (100 * √d)) (hξ : 0 < ξ)
    (hq : S.charge pin ρ ξ ≤ 0) {D E : Distribution d → LSCMetric (Space d)} (hD : S.IsNormalizedAssignment pin ρ ξ D)
    (hE : S.IsNormalizedAssignment pin ρ ξ E) {Ω₁ : Type} [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁]
    (η : Ω₁ → Distribution d) (hη : IsLGFPlusCont η P₁) : ∀ᵐ ω ∂P₁, E (η ω) = D (η ω) := by
  obtain ⟨c, hc, h⟩ := thmA_scalar hd S pin hρ hρ' hξ hq hD hE.strong
  have h0 : ∀ g : Distribution d, addFun g 0 = g := fun g => by rw [addFun, ofCont_zero, add_zero]
  have := S.isProbabilityMeasure
  have h1 : ∀ᵐ ω ∂P, ∀ x y : Space d, E (S.hp pin ω) (x, y) = ENNReal.ofReal c * D (S.hp pin ω) (x, y) :=
    IsLGFPlusCont.of_type hd K (fun g => ∀ x y : Space d, E g (x, y) = ENNReal.ofReal c * D g (x, y))
      (fun P₂ _ η₂ hη₂ => by filter_upwards [h P₂ η₂ hη₂] with ω hω x y; simpa only [h0] using hω 0 x y) P (S.hp pin) (S.isLGFPlusCont_hp pin)
  have h2 := lowerMed_crossT_scale hc (h1.mono fun ω hω p => hω p.1 p.2) ρ (2 * ρ)
  rw [hD.median, hE.median, mul_one] at h2
  filter_upwards [h P₁ η hη] with ω hω
  refine Subtype.ext (funext fun p => ?_)
  have h3 := hω 0 p.1 p.2
  rw [h0, ← h2, one_mul] at h3
  exact h3

/-! ## Existence and the comparison with the metric of the text -/

theorem thmA_exists (hd : 3 ≤ d) (S : Setup K P) (pin : Pinning d) {ρ ξ : ℝ} (hρ : 0 < ρ) (_hρ' : ρ < 1 / (100 * √d)) (hξ : 0 < ξ)
    (hq : S.charge pin ρ ξ ≤ 0) : ∃ D : Distribution d → LSCMetric (Space d), S.IsNormalizedAssignment pin ρ ξ D := by
  have e := charge_eq hd S pin hρ hξ
  rw [e] at hq
  obtain ⟨D₀, hD₀⟩ := Mai16.exists_contactLimit hd K hξ hq
  obtain ⟨h0, h1, -⟩ := normalizer_ratio hd hξ hD₀ S pin hρ
  have hM := ENNReal.toReal_pos h0.ne' h1.ne
  obtain ⟨E, hE, hE2⟩ := IsStrongExpMetric.exists_scale hD₀.1.1 (inv_pos.2 hM)
  refine ⟨E, by rw [e]; exact hE, ?_⟩
  rw [lowerMed_crossT_scale (inv_pos.2 hM) (ae_of_all _ fun ω p => hE2 (S.hp pin ω) p) ρ (2 * ρ), ENNReal.ofReal_inv_of_pos hM, ENNReal.ofReal_toReal h1.ne]
  exact ENNReal.inv_mul_cancel h0.ne' h1.ne

/-- Every normalized assignment is, on `h^p`, the multiple `M^{-1}` of the metric `D₀` of the text, and `𝔞_ε / a_t → M`. -/
theorem compare (hd : 3 ≤ d) (S : Setup K P) (pin : Pinning d) {ρ ξ : ℝ} (hρ : 0 < ρ) (hξ : 0 < ξ) (hq : S.charge pin ρ ξ ≤ 0)
    {D : Distribution d → LSCMetric (Space d)} (hD : S.IsNormalizedAssignment pin ρ ξ D) :
    ∃ (D₀ : Distribution d → LSCMetric (Space d)) (c : ℝ), IsContactLimit K ξ D₀ ∧ 0 < c ∧
      (∀ᵐ ω ∂P, ∀ p, D (S.hp pin ω) p = ENNReal.ofReal c * D₀ (S.hp pin ω) p) ∧
      Tendsto (fun ε : ℝ => S.a ξ (cutT ε) / S.aeps pin ρ ξ ε) (𝓝[>] 0) (𝓝 c) := by
  have h1 := hD.strong
  rw [charge_eq hd S pin hρ hξ] at hq h1
  obtain ⟨D₀, hD₀⟩ := Mai16.exists_contactLimit hd K hξ hq
  obtain ⟨c, hc, h2⟩ := scalar_hp hd S pin hξ hq hD₀.1.1 h1
  refine ⟨D₀, c, hD₀, hc, h2, ?_⟩
  obtain ⟨h3, h4, h5⟩ := normalizer_ratio hd hξ hD₀ S pin hρ
  have hM := ENNReal.toReal_pos h3.ne' h4.ne
  have h6 := lowerMed_crossT_scale hc h2 ρ (2 * ρ)
  rw [hD.median] at h6
  have h7 : c = (lowerMed P (fun ω => crossT (D₀ (S.hp pin ω)) ρ (2 * ρ))).toReal⁻¹ := by
    have h8 := congrArg ENNReal.toReal h6
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le, ENNReal.toReal_one] at h8
    exact eq_inv_of_mul_eq_one_left h8.symm
  rw [h7]
  exact (h5.inv₀ hM.ne').congr fun ε => inv_div _ _

/-! ## Convergence -/

/-- `𝔞_ε^{-1} x = (a_t/𝔞_ε) (a_t^{-1} x)`. -/
theorem scale_eq (S : Setup K P) (pin : Pinning d) {ρ ξ : ℝ} (hρ : 0 < ρ) (hξ : 0 < ξ) (ε : ℝ) (x : ℝ≥0∞) :
    ENNReal.ofReal (S.aeps pin ρ ξ ε)⁻¹ * x = ENNReal.ofReal (S.a ξ (cutT ε) / S.aeps pin ρ ξ ε) * (ENNReal.ofReal (S.a ξ (cutT ε))⁻¹ * x) := by
  have h1 := S.a_pos hξ (cutT ε)
  have h2 := S.aeps_pos pin hρ ξ ε
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp

theorem setDist_approxP (S : Setup K P) (pin : Pinning d) {ξ : ℝ} (hξ : 0 < ξ) (ε : ℝ) (ω : Ω) (A B : Set (Space d)) :
    setDist (S.approxP pin ξ ε ω) A B = ENNReal.ofReal (S.a ξ (cutT ε))⁻¹ * setDist (S.distE pin ξ ε ω) A B := by
  rw [← setDist_mul _ (ENNReal.ofReal_pos.2 (inv_pos.2 (S.a_pos hξ _))).ne' ENNReal.ofReal_ne_top]
  rfl

theorem thmA_conv (hd : 3 ≤ d) (S : Setup K P) (pin : Pinning d) {ρ ξ : ℝ} (hρ : 0 < ρ) (_hρ' : ρ < 1 / (100 * √d)) (hξ : 0 < ξ)
    (hq : S.charge pin ρ ξ ≤ 0) {D : Distribution d → LSCMetric (Space d)} (hD : S.IsNormalizedAssignment pin ρ ξ D) :
    TendstoInProb P (fun ε : ℝ => S.scaledE pin ρ ξ ε) (𝓝[>] 0) (fun ω => (D (S.hp pin ω)).toEpigraph) := by
  obtain ⟨D₀, c, hD₀, hc, h1, h2⟩ := compare hd S pin hρ hξ hq hD
  exact tendstoInProb_scale_lsc (pinned_convergence hd hξ hD₀.1 S pin) hc h2 (fun ε ω p => scale_eq S pin hρ hξ ε _) h1

/-- The convergence of a distance of two sets, for the normalizer of the paper. -/
theorem conv_setDist (hd : 3 ≤ d) (S : Setup K P) (pin : Pinning d) {ρ ξ : ℝ} (hρ : 0 < ρ) (hξ : 0 < ξ)
    (hq : S.charge pin ρ ξ ≤ 0) {D : Distribution d → LSCMetric (Space d)} (hD : S.IsNormalizedAssignment pin ρ ξ D) {A B : Set (Space d)}
    (h : ∀ D₀ : Distribution d → LSCMetric (Space d), IsContactLimit K ξ D₀ →
      TendstoInProb P (fun (ε : ℝ) ω => setDist (S.approxP pin ξ ε ω) A B) (𝓝[>] 0) (fun ω => setDist (D₀ (S.hp pin ω)) A B)) :
    TendstoInProb P (fun (ε : ℝ) ω => ENNReal.ofReal (S.aeps pin ρ ξ ε)⁻¹ * setDist (S.distE pin ξ ε ω) A B) (𝓝[>] 0)
      (fun ω => setDist (D (S.hp pin ω)) A B) := by
  obtain ⟨D₀, c, hD₀, hc, h1, h2⟩ := compare hd S pin hρ hξ hq hD
  refine tendstoInProb_scale (h D₀ hD₀) hc h2 (fun ε ω => ?_) ?_
  · rw [setDist_approxP S pin hξ]; exact scale_eq S pin hρ hξ ε _
  · filter_upwards [h1] with ω hω
    rw [← setDist_mul _ (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top]
    exact congrArg (fun F => setDist F _ _) (funext hω)

theorem thmA_conv_annulus (hd : 3 ≤ d) (S : Setup K P) (pin : Pinning d) {ρ ξ : ℝ} (hρ : 0 < ρ) (_hρ' : ρ < 1 / (100 * √d)) (hξ : 0 < ξ)
    (hq : S.charge pin ρ ξ ≤ 0) {D : Distribution d → LSCMetric (Space d)} (hD : S.IsNormalizedAssignment pin ρ ξ D) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) :
    TendstoInProb P (fun (ε : ℝ) ω => ENNReal.ofReal (S.aeps pin ρ ξ ε)⁻¹ * crossT (S.distE pin ξ ε ω) a b) (𝓝[>] 0)
      (fun ω => crossT (D (S.hp pin ω)) a b) :=
  conv_setDist hd S pin hρ hξ hq hD fun _ hD₀ => (crossing_convergence hd hξ hD₀ S pin).1 a b ha hab

theorem thmA_conv_targets (hd : 3 ≤ d) (S : Setup K P) (pin : Pinning d) {ρ ξ : ℝ} (hρ : 0 < ρ) (_hρ' : ρ < 1 / (100 * √d)) (hξ : 0 < ξ)
    (hq : S.charge pin ρ ξ ≤ 0) {D : Distribution d → LSCMetric (Space d)} (hD : S.IsNormalizedAssignment pin ρ ξ D) {A B : Set (Space d)}
    (hA : IsBallOrCube A) (hB : IsBallOrCube B) (hAB : Disjoint A B) :
    TendstoInProb P (fun (ε : ℝ) ω => ENNReal.ofReal (S.aeps pin ρ ξ ε)⁻¹ * setDist (S.distE pin ξ ε ω) A B) (𝓝[>] 0)
      (fun ω => setDist (D (S.hp pin ω)) A B) :=
  conv_setDist hd S pin hρ hξ hq hD fun _ hD₀ => (crossing_convergence hd hξ hD₀ S pin).2 A B hA hB hAB

theorem thmA_crossing_law (hd : 3 ≤ d) (S : Setup K P) (pin : Pinning d) {ρ ξ : ℝ} (_hρ : 0 < ρ) (_hρ' : ρ < 1 / (100 * √d)) (hξ : 0 < ξ)
    (_hq : S.charge pin ρ ξ ≤ 0) {D : Distribution d → LSCMetric (Space d)} (hD : S.IsNormalizedAssignment pin ρ ξ D) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) :
    Measurable (fun ω => crossT (D (S.hp pin ω)) a b) ∧
    (∀ᵐ ω ∂P, 0 < crossT (D (S.hp pin ω)) a b ∧ crossT (D (S.hp pin ω)) a b < ∞) ∧
    (∀ s : ℝ≥0∞, P {ω | crossT (D (S.hp pin ω)) a b = s} = 0) ∧
    ∀ τ : ℝ≥0∞, 0 < τ → τ < 1 → ∃! m : ℝ≥0∞, IsQuantileOf P (fun ω => crossT (D (S.hp pin ω)) a b) τ m :=
  ⟨((measurable_crossT a b).comp hD.strong.measurable).comp (S.measurable_hp pin), (crossing_pos_finite hd hξ hD.strong S pin).1 a b ha hab,
    crossing_no_atom hd hξ hD.strong S pin ha hab, fun _ h0 h1 => crossing_unique_quantile hd hξ hD.strong S pin ha hab h0 h1⟩

/-! ## The normalizer -/

theorem thmA_power (hd : 3 ≤ d) (S : Setup K P) (pin : Pinning d) {ρ ξ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / (100 * √d)) (hξ : 0 < ξ) :
    ∃ o : ℝ → ℝ, Tendsto o (𝓝[>] 0) (𝓝 0) ∧ ∀ ε ∈ Ioo (0 : ℝ) 1, S.aeps pin ρ ξ ε = ε ^ (1 - ξ * S.charge pin ρ ξ + o ε) := by
  refine ⟨fun ε => (ξ * S.charge pin ρ ξ - 1) - Real.log (S.aeps pin ρ ξ ε) / Real.log (1 / ε), ?_, fun ε hε => ?_⟩
  · simpa only [sub_self] using (thmA_limit hd S pin hρ hρ' hξ).const_sub (ξ * S.charge pin ρ ξ - 1)
  · have hl : Real.log ε ≠ 0 := (Real.log_neg hε.1 hε.2).ne
    have ha := S.aeps_pos pin hρ ξ ε
    rw [Real.rpow_def_of_pos hε.1]
    simp only [one_div, Real.log_inv]
    have : Real.log ε * (1 - ξ * S.charge pin ρ ξ + (ξ * S.charge pin ρ ξ - 1 - Real.log (S.aeps pin ρ ξ ε) / -Real.log ε)) =
        Real.log (S.aeps pin ρ ξ ε) := by field_simp; ring
    rw [this, Real.exp_log ha]

theorem tendsto_logb_inv : Tendsto (fun ε : ℝ => Real.logb 2 (1 / ε)) (𝓝[>] 0) atTop := by
  have h : Tendsto (fun ε : ℝ => 1 / ε) (𝓝[>] 0) atTop := by simpa only [one_div] using tendsto_inv_nhdsGT_zero (𝕜 := ℝ)
  exact (Real.tendsto_logb_atTop one_lt_two).comp h

theorem thmA_ratio (hd : 3 ≤ d) (S : Setup K P) (pin : Pinning d) {ρ ξ : ℝ} (hρ : 0 < ρ) (_hρ' : ρ < 1 / (100 * √d)) (hξ : 0 < ξ)
    (hq : S.charge pin ρ ξ ≤ 0) {l : ℝ} (hl : 0 < l) :
    Tendsto (fun ε : ℝ => S.aeps pin ρ ξ (l * ε) / S.aeps pin ρ ξ ε) (𝓝[>] 0) (𝓝 (l ^ (1 - ξ * S.charge pin ρ ξ))) := by
  have e := charge_eq hd S pin hρ hξ
  rw [e] at hq ⊢
  obtain ⟨D₀, hD₀⟩ := Mai16.exists_contactLimit hd K hξ hq
  obtain ⟨h3, h4, h5⟩ := normalizer_ratio hd hξ hD₀ S pin hρ
  have hM := ENNReal.toReal_pos h3.ne' h4.ne
  set M := (lowerMed P (fun ω => crossT (D₀ (S.hp pin ω)) ρ (2 * ρ))).toReal
  obtain ⟨Ω₀, _, P₀, ⟨S₀⟩⟩ := Setup.exists_probabilitySpace (d := d) (by omega) K
  have h6 := ((main_convergence hd K hξ hq).2 S₀ (-Real.logb 2 l)).comp tendsto_logb_inv
  have hle : Tendsto (fun ε : ℝ => l * ε) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun ε : ℝ => l * ε) (𝓝 0) (𝓝 (l * 0)) := (continuous_const_mul l).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact mul_pos hl hε
  have h7 := ((h5.comp hle).mul h6).mul (h5.inv₀ hM.ne')
  have h8 : M * (2 : ℝ) ^ (-(1 - ξ * charge K ξ) * -Real.logb 2 l) * M⁻¹ = l ^ (1 - ξ * charge K ξ) := by
    rw [mul_comm M, mul_assoc, mul_inv_cancel₀ hM.ne', mul_one, show -(1 - ξ * charge K ξ) * -Real.logb 2 l = Real.logb 2 l * (1 - ξ * charge K ξ) by ring,
      Real.rpow_mul two_pos.le, Real.rpow_logb two_pos (by norm_num) hl]
  rw [h8] at h7
  refine h7.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε : 0 < ε := hε
  have h9 : cutT (l * ε) = (Real.logb 2 (1 / ε) + -Real.logb 2 l).toNNReal := by
    rw [cutT, one_div, one_div, Real.logb_inv, Real.logb_inv, Real.logb_mul hl.ne' hε.ne']
    congr 1; ring
  have ha1 := S₀.a_pos hξ (cutT (l * ε))
  have ha2 := S₀.a_pos hξ (cutT ε)
  have ha3 := S.aeps_pos pin hρ ξ ε
  simp only [Function.comp_apply]
  rw [← h9, S.a_eq S₀, S.a_eq S₀, show (Real.logb 2 (1 / ε)).toNNReal = cutT ε from rfl]
  field_simp

end S15ThA

open S15ThA

/-! ## Theorem A -/

/-- **Theorem A** of the paper, all clauses. -/
theorem TheoremA (hd : 3 ≤ d) (S : Setup K P) (pin : Pinning d) {ρ ξ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / (100 * √d)) (hξ : 0 < ξ) :
    -- the limsup in (1.2) is a limit
    Tendsto (fun ε : ℝ => Real.log (S.aeps pin ρ ξ ε) / Real.log (1 / ε)) (𝓝[>] 0) (𝓝 (ξ * S.charge pin ρ ξ - 1)) ∧
    -- unchanged by the choice of `K`
    (∀ (K' : NoiseKernel d) {Ω' : Type u} [MeasurableSpace Ω'] {P' : Measure Ω'} (S' : Setup K' P'),
      S'.charge pin ρ ξ = S.charge pin ρ ξ) ∧
    -- unchanged if the crossing is replaced by the distance between fixed disjoint solid targets
    (∀ A B : Set (Space d), IsSolid A → IsSolid B → Disjoint A B →
      Tendsto (fun ε : ℝ => Real.log (S.medDist pin ξ ε A B) / Real.log (1 / ε)) (𝓝[>] 0) (𝓝 (ξ * S.charge pin ρ ξ - 1))) ∧
    -- suppose `q ≤ 0`
    (S.charge pin ρ ξ ≤ 0 →
      -- there is a normalized strong assignment
      ∃ D : Distribution d → LSCMetric (Space d), S.IsNormalizedAssignment pin ρ ξ D ∧
        -- it is the same for all kernels and probability spaces
        (∀ (K' : NoiseKernel d) {Ω' : Type u} [MeasurableSpace Ω'] {P' : Measure Ω'} (S' : Setup K' P'),
          S'.IsNormalizedAssignment pin ρ ξ D) ∧
        -- unique up to almost sure equality on admissible inputs
        (∀ E : Distribution d → LSCMetric (Space d), S.IsNormalizedAssignment pin ρ ξ E →
          ∀ {Ω₁ : Type} [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁] (η : Ω₁ → Distribution d),
            IsLGFPlusCont η P₁ → ∀ᵐ ω ∂P₁, E (η ω) = D (η ω)) ∧
        -- every other strong assignment is a deterministic multiple, simultaneously for all `f`
        (∀ E : Distribution d → LSCMetric (Space d), IsStrongExpMetric ξ (S.charge pin ρ ξ) E →
          ∃ c : ℝ, 0 < c ∧ ∀ {Ω₁ : Type} [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁] (η : Ω₁ → Distribution d),
            IsLGFPlusCont η P₁ → ∀ᵐ ω ∂P₁, ∀ (f : C(Space d, ℝ)) (x y : Space d),
              E (addFun (η ω) f) (x, y) = ENNReal.ofReal c * D (addFun (η ω) f) (x, y)) ∧
        -- `𝔞_ε^{-1} D_h^ε → D_h` in probability
        TendstoInProb P (fun ε : ℝ => S.scaledE pin ρ ξ ε) (𝓝[>] 0) (fun ω => (D (S.hp pin ω)).toEpigraph) ∧
        -- `𝔞_ε^{-1} T(D_h^ε) → T(D_h)` in probability
        TendstoInProb P (fun (ε : ℝ) ω => ENNReal.ofReal (S.aeps pin ρ ξ ε)⁻¹ * crossT (S.distE pin ξ ε ω) ρ (2 * ρ)) (𝓝[>] 0)
          (fun ω => crossT (D (S.hp pin ω)) ρ (2 * ρ)) ∧
        -- the same for every fixed concentric cubical annulus, with the same denominator
        (∀ a b : ℝ, 0 < a → a < b →
          TendstoInProb P (fun (ε : ℝ) ω => ENNReal.ofReal (S.aeps pin ρ ξ ε)⁻¹ * crossT (S.distE pin ξ ε ω) a b) (𝓝[>] 0)
            (fun ω => crossT (D (S.hp pin ω)) a b)) ∧
        -- the limiting crossing is positive and finite with atomless law and unique median (and other quantiles)
        (∀ a b : ℝ, 0 < a → a < b →
          Measurable (fun ω => crossT (D (S.hp pin ω)) a b) ∧
          (∀ᵐ ω ∂P, 0 < crossT (D (S.hp pin ω)) a b ∧ crossT (D (S.hp pin ω)) a b < ∞) ∧
          (∀ s : ℝ≥0∞, P {ω | crossT (D (S.hp pin ω)) a b = s} = 0) ∧
          ∀ τ : ℝ≥0∞, 0 < τ → τ < 1 → ∃! m : ℝ≥0∞, IsQuantileOf P (fun ω => crossT (D (S.hp pin ω)) a b) τ m) ∧
        -- fixed disjoint closed balls or cubes
        (∀ A B : Set (Space d), IsBallOrCube A → IsBallOrCube B → Disjoint A B →
          TendstoInProb P (fun (ε : ℝ) ω => ENNReal.ofReal (S.aeps pin ρ ξ ε)⁻¹ * setDist (S.distE pin ξ ε ω) A B) (𝓝[>] 0)
            (fun ω => setDist (D (S.hp pin ω)) A B)) ∧
        -- `𝔞_ε = ε^{1-ξq+o(1)}`
        (∃ o : ℝ → ℝ, Tendsto o (𝓝[>] 0) (𝓝 0) ∧
          ∀ ε ∈ Ioo (0 : ℝ) 1, S.aeps pin ρ ξ ε = ε ^ (1 - ξ * S.charge pin ρ ξ + o ε)) ∧
        -- `𝔞_{λε} / 𝔞_ε → λ^{1-ξq}`
        ∀ l : ℝ, 0 < l →
          Tendsto (fun ε : ℝ => S.aeps pin ρ ξ (l * ε) / S.aeps pin ρ ξ ε) (𝓝[>] 0) (𝓝 (l ^ (1 - ξ * S.charge pin ρ ξ)))) := by
  refine ⟨thmA_limit hd S pin hρ hρ' hξ, fun K' Ω' _ P' S' => thmA_kernel hd S S' pin pin hρ hρ' hρ hρ' hξ,
    fun A B hA hB hAB => thmA_targets hd S pin hρ hρ' hξ hA hB hAB, fun hq => ?_⟩
  obtain ⟨D, hD⟩ := thmA_exists hd S pin hρ hρ' hξ hq
  exact ⟨D, hD, fun K' Ω' _ P' S' => thmA_normalized_setup hd S S' pin hρ hρ' hξ hD,
    fun E hE Ω₁ _ P₁ _ η hη => thmA_unique hd S pin hρ hρ' hξ hq hD hE P₁ η hη,
    fun E hE => thmA_scalar hd S pin hρ hρ' hξ hq hD hE,
    thmA_conv hd S pin hρ hρ' hξ hq hD,
    thmA_conv_annulus hd S pin hρ hρ' hξ hq hD hρ (by linarith),
    fun a b ha hab => thmA_conv_annulus hd S pin hρ hρ' hξ hq hD ha hab,
    fun a b ha hab => thmA_crossing_law hd S pin hρ hρ' hξ hq hD ha hab,
    fun A B hA hB hAB => thmA_conv_targets hd S pin hρ hρ' hξ hq hD hA hB hAB,
    thmA_power hd S pin hρ hρ' hξ,
    fun l hl => thmA_ratio hd S pin hρ hρ' hξ hq hl⟩

end NonposCharge.Proofs
