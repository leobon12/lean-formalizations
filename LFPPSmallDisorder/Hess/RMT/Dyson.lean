import LFPPSmallDisorder.Hess.RMT.Stein
import LFPPSmallDisorder.Hess.RMT.Variance
import LFPPSmallDisorder.Hess.Edge
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Probability.Moments.Variance

/-!
# H5b / HR4 — exchangeability and the approximate Dyson equation (`HESS:RM4`)

Packet P-LS-H5b (ruling LS14) of `planning/PACKETS-LS.md` (LS-HESS §5 RM4, §9 HR4; blueprint `blueprint/LS-HESS.md` §5.2).
Setting: `A(ζ) = blockA m M σ t (goeBlocks m M ζ) = σ W − t L ⊗ I_m` on `Fin M × Fin m` (`n = m M`), `ζ ∼ stdCoord`,
`G = resolvGOE m M σ t z ζ = (z − A)⁻¹`, `η = Im z > 0`.

* **RM4#exchangeability** `integral_blockTr_eq`: `E g_j` does not depend on `j` (`g_j = m⁻¹ Σ_b G_{(j,b),(j,b)}`): the site
  rotation `ζ ↦ ζ ∘ (finRotate M × id)` preserves `stdCoord` (`measurePreserving_comp_siteShift`) and conjugates `A` by a
  permutation (`blockA_goeBlocks_comp_siteShift`, `cycleLap_finRotate`).
* **RM4#trace-identities** (`Ω = resolv ((−t) • lapKron m M) w = (w + tL)⁻¹ ⊗ I`): `resolv_neg_smul_lapKron`,
  `trace_resolv_neg_smul_lapKron` (`n⁻¹ tr Ω = R(w)` = H1's `RresC M t w`), `zeroModeQ_mul_resolv` (`Q Ω = w⁻¹ Q` for the
  zero-mode weight `Q = n⁻¹ 𝟙𝟙ᵀ ⊗ I`, via `allOnes_mul_resolv_neg_smul_cycleLap`), `trace_zeroModeQ`.
* **RM4#error-bound**: `dyson_identity` (`(w + tL ⊗ I) E G = I + E₁`, `w = z − σ² s`, from H5a's Stein identity),
  `norm_trace_mul_dysonErr_le` (entrywise bound on `tr(B E₁)`), `integral_norm_blockTr_sub_le_of` (`E|g_j − s| ≤ 2σ/(mη²)`
  from the variance bound HR3 `VarBlockTrStmt` and exchangeability).
* **RM4** `approx_dyson`: `Im w ≥ η`, `|s − R(w)| ≤ ε_m`, `|ω − 1/w| ≤ ε_m` with `s = dysonS`, `ω = dysonOmega` and
  `ε_m = dysonRate m M σ η = σ²√M (2σ/(mη⁴) + 1/(√m η³))`. `approx_dyson_of` is the same from the HR3 statement form
  `VarBlockTrStmt` as a hypothesis; it is discharged by H5a's `variance_blockTrace_le_form` (`varBlockTrStmt_holds`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Finset

/-- Kronecker product of matrices (local notation; `⊗ₖ` is taken by `ProbabilityTheory`). -/
local infixl:100 " ⊗ᵐ " => Matrix.kroneckerMap (· * ·)

namespace LFPPSmallDisorder

/-! ### Exchangeability (`HESS:RM4#exchangeability`) -/

section Exchange

variable {m M : ℕ}

/-- The cyclic shift of the sites on the Gaussian coordinates. -/
def siteShiftCoord (m M : ℕ) : Fin M × Fin m × Fin m ≃ Fin M × Fin m × Fin m :=
  (finRotate M).prodCongr (Equiv.refl _)

/-- The cyclic shift of the sites on the matrix index. -/
def siteShiftIdx (m M : ℕ) : Fin M × Fin m ≃ Fin M × Fin m :=
  (finRotate M).prodCongr (Equiv.refl _)

theorem cycleLap_finRotate (i j : Fin M) :
    cycleLap M (finRotate M i) (finRotate M j) = cycleLap M i j := by
  simp only [cycleLap, Matrix.of_apply, (finRotate M).injective.eq_iff]

theorem goeBlocks_comp_siteShift (ζ : Fin M × Fin m × Fin m → ℝ) :
    goeBlocks m M (ζ ∘ siteShiftCoord m M) = fun j => goeBlocks m M ζ (finRotate M j) := by
  funext j; ext a b
  simp [goeBlocks, siteShiftCoord]

theorem blockA_goeBlocks_comp_siteShift (σ t : ℝ) (ζ : Fin M × Fin m × Fin m → ℝ) :
    blockA m M σ t (goeBlocks m M (ζ ∘ siteShiftCoord m M))
      = (blockA m M σ t (goeBlocks m M ζ)).submatrix (siteShiftIdx m M) (siteShiftIdx m M) := by
  rw [goeBlocks_comp_siteShift]
  ext x y
  simp only [blockA, Matrix.of_apply, Matrix.submatrix_apply, siteShiftIdx, Equiv.prodCongr_apply,
    Prod.map, Equiv.refl_apply, (finRotate M).injective.eq_iff, cycleLap_finRotate]

theorem resolv_submatrix_equiv {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (e : ι ≃ ι)
    (z : ℂ) : resolv (A.submatrix e e) z = (resolv A z).submatrix e e := by
  have h : zSubC (A.submatrix e e) z = (zSubC A z).submatrix e e := by
    ext x y
    simp only [zSubC, Matrix.sub_apply, Matrix.smul_apply, Matrix.submatrix_apply, Matrix.map_apply]
    congr 2
    simp [Matrix.one_apply, e.injective.eq_iff]
  rw [resolv, h, inv_submatrix_equiv, resolv]

theorem resolvGOE_comp_siteShift (σ t : ℝ) (z : ℂ) (ζ : Fin M × Fin m × Fin m → ℝ) (x y : Fin M × Fin m) :
    resolvGOE m M σ t z (ζ ∘ siteShiftCoord m M) x y
      = resolvGOE m M σ t z ζ (siteShiftIdx m M x) (siteShiftIdx m M y) := by
  simp only [resolvGOE, blockA_goeBlocks_comp_siteShift, resolv_submatrix_equiv, Matrix.submatrix_apply]

/-- The coordinate shift `ζ ↦ ζ ∘ ρ` preserves the standard Gaussian law. -/
theorem measurePreserving_comp_siteShift :
    MeasurePreserving (fun ζ : Fin M × Fin m × Fin m → ℝ => ζ ∘ siteShiftCoord m M)
      (stdCoord (Fin M × Fin m × Fin m)) (stdCoord (Fin M × Fin m × Fin m)) := by
  have h := measurePreserving_piCongrLeft (fun _ : Fin M × Fin m × Fin m => gaussianReal 0 1)
    (siteShiftCoord m M).symm
  have e : (MeasurableEquiv.piCongrLeft (fun _ : Fin M × Fin m × Fin m => ℝ) (siteShiftCoord m M).symm :
      (Fin M × Fin m × Fin m → ℝ) → (Fin M × Fin m × Fin m → ℝ)) = fun ζ => ζ ∘ siteShiftCoord m M := by
    funext ζ a
    have := Equiv.piCongrLeft_apply_apply (P := fun _ : Fin M × Fin m × Fin m => ℝ)
      (siteShiftCoord m M).symm ζ (siteShiftCoord m M a)
    simp only [Equiv.symm_apply_apply] at this
    simp only [Function.comp_apply]
    rw [← this]; rfl
  rw [← e]
  exact h

theorem integral_comp_siteShift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin M × Fin m × Fin m → ℝ) → E} (hf : Continuous f) :
    ∫ ζ, f (ζ ∘ siteShiftCoord m M) ∂stdCoord (Fin M × Fin m × Fin m)
      = ∫ ζ, f ζ ∂stdCoord (Fin M × Fin m × Fin m) := by
  have hmp := measurePreserving_comp_siteShift (m := m) (M := M)
  conv_rhs => rw [← hmp.map_eq]
  rw [integral_map hmp.measurable.aemeasurable hf.aestronglyMeasurable]

/-- **Exchangeability** (`HESS:RM4#exchangeability`): conjugating `A(ζ)` by the site shift `S ⊗ I_m` is
the measure-preserving coordinate map `ζ ↦ ζ ∘ ρ`, so the expected block traces `E g_j` do not depend
on the site `j`. -/
theorem integral_blockTr_eq (σ t : ℝ) {z : ℂ} (hz : 0 < z.im) (j j' : Fin M) :
    ∫ ζ, (m : ℂ)⁻¹ * ∑ b, resolvGOE m M σ t z ζ (j, b) (j, b) ∂stdCoord (Fin M × Fin m × Fin m)
      = ∫ ζ, (m : ℂ)⁻¹ * ∑ b, resolvGOE m M σ t z ζ (j', b) (j', b) ∂stdCoord (Fin M × Fin m × Fin m) := by
  set F : Fin M → ℂ := fun j =>
    ∫ ζ, (m : ℂ)⁻¹ * ∑ b, resolvGOE m M σ t z ζ (j, b) (j, b) ∂stdCoord (Fin M × Fin m × Fin m) with hF
  have hcont : ∀ j : Fin M, Continuous fun ζ : Fin M × Fin m × Fin m → ℝ =>
      (m : ℂ)⁻¹ * ∑ b, resolvGOE m M σ t z ζ (j, b) (j, b) := fun j =>
    continuous_const.mul (continuous_finsetSum _ fun b _ => continuous_resolvGOE_apply σ t hz _ _)
  have hrot : ∀ j, F (finRotate M j) = F j := by
    intro j
    simp only [hF]
    rw [← integral_comp_siteShift (hcont j)]
    refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
    simp only [resolvGOE_comp_siteShift, siteShiftIdx, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply]
  show F j = F j'
  rcases M with _ | n
  · exact j.elim0
  · have hall : ∀ i : Fin (n + 1), F i = F 0 := by
      intro i
      induction i using Fin.induction with
      | zero => rfl
      | succ i ih =>
          rw [← Fin.coeSucc_eq_succ, ← finRotate_apply, hrot, ih]
    rw [hall j, hall j']

end Exchange


/-! ### The deterministic resolvent `Ω = (w − D ⊗ I)⁻¹`, `D = −tL` (`HESS:RM4#trace-identities`) -/

section Omega

variable {m M : ℕ}

theorem lapKron_eq_kronecker : lapKron m M = cycleLap M ⊗ᵐ (1 : Matrix (Fin m) (Fin m) ℝ) := by
  ext x y
  simp only [lapKron, Matrix.of_apply, kroneckerMap_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem neg_smul_cycleLap_isHermitian (t : ℝ) : ((-t) • cycleLap M).IsHermitian :=
  (cycleLap_isHermitian M).smul (IsSelfAdjoint.all _)

theorem neg_smul_lapKron_isHermitian (t : ℝ) : ((-t) • lapKron m M).IsHermitian := by
  rw [lapKron_eq_kronecker]
  refine IsHermitian.smul ?_ (IsSelfAdjoint.all _)
  rw [IsHermitian, conjTranspose_kronecker, (cycleLap_isHermitian M).eq, conjTranspose_one]

theorem zSubC_neg_smul_cycleLap (t : ℝ) (w : ℂ) :
    zSubC ((-t) • cycleLap M) w = w • (1 : Matrix (Fin M) (Fin M) ℂ) + (t : ℂ) • (cycleLap M).map Complex.ofReal := by
  ext i j
  simp [zSubC, Matrix.map_apply]

theorem zSubC_neg_smul_lapKron (t : ℝ) (w : ℂ) :
    zSubC ((-t) • lapKron m M) w = zSubC ((-t) • cycleLap M) w ⊗ᵐ (1 : Matrix (Fin m) (Fin m) ℂ) := by
  ext x y
  simp only [zSubC, lapKron_eq_kronecker, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
    kroneckerMap_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h1 : x.1 = y.1 <;> by_cases h2 : x.2 = y.2 <;>
    simp [h1, h2, Prod.ext_iff]

/-- `Ω = (w + t L ⊗ I)⁻¹ = (w + t L)⁻¹ ⊗ I`. -/
theorem resolv_neg_smul_lapKron (t : ℝ) {w : ℂ} (hw : 0 < w.im) :
    resolv ((-t) • lapKron m M) w = resolv ((-t) • cycleLap M) w ⊗ᵐ (1 : Matrix (Fin m) (Fin m) ℂ) := by
  rw [resolv]
  apply inv_eq_right_inv
  rw [zSubC_neg_smul_lapKron, ← mul_kronecker_mul, zSubC_mul_resolv (neg_smul_cycleLap_isHermitian t) hw,
    Matrix.mul_one, one_kronecker_one]

/-- **Trace identity**: `n⁻¹ tr Ω = R(w)` (`n = m M`). -/
theorem trace_resolv_neg_smul_lapKron (hm : 0 < m) (t : ℝ) {w : ℂ} (hw : 0 < w.im) :
    ((m : ℂ) * M)⁻¹ * (resolv ((-t) • lapKron m M) w).trace = RresC M t w := by
  rw [resolv_neg_smul_lapKron t hw, trace_kronecker, trace_one, Fintype.card_fin, RresC, resolv,
    zSubC_neg_smul_cycleLap]
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp

theorem sum_cycleLap_col (j : Fin M) : ∑ i, cycleLap M i j = 0 := by
  have h := congrFun (cycleLap_mulVec_one M) j
  simp only [mulVec, dotProduct, mul_one, Pi.zero_apply] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact symm_apply_of_isHermitian (cycleLap_isHermitian M) j i

/-- **Zero mode**: `J (w + tL)⁻¹ = w⁻¹ J` for the all-ones matrix `J` (`L 𝟙 = 0`). -/
theorem allOnes_mul_resolv_neg_smul_cycleLap (t : ℝ) {w : ℂ} (hw : 0 < w.im) :
    (Matrix.of fun _ _ : Fin M => (1 : ℂ)) * resolv ((-t) • cycleLap M) w
      = w⁻¹ • Matrix.of fun _ _ : Fin M => (1 : ℂ) := by
  set J : Matrix (Fin M) (Fin M) ℂ := Matrix.of fun _ _ => 1 with hJ
  have hw0 : w ≠ 0 := by intro h; rw [h] at hw; simp at hw
  have hJZ : J * zSubC ((-t) • cycleLap M) w = w • J := by
    ext i j
    rw [zSubC_neg_smul_cycleLap, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul]
    simp only [Matrix.add_apply, Matrix.smul_apply, hJ, Matrix.mul_apply, Matrix.of_apply, one_mul,
      Matrix.map_apply, smul_eq_mul]
    have : ∑ k, ((cycleLap M k j : ℝ) : ℂ) = 0 := by exact_mod_cast sum_cycleLap_col j
    rw [this]; ring
  have h1 : J = w • (J * resolv ((-t) • cycleLap M) w) := by
    calc J = J * (zSubC ((-t) • cycleLap M) w * resolv ((-t) • cycleLap M) w) := by
          rw [zSubC_mul_resolv (neg_smul_cycleLap_isHermitian t) hw, Matrix.mul_one]
      _ = w • (J * resolv ((-t) • cycleLap M) w) := by
          rw [← Matrix.mul_assoc, hJZ, Matrix.smul_mul]
  calc J * resolv ((-t) • cycleLap M) w = w⁻¹ • (w • (J * resolv ((-t) • cycleLap M) w)) := by
        rw [smul_smul, inv_mul_cancel₀ hw0, one_smul]
    _ = w⁻¹ • J := by rw [← h1]

end Omega


/-! ### The approximate Dyson equation (`HESS:RM4#error-bound`, `HESS:RM4`) -/

section DysonEq

variable {m M : ℕ}

theorem integrable_stdCoord_of_continuous_le {κ : Type} [Fintype κ] {E : Type*} [NormedAddCommGroup E]
    {f : (κ → ℝ) → E} (hf : Continuous f) {C : ℝ} (hC : ∀ ζ, ‖f ζ‖ ≤ C) : Integrable f (stdCoord κ) :=
  Integrable.mono' (integrable_const C) hf.aestronglyMeasurable (ae_of_all _ hC)

/-- **HR3 (`HESS:RM3`), early-start statement form** (LS-HESS §9 HR3 `variance_blockTrace_le`):
`Var[Re g_j] + Var[Im g_j] ≤ 4σ²/(m²η⁴)`. -/
def VarBlockTrStmt : Prop :=
  ∀ (m M : ℕ) (σ t : ℝ) (z : ℂ), 0 < m → 0 < z.im → ∀ j : Fin M,
    variance (fun ζ => ((m : ℂ)⁻¹ * ∑ b, resolvGOE m M σ t z ζ (j, b) (j, b)).re)
        (stdCoord (Fin M × Fin m × Fin m))
      + variance (fun ζ => ((m : ℂ)⁻¹ * ∑ b, resolvGOE m M σ t z ζ (j, b) (j, b)).im)
        (stdCoord (Fin M × Fin m × Fin m))
      ≤ 4 * σ ^ 2 / (m ^ 2 * z.im ^ 4)

/-- `s = E tr_n G` (`n = m M`). -/
def dysonS (m M : ℕ) (σ t : ℝ) (z : ℂ) : ℂ :=
  ∫ ζ, ((m : ℂ) * M)⁻¹ * (resolvGOE m M σ t z ζ).trace ∂stdCoord (Fin M × Fin m × Fin m)

/-- `ω = m⁻¹ E Tr(P₀ G) = n⁻¹ E Σ_a Σ_{j,k} G_{(j,a),(k,a)}` (zero mode `P₀ = 𝟙𝟙ᵀ/M ⊗ I_m`). -/
def dysonOmega (m M : ℕ) (σ t : ℝ) (z : ℂ) : ℂ :=
  ∫ ζ, ((m : ℂ) * M)⁻¹ * ∑ a, ∑ j, ∑ k, resolvGOE m M σ t z ζ (j, a) (k, a) ∂stdCoord (Fin M × Fin m × Fin m)

/-- The mean resolvent `E G`. -/
def dysonMean (m M : ℕ) (σ t : ℝ) (z : ℂ) : Matrix (Fin M × Fin m) (Fin M × Fin m) ℂ :=
  Matrix.of fun x y => ∫ ζ, resolvGOE m M σ t z ζ x y ∂stdCoord (Fin M × Fin m × Fin m)

/-- The error matrix `E₁ = σ² E[((diag g − s) ⊗ I) G] + σ²/m E[Bd(G) G]`. -/
def dysonErr (m M : ℕ) (σ t : ℝ) (z : ℂ) : Matrix (Fin M × Fin m) (Fin M × Fin m) ℂ :=
  Matrix.of fun x y => ∫ ζ, ((σ : ℂ) ^ 2 * (((m : ℂ)⁻¹ * ∑ b, resolvGOE m M σ t z ζ (x.1, b) (x.1, b))
        - dysonS m M σ t z) * resolvGOE m M σ t z ζ x y
      + (σ : ℂ) ^ 2 / m * ∑ b, resolvGOE m M σ t z ζ x (x.1, b) * resolvGOE m M σ t z ζ (x.1, b) y)
    ∂stdCoord (Fin M × Fin m × Fin m)

theorem norm_blockTr_resolvGOE_le (hm : 0 < m) (σ t : ℝ) {z : ℂ} (hz : 0 < z.im)
    (ζ : Fin M × Fin m × Fin m → ℝ) (j : Fin M) :
    ‖(m : ℂ)⁻¹ * ∑ b, resolvGOE m M σ t z ζ (j, b) (j, b)‖ ≤ 1 / z.im := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc (m : ℝ)⁻¹ * ‖∑ b, resolvGOE m M σ t z ζ (j, b) (j, b)‖ ≤ (m : ℝ)⁻¹ * ∑ _b : Fin m, 1 / z.im :=
        mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ fun b _ => norm_resolvGOE_apply_le σ t hz ζ _ _)
          (by positivity)
    _ = 1 / z.im := by simp [Finset.card_univ]; field_simp

theorem norm_sum_resolvGOE_blockRow_le (σ t : ℝ) {z : ℂ} (hz : 0 < z.im) (ζ : Fin M × Fin m × Fin m → ℝ)
    (x y : Fin M × Fin m) :
    ‖∑ b, resolvGOE m M σ t z ζ x (x.1, b) * resolvGOE m M σ t z ζ (x.1, b) y‖ ≤ 1 / (z.im * z.im) := by
  have h := norm_sum_resolv_mul_resolv_le (blockA_goeBlocks_isHermitian σ t ζ)
    (blockA_goeBlocks_isHermitian σ t ζ) hz hz (Finset.univ.image fun b : Fin m => (x.1, b)) x y
  rw [Finset.sum_image (fun b _ b' _ h => by simpa using h)] at h
  exact h

theorem continuous_blockTr_resolvGOE (σ t : ℝ) {z : ℂ} (hz : 0 < z.im) (j : Fin M) :
    Continuous fun ζ : Fin M × Fin m × Fin m → ℝ => (m : ℂ)⁻¹ * ∑ b, resolvGOE m M σ t z ζ (j, b) (j, b) :=
  continuous_const.mul (continuous_finsetSum _ fun _ _ => continuous_resolvGOE_apply σ t hz _ _)

theorem integrable_blockTr_mul_resolvGOE (hm : 0 < m) (σ t : ℝ) {z : ℂ} (hz : 0 < z.im) (c : ℂ)
    (j : Fin M) (x y : Fin M × Fin m) :
    Integrable (fun ζ => ((m : ℂ)⁻¹ * ∑ b, resolvGOE m M σ t z ζ (j, b) (j, b) - c) * resolvGOE m M σ t z ζ x y)
      (stdCoord (Fin M × Fin m × Fin m)) :=
  integrable_stdCoord_of_continuous_le
    (((continuous_blockTr_resolvGOE σ t hz j).sub continuous_const).mul (continuous_resolvGOE_apply σ t hz x y))
    (C := (1 / z.im + ‖c‖) * (1 / z.im)) fun ζ => by
      rw [norm_mul]
      exact mul_le_mul ((norm_sub_le _ _).trans (by gcongr; exact norm_blockTr_resolvGOE_le hm σ t hz ζ j))
        (norm_resolvGOE_apply_le σ t hz ζ x y) (norm_nonneg _) (by positivity)

theorem integrable_sum_resolvGOE_blockRow (σ t : ℝ) {z : ℂ} (hz : 0 < z.im) (x y : Fin M × Fin m) :
    Integrable (fun ζ => ∑ b, resolvGOE m M σ t z ζ x (x.1, b) * resolvGOE m M σ t z ζ (x.1, b) y)
      (stdCoord (Fin M × Fin m × Fin m)) :=
  integrable_stdCoord_of_continuous_le
    (continuous_finsetSum _ fun _ _ =>
      (continuous_resolvGOE_apply σ t hz _ _).mul (continuous_resolvGOE_apply σ t hz _ _))
    (fun ζ => norm_sum_resolvGOE_blockRow_le σ t hz ζ x y)

/-- `z − A = (z + t L ⊗ I) − σ W`. -/
theorem zSubC_blockA_eq (σ t : ℝ) (z : ℂ) (ζ : Fin M × Fin m × Fin m → ℝ) :
    zSubC (blockA m M σ t (goeBlocks m M ζ)) z
      = zSubC ((-t) • lapKron m M) z - (σ • blockDiagM (goeBlocks m M ζ)).map ((↑) : ℝ → ℂ) := by
  rw [blockA_eq_sub]
  ext a b
  simp only [zSubC, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  push_cast; ring

/-- **The expected resolvent equation with Stein inserted**:
`(w + t L ⊗ I) E G = I + E₁` with `w = z − σ² s`. -/
theorem dyson_identity (hm : 0 < m) (σ t : ℝ) {z : ℂ} (hz : 0 < z.im) :
    zSubC ((-t) • lapKron m M) (z - (σ : ℂ) ^ 2 * dysonS m M σ t z) * dysonMean m M σ t z
      = 1 + dysonErr m M σ t z := by
  set G := resolvGOE m M σ t z with hG
  set s := dysonS m M σ t z with hs
  set Zz := zSubC ((-t) • lapKron m M) z with hZz
  have hres : ∀ ζ x y, (Zz * G ζ) x y
      = (1 : Matrix (Fin M × Fin m) (Fin M × Fin m) ℂ) x y
        + (((σ • blockDiagM (goeBlocks m M ζ)).map ((↑) : ℝ → ℂ)) * G ζ) x y := by
    intro ζ x y
    have h := congrFun (congrFun (zSubC_mul_resolv (blockA_goeBlocks_isHermitian σ t ζ) hz) x) y
    rw [zSubC_blockA_eq, Matrix.sub_mul] at h
    simp only [Matrix.sub_apply] at h
    simp only [hG, resolvGOE]
    linear_combination h
  ext x y
  have hlin : ∫ ζ, (Zz * G ζ) x y ∂stdCoord (Fin M × Fin m × Fin m) = (Zz * dysonMean m M σ t z) x y := by
    simp only [Matrix.mul_apply, dysonMean, Matrix.of_apply]
    rw [integral_finsetSum _ fun c _ => (integrable_resolvGOE_apply σ t hz c y).const_mul _]
    refine Finset.sum_congr rfl fun c _ => ?_
    exact integral_const_mul _ _
  have hint : ∫ ζ, (Zz * G ζ) x y ∂stdCoord (Fin M × Fin m × Fin m)
      = (1 : Matrix (Fin M × Fin m) (Fin M × Fin m) ℂ) x y
        + ∫ ζ, (((σ • blockDiagM (goeBlocks m M ζ)).map ((↑) : ℝ → ℂ)) * G ζ) x y
            ∂stdCoord (Fin M × Fin m × Fin m) := by
    simp_rw [hres]
    rw [integral_add (integrable_const _), integral_const, probReal_univ, one_smul]
    -- integrability of the Stein term: it equals `Zz * G − 1` entrywise
    have : (fun ζ => (((σ • blockDiagM (goeBlocks m M ζ)).map ((↑) : ℝ → ℂ)) * G ζ) x y)
        = fun ζ => (Zz * G ζ) x y - (1 : Matrix (Fin M × Fin m) (Fin M × Fin m) ℂ) x y := by
      funext ζ; rw [hres]; ring
    rw [this]
    refine Integrable.sub ?_ (integrable_const _)
    simp only [Matrix.mul_apply]
    exact integrable_finsetSum _ fun c _ => (integrable_resolvGOE_apply σ t hz c y).const_mul _
  have hstein := stein_goe_block_integral_form m M σ t z hm hz x y
  have herr : dysonErr m M σ t z x y
      = ∫ ζ, ((σ : ℂ) ^ 2 * (((m : ℂ)⁻¹ * ∑ b, G ζ (x.1, b) (x.1, b)) * G ζ x y)
            + (σ : ℂ) ^ 2 / m * ∑ b, G ζ x (x.1, b) * G ζ (x.1, b) y) ∂stdCoord (Fin M × Fin m × Fin m)
        - (σ : ℂ) ^ 2 * s * dysonMean m M σ t z x y := by
    simp only [dysonErr, dysonMean, Matrix.of_apply]
    rw [← integral_const_mul, ← integral_sub]
    · refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
      simp only [hs, hG]; ring
    · exact (((integrable_blockTr_mul_resolvGOE hm σ t hz 0 x.1 x y).const_mul ((σ : ℂ) ^ 2)).add
        ((integrable_sum_resolvGOE_blockRow σ t hz x y).const_mul ((σ : ℂ) ^ 2 / m))).congr
        (ae_of_all _ fun ζ => by simp [hG])
    · exact (integrable_resolvGOE_apply σ t hz x y).const_mul _
  have hZw : zSubC ((-t) • lapKron m M) (z - (σ : ℂ) ^ 2 * s) = Zz - ((σ : ℂ) ^ 2 * s) • 1 := by
    rw [hZz]; simp only [zSubC, sub_smul]; abel
  rw [hZw, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.add_apply, ← hlin, hint, herr]
  rw [hG]
  rw [hstein]
  ring

theorem sum_norm_resolvGOE_blockRow_le (hm : 0 < m) (σ t : ℝ) {z : ℂ} (hz : 0 < z.im)
    (ζ : Fin M × Fin m × Fin m → ℝ) (c : Fin M × Fin m) :
    ∑ b, ‖resolvGOE m M σ t z ζ c (c.1, b)‖ ≤ Real.sqrt m / z.im := by
  have hcol := sq_im_mul_sum_resolv_col_le (blockA_goeBlocks_isHermitian σ t ζ) hz c
  have hrow : ∑ b : Fin m, ‖resolvGOE m M σ t z ζ c (c.1, b)‖ ^ 2 ≤ 1 / z.im ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    calc (∑ b : Fin m, ‖resolvGOE m M σ t z ζ c (c.1, b)‖ ^ 2) * z.im ^ 2
        ≤ (∑ d, ‖resolv (blockA m M σ t (goeBlocks m M ζ)) z d c‖ ^ 2) * z.im ^ 2 := by
          gcongr
          have e : ∀ b : Fin m, ‖resolvGOE m M σ t z ζ c (c.1, b)‖
              = ‖resolv (blockA m M σ t (goeBlocks m M ζ)) z (c.1, b) c‖ := fun b => by
            rw [resolvGOE, resolv_apply_comm (blockA_goeBlocks_isHermitian σ t ζ)]
          simp_rw [e]
          rw [← Finset.sum_image (s := Finset.univ) (g := fun b : Fin m => (c.1, b))
            (f := fun d => ‖resolv (blockA m M σ t (goeBlocks m M ζ)) z d c‖ ^ 2)
            (fun b _ b' _ h => by simpa using h)]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
      _ ≤ 1 := by linarith
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m)))
    (f := fun b => ‖resolvGOE m M σ t z ζ c (c.1, b)‖)
  simp only [Finset.card_univ, Fintype.card_fin] at hcs
  have h0 : 0 ≤ ∑ b, ‖resolvGOE m M σ t z ζ c (c.1, b)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hsq : (∑ b, ‖resolvGOE m M σ t z ζ c (c.1, b)‖) ^ 2 ≤ (Real.sqrt m / z.im) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
    calc _ ≤ (m : ℝ) * ∑ b, ‖resolvGOE m M σ t z ζ c (c.1, b)‖ ^ 2 := hcs
      _ ≤ m * (1 / z.im ^ 2) := by gcongr
      _ = m / z.im ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ h0 (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).mp hsq

/-- Pointwise form of `tr (B E₁)`. -/
theorem trace_mul_dysonErr_integrand (G B : Matrix (Fin M × Fin m) (Fin M × Fin m) ℂ) (g : Fin M → ℂ) (s σ2m σ2 : ℂ) :
    ∑ x, ∑ c, B x c * (σ2 * (g c.1 - s) * G c x + σ2m * ∑ b, G c (c.1, b) * G (c.1, b) x)
      = ∑ c, (σ2 * (g c.1 - s) * (G * B) c c + σ2m * ∑ b, G c (c.1, b) * (G * B) (c.1, b) c) := by
  simp only [Matrix.mul_apply, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun x c => B x c * (σ2 * (g c.1 - s) * G c x))]
  congr 1
  · refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun x _ => ?_; ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x _ => ?_; ring

theorem integrable_norm_blockTr_sub (hm : 0 < m) (σ t : ℝ) {z : ℂ} (hz : 0 < z.im) (c : ℂ) (j : Fin M) :
    Integrable (fun ζ => ‖(m : ℂ)⁻¹ * ∑ b, resolvGOE m M σ t z ζ (j, b) (j, b) - c‖)
      (stdCoord (Fin M × Fin m × Fin m)) :=
  integrable_stdCoord_of_continuous_le ((continuous_blockTr_resolvGOE σ t hz j).sub continuous_const).norm
    (C := 1 / z.im + ‖c‖) fun ζ => by
      rw [norm_norm]; exact (norm_sub_le _ _).trans (by gcongr; exact norm_blockTr_resolvGOE_le hm σ t hz ζ j)

/-- **The error bound** (`HESS:RM4#error-bound`): for any matrix `B` with `|(G B)_{cd}| ≤ β`,
`|tr (B E₁)| ≤ σ² β m Σ_j E|g_j − s| + (σ²/m) β n √m / η`. -/
theorem norm_trace_mul_dysonErr_le (hm : 0 < m) (σ t : ℝ) {z : ℂ} (hz : 0 < z.im)
    (B : Matrix (Fin M × Fin m) (Fin M × Fin m) ℂ) {β : ℝ} (hβ : 0 ≤ β)
    (hB : ∀ ζ c d, ‖(resolvGOE m M σ t z ζ * B) c d‖ ≤ β) :
    ‖(B * dysonErr m M σ t z).trace‖
      ≤ σ ^ 2 * β * m * ∑ j, ∫ ζ, ‖(m : ℂ)⁻¹ * ∑ b, resolvGOE m M σ t z ζ (j, b) (j, b) - dysonS m M σ t z‖
          ∂stdCoord (Fin M × Fin m × Fin m)
        + σ ^ 2 / m * β * (m * M * (Real.sqrt m / z.im)) := by
  set G := resolvGOE m M σ t z with hG
  set s := dysonS m M σ t z with hs
  set g : (Fin M × Fin m × Fin m → ℝ) → Fin M → ℂ := fun ζ j => (m : ℂ)⁻¹ * ∑ b, G ζ (j, b) (j, b) with hg
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hF : ∀ c x, Integrable (fun ζ => (σ : ℂ) ^ 2 * (g ζ c.1 - s) * G ζ c x
      + (σ : ℂ) ^ 2 / m * ∑ b, G ζ c (c.1, b) * G ζ (c.1, b) x) (stdCoord (Fin M × Fin m × Fin m)) := by
    intro c x
    refine (((integrable_blockTr_mul_resolvGOE hm σ t hz s c.1 c x).const_mul ((σ : ℂ) ^ 2)).add
      ((integrable_sum_resolvGOE_blockRow σ t hz c x).const_mul ((σ : ℂ) ^ 2 / m))).congr
      (ae_of_all _ fun ζ => ?_)
    simp only [hg, hG, Pi.add_apply]; ring
  have htr : (B * dysonErr m M σ t z).trace
      = ∫ ζ, ∑ c, ((σ : ℂ) ^ 2 * (g ζ c.1 - s) * (G ζ * B) c c
          + (σ : ℂ) ^ 2 / m * ∑ b, G ζ c (c.1, b) * (G ζ * B) (c.1, b) c) ∂stdCoord (Fin M × Fin m × Fin m) := by
    set F : (Fin M × Fin m × Fin m → ℝ) → Fin M × Fin m → Fin M × Fin m → ℂ := fun ζ c x =>
      (σ : ℂ) ^ 2 * (g ζ c.1 - s) * G ζ c x + (σ : ℂ) ^ 2 / m * ∑ b, G ζ c (c.1, b) * G ζ (c.1, b) x with hFdef
    have hA : (B * dysonErr m M σ t z).trace
        = ∑ x, ∑ c, B x c * ∫ ζ, F ζ c x ∂stdCoord (Fin M × Fin m × Fin m) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, dysonErr, Matrix.of_apply, hFdef, hg, hG, hs]
    have hC : ∀ x, ∑ c, B x c * ∫ ζ, F ζ c x ∂stdCoord (Fin M × Fin m × Fin m)
        = ∫ ζ, ∑ c, B x c * F ζ c x ∂stdCoord (Fin M × Fin m × Fin m) := by
      intro x
      rw [integral_finsetSum (f := fun c ζ => B x c * F ζ c x) Finset.univ
        (fun c _ => (hF c x).const_mul (B x c))]
      refine Finset.sum_congr rfl fun c _ => ?_
      exact (integral_const_mul _ _).symm
    have hD : ∑ x, ∫ ζ, ∑ c, B x c * F ζ c x ∂stdCoord (Fin M × Fin m × Fin m)
        = ∫ ζ, ∑ x, ∑ c, B x c * F ζ c x ∂stdCoord (Fin M × Fin m × Fin m) :=
      (integral_finsetSum (f := fun x ζ => ∑ c, B x c * F ζ c x) Finset.univ
        (fun x _ => integrable_finsetSum _ fun c _ => (hF c x).const_mul (B x c))).symm
    rw [hA, Finset.sum_congr rfl fun x _ => hC x, hD]
    refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
    exact trace_mul_dysonErr_integrand (G ζ) B (g ζ) s _ _
  rw [htr]
  have hpt : ∀ ζ, ‖∑ c, ((σ : ℂ) ^ 2 * (g ζ c.1 - s) * (G ζ * B) c c
      + (σ : ℂ) ^ 2 / m * ∑ b, G ζ c (c.1, b) * (G ζ * B) (c.1, b) c)‖
      ≤ σ ^ 2 * β * m * ∑ j, ‖g ζ j - s‖ + σ ^ 2 / m * β * (m * M * (Real.sqrt m / z.im)) := by
    intro ζ
    have h1 : ∀ c : Fin M × Fin m, ‖(σ : ℂ) ^ 2 * (g ζ c.1 - s) * (G ζ * B) c c
        + (σ : ℂ) ^ 2 / m * ∑ b, G ζ c (c.1, b) * (G ζ * B) (c.1, b) c‖
        ≤ σ ^ 2 * β * ‖g ζ c.1 - s‖ + σ ^ 2 / m * β * (Real.sqrt m / z.im) := by
      intro c
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        have := hB ζ c c
        calc σ ^ 2 * ‖g ζ c.1 - s‖ * ‖(G ζ * B) c c‖ ≤ σ ^ 2 * ‖g ζ c.1 - s‖ * β := by gcongr
          _ = _ := by ring
      · rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.norm_natCast]
        have h2 : ‖∑ b, G ζ c (c.1, b) * (G ζ * B) (c.1, b) c‖ ≤ β * (Real.sqrt m / z.im) := by
          calc ‖∑ b, G ζ c (c.1, b) * (G ζ * B) (c.1, b) c‖ ≤ ∑ b, ‖G ζ c (c.1, b)‖ * β :=
                norm_sum_le_of_le _ fun b _ => by rw [norm_mul]; gcongr; exact hB ζ _ _
            _ = β * ∑ b, ‖G ζ c (c.1, b)‖ := by rw [← Finset.sum_mul, mul_comm]
            _ ≤ β * (Real.sqrt m / z.im) := by gcongr; exact sum_norm_resolvGOE_blockRow_le hm σ t hz ζ c
        calc σ ^ 2 / m * ‖∑ b, G ζ c (c.1, b) * (G ζ * B) (c.1, b) c‖
            ≤ σ ^ 2 / m * (β * (Real.sqrt m / z.im)) := by gcongr
          _ = _ := by ring
    calc _ ≤ ∑ c : Fin M × Fin m, (σ ^ 2 * β * ‖g ζ c.1 - s‖ + σ ^ 2 / m * β * (Real.sqrt m / z.im)) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => h1 c)
      _ = σ ^ 2 * β * m * ∑ j, ‖g ζ j - s‖ + σ ^ 2 / m * β * (m * M * (Real.sqrt m / z.im)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, Fintype.sum_prod_type]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← Finset.mul_sum]
          push_cast; ring
  have hint_g : ∀ j, Integrable (fun ζ => ‖g ζ j - s‖) (stdCoord (Fin M × Fin m × Fin m)) := fun j =>
    integrable_norm_blockTr_sub hm σ t hz s j
  calc _ ≤ ∫ ζ, ‖∑ c, ((σ : ℂ) ^ 2 * (g ζ c.1 - s) * (G ζ * B) c c
          + (σ : ℂ) ^ 2 / m * ∑ b, G ζ c (c.1, b) * (G ζ * B) (c.1, b) c)‖ ∂stdCoord (Fin M × Fin m × Fin m) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ ζ, (σ ^ 2 * β * m * ∑ j, ‖g ζ j - s‖ + σ ^ 2 / m * β * (m * M * (Real.sqrt m / z.im)))
          ∂stdCoord (Fin M × Fin m × Fin m) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun ζ => norm_nonneg _) ?_ (ae_of_all _ hpt)
        exact ((integrable_finsetSum _ fun j _ => hint_g j).const_mul _).add (integrable_const _)
    _ = _ := by
        rw [integral_add ((integrable_finsetSum _ fun j _ => hint_g j).const_mul _) (integrable_const _),
          integral_const_mul, integral_finsetSum _ fun j _ => hint_g j, integral_const, probReal_univ,
          one_smul]

theorem complex_integral_re {f : (Fin M × Fin m × Fin m → ℝ) → ℂ}
    (hf : Integrable f (stdCoord (Fin M × Fin m × Fin m))) :
    ∫ ζ, (f ζ).re ∂stdCoord (Fin M × Fin m × Fin m) = (∫ ζ, f ζ ∂stdCoord (Fin M × Fin m × Fin m)).re :=
  integral_re hf

theorem complex_integral_im {f : (Fin M × Fin m × Fin m → ℝ) → ℂ}
    (hf : Integrable f (stdCoord (Fin M × Fin m × Fin m))) :
    ∫ ζ, (f ζ).im ∂stdCoord (Fin M × Fin m × Fin m) = (∫ ζ, f ζ ∂stdCoord (Fin M × Fin m × Fin m)).im :=
  integral_im hf

theorem integrable_blockTr_resolvGOE (hm : 0 < m) (σ t : ℝ) {z : ℂ} (hz : 0 < z.im) (j : Fin M) :
    Integrable (fun ζ => (m : ℂ)⁻¹ * ∑ b, resolvGOE m M σ t z ζ (j, b) (j, b)) (stdCoord (Fin M × Fin m × Fin m)) :=
  integrable_stdCoord_of_continuous_le (continuous_blockTr_resolvGOE σ t hz j)
    (fun ζ => norm_blockTr_resolvGOE_le hm σ t hz ζ j)

/-- `s = E g_j` for every site `j` (exchangeability). -/
theorem dysonS_eq_integral_blockTr (hm : 0 < m) (hM : 0 < M) (σ t : ℝ) {z : ℂ} (hz : 0 < z.im) (j : Fin M) :
    dysonS m M σ t z
      = ∫ ζ, (m : ℂ)⁻¹ * ∑ b, resolvGOE m M σ t z ζ (j, b) (j, b) ∂stdCoord (Fin M × Fin m × Fin m) := by
  have hMC : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hpt : ∀ ζ, ((m : ℂ) * M)⁻¹ * (resolvGOE m M σ t z ζ).trace
      = (M : ℂ)⁻¹ * ∑ j', (m : ℂ)⁻¹ * ∑ b, resolvGOE m M σ t z ζ (j', b) (j', b) := by
    intro ζ
    rw [Matrix.trace, Fintype.sum_prod_type, ← Finset.mul_sum, mul_inv, mul_comm ((m : ℂ)⁻¹)]
    simp only [Matrix.diag, mul_assoc]
  rw [dysonS, integral_congr_ae (ae_of_all _ hpt), integral_const_mul,
    integral_finsetSum _ fun j' _ => integrable_blockTr_resolvGOE hm σ t hz j']
  simp_rw [integral_blockTr_eq σ t hz _ j]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hMC,
    one_mul]

/-- `E|g_j − s|² = Var Re g_j + Var Im g_j`, hence `E|g_j − s| ≤ 2σ/(m η²)` under HR3. -/
theorem integral_norm_blockTr_sub_le_of (hVar : VarBlockTrStmt) (hm : 0 < m) (hM : 0 < M) {σ : ℝ} (hσ : 0 < σ)
    (t : ℝ) {z : ℂ} (hz : 0 < z.im) (j : Fin M) :
    ∫ ζ, ‖(m : ℂ)⁻¹ * ∑ b, resolvGOE m M σ t z ζ (j, b) (j, b) - dysonS m M σ t z‖
        ∂stdCoord (Fin M × Fin m × Fin m) ≤ 2 * σ / (m * z.im ^ 2) := by
  set f : (Fin M × Fin m × Fin m → ℝ) → ℂ := fun ζ => (m : ℂ)⁻¹ * ∑ b, resolvGOE m M σ t z ζ (j, b) (j, b)
    with hf
  set μ := stdCoord (Fin M × Fin m × Fin m)
  have hfc : Continuous f := continuous_blockTr_resolvGOE σ t hz j
  have hfb : ∀ ζ, ‖f ζ‖ ≤ 1 / z.im := fun ζ => norm_blockTr_resolvGOE_le hm σ t hz ζ j
  have hfi : Integrable f μ := integrable_blockTr_resolvGOE hm σ t hz j
  have hs : dysonS m M σ t z = ∫ ζ, f ζ ∂μ := dysonS_eq_integral_blockTr hm hM σ t hz j
  rw [hs]
  set c := ∫ ζ, f ζ ∂μ with hc
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  set r : ℝ := 2 * σ / (m * z.im ^ 2) with hr
  have hrpos : 0 < r := by positivity
  -- second moment
  have hsq_int : Integrable (fun ζ => ‖f ζ - c‖ ^ 2) μ :=
    integrable_stdCoord_of_continuous_le ((hfc.sub continuous_const).norm.pow 2) (C := (1 / z.im + ‖c‖) ^ 2)
      fun ζ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        gcongr
        exact (norm_sub_le _ _).trans (by gcongr; exact hfb ζ)
  have hre_int : Integrable (fun ζ => (f ζ).re) μ := hfi.re
  have him_int : Integrable (fun ζ => (f ζ).im) μ := hfi.im
  have hvar := hVar m M σ t z hm hz j
  have hVre : variance (fun ζ => (f ζ).re) μ = ∫ ζ, ((f ζ).re - c.re) ^ 2 ∂μ := by
    rw [variance_eq_integral (X := fun ζ => (f ζ).re) (Complex.continuous_re.comp hfc).aemeasurable]
    rw [hc, ← complex_integral_re hfi]
  have hVim : variance (fun ζ => (f ζ).im) μ = ∫ ζ, ((f ζ).im - c.im) ^ 2 ∂μ := by
    rw [variance_eq_integral (X := fun ζ => (f ζ).im) (Complex.continuous_im.comp hfc).aemeasurable]
    rw [hc, ← complex_integral_im hfi]
  have h2 : ∫ ζ, ‖f ζ - c‖ ^ 2 ∂μ ≤ r ^ 2 := by
    have e : (fun ζ => ‖f ζ - c‖ ^ 2) = fun ζ => ((f ζ).re - c.re) ^ 2 + ((f ζ).im - c.im) ^ 2 := by
      funext ζ
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im]; ring
    have hi1 : Integrable (fun ζ => ((f ζ).re - c.re) ^ 2) μ :=
      integrable_stdCoord_of_continuous_le (((Complex.continuous_re.comp hfc).sub continuous_const).pow 2)
        (C := (1 / z.im + ‖c‖) ^ 2) fun ζ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          gcongr
          calc |(f ζ).re - c.re| = |(f ζ - c).re| := by simp
            _ ≤ ‖f ζ - c‖ := Complex.abs_re_le_norm _
            _ ≤ _ := (norm_sub_le _ _).trans (by gcongr; exact hfb ζ)
    have hi2 : Integrable (fun ζ => ((f ζ).im - c.im) ^ 2) μ :=
      integrable_stdCoord_of_continuous_le (((Complex.continuous_im.comp hfc).sub continuous_const).pow 2)
        (C := (1 / z.im + ‖c‖) ^ 2) fun ζ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          gcongr
          calc |(f ζ).im - c.im| = |(f ζ - c).im| := by simp
            _ ≤ ‖f ζ - c‖ := Complex.abs_im_le_norm _
            _ ≤ _ := (norm_sub_le _ _).trans (by gcongr; exact hfb ζ)
    rw [e, integral_add hi1 hi2, ← hVre, ← hVim]
    calc _ ≤ 4 * σ ^ 2 / (m ^ 2 * z.im ^ 4) := hvar
      _ = r ^ 2 := by rw [hr]; field_simp; ring
  -- AM-GM: `‖x‖ ≤ ‖x‖²/(2r) + r/2`
  have hpt : ∀ ζ, ‖f ζ - c‖ ≤ ‖f ζ - c‖ ^ 2 / (2 * r) + r / 2 := by
    intro ζ
    rw [div_add_div _ _ (by positivity) (by norm_num), le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (‖f ζ - c‖ - r)]
  calc ∫ ζ, ‖f ζ - c‖ ∂μ ≤ ∫ ζ, (‖f ζ - c‖ ^ 2 / (2 * r) + r / 2) ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun ζ => norm_nonneg _)
          ((hsq_int.div_const _).add (integrable_const _)) (ae_of_all _ hpt)
    _ = (∫ ζ, ‖f ζ - c‖ ^ 2 ∂μ) / (2 * r) + r / 2 := by
        rw [integral_add (hsq_int.div_const _) (integrable_const _), integral_div, integral_const, probReal_univ,
          one_smul]
    _ ≤ r ^ 2 / (2 * r) + r / 2 := by gcongr
    _ = r := by field_simp; ring

theorem sum_norm_resolvGOE_inj_le (σ t : ℝ) {z : ℂ} (hz : 0 < z.im) (ζ : Fin M × Fin m × Fin m → ℝ)
    (c : Fin M × Fin m) {N : ℕ} (e : Fin N → Fin M × Fin m) (he : Function.Injective e) :
    ∑ b, ‖resolvGOE m M σ t z ζ c (e b)‖ ≤ Real.sqrt N / z.im := by
  have hcol := sq_im_mul_sum_resolv_col_le (blockA_goeBlocks_isHermitian σ t ζ) hz c
  have hrow : ∑ b : Fin N, ‖resolvGOE m M σ t z ζ c (e b)‖ ^ 2 ≤ 1 / z.im ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    calc (∑ b : Fin N, ‖resolvGOE m M σ t z ζ c (e b)‖ ^ 2) * z.im ^ 2
        ≤ (∑ d, ‖resolv (blockA m M σ t (goeBlocks m M ζ)) z d c‖ ^ 2) * z.im ^ 2 := by
          gcongr
          have e' : ∀ b : Fin N, ‖resolvGOE m M σ t z ζ c (e b)‖
              = ‖resolv (blockA m M σ t (goeBlocks m M ζ)) z (e b) c‖ := fun b => by
            rw [resolvGOE, resolv_apply_comm (blockA_goeBlocks_isHermitian σ t ζ)]
          simp_rw [e']
          rw [← Finset.sum_image (s := Finset.univ) (g := e)
            (f := fun d => ‖resolv (blockA m M σ t (goeBlocks m M ζ)) z d c‖ ^ 2)
            (fun b _ b' _ h => he h)]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
      _ ≤ 1 := by linarith
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N)))
    (f := fun b => ‖resolvGOE m M σ t z ζ c (e b)‖)
  simp only [Finset.card_univ, Fintype.card_fin] at hcs
  have h0 : 0 ≤ ∑ b, ‖resolvGOE m M σ t z ζ c (e b)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hsq : (∑ b, ‖resolvGOE m M σ t z ζ c (e b)‖) ^ 2 ≤ (Real.sqrt N / z.im) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by positivity)]
    calc _ ≤ (N : ℝ) * ∑ b, ‖resolvGOE m M σ t z ζ c (e b)‖ ^ 2 := hcs
      _ ≤ N * (1 / z.im ^ 2) := by gcongr
      _ = N / z.im ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ h0 (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).mp hsq

theorem im_dysonS_nonpos (σ t : ℝ) {z : ℂ} (hz : 0 < z.im) : (dysonS m M σ t z).im ≤ 0 := by
  have hint : Integrable (fun ζ => ((m : ℂ) * M)⁻¹ * (resolvGOE m M σ t z ζ).trace)
      (stdCoord (Fin M × Fin m × Fin m)) := by
    simp only [Matrix.trace, Matrix.diag, Finset.mul_sum]
    exact integrable_finsetSum _ fun x _ => (integrable_resolvGOE_apply σ t hz x x).const_mul _
  rw [dysonS, ← complex_integral_im hint]
  refine integral_nonpos fun ζ => ?_
  have e : ((m : ℂ) * M)⁻¹ = (((m : ℝ) * M)⁻¹ : ℝ) := by push_cast; ring
  simp only [e, Complex.im_ofReal_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (im_trace_resolv_nonpos (blockA_goeBlocks_isHermitian σ t ζ) hz)

/-- The zero-mode weight matrix `Q = n⁻¹ (𝟙𝟙ᵀ ⊗ I_m)`, so that `ω = E tr (Q G)`. -/
def zeroModeQ (m M : ℕ) : Matrix (Fin M × Fin m) (Fin M × Fin m) ℂ :=
  Matrix.of fun x y => if x.2 = y.2 then ((m : ℂ) * M)⁻¹ else 0

theorem zeroModeQ_eq : zeroModeQ m M = ((m : ℂ) * M)⁻¹ • ((Matrix.of fun _ _ : Fin M => (1 : ℂ)) ⊗ᵐ
    (1 : Matrix (Fin m) (Fin m) ℂ)) := by
  ext x y
  simp only [zeroModeQ, Matrix.of_apply, Matrix.smul_apply, kroneckerMap_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

theorem zeroModeQ_mul_resolv (t : ℝ) {w : ℂ} (hw : 0 < w.im) :
    zeroModeQ m M * resolv ((-t) • lapKron m M) w = w⁻¹ • zeroModeQ m M := by
  rw [resolv_neg_smul_lapKron t hw, zeroModeQ_eq, Matrix.smul_mul, ← mul_kronecker_mul,
    allOnes_mul_resolv_neg_smul_cycleLap t hw, Matrix.mul_one, smul_kronecker, smul_comm]

theorem trace_zeroModeQ (hm : 0 < m) (hM : 0 < M) : (zeroModeQ m M).trace = 1 := by
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hMC : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  simp only [Matrix.trace, Matrix.diag, zeroModeQ, Matrix.of_apply, ite_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  push_cast; field_simp

theorem trace_zeroModeQ_mul (X : Matrix (Fin M × Fin m) (Fin M × Fin m) ℂ) :
    (zeroModeQ m M * X).trace = ((m : ℂ) * M)⁻¹ * ∑ a, ∑ j, ∑ k, X (j, a) (k, a) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, zeroModeQ, Matrix.of_apply, ite_mul, zero_mul,
    Fintype.sum_prod_type, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]

theorem dysonS_eq_trace_mean (σ t : ℝ) {z : ℂ} (hz : 0 < z.im) :
    dysonS m M σ t z = ((m : ℂ) * M)⁻¹ * (dysonMean m M σ t z).trace := by
  rw [dysonS, integral_const_mul]
  congr 1
  simp only [Matrix.trace, Matrix.diag, dysonMean, Matrix.of_apply]
  exact integral_finsetSum _ fun x _ => integrable_resolvGOE_apply σ t hz x x

theorem dysonOmega_eq_trace_mean (σ t : ℝ) {z : ℂ} (hz : 0 < z.im) :
    dysonOmega m M σ t z = (zeroModeQ m M * dysonMean m M σ t z).trace := by
  rw [trace_zeroModeQ_mul, dysonOmega, integral_const_mul]
  congr 1
  simp only [dysonMean, Matrix.of_apply]
  have hi := integrable_resolvGOE_apply (m := m) (M := M) σ t hz
  rw [integral_finsetSum (f := fun a ζ => ∑ j, ∑ k, resolvGOE m M σ t z ζ (j, a) (k, a)) _
    fun a _ => integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hi _ _]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum (f := fun j ζ => ∑ k, resolvGOE m M σ t z ζ (j, a) (k, a)) _
    fun j _ => integrable_finsetSum _ fun k _ => hi _ _]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact integral_finsetSum _ fun k _ => hi _ _

/-- The Dyson error rate `ε_m(η) = σ² √M (2σ/(m η⁴) + 1/(√m η³))`. -/
def dysonRate (m M : ℕ) (σ η : ℝ) : ℝ :=
  σ ^ 2 * Real.sqrt M * (2 * σ / (m * η ^ 4) + 1 / (Real.sqrt m * η ^ 3))

theorem norm_trace_mul_dysonErr_le_rate_of (hVar : VarBlockTrStmt) (hm : 0 < m) (hM : 0 < M) {σ : ℝ}
    (hσ : 0 < σ) (t : ℝ) {z : ℂ} (hz : 0 < z.im) (B : Matrix (Fin M × Fin m) (Fin M × Fin m) ℂ) {b : ℝ}
    (hb0 : 0 ≤ b) (hb : b ≤ Real.sqrt M)
    (hB : ∀ ζ c d, ‖(resolvGOE m M σ t z ζ * B) c d‖ ≤ b / (m * M * z.im ^ 2)) :
    ‖(B * dysonErr m M σ t z).trace‖ ≤ dysonRate m M σ z.im := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hMR : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have h := norm_trace_mul_dysonErr_le hm σ t hz B (by positivity) hB
  have hI : ∑ j, ∫ ζ, ‖(m : ℂ)⁻¹ * ∑ b, resolvGOE m M σ t z ζ (j, b) (j, b) - dysonS m M σ t z‖
        ∂stdCoord (Fin M × Fin m × Fin m) ≤ M * (2 * σ / (m * z.im ^ 2)) := by
    calc _ ≤ ∑ _j : Fin M, 2 * σ / (m * z.im ^ 2) :=
          Finset.sum_le_sum fun j _ => integral_norm_blockTr_sub_le_of hVar hm hM hσ t hz j
      _ = _ := by simp [Finset.card_univ]
  have hsq : Real.sqrt m / m = 1 / Real.sqrt m := Real.sqrt_div_self'
  have hq : 0 < Real.sqrt m := Real.sqrt_pos.mpr hmR
  refine h.trans (le_trans (add_le_add (mul_le_mul_of_nonneg_left hI (by positivity)) le_rfl) ?_)
  calc σ ^ 2 * (b / (m * M * z.im ^ 2)) * m * (M * (2 * σ / (m * z.im ^ 2)))
        + σ ^ 2 / m * (b / (m * M * z.im ^ 2)) * (m * M * (Real.sqrt m / z.im))
      = σ ^ 2 * b * (2 * σ / (m * z.im ^ 4) + Real.sqrt m / m / z.im ^ 3) := by
        field_simp
    _ = σ ^ 2 * b * (2 * σ / (m * z.im ^ 4) + 1 / (Real.sqrt m * z.im ^ 3)) := by
        rw [hsq, div_div]
    _ ≤ dysonRate m M σ z.im := by unfold dysonRate; gcongr

/-- **Approximate Dyson equation** (HR4/RM4; conditional only on the block-trace variance bound HR3,
the Stein identity HR2 being H5a's `stein_goe_block_integral_form`): with `s = E n⁻¹ tr G`, `ω = E n⁻¹ Σ_a Σ_{j,k} G_{(j,a),(k,a)}` and `w = z − σ² s`,
`Im w ≥ Im z`, `|s − R(w)| ≤ ε_m` and `|ω − 1/w| ≤ ε_m`. -/
theorem approx_dyson_of (hVar : VarBlockTrStmt) (hm : 0 < m) (hM : 0 < M) {σ : ℝ}
    (hσ : 0 < σ) (t : ℝ) {z : ℂ} (hz : 0 < z.im) :
    z.im ≤ (z - (σ : ℂ) ^ 2 * dysonS m M σ t z).im ∧
    ‖dysonS m M σ t z - RresC M t (z - (σ : ℂ) ^ 2 * dysonS m M σ t z)‖ ≤ dysonRate m M σ z.im ∧
    ‖dysonOmega m M σ t z - (z - (σ : ℂ) ^ 2 * dysonS m M σ t z)⁻¹‖ ≤ dysonRate m M σ z.im := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hMR : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hwim : z.im ≤ (z - (σ : ℂ) ^ 2 * dysonS m M σ t z).im := by
    rw [Complex.sub_im, ← Complex.ofReal_pow, Complex.im_ofReal_mul]
    nlinarith [im_dysonS_nonpos (m := m) (M := M) σ t hz, sq_nonneg σ]
  refine ⟨hwim, ?_⟩
  have h1 := dyson_identity (M := M) hm σ t hz
  set s := dysonS m M σ t z with hs
  set w := z - (σ : ℂ) ^ 2 * s with hw
  have hw0 : 0 < w.im := lt_of_lt_of_le hz hwim
  have hH : dysonMean m M σ t z = resolv ((-t) • lapKron m M) w + resolv ((-t) • lapKron m M) w
      * dysonErr m M σ t z := by
    calc dysonMean m M σ t z = resolv ((-t) • lapKron m M) w
          * (zSubC ((-t) • lapKron m M) w * dysonMean m M σ t z) := by
          rw [← Matrix.mul_assoc, resolv_mul_zSubC (neg_smul_lapKron_isHermitian t) hw0, Matrix.one_mul]
      _ = _ := by rw [h1, Matrix.mul_add, Matrix.mul_one]
  have hnC : ((m : ℂ) * M)⁻¹ = (((m : ℝ) * M)⁻¹ : ℝ) := by push_cast; ring
  have hsqM : (1 : ℝ) ≤ Real.sqrt M := Real.one_le_sqrt.mpr (by exact_mod_cast hM)
  constructor
  · have e : s - RresC M t w
        = ((((m : ℂ) * M)⁻¹ • resolv ((-t) • lapKron m M) w) * dysonErr m M σ t z).trace := by
      rw [hs, dysonS_eq_trace_mean σ t hz, hH, ← trace_resolv_neg_smul_lapKron hm t hw0, Matrix.trace_add,
        Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      ring
    rw [e]
    refine norm_trace_mul_dysonErr_le_rate_of hVar hm hM hσ t hz _ zero_le_one hsqM fun ζ c d => ?_
    have h := norm_sum_resolv_mul_resolv_le (blockA_goeBlocks_isHermitian σ t ζ)
      (neg_smul_lapKron_isHermitian (m := m) (M := M) t) hz hw0 Finset.univ c d
    rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, norm_mul, hnC, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Matrix.mul_apply]
    calc ((m : ℝ) * M)⁻¹ * ‖∑ e, resolvGOE m M σ t z ζ c e * resolv ((-t) • lapKron m M) w e d‖
        ≤ ((m : ℝ) * M)⁻¹ * (1 / (z.im * w.im)) := by gcongr; exact h
      _ ≤ ((m : ℝ) * M)⁻¹ * (1 / (z.im * z.im)) := by gcongr
      _ = 1 / (m * M * z.im ^ 2) := by field_simp
  · have e : dysonOmega m M σ t z - w⁻¹ = ((w⁻¹ • zeroModeQ m M) * dysonErr m M σ t z).trace := by
      rw [dysonOmega_eq_trace_mean σ t hz, hH, Matrix.mul_add, ← Matrix.mul_assoc, zeroModeQ_mul_resolv t hw0,
        Matrix.trace_add, Matrix.trace_smul, trace_zeroModeQ hm hM, smul_eq_mul, mul_one]
      ring
    rw [e]
    have hwn : ‖w⁻¹‖ ≤ 1 / z.im := by
      rw [norm_inv, one_div]
      exact inv_anti₀ hz (hwim.trans (Complex.im_le_norm w))
    refine norm_trace_mul_dysonErr_le_rate_of hVar hm hM hσ t hz _ (Real.sqrt_nonneg _) le_rfl fun ζ c d => ?_
    have hGQ : (resolvGOE m M σ t z ζ * zeroModeQ m M) c d
        = ((m : ℂ) * M)⁻¹ * ∑ j, resolvGOE m M σ t z ζ c (j, d.2) := by
      simp only [Matrix.mul_apply, zeroModeQ, Matrix.of_apply, mul_ite, mul_zero, Fintype.sum_prod_type,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have hS := sum_norm_resolvGOE_inj_le σ t hz ζ c (fun j : Fin M => (j, d.2))
      (fun a b h => by simpa using h)
    rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, norm_mul, hGQ, norm_mul, hnC, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    calc ‖w⁻¹‖ * (((m : ℝ) * M)⁻¹ * ‖∑ j, resolvGOE m M σ t z ζ c (j, d.2)‖)
        ≤ 1 / z.im * (((m : ℝ) * M)⁻¹ * (Real.sqrt M / z.im)) := by
          gcongr
          exact (norm_sum_le _ _).trans hS
      _ = Real.sqrt M / (m * M * z.im ^ 2) := by field_simp


/-- HR3 holds: `VarBlockTrStmt` is (word for word) the type of H5a's `variance_blockTrace_le_form`. -/
theorem varBlockTrStmt_holds : VarBlockTrStmt := variance_blockTrace_le_form

/-- **Approximate Dyson equation** (HR4/RM4), unconditional. -/
theorem approx_dyson (hm : 0 < m) (hM : 0 < M) {σ : ℝ} (hσ : 0 < σ) (t : ℝ) {z : ℂ} (hz : 0 < z.im) :
    z.im ≤ (z - (σ : ℂ) ^ 2 * dysonS m M σ t z).im ∧
    ‖dysonS m M σ t z - RresC M t (z - (σ : ℂ) ^ 2 * dysonS m M σ t z)‖ ≤ dysonRate m M σ z.im ∧
    ‖dysonOmega m M σ t z - (z - (σ : ℂ) ^ 2 * dysonS m M σ t z)⁻¹‖ ≤ dysonRate m M σ z.im :=
  approx_dyson_of varBlockTrStmt_holds hm hM hσ t hz

end DysonEq

end LFPPSmallDisorder
