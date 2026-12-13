import LFPPSmallDisorder.Hess.SiteBalanceSpectral
import LFPPSmallDisorder.Hess.RMT.Resolvent

/-!
# H6b — speed-`m²` concentration (`HESS:RM8`) and exchangeability (`HESS:RM10`) of the site traces

Packet P-LS-H6b (ruling LS18) of `planning/PACKETS-LS.md`; LS-HESS §5 RM8, RM10 (blueprint `blueprint/LS-HESS.md`
L433–L451).

For `A(ζ) = blockA m M σ t (goeBlocks m M ζ)` with Mathlib's eigenbasis and an `L`-Lipschitz `f`, put
`modelTr m M σ t f j ζ = Tr(P_j f(A(ζ)))` (`siteTr`). Then

* **RM8** `modelTr_dev_le`: `ζ ↦ Tr(P_j f(A(ζ)))` is `√(2σ²L²)`-Lipschitz (RM7(b) with `|α| = m` and
  `‖A(ζ) − A(ζ')‖_F² ≤ (2σ²/m)|ζ − ζ'|²`, `SpectralPoint.frob_blockA_goe_sub_le`), so
  `P(|Tr P_j f(A) − E Tr P_j f(A)| > u) ≤ 2 exp(−u²/(4σ²L²))` (host `LQGMetric.GaussConc.{tail,lowerTail}_le_of_lipschitz`).
* **RM10** `integral_modelTr_eq`: `E Tr(P_j f(A)) = E Tr(P_0 f(A))` for every site `j`. The cyclic shift of the sites
  preserves `stdCoord` (`measurePreserving_piCongrLeft`) and conjugates `A` by `finRotate M ⊗ I` (`blockA_shift`,
  `cycleLap` is circulant), and the site trace moves to the next site (`siteTr_submatrix_prodCongr`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal

namespace LFPPSmallDisorder

namespace SiteBalance

variable {m M : ℕ}

/-- `Tr(P_j f(A(ζ)))` for `A(ζ) = σ ⊕_j G_j(ζ) − tL ⊗ I_m`, in Mathlib's eigenbasis. -/
def modelTr (m M : ℕ) (σ t : ℝ) (f : ℝ → ℝ) (j : Fin M) (ζ : Fin M × Fin m × Fin m → ℝ) : ℝ :=
  siteTr (blockA_goeBlocks_isHermitian (m := m) (M := M) σ t ζ).eigenvectorBasis
    (blockA_goeBlocks_isHermitian (m := m) (M := M) σ t ζ).eigenvalues f j

theorem sq_modelTr_sub_le (hm : 0 < m) (σ t : ℝ) {f : ℝ → ℝ} {L : ℝ} (hf : ∀ a b, |f a - f b| ≤ L * |a - b|)
    (j : Fin M) (ζ ζ' : Fin M × Fin m × Fin m → ℝ) :
    (modelTr m M σ t f j ζ - modelTr m M σ t f j ζ') ^ 2 ≤ 2 * σ ^ 2 * L ^ 2 * ∑ k, (ζ k - ζ' k) ^ 2 := by
  have hA := blockA_goeBlocks_isHermitian (m := m) (M := M) σ t ζ
  have hA' := blockA_goeBlocks_isHermitian (m := m) (M := M) σ t ζ'
  have h1 := sq_siteTr_sub_le hA (isEig_eigenvectorBasis hA) (isEig_eigenvectorBasis hA') hf j
  have h2 := SpectralPoint.frob_blockA_goe_sub_le (M := M) hm σ t ζ ζ'
  rw [Fintype.card_fin] at h1
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  calc (modelTr m M σ t f j ζ - modelTr m M σ t f j ζ') ^ 2
      ≤ m * L ^ 2 * ∑ x, ∑ y, (blockA m M σ t (goeBlocks m M ζ) - blockA m M σ t (goeBlocks m M ζ')) x y ^ 2 :=
        h1
    _ ≤ m * L ^ 2 * (2 * σ ^ 2 / m * ∑ k, (ζ k - ζ' k) ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 2 * σ ^ 2 * L ^ 2 * ∑ k, (ζ k - ζ' k) ^ 2 := by field_simp

/-- The Lipschitz constant `√(2σ²L²)` of `ζ ↦ Tr(P_j f(A(ζ)))`. -/
def lipConst (σ L : ℝ) : ℝ≥0 := ⟨Real.sqrt (2 * σ ^ 2 * L ^ 2), Real.sqrt_nonneg _⟩

theorem lipschitz_modelTr (hm : 0 < m) (σ t : ℝ) {f : ℝ → ℝ} {L : ℝ} (hf : ∀ a b, |f a - f b| ≤ L * |a - b|)
    (j : Fin M) :
    LipschitzWith (lipConst σ L) fun y : EuclideanSpace ℝ (Fin M × Fin m × Fin m) =>
      modelTr m M σ t f j y.ofLp := by
  refine LipschitzWith.of_dist_le_mul fun y y' => ?_
  rw [Real.dist_eq, EuclideanSpace.dist_eq]
  have h := sq_modelTr_sub_le hm σ t hf j y.ofLp y'.ofLp
  have hs : ∑ i, dist (y.ofLp i) (y'.ofLp i) ^ 2 = ∑ k, (y.ofLp k - y'.ofLp k) ^ 2 := by
    simp [Real.dist_eq, sq_abs]
  rw [hs]
  show |_| ≤ Real.sqrt (2 * σ ^ 2 * L ^ 2) * Real.sqrt (∑ k, (y.ofLp k - y'.ofLp k) ^ 2)
  rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt h

theorem measurePreserving_toLp (κ : Type) [Fintype κ] :
    MeasurePreserving (MeasurableEquiv.toLp 2 (κ → ℝ)) (stdCoord κ) (stdGaussian (EuclideanSpace ℝ κ)) := by
  refine ⟨(MeasurableEquiv.toLp 2 (κ → ℝ)).measurable, ?_⟩
  rw [MeasurableEquiv.coe_toLp]
  exact map_pi_eq_stdGaussian

theorem integral_stdCoord_eq (κ : Type) [Fintype κ] (g : (κ → ℝ) → ℝ) :
    ∫ ζ, g ζ ∂stdCoord κ = ∫ y, g y.ofLp ∂stdGaussian (EuclideanSpace ℝ κ) :=
  (measurePreserving_toLp κ).integral_comp' (fun y : EuclideanSpace ℝ κ => g y.ofLp)

/-- **RM8 (speed `m²` concentration of a site trace).** For `u ≥ 0`,
`P(u < |Tr P_j f(A) − E Tr P_j f(A)|) ≤ 2 exp(−u²/(2 · 2σ²L²))`. -/
theorem modelTr_dev_le (hm : 0 < m) (σ t : ℝ) {f : ℝ → ℝ} {L : ℝ} (hf : ∀ a b, |f a - f b| ≤ L * |a - b|)
    (j : Fin M) {u : ℝ} (hu : 0 ≤ u) :
    (stdCoord (Fin M × Fin m × Fin m)).real
        {ζ | u < |modelTr m M σ t f j ζ - ∫ ζ', modelTr m M σ t f j ζ' ∂stdCoord (Fin M × Fin m × Fin m)|}
      ≤ 2 * Real.exp (-u ^ 2 / (2 * (2 * σ ^ 2 * L ^ 2))) := by
  set κ := Fin M × Fin m × Fin m
  set F : EuclideanSpace ℝ κ → ℝ := fun y => modelTr m M σ t f j y.ofLp with hF
  have hlip := lipschitz_modelTr hm σ t hf j
  have hint : ∫ ζ', modelTr m M σ t f j ζ' ∂stdCoord κ = ∫ y, F y ∂stdGaussian (EuclideanSpace ℝ κ) :=
    integral_stdCoord_eq κ _
  have hL2 : ((lipConst σ L : ℝ≥0) : ℝ) ^ 2 = 2 * σ ^ 2 * L ^ 2 := by
    show Real.sqrt (2 * σ ^ 2 * L ^ 2) ^ 2 = _
    rw [Real.sq_sqrt (by positivity)]
  have hup := LQGMetric.GaussConc.tail_le_of_lipschitz hlip hu
  have hlo := LQGMetric.GaussConc.lowerTail_le_of_lipschitz hlip hu
  rw [hL2] at hup hlo
  rw [SpectralPoint.stdCoord_real_eq_preimage, hint]
  calc (stdGaussian (EuclideanSpace ℝ κ)).real
        (WithLp.ofLp ⁻¹' {ζ | u < |modelTr m M σ t f j ζ - ∫ y, F y ∂stdGaussian (EuclideanSpace ℝ κ)|})
      ≤ (stdGaussian (EuclideanSpace ℝ κ)).real
          ({y | u ≤ F y - ∫ y, F y ∂stdGaussian (EuclideanSpace ℝ κ)} ∪
            {y | F y - ∫ y, F y ∂stdGaussian (EuclideanSpace ℝ κ) ≤ -u}) := by
        refine measureReal_mono (fun y hy => ?_)
        have hy : u < |F y - ∫ y, F y ∂stdGaussian (EuclideanSpace ℝ κ)| := hy
        rcases le_or_gt 0 (F y - ∫ y, F y ∂stdGaussian (EuclideanSpace ℝ κ)) with h | h
        · left; show u ≤ _; rw [abs_of_nonneg h] at hy; linarith
        · right; show _ ≤ -u; rw [abs_of_neg h] at hy; linarith
    _ ≤ _ + _ := measureReal_union_le _ _
    _ ≤ Real.exp (-u ^ 2 / (2 * (2 * σ ^ 2 * L ^ 2))) + Real.exp (-u ^ 2 / (2 * (2 * σ ^ 2 * L ^ 2))) :=
        add_le_add hup hlo
    _ = 2 * Real.exp (-u ^ 2 / (2 * (2 * σ ^ 2 * L ^ 2))) := by ring

section Shift

/-- The cycle Laplacian is circulant. -/
theorem cycleLap_finRotate (i j : Fin M) : cycleLap M (finRotate M i) (finRotate M j) = cycleLap M i j := by
  simp only [cycleLap, of_apply, EmbeddingLike.apply_eq_iff_eq]

/-- The site shift `(j, a) ↦ (finRotate j, a)`. -/
abbrev siteShift (m M : ℕ) : Fin M × Fin m ≃ Fin M × Fin m := Equiv.prodCongr (finRotate M) (Equiv.refl (Fin m))

/-- The shift of the Gaussian coordinates `ζ ↦ ζ ∘ (finRotate ⊗ id ⊗ id)`. -/
def coordShift (m M : ℕ) (ζ : Fin M × Fin m × Fin m → ℝ) : Fin M × Fin m × Fin m → ℝ :=
  fun k => ζ (finRotate M k.1, k.2)

theorem blockA_shift (σ t : ℝ) (ζ : Fin M × Fin m × Fin m → ℝ) :
    blockA m M σ t (goeBlocks m M (coordShift m M ζ)) =
      (blockA m M σ t (goeBlocks m M ζ)).submatrix (siteShift m M) (siteShift m M) := by
  ext x y
  simp only [blockA, goeBlocks, coordShift, of_apply, submatrix_apply, siteShift, Equiv.prodCongr_apply,
    Prod.map, Equiv.refl_apply, EmbeddingLike.apply_eq_iff_eq, cycleLap_finRotate]

/-- The coordinate shift preserves `stdCoord`: `E g(ζ ∘ shift) = E g(ζ)`. -/
theorem integral_comp_coordShift (g : (Fin M × Fin m × Fin m → ℝ) → ℝ) :
    ∫ ζ, g (coordShift m M ζ) ∂stdCoord (Fin M × Fin m × Fin m) = ∫ ζ, g ζ ∂stdCoord (Fin M × Fin m × Fin m) := by
  have hΦ : ∀ (ζ : Fin M × Fin m × Fin m → ℝ),
      MeasurableEquiv.piCongrLeft (fun _ : Fin M × Fin m × Fin m => ℝ)
        (Equiv.prodCongr (finRotate M) (Equiv.refl (Fin m × Fin m))).symm ζ = coordShift m M ζ := by
    intro ζ
    funext a
    have := Equiv.piCongrLeft_apply_apply (P := fun _ : Fin M × Fin m × Fin m => ℝ)
      (Equiv.prodCongr (finRotate M) (Equiv.refl (Fin m × Fin m))).symm ζ
      (Equiv.prodCongr (finRotate M) (Equiv.refl (Fin m × Fin m)) a)
    simp only [Equiv.symm_apply_apply] at this
    exact this
  have hmp := measurePreserving_piCongrLeft (fun _ : Fin M × Fin m × Fin m => gaussianReal 0 1)
    (Equiv.prodCongr (finRotate M) (Equiv.refl (Fin m × Fin m))).symm
  have h := hmp.integral_comp' g
  simp only [hΦ] at h
  exact h

/-- The site trace of the shifted matrix is the site trace at the next site. -/
theorem modelTr_coordShift (σ t : ℝ) {f : ℝ → ℝ} {L : ℝ} (hf : ∀ a b, |f a - f b| ≤ L * |a - b|) (j : Fin M)
    (ζ : Fin M × Fin m × Fin m → ℝ) :
    modelTr m M σ t f j (coordShift m M ζ) = modelTr m M σ t f (finRotate M j) ζ := by
  have hA := blockA_goeBlocks_isHermitian (m := m) (M := M) σ t ζ
  have hB := blockA_goeBlocks_isHermitian (m := m) (M := M) σ t (coordShift m M ζ)
  have hw : IsEig ((blockA m M σ t (goeBlocks m M ζ)).submatrix (siteShift m M) (siteShift m M))
      hB.eigenvectorBasis hB.eigenvalues := by
    intro i
    rw [← blockA_shift]
    exact hB.mulVec_eigenvectorBasis i
  exact siteTr_submatrix_prodCongr hA (finRotate M) (isEig_eigenvectorBasis hA) hw hf j

/-- **RM10 (exchangeability).** `E Tr(P_j f(A))` does not depend on the site `j`. -/
theorem integral_modelTr_eq (σ t : ℝ) {f : ℝ → ℝ} {L : ℝ} (hf : ∀ a b, |f a - f b| ≤ L * |a - b|)
    (hM : 0 < M) (j : Fin M) :
    ∫ ζ, modelTr m M σ t f j ζ ∂stdCoord (Fin M × Fin m × Fin m) =
      ∫ ζ, modelTr m M σ t f ⟨0, hM⟩ ζ ∂stdCoord (Fin M × Fin m × Fin m) := by
  have hstep : ∀ i : Fin M, ∫ ζ, modelTr m M σ t f (finRotate M i) ζ ∂stdCoord (Fin M × Fin m × Fin m) =
      ∫ ζ, modelTr m M σ t f i ζ ∂stdCoord (Fin M × Fin m × Fin m) := by
    intro i
    rw [← integral_comp_coordShift (fun ζ => modelTr m M σ t f i ζ)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ζ => (modelTr_coordShift σ t hf i ζ).symm)
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  obtain ⟨n, hn⟩ := j
  induction n with
  | zero => rfl
  | succ n ih =>
    have hlt : n < M' := by omega
    rw [← ih (by omega), ← hstep ⟨n, by omega⟩, finRotate_of_lt hlt]

end Shift

end SiteBalance

end LFPPSmallDisorder
