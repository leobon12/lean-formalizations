import NonposCharge.Defs.S13
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# The derivatives of `√(ε² + |ζ|²)`, uniformly in `ε` (for Lemma 13.1(a))
-/

set_option autoImplicit false
noncomputable section
open Filter Topology Set
open scoped ContDiff Nat

namespace NonposCharge.Proofs.S13Res

section Hom
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A function which is smooth off `0` and homogeneous of degree `k` has `|z|^i |D^i H(z)| ≤ C |z|^k`. -/
theorem exists_hom_bound {H : V → ℝ} {k : ℕ} (hs : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ H z) (hh : ∀ c : ℝ, 0 < c → ∀ z, H (c • z) = c ^ k * H z) (i : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, z ≠ 0 → ‖z‖ ^ i * ‖iteratedFDeriv ℝ i H z‖ ≤ C * ‖z‖ ^ k := by
  have hc : ContinuousOn (iteratedFDeriv ℝ i H) (Metric.sphere 0 1) := fun z hz => by
    have hz0 : z ≠ 0 := fun h => by simp [h] at hz
    exact ((hs z hz0).iteratedFDeriv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : V) 1).exists_bound_of_continuousOn hc
  refine ⟨max C 0, le_max_right _ _, fun z hz => ?_⟩
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  set c : ℝ := ‖z‖⁻¹ with hcdef
  have hc0 : 0 < c := inv_pos.2 hn
  let g : V ≃L[ℝ] V := ContinuousLinearEquiv.smulLeft (Units.mk0 c hc0.ne')
  have hg : ∀ x, g x = c • x := fun x => rfl
  have hgn : ‖(g : V →L[ℝ] V)‖ ≤ c := ContinuousLinearMap.opNorm_le_bound _ hc0.le fun x => by
    rw [ContinuousLinearEquiv.coe_coe, hg, norm_smul, Real.norm_of_nonneg hc0.le]
  have h1 : H = fun x => ‖z‖ ^ k • (H ∘ g) x := by
    funext x
    rw [Function.comp_apply, hg, hh c hc0, smul_eq_mul, ← mul_assoc, ← mul_pow, hcdef, mul_inv_cancel₀ hn.ne', one_pow, one_mul]
  have h2 : ContDiffAt ℝ i (H ∘ g) z := by
    refine ContDiffAt.comp z ((hs (g z) ?_).of_le (by exact_mod_cast le_top)) g.contDiff.contDiffAt
    rw [hg]; exact smul_ne_zero hc0.ne' hz
  have h3 : ‖iteratedFDeriv ℝ i H (g z)‖ ≤ max C 0 := (hC _ (by rw [mem_sphere_zero_iff_norm, hg, norm_smul, Real.norm_of_nonneg hc0.le, hcdef, inv_mul_cancel₀ hn.ne'])).trans (le_max_left _ _)
  have h5 : iteratedFDeriv ℝ i (H ∘ g) z = (iteratedFDeriv ℝ i H (g z)).compContinuousLinearMap fun _ => (g : V →L[ℝ] V) := by
    have := g.iteratedFDerivWithin_comp_right H uniqueDiffOn_univ (x := z) (mem_univ _) i
    simpa only [preimage_univ, iteratedFDerivWithin_univ] using this
  have h4 : ‖iteratedFDeriv ℝ i H z‖ ≤ ‖z‖ ^ k * (max C 0 * c ^ i) := by
    conv_lhs => rw [h1]
    rw [show (fun x => ‖z‖ ^ k • (H ∘ g) x) = ‖z‖ ^ k • (H ∘ g) from rfl, iteratedFDeriv_const_smul_apply h2, h5, norm_smul, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_) (by positivity)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    gcongr
  calc ‖z‖ ^ i * ‖iteratedFDeriv ℝ i H z‖ ≤ ‖z‖ ^ i * (‖z‖ ^ k * (max C 0 * c ^ i)) := by gcongr
    _ = (‖z‖ * c) ^ i * (max C 0 * ‖z‖ ^ k) := by rw [mul_pow]; ring
    _ = _ := by rw [hcdef, mul_inv_cancel₀ hn.ne', one_pow, one_mul]

end Hom

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `√(ε² + |ζ|²)`. -/
def ne (ε : ℝ) (ζ : E) : ℝ := ‖WithLp.toLp 2 (ε, ζ)‖

omit [FiniteDimensional ℝ E] in
set_option linter.unusedSectionVars false in
theorem ne_eq (ε : ℝ) (ζ : E) : ne ε ζ = √(ε ^ 2 + ‖ζ‖ ^ 2) := by
  rw [ne, WithLp.prod_norm_eq_of_L2]; simp

omit [FiniteDimensional ℝ E] in
theorem ne_pos {ε : ℝ} (hε : 0 < ε) (ζ : E) : 0 < ne ε ζ := by rw [ne_eq]; positivity

omit [FiniteDimensional ℝ E] in
theorem norm_le_ne (ε : ℝ) (ζ : E) : ‖ζ‖ ≤ ne ε ζ := by
  rw [ne_eq]; exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ε])

omit [FiniteDimensional ℝ E] in
theorem contDiff_ne {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (ne ε : E → ℝ) := by
  have : (ne ε : E → ℝ) = fun ζ => √(ε ^ 2 + ‖ζ‖ ^ 2) := funext (ne_eq ε)
  rw [this]
  exact (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun ζ => by positivity

/-- `r^i |D^i r^k| ≤ C r^k` for `r = √(ε² + |ζ|²)`, uniformly in `ε`. -/
theorem exists_ne_bound (k i : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ ζ : E, ne ε ζ ^ i * ‖iteratedFDeriv ℝ i (fun ζ => ne ε ζ ^ k) ζ‖ ≤ C * ne ε ζ ^ k := by
  obtain ⟨C, hC0, hC⟩ := exists_hom_bound (V := WithLp 2 (ℝ × E)) (H := fun z => ‖z‖ ^ k) (k := k) (fun z hz => (contDiffAt_norm ℝ hz).pow k)
    (fun c hc z => by rw [norm_smul, Real.norm_of_nonneg hc.le, mul_pow]) i
  refine ⟨C, hC0, fun ε hε ζ => ?_⟩
  let J : E →L[ℝ] WithLp 2 (ℝ × E) := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ E)
  have hJ : ∀ ζ, J ζ = WithLp.toLp 2 (0, ζ) := fun ζ => rfl
  have hJn : ‖J‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [hJ, WithLp.prod_norm_eq_of_L2]; simp
  set b : WithLp 2 (ℝ × E) := WithLp.toLp 2 (ε, 0)
  have hb : ∀ ζ, b + J ζ = WithLp.toLp 2 (ε, ζ) := fun ζ => by rw [hJ, ← WithLp.toLp_add]; simp
  have hz : WithLp.toLp 2 (ε, ζ) ≠ 0 := norm_pos_iff.1 (ne_pos hε ζ)
  have h1 : (fun ζ : E => ne ε ζ ^ k) = (fun z => ‖b + z‖ ^ k) ∘ J := by funext ζ; rw [Function.comp_apply, hb]; rfl
  have h3 : ‖iteratedFDeriv ℝ i (fun ζ => ne ε ζ ^ k) ζ‖ ≤ ‖iteratedFDeriv ℝ i (fun z : WithLp 2 (ℝ × E) => ‖z‖ ^ k) (WithLp.toLp 2 (ε, ζ))‖ := by
    have ho : IsOpen {z : WithLp 2 (ℝ × E) | b + z ≠ 0} := isOpen_ne.preimage (continuous_const.add continuous_id)
    have hpre : J ⁻¹' {z : WithLp 2 (ℝ × E) | b + z ≠ 0} = univ := eq_univ_of_forall fun x => by
      change b + J x ≠ 0
      rw [hb]; exact norm_pos_iff.1 (ne_pos hε x)
    have hmem : J ζ ∈ {z : WithLp 2 (ℝ × E) | b + z ≠ 0} := by
      change b + J ζ ≠ 0
      rw [hb]; exact hz
    have hf : ContDiffOn ℝ ∞ (fun z => ‖b + z‖ ^ k) {z : WithLp 2 (ℝ × E) | b + z ≠ 0} := fun z hz =>
      (((contDiff_const.add contDiff_id).contDiffAt.norm ℝ hz).pow k).contDiffWithinAt
    have h2 := J.iteratedFDerivWithin_comp_right hf ho.uniqueDiffOn (by rw [hpre]; exact uniqueDiffOn_univ) (x := ζ) hmem (i := i) (by exact_mod_cast le_top)
    rw [hpre, iteratedFDerivWithin_univ, iteratedFDerivWithin_of_isOpen i ho hmem, iteratedFDeriv_comp_add_left (f := fun z : WithLp 2 (ℝ × E) => ‖z‖ ^ k), hb] at h2
    rw [h1, h2]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hJn)
  exact (mul_le_mul_of_nonneg_left h3 (by have := ne_pos hε ζ; positivity)).trans (hC _ hz)

end NonposCharge.Proofs.S13Res
