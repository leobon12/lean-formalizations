import ThickPoints.QbDefs
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Schur's test for a continuous family of vectors (step M2)

`schur`: `φ : E → H` continuous, `B` bounded and measurable, `|⟨φ_v, φ_v'⟩| ≤ G (v - v')` on `B`, `G ≥ 0` integrable. Then
`∫_B ⟨φ_v, h⟩² dv ≤ (∫ G) ‖h‖²`.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace ThickPoints.Qb

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem integrableOn_bdd {F : Type*} [NormedAddCommGroup F] {B : Set E} (hB : Bornology.IsBounded B) {f : E → F} (hf : Continuous f) :
    IntegrableOn f B := (hf.continuousOn.integrableOn_compact hB.isCompact_closure).mono_set subset_closure

theorem integrable_prod {B : Set E} (hB : Bornology.IsBounded B) {f : E × E → ℝ} (hf : Continuous f) :
    Integrable f ((volume.restrict B).prod (volume.restrict B)) := by
  rw [Measure.prod_restrict]
  exact (hf.continuousOn.integrableOn_compact (hB.isCompact_closure.prod hB.isCompact_closure)).mono_set (prod_mono subset_closure subset_closure)

/-- The bound for the quadratic form. -/
theorem norm_sq_integral_le {B : Set E} (hB : Bornology.IsBounded B) (hBm : MeasurableSet B) {φ : E → H} (hφ : Continuous φ) {f : E → ℝ}
    (hf : Continuous f) {G : E → ℝ} (hG : Integrable G) (hG0 : ∀ x, 0 ≤ G x)
    (h : ∀ v ∈ B, ∀ v' ∈ B, |inner ℝ (φ v) (φ v')| ≤ G (v - v')) :
    ‖∫ v in B, f v • φ v‖ ^ 2 ≤ (∫ x, G x) * ∫ v in B, f v ^ 2 := by
  set K : E → E → ℝ := fun v v' => |inner ℝ (φ v) (φ v')| with hK
  have hKc : Continuous fun p : E × E => K p.1 p.2 := by fun_prop
  have hKs : ∀ v v', K v v' = K v' v := fun v v' => by simp only [hK, real_inner_comm]
  have hi : Integrable (fun v => f v • φ v) (volume.restrict B) := integrableOn_bdd hB (hf.smul hφ)
  have e1 : ‖∫ v in B, f v • φ v‖ ^ 2 = ∫ v in B, ∫ v' in B, f v * f v' * inner ℝ (φ v) (φ v') := by
    rw [← real_inner_self_eq_norm_sq, ← integral_inner hi]
    refine integral_congr_ae (.of_forall fun v => ?_)
    simp only
    rw [real_inner_comm, ← integral_inner hi]
    refine integral_congr_ae (.of_forall fun v' => ?_)
    simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    ring
  have i1 : Integrable (fun p : E × E => f p.1 ^ 2 * K p.1 p.2) ((volume.restrict B).prod (volume.restrict B)) :=
    integrable_prod hB (by fun_prop)
  have i2 : Integrable (fun p : E × E => f p.2 ^ 2 * K p.1 p.2) ((volume.restrict B).prod (volume.restrict B)) :=
    integrable_prod hB (by fun_prop)
  have i0 : Integrable (fun p : E × E => f p.1 * f p.2 * inner ℝ (φ p.1) (φ p.2)) ((volume.restrict B).prod (volume.restrict B)) :=
    integrable_prod hB (by fun_prop)
  have e2 : ∫ v in B, ∫ v' in B, f v' ^ 2 * K v v' = ∫ v in B, ∫ v' in B, f v ^ 2 * K v v' := by
    rw [integral_integral_swap i2]
    simp only [hKs]
  have e3 : ∫ v in B, ∫ v' in B, f v * f v' * inner ℝ (φ v) (φ v') ≤ ∫ v in B, ∫ v' in B, f v ^ 2 * K v v' := by
    have : ∫ v in B, ∫ v' in B, f v * f v' * inner ℝ (φ v) (φ v') ≤
        ∫ v in B, ∫ v' in B, (1 / 2 * (f v ^ 2 * K v v') + 1 / 2 * (f v' ^ 2 * K v v')) := by
      rw [integral_integral i0, integral_integral ((i1.const_mul _).add (i2.const_mul _))]
      refine integral_mono i0 ((i1.const_mul _).add (i2.const_mul _)) fun p => ?_
      have h1 : f p.1 * f p.2 * inner ℝ (φ p.1) (φ p.2) ≤ |f p.1 * f p.2| * K p.1 p.2 := by
        rw [hK, ← abs_mul]; exact le_abs_self _
      have h2 : |f p.1 * f p.2| ≤ 1 / 2 * f p.1 ^ 2 + 1 / 2 * f p.2 ^ 2 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (f p.1 + f p.2), sq_nonneg (f p.1 - f p.2)]
      have h3 : 0 ≤ K p.1 p.2 := abs_nonneg _
      simp only
      nlinarith [mul_le_mul_of_nonneg_right h2 h3]
    refine this.trans (le_of_eq ?_)
    rw [integral_integral_add (i1.const_mul _) (i2.const_mul _)]
    have half : ∀ F : E → E → ℝ, ∫ v in B, ∫ v' in B, 1 / 2 * F v v' = 1 / 2 * ∫ v in B, ∫ v' in B, F v v' := fun F => by
      rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun v => integral_const_mul _ _)
    rw [half fun v v' => f v ^ 2 * K v v', half fun v v' => f v' ^ 2 * K v v', e2]; ring
  rw [e1, ← integral_const_mul]
  refine e3.trans (setIntegral_mono_on i1.integral_prod_left ((integrableOn_bdd hB (hf.pow 2)).const_mul _) hBm fun v hv => ?_)
  rw [integral_const_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hGv : Integrable fun v' => G (v - v') := hG.comp_sub_left v
  calc ∫ v' in B, K v v' ≤ ∫ v' in B, G (v - v') :=
        setIntegral_mono_on (integrableOn_bdd hB (by fun_prop)) hGv.integrableOn hBm fun v' hv' => h v hv v' hv'
    _ ≤ ∫ v', G (v - v') := setIntegral_le_integral hGv (.of_forall fun _ => hG0 _)
    _ = ∫ x, G x := integral_sub_left_eq_self G volume v

/-- Schur's test, dual form. -/
theorem schur {B : Set E} (hB : Bornology.IsBounded B) (hBm : MeasurableSet B) {φ : E → H} (hφ : Continuous φ) {G : E → ℝ}
    (hG : Integrable G) (hG0 : ∀ x, 0 ≤ G x) (h : ∀ v ∈ B, ∀ v' ∈ B, |inner ℝ (φ v) (φ v')| ≤ G (v - v')) (x : H) :
    ∫ v in B, inner ℝ (φ v) x ^ 2 ≤ (∫ x, G x) * ‖x‖ ^ 2 := by
  have hf : Continuous fun v => inner ℝ (φ v) x := by fun_prop
  set I := ∫ v in B, inner ℝ (φ v) x ^ 2 with hI
  have hI0 : 0 ≤ I := integral_nonneg fun _ => sq_nonneg _
  have hc : 0 ≤ ∫ x, G x := integral_nonneg hG0
  have h1 := norm_sq_integral_le hB hBm hφ hf hG hG0 h
  have h2 : I = inner ℝ x (∫ v in B, inner ℝ (φ v) x • φ v) := by
    have hi : Integrable (fun v => inner ℝ (φ v) x • φ v) (volume.restrict B) := integrableOn_bdd hB (hf.smul hφ)
    rw [← integral_inner hi]
    refine integral_congr_ae (.of_forall fun v => ?_)
    simp only [inner_smul_right, real_inner_comm x, sq]
  have h3 : I ≤ ‖x‖ * ‖∫ v in B, inner ℝ (φ v) x • φ v‖ := h2 ▸ real_inner_le_norm _ _
  have h4 : I * I ≤ ((∫ x, G x) * ‖x‖ ^ 2) * I := by
    have := mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖x‖)
    nlinarith [mul_self_le_mul_self hI0 h3]
  rcases hI0.eq_or_lt with h5 | h5
  · rw [← h5]; positivity
  · exact le_of_mul_le_mul_right h4 h5

end ThickPoints.Qb
