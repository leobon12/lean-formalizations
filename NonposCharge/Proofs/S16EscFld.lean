import NonposCharge.Proofs.S16EscGeo
import NonposCharge.Proofs.S02Pin
import NonposCharge.Proofs.S02IndScale
import NonposCharge.Proofs.S09ApxRed
import NonposCharge.Proofs.S11BindBasic
import PositiveQMetric.Bridges.F0.Gaussian

/-!
# Scaling and the factor `σ` in Lemma 16.24 (`lem:escmoment`)
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.S16Esc

/-! ### Tilted measures -/

section Tilt

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The image of a tilted measure under an isomorphism. -/
theorem tilted_map_equiv (μ : Measure α) (e : α ≃ᵐ β) (f : β → ℝ) : (μ.map e).tilted f = (μ.tilted fun u => f (e u)).map e := by
  refine Measure.ext_of_lintegral _ fun g _ => ?_
  rw [lintegral_map_equiv, lintegral_tilted, lintegral_tilted, lintegral_map_equiv, integral_map_equiv]

/-- An additive constant cancels. -/
theorem tilted_add_const (μ : Measure α) (f : α → ℝ) (c : ℝ) : (μ.tilted fun u => f u + c) = μ.tilted f := by
  unfold Measure.tilted
  congr 1
  funext x
  simp only [Real.exp_add, integral_mul_const]
  rw [mul_div_mul_right _ _ (Real.exp_pos c).ne']

end Tilt

variable {d : ℕ} [NeZero d] {K : NoiseKernel d}

/-! ### The Gaussian factor -/

/-- `h_{2^k}(0)` is centered Gaussian with variance at most `k log 2 + C`. -/
theorem exp_sphere_moment (hd : 3 ≤ d) : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (k : ℕ) (u : ℝ),
    ∫⁻ ω, ENNReal.ofReal (Real.exp (u * sphereAvg (S.h ω) ((2 : ℝ) ^ k) 0)) ∂P ≤ ENNReal.ofReal (Real.exp ((k * Real.log 2 + C₀) * u ^ 2 / 2)) := by
  obtain ⟨C₀, hC₀, h⟩ := Bridges.exists_abs_sphereIncrementVariance_sub_log_le (d := d) (by omega) 0
  refine ⟨C₀, hC₀, fun {Ω _ P} S k u => ?_⟩
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  have h1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hh := S.isNormalizedLGF_h hd
  have hlaw := Bridges.hasLaw_sphereAvg_sub (by omega) hh.1 one_pos h2 (0 : Space d) 0
  have hv := (abs_le.1 (h one_pos h1 (0 : Space d) 0 (by simp))).2
  rw [div_one, Real.log_pow] at hv
  set v := Bridges.sphereIncrementVariance d 1 (2 ^ k) (0 : Space d) 0 with hvdef
  have hv' : ((v.toNNReal : ℝ≥0) : ℝ) ≤ k * Real.log 2 + C₀ := by
    rw [Real.coe_toNNReal']
    exact max_le (by linarith) (by have := Real.log_pos one_lt_two; positivity)
  have hint : Integrable (fun ω => Real.exp (-u * (sphereAvg (S.h ω) 1 0 - sphereAvg (S.h ω) (2 ^ k) 0))) P := by
    have h3 := integrable_exp_mul_gaussianReal (μ := 0) (v := v.toNNReal) (-u)
    rw [← hlaw.map_eq] at h3
    exact h3.comp_aemeasurable hlaw.aemeasurable
  calc _ = ∫⁻ ω, ENNReal.ofReal (Real.exp (-u * (sphereAvg (S.h ω) 1 0 - sphereAvg (S.h ω) (2 ^ k) 0))) ∂P := by
        refine lintegral_congr_ae (hh.2.mono fun ω hω => ?_)
        simp only [hω]
        congr 2; ring
    _ = ENNReal.ofReal (mgf (fun ω => sphereAvg (S.h ω) 1 0 - sphereAvg (S.h ω) (2 ^ k) 0) P (-u)) :=
        (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => (Real.exp_pos _).le)).symm
    _ ≤ _ := by
        rw [mgf_gaussianReal hlaw]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        have := mul_le_mul_of_nonneg_right hv' (sq_nonneg u)
        rw [neg_sq]
        linarith

/-! ### Distances -/

omit [NeZero d] in
/-- The internal metric of `D_f` on any set is at most the infimum over the piecewise `C¹` paths. -/
theorem intDist_pathMet_le (ξ : ℝ) (f : C(Space d, ℝ)) (U : Set (Space d)) (x y : Space d) : intDist (pathMet ξ f) U x y ≤ weightedDistanceIn ξ f U x y := by
  by_cases hxy : x ∈ U ∧ y ∈ U
  · rw [intDist_pathMet ξ _ hxy.1 hxy.2]
    refine (S04.fieldLfppMetric_internal_eq_euclidean_weightedDistOn ξ _ U x y).ge.trans ?_
    exact fieldLfppMetric_internal_le_weightedDistanceIn ξ _ U x y
  · have h : weightedDistanceIn ξ f U x y = ∞ := by
      by_contra hne
      obtain ⟨Q, -⟩ := iInf_lt_iff.1 (lt_top_iff_ne_top.2 hne)
      exact hxy (Q.2.1.mem_of_mapsTo Q.2.2)
    rw [h]; exact le_top

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The factor `σ = 2^k e^{ξ c} a_m / a_n`. -/
def sig (ξ : ℝ) (k : ℕ) (c a a' : ℝ) : ℝ := (2 : ℝ) ^ k * (a' / a) * Real.exp (ξ * c)

/-- Step 1 for one outcome: `h_n(2^k x) = h'(x) + c`. -/
theorem dist_scaled_le (S : Setup K P) {ξ : ℝ} (hξ : 0 < ξ) (n k : ℕ) {ω : Ω} {g : C(Space d, ℝ)} {c a' : ℝ} (ha' : 0 < a')
    (h : ∀ x : Space d, S.ht n ω ((2 : ℝ) ^ k • x) = g x + c) (x y : Space d) :
    intDist (S.dTilde ξ n ω) (interior (escF k)) (dil d k x) (dil d k y) ≤
      ENNReal.ofReal (sig ξ k c (S.a ξ n) a') * (ENNReal.ofReal a'⁻¹ * weightedDistanceIn ξ g (omg d) x y) := by
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  have ha := S.a_pos hξ (n : ℝ≥0)
  have e : ENNReal.ofReal (((toPos (S.a ξ n))⁻¹ : PosReal) : ℝ) = ENNReal.ofReal (S.a ξ n)⁻¹ := by
    rw [Positive.coe_inv, coe_toPos ha]
  have h3 := S01.weightedDistanceIn_similarity ξ (S.ht n ω).continuous 0 h2 (omg d) x y
  simp only [zero_add, h] at h3
  rw [Bridges.weightedDistanceIn_add_const ξ g.continuous] at h3
  have h4 := image_omg_subset (d := d) k
  simp only [zero_add] at h4
  calc _ ≤ intDist (S.dTilde ξ n ω) ((fun u : Space d => (2 : ℝ) ^ k • u) '' omg d) (dil d k x) (dil d k y) := Bind.intDist_anti _ h4 _ _
    _ ≤ ENNReal.ofReal (S.a ξ n)⁻¹ * weightedDistanceIn ξ (S.ht n ω) ((fun u : Space d => (2 : ℝ) ^ k • u) '' omg d) (dil d k x) (dil d k y) := by
        rw [Setup.dTilde, Apx.intDist_smulMet, e]
        exact mul_le_mul' le_rfl (intDist_pathMet_le _ _ _ _ _)
    _ = _ := by
        rw [dil_apply, dil_apply, h3, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.2 ha).le,
          ← ENNReal.ofReal_mul (mul_pos (inv_pos.2 ha) h2).le, ← ENNReal.ofReal_mul (by unfold sig; positivity)]
        congr 2
        unfold sig
        field_simp

end NonposCharge.Proofs.S16Esc
