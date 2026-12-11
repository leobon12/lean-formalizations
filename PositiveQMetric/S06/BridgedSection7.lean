import PositiveQMetric.S06.BridgedFinal
import PositiveQMetric.Prelim.E22ReferenceFamily
import PositiveQMetric.S07.Inputs

/-!
# §7's inputs from §6 (Corollary 6.3, (6.6)), sharp model, with no input

PR-SV-07 names two §6 inputs (`S07/Inputs.lean`): `S06ReferenceMomentInput` ((6.6) at the
reference geometry `(0, e₁; (-2,2)ᵈ)`, for the distance `lfppDistance`) and
`S06PointMomentRateInput` ((6.6) at one fixed buffered geometry `(x, y; V)`; §7 uses
`(0, e₁; (-3/2,3/2)ᵈ)`). Both are proved here for every dyadic realization of the sharp field, at
`Q = (1+γ)/ξ` with `γ` the limit of the normalized log reference medians, from
`s06_corollary63_unconditional` (no input):

* `s06_referenceMomentInput_sharp` (through E-22's `e22ReferenceFamily`);
* `s06_pointMomentRateInput_sharp` (every member of an E-22 buffered family);
* `s06SmallReferenceFamily`, `s06_pointMomentRateInput_sharp_small`: the geometry
  `(0, e₁; (-3/2,3/2)ᵈ)` used by §7's `UpperMoment` (segment `[0,e₁]`, clearance `1/2`).
-/

set_option autoImplicit false

noncomputable section

open Set MeasureTheory Filter Topology
open HigherDimLFPP
open scoped ENNReal NNReal

namespace PositiveQMetric

open Interfaces Assembly
open HigherDimLQGMetric.DGZ (IsDyadicRealization)

/-- `(0, e₁; (-3/2,3/2)ᵈ)`: one polygonal segment `[0, e₁]`, clearance `1/2`, separation `1`. -/
def s06SmallReferenceFamily (d : ℕ) (hd : 0 < d) : E22BufferedFamily d Unit where
  x := fun _ => 0
  y := fun _ => e₁ d
  domain := fun _ => HigherDimLFPP.DGZ.obox (0 : Space d) (3 / 2)
  isOpen := fun _ => HigherDimLFPP.DGZ.isOpen_obox 0 (3 / 2)
  R := 2 * Real.sqrt (d : ℝ)
  R_pos := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  bounded := by
    intro _ z hz
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i, ‖z i‖ ^ 2 ≤ (d : ℝ) * 2 ^ 2 := by
      calc ∑ i, ‖z i‖ ^ 2 ≤ ∑ _i : Fin d, (2 : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [Real.norm_eq_abs]
            have h := hz i
            simp only [PiLp.zero_apply, sub_zero] at h
            exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
        _ = (d : ℝ) * 2 ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc √(∑ i, ‖z i‖ ^ 2) ≤ √((d : ℝ) * 2 ^ 2) := Real.sqrt_le_sqrt hsum
      _ = 2 * √(d : ℝ) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2),
            mul_comm]
  separation := 1
  separation_pos := one_pos
  separated := fun _ => by rw [sub_zero, norm_e₁ hd]
  clearance := 1 / 2
  clearance_pos := by norm_num
  segments := 1
  segments_pos := one_pos
  vertex := fun _ j => if j = 0 then 0 else e₁ d
  start := fun _ => by simp
  finish := fun _ => by simp
  buffer := by
    intro _ j hj t ht w hw i
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [↓reduceIte, one_ne_zero, AffineMap.lineMap_apply_module,
      smul_zero, zero_add] at hw
    have hwi : |w i - (t • e₁ d) i| < 1 / 2 :=
      lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (w - t • e₁ d) i)
        (by simpa [dist_eq_norm] using hw)
    have hei : |(t • e₁ d) i| ≤ 1 := by
      rw [PiLp.smul_apply, e₁_ofLp, smul_eq_mul, abs_mul, abs_of_nonneg ht.1]
      split_ifs <;> simp [ht.2]
    have htri : |w i| ≤ |w i - (t • e₁ d) i| + |(t • e₁ d) i| := by
      simpa using abs_add_le (w i - (t • e₁ d) i) ((t • e₁ d) i)
    simp only [PiLp.zero_apply, sub_zero]
    linarith

/-- **§7's `S06PointMomentRateInput` for every member of an E-22 buffered family** (sharp
field, `Q = (1+γ)/ξ`), with no input. -/
theorem s06_pointMomentRateInput_sharp (pr : Parameters) (K : NoiseKernel pr.d) {ι : Type*}
    (G : E22BufferedFamily pr.d ι) (i : ι) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {W : WhiteNoiseIndex pr.d → Ω → ℝ} {Y : ℕ → Space pr.d → Ω → ℝ}
    (hY : IsDyadicRealization K.1 P W Y) {γ : ℝ}
    (hγ : Tendsto (fun n : ℕ => Real.log (LQGMetric.lowerQuantile
        (P.map fun ω => HigherDimLFPP.lfppDistance pr.d pr.ξ.1 (fun z => Y n z ω)) 2⁻¹) /
          Real.log 2 / n) atTop (𝓝 γ))
    {p : ℝ} (hp : 0 < p) (hpQ : p < 2 * ((1 + γ) / pr.ξ.1) / pr.ξ.1) :
    S06PointMomentRateInput P (s06SharpOf hY) pr.ξ.1 p ((1 + γ) / pr.ξ.1) (G.domain i) (G.x i)
      (G.y i) := by
  have hd := pr.dimension
  have : NeZero pr.d := ⟨by omega⟩
  have hQ : 0 < (1 + γ) / pr.ξ.1 := s06_pos_of_lt_two_mul_div pr.ξ.2 hp hpQ
  have hQ' : 0 < 1 + γ := by
    have := mul_pos hQ pr.ξ.2
    rwa [div_mul_cancel₀ _ pr.ξ.2.ne'] at this
  obtain ⟨hlim, -⟩ := s06_corollary63_unconditional pr K G hY hγ hp hpQ (q := 1 / 2)
    (by norm_num) (by norm_num)
  have hint := (s04PointMomentUpperInput_sharp hd K pr.ρ hY pr.ξ.2 G hγ hQ' hp hpQ).1
  refine ⟨fun n => hint n i, ?_⟩
  have h := s06_tendsto_log_div_of_log2 (N := id) (chi := 1 - pr.ξ.1 * ((1 + γ) / pr.ξ.1))
    (f := fun n => Real.log ((∫ ω, (HigherDimLFPP.lfppDistOn pr.ξ.1 (fun z => Y n z ω)
      (G.domain i) (G.x i) (G.y i)) ^ p ∂P) ^ (1 / p)))
    ((hlim i).congr fun n => by simp only [id, mul_comm])
  exact h

/-- **§7's `S06ReferenceMomentInput`** ((6.6) at the reference geometry, sharp field,
`Q = (1+γ)/ξ`), with no input. -/
theorem s06_referenceMomentInput_sharp (pr : Parameters) (K : NoiseKernel pr.d) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex pr.d → Ω → ℝ}
    {Y : ℕ → Space pr.d → Ω → ℝ} (hY : IsDyadicRealization K.1 P W Y) {γ : ℝ}
    (hγ : Tendsto (fun n : ℕ => Real.log (LQGMetric.lowerQuantile
        (P.map fun ω => HigherDimLFPP.lfppDistance pr.d pr.ξ.1 (fun z => Y n z ω)) 2⁻¹) /
          Real.log 2 / n) atTop (𝓝 γ))
    {p : ℝ} (hp : 0 < p) (hpQ : p < 2 * ((1 + γ) / pr.ξ.1) / pr.ξ.1) :
    S06ReferenceMomentInput P Y pr.ξ.1 p ((1 + γ) / pr.ξ.1) := by
  have hd0 : 0 < pr.d := by have := pr.dimension; omega
  obtain ⟨hint, hlim⟩ := s06_pointMomentRateInput_sharp pr K (e22ReferenceFamily pr.d hd0) ()
    hY hγ hp hpQ
  have he : ∀ n ω, HigherDimLFPP.lfppDistance pr.d pr.ξ.1 (fun x => Y n x ω) =
      HigherDimLFPP.lfppDistOn pr.ξ.1 (s06SharpOf hY n ω) (cube pr.d) 0 (e₁ pr.d) :=
    fun n ω => HigherDimLFPP.lfppDistance_eq_lfppDistOn pr.d pr.ξ.1 _
  refine ⟨fun n => ?_, ?_⟩
  · simp_rw [he]
    exact hint n
  · simp_rw [he]
    exact hlim

/-- **§7's `S06PointMomentRateInput` at `(0, e₁; (-3/2,3/2)ᵈ)`** (the geometry of §7's
`UpperMoment`), sharp field, with no input. -/
theorem s06_pointMomentRateInput_sharp_small (pr : Parameters) (K : NoiseKernel pr.d) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex pr.d → Ω → ℝ}
    {Y : ℕ → Space pr.d → Ω → ℝ} (hY : IsDyadicRealization K.1 P W Y) {γ : ℝ}
    (hγ : Tendsto (fun n : ℕ => Real.log (LQGMetric.lowerQuantile
        (P.map fun ω => HigherDimLFPP.lfppDistance pr.d pr.ξ.1 (fun z => Y n z ω)) 2⁻¹) /
          Real.log 2 / n) atTop (𝓝 γ))
    {p : ℝ} (hp : 0 < p) (hpQ : p < 2 * ((1 + γ) / pr.ξ.1) / pr.ξ.1) :
    S06PointMomentRateInput P (s06SharpOf hY) pr.ξ.1 p ((1 + γ) / pr.ξ.1)
      (HigherDimLFPP.DGZ.obox (0 : Space pr.d) (3 / 2)) 0 (e₁ pr.d) := by
  have hd0 : 0 < pr.d := by have := pr.dimension; omega
  exact s06_pointMomentRateInput_sharp pr K (s06SmallReferenceFamily pr.d hd0) () hY hγ hp hpQ

end PositiveQMetric

#print axioms PositiveQMetric.s06_pointMomentRateInput_sharp
#print axioms PositiveQMetric.s06_referenceMomentInput_sharp
#print axioms PositiveQMetric.s06_pointMomentRateInput_sharp_small
