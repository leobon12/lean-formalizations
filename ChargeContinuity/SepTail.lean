import ChargeContinuity.SepEvents

/-!
# Sums of absolute values of Gaussian variables

`lgf_abs_sum_tail`: if the absolute values of all covariances of the variables `h φ_i` have sum at most `W`, then `P (∑ |h φ_i| ≥ t) ≤ 2^N exp (W/2 - t)`. This is the union over the signs in the proof of (4.6).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open HigherDimLFPP (Rd)
open HigherDimLQGMetric
open scoped NNReal

namespace ChargeContinuity.Sep

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ι : Type*} [Fintype ι]

/-- the sign of the index `i` for the set `s` -/
def sgn [DecidableEq ι] (s : Finset ι) (i : ι) : ℝ := if i ∈ s then 1 else -1

omit [Fintype ι] in
theorem abs_sgn [DecidableEq ι] (s : Finset ι) (i : ι) : |sgn s i| = 1 := by unfold sgn; split_ifs <;> simp

theorem abs_sum_tail [DecidableEq ι] {Y : ι → Ω → ℝ} {W : ℝ} (hY : ∀ s : Finset ι, ∃ v : ℝ≥0, (v : ℝ) ≤ W ∧ HasLaw (fun ω => ∑ i, sgn s i * Y i ω) (gaussianReal 0 v) P) (t : ℝ) :
    P.real {ω | t ≤ ∑ i, |Y i ω|} ≤ 2 ^ Fintype.card ι * Real.exp (W / 2 - t) := by
  have hsub : {ω | t ≤ ∑ i, |Y i ω|} ⊆ ⋃ s ∈ (Finset.univ : Finset (Finset ι)), {ω | t ≤ ∑ i, sgn s i * Y i ω} := by
    intro ω hω
    refine mem_iUnion₂.2 ⟨Finset.univ.filter fun i => 0 ≤ Y i ω, Finset.mem_univ _, ?_⟩
    have e : ∀ i, sgn (Finset.univ.filter fun i => 0 ≤ Y i ω) i * Y i ω = |Y i ω| := by
      intro i
      by_cases hi : 0 ≤ Y i ω
      · simp [sgn, hi, abs_of_nonneg hi]
      · simp [sgn, hi, abs_of_neg (not_le.1 hi)]
    simpa only [mem_ofPred_eq, e] using hω
  have h1 : ∀ s : Finset ι, P.real {ω | t ≤ ∑ i, sgn s i * Y i ω} ≤ Real.exp (W / 2 - t) := by
    intro s
    obtain ⟨v, hv, hl⟩ := hY s
    have hm := mgf_gaussianReal hl 1
    have hi : Integrable (fun ω => Real.exp (1 * ∑ i, sgn s i * Y i ω)) P := by
      rw [← mgf_pos_iff, hm]; exact Real.exp_pos _
    refine (measure_ge_le_exp_mul_mgf t zero_le_one hi).trans ?_
    rw [hm, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    linarith
  calc _ ≤ P.real (⋃ s ∈ (Finset.univ : Finset (Finset ι)), {ω | t ≤ ∑ i, sgn s i * Y i ω}) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ s : Finset ι, P.real {ω | t ≤ ∑ i, sgn s i * Y i ω} := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _s : Finset ι, Real.exp (W / 2 - t) := Finset.sum_le_sum fun s _ => h1 s
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, nsmul_eq_mul]; push_cast; rfl

variable {d : ℕ}

theorem lgf_abs_sum_tail {h : Ω → DistRd d} (hh : IsWholeSpaceLGF h P) (φ : ι → TestRd0 d) {W : ℝ} (hW : ∑ i, ∑ j, |logCovRd (φ i).1 (φ j).1| ≤ W) (t : ℝ) :
    P.real {ω | t ≤ ∑ i, |h ω (φ i).1|} ≤ 2 ^ Fintype.card ι * Real.exp (W / 2 - t) := by
  classical
  refine abs_sum_tail (fun s => ?_) t
  have hi : ∀ χ : TestRd d, Integrable χ := fun χ => χ.continuous.integrable_of_hasCompactSupport χ.hasCompactSupport
  have hsum : ∀ x, (∑ i, sgn s i • (φ i).1 : TestRd d) x = ∑ i, sgn s i * (φ i).1 x := by
    intro x
    have h1 : ∀ T : Finset ι, (∑ i ∈ T, sgn s i • (φ i).1 : TestRd d) x = ∑ i ∈ T, sgn s i * (φ i).1 x := by
      intro T
      induction T using Finset.induction_on with
      | empty => rfl
      | insert a T ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
    exact h1 _
  let Φ : TestRd0 d := ⟨∑ i, sgn s i • (φ i).1, by
    simp only [hsum]
    rw [integral_finsetSum _ fun i _ => (hi _).const_mul _]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h0 : ∫ x, (φ i).1 x = 0 := (φ i).2
    rw [integral_const_mul, h0, mul_zero]⟩
  have hΦ : ∀ ω, h ω Φ.1 = ∑ i, sgn s i * h ω (φ i).1 := fun ω => by
    change h ω (∑ i, sgn s i • (φ i).1) = _
    simp only [map_sum, map_smul, smul_eq_mul]
  have hg := hh.gaussian.hasGaussianLaw_eval Φ
  have hL : ∀ i, MemLp (fun ω => sgn s i * h ω (φ i).1) 2 P := fun i => ((hh.gaussian.hasGaussianLaw_eval (φ i)).memLp_two).const_mul _
  have hvar : Var[fun ω => h ω Φ.1; P] ≤ W := by
    rw [← covariance_self hg.aemeasurable]
    simp only [hΦ]
    rw [covariance_fun_sum_left hL (memLp_finsetSum _ fun i _ => hL i)]
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) hW
    rw [covariance_fun_sum_right hL (hL i)]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [covariance_const_mul_left, covariance_const_mul_right, hh.covariance_eq]
    refine (le_abs_self _).trans_eq ?_
    rw [abs_mul, abs_mul, abs_sgn, abs_sgn, one_mul, one_mul]
  refine ⟨Var[fun ω => h ω Φ.1; P].toNNReal, by rwa [Real.coe_toNNReal _ (variance_nonneg _ _)], ?_⟩
  simp only [← hΦ]
  refine ⟨hg.aemeasurable, ?_⟩
  rw [hg.map_eq_gaussianReal, hh.centered Φ]

end ChargeContinuity.Sep
