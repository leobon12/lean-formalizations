import NonposCharge.Defs.S16
import NonposCharge.Proofs.S02PathArm
import NonposCharge.Proofs.S09StaA
import NonposCharge.Proofs.S14TaiLab
import NonposCharge.Proofs.S16Pol
import NonposCharge.Proofs.S16Rea
import NonposCharge.Proofs.S16SmaCov

/-!
# Proposition 16.15 (`prop:polar`): polar sets

`cell_le_dist`: a path from `C_r(z)` to the complement of `C_{2r}(z)°` crosses the shell, so the variable of Lemma 16.13 is at most its length.
`ae_singular_bar`: the union bound over the covers of Lemma 16.14, for the input `H_{0,∞}`. `polar_sets`: axiom (A3) and Lemma 16.1.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLQGMetric.DGZ
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs

variable {d : ℕ}

/-- The internal distance across the shell is at most the distance of a point in `C_r(z)` and a point outside `C_{2r}(z)°`. -/
theorem shell_le_dist {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) {r : ℝ} (hr : 0 < r) {z x y : Space d}
    (hx : x ∈ cbox z r) (hy : y ∉ obox z (2 * r)) :
    intSetDist D (cbox z (2 * r) \ obox z r) (lsph z r) (lsph z (2 * r)) ≤ D (x, y) := by
  rw [← hD.isLength x y, internalEDist]
  refine le_iInf fun γ => ?_
  set Q : ℝ → Space d := D.val ∘ γ.1.extend with hQd
  have hQ : D.IsCurve Q 0 1 := ⟨zero_le_one, γ.1.continuous_extend.continuousOn⟩
  change _ ≤ D.len Q 0 1
  have hQ0 : Q 0 = x := by simp [hQd]
  have hQ1 : Q 1 = y := by simp [hQd]
  obtain ⟨a, ha, b, hb, hab, hU, h⟩ := exists_arm (isCurve_continuousOn hD hQ) z hr (by linarith : r < 2 * r) ⟨0, by simp, by rwa [hQ0]⟩
    ⟨1, by simp, by rwa [hQ1]⟩
  have hsub : D.IsCurve Q a b := ⟨hab.le, hQ.2.mono (Icc_subset_Icc ha.1 hb.2)⟩
  have h1 : intDist D (cbox z (2 * r) \ obox z r) (Q a) (Q b) ≤ D.len Q 0 1 :=
    (intDist_le_len hsub hU).trans (curveLength_mono (D.pt ∘ Q) ha.1 hb.2)
  rcases h with h | h
  · exact (iInf₂_le_of_le (Q a) h.1 (iInf₂_le (Q b) h.2)).trans h1
  · refine (iInf₂_le_of_le (Q b) h.2 (iInf₂_le (Q a) h.1)).trans (le_trans (le_of_eq ?_) h1)
    exact internalEDist_comm _ _ _

/-- The variable of Lemma 16.13 for one outcome. -/
theorem cell_le_dist {D : ExtMetric (Space d)} (hD : IsLocallyRegular D) {ξ : ℝ} (hξ : 0 < ξ) {f : Space d → ℝ} (hf : Continuous f)
    {r : ℝ} (hr : 0 < r) {z x y : Space d} (hx : x ∈ cbox z r) (hy : y ∉ obox z (2 * r)) :
    (⨅ u ∈ cbox z (3 * r), ENNReal.ofReal (Real.exp (ξ * f u))) *
      intSetDist (weylMet D fun x => Real.exp (-ξ * f x)) (cbox z (2 * r) \ obox z r) (lsph z r) (lsph z (2 * r)) ≤ D (x, y) := by
  obtain ⟨u, hu, hmin⟩ := (isCompact_cbox z (3 * r)).exists_isMinOn ⟨z, fun i => by simpa using by positivity⟩ hf.continuousOn
  have h1 := intSetDist_weylMet_le_mul hD (w := fun x => Real.exp (-ξ * f x)) (by fun_prop) (fun _ => Real.exp_pos _)
    (U := cbox z (2 * r) \ obox z r) (A := lsph z r) (A' := lsph z (2 * r)) (Real.exp_pos (-ξ * f u)) (fun v hv => by
      have h2 : f u ≤ f v := hmin (show v ∈ cbox z (3 * r) from fun i => (hv.1 i).trans (by linarith))
      exact Real.exp_le_exp.2 (by nlinarith))
  calc _ ≤ ENNReal.ofReal (Real.exp (ξ * f u)) * (ENNReal.ofReal (Real.exp (-ξ * f u)) * D (x, y)) :=
        mul_le_mul' (iInf₂_le u hu) (h1.trans (mul_le_mul' le_rfl (shell_le_dist hD hr hx hy)))
    _ = D (x, y) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero,
          ENNReal.ofReal_one, one_mul]

/-- A singular point of `D` is singular for `w · D`. -/
theorem weyl_eq_top {D : ExtMetric (Space d)} {w : Space d → ℝ} {x y : Space d} (h : D (x, y) = ∞) : weyl D w (x, y) = ∞ := by
  refine top_le_iff.1 (le_weyl fun P a b hP hL ha hb => absurd (top_le_iff.1 ?_) hL)
  simp only at ha hb
  rw [← h, ← ha, ← hb]
  exact D.le_len P hP.1

section

variable [NeZero d] {K : NoiseKernel d}

/-- Step 1 for one set of finite measure and one level `L`, one distance `ϱ`. -/
theorem null_short_path (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ < 0)
    {X : Distribution d → LSCMetric (Space d)} (hX : IsStrongExpMetric ξ (charge K ξ) X) {F : Set (Space d)}
    (hF : μH[charge K ξ ^ 2 / 2] F < ∞) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P)
    {L ϱ : ℝ} (hL : 0 < L) (hϱ : 0 < ϱ) :
    P {ω | IsLocallyRegular (S.barMet X ω) ∧ ∃ x ∈ F, ∃ y, y ∉ obox x ϱ ∧ S.barMet X ω (x, y) ≤ ENNReal.ofReal L} = 0 := by
  set s : ℝ := charge K ξ ^ 2 / 2 with hs
  have hs0 : 0 < s := by have := sq_pos_of_neg hq; positivity
  obtain ⟨C, hC, hcell⟩ := one_cell hd hξ hq hX hL
  set M : ℝ≥0∞ := ENNReal.ofReal ((4 : ℝ) ^ s) * (μH[s] F + 2) with hM
  have hMt : M ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨hF.ne, by simp⟩)
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (C * (n : ℝ) ^ (-(1 / 2) : ℝ)) * M) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => C * (n : ℝ) ^ (-(1 / 2) : ℝ)) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop).const_mul C
    simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h1) (Or.inr hMt)
  have hsmall : ∀ᶠ n : ℕ in atTop, 3 * (2 : ℝ) ^ (-(n : ℝ)) < ϱ := by
    have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)).const_mul (3 : ℝ)
    rw [mul_zero] at h2
    refine (h2.congr fun i => ?_).eventually_lt_const hϱ
    rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, inv_pow]
  refine le_antisymm (ge_of_tendsto hlim ?_) zero_le
  filter_upwards [hsmall, eventually_ge_atTop 1] with n hn hn1
  obtain ⟨J, hJn, hJF, hJs⟩ := dyadic_cover hs0 hF n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  calc _ ≤ P (⋃ p : J, {ω | (⨅ u ∈ cbox (latPt ((2 : ℝ) ^ (-(p.1.1 : ℝ))) p.1.2) (3 * (2 : ℝ) ^ (-(p.1.1 : ℝ))),
          ENNReal.ofReal (Real.exp (ξ * S.H 0 p.1.1 u ω))) *
            S.cellCross ξ X p.1.1 (latPt ((2 : ℝ) ^ (-(p.1.1 : ℝ))) p.1.2) ω ≤ ENNReal.ofReal L}) := by
        refine measure_mono ?_
        rintro ω ⟨hreg, x, hx, y, hy, hxy⟩
        obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (hJF hx)
        refine mem_iUnion.2 ⟨⟨p, hp⟩, ?_⟩
        have hr : (0 : ℝ) < (2 : ℝ) ^ (-(p.1 : ℝ)) := by positivity
        have hle : (2 : ℝ) ^ (-(p.1 : ℝ)) ≤ (2 : ℝ) ^ (-(n : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg (by exact_mod_cast hJn p hp))
        have hy' : y ∉ obox (latPt ((2 : ℝ) ^ (-(p.1 : ℝ))) p.2) (2 * (2 : ℝ) ^ (-(p.1 : ℝ))) := fun h => hy fun i => by
          have h1 := h i
          have h2 := hxp i
          rw [abs_lt] at h1 ⊢
          rw [abs_le] at h2
          constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
        have h3 := cell_le_dist hreg hξ (S.continuous_H (Nat.cast_nonneg p.1) ω) hr hxp hy'
        have e2 : (2 : ℝ) * (2 : ℝ) ^ (-(p.1 : ℝ)) = (2 : ℝ) ^ (1 - (p.1 : ℝ)) := by
          rw [sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_one]
        rw [e2] at h3
        exact h3.trans hxy
    _ ≤ ∑' p : J, ENNReal.ofReal (C * (n : ℝ) ^ (-(1 / 2) : ℝ)) * ENNReal.ofReal ((2 : ℝ) ^ (-(s * (p.1.1 : ℝ)))) := by
        refine (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun p => ?_)
        have hnp : n ≤ p.1.1 := hJn p.1 p.2
        refine (hcell S _ p.1.1 (hn1.trans hnp)).trans ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h4 : (p.1.1 : ℝ) ^ (-(1 / 2) : ℝ) ≤ (n : ℝ) ^ (-(1 / 2) : ℝ) :=
          Real.rpow_le_rpow_of_nonpos hn0 (by exact_mod_cast hnp) (by norm_num)
        calc _ ≤ C * (2 : ℝ) ^ (-(s * (p.1.1 : ℝ))) * (n : ℝ) ^ (-(1 / 2) : ℝ) := mul_le_mul_of_nonneg_left h4 (by positivity)
          _ = _ := by ring
    _ ≤ ENNReal.ofReal (C * (n : ℝ) ^ (-(1 / 2) : ℝ)) * M := by
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul' le_rfl hJs

/-- Step 1: the input `H_{0,∞}`. -/
theorem ae_singular_bar (hd : 3 ≤ d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ < 0)
    {X : Distribution d → LSCMetric (Space d)} (hX : IsStrongExpMetric ξ (charge K ξ) X) {E : Set (Space d)}
    (hE : SigmaFiniteHausdorff (charge K ξ ^ 2 / 2) E) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) :
    ∀ᵐ ω ∂P, ∀ x ∈ E, IsSingular (S.barMet X ω) x := by
  obtain ⟨F, hEF, hF⟩ := hE
  have h : ∀ᵐ ω ∂P, ∀ k L N : ℕ, ¬ (IsLocallyRegular (S.barMet X ω) ∧
      ∃ x ∈ F k, ∃ y, y ∉ obox x (1 / ((N : ℝ) + 1)) ∧ S.barMet X ω (x, y) ≤ ENNReal.ofReal ((L : ℝ) + 1)) :=
    ae_all_iff.2 fun k => ae_all_iff.2 fun L => ae_all_iff.2 fun N => by
      rw [ae_iff]
      simpa only [not_not] using null_short_path hd hξ hq hX (hF k) S (L := (L : ℝ) + 1) (ϱ := 1 / ((N : ℝ) + 1)) (by positivity) (by positivity)
  filter_upwards [h, ae_isLocallyRegular_barMet hd hξ hX S] with ω h1 hreg x hx y hy
  by_contra hne
  obtain ⟨k, hk⟩ := mem_iUnion.1 (hEF hx)
  obtain ⟨j, hj⟩ : ∃ j, y j ≠ x j := by
    by_contra hno
    push Not at hno
    exact hy (by ext j; exact hno j)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (abs_pos.2 (sub_ne_zero.2 hj))
  obtain ⟨L, hL⟩ := exists_nat_ge (S.barMet X ω (x, y)).toReal
  refine h1 k L N ⟨hreg, x, hk, y, fun h2 => absurd (h2 j) (not_lt.2 hN.le), ?_⟩
  rw [← ENNReal.ofReal_toReal hne]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end

/-- **Proposition 16.15** (`prop:polar`), polar sets. -/
theorem polar_sets [NeZero d] (hd : 3 ≤ d) {K : NoiseKernel d} {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ < 0)
    {X : Distribution d → LSCMetric (Space d)} (hX : IsStrongExpMetric ξ (charge K ξ) X) {E : Set (Space d)}
    (hE : SigmaFiniteHausdorff (charge K ξ ^ 2 / 2) E)
    {Ω₁ : Type*} [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁] (η : Ω₁ → Distribution d) (hη : IsLGFPlusCont η P₁) :
    ∀ᵐ ω ∂P₁, ∀ x ∈ E, IsSingular (X (η ω)).toExtMetric x := by
  obtain ⟨Ω₀, _, P₀, ⟨S₀⟩⟩ := Setup.exists_probabilitySpace (d := d) (by omega) K
  obtain ⟨h', f, hm, hlaw, -, he⟩ := (isLGFPlusCont_iff hd S₀ η).1 hη
  have hA := ae_mem_of_noise hd (K := K) {g | ∀ f : C(Space d, ℝ), ∀ x ∈ E, IsSingular (X (addFun g f)).toExtMetric x}
    (fun {Ω} _ {P} S => by
      have := S.isProbabilityMeasure
      filter_upwards [ae_singular_bar hd hξ hq hX hE S, hX.weyl P _ (isLGFPlusCont_Hfine hd S)] with ω h1 h2 f x hx y hy
      have e : addFun (S.h ω) f = addFun (S.Hfine ω) (S.G ω + f) := by
        change S.Hfine ω + ofCont (S.G ω) + ofCont f = S.Hfine ω + ofCont (S.G ω + f)
        rw [add_assoc, ← ofCont_add]
      rw [e]
      exact (h2 (S.G ω + f) x y).trans (weyl_eq_top (h1 x hx y hy))) S₀ P₁ h' hm hlaw
  filter_upwards [hA] with ω h
  rw [he ω]
  exact h (f ω)

end NonposCharge.Proofs
