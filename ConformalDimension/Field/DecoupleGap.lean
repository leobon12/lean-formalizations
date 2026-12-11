import ConformalDimension.Field.DecoupleMain

/-!
# Residual decoupling for scales with gaps `≥ 1` (blueprint B, Remark after Proposition B5.4, packet PB6)

For scales `t_0, …, t_{n−1}` with consecutive gaps `≥ 1`, split the indices into the `q = ⌈H₀⌉₊` residue classes
mod `q` (`H₀ = decSep ρ₁ ρ₂ r₀`); within a class the scales are `H₀`-separated, so B5.4 applies to each class with the
exponent `q ξ` (the functionals raised to the power `q`), and the generalized Hölder inequality with `q` equal weights
recombines the classes:
`E ∏_{i<n} X_i ≤ C^n ∏_{i<n} (E Y_i^{q r})^{1/(q r)}`, `C = decConst d (q ξ) r ρ₂ r₀ ^ (1/q)`
(`residual_decoupling_gap_rv`; the functional forms `residual_decoupling_gap`, `residual_decoupling_gap_of_weyl`).
"Costing a factor `⌈H₀⌉` in the Hölder exponent" is the exponent `q r` in place of `r`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ENNReal
open HigherDimLFPP (Rd WN IsWhiteNoise)
open HigherDimLQGMetric (DistRd TestRd ofCont)

namespace ConformalDimension.Field

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- The number of subfamilies `q = ⌈H₀⌉₊`. -/
def decClasses (ρ₁ ρ₂ r₀ : ℝ) : ℕ := ⌈decSep ρ₁ ρ₂ r₀⌉₊

theorem decClasses_pos (ρ₁ ρ₂ r₀ : ℝ) : 0 < decClasses ρ₁ ρ₂ r₀ :=
  Nat.ceil_pos.2 (lt_of_lt_of_le one_pos (one_le_decSep ρ₁ ρ₂ r₀))

theorem decSep_le_decClasses (ρ₁ ρ₂ r₀ : ℝ) : decSep ρ₁ ρ₂ r₀ ≤ decClasses ρ₁ ρ₂ r₀ := Nat.le_ceil _

/-- The constant of the gap-`1` version: `decConst d (q ξ) r ρ₂ r₀ ^ (1/q)`. -/
def decGapConst (d : ℕ) (ξ r ρ₁ ρ₂ r₀ : ℝ) : ℝ :=
  decConst d (decClasses ρ₁ ρ₂ r₀ * ξ) r ρ₂ r₀ ^ (1 / (decClasses ρ₁ ρ₂ r₀ : ℝ))

theorem fieldSigmaOn_le_of_measurable {h : Ω → DistRd d} (hh : Measurable h) (V : Set (Rd d)) :
    HigherDimLQGMetric.fieldSigmaOn h V ≤ (inferInstance : MeasurableSpace Ω) :=
  Measurable.comap_le (measurable_pi_iff.2 fun ψ => (HigherDimLQGMetric.measurable_distOn_apply ψ.1).comp hh)

/-- Indices in one residue class mod `q` are `q`-separated. -/
theorem le_sub_of_mod_eq {q i j : ℕ} (hij : i < j) (hmod : i % q = j % q) : q ≤ j - i := by
  have h : q ∣ j - i := (Nat.modEq_iff_dvd' hij.le).1 hmod
  exact Nat.le_of_dvd (by omega) h

/-- **Residual decoupling for gaps `≥ 1`** (random-variable form): for scales `t_0, …, t_{n−1}` with consecutive gaps
`≥ 1`, under the hypotheses of `residual_decoupling_rv` for each `i < n`,
`E ∏_{i<n} X_i ≤ C^n ∏_{i<n} (E Y_i^{q r})^{1/(q r)}` with `q = decClasses ρ₁ ρ₂ r₀`,
`C = decGapConst d ξ r ρ₁ ρ₂ r₀`. -/
theorem residual_decoupling_gap_rv [NeZero d] (hW : IsWhiteNoise P W) {ρ₁ ρ₂ r₀ ξ r : ℝ} (hr₀ : 0 < r₀)
    (hρ₁ : 2 * r₀ ≤ ρ₁) (hρ₂ : 0 < ρ₂) (hξ : 0 < ξ) (hr : 1 < r) {n : ℕ} {t : ℕ → ℝ}
    (ht : ∀ i, i + 1 < n → t i + 1 ≤ t (i + 1)) (X Y : ℕ → Ω → ℝ≥0∞)
    (hY : ∀ i ∈ Finset.range n, ∃ Y' : Ω → ℝ≥0∞,
      Measurable[HigherDimLQGMetric.fieldSigmaOn (fineField P W (r₀ * Real.exp (t i)))
        (closedAnnulus (ρ₁ * Real.exp (t i)) (ρ₂ * Real.exp (t i)))] Y' ∧ Y i =ᵐ[P] Y')
    (hXY : ∀ᵐ ω ∂P, ∀ i ∈ Finset.range n, X i ω ≤ ENNReal.ofReal (Real.exp (ξ *
      supAbs (closedAnnulus (ρ₁ * Real.exp (t i)) (ρ₂ * Real.exp (t i))) (coarseField P W (r₀ * Real.exp (t i)) ω))) *
        Y i ω) :
    ∫⁻ ω, ∏ i ∈ Finset.range n, X i ω ∂P ≤
      ENNReal.ofReal (decGapConst d ξ r ρ₁ ρ₂ r₀) ^ n *
        ∏ i ∈ Finset.range n,
          (∫⁻ ω, Y i ω ^ ((decClasses ρ₁ ρ₂ r₀ : ℝ) * r) ∂P) ^ (1 / ((decClasses ρ₁ ρ₂ r₀ : ℝ) * r)) := by
  classical
  have := hW.isProbabilityMeasure
  choose! Y' hY'm hY'e using hY
  set q : ℕ := decClasses ρ₁ ρ₂ r₀ with hqdef
  have hq : 0 < q := decClasses_pos ρ₁ ρ₂ r₀
  have hqR : (0 : ℝ) < q := Nat.cast_pos.2 hq
  set s : Finset ℕ := Finset.range n with hs
  set A : ℕ → Set (Rd d) := fun i => closedAnnulus (ρ₁ * Real.exp (t i)) (ρ₂ * Real.exp (t i)) with hA
  set c : ℕ → Ω → ℝ := fun i ω => supAbs (A i) (coarseField P W (r₀ * Real.exp (t i)) ω) with hc
  have hcm : ∀ i, Measurable (c i) := fun i =>
    (measurable_supAbs (isCompact_closedAnnulus _ _)).comp (measurable_coarseField hW (by positivity))
  have hY'meas : ∀ i ∈ s, Measurable (Y' i) := fun i hi =>
    (hY'm i hi).mono (fieldSigmaOn_le_of_measurable (measurable_fineField hW (by positivity)) _) le_rfl
  set Z : ℕ → Ω → ℝ≥0∞ := fun i ω => ENNReal.ofReal (Real.exp (ξ * c i ω)) * Y' i ω with hZ
  have hZm : ∀ i ∈ s, Measurable (Z i) := fun i hi =>
    ((hcm i).const_mul ξ).exp.ennreal_ofReal.mul (hY'meas i hi)
  set cls : ℕ → Finset ℕ := fun k => s.filter fun i => i % q = k with hcls
  set Φ : ℕ → Ω → ℝ≥0∞ := fun k ω => ∏ i ∈ cls k, Z i ω with hΦ
  have hΦm : ∀ k, Measurable (Φ k) := fun k =>
    Finset.measurable_prod _ fun i hi => hZm i (Finset.mem_filter.1 hi).1
  -- Step 1: the a.s. bound and the split into classes
  have hstep1 : ∫⁻ ω, ∏ i ∈ s, X i ω ∂P ≤ ∫⁻ ω, ∏ k ∈ Finset.range q, Φ k ω ∂P := by
    refine lintegral_mono_ae ?_
    have hYe : ∀ᵐ ω ∂P, ∀ i ∈ s, Y i ω = Y' i ω := (Filter.eventually_all_finset _).2 fun i hi => hY'e i hi
    filter_upwards [hXY, hYe] with ω h1 h2
    calc ∏ i ∈ s, X i ω ≤ ∏ i ∈ s, Z i ω := Finset.prod_le_prod fun i hi => by
          rw [hZ]; dsimp only; rw [← h2 i hi]; exact h1 i hi
      _ = ∏ k ∈ Finset.range q, Φ k ω := by
          rw [hΦ]
          exact (Finset.prod_fiberwise_of_maps_to (g := fun i => i % q)
            (fun i _ => Finset.mem_range.2 (Nat.mod_lt i hq)) (fun i => Z i ω)).symm
  -- Step 2: generalized Hölder over the classes
  have hstep2 : ∫⁻ ω, ∏ k ∈ Finset.range q, Φ k ω ∂P ≤
      ∏ k ∈ Finset.range q, (∫⁻ ω, Φ k ω ^ (q : ℝ) ∂P) ^ (1 / (q : ℝ)) := by
    have e : ∀ ω, ∏ k ∈ Finset.range q, Φ k ω = ∏ k ∈ Finset.range q, (Φ k ω ^ (q : ℝ)) ^ (1 / (q : ℝ)) :=
      fun ω => Finset.prod_congr rfl fun k _ => by
        rw [one_div, ENNReal.rpow_rpow_inv hqR.ne']
    simp_rw [e]
    refine ENNReal.lintegral_prod_norm_pow_le (Finset.range q)
      (fun k _ => ((hΦm k).pow_const (q : ℝ)).aemeasurable) ?_ fun k _ => by positivity
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div_cancel hqR.ne']
  -- Step 3: B5.4 on each class
  set Cq : ℝ := decConst d (q * ξ) r ρ₂ r₀ with hCq
  have hclass : ∀ k, ∫⁻ ω, Φ k ω ^ (q : ℝ) ∂P ≤ ENNReal.ofReal Cq ^ (cls k).card *
      ∏ i ∈ cls k, (∫⁻ ω, Y i ω ^ ((q : ℝ) * r) ∂P) ^ (1 / r) := by
    intro k
    have hsep : ∀ i ∈ cls k, ∀ j ∈ cls k, i ≠ j → decSep ρ₁ ρ₂ r₀ ≤ |t i - t j| := by
      intro i hi j hj hij
      obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 hi
      obtain ⟨hj1, hj2⟩ := Finset.mem_filter.1 hj
      have hin := Finset.mem_range.1 hi1
      have hjn := Finset.mem_range.1 hj1
      rcases lt_or_gt_of_ne hij with h | h
      · have h1 := le_sub_of_mod_eq h (hi2.trans hj2.symm)
        have h2 := le_of_consecutive ht h.le hjn
        have h3 : ((q : ℕ) : ℝ) ≤ ((j - i : ℕ) : ℝ) := Nat.cast_le.2 h1
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith [decSep_le_decClasses ρ₁ ρ₂ r₀]
      · have h1 := le_sub_of_mod_eq h (hj2.trans hi2.symm)
        have h2 := le_of_consecutive ht h.le hin
        have h3 : ((q : ℕ) : ℝ) ≤ ((i - j : ℕ) : ℝ) := Nat.cast_le.2 h1
        rw [abs_of_nonneg (by linarith)]
        linarith [decSep_le_decClasses ρ₁ ρ₂ r₀]
    have h := residual_decoupling_rv (P := P) hW hr₀ hρ₁ hρ₂ (mul_pos hqR hξ) hr (cls k) hsep
      (fun i ω => Z i ω ^ (q : ℝ)) (fun i ω => Y' i ω ^ (q : ℝ))
      (fun i hi => ⟨_, (hY'm i (Finset.mem_filter.1 hi).1).pow_const (q : ℝ), EventuallyEq.rfl⟩)
      (Eventually.of_forall fun ω i hi => le_of_eq (by
        rw [hZ]
        dsimp only
        rw [ENNReal.mul_rpow_of_nonneg _ _ hqR.le, ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hqR.le,
          ← Real.exp_mul]
        congr 3
        ring))
    have e1 : ∀ ω, Φ k ω ^ (q : ℝ) = ∏ i ∈ cls k, Z i ω ^ (q : ℝ) := fun ω => by
      rw [hΦ]; exact (ENNReal.prod_rpow_of_nonneg hqR.le).symm
    simp_rw [e1]
    refine h.trans (le_of_eq ?_)
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [hY'e i (Finset.mem_filter.1 hi).1] with ω hω
    rw [hω, ← ENNReal.rpow_mul]
  -- Step 4: recombine
  have hcard : ∑ k ∈ Finset.range q, (cls k).card = n := by
    rw [hcls, ← Finset.card_eq_sum_card_fiberwise (f := fun i => i % q)
      (fun i _ => Finset.mem_range.2 (Nat.mod_lt i hq)), hs, Finset.card_range]
  calc ∫⁻ ω, ∏ i ∈ s, X i ω ∂P
      ≤ ∏ k ∈ Finset.range q, (∫⁻ ω, Φ k ω ^ (q : ℝ) ∂P) ^ (1 / (q : ℝ)) := hstep1.trans hstep2
    _ ≤ ∏ k ∈ Finset.range q, (ENNReal.ofReal Cq ^ (cls k).card *
          ∏ i ∈ cls k, (∫⁻ ω, Y i ω ^ ((q : ℝ) * r) ∂P) ^ (1 / r)) ^ (1 / (q : ℝ)) :=
        Finset.prod_le_prod fun k _ => ENNReal.rpow_le_rpow (hclass k) (by positivity)
    _ = ENNReal.ofReal (decGapConst d ξ r ρ₁ ρ₂ r₀) ^ n *
          ∏ i ∈ s, (∫⁻ ω, Y i ω ^ ((q : ℝ) * r) ∂P) ^ (1 / ((q : ℝ) * r)) := by
        have e2 : ∀ k ∈ Finset.range q, (ENNReal.ofReal Cq ^ (cls k).card *
            ∏ i ∈ cls k, (∫⁻ ω, Y i ω ^ ((q : ℝ) * r) ∂P) ^ (1 / r)) ^ (1 / (q : ℝ)) =
            ENNReal.ofReal (decGapConst d ξ r ρ₁ ρ₂ r₀) ^ (cls k).card *
              ∏ i ∈ cls k, (∫⁻ ω, Y i ω ^ ((q : ℝ) * r) ∂P) ^ (1 / ((q : ℝ) * r)) := by
          intro k _
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.prod_rpow_of_nonneg (by positivity)]
          congr 1
          · rw [decGapConst, ← hqdef, ← hCq, ← ENNReal.ofReal_rpow_of_nonneg (decConst_pos _ _ _ _ _).le
              (by positivity), ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
              ← ENNReal.rpow_mul, mul_comm]
          · refine Finset.prod_congr rfl fun i _ => ?_
            rw [← ENNReal.rpow_mul]
            congr 1
            field_simp
        rw [Finset.prod_congr rfl e2, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hcard]
        congr 1
        rw [hcls, hs]
        exact Finset.prod_fiberwise_of_maps_to (g := fun i => i % q)
          (fun i _ => Finset.mem_range.2 (Nat.mod_lt i hq)) _

/-- **Residual decoupling for gaps `≥ 1`**, functional form with the almost-sure Weyl hypothesis. -/
theorem residual_decoupling_gap [NeZero d] (hW : IsWhiteNoise P W) {ρ₁ ρ₂ r₀ ξ r : ℝ} (hr₀ : 0 < r₀)
    (hρ₁ : 2 * r₀ ≤ ρ₁) (hρ₂ : 0 < ρ₂) (hξ : 0 < ξ) (hr : 1 < r) {n : ℕ} {t : ℕ → ℝ}
    (ht : ∀ i, i + 1 < n → t i + 1 ≤ t (i + 1)) (F : ℕ → DistRd d → ℝ≥0∞)
    (hFm : ∀ i ∈ Finset.range n, Measurable[HigherDimLQGMetric.fieldSigmaOn (fun g : DistRd d => g)
      (closedAnnulus (ρ₁ * Real.exp (t i)) (ρ₂ * Real.exp (t i)))] (F i))
    (hFae : ∀ᵐ ω ∂P, ∀ i ∈ Finset.range n, F i (residual P W ω) ≤ ENNReal.ofReal (Real.exp (ξ *
      supAbs (closedAnnulus (ρ₁ * Real.exp (t i)) (ρ₂ * Real.exp (t i))) (coarseField P W (r₀ * Real.exp (t i)) ω))) *
        F i (fineField P W (r₀ * Real.exp (t i)) ω)) :
    ∫⁻ ω, ∏ i ∈ Finset.range n, F i (residual P W ω) ∂P ≤
      ENNReal.ofReal (decGapConst d ξ r ρ₁ ρ₂ r₀) ^ n *
        ∏ i ∈ Finset.range n, (∫⁻ ω, F i (fineField P W (r₀ * Real.exp (t i)) ω) ^
          ((decClasses ρ₁ ρ₂ r₀ : ℝ) * r) ∂P) ^ (1 / ((decClasses ρ₁ ρ₂ r₀ : ℝ) * r)) :=
  residual_decoupling_gap_rv hW hr₀ hρ₁ hρ₂ hξ hr ht (fun i ω => F i (residual P W ω))
    (fun i ω => F i (fineField P W (r₀ * Real.exp (t i)) ω))
    (fun i hi => ⟨_, measurable_comp_fieldSigmaOn (hFm i hi) _, EventuallyEq.rfl⟩) hFae

/-- **Residual decoupling for gaps `≥ 1`** under the deterministic Weyl bound. -/
theorem residual_decoupling_gap_of_weyl [NeZero d] (hW : IsWhiteNoise P W) {ρ₁ ρ₂ r₀ ξ r : ℝ}
    (hr₀ : 0 < r₀) (hρ₁ : 2 * r₀ ≤ ρ₁) (hρ₂ : 0 < ρ₂) (hξ : 0 < ξ) (hr : 1 < r) {n : ℕ} {t : ℕ → ℝ}
    (ht : ∀ i, i + 1 < n → t i + 1 ≤ t (i + 1)) (F : ℕ → DistRd d → ℝ≥0∞)
    (hFm : ∀ i ∈ Finset.range n, Measurable[HigherDimLQGMetric.fieldSigmaOn (fun g : DistRd d => g)
      (closedAnnulus (ρ₁ * Real.exp (t i)) (ρ₂ * Real.exp (t i)))] (F i))
    (hFw : ∀ i ∈ Finset.range n, ∀ (g : DistRd d) (φ : C(Rd d, ℝ)) (c : ℝ),
      (∀ x ∈ closedAnnulus (ρ₁ * Real.exp (t i)) (ρ₂ * Real.exp (t i)), |φ x| ≤ c) →
        F i (g + ofCont φ) ≤ ENNReal.ofReal (Real.exp (ξ * c)) * F i g) :
    ∫⁻ ω, ∏ i ∈ Finset.range n, F i (residual P W ω) ∂P ≤
      ENNReal.ofReal (decGapConst d ξ r ρ₁ ρ₂ r₀) ^ n *
        ∏ i ∈ Finset.range n, (∫⁻ ω, F i (fineField P W (r₀ * Real.exp (t i)) ω) ^
          ((decClasses ρ₁ ρ₂ r₀ : ℝ) * r) ∂P) ^ (1 / ((decClasses ρ₁ ρ₂ r₀ : ℝ) * r)) := by
  refine residual_decoupling_gap hW hr₀ hρ₁ hρ₂ hξ hr ht F hFm (Eventually.of_forall fun ω i hi => ?_)
  rw [residual_eq_fineField_add (r₀ * Real.exp (t i)) ω]
  exact hFw i hi _ _ _ fun x hx => abs_le_supAbs (isCompact_closedAnnulus _ _) _ hx

end ConformalDimension.Field
