import NonposCharge.Proofs.S16NegC

/-!
# Lemma 16.17 (`lem:neggen`), part 4: independent cells

The masses of separated cells for the scales `(k,t)` are independent, and each one is at least half of its mean with probability at least `p`. So all
of them are small with probability at most `(1-p)^{c 2^k}`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox)
open scoped NNReal ENNReal RealInnerProductSpace Pointwise

namespace NonposCharge.Proofs

variable {d : ℕ}

theorem measurable_setLIntegral_of_continuous {Ω : Type*} [MeasurableSpace Ω] {U : Set (Space d)} (hU : MeasurableSet U) (ν : Measure (Space d))
    [IsFiniteMeasure ν] {u : Space d → Ω → ℝ} (hc : ∀ ω, Continuous fun x => u x ω) (hm : ∀ x ∈ U, Measurable (u x)) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun ω => ∫⁻ x in U, f (u x ω) ∂ν := by
  have h : Measurable (Function.uncurry fun (x : U) (ω : Ω) => u x ω) :=
    measurable_uncurry_of_continuous_of_measurable (fun ω => (hc ω).comp continuous_subtype_val) fun x => hm x x.2
  have h2 : ∀ ω, ∫⁻ x in U, f (u x ω) ∂ν = ∫⁻ x : U, f (u x ω) ∂(ν.comap Subtype.val) := fun ω =>
    (lintegral_subtype_comap hU fun x => f (u x ω)).symm
  simp only [h2]
  exact ((hf.comp h).comp measurable_swap).lintegral_prod_right'

variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The mass of `U` depends on the noise near `U` only. -/
theorem measurable_setMass (S : Setup K P) {R : ℝ} (hR : IsKernelRadius K R) (b : ℝ) {s t : ℝ} (hst : s ≤ t) {U : Set (Space d)} (hU : MeasurableSet U)
    (ν : Measure (Space d)) [IsFiniteMeasure ν] :
    Measurable[noiseBlockSigma P S.W (noiseBox U (R * (2 : ℝ) ^ (-s)) ((2 : ℝ) ^ (-t)) ((2 : ℝ) ^ (-s)))] fun ω => ∫⁻ x in U, wB S b s t x ω ∂ν := by
  refine @measurable_setLIntegral_of_continuous d Ω (noiseBlockSigma P S.W _) U hU ν _ (S.H s t) (S.continuous_H hst) (fun x hx => ?_)
    (fun h => ENNReal.ofReal (Real.exp (-b * h - 1 / 2 * b ^ 2 * (t - s) * Real.log 2))) ?_
  · exact measurable_noiseBlockSigma (S.measurable_H hst x) (bandKer_supported hR hx s t) ((S.band_le hst).ae_eq x)
  · exact ((measurable_id.const_mul (-b)).sub_const _).exp.ennreal_ofReal

omit [NeZero d] in
theorem disjoint_noiseBox {U V : Set (Space d)} {R D a b : ℝ} (hD : 0 < D) (h : ∀ x ∈ U, ∀ x' ∈ V, 2 * R < D * ‖x - x'‖) :
    Disjoint (noiseBox U (R * D⁻¹) a b) (noiseBox V (R * D⁻¹) a b) := by
  refine disjoint_left.2 ?_
  rintro ⟨u, y⟩ ⟨-, x, hx, e, he, h1⟩ ⟨-, x', hx', e', he', h2⟩
  rw [mem_closedBall_zero_iff] at he he'
  simp only at h1 h2
  have h3 : ‖x - x'‖ ≤ R * D⁻¹ + R * D⁻¹ := by
    have : x - x' = e' - e := by
      have h4 : x + e = x' + e' := h1.trans h2.symm
      rw [sub_eq_sub_iff_add_eq_add, h4, add_comm]
    rw [this]
    exact (norm_sub_le _ _).trans (add_le_add he' he)
  have h4 := mul_le_mul_of_nonneg_left h3 hD.le
  have h5 : D * (R * D⁻¹ + R * D⁻¹) = 2 * R := by field_simp; ring
  linarith [h x hx x' hx']

/-- **Step 3**: the mass for the scales `(k,t)` is at least `c 2^{-k|I|}` outside of an event of probability at most `(1-p)^{c 2^k}`. -/
theorem exists_indep_bound (K : NoiseKernel d) (I : Finset (Fin d)) (hI : I.Nonempty) {b : ℝ} (hb : b ^ 2 < 2 * I.card) {A : ℝ} (hA : 1 ≤ A) :
    ∃ c p : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < p ∧ p < 1 ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (t : ℝ) (k : ℕ), (k : ℝ) ≤ t →
      ∀ (ν : Measure (Space d)) [IsProbabilityMeasure ν], SpreadB I A 0 t ν → ν (cbox 0 A)ᶜ = 0 →
        P {ω | massB S b k t ν ω < ENNReal.ofReal (c * (((2 : ℝ) ^ k)⁻¹) ^ I.card)} ≤ ENNReal.ofReal ((1 - p) ^ (c * 2 ^ k)) := by
  obtain ⟨R, hR⟩ := exists_isKernelRadius K
  obtain ⟨c, θ, hc, hθ, hθ1, hcell⟩ := exists_cells I hI (R := R) hA
  have hA' : 1 ≤ A / θ := (one_le_div hθ).2 (hθ1.trans hA)
  obtain ⟨p, hp, hp1, hprob⟩ := exists_prob K I hb hA'
  refine ⟨min c (θ / 2), p, lt_min hc (by positivity), (min_le_right _ _).trans (by linarith), hp, hp1, fun {Ω _ P} S t k hk ν _ hν hsupp => ?_⟩
  have := S.isProbabilityMeasure
  obtain ⟨Z, hZc, hZm, hZs⟩ := hcell t k hk ν hν hsupp
  set D : ℝ := 2 ^ k with hD
  have hD0 : 0 < D := by positivity
  set s := I.card with hs
  have hθk : 0 < θ * D⁻¹ ^ s := by positivity
  let U : Z → Set (Space d) := fun z => cell I D z.1
  have hUm : ∀ z, MeasurableSet (U z) := fun z => measurableSet_cell _ _ _
  have hU0 : ∀ z, ν (U z) ≠ 0 := fun z => ((ENNReal.ofReal_pos.2 hθk).trans_le (hZm z.1 z.2)).ne'
  have hUt : ∀ z, ν (U z) ≠ ∞ := fun z => measure_ne_top _ _
  let m : Z → MeasurableSpace Ω := fun z => noiseBlockSigma P S.W (noiseBox (U z) (R * (2 : ℝ) ^ (-(k : ℝ))) ((2 : ℝ) ^ (-t)) ((2 : ℝ) ^ (-(k : ℝ))))
  let E : Z → Set Ω := fun z => {ω | ∫⁻ x in U z, wB S b k t x ω ∂ν < 1 / 2 * ν (U z)}
  have hEm : ∀ z, MeasurableSet[m z] (E z) := fun z =>
    measurable_setMass S hR b hk (hUm z) ν measurableSet_Iio
  have hind : iIndep m P := iIndep_noiseBlockSigma S.whiteNoise _ fun z z' hne => by
    simp only [scale_nat]
    exact disjoint_noiseBox hD0 (hZs z.1 z.2 z'.1 z'.2 fun h => hne (Subtype.ext h))
  have hE : ∀ z, P (E z) ≤ ENNReal.ofReal (1 - p) := fun z => by
    have : IsProbabilityMeasure (cond ν (U z)) := cond_isProbabilityMeasure (hU0 z)
    refine le_trans (measure_mono fun ω hω => ?_) (hprob S k t hk (cond ν (U z)) fun a ϱ hϱ => ?_)
    · have h1 : massB S b k t (cond ν (U z)) ω = (ν (U z))⁻¹ * ∫⁻ x in U z, wB S b k t x ω ∂ν := by
        rw [massB, ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul]
      change massB S b k t (cond ν (U z)) ω < 1 / 2
      rw [h1, mul_comm, ← div_eq_mul_inv]
      exact (ENNReal.div_lt_iff (Or.inl (hU0 z)) (Or.inl (hUt z))).2 hω
    · have h1 := hν a ϱ hϱ
      rw [Real.rpow_zero, one_mul] at h1
      have h0 : 0 ≤ ϱ := (scale_pos _).le.trans hϱ
      rw [cond_apply (hUm z)]
      calc _ ≤ (ENNReal.ofReal (θ * D⁻¹ ^ s))⁻¹ * ENNReal.ofReal (A * ϱ ^ s) :=
            mul_le_mul' (ENNReal.inv_le_inv.2 (hZm z.1 z.2)) ((measure_mono inter_subset_right).trans h1)
        _ = _ := by
            rw [← ENNReal.ofReal_inv_of_pos hθk, ← ENNReal.ofReal_mul (by positivity), Real.rpow_natCast]
            congr 1
            rw [mul_pow, ← hD, inv_pow]
            field_simp
            rfl
  have hsub : {ω | massB S b k t ν ω < ENNReal.ofReal (min c (θ / 2) * D⁻¹ ^ s)} ⊆ ⋂ z, E z := fun ω hω => mem_iInter.2 fun z => by
    change ∫⁻ x in U z, wB S b k t x ω ∂ν < 1 / 2 * ν (U z)
    refine (setLIntegral_le_lintegral _ _).trans_lt (lt_of_lt_of_le hω ?_)
    refine le_trans ?_ (mul_le_mul' le_rfl (hZm z.1 z.2))
    rw [show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by rw [ENNReal.ofReal_div_of_pos two_pos]; simp, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_right (min_le_right c (θ / 2)) (show 0 ≤ D⁻¹ ^ s by positivity)
    linarith
  refine (measure_mono hsub).trans ?_
  rw [hind.meas_iInter hEm]
  refine (Finset.prod_le_prod fun z _ => hE z).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← ENNReal.ofReal_pow (by linarith)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge (by linarith) (by linarith) ((mul_le_mul_of_nonneg_right (min_le_left _ _) hD0.le).trans hZc)

end NonposCharge.Proofs
