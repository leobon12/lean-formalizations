import PositiveQMetric.S21.UnitLevel
import PositiveQMetric.S21.UnitRange

/-!
# SV-21.9: the lower unit range at all sites and radii

`s21_unit_lower_range` bounds the units of a finite label grid. Here the bound holds
simultaneously for **all** radii `r ∈ [ε², 1]` and sites `‖z‖_∞ ≤ 4`: each `(r, z)`
lies in a dyadic block `r = 2^k t`, `t ∈ [1,2)`, `z = 2^k y + w` with `w` a grid point
of mesh `2^k`, `‖y‖ ≤ √d`; the block oscillation has the compact-block Gaussian
supremum tail (`l2a_exists_dyadic_block_tail`) and the block centre the Gaussian tail
of `h_{2^k}(w) − h_1(0)`. So no restriction of the labels to a grid is needed for
the lower unit bound.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PositiveQMetric

open Assembly HigherDimLQGMetric

/-- Grid points of `gridIndex d (⌈B/u⌉₊ + 1)` have cubical radius `≤ B + 2u`. -/
theorem s21_gridPoint_radius_le {d : ℕ} {u B : ℝ} (hu : 0 < u) (hB : 0 ≤ B) {m : Fin d → ℤ}
    (hm : m ∈ gridIndex d (⌈B / u⌉₊ + 1)) : cubicalRadius (gridPoint u m) ≤ B + 2 * u := by
  apply (pi_norm_le_iff_of_nonneg (by linarith)).mpr
  intro i
  rw [gridIndex, Fintype.mem_piFinset] at hm
  have hki := Finset.mem_Icc.mp (hm i)
  simp only [gridPoint, Real.norm_eq_abs]
  change |(m i : ℝ) * u| ≤ B + 2 * u
  rw [abs_mul, abs_of_pos hu]
  have hN : (((⌈B / u⌉₊ + 1 : ℕ) : ℤ) : ℝ) ≤ B / u + 2 := by
    push_cast
    have := Nat.ceil_lt_add_one (div_nonneg hB hu.le)
    linarith
  have habs : |(m i : ℝ)| ≤ (((⌈B / u⌉₊ + 1 : ℕ) : ℤ) : ℝ) := by
    rw [abs_le]; constructor
    · exact_mod_cast hki.1
    · exact_mod_cast hki.2
  calc |(m i : ℝ)| * u ≤ (B / u + 2) * u := mul_le_mul_of_nonneg_right (habs.trans hN) hu.le
    _ = B + 2 * u := by field_simp

/-- **Lower unit range at all sites and radii.** -/
theorem s21_unit_lower_range_all (p : Parameters) :
    ∃ c₁ C₁ K : ℝ, 0 < c₁ ∧ 0 < C₁ ∧ ∀ {ε a : ℝ}, 0 < ε → ε < 1 → 0 ≤ a →
      normLGFLaw p.d {g | ∃ r : ℝ, ε ^ 2 ≤ r ∧ r ≤ 1 ∧ ∃ z : Space p.d, cubicalRadius z ≤ 4 ∧
          s21Unit p r z g < r ^ (p.ξ.1 * Q p) * ε ^ (p.ξ.1 * a) * s21Unit p 1 0 g} ≤
        ENNReal.ofReal (∑ k ∈ Finset.Icc ⌊Real.logb 2 (ε ^ 2)⌋ 0,
          ((gridIndex p.d (⌈4 / (2 : ℝ) ^ k⌉₊ + 1)).card : ℝ) *
            (C₁ * Real.exp (-c₁ * (a / 2 * Real.log ε⁻¹) ^ 2) +
              2 * Real.exp (-2 * (a / 2 * Real.log ε⁻¹) +
                2 * (Real.log ((2 : ℝ) ^ k)⁻¹ + 2 * max 0 (Real.log (Real.sqrt p.d * 6)) + K)))) := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, hnorm, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  have hξ : 0 < p.ξ.1 := p.ξ.2
  set L : Set (ℝ × Space p.d) := Icc (1 : ℝ) 2 ×ˢ Metric.closedBall 0 (Real.sqrt p.d) with hL
  have hLc : IsCompact L := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hL0 : ∀ q ∈ L, 0 < q.1 := fun q hq => lt_of_lt_of_le one_pos hq.1.1
  obtain ⟨c₁, C₁, hc₁, hC₁, htail⟩ := l2a_exists_dyadic_block_tail hd2 hLc hL0
  obtain ⟨K, hK⟩ := exists_variance_sphereAvg_sub_le hd2
  refine ⟨c₁, C₁, K, hc₁, hC₁, fun {ε a} hε hε1 ha => ?_⟩
  set μ := normLGFLaw p.d
  set A := a / 2 * Real.log ε⁻¹ with hA
  have hlogε : 0 < Real.log ε⁻¹ := Real.log_pos ((one_lt_inv₀ hε).mpr hε1)
  have hA0 : 0 ≤ A := mul_nonneg (by linarith) hlogε.le
  set Ks := Finset.Icc ⌊Real.logb 2 (ε ^ 2)⌋ (0 : ℤ) with hKs
  have hu0 : ∀ k : ℤ, (0 : ℝ) < (2 : ℝ) ^ k := fun k => zpow_pos (by norm_num) k
  let B1 : ℤ → (Fin p.d → ℤ) → Set (Distribution p.d) := fun k m =>
    {g | A ≤ ⨆ q : L, |sphereAvg g ((2 : ℝ) ^ k * q.1.1) (((2 : ℝ) ^ k) • q.1.2 + gridPoint ((2 : ℝ) ^ k) m) -
      sphereAvg g ((2 : ℝ) ^ k) (gridPoint ((2 : ℝ) ^ k) m)|}
  let B2 : ℤ → (Fin p.d → ℤ) → Set (Distribution p.d) := fun k m =>
    {g | A ≤ |sphereAvg g ((2 : ℝ) ^ k) (gridPoint ((2 : ℝ) ^ k) m) - sphereAvg g 1 0|}
  -- inclusion outside a null set
  have hincl : ∀ᵐ g ∂μ, g ∈ {g | ∃ r : ℝ, ε ^ 2 ≤ r ∧ r ≤ 1 ∧ ∃ z : Space p.d, cubicalRadius z ≤ 4 ∧
      s21Unit p r z g < r ^ (p.ξ.1 * Q p) * ε ^ (p.ξ.1 * a) * s21Unit p 1 0 g} →
      g ∈ ⋃ k ∈ Ks, ⋃ m ∈ gridIndex p.d (⌈4 / (2 : ℝ) ^ k⌉₊ + 1), (B1 k m ∪ B2 k m) := by
    filter_upwards [hnorm.1.ae_continuousOn_sphereAvg hd2] with g hg
    rintro ⟨r, hr1, hr2, z, hz, hlt⟩
    have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr1
    -- the dyadic scale
    set k := ⌊Real.logb 2 r⌋ with hk
    have hx : (2 : ℝ) ^ (Real.logb 2 r) = r := Real.rpow_logb (by norm_num) (by norm_num) hr0
    have hk1 : (2 : ℝ) ^ k ≤ r := by
      rw [← Real.rpow_intCast]
      calc (2 : ℝ) ^ (k : ℝ) ≤ (2 : ℝ) ^ (Real.logb 2 r) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (Int.floor_le _)
        _ = r := hx
    have hk2 : r < (2 : ℝ) ^ (k + 1) := by
      rw [← Real.rpow_intCast]
      calc r = (2 : ℝ) ^ (Real.logb 2 r) := hx.symm
        _ < (2 : ℝ) ^ (((k + 1 : ℤ)) : ℝ) :=
            Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by push_cast; exact Int.lt_floor_add_one _)
    have hkKs : k ∈ Ks := by
      rw [hKs, Finset.mem_Icc]
      constructor
      · exact Int.floor_le_floor (Real.logb_le_logb_of_le (by norm_num) (by positivity) hr1)
      · rw [hk, Int.floor_le_iff]; push_cast
        have : Real.logb 2 r ≤ 0 := Real.logb_nonpos (by norm_num) hr0.le hr2
        linarith
    -- the grid point
    obtain ⟨m, hm, hzm⟩ := exists_gridPoint_near (hu0 k) hz
    refine Set.mem_iUnion₂.mpr ⟨k, hkKs, Set.mem_iUnion₂.mpr ⟨m, hm, ?_⟩⟩
    -- the logarithmic comparison
    have hdiff : sphereAvg g r z - sphereAvg g 1 0 < -(2 * A) := by
      simp only [s21Unit, abs_of_pos hr0, abs_one, Real.one_rpow, one_mul] at hlt
      have hlog := Real.log_lt_log (by positivity) hlt
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_exp,
        Real.log_rpow hr0, Real.log_rpow hε] at hlog
      have h2A : p.ξ.1 * (2 * A) = -(p.ξ.1 * a * Real.log ε) := by
        rw [hA, Real.log_inv]; ring
      have : p.ξ.1 * (sphereAvg g r z - sphereAvg g 1 0) < p.ξ.1 * (-(2 * A)) := by
        rw [mul_neg, h2A]; linarith
      exact lt_of_mul_lt_mul_left this hξ.le
    by_cases hB2 : A ≤ |sphereAvg g ((2 : ℝ) ^ k) (gridPoint ((2 : ℝ) ^ k) m) - sphereAvg g 1 0|
    · exact Or.inr hB2
    left
    push_neg at hB2
    have hlow : sphereAvg g r z - sphereAvg g ((2 : ℝ) ^ k) (gridPoint ((2 : ℝ) ^ k) m) < -A := by
      have := neg_abs_le (sphereAvg g ((2 : ℝ) ^ k) (gridPoint ((2 : ℝ) ^ k) m) - sphereAvg g 1 0)
      linarith
    -- the block sup
    set f : ℝ × Space p.d → ℝ := fun q => |sphereAvg g ((2 : ℝ) ^ k * q.1)
      (((2 : ℝ) ^ k) • q.2 + gridPoint ((2 : ℝ) ^ k) m) - sphereAvg g ((2 : ℝ) ^ k) (gridPoint ((2 : ℝ) ^ k) m)| with hf
    have hcs : ContinuousOn (fun q : ℝ × Space p.d => sphereAvg g q.1 q.2) (Ioi 0 ×ˢ univ) := hg.2
    have hcont : ContinuousOn f L := by
      have hφ : Continuous fun q : ℝ × Space p.d => ((2 : ℝ) ^ k * q.1, ((2 : ℝ) ^ k) • q.2 + gridPoint ((2 : ℝ) ^ k) m) := by
        fun_prop
      have h1 := hcs.comp hφ.continuousOn (fun q hq => ⟨mul_pos (hu0 k) (hL0 q hq), mem_univ _⟩)
      exact (h1.sub continuousOn_const).abs
    have hbdd : BddAbove (range fun q : L => f q) := by
      rw [← Set.image_eq_range]; exact hLc.bddAbove_image hcont
    have hmem : ((r / (2 : ℝ) ^ k, ((2 : ℝ) ^ k)⁻¹ • (z - gridPoint ((2 : ℝ) ^ k) m)) : ℝ × Space p.d) ∈ L := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [le_div_iff₀ (hu0 k)]; linarith
      · rw [div_le_iff₀ (hu0 k)]
        have : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ k * 2 := by
          rw [zpow_add₀ (by norm_num), zpow_one]
        linarith
      · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (hu0 k)), inv_mul_le_iff₀ (hu0 k)]
        have hn := norm_le_sqrt_mul_cubicalRadius (z - gridPoint ((2 : ℝ) ^ k) m)
        have hs : 0 ≤ Real.sqrt p.d := Real.sqrt_nonneg _
        have : cubicalRadius (z - gridPoint ((2 : ℝ) ^ k) m) ≤ (2 : ℝ) ^ k := by
          linarith [hu0 k]
        nlinarith
    have hfv : f (r / (2 : ℝ) ^ k, ((2 : ℝ) ^ k)⁻¹ • (z - gridPoint ((2 : ℝ) ^ k) m)) =
        |sphereAvg g r z - sphereAvg g ((2 : ℝ) ^ k) (gridPoint ((2 : ℝ) ^ k) m)| := by
      simp only [hf, smul_smul, mul_inv_cancel₀ (hu0 k).ne', one_smul, sub_add_cancel,
        mul_div_cancel₀ _ (hu0 k).ne']
    show A ≤ ⨆ q : L, f q
    refine le_ciSup_of_le hbdd ⟨_, hmem⟩ ?_
    show A ≤ f (r / (2 : ℝ) ^ k, ((2 : ℝ) ^ k)⁻¹ • (z - gridPoint ((2 : ℝ) ^ k) m))
    rw [hfv]
    have := neg_abs_le (sphereAvg g r z - sphereAvg g ((2 : ℝ) ^ k) (gridPoint ((2 : ℝ) ^ k) m))
    linarith
  -- the measure bounds
  have hB1 : ∀ k m, μ (B1 k m) ≤ ENNReal.ofReal (C₁ * Real.exp (-c₁ * A ^ 2)) :=
    fun k m => htail k (gridPoint ((2 : ℝ) ^ k) m) hnorm.1 A hA0
  have hB2 : ∀ k ∈ Ks, ∀ m ∈ gridIndex p.d (⌈4 / (2 : ℝ) ^ k⌉₊ + 1), μ (B2 k m) ≤ ENNReal.ofReal (2 * Real.exp (-2 * A +
      2 * (Real.log ((2 : ℝ) ^ k)⁻¹ + 2 * max 0 (Real.log (Real.sqrt p.d * 6)) + K))) := by
    intro k hk m hm
    have hk0 : k ≤ 0 := (Finset.mem_Icc.mp hk).2
    have huk1 : (2 : ℝ) ^ k ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) hk0
    obtain ⟨hgauss, hmean⟩ := hnorm.1.hasGaussianLaw_sphereAvg_sub hd2 (hu0 k) one_pos (gridPoint ((2 : ℝ) ^ k) m) 0
    have hvar0 := (hK hnorm.1 (hu0 k) one_pos (gridPoint ((2 : ℝ) ^ k) m) 0).1 huk1
    have h6 : (1 : ℝ) ≤ Real.sqrt p.d * 6 := by
      have : (1 : ℝ) ≤ Real.sqrt p.d := Real.one_le_sqrt.mpr (by exact_mod_cast
        (le_trans (by norm_num) hd2 : 1 ≤ p.d))
      linarith
    have hwn : max 0 (Real.log (‖gridPoint ((2 : ℝ) ^ k) m - 0‖ / 1)) ≤
        max 0 (Real.log (Real.sqrt p.d * 6)) := by
      apply max_le_max le_rfl
      rw [div_one, sub_zero]
      rcases eq_or_lt_of_le (norm_nonneg (gridPoint ((2 : ℝ) ^ k) m)) with h0 | hpos
      · rw [← h0, Real.log_zero]; exact Real.log_nonneg h6
      · apply Real.log_le_log hpos
        have hn := norm_le_sqrt_mul_cubicalRadius (gridPoint ((2 : ℝ) ^ k) m)
        have hcr : cubicalRadius (gridPoint ((2 : ℝ) ^ k) m) ≤ 6 := by
          have := s21_gridPoint_radius_le (hu0 k) (by norm_num : (0 : ℝ) ≤ 4) hm
          linarith
        nlinarith [Real.sqrt_nonneg (p.d : ℝ)]
    have hvar : Var[fun g => sphereAvg g ((2 : ℝ) ^ k) (gridPoint ((2 : ℝ) ^ k) m) - sphereAvg g 1 0; μ] ≤
        Real.log ((2 : ℝ) ^ k)⁻¹ + 2 * max 0 (Real.log (Real.sqrt p.d * 6)) + K := by
      have hl : Real.log (1 / (2 : ℝ) ^ k) = Real.log ((2 : ℝ) ^ k)⁻¹ := by rw [one_div]
      calc _ ≤ Real.log (1 / (2 : ℝ) ^ k) + 2 * max 0 (Real.log (‖gridPoint ((2 : ℝ) ^ k) m - 0‖ / 1)) + K := hvar0
        _ ≤ _ := by rw [hl]; linarith
    have ht := ScaleBin.gaussian_abs_tail_le (P := μ) hgauss hmean (A := A) hvar
    calc μ (B2 k m) = ENNReal.ofReal (μ.real (B2 k m)) := (ofReal_measureReal (measure_ne_top _ _)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal ht
  -- assemble
  refine (measure_mono_ae hincl).trans ?_
  refine (measure_biUnion_finset_le Ks _).trans ?_
  have hterm : ∀ k ∈ Ks, μ (⋃ m ∈ gridIndex p.d (⌈4 / (2 : ℝ) ^ k⌉₊ + 1), (B1 k m ∪ B2 k m)) ≤
      ENNReal.ofReal (((gridIndex p.d (⌈4 / (2 : ℝ) ^ k⌉₊ + 1)).card : ℝ) * (C₁ * Real.exp (-c₁ * A ^ 2) +
        2 * Real.exp (-2 * A +
          2 * (Real.log ((2 : ℝ) ^ k)⁻¹ + 2 * max 0 (Real.log (Real.sqrt p.d * 6)) + K)))) := by
    intro k hk
    refine (measure_biUnion_finset_le (gridIndex p.d (⌈4 / (2 : ℝ) ^ k⌉₊ + 1)) _).trans ?_
    calc ∑ m ∈ gridIndex p.d (⌈4 / (2 : ℝ) ^ k⌉₊ + 1), μ (B1 k m ∪ B2 k m)
        ≤ ∑ m ∈ gridIndex p.d (⌈4 / (2 : ℝ) ^ k⌉₊ + 1), ENNReal.ofReal (C₁ * Real.exp (-c₁ * A ^ 2) + 2 * Real.exp (-2 * A +
          2 * (Real.log ((2 : ℝ) ^ k)⁻¹ + 2 * max 0 (Real.log (Real.sqrt p.d * 6)) + K))) := by
          refine Finset.sum_le_sum fun m hm => (measure_union_le _ _).trans ?_
          rw [ENNReal.ofReal_add (by positivity) (by positivity)]
          exact add_le_add (hB1 k m) (hB2 k hk m hm)
      _ = _ := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
  calc ∑ k ∈ Ks, μ (⋃ m ∈ gridIndex p.d (⌈4 / (2 : ℝ) ^ k⌉₊ + 1), (B1 k m ∪ B2 k m))
      ≤ ∑ k ∈ Ks, ENNReal.ofReal (((gridIndex p.d (⌈4 / (2 : ℝ) ^ k⌉₊ + 1)).card : ℝ) * (C₁ * Real.exp (-c₁ * A ^ 2) +
        2 * Real.exp (-2 * A +
          2 * (Real.log ((2 : ℝ) ^ k)⁻¹ + 2 * max 0 (Real.log (Real.sqrt p.d * 6)) + K)))) :=
        Finset.sum_le_sum hterm
    _ = _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity)]

/-- `s21_unit_lower_range_all` for sites in `‖z‖_∞ ≤ B` (grid of mesh `2^k` in `‖·‖_∞ ≤ B + 2`). -/
theorem s21_unit_lower_range_all_B (p : Parameters) {B : ℝ} (hB : 0 ≤ B) :
    ∃ c₁ C₁ K : ℝ, 0 < c₁ ∧ 0 < C₁ ∧ ∀ {ε a : ℝ}, 0 < ε → ε < 1 → 0 ≤ a →
      normLGFLaw p.d {g | ∃ r : ℝ, ε ^ 2 ≤ r ∧ r ≤ 1 ∧ ∃ z : Space p.d, cubicalRadius z ≤ B ∧
          s21Unit p r z g < r ^ (p.ξ.1 * Q p) * ε ^ (p.ξ.1 * a) * s21Unit p 1 0 g} ≤
        ENNReal.ofReal (∑ k ∈ Finset.Icc ⌊Real.logb 2 (ε ^ 2)⌋ 0,
          ((gridIndex p.d (⌈B / (2 : ℝ) ^ k⌉₊ + 1)).card : ℝ) *
            (C₁ * Real.exp (-c₁ * (a / 2 * Real.log ε⁻¹) ^ 2) +
              2 * Real.exp (-2 * (a / 2 * Real.log ε⁻¹) +
                2 * (Real.log ((2 : ℝ) ^ k)⁻¹ + 2 * max 0 (Real.log (Real.sqrt p.d * (B + 2))) + K)))) := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, hnorm, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  have hξ : 0 < p.ξ.1 := p.ξ.2
  set L : Set (ℝ × Space p.d) := Icc (1 : ℝ) 2 ×ˢ Metric.closedBall 0 (Real.sqrt p.d) with hL
  have hLc : IsCompact L := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hL0 : ∀ q ∈ L, 0 < q.1 := fun q hq => lt_of_lt_of_le one_pos hq.1.1
  obtain ⟨c₁, C₁, hc₁, hC₁, htail⟩ := l2a_exists_dyadic_block_tail hd2 hLc hL0
  obtain ⟨K, hK⟩ := exists_variance_sphereAvg_sub_le hd2
  refine ⟨c₁, C₁, K, hc₁, hC₁, fun {ε a} hε hε1 ha => ?_⟩
  set μ := normLGFLaw p.d
  set A := a / 2 * Real.log ε⁻¹ with hA
  have hlogε : 0 < Real.log ε⁻¹ := Real.log_pos ((one_lt_inv₀ hε).mpr hε1)
  have hA0 : 0 ≤ A := mul_nonneg (by linarith) hlogε.le
  set Ks := Finset.Icc ⌊Real.logb 2 (ε ^ 2)⌋ (0 : ℤ) with hKs
  have hu0 : ∀ k : ℤ, (0 : ℝ) < (2 : ℝ) ^ k := fun k => zpow_pos (by norm_num) k
  let B1 : ℤ → (Fin p.d → ℤ) → Set (Distribution p.d) := fun k m =>
    {g | A ≤ ⨆ q : L, |sphereAvg g ((2 : ℝ) ^ k * q.1.1) (((2 : ℝ) ^ k) • q.1.2 + gridPoint ((2 : ℝ) ^ k) m) -
      sphereAvg g ((2 : ℝ) ^ k) (gridPoint ((2 : ℝ) ^ k) m)|}
  let B2 : ℤ → (Fin p.d → ℤ) → Set (Distribution p.d) := fun k m =>
    {g | A ≤ |sphereAvg g ((2 : ℝ) ^ k) (gridPoint ((2 : ℝ) ^ k) m) - sphereAvg g 1 0|}
  -- inclusion outside a null set
  have hincl : ∀ᵐ g ∂μ, g ∈ {g | ∃ r : ℝ, ε ^ 2 ≤ r ∧ r ≤ 1 ∧ ∃ z : Space p.d, cubicalRadius z ≤ B ∧
      s21Unit p r z g < r ^ (p.ξ.1 * Q p) * ε ^ (p.ξ.1 * a) * s21Unit p 1 0 g} →
      g ∈ ⋃ k ∈ Ks, ⋃ m ∈ gridIndex p.d (⌈B / (2 : ℝ) ^ k⌉₊ + 1), (B1 k m ∪ B2 k m) := by
    filter_upwards [hnorm.1.ae_continuousOn_sphereAvg hd2] with g hg
    rintro ⟨r, hr1, hr2, z, hz, hlt⟩
    have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr1
    -- the dyadic scale
    set k := ⌊Real.logb 2 r⌋ with hk
    have hx : (2 : ℝ) ^ (Real.logb 2 r) = r := Real.rpow_logb (by norm_num) (by norm_num) hr0
    have hk1 : (2 : ℝ) ^ k ≤ r := by
      rw [← Real.rpow_intCast]
      calc (2 : ℝ) ^ (k : ℝ) ≤ (2 : ℝ) ^ (Real.logb 2 r) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (Int.floor_le _)
        _ = r := hx
    have hk2 : r < (2 : ℝ) ^ (k + 1) := by
      rw [← Real.rpow_intCast]
      calc r = (2 : ℝ) ^ (Real.logb 2 r) := hx.symm
        _ < (2 : ℝ) ^ (((k + 1 : ℤ)) : ℝ) :=
            Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by push_cast; exact Int.lt_floor_add_one _)
    have hkKs : k ∈ Ks := by
      rw [hKs, Finset.mem_Icc]
      constructor
      · exact Int.floor_le_floor (Real.logb_le_logb_of_le (by norm_num) (by positivity) hr1)
      · rw [hk, Int.floor_le_iff]; push_cast
        have : Real.logb 2 r ≤ 0 := Real.logb_nonpos (by norm_num) hr0.le hr2
        linarith
    -- the grid point
    obtain ⟨m, hm, hzm⟩ := exists_gridPoint_near (hu0 k) hz
    refine Set.mem_iUnion₂.mpr ⟨k, hkKs, Set.mem_iUnion₂.mpr ⟨m, hm, ?_⟩⟩
    -- the logarithmic comparison
    have hdiff : sphereAvg g r z - sphereAvg g 1 0 < -(2 * A) := by
      simp only [s21Unit, abs_of_pos hr0, abs_one, Real.one_rpow, one_mul] at hlt
      have hlog := Real.log_lt_log (by positivity) hlt
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_exp,
        Real.log_rpow hr0, Real.log_rpow hε] at hlog
      have h2A : p.ξ.1 * (2 * A) = -(p.ξ.1 * a * Real.log ε) := by
        rw [hA, Real.log_inv]; ring
      have : p.ξ.1 * (sphereAvg g r z - sphereAvg g 1 0) < p.ξ.1 * (-(2 * A)) := by
        rw [mul_neg, h2A]; linarith
      exact lt_of_mul_lt_mul_left this hξ.le
    by_cases hB2 : A ≤ |sphereAvg g ((2 : ℝ) ^ k) (gridPoint ((2 : ℝ) ^ k) m) - sphereAvg g 1 0|
    · exact Or.inr hB2
    left
    push_neg at hB2
    have hlow : sphereAvg g r z - sphereAvg g ((2 : ℝ) ^ k) (gridPoint ((2 : ℝ) ^ k) m) < -A := by
      have := neg_abs_le (sphereAvg g ((2 : ℝ) ^ k) (gridPoint ((2 : ℝ) ^ k) m) - sphereAvg g 1 0)
      linarith
    -- the block sup
    set f : ℝ × Space p.d → ℝ := fun q => |sphereAvg g ((2 : ℝ) ^ k * q.1)
      (((2 : ℝ) ^ k) • q.2 + gridPoint ((2 : ℝ) ^ k) m) - sphereAvg g ((2 : ℝ) ^ k) (gridPoint ((2 : ℝ) ^ k) m)| with hf
    have hcs : ContinuousOn (fun q : ℝ × Space p.d => sphereAvg g q.1 q.2) (Ioi 0 ×ˢ univ) := hg.2
    have hcont : ContinuousOn f L := by
      have hφ : Continuous fun q : ℝ × Space p.d => ((2 : ℝ) ^ k * q.1, ((2 : ℝ) ^ k) • q.2 + gridPoint ((2 : ℝ) ^ k) m) := by
        fun_prop
      have h1 := hcs.comp hφ.continuousOn (fun q hq => ⟨mul_pos (hu0 k) (hL0 q hq), mem_univ _⟩)
      exact (h1.sub continuousOn_const).abs
    have hbdd : BddAbove (range fun q : L => f q) := by
      rw [← Set.image_eq_range]; exact hLc.bddAbove_image hcont
    have hmem : ((r / (2 : ℝ) ^ k, ((2 : ℝ) ^ k)⁻¹ • (z - gridPoint ((2 : ℝ) ^ k) m)) : ℝ × Space p.d) ∈ L := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [le_div_iff₀ (hu0 k)]; linarith
      · rw [div_le_iff₀ (hu0 k)]
        have : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ k * 2 := by
          rw [zpow_add₀ (by norm_num), zpow_one]
        linarith
      · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (hu0 k)), inv_mul_le_iff₀ (hu0 k)]
        have hn := norm_le_sqrt_mul_cubicalRadius (z - gridPoint ((2 : ℝ) ^ k) m)
        have hs : 0 ≤ Real.sqrt p.d := Real.sqrt_nonneg _
        have : cubicalRadius (z - gridPoint ((2 : ℝ) ^ k) m) ≤ (2 : ℝ) ^ k := by
          linarith [hu0 k]
        nlinarith
    have hfv : f (r / (2 : ℝ) ^ k, ((2 : ℝ) ^ k)⁻¹ • (z - gridPoint ((2 : ℝ) ^ k) m)) =
        |sphereAvg g r z - sphereAvg g ((2 : ℝ) ^ k) (gridPoint ((2 : ℝ) ^ k) m)| := by
      simp only [hf, smul_smul, mul_inv_cancel₀ (hu0 k).ne', one_smul, sub_add_cancel,
        mul_div_cancel₀ _ (hu0 k).ne']
    show A ≤ ⨆ q : L, f q
    refine le_ciSup_of_le hbdd ⟨_, hmem⟩ ?_
    show A ≤ f (r / (2 : ℝ) ^ k, ((2 : ℝ) ^ k)⁻¹ • (z - gridPoint ((2 : ℝ) ^ k) m))
    rw [hfv]
    have := neg_abs_le (sphereAvg g r z - sphereAvg g ((2 : ℝ) ^ k) (gridPoint ((2 : ℝ) ^ k) m))
    linarith
  -- the measure bounds
  have hB1 : ∀ k m, μ (B1 k m) ≤ ENNReal.ofReal (C₁ * Real.exp (-c₁ * A ^ 2)) :=
    fun k m => htail k (gridPoint ((2 : ℝ) ^ k) m) hnorm.1 A hA0
  have hB2 : ∀ k ∈ Ks, ∀ m ∈ gridIndex p.d (⌈B / (2 : ℝ) ^ k⌉₊ + 1), μ (B2 k m) ≤ ENNReal.ofReal (2 * Real.exp (-2 * A +
      2 * (Real.log ((2 : ℝ) ^ k)⁻¹ + 2 * max 0 (Real.log (Real.sqrt p.d * (B + 2))) + K))) := by
    intro k hk m hm
    have hk0 : k ≤ 0 := (Finset.mem_Icc.mp hk).2
    have huk1 : (2 : ℝ) ^ k ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) hk0
    obtain ⟨hgauss, hmean⟩ := hnorm.1.hasGaussianLaw_sphereAvg_sub hd2 (hu0 k) one_pos (gridPoint ((2 : ℝ) ^ k) m) 0
    have hvar0 := (hK hnorm.1 (hu0 k) one_pos (gridPoint ((2 : ℝ) ^ k) m) 0).1 huk1
    have h6 : (1 : ℝ) ≤ Real.sqrt p.d * (B + 2) := by
      have : (1 : ℝ) ≤ Real.sqrt p.d := Real.one_le_sqrt.mpr (by exact_mod_cast
        (le_trans (by norm_num) hd2 : 1 ≤ p.d))
      nlinarith
    have hwn : max 0 (Real.log (‖gridPoint ((2 : ℝ) ^ k) m - 0‖ / 1)) ≤
        max 0 (Real.log (Real.sqrt p.d * (B + 2))) := by
      apply max_le_max le_rfl
      rw [div_one, sub_zero]
      rcases eq_or_lt_of_le (norm_nonneg (gridPoint ((2 : ℝ) ^ k) m)) with h0 | hpos
      · rw [← h0, Real.log_zero]; exact Real.log_nonneg h6
      · apply Real.log_le_log hpos
        have hn := norm_le_sqrt_mul_cubicalRadius (gridPoint ((2 : ℝ) ^ k) m)
        have hcr : cubicalRadius (gridPoint ((2 : ℝ) ^ k) m) ≤ B + 2 := by
          have := s21_gridPoint_radius_le (hu0 k) hB hm
          linarith
        nlinarith [Real.sqrt_nonneg (p.d : ℝ)]
    have hvar : Var[fun g => sphereAvg g ((2 : ℝ) ^ k) (gridPoint ((2 : ℝ) ^ k) m) - sphereAvg g 1 0; μ] ≤
        Real.log ((2 : ℝ) ^ k)⁻¹ + 2 * max 0 (Real.log (Real.sqrt p.d * (B + 2))) + K := by
      have hl : Real.log (1 / (2 : ℝ) ^ k) = Real.log ((2 : ℝ) ^ k)⁻¹ := by rw [one_div]
      calc _ ≤ Real.log (1 / (2 : ℝ) ^ k) + 2 * max 0 (Real.log (‖gridPoint ((2 : ℝ) ^ k) m - 0‖ / 1)) + K := hvar0
        _ ≤ _ := by rw [hl]; linarith
    have ht := ScaleBin.gaussian_abs_tail_le (P := μ) hgauss hmean (A := A) hvar
    calc μ (B2 k m) = ENNReal.ofReal (μ.real (B2 k m)) := (ofReal_measureReal (measure_ne_top _ _)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal ht
  -- assemble
  refine (measure_mono_ae hincl).trans ?_
  refine (measure_biUnion_finset_le Ks _).trans ?_
  have hterm : ∀ k ∈ Ks, μ (⋃ m ∈ gridIndex p.d (⌈B / (2 : ℝ) ^ k⌉₊ + 1), (B1 k m ∪ B2 k m)) ≤
      ENNReal.ofReal (((gridIndex p.d (⌈B / (2 : ℝ) ^ k⌉₊ + 1)).card : ℝ) * (C₁ * Real.exp (-c₁ * A ^ 2) +
        2 * Real.exp (-2 * A +
          2 * (Real.log ((2 : ℝ) ^ k)⁻¹ + 2 * max 0 (Real.log (Real.sqrt p.d * (B + 2))) + K)))) := by
    intro k hk
    refine (measure_biUnion_finset_le (gridIndex p.d (⌈B / (2 : ℝ) ^ k⌉₊ + 1)) _).trans ?_
    calc ∑ m ∈ gridIndex p.d (⌈B / (2 : ℝ) ^ k⌉₊ + 1), μ (B1 k m ∪ B2 k m)
        ≤ ∑ m ∈ gridIndex p.d (⌈B / (2 : ℝ) ^ k⌉₊ + 1), ENNReal.ofReal (C₁ * Real.exp (-c₁ * A ^ 2) + 2 * Real.exp (-2 * A +
          2 * (Real.log ((2 : ℝ) ^ k)⁻¹ + 2 * max 0 (Real.log (Real.sqrt p.d * (B + 2))) + K))) := by
          refine Finset.sum_le_sum fun m hm => (measure_union_le _ _).trans ?_
          rw [ENNReal.ofReal_add (by positivity) (by positivity)]
          exact add_le_add (hB1 k m) (hB2 k hk m hm)
      _ = _ := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
  calc ∑ k ∈ Ks, μ (⋃ m ∈ gridIndex p.d (⌈B / (2 : ℝ) ^ k⌉₊ + 1), (B1 k m ∪ B2 k m))
      ≤ ∑ k ∈ Ks, ENNReal.ofReal (((gridIndex p.d (⌈B / (2 : ℝ) ^ k⌉₊ + 1)).card : ℝ) * (C₁ * Real.exp (-c₁ * A ^ 2) +
        2 * Real.exp (-2 * A +
          2 * (Real.log ((2 : ℝ) ^ k)⁻¹ + 2 * max 0 (Real.log (Real.sqrt p.d * (B + 2))) + K)))) :=
        Finset.sum_le_sum hterm
    _ = _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity)]

/-- **The lower unit range with small failure**: with exponent `a = 2d + 6`, for every
`η > 0` and all small `ε`, outside probability `η` every `(r, z)` with `r ∈ [ε², 1]`,
`‖z‖_∞ ≤ 4` has `s_r(z) ≥ r^{ξQ} ε^{ξ(2d+6)} s_1(0)`. -/
theorem s21_unit_lower_range_small (p : Parameters) :
    ∀ η : ℝ, 0 < η → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      normLGFLaw p.d {g | ∃ r : ℝ, ε ^ 2 ≤ r ∧ r ≤ 1 ∧ ∃ z : Space p.d, cubicalRadius z ≤ 4 ∧
          s21Unit p r z g < r ^ (p.ξ.1 * Q p) * ε ^ (p.ξ.1 * (2 * p.d + 6)) * s21Unit p 1 0 g} ≤
        ENNReal.ofReal η := by
  obtain ⟨c₁, C₁, K, hc₁, hC₁, hb⟩ := s21_unit_lower_range_all p
  intro η hη
  set dd : ℝ := (p.d : ℝ) with hdd
  have hd0 : 0 ≤ dd := Nat.cast_nonneg _
  set mm := max 0 (Real.log (Real.sqrt p.d * 6)) with hmm
  set c' := 2 * Real.log 2 + 4 * mm + 2 * K with hc'
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set M₀ := (21 : ℝ) ^ p.d * (C₁ + 2 * Real.exp c') * (2 / Real.log 2 + 2) with hM₀
  have hM₀0 : 0 ≤ M₀ := by positivity
  set L₁ := (2 * dd + 2) / (c₁ * (dd + 3) ^ 2) with hL₁
  set L₀ := max 1 (max L₁ (M₀ / η)) with hL₀
  refine ⟨min (1 / 2) (Real.exp (-L₀)), lt_min (by norm_num) (Real.exp_pos _), fun ε hε hεε => ?_⟩
  have hε1 : ε < 1 := lt_of_lt_of_le hεε ((min_le_left _ _).trans (by norm_num))
  set L := Real.log ε⁻¹ with hL
  have hLpos : 0 < L := Real.log_pos ((one_lt_inv₀ hε).mpr hε1)
  have hLL₀ : L₀ < L := by
    have h1 : ε < Real.exp (-L₀) := lt_of_lt_of_le hεε (min_le_right _ _)
    have h2 : Real.log ε < -L₀ := by
      rw [← Real.log_exp (-L₀)]; exact Real.log_lt_log hε h1
    rw [hL, Real.log_inv]; linarith
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hLL₀.le
  have hLL₁ : L₁ ≤ L := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hLL₀.le
  have hLM : M₀ / η ≤ L := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hLL₀.le
  refine (hb hε hε1 (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
  have hlogε2 : Real.logb 2 (ε ^ 2) = -(2 * L / Real.log 2) := by
    rw [Real.logb, Real.log_pow, hL, Real.log_inv]; push_cast; ring
  set Ks := Finset.Icc ⌊Real.logb 2 (ε ^ 2)⌋ (0 : ℤ) with hKs
  -- the number of scales
  have hKcard : (Ks.card : ℝ) ≤ 2 * L / Real.log 2 + 2 := by
    rw [hKs, Int.card_Icc]
    have hfl := Int.sub_one_lt_floor (Real.logb 2 (ε ^ 2))
    have hpos : 0 ≤ (0 : ℤ) + 1 - ⌊Real.logb 2 (ε ^ 2)⌋ := by
      have : ⌊Real.logb 2 (ε ^ 2)⌋ ≤ 0 := by
        rw [Int.floor_le_iff]; push_cast; rw [hlogε2]
        have : 0 ≤ 2 * L / Real.log 2 := by positivity
        linarith
      omega
    rw [show (((0 : ℤ) + 1 - ⌊Real.logb 2 (ε ^ 2)⌋).toNat : ℝ) =
      (((0 : ℤ) + 1 - ⌊Real.logb 2 (ε ^ 2)⌋ : ℤ) : ℝ) by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hpos]]
    push_cast
    linarith [hlogε2]
  -- one term
  have hterm : ∀ k ∈ Ks, ((gridIndex p.d (⌈4 / (2 : ℝ) ^ k⌉₊ + 1)).card : ℝ) *
      (C₁ * Real.exp (-c₁ * ((2 * dd + 6) / 2 * Real.log ε⁻¹) ^ 2) +
        2 * Real.exp (-2 * ((2 * dd + 6) / 2 * Real.log ε⁻¹) +
          2 * (Real.log ((2 : ℝ) ^ k)⁻¹ + 2 * max 0 (Real.log (Real.sqrt p.d * 6)) + K))) ≤
      (21 : ℝ) ^ p.d * (C₁ + 2 * Real.exp c') * Real.exp (-2 * L) := by
    intro k hk
    have hk0 := (Finset.mem_Icc.mp hk).1
    have hu0 : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
    -- `2^k ≥ ε²/2`
    have hkε : ε ^ 2 / 2 ≤ (2 : ℝ) ^ k := by
      have h1 : Real.logb 2 (ε ^ 2) - 1 < (k : ℝ) :=
        lt_of_lt_of_le (Int.sub_one_lt_floor _) (by exact_mod_cast hk0)
      have h2 : (2 : ℝ) ^ (Real.logb 2 (ε ^ 2) - 1) ≤ (2 : ℝ) ^ (k : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) h1.le
      rw [Real.rpow_sub (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
        Real.rpow_one, Real.rpow_intCast] at h2
      exact h2
    -- grid cardinality
    have hcard : ((gridIndex p.d (⌈4 / (2 : ℝ) ^ k⌉₊ + 1)).card : ℝ) ≤ (21 : ℝ) ^ p.d * Real.exp (2 * dd * L) := by
      rw [gridIndex_card]
      have hN : (((⌈4 / (2 : ℝ) ^ k⌉₊ + 1 : ℕ)) : ℝ) ≤ 4 / (2 : ℝ) ^ k + 2 := by
        push_cast
        have := Nat.ceil_lt_add_one (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) hu0.le)
        linarith
      have h4 : 4 / (2 : ℝ) ^ k ≤ 8 / ε ^ 2 := by
        rw [div_le_div_iff₀ hu0 (by positivity)]; nlinarith
      have hε2 : ε ^ 2 ≤ 1 := by nlinarith
      have hbase : 2 * (((⌈4 / (2 : ℝ) ^ k⌉₊ + 1 : ℕ)) : ℝ) + 1 ≤ 21 * ε⁻¹ ^ 2 := by
        have h5 : (5 : ℝ) ≤ 5 * ε⁻¹ ^ 2 := by
          have : (1 : ℝ) ≤ ε⁻¹ ^ 2 := one_le_pow₀ (one_le_inv₀ hε |>.mpr hε1.le)
          linarith
        have h8 : 8 / ε ^ 2 = 8 * ε⁻¹ ^ 2 := by rw [inv_pow, div_eq_mul_inv]
        nlinarith
      have hexp : Real.exp (2 * dd * L) = (ε⁻¹ ^ 2) ^ p.d := by
        rw [hL, ← Real.exp_log (by positivity : (0 : ℝ) < (ε⁻¹ ^ 2) ^ p.d), Real.log_pow,
          Real.log_pow]
        congr 1; rw [hdd]; push_cast; ring
      rw [hexp, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    -- variance exponent
    have hlogk : Real.log ((2 : ℝ) ^ k)⁻¹ ≤ Real.log 2 + 2 * L := by
      rw [Real.log_inv]
      have : Real.log (ε ^ 2 / 2) ≤ Real.log ((2 : ℝ) ^ k) := Real.log_le_log (by positivity) hkε
      rw [Real.log_div (by positivity) (by norm_num), Real.log_pow, hL, Real.log_inv] at *
      push_cast at this
      linarith
    have hg1 : -c₁ * ((2 * dd + 6) / 2 * Real.log ε⁻¹) ^ 2 ≤ -2 * L - 2 * dd * L := by
      rw [← hL]
      have hsq : L₁ * (c₁ * (dd + 3) ^ 2) = 2 * dd + 2 := by
        rw [hL₁]; field_simp
      have h1 : 2 * dd + 2 ≤ L * (c₁ * (dd + 3) ^ 2) := by
        have := mul_le_mul_of_nonneg_right hLL₁ (by positivity : (0 : ℝ) ≤ c₁ * (dd + 3) ^ 2)
        rwa [hsq] at this
      have h2 : (2 * dd + 2) * L ≤ c₁ * (dd + 3) ^ 2 * L * L :=
        calc (2 * dd + 2) * L ≤ (L * (c₁ * (dd + 3) ^ 2)) * L :=
              mul_le_mul_of_nonneg_right h1 hLpos.le
          _ = c₁ * (dd + 3) ^ 2 * L * L := by ring
      calc -c₁ * ((2 * dd + 6) / 2 * L) ^ 2 = -(c₁ * (dd + 3) ^ 2 * L * L) := by ring
        _ ≤ -((2 * dd + 2) * L) := neg_le_neg h2
        _ = -2 * L - 2 * dd * L := by ring
    have hg2 : -2 * ((2 * dd + 6) / 2 * Real.log ε⁻¹) +
        2 * (Real.log ((2 : ℝ) ^ k)⁻¹ + 2 * max 0 (Real.log (Real.sqrt p.d * 6)) + K) ≤
        c' - 2 * L - 2 * dd * L := by
      rw [← hL, ← hmm]
      calc -2 * ((2 * dd + 6) / 2 * L) + 2 * (Real.log ((2 : ℝ) ^ k)⁻¹ + 2 * mm + K)
          = -((2 * dd + 6) * L) + 2 * Real.log ((2 : ℝ) ^ k)⁻¹ + 4 * mm + 2 * K := by ring
        _ ≤ -((2 * dd + 6) * L) + 2 * (Real.log 2 + 2 * L) + 4 * mm + 2 * K := by linarith [hlogk]
        _ = c' - 2 * L - 2 * dd * L := by rw [hc']; ring
    calc ((gridIndex p.d (⌈4 / (2 : ℝ) ^ k⌉₊ + 1)).card : ℝ) *
          (C₁ * Real.exp (-c₁ * ((2 * dd + 6) / 2 * Real.log ε⁻¹) ^ 2) +
            2 * Real.exp (-2 * ((2 * dd + 6) / 2 * Real.log ε⁻¹) +
              2 * (Real.log ((2 : ℝ) ^ k)⁻¹ + 2 * max 0 (Real.log (Real.sqrt p.d * 6)) + K)))
        ≤ (21 : ℝ) ^ p.d * Real.exp (2 * dd * L) *
          (C₁ * Real.exp (-2 * L - 2 * dd * L) + 2 * Real.exp (c' - 2 * L - 2 * dd * L)) := by
          apply mul_le_mul hcard _ (by positivity) (by positivity)
          gcongr
      _ = (21 : ℝ) ^ p.d * (C₁ + 2 * Real.exp c') * Real.exp (-2 * L) := by
          have e1 : Real.exp (2 * dd * L) * Real.exp (-2 * L - 2 * dd * L) = Real.exp (-2 * L) := by
            rw [← Real.exp_add]; ring_nf
          have e2 : Real.exp (2 * dd * L) * Real.exp (c' - 2 * L - 2 * dd * L) =
              Real.exp c' * Real.exp (-2 * L) := by
            rw [← Real.exp_add, ← Real.exp_add]; ring_nf
          calc (21 : ℝ) ^ p.d * Real.exp (2 * dd * L) *
                (C₁ * Real.exp (-2 * L - 2 * dd * L) + 2 * Real.exp (c' - 2 * L - 2 * dd * L))
              = (21 : ℝ) ^ p.d * (C₁ * (Real.exp (2 * dd * L) * Real.exp (-2 * L - 2 * dd * L)) +
                  2 * (Real.exp (2 * dd * L) * Real.exp (c' - 2 * L - 2 * dd * L))) := by ring
            _ = _ := by rw [e1, e2]; ring
  -- sum
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  set G := (21 : ℝ) ^ p.d * (C₁ + 2 * Real.exp c') with hG
  have hG0 : 0 ≤ G := by positivity
  have hexpL : Real.exp (-2 * L) ≤ 1 / (2 * L ^ 2) := by
    have hq := Real.quadratic_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * L)
    have hsq : (2 * L) ^ 2 / 2 = 2 * L ^ 2 := by ring
    have h2 : 2 * L ^ 2 ≤ Real.exp (2 * L) := by linarith
    rw [show -2 * L = -(2 * L) by ring, Real.exp_neg, one_div]
    exact inv_anti₀ (by positivity) h2
  have hfrac : (2 * L / Real.log 2 + 2) / (2 * L ^ 2) ≤ (2 / Real.log 2 + 2) / L := by
    rw [div_le_div_iff₀ (by positivity) hLpos]
    have e1 : (2 * L / Real.log 2 + 2) * L = (2 / Real.log 2) * L * L + 2 * L := by ring
    have e2 : (2 / Real.log 2 + 2) * (2 * L ^ 2) = 2 * ((2 / Real.log 2) * L * L) + 4 * L * L := by
      ring
    rw [e1, e2]
    have h3 : 0 ≤ (2 / Real.log 2) * L * L := by positivity
    have h4 : 2 * L ≤ 4 * L * L := by nlinarith
    linarith
  refine le_trans hsum ?_
  calc (Ks.card : ℝ) * (G * Real.exp (-2 * L))
      ≤ (2 * L / Real.log 2 + 2) * (G * (1 / (2 * L ^ 2))) :=
        mul_le_mul hKcard (mul_le_mul_of_nonneg_left hexpL hG0) (by positivity) (by positivity)
    _ = G * ((2 * L / Real.log 2 + 2) / (2 * L ^ 2)) := by ring
    _ ≤ G * ((2 / Real.log 2 + 2) / L) := mul_le_mul_of_nonneg_left hfrac hG0
    _ = M₀ / L := by rw [hM₀, hG]; ring
    _ ≤ η := by
        rw [div_le_iff₀ hLpos]
        rw [div_le_iff₀ hη] at hLM
        linarith

/-- `s21_unit_lower_range_small` for sites in `‖z‖_∞ ≤ B`. -/
theorem s21_unit_lower_range_small_B (p : Parameters) {B : ℝ} (hB : 0 ≤ B) :
    ∀ η : ℝ, 0 < η → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      normLGFLaw p.d {g | ∃ r : ℝ, ε ^ 2 ≤ r ∧ r ≤ 1 ∧ ∃ z : Space p.d, cubicalRadius z ≤ B ∧
          s21Unit p r z g < r ^ (p.ξ.1 * Q p) * ε ^ (p.ξ.1 * (2 * p.d + 6)) * s21Unit p 1 0 g} ≤
        ENNReal.ofReal η := by
  obtain ⟨c₁, C₁, K, hc₁, hC₁, hb⟩ := s21_unit_lower_range_all_B p hB
  intro η hη
  set dd : ℝ := (p.d : ℝ) with hdd
  have hd0 : 0 ≤ dd := Nat.cast_nonneg _
  set mm := max 0 (Real.log (Real.sqrt p.d * (B + 2))) with hmm
  set c' := 2 * Real.log 2 + 4 * mm + 2 * K with hc'
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set M₀ := (4 * B + 5) ^ p.d * (C₁ + 2 * Real.exp c') * (2 / Real.log 2 + 2) with hM₀
  have hM₀0 : 0 ≤ M₀ := by positivity
  set L₁ := (2 * dd + 2) / (c₁ * (dd + 3) ^ 2) with hL₁
  set L₀ := max 1 (max L₁ (M₀ / η)) with hL₀
  refine ⟨min (1 / 2) (Real.exp (-L₀)), lt_min (by norm_num) (Real.exp_pos _), fun ε hε hεε => ?_⟩
  have hε1 : ε < 1 := lt_of_lt_of_le hεε ((min_le_left _ _).trans (by norm_num))
  set L := Real.log ε⁻¹ with hL
  have hLpos : 0 < L := Real.log_pos ((one_lt_inv₀ hε).mpr hε1)
  have hLL₀ : L₀ < L := by
    have h1 : ε < Real.exp (-L₀) := lt_of_lt_of_le hεε (min_le_right _ _)
    have h2 : Real.log ε < -L₀ := by
      rw [← Real.log_exp (-L₀)]; exact Real.log_lt_log hε h1
    rw [hL, Real.log_inv]; linarith
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hLL₀.le
  have hLL₁ : L₁ ≤ L := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hLL₀.le
  have hLM : M₀ / η ≤ L := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hLL₀.le
  refine (hb hε hε1 (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
  have hlogε2 : Real.logb 2 (ε ^ 2) = -(2 * L / Real.log 2) := by
    rw [Real.logb, Real.log_pow, hL, Real.log_inv]; push_cast; ring
  set Ks := Finset.Icc ⌊Real.logb 2 (ε ^ 2)⌋ (0 : ℤ) with hKs
  -- the number of scales
  have hKcard : (Ks.card : ℝ) ≤ 2 * L / Real.log 2 + 2 := by
    rw [hKs, Int.card_Icc]
    have hfl := Int.sub_one_lt_floor (Real.logb 2 (ε ^ 2))
    have hpos : 0 ≤ (0 : ℤ) + 1 - ⌊Real.logb 2 (ε ^ 2)⌋ := by
      have : ⌊Real.logb 2 (ε ^ 2)⌋ ≤ 0 := by
        rw [Int.floor_le_iff]; push_cast; rw [hlogε2]
        have : 0 ≤ 2 * L / Real.log 2 := by positivity
        linarith
      omega
    rw [show (((0 : ℤ) + 1 - ⌊Real.logb 2 (ε ^ 2)⌋).toNat : ℝ) =
      (((0 : ℤ) + 1 - ⌊Real.logb 2 (ε ^ 2)⌋ : ℤ) : ℝ) by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hpos]]
    push_cast
    linarith [hlogε2]
  -- one term
  have hterm : ∀ k ∈ Ks, ((gridIndex p.d (⌈B / (2 : ℝ) ^ k⌉₊ + 1)).card : ℝ) *
      (C₁ * Real.exp (-c₁ * ((2 * dd + 6) / 2 * Real.log ε⁻¹) ^ 2) +
        2 * Real.exp (-2 * ((2 * dd + 6) / 2 * Real.log ε⁻¹) +
          2 * (Real.log ((2 : ℝ) ^ k)⁻¹ + 2 * max 0 (Real.log (Real.sqrt p.d * (B + 2))) + K))) ≤
      (4 * B + 5) ^ p.d * (C₁ + 2 * Real.exp c') * Real.exp (-2 * L) := by
    intro k hk
    have hk0 := (Finset.mem_Icc.mp hk).1
    have hu0 : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
    -- `2^k ≥ ε²/2`
    have hkε : ε ^ 2 / 2 ≤ (2 : ℝ) ^ k := by
      have h1 : Real.logb 2 (ε ^ 2) - 1 < (k : ℝ) :=
        lt_of_lt_of_le (Int.sub_one_lt_floor _) (by exact_mod_cast hk0)
      have h2 : (2 : ℝ) ^ (Real.logb 2 (ε ^ 2) - 1) ≤ (2 : ℝ) ^ (k : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) h1.le
      rw [Real.rpow_sub (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
        Real.rpow_one, Real.rpow_intCast] at h2
      exact h2
    -- grid cardinality
    have hcard : ((gridIndex p.d (⌈B / (2 : ℝ) ^ k⌉₊ + 1)).card : ℝ) ≤ (4 * B + 5) ^ p.d * Real.exp (2 * dd * L) := by
      rw [gridIndex_card]
      have hN : (((⌈B / (2 : ℝ) ^ k⌉₊ + 1 : ℕ)) : ℝ) ≤ B / (2 : ℝ) ^ k + 2 := by
        push_cast
        have := Nat.ceil_lt_add_one (div_nonneg hB hu0.le)
        linarith
      have h4 : B / (2 : ℝ) ^ k ≤ 2 * B / ε ^ 2 := by
        rw [div_le_div_iff₀ hu0 (by positivity)]; nlinarith
      have hε2 : ε ^ 2 ≤ 1 := by nlinarith
      have hbase : 2 * (((⌈B / (2 : ℝ) ^ k⌉₊ + 1 : ℕ)) : ℝ) + 1 ≤ (4 * B + 5) * ε⁻¹ ^ 2 := by
        have hone : (1 : ℝ) ≤ ε⁻¹ ^ 2 := one_le_pow₀ (one_le_inv₀ hε |>.mpr hε1.le)
        have h8 : 2 * B / ε ^ 2 = 2 * B * ε⁻¹ ^ 2 := by rw [inv_pow, div_eq_mul_inv]
        have h5 : (5 : ℝ) ≤ 5 * ε⁻¹ ^ 2 := by linarith
        rw [h8] at h4
        have e : (4 * B + 5) * ε⁻¹ ^ 2 = 2 * (2 * B * ε⁻¹ ^ 2) + 5 * ε⁻¹ ^ 2 := by ring
        rw [e]; linarith
      have hexp : Real.exp (2 * dd * L) = (ε⁻¹ ^ 2) ^ p.d := by
        rw [hL, ← Real.exp_log (by positivity : (0 : ℝ) < (ε⁻¹ ^ 2) ^ p.d), Real.log_pow,
          Real.log_pow]
        congr 1; rw [hdd]; push_cast; ring
      rw [hexp, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    -- variance exponent
    have hlogk : Real.log ((2 : ℝ) ^ k)⁻¹ ≤ Real.log 2 + 2 * L := by
      rw [Real.log_inv]
      have : Real.log (ε ^ 2 / 2) ≤ Real.log ((2 : ℝ) ^ k) := Real.log_le_log (by positivity) hkε
      rw [Real.log_div (by positivity) (by norm_num), Real.log_pow, hL, Real.log_inv] at *
      push_cast at this
      linarith
    have hg1 : -c₁ * ((2 * dd + 6) / 2 * Real.log ε⁻¹) ^ 2 ≤ -2 * L - 2 * dd * L := by
      rw [← hL]
      have hsq : L₁ * (c₁ * (dd + 3) ^ 2) = 2 * dd + 2 := by
        rw [hL₁]; field_simp
      have h1 : 2 * dd + 2 ≤ L * (c₁ * (dd + 3) ^ 2) := by
        have := mul_le_mul_of_nonneg_right hLL₁ (by positivity : (0 : ℝ) ≤ c₁ * (dd + 3) ^ 2)
        rwa [hsq] at this
      have h2 : (2 * dd + 2) * L ≤ c₁ * (dd + 3) ^ 2 * L * L :=
        calc (2 * dd + 2) * L ≤ (L * (c₁ * (dd + 3) ^ 2)) * L :=
              mul_le_mul_of_nonneg_right h1 hLpos.le
          _ = c₁ * (dd + 3) ^ 2 * L * L := by ring
      calc -c₁ * ((2 * dd + 6) / 2 * L) ^ 2 = -(c₁ * (dd + 3) ^ 2 * L * L) := by ring
        _ ≤ -((2 * dd + 2) * L) := neg_le_neg h2
        _ = -2 * L - 2 * dd * L := by ring
    have hg2 : -2 * ((2 * dd + 6) / 2 * Real.log ε⁻¹) +
        2 * (Real.log ((2 : ℝ) ^ k)⁻¹ + 2 * max 0 (Real.log (Real.sqrt p.d * (B + 2))) + K) ≤
        c' - 2 * L - 2 * dd * L := by
      rw [← hL, ← hmm]
      calc -2 * ((2 * dd + 6) / 2 * L) + 2 * (Real.log ((2 : ℝ) ^ k)⁻¹ + 2 * mm + K)
          = -((2 * dd + 6) * L) + 2 * Real.log ((2 : ℝ) ^ k)⁻¹ + 4 * mm + 2 * K := by ring
        _ ≤ -((2 * dd + 6) * L) + 2 * (Real.log 2 + 2 * L) + 4 * mm + 2 * K := by linarith [hlogk]
        _ = c' - 2 * L - 2 * dd * L := by rw [hc']; ring
    calc ((gridIndex p.d (⌈B / (2 : ℝ) ^ k⌉₊ + 1)).card : ℝ) *
          (C₁ * Real.exp (-c₁ * ((2 * dd + 6) / 2 * Real.log ε⁻¹) ^ 2) +
            2 * Real.exp (-2 * ((2 * dd + 6) / 2 * Real.log ε⁻¹) +
              2 * (Real.log ((2 : ℝ) ^ k)⁻¹ + 2 * max 0 (Real.log (Real.sqrt p.d * (B + 2))) + K)))
        ≤ (4 * B + 5) ^ p.d * Real.exp (2 * dd * L) *
          (C₁ * Real.exp (-2 * L - 2 * dd * L) + 2 * Real.exp (c' - 2 * L - 2 * dd * L)) := by
          apply mul_le_mul hcard _ (by positivity) (by positivity)
          gcongr
      _ = (4 * B + 5) ^ p.d * (C₁ + 2 * Real.exp c') * Real.exp (-2 * L) := by
          have e1 : Real.exp (2 * dd * L) * Real.exp (-2 * L - 2 * dd * L) = Real.exp (-2 * L) := by
            rw [← Real.exp_add]; ring_nf
          have e2 : Real.exp (2 * dd * L) * Real.exp (c' - 2 * L - 2 * dd * L) =
              Real.exp c' * Real.exp (-2 * L) := by
            rw [← Real.exp_add, ← Real.exp_add]; ring_nf
          calc (4 * B + 5) ^ p.d * Real.exp (2 * dd * L) *
                (C₁ * Real.exp (-2 * L - 2 * dd * L) + 2 * Real.exp (c' - 2 * L - 2 * dd * L))
              = (4 * B + 5) ^ p.d * (C₁ * (Real.exp (2 * dd * L) * Real.exp (-2 * L - 2 * dd * L)) +
                  2 * (Real.exp (2 * dd * L) * Real.exp (c' - 2 * L - 2 * dd * L))) := by ring
            _ = _ := by rw [e1, e2]; ring
  -- sum
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  set G := (4 * B + 5) ^ p.d * (C₁ + 2 * Real.exp c') with hG
  have hG0 : 0 ≤ G := by positivity
  have hexpL : Real.exp (-2 * L) ≤ 1 / (2 * L ^ 2) := by
    have hq := Real.quadratic_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * L)
    have hsq : (2 * L) ^ 2 / 2 = 2 * L ^ 2 := by ring
    have h2 : 2 * L ^ 2 ≤ Real.exp (2 * L) := by linarith
    rw [show -2 * L = -(2 * L) by ring, Real.exp_neg, one_div]
    exact inv_anti₀ (by positivity) h2
  have hfrac : (2 * L / Real.log 2 + 2) / (2 * L ^ 2) ≤ (2 / Real.log 2 + 2) / L := by
    rw [div_le_div_iff₀ (by positivity) hLpos]
    have e1 : (2 * L / Real.log 2 + 2) * L = (2 / Real.log 2) * L * L + 2 * L := by ring
    have e2 : (2 / Real.log 2 + 2) * (2 * L ^ 2) = 2 * ((2 / Real.log 2) * L * L) + 4 * L * L := by
      ring
    rw [e1, e2]
    have h3 : 0 ≤ (2 / Real.log 2) * L * L := by positivity
    have h4 : 2 * L ≤ 4 * L * L := by nlinarith
    linarith
  refine le_trans hsum ?_
  calc (Ks.card : ℝ) * (G * Real.exp (-2 * L))
      ≤ (2 * L / Real.log 2 + 2) * (G * (1 / (2 * L ^ 2))) :=
        mul_le_mul hKcard (mul_le_mul_of_nonneg_left hexpL hG0) (by positivity) (by positivity)
    _ = G * ((2 * L / Real.log 2 + 2) / (2 * L ^ 2)) := by ring
    _ ≤ G * ((2 / Real.log 2 + 2) / L) := mul_le_mul_of_nonneg_left hfrac hG0
    _ = M₀ / L := by rw [hM₀, hG]; ring
    _ ≤ η := by
        rw [div_le_iff₀ hLpos]
        rw [div_le_iff₀ hη] at hLM
        linarith

end PositiveQMetric

#print axioms PositiveQMetric.s21_gridPoint_radius_le
#print axioms PositiveQMetric.s21_unit_lower_range_all
#print axioms PositiveQMetric.s21_unit_lower_range_all_B
#print axioms PositiveQMetric.s21_unit_lower_range_small
#print axioms PositiveQMetric.s21_unit_lower_range_small_B

namespace PositiveQMetric

open Assembly HigherDimLQGMetric

/-- **The lower end of the bin range on the lower-range event**: outside the event of
`s21_unit_lower_range_small`, every `(r, z)` with `r ∈ [ε², 1]`, `‖z‖_∞ ≤ 4` has
`ε^{B₀} s_1(0) ≤ s_r(z)` with `B₀ = 2ξQ + ξ(2d+6)` (for `Q ≥ 0`). -/
theorem s21_lower_ratio_of_event (p : Parameters) (hQ : 0 ≤ Q p) {ε : ℝ} (hε : 0 < ε)
    {g : Distribution p.d}
    (hg : g ∉ {g | ∃ r : ℝ, ε ^ 2 ≤ r ∧ r ≤ 1 ∧ ∃ z : Space p.d, cubicalRadius z ≤ 4 ∧
          s21Unit p r z g < r ^ (p.ξ.1 * Q p) * ε ^ (p.ξ.1 * (2 * p.d + 6)) * s21Unit p 1 0 g})
    {r : ℝ} (hr1 : ε ^ 2 ≤ r) (hr2 : r ≤ 1) {z : Space p.d} (hz : cubicalRadius z ≤ 4) :
    ε ^ (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6)) * s21Unit p 1 0 g ≤ s21Unit p r z g := by
  have hξ : 0 < p.ξ.1 := p.ξ.2
  have hle : r ^ (p.ξ.1 * Q p) * ε ^ (p.ξ.1 * (2 * p.d + 6)) * s21Unit p 1 0 g ≤
      s21Unit p r z g := by
    by_contra h
    exact hg ⟨r, hr1, hr2, z, hz, not_le.mp h⟩
  have hpow : ε ^ (2 * (p.ξ.1 * Q p)) ≤ r ^ (p.ξ.1 * Q p) := by
    rw [Real.rpow_mul hε.le, show ε ^ (2 : ℝ) = ε ^ 2 by norm_cast]
    exact Real.rpow_le_rpow (by positivity) hr1 (mul_nonneg hξ.le hQ)
  have hs0 : 0 ≤ s21Unit p 1 0 g := s21Unit_nonneg p 1 0 g
  calc ε ^ (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6)) * s21Unit p 1 0 g
      = ε ^ (2 * (p.ξ.1 * Q p)) * ε ^ (p.ξ.1 * (2 * p.d + 6)) * s21Unit p 1 0 g := by
        rw [Real.rpow_add hε]
    _ ≤ r ^ (p.ξ.1 * Q p) * ε ^ (p.ξ.1 * (2 * p.d + 6)) * s21Unit p 1 0 g := by
        gcongr
    _ ≤ s21Unit p r z g := hle

/-- `s21_lower_ratio_of_event` for sites in `‖z‖_∞ ≤ B`. -/
theorem s21_lower_ratio_of_event_B (p : Parameters) (hQ : 0 ≤ Q p) {B : ℝ} {ε : ℝ} (hε : 0 < ε)
    {g : Distribution p.d}
    (hg : g ∉ {g | ∃ r : ℝ, ε ^ 2 ≤ r ∧ r ≤ 1 ∧ ∃ z : Space p.d, cubicalRadius z ≤ B ∧
          s21Unit p r z g < r ^ (p.ξ.1 * Q p) * ε ^ (p.ξ.1 * (2 * p.d + 6)) * s21Unit p 1 0 g})
    {r : ℝ} (hr1 : ε ^ 2 ≤ r) (hr2 : r ≤ 1) {z : Space p.d} (hz : cubicalRadius z ≤ B) :
    ε ^ (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6)) * s21Unit p 1 0 g ≤ s21Unit p r z g := by
  have hξ : 0 < p.ξ.1 := p.ξ.2
  have hle : r ^ (p.ξ.1 * Q p) * ε ^ (p.ξ.1 * (2 * p.d + 6)) * s21Unit p 1 0 g ≤
      s21Unit p r z g := by
    by_contra h
    exact hg ⟨r, hr1, hr2, z, hz, not_le.mp h⟩
  have hpow : ε ^ (2 * (p.ξ.1 * Q p)) ≤ r ^ (p.ξ.1 * Q p) := by
    rw [Real.rpow_mul hε.le, show ε ^ (2 : ℝ) = ε ^ 2 by norm_cast]
    exact Real.rpow_le_rpow (by positivity) hr1 (mul_nonneg hξ.le hQ)
  have hs0 : 0 ≤ s21Unit p 1 0 g := s21Unit_nonneg p 1 0 g
  calc ε ^ (2 * (p.ξ.1 * Q p) + p.ξ.1 * (2 * p.d + 6)) * s21Unit p 1 0 g
      = ε ^ (2 * (p.ξ.1 * Q p)) * ε ^ (p.ξ.1 * (2 * p.d + 6)) * s21Unit p 1 0 g := by
        rw [Real.rpow_add hε]
    _ ≤ r ^ (p.ξ.1 * Q p) * ε ^ (p.ξ.1 * (2 * p.d + 6)) * s21Unit p 1 0 g := by
        gcongr
    _ ≤ s21Unit p r z g := hle

end PositiveQMetric

#print axioms PositiveQMetric.s21_lower_ratio_of_event
#print axioms PositiveQMetric.s21_lower_ratio_of_event_B
