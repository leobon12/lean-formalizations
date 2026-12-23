import NonposCharge.Proofs.S16NegB

/-!
# Lemma 16.17 (`lem:neggen`), part 3: many separated cells

A spread probability measure `ν` in the cube `C_A` has at least `c 2^k` cells of side `2^{-k}` (for the coordinates in `I`) of mass at least
`θ 2^{-k|I|}`, with mutual distances more than `2 R 2^{-k}`. Deterministic.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox)
open scoped NNReal ENNReal RealInnerProductSpace

namespace NonposCharge.Proofs

variable {d : ℕ}

/-- The half-open cell with index `z`, in the coordinates of `I`; `D = 2^k`. -/
def cell (I : Finset (Fin d)) (D : ℝ) (z : Fin d → ℤ) : Set (Space d) := {x | ∀ i ∈ I, (z i : ℝ) ≤ D * x i ∧ D * x i < z i + 1}

theorem measurableSet_cell (I : Finset (Fin d)) (D : ℝ) (z : Fin d → ℤ) : MeasurableSet (cell I D z) := by
  have : cell I D z = ⋂ j ∈ I, {y : Space d | (z j : ℝ) ≤ D * y j ∧ D * y j < z j + 1} := by ext y; simp [cell]
  rw [this]
  refine Finset.measurableSet_biInter _ fun j _ => ?_
  have h : Measurable fun y : Space d => D * y j := ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) j).continuous.measurable).const_mul D
  exact (measurableSet_le measurable_const h).inter (measurableSet_lt h measurable_const)

theorem scale_nat (k : ℕ) : (2 : ℝ) ^ (-(k : ℝ)) = ((2 : ℝ) ^ k)⁻¹ := by rw [Real.rpow_neg two_pos.le, Real.rpow_natCast]

theorem measure_cell_le {I : Finset (Fin d)} {A t : ℝ} {ν : Measure (Space d)} (hν : SpreadB I A 0 t ν) {k : ℕ} (hk : (k : ℝ) ≤ t)
    (z : Fin d → ℤ) : ν (cell I (2 ^ k) z) ≤ ENNReal.ofReal (A * (((2 : ℝ) ^ k)⁻¹) ^ I.card) := by
  have hD : (0 : ℝ) < 2 ^ k := by positivity
  have h := hν (fun j => z j / 2 ^ k) ((2 : ℝ) ^ (-(k : ℝ))) (scale_le hk)
  rw [Real.rpow_zero, one_mul, scale_nat] at h
  refine (measure_mono fun y hy j hj => ?_).trans h
  obtain ⟨h1, h2⟩ := hy j hj
  constructor
  · rw [div_le_iff₀ hD]; linarith
  · rw [← one_div, ← add_div, le_div_iff₀ hD]; linarith

theorem exists_cells (I : Finset (Fin d)) (hI : I.Nonempty) {A R : ℝ} (hA : 1 ≤ A) :
    ∃ c θ : ℝ, 0 < c ∧ 0 < θ ∧ θ ≤ 1 ∧ ∀ (t : ℝ) (k : ℕ), (k : ℝ) ≤ t → ∀ (ν : Measure (Space d)) [IsProbabilityMeasure ν], SpreadB I A 0 t ν →
      ν (cbox 0 A)ᶜ = 0 → ∃ Z : Finset (Fin d → ℤ), c * 2 ^ k ≤ Z.card ∧
        (∀ z ∈ Z, ENNReal.ofReal (θ * (((2 : ℝ) ^ k)⁻¹) ^ I.card) ≤ ν (cell I (2 ^ k) z)) ∧
        ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → ∀ x ∈ cell I (2 ^ k) z, ∀ x' ∈ cell I (2 ^ k) z', 2 * R < 2 ^ k * ‖x - x'‖ := by
  classical
  set q : ℕ := ⌈2 * R⌉₊ + 2 with hq
  have : NeZero q := ⟨by omega⟩
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hqd : (1 : ℝ) ≤ (q : ℝ) ^ d := one_le_pow₀ hq1
  have hA3 : (1 : ℝ) ≤ (2 * A + 3) ^ I.card := one_le_pow₀ (by linarith)
  set s := I.card with hs
  have hs1 : s ≠ 0 := (Finset.card_pos.2 hI).ne'
  set θ : ℝ := (2 * (q : ℝ) ^ d * (2 * A + 3) ^ s)⁻¹ with hθ
  have hθ0 : 0 < θ := by positivity
  refine ⟨(2 * (q : ℝ) ^ d * A)⁻¹, θ, by positivity, hθ0, inv_le_one_of_one_le₀ (by nlinarith), fun t k hk ν _ hν hsupp => ?_⟩
  set D : ℝ := 2 ^ k with hD
  have hD1 : 1 ≤ D := one_le_pow₀ one_le_two
  have hD0 : 0 < D := by linarith
  set N : ℤ := ⌈D * A⌉ with hN
  have hN0 : 0 ≤ N := Int.ceil_nonneg (by positivity)
  let T : Finset (Fin d → ℤ) := Fintype.piFinset fun i => if i ∈ I then Finset.Icc (-N) N else {0}
  have hcard : (T.card : ℝ) ≤ ((2 * A + 3) * D) ^ s := by
    have h1 : T.card = (2 * N + 1).toNat ^ s := by
      rw [Fintype.card_piFinset, hs, ← Finset.prod_const, ← Finset.prod_subset (Finset.subset_univ I) fun i _ hi => ?_]
      · refine Finset.prod_congr rfl fun i hi => ?_
        rw [ite_eq_left hi, Int.card_Icc]; congr 1; ring
      · rw [ite_eq_right hi, Finset.card_singleton]
    have h2 : (((2 * N + 1).toNat : ℕ) : ℝ) = 2 * N + 1 := by
      have : (((2 * N + 1).toNat : ℕ) : ℤ) = 2 * N + 1 := Int.toNat_of_nonneg (by omega)
      exact_mod_cast congrArg (Int.cast : ℤ → ℝ) this
    rw [h1, Nat.cast_pow, h2]
    have h3 : (N : ℝ) < D * A + 1 := Int.ceil_lt_add_one _
    have h4 : (0 : ℝ) ≤ N := by exact_mod_cast hN0
    exact pow_le_pow_left₀ (by linarith) (by nlinarith) s
  let m : (Fin d → ℤ) → ℝ := fun z => ν.real (cell I D z)
  have hm0 : ∀ z, 0 ≤ m z := fun z => measureReal_nonneg
  have hmle : ∀ z, m z ≤ A * D⁻¹ ^ s := fun z => ENNReal.toReal_le_of_le_ofReal (by positivity) (measure_cell_le hν hk z)
  have hsum : 1 ≤ ∑ z ∈ T, m z := by
    have h1 : cbox (0 : Space d) A ⊆ ⋃ z ∈ T, cell I D z := fun x hx => by
      refine mem_iUnion₂.2 ⟨fun i => if i ∈ I then ⌊D * x i⌋ else 0, Fintype.mem_piFinset.2 fun i => ?_, fun i hi => ?_⟩
      · by_cases hi : i ∈ I
        · simp only [hi, ite_true, Finset.mem_Icc]
          have h2 : |x i - (0 : Space d) i| ≤ A := hx i
          rw [PiLp.zero_apply, sub_zero, abs_le] at h2
          have h3 : D * A ≤ N := Int.le_ceil _
          constructor
          · refine Int.le_floor.2 ?_
            push_cast; nlinarith
          · have h4 : (⌊D * x i⌋ : ℝ) ≤ D * x i := Int.floor_le _
            have : (⌊D * x i⌋ : ℝ) ≤ N := by nlinarith
            exact_mod_cast this
        · simp only [hi, ite_false, Finset.mem_singleton]
      · simp only [hi, ite_true]
        exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
    have h2 : ν.real (cbox (0 : Space d) A) = 1 := by
      have h3 : (1 : ℝ≥0∞) ≤ ν (cbox (0 : Space d) A) := by
        rw [← measure_univ (μ := ν), ← union_compl_self (cbox (0 : Space d) A)]
        exact (measure_union_le _ _).trans_eq (by rw [hsupp, add_zero])
      rw [Measure.real, le_antisymm prob_le_one h3, ENNReal.toReal_one]
    calc (1 : ℝ) ≤ ν.real (⋃ z ∈ T, cell I D z) := h2 ▸ measureReal_mono h1 (measure_ne_top _ _)
      _ ≤ _ := measureReal_biUnion_finset_le _ _
  let res : (Fin d → ℤ) → Fin d → ZMod q := fun z i => (z i : ZMod q)
  obtain ⟨ρ, -, hρ⟩ : ∃ ρ ∈ (Finset.univ : Finset (Fin d → ZMod q)), ((q : ℝ) ^ d)⁻¹ ≤ ∑ z ∈ T with res z = ρ, m z := by
    refine Finset.exists_le_of_sum_le Finset.univ_nonempty ?_
    rw [Finset.sum_fiberwise, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [mul_inv_cancel₀ (by positivity)]
    exact hsum
  set T' := T.filter fun z => res z = ρ with hT'
  set Z := T'.filter fun z => θ * D⁻¹ ^ s ≤ m z with hZ
  have hDs : D ^ s * D⁻¹ ^ s = 1 := by rw [← mul_pow, mul_inv_cancel₀ hD0.ne', one_pow]
  have hbad : ∑ z ∈ T' with ¬ θ * D⁻¹ ^ s ≤ m z, m z ≤ (2 * (q : ℝ) ^ d)⁻¹ := by
    calc _ ≤ ∑ z ∈ T' with ¬ θ * D⁻¹ ^ s ≤ m z, θ * D⁻¹ ^ s := Finset.sum_le_sum fun z hz => (not_le.1 (Finset.mem_filter.1 hz).2).le
      _ ≤ ((2 * A + 3) * D) ^ s * (θ * D⁻¹ ^ s) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right (le_trans ?_ hcard) (by positivity)
          exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans (Finset.card_le_card (Finset.filter_subset _ _))
      _ = (2 * A + 3) ^ s * θ * (D ^ s * D⁻¹ ^ s) := by rw [mul_pow]; ring
      _ = _ := by rw [hDs, mul_one, hθ]; field_simp
  have hgood : (2 * (q : ℝ) ^ d)⁻¹ ≤ Z.card * (A * D⁻¹ ^ s) := by
    have h1 := Finset.sum_filter_add_sum_filter_not T' (fun z => θ * D⁻¹ ^ s ≤ m z) m
    have h2 : ∑ z ∈ Z, m z ≤ Z.card * (A * D⁻¹ ^ s) := by
      rw [← nsmul_eq_mul]; exact Finset.sum_le_card_nsmul _ _ _ fun z _ => hmle z
    have h3 : ((q : ℝ) ^ d)⁻¹ = (2 * (q : ℝ) ^ d)⁻¹ + (2 * (q : ℝ) ^ d)⁻¹ := by field_simp; norm_num
    linarith
  refine ⟨Z, ?_, fun z hz => ?_, fun z hz z' hz' hne x hx x' hx' => ?_⟩
  · have h1 := mul_le_mul_of_nonneg_right hgood (show 0 ≤ D ^ s * A⁻¹ by positivity)
    have h2 : Z.card * (A * D⁻¹ ^ s) * (D ^ s * A⁻¹) = Z.card := by
      rw [show Z.card * (A * D⁻¹ ^ s) * (D ^ s * A⁻¹) = Z.card * (A * A⁻¹) * (D ^ s * D⁻¹ ^ s) by ring, hDs, mul_inv_cancel₀ (by positivity)]; ring
    rw [h2] at h1
    refine le_trans ?_ h1
    have h3 : D ≤ D ^ s := le_self_pow₀ hD1 hs1
    rw [mul_inv, mul_assoc, mul_comm A⁻¹]
    gcongr
  · have h1 := (Finset.mem_filter.1 hz).2
    exact ENNReal.ofReal_le_of_le_toReal h1
  · have hr : ∀ z ∈ Z, z ∈ T ∧ res z = ρ := fun z hz => Finset.mem_filter.1 (Finset.mem_filter.1 hz).1
    obtain ⟨hzT, hzr⟩ := hr z hz
    obtain ⟨hzT', hzr'⟩ := hr z' hz'
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    have hiI : i ∈ I := by
      by_contra h
      have h1 := Fintype.mem_piFinset.1 hzT i
      have h2 := Fintype.mem_piFinset.1 hzT' i
      simp only [h, ite_false, Finset.mem_singleton] at h1 h2
      exact hi (h1.trans h2.symm)
    have hdvd : (q : ℤ) ∣ z i - z' i := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
      exact congrFun (hzr.trans hzr'.symm) i
    have h1 : (q : ℤ) ≤ |z i - z' i| := Int.le_of_dvd (abs_pos.2 (sub_ne_zero.2 hi)) ((dvd_abs _ _).2 hdvd)
    have h2 : (q : ℝ) ≤ |(z i : ℝ) - z' i| := by exact_mod_cast h1
    have h3 : 2 * R + 2 ≤ q := by rw [hq]; push_cast; linarith [Nat.le_ceil (2 * R)]
    obtain ⟨a1, a2⟩ := hx i hiI
    obtain ⟨b1, b2⟩ := hx' i hiI
    have h4 : ‖(x - x') i‖ ≤ ‖x - x'‖ := PiLp.norm_apply_le _ i
    rw [PiLp.sub_apply, Real.norm_eq_abs] at h4
    have h5 : 2 * R < |D * (x i - x' i)| := by
      rcases le_abs.1 h2 with h | h
      · refine lt_of_lt_of_le ?_ (le_abs_self _); rw [mul_sub]; linarith
      · refine lt_of_lt_of_le ?_ (neg_abs_le _ |> neg_le.1 |> fun h => h); rw [mul_sub]; linarith
    rw [abs_mul, abs_of_pos hD0] at h5
    exact h5.trans_le (mul_le_mul_of_nonneg_left h4 hD0.le)

end NonposCharge.Proofs
