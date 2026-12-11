import PositiveQMetric.Field.AnnularBlock

/-! # The bad-event counting consequence of Lemma 2.3 -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory Classical
open HigherDimLFPP (Rd)
open HigherDimLQGMetric
namespace PositiveQMetric

/-- Applying a Gaussian block bound to selected indicators bounds every
specified bad-event intersection, with the exact exponent and constant one. -/
theorem blockBound_bad_intersection {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ}
    (m : Fin n → MeasurableSpace Ω) (hm : ∀ i, m i ≤ (inferInstance : MeasurableSpace Ω))
    {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q)
    (hunit : ∀ F : Fin n → Ω → ℝ,
      (∀ i, Measurable[m i] (F i)) →
      (∀ i ω, 0 ≤ F i ω ∧ F i ω ≤ 1) →
      ∫ ω, ∏ i, F i ω ∂P ≤ ∏ i, (∫ ω, F i ω ^ p ∂P) ^ p⁻¹)
    (E : Fin n → Set Ω) (hE : ∀ i, MeasurableSet[m i] (E i))
    (hEq : ∀ i, P.real (E i) ≤ q) (I : Finset (Fin n)) :
    P.real {ω | ∀ i ∈ I, ω ∈ E i} ≤ q ^ ((I.card : ℝ) / p) := by
  classical
  let S : Set Ω := {ω | ∀ i ∈ I, ω ∈ E i}
  let F : Fin n → Ω → ℝ := fun i ω => if i ∈ I then if ω ∈ E i then 1 else 0 else 1
  have hFm : ∀ i, Measurable[m i] (F i) := by
    intro i
    by_cases hi : i ∈ I
    · have heq : F i = (E i).indicator (fun _ => (1 : ℝ)) := by
        funext ω
        by_cases hω : ω ∈ E i <;> simp [F, hi, hω]
      rw [heq]
      exact measurable_const.indicator (hE i)
    · simp [F, hi]
  have hF01 : ∀ i ω, 0 ≤ F i ω ∧ F i ω ≤ 1 := by
    intro i ω
    dsimp [F]
    split_ifs <;> norm_num
  have hS : MeasurableSet S := by
    have heq : S = ⋂ i ∈ I, E i := by ext ω; simp [S]
    rw [heq]
    exact Finset.measurableSet_biInter I (fun i _ => hm i _ (hE i))
  have hl : (∫ ω, ∏ i, F i ω ∂P) = P.real S := by
    have heq : (fun ω => ∏ i, F i ω) = S.indicator (fun _ => (1 : ℝ)) := by
      funext ω
      by_cases hω : ω ∈ S
      · have hall : ∀ i ∈ I, ω ∈ E i := hω
        rw [Set.indicator_of_mem hω]
        apply Finset.prod_eq_one
        intro i hi
        by_cases hiI : i ∈ I
        · simp [F, hiI, hall i hiI]
        · simp [F, hiI]
      · obtain ⟨i, hi, hnot⟩ : ∃ i ∈ I, ω ∉ E i := by
          change ¬ (∀ i ∈ I, ω ∈ E i) at hω
          push Not at hω
          exact hω
        rw [Set.indicator_of_notMem hω]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [F, hi, hnot])
    rw [heq]
    simpa only [smul_eq_mul, mul_one] using integral_indicator_const (1 : ℝ) hS
  have hr (i : Fin n) : (∫ ω, F i ω ^ p ∂P) ^ p⁻¹ =
      if i ∈ I then (P.real (E i)) ^ p⁻¹ else 1 := by
    by_cases hi : i ∈ I
    · have heq : (fun ω => F i ω ^ p) = (E i).indicator (fun _ => (1 : ℝ)) := by
        funext ω
        by_cases hω : ω ∈ E i <;> simp [F, hi, hω, hp.ne']
      rw [heq, integral_indicator_const (1 : ℝ) (hm i _ (hE i))]
      simp [hi]
    · simp [F, hi]
  have hb := hunit F hFm hF01
  rw [hl] at hb
  simp_rw [hr] at hb
  rw [Finset.prod_ite_mem_eq] at hb
  calc
    P.real S ≤ ∏ i ∈ I, P.real (E i) ^ p⁻¹ := hb
    _ ≤ ∏ i ∈ I, q ^ p⁻¹ := Finset.prod_le_prod₀
      (fun i _ => Real.rpow_nonneg measureReal_nonneg _)
      (fun i _ => Real.rpow_le_rpow measureReal_nonneg (hEq i) (inv_nonneg.2 hp.le))
    _ = q ^ ((I.card : ℝ) / p) := by
      rw [Finset.prod_const, ← Real.rpow_natCast, ← Real.rpow_mul hq]
      congr 1
      simp [div_eq_mul_inv, mul_comm]

/-- The elementary union bound after the Gaussian intersection bound.
No independence is assumed. -/
theorem bad_event_count_of_intersections {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ}
    (E : Fin n → Set Ω) {p q δ : ℝ} (hp : 0 < p)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (hδ : 0 ≤ δ)
    (hinter : ∀ I : Finset (Fin n),
      P.real {ω | ∀ i ∈ I, ω ∈ E i} ≤ q ^ ((I.card : ℝ) / p)) :
    P {ω | δ * n ≤ (((Finset.univ : Finset (Fin n)).filter (fun i => ω ∈ E i)).card : ℝ)} ≤
      ENNReal.ofReal ((2 : ℝ) ^ n * q ^ (δ * n / p)) := by
  classical
  let M : Finset (Finset (Fin n)) := Finset.univ.powerset.filter (fun I => δ * n ≤ (I.card : ℝ))
  let S : Finset (Fin n) → Set Ω := fun I => {ω | ∀ i ∈ I, ω ∈ E i}
  let Bad : Set Ω := {ω | δ * n ≤ (((Finset.univ : Finset (Fin n)).filter (fun i => ω ∈ E i)).card : ℝ)}
  have hcover : Bad ⊆ ⋃ I ∈ M, S I := by
    intro ω hω
    let I : Finset (Fin n) := Finset.univ.filter (fun i => ω ∈ E i)
    have hI : I ∈ M := by simp only [M, Finset.mem_filter, Finset.mem_powerset]; exact ⟨Finset.filter_subset _ _, hω⟩
    simp only [Set.mem_iUnion]
    exact ⟨I, hI, fun i hi => (Finset.mem_filter.mp hi).2⟩
  have hcard : (M.card : ℝ) ≤ (2 : ℝ) ^ n := by
    have hh := Finset.card_le_card (Finset.filter_subset (fun I : Finset (Fin n) => δ * n ≤ (I.card : ℝ)) Finset.univ.powerset)
    simp only [Finset.card_powerset, Finset.card_univ, Fintype.card_fin] at hh
    exact_mod_cast hh
  have hterm (I : Finset (Fin n)) (hI : I ∈ M) : P.real (S I) ≤ q ^ (δ * n / p) := by
    apply (hinter I).trans
    exact Real.rpow_le_rpow_of_exponent_ge' hq hq1 (by positivity)
      ((div_le_div_iff_of_pos_right hp).2 (Finset.mem_filter.mp hI).2)
  change P Bad ≤ _
  rw [← ofReal_measureReal (μ := P) (s := Bad)]
  apply ENNReal.ofReal_le_ofReal
  calc
    P.real Bad ≤ P.real (⋃ I ∈ M, S I) := measureReal_mono hcover (measure_ne_top P _)
    _ ≤ ∑ I ∈ M, P.real (S I) := measureReal_biUnion_finset_le M S
    _ ≤ ∑ I ∈ M, q ^ (δ * n / p) := Finset.sum_le_sum hterm
    _ = M.card * q ^ (δ * n / p) := by simp [nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ n * q ^ (δ * n / p) :=
      mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hq _)

/-- Lemma 2.3's indicator-count consequence, with the same displacement and
separation constants as the full functional bound. -/
theorem annular_bad_event_count {d : ℕ} (hd : 1 ≤ d)
    {a b p : ℝ} (ha : 0 < a) (hab : a < b) (hp : 1 < p) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ L : ℕ,
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (h : Ω → DistRd d), IsWholeSpaceLGF h P →
      ∀ (x : Rd d) (z : ℕ → Rd d) (r : ℕ → ℝ), (∀ i, 0 < r i) →
      (∀ i, r (i + 1) ≤ (1 / 2 : ℝ) ^ L * r i) →
      (∀ i, ‖z i - x‖ ≤ κ * r i) →
      ∀ (n : ℕ) (U : Fin n → Set (Rd d)) (E : Fin n → Set Ω),
      (∀ i, U i ⊆ ann (z i) (a * r i) (b * r i)) →
      (∀ i, MeasurableSet[restrictionSigma h (U i)] (E i)) →
      ∀ q δ : ℝ, 0 ≤ q → q ≤ 1 → 0 ≤ δ → (∀ i, P.real (E i) ≤ q) →
      P {ω | δ * n ≤ (((Finset.univ : Finset (Fin n)).filter (fun i => ω ∈ E i)).card : ℝ)} ≤
        ENNReal.ofReal ((2 : ℝ) ^ n * q ^ (δ * n / p)) := by
  classical
  obtain ⟨κ, hκ, L, hL⟩ := annular_bounded_shifted hd ha hab hp
  refine ⟨κ, hκ, L, ?_⟩
  intro Ω _ P _ h hh x z r hpos hstep hz n U E hU hE q δ hq hq1 hδ hEq
  apply bad_event_count_of_intersections P E (by linarith) hq hq1 hδ
  exact blockBound_bad_intersection P (fun i => restrictionSigma h (U i))
    (fun i => restrictionSigma_le_ambient hh.measurable (U i)) (by linarith) hq
    (fun F hFm hF01 => hL P h hh x z r hpos hstep hz n U F hU hFm hF01)
    E hE hEq

end PositiveQMetric
