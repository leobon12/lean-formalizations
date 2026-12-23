import NonposCharge.Proofs.S16NegA

/-!
# Lemma 16.17 (`lem:neggen`), part 2: a moment above one, and a lower bound with positive probability

`E[M^{1+δ}] = ∫ ν(dx) E[w(x) M^δ]`, and `M^δ` is at most the sum of `(∫_{D_i} w dν)^δ` over the shells `D_i` of radius `2^{-r-i}` around `x`
(for the coordinates in `I`). The two-point estimate gives a geometric series if `b² (1+δ) < 2 |I|`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal RealInnerProductSpace

namespace NonposCharge.Proofs

variable {d : ℕ}

/-- The spread condition for the scales `(r,t)`: `ν(π_I^{-1}(Q)) ≤ A (2^r ϱ)^{|I|}` for cubes of side `ϱ ≥ 2^{-t}`. No condition on the support. -/
def SpreadB (I : Finset (Fin d)) (A r t : ℝ) (ν : Measure (Space d)) : Prop :=
  ∀ (a : Fin d → ℝ) (ϱ : ℝ), (2 : ℝ) ^ (-t) ≤ ϱ →
    ν {x | ∀ i ∈ I, a i ≤ x i ∧ x i ≤ a i + ϱ} ≤ ENNReal.ofReal (A * ((2 : ℝ) ^ r * ϱ) ^ I.card)

theorem rpow_setLIntegral_cover {α : Type*} [MeasurableSpace α] (ν : Measure α) (f : α → ℝ≥0∞) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (D : ℕ → Set α) (n : ℕ) :
    (∫⁻ x in ⋃ i ∈ Finset.range n, D i, f x ∂ν) ^ δ ≤ ∑ i ∈ Finset.range n, (∫⁻ x in D i, f x ∂ν) ^ δ := by
  induction n with
  | zero => simp [hδ]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.range_add_one, Finset.set_biUnion_insert, union_comm]
    refine (ENNReal.rpow_le_rpow (lintegral_union_le _ _ _) hδ.le).trans ((ENNReal.rpow_add_le_add_rpow _ _ hδ.le hδ1).trans ?_)
    exact add_le_add ih le_rfl

/-- The cube around `x` in the coordinates of `I`. -/
def cyl (I : Finset (Fin d)) (x : Space d) (ϱ : ℝ) : Set (Space d) := {y | ∀ j ∈ I, |y j - x j| ≤ ϱ}

theorem measurableSet_cyl (I : Finset (Fin d)) (x : Space d) (ϱ : ℝ) : MeasurableSet (cyl I x ϱ) := by
  have : cyl I x ϱ = ⋂ j ∈ I, {y : Space d | |y j - x j| ≤ ϱ} := by ext y; simp [cyl]
  rw [this]
  refine Finset.measurableSet_biInter _ fun j _ => measurableSet_le ?_ measurable_const
  exact (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) j).continuous.sub continuous_const).abs).measurable

/-- `y` is outside of the cylinder of radius `ϱ`, so the distance is more than `ϱ`. -/
theorem lt_norm_of_notMem_cyl {I : Finset (Fin d)} {x y : Space d} {ϱ : ℝ} (h : y ∉ cyl I x ϱ) : ϱ < ‖x - y‖ := by
  simp only [cyl, mem_ofPred_eq, not_forall, not_le] at h
  obtain ⟨j, -, hj⟩ := h
  have h1 : ‖(x - y) j‖ ≤ ‖x - y‖ := PiLp.norm_apply_le _ j
  rw [PiLp.sub_apply, Real.norm_eq_abs, abs_sub_comm] at h1
  exact hj.trans_le h1

theorem measure_cyl_le {I : Finset (Fin d)} {A r t : ℝ} {ν : Measure (Space d)} (hν : SpreadB I A r t ν) (x : Space d) (i : ℕ) (hi : r + i ≤ t) :
    ν (cyl I x ((2 : ℝ) ^ (-(r + i)))) ≤ ENNReal.ofReal (A * 2 ^ I.card * Real.exp (-(I.card * Real.log 2) * i)) := by
  have h0 := scale_pos (-(r + i))
  have h := hν (fun j => x j - (2 : ℝ) ^ (-(r + i))) (2 * (2 : ℝ) ^ (-(r + i))) ((scale_le hi).trans (by linarith))
  refine (measure_mono fun y hy j hj => ?_).trans (h.trans_eq ?_)
  · have := abs_le.1 (hy j hj)
    constructor <;> linarith
  · congr 1
    have e : (2 : ℝ) ^ r * (2 * (2 : ℝ) ^ (-(r + i))) = 2 * Real.exp (-(Real.log 2) * i) := by
      rw [show -(r + (i : ℝ)) = -r + -(i : ℝ) by ring, Real.rpow_add two_pos, Real.rpow_neg two_pos.le r, Real.rpow_def_of_pos two_pos (-(i : ℝ))]
      have := (scale_pos r).ne'
      field_simp
    rw [e, mul_pow, ← Real.exp_nat_mul, ← mul_assoc]
    congr 2; ring

/-- **A moment above one**, for the scales `(r,t)`, with a constant which does not depend on `r`, `t`, `ν`. -/
theorem exists_moment [NeZero d] (K : NoiseKernel d) (I : Finset (Fin d)) {b δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hb : b ^ 2 * (1 + δ) < 2 * I.card)
    {A : ℝ} (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (r t : ℝ), r ≤ t → ∀ (ν : Measure (Space d)) [IsProbabilityMeasure ν],
      SpreadB I A r t ν → ∫⁻ ω, massB S b r t ν ω ^ (1 + δ) ∂P ≤ ENNReal.ofReal C := by
  obtain ⟨R, hR⟩ := exists_isKernelRadius K
  set L := Real.log 2 with hL
  have hL0 : 0 < L := Real.log_pos one_lt_two
  set C₀ := Real.log (4 * R) with hC₀
  have hLC : L ≤ C₀ := Real.log_le_log two_pos (by linarith [hR.1])
  set s : ℝ := (I.card : ℝ) with hs
  set A' : ℝ := A * 2 ^ I.card with hA'
  have hA'1 : 1 ≤ A' := one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ one_le_two)
  set q := Real.exp (-(δ * L * (s - b ^ 2 * (1 + δ) / 2))) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by
    rw [hq, Real.exp_lt_one_iff]
    have : 0 < δ * L * (s - b ^ 2 * (1 + δ) / 2) := mul_pos (mul_pos hδ hL0) (by linarith)
    linarith
  set K₀ := Real.exp (δ * (b ^ 2 * C₀)) * A' ^ δ with hK₀
  have hK0 : 0 < K₀ := by positivity
  refine ⟨K₀ * (1 - q)⁻¹, mul_pos hK0 (inv_pos.2 (by linarith)), fun {Ω _ P} S r t hrt ν _ hν => ?_⟩
  have := S.isProbabilityMeasure
  have hwm := measurable_wB S b hrt
  have hMm := measurable_massB S b hrt ν
  have hx : ∀ x, ∫⁻ ω, wB S b r t x ω * massB S b r t ν ω ^ δ ∂P ≤ ENNReal.ofReal (K₀ * (1 - q)⁻¹) := fun x => by
    set n := ⌊t - r⌋₊ with hn
    have hnt : (n : ℝ) ≤ t - r := Nat.floor_le (by linarith)
    have hnt' : t - r < n + 1 := Nat.lt_floor_add_one _
    let E : ℕ → Set (Space d) := fun i => if i = 0 then univ else cyl I x ((2 : ℝ) ^ (-(r + i)))
    let D : ℕ → Set (Space d) := fun i => if i < n then E i \ cyl I x ((2 : ℝ) ^ (-(r + (i + 1 : ℕ)))) else E i
    have hEm : ∀ i, MeasurableSet (E i) := fun i => by
      by_cases h : i = 0
      · simp only [E, h, ite_true, MeasurableSet.univ]
      · simp only [E, h, ite_false]; exact measurableSet_cyl _ _ _
    have hDm : ∀ i, MeasurableSet (D i) := fun i => by
      by_cases h : i < n
      · simp only [D, h, ite_true]; exact (hEm i).diff (measurableSet_cyl _ _ _)
      · simp only [D, h, ite_false]; exact hEm i
    have hDE : ∀ i, D i ⊆ E i := fun i => by
      by_cases h : i < n
      · simp only [D, h, ite_true]; exact sdiff_subset
      · simp only [D, h, ite_false]; exact Subset.rfl
    have hcov : (⋃ i ∈ Finset.range (n + 1), D i) = univ := by
      refine eq_univ_of_forall fun y => ?_
      classical
      set m := Nat.findGreatest (fun i => y ∈ E i) n with hm
      have hy0 : y ∈ E 0 := by simp only [E, ite_true, mem_univ]
      have hmE : y ∈ E m := Nat.findGreatest_spec (P := fun i => y ∈ E i) (Nat.zero_le n) hy0
      have hmn : m ≤ n := Nat.findGreatest_le n
      refine mem_iUnion₂.2 ⟨m, Finset.mem_range.2 (by omega), ?_⟩
      by_cases h : m < n
      · simp only [D, h, ite_true]
        refine ⟨hmE, fun hc => Nat.findGreatest_is_greatest (P := fun i => y ∈ E i) (Nat.lt_succ_self m) h ?_⟩
        simp only [E, Nat.succ_ne_zero, ite_false]; exact hc
      · simp only [D, h, ite_false]; exact hmE
    have hνD : ∀ i ≤ n, ν (D i) ≤ ENNReal.ofReal (A' * Real.exp (-(s * L) * i)) := fun i hi => by
      refine (measure_mono (hDE i)).trans ?_
      by_cases h : i = 0
      · simp only [E, h, ite_true, measure_univ, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
        exact ENNReal.one_le_ofReal.2 hA'1
      · simp only [E, h, ite_false]
        exact measure_cyl_le hν x i (by have : (i : ℝ) ≤ n := by exact_mod_cast hi
                                        linarith)
    have hterm : ∀ i ∈ Finset.range (n + 1), ∫⁻ ω, wB S b r t x ω * (∫⁻ y in D i, wB S b r t y ω ∂ν) ^ δ ∂P ≤ ENNReal.ofReal (K₀ * q ^ i) := fun i hi => by
      have hin : i ≤ n := by have := Finset.mem_range.1 hi; omega
      have hin' : (i : ℝ) ≤ n := by exact_mod_cast hin
      have hσt : r + i ≤ t := by linarith
      have hC : ∀ y ∈ D i, ⟪bandKer K (r + i) t x, bandKer K (r + i) t y⟫ ≤ C₀ := fun y hy => by
        by_cases h : i < n
        · simp only [D, h, ite_true] at hy
          refine inner_bandKer_le_log hR hσt (le_trans (le_of_eq ?_) (lt_norm_of_notMem_cyl hy.2).le)
          rw [show -(r + ((i + 1 : ℕ) : ℝ)) = -(r + i) - 1 by push_cast; ring, Real.rpow_sub two_pos, Real.rpow_one]
        · refine (real_inner_le_norm _ _).trans ?_
          rw [norm_bandKer K hσt, norm_bandKer K hσt, Real.mul_self_sqrt (mul_nonneg (sub_nonneg.2 hσt) hL0.le)]
          have : (i : ℝ) = n := by exact_mod_cast le_antisymm hin (not_lt.1 h)
          nlinarith
      refine (lintegral_wB_mul_rpow_le S b hδ hδ1 (by linarith [i.cast_nonneg (α := ℝ)]) hσt x (hDm i) hC ν).trans ?_
      refine (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (hνD i hin) hδ.le)).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_mul (Real.exp_pos _).le, Real.mul_rpow (by positivity) (Real.exp_pos _).le,
        ← Real.exp_mul, hK₀, hq, ← Real.exp_nat_mul]
      congr 1
      have e : Real.exp (δ * (b ^ 2 * C₀) + 1 / 2 * b ^ 2 * ((r + i - r) * L) * (δ * (1 + δ))) * (A' ^ δ * Real.exp (-(s * L) * i * δ)) =
          A' ^ δ * Real.exp (δ * (b ^ 2 * C₀) + 1 / 2 * b ^ 2 * ((r + i - r) * L) * (δ * (1 + δ)) + -(s * L) * i * δ) := by
        rw [Real.exp_add _ (-(s * L) * i * δ)]; ring
      have e2 : Real.exp (δ * (b ^ 2 * C₀)) * A' ^ δ * Real.exp (i * -(δ * L * (s - b ^ 2 * (1 + δ) / 2))) =
          A' ^ δ * Real.exp (δ * (b ^ 2 * C₀) + i * -(δ * L * (s - b ^ 2 * (1 + δ) / 2))) := by
        rw [Real.exp_add]; ring
      rw [e, e2]
      congr 2; ring
    have hle : ∀ ω, wB S b r t x ω * massB S b r t ν ω ^ δ ≤ ∑ i ∈ Finset.range (n + 1), wB S b r t x ω * (∫⁻ y in D i, wB S b r t y ω ∂ν) ^ δ := fun ω => by
      rw [← Finset.mul_sum]
      refine mul_le_mul' le_rfl ?_
      have h := rpow_setLIntegral_cover ν (fun y => wB S b r t y ω) hδ hδ1.le D (n + 1)
      rwa [hcov, setLIntegral_univ] at h
    refine (lintegral_mono hle).trans ?_
    have hmi : ∀ i, Measurable fun ω => wB S b r t x ω * (∫⁻ y in D i, wB S b r t y ω ∂ν) ^ δ := fun i =>
      (hwm.comp (measurable_id.prodMk measurable_const)).mul ((hwm.lintegral_prod_right' (ν := ν.restrict (D i))).pow_const δ)
    rw [lintegral_finsetSum _ fun i _ => hmi i]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity, ← Finset.mul_sum]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hK0.le)
    rw [← tsum_geometric_of_lt_one hq0.le hq1]
    exact (summable_geometric_of_lt_one hq0.le hq1).sum_le_tsum _ fun i _ => by positivity
  have heq : ∀ ω, massB S b r t ν ω ^ (1 + δ) = ∫⁻ x, wB S b r t x ω * massB S b r t ν ω ^ δ ∂ν := fun ω => by
    have hmr : Measurable fun x => wB S b r t x ω := hwm.comp (measurable_const.prodMk measurable_id)
    rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one hδ.le, ENNReal.rpow_one, lintegral_mul_const _ hmr]
    rfl
  simp only [heq]
  rw [lintegral_lintegral_swap (hwm.mul ((hMm.pow_const δ).comp measurable_fst)).aemeasurable]
  exact (lintegral_mono hx).trans_eq (by simp)

/-- **Positive probability**: `P[M < 1/2] ≤ 1 - p`, with `p ∈ (0,1)` which does not depend on `r`, `t`, `ν`. -/
theorem exists_prob [NeZero d] (K : NoiseKernel d) (I : Finset (Fin d)) {b : ℝ} (hb : b ^ 2 < 2 * I.card) {A : ℝ} (hA : 1 ≤ A) :
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (r t : ℝ), r ≤ t →
      ∀ (ν : Measure (Space d)) [IsProbabilityMeasure ν], SpreadB I A r t ν → P {ω | massB S b r t ν ω < 1 / 2} ≤ ENNReal.ofReal (1 - p) := by
  obtain ⟨δ, hδ, hδ1, hbδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ b ^ 2 * (1 + δ) < 2 * I.card := by
    have hpos : 0 < 2 * (I.card : ℝ) - b ^ 2 := by linarith
    have h2 : 0 < b ^ 2 + 1 := by positivity
    refine ⟨min (1 / 2) ((2 * (I.card : ℝ) - b ^ 2) / (2 * (b ^ 2 + 1))), lt_min (by norm_num) (by positivity), (min_le_left _ _).trans_lt (by norm_num), ?_⟩
    have h3 := min_le_right (1 / 2 : ℝ) ((2 * (I.card : ℝ) - b ^ 2) / (2 * (b ^ 2 + 1)))
    rw [le_div_iff₀ (by positivity)] at h3
    have h4 : 0 < min (1 / 2 : ℝ) ((2 * (I.card : ℝ) - b ^ 2) / (2 * (b ^ 2 + 1))) := lt_min (by norm_num) (by positivity)
    nlinarith [sq_nonneg b]
  obtain ⟨C, hC, h⟩ := exists_moment K I hδ hδ1 hbδ hA
  set p₀ : ℝ := ((1 / 2) / C ^ (1 / (1 + δ))) ^ ((1 + δ) / δ) with hp₀
  have hp0 : 0 < p₀ := by positivity
  have hd1 : 0 < 1 + δ := by linarith
  refine ⟨min p₀ (1 / 2), lt_min hp0 (by norm_num), (min_le_right _ _).trans_lt (by norm_num), fun {Ω _ P} S r t hrt ν _ hν => ?_⟩
  have := S.isProbabilityMeasure
  have hMm := measurable_massB S b hrt ν
  set M := massB S b r t ν with hM
  set E : Set Ω := {ω | M ω < 1 / 2} with hE
  have hEm : MeasurableSet E := measurableSet_lt hMm measurable_const
  have h1 : (1 : ℝ≥0∞) ≤ 1 / 2 + ENNReal.ofReal C ^ (1 / (1 + δ)) * P Eᶜ ^ (δ / (1 + δ)) := by
    calc (1 : ℝ≥0∞) = ∫⁻ ω, M ω ∂P := by rw [hM, lintegral_massB S b hrt ν, measure_univ]
      _ ≤ ∫⁻ ω, (1 / 2 + (M ω ^ (1 + δ)) ^ (1 / (1 + δ)) * (Eᶜ.indicator 1 ω) ^ (δ / (1 + δ))) ∂P := by
          refine lintegral_mono fun ω => ?_
          by_cases hω : ω ∈ E
          · exact (le_of_lt hω).trans le_self_add
          · simp only [indicator_of_mem (mem_compl hω), Pi.one_apply, ENNReal.one_rpow, mul_one, ← ENNReal.rpow_mul, mul_one_div_cancel hd1.ne', ENNReal.rpow_one]
            exact le_add_self
      _ = 1 / 2 + ∫⁻ ω, (M ω ^ (1 + δ)) ^ (1 / (1 + δ)) * (Eᶜ.indicator 1 ω) ^ (δ / (1 + δ)) ∂P := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ 1 / 2 + (∫⁻ ω, M ω ^ (1 + δ) ∂P) ^ (1 / (1 + δ)) * (∫⁻ ω, Eᶜ.indicator 1 ω ∂P) ^ (δ / (1 + δ)) := by
          refine add_le_add le_rfl (ENNReal.lintegral_mul_norm_pow_le (hMm.pow_const _).aemeasurable
            (measurable_one.indicator hEm.compl).aemeasurable (by positivity) (by positivity) (by field_simp))
      _ ≤ _ := by
          rw [lintegral_indicator_one hEm.compl]
          exact add_le_add le_rfl (mul_le_mul' (ENNReal.rpow_le_rpow (h S r t hrt ν hν) (by positivity)) le_rfl)
  have h2 : ENNReal.ofReal p₀ ≤ P Eᶜ := by
    have hr : P Eᶜ = ENNReal.ofReal (P.real Eᶜ) := by rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have h0 : 0 ≤ P.real Eᶜ := measureReal_nonneg
    rw [hr, ENNReal.ofReal_rpow_of_pos hC, ENNReal.ofReal_rpow_of_nonneg h0 (by positivity), ← ENNReal.ofReal_mul (by positivity),
      show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by rw [ENNReal.ofReal_div_of_pos two_pos]; simp, ← ENNReal.ofReal_add (by norm_num) (by positivity),
      ENNReal.one_le_ofReal] at h1
    rw [hr]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : (1 / 2) / C ^ (1 / (1 + δ)) ≤ P.real Eᶜ ^ (δ / (1 + δ)) := by
      rw [div_le_iff₀ (by positivity)]; linarith
    refine (Real.rpow_le_rpow (by positivity) h3 (by positivity)).trans (le_of_eq ?_)
    rw [← Real.rpow_mul h0, show δ / (1 + δ) * ((1 + δ) / δ) = 1 by field_simp, Real.rpow_one]
  have h4 : P E = 1 - P Eᶜ := by rw [prob_compl_eq_one_sub hEm, ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]
  rw [h4, ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]
  exact tsub_le_tsub_left ((ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans h2) 1

end NonposCharge.Proofs
