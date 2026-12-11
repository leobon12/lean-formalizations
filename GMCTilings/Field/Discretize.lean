import Mathlib
import GMCTilings.Field.TwoSidedBMGrowth

/-!
# Pathwise integrals as limits of finite linear combinations

`∫ w(x) F(r(x)) dμ(x) = lim_n Σ_j (∫_{r⁻¹ A_j} w dμ) F((j+1)/n)`, with `A_j = ((j/n), (j+1)/n]`. Used for the moving average (`r = id`, `w = q_d`,
in Lemma 2.C and (I1)) and for the radial part of the field (`r = ‖·‖`, `w = φ`, in the split). A finite linear combination of a Gaussian process is Gaussian,
so the limit is Gaussian (`LQGMetric.CircleAvgIndep.isGaussianProcess_of_ae_tendsto`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace GMCTilings

/-- The cells of the grid of mesh `1/(n+1)`. -/
def gridCell (n j : ℕ) : Set ℝ := Ioc ((j : ℝ) / (n + 1)) (((j : ℝ) + 1) / (n + 1))

/-- The right endpoint of a cell. -/
noncomputable def gridPt (n j : ℕ) : ℝ := ((j : ℝ) + 1) / (n + 1)

lemma gridCell_disjoint (n : ℕ) {i j : ℕ} (hij : i ≠ j) : Disjoint (gridCell n i) (gridCell n j) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [Set.disjoint_left]
  intro x hxi hxj
  rcases lt_or_gt_of_ne hij with h | h
  · have h1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    have h2 : ((i : ℝ) + 1) / (n + 1) ≤ (j : ℝ) / (n + 1) := div_le_div_of_nonneg_right h1 hn.le
    exact absurd (hxi.2.trans h2) (not_le.2 hxj.1)
  · have h1 : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
    have h2 : ((j : ℝ) + 1) / (n + 1) ≤ (i : ℝ) / (n + 1) := div_le_div_of_nonneg_right h1 hn.le
    exact absurd (hxj.2.trans h2) (not_le.2 hxi.1)

/-- A point `0 < s ≤ n + 1` lies in the cell with index `⌈(n+1)s⌉ - 1`. -/
lemma exists_gridCell {n : ℕ} {s : ℝ} (hs : 0 < s) (hsn : s ≤ n + 1) :
    ∃ j ∈ Finset.range ((n + 1) ^ 2), s ∈ gridCell n j ∧ s ≤ gridPt n j ∧ gridPt n j ≤ s + 1 / (n + 1) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set m := ⌈((n : ℝ) + 1) * s⌉₊ with hm
  have hpos : 0 < ((n : ℝ) + 1) * s := by positivity
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 (by
    intro h0
    rw [hm, Nat.ceil_eq_zero] at h0
    linarith)
  have hle : ((n : ℝ) + 1) * s ≤ m := Nat.le_ceil _
  have hlt : (m : ℝ) < ((n : ℝ) + 1) * s + 1 := Nat.ceil_lt_add_one hpos.le
  obtain ⟨j, hj⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have hjr : (m : ℝ) = (j : ℝ) + 1 := by rw [hj]; push_cast; ring
  rw [hjr] at hle hlt
  have hbd : m ≤ (n + 1) ^ 2 := by
    apply Nat.ceil_le.2
    push_cast
    nlinarith
  refine ⟨j, Finset.mem_range.2 (by omega), ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [div_lt_iff₀ hn]; nlinarith
  · rw [le_div_iff₀ hn]; nlinarith
  · unfold gridPt; rw [le_div_iff₀ hn]; nlinarith
  · unfold gridPt
    rw [div_le_iff₀ hn]
    have : (s + 1 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) = ((n : ℝ) + 1) * s + 1 := by
      field_simp
    rw [this]
    exact hlt.le

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- **Discretization of a pathwise integral.** -/
theorem tendsto_sum_gridCell {w r G : X → ℝ} {F : ℝ → ℝ} (hr : Measurable r)
    (hpos : ∀ᵐ x ∂μ, 0 < r x) (hF : ContinuousOn F (Ioi 0))
    (hw : Integrable w μ) (hG : Integrable (fun x => w x * G x) μ)
    (hbound : ∀ᵐ x ∂μ, w x ≠ 0 → ∀ τ, r x ≤ τ → τ ≤ r x + 1 → |F τ| ≤ G x) :
    Tendsto (fun n : ℕ => ∑ j ∈ Finset.range ((n + 1) ^ 2),
        (∫ x in r ⁻¹' gridCell n j, w x ∂μ) * F (gridPt n j)) atTop
      (𝓝 (∫ x, w x * F (r x) ∂μ)) := by
  classical
  have hmc : ∀ n j, MeasurableSet (r ⁻¹' gridCell n j) := fun n j => hr measurableSet_Ioc
  -- the step function
  let g : ℕ → X → ℝ := fun n x => ∑ j ∈ Finset.range ((n + 1) ^ 2),
    (r ⁻¹' gridCell n j).indicator (fun _ => F (gridPt n j)) x
  have hsum : ∀ n, ∑ j ∈ Finset.range ((n + 1) ^ 2), (∫ x in r ⁻¹' gridCell n j, w x ∂μ) * F (gridPt n j) =
      ∫ x, w x * g n x ∂μ := fun n => by
    simp only [g, Finset.mul_sum]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have : (fun x => w x * (r ⁻¹' gridCell n j).indicator (fun _ => F (gridPt n j)) x) =
          (r ⁻¹' gridCell n j).indicator (fun x => w x * F (gridPt n j)) := by
        funext x
        by_cases hx : x ∈ r ⁻¹' gridCell n j <;> simp [hx]
      rw [this, integral_indicator (hmc n j), integral_mul_const]
    · intro j _
      have : (fun x => w x * (r ⁻¹' gridCell n j).indicator (fun _ => F (gridPt n j)) x) =
          (r ⁻¹' gridCell n j).indicator (fun x => w x * F (gridPt n j)) := by
        funext x
        by_cases hx : x ∈ r ⁻¹' gridCell n j <;> simp [hx]
      rw [this]
      exact (hw.mul_const _).indicator (hmc n j)
  simp_rw [hsum]
  -- `g n x` is the value at the unique active cell
  have hval : ∀ n j x, j ∈ Finset.range ((n + 1) ^ 2) → r x ∈ gridCell n j → g n x = F (gridPt n j) := by
    intro n j x hj hx
    simp only [g]
    rw [Finset.sum_eq_single j]
    · exact Set.indicator_of_mem (show x ∈ r ⁻¹' gridCell n j from hx) _
    · intro i _ hij
      refine Set.indicator_of_notMem (show x ∉ r ⁻¹' gridCell n i from ?_) _
      exact fun hxi => (Set.disjoint_left.1 (gridCell_disjoint n hij) hxi) hx
    · exact fun h => absurd hj h
  have hzero : ∀ n x, (∀ j ∈ Finset.range ((n + 1) ^ 2), r x ∉ gridCell n j) → g n x = 0 := by
    intro n x h
    exact Finset.sum_eq_zero fun j hj =>
      Set.indicator_of_notMem (show x ∉ r ⁻¹' gridCell n j from h j hj) _
  refine tendsto_integral_of_dominated_convergence (fun x => |w x * G x|) ?_ hG.abs ?_ ?_
  · intro n
    refine hw.aestronglyMeasurable.mul ?_
    exact (Finset.measurable_sum _ fun j _ => (measurable_const.indicator (hmc n j))).aestronglyMeasurable
  · intro n
    filter_upwards [hpos, hbound] with x hx hb'
    by_cases hw0 : w x = 0
    · simp [hw0]
    have hb := hb' hw0
    have hG0 : 0 ≤ G x := (abs_nonneg _).trans (hb _ le_rfl (by linarith))
    rw [norm_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hG0]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    by_cases hsn : r x ≤ n + 1
    · obtain ⟨j, hj, h1, h2, h3⟩ := exists_gridCell hx hsn
      rw [hval n j x hj h1, Real.norm_eq_abs]
      refine hb _ h2 (h3.trans ?_)
      have : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      linarith
    · have hne : ∀ j ∈ Finset.range ((n + 1) ^ 2), r x ∉ gridCell n j := by
        intro j hj hmem
        have h1 : ((j : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ 2 := by
          have := Finset.mem_range.1 hj
          exact_mod_cast this
        have h2 : r x ≤ ((j : ℝ) + 1) / (n + 1) := hmem.2
        have h3 : ((j : ℝ) + 1) / (n + 1) ≤ n + 1 := by
          rw [div_le_iff₀ (by positivity)]; nlinarith
        exact hsn (h2.trans h3)
      rw [hzero n x hne, norm_zero]
      exact hG0
  · filter_upwards [hpos] with x hx
    refine Tendsto.const_mul _ ?_
    -- along `n`, the value is `F` at a point `τ_n ∈ [r x, r x + 1/(n+1)]`
    have hc : ContinuousAt F (r x) := hF.continuousAt (Ioi_mem_nhds hx)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hδε⟩ := Metric.continuousAt_iff.1 hc ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (max (r x) (1 / δ))
    refine ⟨N, fun n hn => ?_⟩
    have hnr : (N : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : r x ≤ n + 1 := by
      have := (le_max_left _ _).trans_lt hN
      linarith
    obtain ⟨j, hj, h2, h3, h4⟩ := exists_gridCell hx h1
    rw [hval n j x hj h2]
    refine hδε ?_
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]
    have h5 : 1 / δ < n + 1 := by
      have := (le_max_right _ _).trans_lt hN
      linarith
    have h6 : 1 / ((n : ℝ) + 1) < δ := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hδ] at h5
      linarith
    linarith

/-- A finite linear combination of a Gaussian process is a Gaussian process. -/
lemma isGaussianProcess_finsetSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T S ι : Type*}
    {Z : T → Ω → ℝ} (hZ : IsGaussianProcess Z P) {Y : S → Ω → ℝ} (s : S → Finset ι) (c : S → ι → ℝ)
    (g : S → ι → T) (h : ∀ a ω, Y a ω = ∑ i ∈ s a, c a i * Z (g a i) ω) :
    IsGaussianProcess Y P := by
  classical
  refine hZ.of_isGaussianProcess fun a => ?_
  let J : Finset T := (s a).image (g a)
  refine ⟨J, { toFun := fun x => ∑ i ∈ (s a).attach, c a i.1 *
                  x ⟨g a i.1, Finset.mem_image_of_mem _ i.2⟩
               map_add' := fun x y => by
                 simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
               map_smul' := fun r x => by
                 simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
                 exact Finset.sum_congr rfl fun i _ => by ring
               cont := by fun_prop }, fun ω => ?_⟩
  simp only [ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, Finset.restrict_def]
  rw [h a ω, ← Finset.sum_attach]

end GMCTilings
