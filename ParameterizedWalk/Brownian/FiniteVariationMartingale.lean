import ParameterizedWalk.Brownian.ContinuousMartingale

/-!
# A continuous process of finite variation with orthogonal increments vanishes

Blueprint W5, proof of Lemma 9.3: "a continuous martingale of finite variation, null at `0`, is zero". The proof needs no
second moment and no stopping: we apply a discrete Taylor expansion to the convex function `f(x) = √(1 + x²) - 1`, for which
`f' ` is bounded and `|f(y) - f(x) - f'(x)(y - x)| ≤ min(2|y - x|, (y - x)²/2)`. The first order term has mean zero, and the
remainder tends to `0` almost surely, dominated by twice the variation.

* `regAbs`, `regAbsDeriv`: the function `f` and its derivative;
* `ae_eq_zero_of_orthogonal_increments`: the theorem. The orthogonality hypothesis is stated with `f'`, so that adaptedness of
  `N` itself is not needed (only a predictable version of `f'(N_s)`, see `PCAFUniqueness.lean`).
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace ParameterizedWalk

/-- `f(x) = √(1 + x²) - 1`. -/
noncomputable def regAbs (x : ℝ) : ℝ := Real.sqrt (1 + x ^ 2) - 1

/-- `f'(x) = x/√(1 + x²)`. -/
noncomputable def regAbsDeriv (x : ℝ) : ℝ := x / Real.sqrt (1 + x ^ 2)

lemma one_le_sqrt_one_add_sq (x : ℝ) : 1 ≤ Real.sqrt (1 + x ^ 2) :=
  Real.one_le_sqrt.2 (by nlinarith [sq_nonneg x])

lemma regAbs_nonneg (x : ℝ) : 0 ≤ regAbs x := by
  have := one_le_sqrt_one_add_sq x
  unfold regAbs
  linarith

lemma eq_zero_of_regAbs_eq_zero {x : ℝ} (h : regAbs x = 0) : x = 0 := by
  have h1 : Real.sqrt (1 + x ^ 2) = 1 := by
    unfold regAbs at h
    linarith
  have h2 := Real.sq_sqrt (show 0 ≤ 1 + x ^ 2 by positivity)
  rw [h1] at h2
  have : x ^ 2 = 0 := by linarith
  exact pow_eq_zero_iff (two_ne_zero) |>.1 this

lemma regAbs_zero : regAbs 0 = 0 := by simp [regAbs]

lemma continuous_regAbs : Continuous regAbs := by
  unfold regAbs
  fun_prop

lemma continuous_regAbsDeriv : Continuous regAbsDeriv := by
  unfold regAbsDeriv
  refine Continuous.div continuous_id (by fun_prop) fun x => ?_
  have := one_le_sqrt_one_add_sq x
  linarith

lemma abs_regAbsDeriv_le (x : ℝ) : |regAbsDeriv x| ≤ 1 := by
  have h1 := one_le_sqrt_one_add_sq x
  have h0 : 0 < Real.sqrt (1 + x ^ 2) := by linarith
  unfold regAbsDeriv
  rw [abs_div, abs_of_pos h0, div_le_one h0]
  exact Real.abs_le_sqrt (by linarith)

/-- `f` is `1`-Lipschitz. -/
lemma abs_regAbs_sub_le (x y : ℝ) : |regAbs y - regAbs x| ≤ |y - x| := by
  set s := Real.sqrt (1 + x ^ 2) with hs
  set r := Real.sqrt (1 + y ^ 2) with hr
  have hs1 : 1 ≤ s := one_le_sqrt_one_add_sq x
  have hr1 : 1 ≤ r := one_le_sqrt_one_add_sq y
  have hs2 : s ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  have hr2 : r ^ 2 = 1 + y ^ 2 := Real.sq_sqrt (by positivity)
  have e : regAbs y - regAbs x = r - s := by
    simp only [regAbs, hs, hr]
    ring
  rw [e]
  have hxs : |x| ≤ s := Real.abs_le_sqrt (by linarith)
  have hyr : |y| ≤ r := Real.abs_le_sqrt (by linarith)
  have hprod : (r - s) * (r + s) = (y - x) * (y + x) := by nlinarith
  have hpos : 0 < r + s := by linarith
  have hle : |y + x| ≤ r + s := (abs_add_le y x).trans (add_le_add hyr hxs)
  have habs : |r - s| * (r + s) = |y - x| * |y + x| := by
    rw [← abs_of_pos hpos, ← abs_mul, hprod, abs_mul]
  have : |r - s| * (r + s) ≤ |y - x| * (r + s) := by
    rw [habs]
    exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
  exact le_of_mul_le_mul_right this hpos

/-- The second order Taylor remainder: `0 ≤ f(y) - f(x) - f'(x)(y - x) ≤ (y - x)²/2`. -/
lemma abs_regAbs_taylor_le (x y : ℝ) :
    |regAbs y - regAbs x - regAbsDeriv x * (y - x)| ≤ (y - x) ^ 2 / 2 := by
  set s := Real.sqrt (1 + x ^ 2) with hs
  set r := Real.sqrt (1 + y ^ 2) with hr
  have hs1 : 1 ≤ s := one_le_sqrt_one_add_sq x
  have hr1 : 1 ≤ r := one_le_sqrt_one_add_sq y
  have hs0 : 0 < s := by linarith
  have hs2 : s ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  have hr2 : r ^ 2 = 1 + y ^ 2 := Real.sq_sqrt (by positivity)
  have e : regAbs y - regAbs x - regAbsDeriv x * (y - x) = (r * s - 1 - x * y) / s := by
    simp only [regAbs, regAbsDeriv, ← hs, ← hr]
    field_simp
    nlinarith
  rw [e, abs_div, abs_of_pos hs0]
  have hrs : 1 + |x * y| ≤ r * s := by
    have h1 : (1 + |x * y|) ^ 2 ≤ (r * s) ^ 2 := by
      rw [mul_pow, hs2, hr2, add_sq, one_pow, mul_one, sq_abs, mul_pow]
      nlinarith [abs_mul_abs_self (x * y), sq_abs (x * y), sq_nonneg (|x| - |y|), sq_abs x, sq_abs y,
        abs_mul x y]
    exact abs_le_of_sq_le_sq' h1 (by positivity) |>.2
  have hxy : -|x * y| ≤ x * y := neg_abs_le _
  have hxy' : x * y ≤ |x * y| := le_abs_self _
  have hA0 : 0 ≤ r * s - 1 - x * y := by linarith
  have hB : 2 ≤ r * s + 1 + x * y := by linarith [abs_nonneg (x * y)]
  have hprod : (r * s - 1 - x * y) * (r * s + 1 + x * y) = (y - x) ^ 2 := by
    have : (r * s) ^ 2 = (1 + x ^ 2) * (1 + y ^ 2) := by rw [mul_pow, hs2, hr2]; ring
    nlinarith
  have hA : r * s - 1 - x * y ≤ (y - x) ^ 2 / 2 := by nlinarith
  rw [abs_of_nonneg hA0]
  refine (div_le_self hA0 hs1).trans hA

/-- The first order Taylor remainder: `|f(y) - f(x) - f'(x)(y - x)| ≤ 2|y - x|`. -/
lemma abs_regAbs_taylor_le' (x y : ℝ) :
    |regAbs y - regAbs x - regAbsDeriv x * (y - x)| ≤ 2 * |y - x| := by
  have h1 := abs_regAbs_sub_le x y
  have h2 : |regAbsDeriv x * (y - x)| ≤ |y - x| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_regAbsDeriv_le x)
  calc _ ≤ |regAbs y - regAbs x| + |regAbsDeriv x * (y - x)| := abs_sub _ _
    _ ≤ _ := by linarith

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N c : ℝ≥0 → Ω → ℝ}

/-- **A continuous process with variation dominated by an integrable `c`, null at `0`, whose increments are orthogonal to
`f'(N)`, vanishes** (the "continuous finite variation martingale" lemma of the proof of Paper Lemma 9.3). -/
theorem ae_eq_zero_of_orthogonal_increments (hNi : ∀ t, Integrable (N t) P) (hci : ∀ t, Integrable (c t) P)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t => N t ω)
    (hvar : ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, s ≤ t → |N t ω - N s ω| ≤ c t ω - c s ω) (hN0 : N 0 =ᵐ[P] 0)
    (horth : ∀ s t : ℝ≥0, s ≤ t → ∫ ω, regAbsDeriv (N s ω) * (N t ω - N s ω) ∂P = 0) (t : ℝ≥0) :
    N t =ᵐ[P] 0 := by
  set g : ℕ → ℕ → ℝ≥0 := fun k i => (i : ℝ≥0) * (t / (2 : ℝ≥0) ^ k) with hg
  have hg0 : ∀ k, g k 0 = 0 := fun k => by simp [hg]
  have hgt : ∀ k, g k (2 ^ k) = t := fun k => by
    simp only [hg]
    push_cast
    field_simp
  have hgs : ∀ k i, g k i ≤ g k (i + 1) := fun k i => by
    simp only [hg]
    gcongr
    simp
  have hfi : ∀ s, Integrable (fun ω => regAbs (N s ω)) P := fun s => by
    refine (hNi s).mono (continuous_regAbs.comp_aestronglyMeasurable (hNi s).1)
      (Eventually.of_forall fun ω => ?_)
    have := abs_regAbs_sub_le 0 (N s ω)
    rw [regAbs_zero, sub_zero, sub_zero] at this
    simpa [Real.norm_eq_abs] using this
  have hdi : ∀ s u, Integrable (fun ω => regAbsDeriv (N s ω) * (N u ω - N s ω)) P := fun s u => by
    refine ((hNi u).sub (hNi s)).bdd_mul (c := 1) (continuous_regAbsDeriv.comp_aestronglyMeasurable (hNi s).1) ?_
    exact Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]
      exact abs_regAbsDeriv_le _
  set R : ℕ → Ω → ℝ := fun k ω => ∑ i ∈ Finset.range (2 ^ k),
    (regAbs (N (g k (i + 1)) ω) - regAbs (N (g k i) ω) -
      regAbsDeriv (N (g k i) ω) * (N (g k (i + 1)) ω - N (g k i) ω)) with hR
  -- the expansion
  have hexp : ∀ k, ∫ ω, regAbs (N t ω) ∂P = ∫ ω, R k ω ∂P := by
    intro k
    have hRi : ∀ i, Integrable (fun ω => regAbs (N (g k (i + 1)) ω) - regAbs (N (g k i) ω) -
        regAbsDeriv (N (g k i) ω) * (N (g k (i + 1)) ω - N (g k i) ω)) P := fun i =>
      ((hfi _).sub (hfi _)).sub (hdi _ _)
    rw [hR]
    simp only
    rw [integral_finsetSum _ fun i _ => hRi i]
    have hterm : ∀ i, ∫ ω, (regAbs (N (g k (i + 1)) ω) - regAbs (N (g k i) ω) -
        regAbsDeriv (N (g k i) ω) * (N (g k (i + 1)) ω - N (g k i) ω)) ∂P =
        ∫ ω, regAbs (N (g k (i + 1)) ω) ∂P - ∫ ω, regAbs (N (g k i) ω) ∂P := by
      intro i
      have h1 : Integrable (fun ω => regAbs (N (g k (i + 1)) ω) - regAbs (N (g k i) ω)) P :=
        (hfi _).sub (hfi _)
      rw [integral_sub h1 (hdi _ _), horth _ _ (hgs k i), sub_zero, integral_sub (hfi _) (hfi _)]
    simp only [hterm]
    rw [Finset.sum_range_sub (fun i => ∫ ω, regAbs (N (g k i) ω) ∂P), hgt, hg0]
    have h0 : ∫ ω, regAbs (N 0 ω) ∂P = 0 := by
      have : (fun ω => regAbs (N 0 ω)) =ᵐ[P] fun _ => 0 := by
        filter_upwards [hN0] with ω hω
        rw [hω]
        simp [regAbs_zero]
      rw [integral_congr_ae this, integral_zero]
    rw [h0, sub_zero]
  -- the bound by the variation
  have hbound : ∀ k, ∀ᵐ ω ∂P, ‖R k ω‖ ≤ 2 * (c t ω - c 0 ω) := by
    intro k
    filter_upwards [hvar] with ω hω
    rw [Real.norm_eq_abs, hR]
    simp only
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ i ∈ Finset.range (2 ^ k), 2 * (c (g k (i + 1)) ω - c (g k i) ω) := by
          refine Finset.sum_le_sum fun i _ => (abs_regAbs_taylor_le' _ _).trans ?_
          exact mul_le_mul_of_nonneg_left (hω _ _ (hgs k i)) (by norm_num)
      _ = _ := by
          rw [← Finset.mul_sum, Finset.sum_range_sub (fun i => c (g k i) ω), hgt, hg0]
  -- the remainder tends to zero
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun k => R k ω) atTop (𝓝 0) := by
    filter_upwards [hvar, hcont] with ω hω hc
    have hu : UniformContinuousOn (fun s => N s ω) (Icc 0 t) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hc.continuousOn
    rw [Metric.uniformContinuousOn_iff] at hu
    have hC0 : 0 ≤ c t ω - c 0 ω := (abs_nonneg _).trans (hω 0 t zero_le)
    rw [Metric.tendsto_atTop]
    intro ε hε
    set η : ℝ := ε / (c t ω - c 0 ω + 1) with hη
    have hη0 : 0 < η := by positivity
    obtain ⟨δ, hδ, hmod⟩ := hu η hη0
    have hmesh : Tendsto (fun k : ℕ => (t : ℝ) / 2 ^ k) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (t : ℝ)
      simp only [mul_zero] at this
      refine this.congr fun k => ?_
      simp [div_eq_mul_inv]
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hmesh.eventually_lt_const hδ)
    refine ⟨K, fun k hk => ?_⟩
    rw [Real.dist_eq, sub_zero]
    have hsum : |R k ω| ≤ η / 2 * (c t ω - c 0 ω) := by
      rw [hR]
      simp only
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ i ∈ Finset.range (2 ^ k), η / 2 * (c (g k (i + 1)) ω - c (g k i) ω) := by
            refine Finset.sum_le_sum fun i hi => (abs_regAbs_taylor_le _ _).trans ?_
            have hi' : i + 1 ≤ 2 ^ k := Finset.mem_range.1 hi
            have hle : ∀ j ≤ 2 ^ k, g k j ≤ t := by
              intro j hj
              calc g k j ≤ g k (2 ^ k) := by
                    simp only [hg]
                    gcongr
                _ = t := hgt k
            have hd : dist (g k i) (g k (i + 1)) < δ := by
              have hK' := hK k hk
              have hdist : dist (g k i) (g k (i + 1)) = (t : ℝ) / 2 ^ k := by
                rw [NNReal.dist_eq]
                simp only [hg]
                push_cast
                rw [abs_sub_comm]
                have : (((i : ℝ) + 1) * ((t : ℝ) / 2 ^ k) - (i : ℝ) * ((t : ℝ) / 2 ^ k)) = (t : ℝ) / 2 ^ k := by ring
                rw [this, abs_of_nonneg (by positivity)]
              rwa [hdist]
            have hn := hmod _ ⟨zero_le, hle i (by omega)⟩ _ ⟨zero_le, hle (i + 1) hi'⟩ hd
            rw [Real.dist_eq] at hn
            have hv := hω _ _ (hgs k i)
            set y := N (g k (i + 1)) ω - N (g k i) ω with hy
            have hyη : |y| ≤ η := by
              rw [hy, abs_sub_comm]
              exact hn.le
            have hsq : y ^ 2 = |y| * |y| := by rw [← sq_abs, sq]
            rw [hsq]
            calc |y| * |y| / 2 ≤ η * (c (g k (i + 1)) ω - c (g k i) ω) / 2 := by
                  gcongr
              _ = _ := by ring
        _ = _ := by
            rw [← Finset.mul_sum, Finset.sum_range_sub (fun i => c (g k i) ω), hgt, hg0]
    calc |R k ω| ≤ η / 2 * (c t ω - c 0 ω) := hsum
      _ < ε := by
          have hpos : 0 < c t ω - c 0 ω + 1 := by linarith
          rw [hη, div_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
  have hRm : ∀ k, AEStronglyMeasurable (R k) P := by
    intro k
    rw [hR]
    exact Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
      (((hfi _).sub (hfi _)).sub (hdi _ _)).aestronglyMeasurable
  have hzero : ∫ ω, regAbs (N t ω) ∂P = 0 := by
    have htend := tendsto_integral_of_dominated_convergence (fun ω => 2 * (c t ω - c 0 ω)) hRm
      (((hci t).sub (hci 0)).const_mul 2) hbound hlim
    simp only [integral_zero] at htend
    exact tendsto_nhds_unique (tendsto_const_nhds.congr hexp) htend
  have hae := (integral_eq_zero_iff_of_nonneg (fun ω => regAbs_nonneg _) (hfi t)).1 hzero
  filter_upwards [hae] with ω hω
  exact eq_zero_of_regAbs_eq_zero hω

end ParameterizedWalk
