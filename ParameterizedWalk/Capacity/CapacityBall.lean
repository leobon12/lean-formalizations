import ParameterizedWalk.Capacity.BallEnergy
import ParameterizedWalk.Capacity.Basic

/-!
# Capacity bounds from `C¹` functions vanishing at the boundary of a ball (packet PW2-C1, module C9)

The capacity is defined with test functions in `C_c^∞(D)`. To bound it from above we use functions that are only
`C¹` in a ball `B = B_R(q) ⊆ D` and vanish linearly at `∂B` (Green potentials, differences of Feynman–Kac functions):

* `exists_test_function_near`: every `f ∈ C¹_c(D)` is approximated, uniformly and in `E₁`, by test functions
  (mollification `capMoll`);
* **`compactCapacity_le_of_ball`**: if `g ∈ C¹(B)`, `∇g` bounded, `|g(x)| ≤ K (R - |x - q|)` and `g > 1` on the compact
  `K ⊆ B`, then `Cap_D(K) ≤ 2 ∫_B |∇g|² + ∫_B g²`. Proof: the cutoffs `χ_n g` (`shellCutoff`) are in `C¹_c(B)`, equal
  `g` on `K` for large `n`, and their boundary term `∫ g² |∇χ_n|²` tends to `0`; then mollify.
-/

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology InnerProductSpace

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-- The energy integrand of a `C¹_c` function is integrable. -/
theorem integrable_energy_of_contDiff {f : Euc d → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) :
    Integrable fun x => ‖gradient f x‖ ^ 2 + f x ^ 2 := by
  have hcg : Continuous (gradient f) :=
    (InnerProductSpace.toDual ℝ (Euc d)).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)
  refine Continuous.integrable_of_hasCompactSupport ((hcg.norm.pow 2).add (hf.continuous.pow 2)) ?_
  refine hfc.mono' fun x hx => ?_
  by_contra hmem
  apply hx
  simp [gradient_eq_zero_of_notMem_tsupport hmem, image_eq_zero_of_notMem_tsupport hmem]

theorem energyOne_eq_ofReal_of_contDiff {f : Euc d → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) :
    energyOne f = ENNReal.ofReal (∫ x, ‖gradient f x‖ ^ 2 + f x ^ 2) := by
  unfold energyOne
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_energy_of_contDiff hf hfc)
    (Eventually.of_forall fun x => by positivity)]

/-- **Mollification of `C¹_c` functions**: test functions approximating `f` uniformly and in energy. -/
theorem exists_test_function_near {D : Set (Euc d)} (hD : IsOpen D) {f : Euc d → ℝ} (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f) (hfD : tsupport f ⊆ D) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : Euc d → ℝ, IsCapTestFunction D φ ∧ (∀ x, |φ x - f x| ≤ ε) ∧
      ∫ x, ‖gradient φ x‖ ^ 2 + φ x ^ 2 ≤ (∫ x, ‖gradient f x‖ ^ 2 + f x ^ 2) + ε := by
  obtain ⟨r, hr, hrD⟩ := hfc.isCompact.exists_cthickening_subset_open hD hfD
  set K := cthickening r (tsupport f)
  have hK : IsCompact K := hfc.isCompact.cthickening
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
  have hsupp : ∀ n ≥ N, tsupport (capMoll n f) ⊆ K := by
    intro n hn
    refine (tsupport_capMoll_subset n f).trans (cthickening_mono ?_ _)
    refine le_trans ?_ hN.le
    gcongr
  -- uniform convergence of the function and of its partial derivatives
  have hu : TendstoUniformly (fun n => capMoll n f) f atTop := tendstoUniformly_capMoll hf.continuous hfc
  set b := EuclideanSpace.basisFun (Fin d) ℝ
  have hpart : ∀ i : Fin d, TendstoUniformly (fun n => capMoll n (fun y => fderiv ℝ f y (b i)))
      (fun y => fderiv ℝ f y (b i)) atTop := fun i =>
    tendstoUniformly_capMoll ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      ((hfc.fderiv ℝ).comp_left (g := fun L : Euc d →L[ℝ] ℝ => L (b i)) (by simp))
  -- the energy integrand converges uniformly
  have hnormsq : ∀ (g : Euc d → ℝ) (x : Euc d), ‖gradient g x‖ ^ 2 = ∑ i : Fin d, (fderiv ℝ g x (b i)) ^ 2 := by
    intro g x
    rw [← real_inner_self_eq_norm_sq, inner_gradient_eq_sum]
    simp only [sq]
    rfl
  -- eventual uniform bounds
  obtain ⟨Mf, hMf⟩ := hf.continuous.bounded_above_of_compact_support hfc
  have hbd_i : ∀ i : Fin d, ∃ M : ℝ, ∀ y, ‖fderiv ℝ f y (b i)‖ ≤ M := fun i =>
    ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).bounded_above_of_compact_support
      ((hfc.fderiv ℝ).comp_left (g := fun L : Euc d →L[ℝ] ℝ => L (b i)) (by simp))
  choose Mi hMi using hbd_i
  set C : ℝ := ∑ i : Fin d, (Mi i + 1) ^ 2 + (Mf + 1) ^ 2
  have hev1 : ∀ᶠ n in atTop, ∀ x, |capMoll n f x - f x| ≤ 1 := by
    filter_upwards [Metric.tendstoUniformly_iff.1 hu 1 one_pos] with n hn x
    have := hn x; rw [Real.dist_eq, abs_sub_comm] at this; exact this.le
  have hev2 : ∀ᶠ n in atTop, ∀ i : Fin d, ∀ x,
      |capMoll n (fun y => fderiv ℝ f y (b i)) x - fderiv ℝ f x (b i)| ≤ 1 :=
    Filter.eventually_all.2 fun i => by
      filter_upwards [Metric.tendstoUniformly_iff.1 (hpart i) 1 one_pos] with n hn x
      have := hn x; rw [Real.dist_eq, abs_sub_comm] at this; exact this.le
  -- convergence of the energies
  have henergy : Tendsto (fun n => ∫ x, ‖gradient (capMoll n f) x‖ ^ 2 + capMoll n f x ^ 2) atTop
      (𝓝 (∫ x, ‖gradient f x‖ ^ 2 + f x ^ 2)) := by
    refine tendsto_integral_filter_of_dominated_convergence (K.indicator fun _ => C) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun n =>
        (integrable_energy_of_contDiff ((contDiff_capMoll n hf.continuous).of_le (by simp))
          (hasCompactSupport_capMoll n hfc)).aestronglyMeasurable
    · filter_upwards [hev1, hev2, eventually_ge_atTop N] with n h1 h2 hn
      refine Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg (by positivity), hnormsq]
        simp only [fderiv_capMoll_apply n hf hfc]
        refine add_le_add (Finset.sum_le_sum fun i _ => ?_) ?_
        · have h := h2 i x
          have hM := hMi i x
          rw [Real.norm_eq_abs] at hM
          rw [← sq_abs]
          refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
          calc |capMoll n (fun y => fderiv ℝ f y (b i)) x|
              ≤ |capMoll n (fun y => fderiv ℝ f y (b i)) x - fderiv ℝ f x (b i)| + |fderiv ℝ f x (b i)| := by
                have := abs_add_le (capMoll n (fun y => fderiv ℝ f y (b i)) x - fderiv ℝ f x (b i))
                  (fderiv ℝ f x (b i))
                rwa [sub_add_cancel] at this
            _ ≤ Mi i + 1 := by linarith
        · have h := h1 x
          have hM := hMf x
          rw [Real.norm_eq_abs] at hM
          rw [← sq_abs]
          refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
          calc |capMoll n f x| ≤ |capMoll n f x - f x| + |f x| := by
                have := abs_add_le (capMoll n f x - f x) (f x)
                rwa [sub_add_cancel] at this
            _ ≤ Mf + 1 := by linarith
      · have hxs : x ∉ tsupport (capMoll n f) := fun h => hx (hsupp n hn h)
        rw [indicator_of_notMem hx, gradient_eq_zero_of_notMem_tsupport hxs,
          image_eq_zero_of_notMem_tsupport hxs]
        simp
    · exact (integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK.measurableSet
    · refine Eventually.of_forall fun x => ?_
      have hg : Tendsto (fun n => ‖gradient (capMoll n f) x‖ ^ 2) atTop (𝓝 (‖gradient f x‖ ^ 2)) := by
        simp only [hnormsq, fderiv_capMoll_apply _ hf hfc]
        exact tendsto_finsetSum _ fun i _ => ((hpart i).tendsto_at x).pow 2
      exact hg.add ((hu.tendsto_at x).pow 2)
  -- choose `n` large
  have hev3 : ∀ᶠ n in atTop, ∫ x, ‖gradient (capMoll n f) x‖ ^ 2 + capMoll n f x ^ 2 ≤
      (∫ x, ‖gradient f x‖ ^ 2 + f x ^ 2) + ε :=
    (henergy.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))).mono fun n hn => hn.le
  have hev4 : ∀ᶠ n in atTop, ∀ x, |capMoll n f x - f x| ≤ ε := by
    filter_upwards [Metric.tendstoUniformly_iff.1 hu ε hε] with n hn x
    have := hn x; rw [Real.dist_eq, abs_sub_comm] at this; exact this.le
  obtain ⟨n, hn3, hn4, hnN⟩ := (hev3.and (hev4.and (eventually_ge_atTop N))).exists
  exact ⟨capMoll n f, ⟨contDiff_capMoll n hf.continuous, hasCompactSupport_capMoll n hfc,
    (hsupp n hnN).trans hrD⟩, hn4, hn3⟩

/-- **Capacity from a `C¹` function on a ball**: if `g ∈ C¹(B)`, `B = B_R(q) ⊆ D`, has bounded gradient, vanishes linearly
at `∂B` and exceeds `1` on the compact `K ⊆ B`, then `Cap_D(K) ≤ 2 ∫_B |∇g|² + ∫_B g²`. -/
theorem compactCapacity_le_of_ball {D : Set (Euc d)} (hD : IsOpen D) {q : Euc d} {R : ℝ} (hR : 0 < R)
    (hBD : ball q R ⊆ D) {g : Euc d → ℝ} (hg1 : ContDiffOn ℝ 1 g (ball q R)) {Mg Kg : ℝ} (hKg0 : 0 ≤ Kg)
    (hMg : ∀ x ∈ ball q R, ‖gradient g x‖ ≤ Mg) (hKg : ∀ x ∈ ball q R, |g x| ≤ Kg * (R - ‖x - q‖))
    {K : Set (Euc d)} (hK : IsCompact K) (hKB : K ⊆ ball q R) (hgK : ∀ x ∈ K, 1 < g x) :
    compactCapacity D K ≤
      ENNReal.ofReal (2 * (∫ x in ball q R, ‖gradient g x‖ ^ 2) + ∫ x in ball q R, g x ^ 2) := by
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · rw [hKe, compactCapacity_empty]; exact zero_le
  obtain ⟨L, hL0, hL⟩ := exists_abs_deriv_shellProfile_le
  have : IsFiniteMeasure (volume.restrict (ball q R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hcg : ContinuousOn g (ball q R) := hg1.continuousOn
  have hcgg : ContinuousOn (gradient g) (ball q R) :=
    (InnerProductSpace.toDual ℝ (Euc d)).symm.continuous.comp_continuousOn
      (hg1.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)
  have hgradχ : ∀ n : ℕ, Continuous (gradient (shellCutoff q R n)) := fun n =>
    (InnerProductSpace.toDual ℝ (Euc d)).symm.continuous.comp
      ((contDiff_shellCutoff (q := q) (R := R) (n := n) (k := 1)).continuous_fderiv (by simp))
  have hMg0 : 0 ≤ Mg := (norm_nonneg _).trans (hMg _ (hKB hKne.some_mem))
  have hgR : ∀ x ∈ ball q R, |g x| ≤ Kg * R := fun x hx =>
    (hKg x hx).trans (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (x - q)]) hKg0)
  have hintB : ∀ {F : Euc d → ℝ} {M : ℝ}, ContinuousOn F (ball q R) → (∀ x ∈ ball q R, |F x| ≤ M) →
      IntegrableOn F (ball q R) := by
    intro F M hF hM
    refine Integrable.of_bound (C := M) (hF.aestronglyMeasurable isOpen_ball.measurableSet) ?_
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
    rw [Real.norm_eq_abs]; exact hM x hx
  -- the boundary term `e_n = ∫_B g² |∇χ_n|²` tends to `0`
  set e : ℕ → ℝ := fun n => ∫ x in ball q R, g x ^ 2 * ‖gradient (shellCutoff q R n) x‖ ^ 2
  have he : Tendsto e atTop (𝓝 0) := by
    have := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (ball q R)) (l := atTop)
      (F := fun n : ℕ => fun x => g x ^ 2 * ‖gradient (shellCutoff q R n) x‖ ^ 2) (f := fun _ => 0)
      (fun _ => (2 * Kg * (2 * L)) ^ 2)
      (Eventually.of_forall fun n => ((hcg.pow 2).mul ((hgradχ n).norm.pow 2).continuousOn).aestronglyMeasurable
        isOpen_ball.measurableSet) ?_ (integrable_const _) ?_
    · simpa using this
    · filter_upwards [eventually_ge_atTop 1] with n hn
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
      have hxq : ‖x - q‖ < R := by rwa [mem_ball, dist_eq_norm] at hx
      have hsq : g x ^ 2 * ‖gradient (shellCutoff q R n) x‖ ^ 2 =
          (|g x| * ‖gradient (shellCutoff q R n) x‖) ^ 2 := by rw [mul_pow, sq_abs]
      rw [Real.norm_eq_abs, hsq, abs_of_nonneg (sq_nonneg _)]
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      by_cases hgt : 2 < (n : ℝ) * (R ^ 2 - ‖x - q‖ ^ 2)
      · rw [gradient_shellCutoff_eq_zero hgt, norm_zero, mul_zero]; positivity
      · push Not at hgt
        have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
        have hshell : R - ‖x - q‖ ≤ 2 / (n * R) := by
          have h2 : (n : ℝ) * ((R - ‖x - q‖) * R) ≤ 2 := by
            have : (R - ‖x - q‖) * R ≤ (R - ‖x - q‖) * (R + ‖x - q‖) :=
              mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (x - q)]) (by linarith)
            nlinarith
          rw [le_div_iff₀ (by positivity)]
          linarith
        have hgx : |g x| ≤ Kg * (2 / (n * R)) := (hKg x hx).trans (mul_le_mul_of_nonneg_left hshell hKg0)
        have hgχ : ‖gradient (shellCutoff q R n) x‖ ≤ 2 * n * R * L :=
          (norm_gradient_shellCutoff_le hL x).trans (mul_le_mul_of_nonneg_right (by
            have : (0 : ℝ) ≤ 2 * n := by positivity
            nlinarith) hL0)
        calc |g x| * ‖gradient (shellCutoff q R n) x‖ ≤ (Kg * (2 / (n * R))) * (2 * n * R * L) :=
              mul_le_mul hgx hgχ (norm_nonneg _) (by positivity)
          _ = 2 * Kg * (2 * L) := by field_simp
    · filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
      have hxq : ‖x - q‖ < R := by rwa [mem_ball, dist_eq_norm] at hx
      have hpos : 0 < R ^ 2 - ‖x - q‖ ^ 2 := by nlinarith [norm_nonneg (x - q)]
      obtain ⟨M, hM⟩ := exists_nat_gt (2 / (R ^ 2 - ‖x - q‖ ^ 2))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (M + 1)] with n hn
      have : 2 < (n : ℝ) * (R ^ 2 - ‖x - q‖ ^ 2) := by
        have h2 : 2 / (R ^ 2 - ‖x - q‖ ^ 2) < n := by
          refine lt_of_lt_of_le hM ?_
          have : (M : ℝ) + 1 ≤ n := by exact_mod_cast hn
          linarith
        rw [div_lt_iff₀ hpos] at h2
        linarith
      rw [gradient_shellCutoff_eq_zero this, norm_zero]; ring
  -- energies of the cut-off functions
  set a := ∫ x in ball q R, ‖gradient g x‖ ^ 2
  set b := ∫ x in ball q R, g x ^ 2
  have hfn : ∀ n : ℕ, ContDiff ℝ 1 (fun x => shellCutoff q R n x * g x) := fun n =>
    contDiff_mul_of_tsupport_subset isOpen_ball contDiff_shellCutoff (tsupport_shellCutoff_subset_ball hR) hg1
  have hfnc : ∀ n : ℕ, HasCompactSupport (fun x => shellCutoff q R n x * g x) := fun n =>
    hasCompactSupport_shellCutoff.mul_right
  have hfnB : ∀ n : ℕ, tsupport (fun x => shellCutoff q R n x * g x) ⊆ ball q R := fun n =>
    tsupport_mul_subset_left.trans (tsupport_shellCutoff_subset_ball hR)
  have hia : IntegrableOn (fun x => ‖gradient g x‖ ^ 2) (ball q R) :=
    hintB (hcgg.norm.pow 2) (fun x hx => by
      rw [abs_of_nonneg (by positivity)]; exact pow_le_pow_left₀ (norm_nonneg _) (hMg x hx) 2)
  have hib : IntegrableOn (fun x => g x ^ 2) (ball q R) :=
    hintB (hcg.pow 2) (fun x hx => by
      rw [abs_of_nonneg (by positivity), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hgR x hx) 2)
  have hie : ∀ n : ℕ, IntegrableOn (fun x => g x ^ 2 * ‖gradient (shellCutoff q R n) x‖ ^ 2) (ball q R) := by
    intro n
    have hcs : HasCompactSupport fun x => ‖gradient (shellCutoff q R n) x‖ := by
      refine (hasCompactSupport_shellCutoff (q := q) (R := R) (n := n)).mono' ?_
      intro x hx
      by_contra hmem
      exact hx (by simp [gradient_eq_zero_of_notMem_tsupport hmem])
    obtain ⟨Mχ, hMχ⟩ := ((hgradχ n).norm).bounded_above_of_compact_support hcs
    refine hintB ((hcg.pow 2).mul ((hgradχ n).norm.pow 2).continuousOn) (M := (Kg * R) ^ 2 * Mχ ^ 2) fun x hx => ?_
    rw [abs_of_nonneg (by positivity)]
    refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
    · rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hgR x hx) 2
    · have := hMχ x
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
      exact pow_le_pow_left₀ (norm_nonneg _) this 2
  have hEn : ∀ n : ℕ, ∫ x, ‖gradient (fun y => shellCutoff q R n y * g y) x‖ ^ 2 +
      (shellCutoff q R n x * g x) ^ 2 ≤ 2 * a + b + 2 * e n := by
    intro n
    have hoff : ∀ x ∉ ball q R, ‖gradient (fun y => shellCutoff q R n y * g y) x‖ ^ 2 +
        (shellCutoff q R n x * g x) ^ 2 = 0 := by
      intro x hx
      have hxs : x ∉ tsupport (fun y => shellCutoff q R n y * g y) := fun h => hx (hfnB n h)
      rw [gradient_eq_zero_of_notMem_tsupport hxs, image_eq_zero_of_notMem_tsupport hxs]
      simp
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hoff]
    calc ∫ x in ball q R, ‖gradient (fun y => shellCutoff q R n y * g y) x‖ ^ 2 + (shellCutoff q R n x * g x) ^ 2
        ≤ ∫ x in ball q R, (2 * ‖gradient g x‖ ^ 2 + g x ^ 2 +
            2 * (g x ^ 2 * ‖gradient (shellCutoff q R n) x‖ ^ 2)) := by
          refine setIntegral_mono_on ?_ (((hia.const_mul 2).add hib).add ((hie n).const_mul 2))
            isOpen_ball.measurableSet fun x hx => ?_
          · exact (integrable_energy_of_contDiff (hfn n) (hfnc n)).integrableOn
          · rw [gradient_mul_of_mem isOpen_ball contDiff_shellCutoff hg1 hx]
            have h0 := shellCutoff_nonneg (q := q) (R := R) (n := n) x
            have h1 := shellCutoff_le_one (q := q) (R := R) (n := n) x
            have hn1 : ‖shellCutoff q R n x • gradient g x + g x • gradient (shellCutoff q R n) x‖ ≤
                ‖gradient g x‖ + |g x| * ‖gradient (shellCutoff q R n) x‖ := by
              refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
              · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
                exact mul_le_of_le_one_left (norm_nonneg _) h1
              · rw [norm_smul, Real.norm_eq_abs]
            have hsq : ‖shellCutoff q R n x • gradient g x + g x • gradient (shellCutoff q R n) x‖ ^ 2 ≤
                2 * ‖gradient g x‖ ^ 2 + 2 * (g x ^ 2 * ‖gradient (shellCutoff q R n) x‖ ^ 2) := by
              refine (pow_le_pow_left₀ (norm_nonneg _) hn1 2).trans ?_
              have := sq_abs (g x)
              nlinarith [sq_nonneg (‖gradient g x‖ - |g x| * ‖gradient (shellCutoff q R n) x‖),
                abs_nonneg (g x), norm_nonneg (gradient (shellCutoff q R n) x)]
            have hval : (shellCutoff q R n x * g x) ^ 2 ≤ g x ^ 2 := by
              rw [mul_pow]
              exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
            linarith
      _ = 2 * a + b + 2 * e n := by
          have hA2 : IntegrableOn (fun x => 2 * ‖gradient g x‖ ^ 2 + g x ^ 2) (ball q R) :=
            (hia.const_mul 2).add hib
          have hA1 : IntegrableOn (fun x => 2 * ‖gradient g x‖ ^ 2) (ball q R) := hia.const_mul 2
          have hE2 : IntegrableOn (fun x => 2 * (g x ^ 2 * ‖gradient (shellCutoff q R n) x‖ ^ 2)) (ball q R) :=
            (hie n).const_mul 2
          rw [integral_add hA2 hE2, integral_add hA1 hib, integral_const_mul, integral_const_mul]
  -- the cutoff equals `1` on `K` eventually
  obtain ⟨ρ, hρR, hKρ⟩ := exists_lt_subset_ball hK.isClosed hKB
  have hρ0 : 0 < ρ := by
    obtain ⟨x, hx⟩ := hKne
    have := mem_ball.1 (hKρ hx)
    exact lt_of_le_of_lt dist_nonneg this
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 / (R ^ 2 - ρ ^ 2))
  have hRρ : 0 < R ^ 2 - ρ ^ 2 := by nlinarith
  have hone : ∀ n ≥ N₁, ∀ x ∈ K, shellCutoff q R n x = 1 := by
    intro n hn x hx
    have hxq : ‖x - q‖ < ρ := by have := mem_ball.1 (hKρ hx); rwa [dist_eq_norm] at this
    refine shellCutoff_eq_one ?_
    have h1 : R ^ 2 - ρ ^ 2 ≤ R ^ 2 - ‖x - q‖ ^ 2 := by nlinarith [norm_nonneg (x - q)]
    have h2 : 2 / (R ^ 2 - ρ ^ 2) < n := lt_of_lt_of_le hN₁ (by exact_mod_cast hn)
    rw [div_lt_iff₀ hRρ] at h2
    nlinarith
  -- the margin `γ`
  obtain ⟨x₀, hx₀K, hx₀⟩ := hK.exists_isMinOn hKne (hcg.mono hKB)
  set γ := g x₀ - 1
  have hγ : 0 < γ := by have := hgK x₀ hx₀K; simp only [γ]; linarith
  have hgγ : ∀ x ∈ K, 1 + γ ≤ g x := fun x hx => by
    have h : g x₀ ≤ g x := hx₀ hx
    show 1 + (g x₀ - 1) ≤ g x
    linarith
  -- the bound for each large `n`
  have hbound : ∀ n ≥ N₁, compactCapacity D K ≤ ENNReal.ofReal (2 * a + b + 2 * e n + 1 / ((n : ℝ) + 1)) := by
    intro n hn
    obtain ⟨φ, hφ, hφf, hφE⟩ := exists_test_function_near hD (hfn n) (hfnc n) ((hfnB n).trans hBD)
      (ε := min (γ / 2) (1 / ((n : ℝ) + 1))) (lt_min (by positivity) (by positivity))
    have hφK : ∀ x ∈ K, 1 ≤ φ x := by
      intro x hx
      have h1 := hφf x
      have h2 : shellCutoff q R n x * g x = g x := by rw [hone n hn x hx, one_mul]
      rw [h2] at h1
      have h3 := (abs_le.1 h1).1
      have h4 := min_le_left (γ / 2) (1 / ((n : ℝ) + 1))
      have h5 := hgγ x hx
      linarith
    refine (compactCapacity_le hφ hφK).trans ?_
    rw [energyOne_eq_ofReal_of_contDiff (hφ.1.of_le (by simp)) hφ.2.1]
    refine ENNReal.ofReal_le_ofReal (hφE.trans ?_)
    have := hEn n
    have := min_le_right (γ / 2) (1 / ((n : ℝ) + 1))
    linarith
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (2 * a + b + 2 * e n + 1 / ((n : ℝ) + 1))) atTop
      (𝓝 (ENNReal.ofReal (2 * a + b))) := by
    have h := ((tendsto_const_nhds (x := 2 * a + b)).add (he.const_mul 2)).add
      tendsto_one_div_add_atTop_nhds_zero_nat
    simp only [mul_zero, add_zero] at h
    exact ENNReal.tendsto_ofReal h
  exact ge_of_tendsto hlim (eventually_atTop.2 ⟨N₁, hbound⟩)

end ParameterizedWalk
