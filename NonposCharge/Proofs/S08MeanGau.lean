import NonposCharge.Proofs.S08Gauss

/-!
# Proposition 8.5 (`prop:conc`), part 1: the variance term

`gaussV_le`: if `M_i(x) = ∫ (∫ m(x,θ,q) τ(dθ)) e_i(q) ρ(dq)` with an orthonormal family `e_i` of `L²(ρ)` and `m ≥ 0` bounded with support of finite measure in `q`, then
`V(M) ≤ ∫ 2 ∫_0^∞ e^{-2u} ‖m(·,·,q)‖²_{1+e^{-2u}} du ρ(dq)`. (Bessel's inequality, hypercontractivity for fixed `q`, Jensen's inequality in `θ`.)
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal RealInnerProductSpace

namespace NonposCharge.Proofs.Mean

theorem eLpNorm_two_sq {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  simp only [ENNReal.toReal_ofNat, Nat.cast_ofNat, one_div, inv_mul_cancel₀ (two_ne_zero' ℝ), ENNReal.rpow_one]
  refine lintegral_congr fun x => ?_
  rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two, Real.rpow_two, sq_abs]

/-- Bessel's inequality for a bounded function with support of finite measure. -/
theorem bessel {Q : Type*} [MeasurableSpace Q] {ρ : Measure Q} {N : ℕ} {e : Fin N → Lp ℝ 2 ρ} (he : Orthonormal ℝ e) {g : Q → ℝ} (hg : MemLp g 2 ρ) :
    ∑ i, ENNReal.ofReal ((∫ q, g q * e i q ∂ρ) ^ 2) ≤ ∫⁻ q, ENNReal.ofReal (g q ^ 2) ∂ρ := by
  have h1 : ∀ i, ∫ q, g q * e i q ∂ρ = ⟪e i, hg.toLp g⟫ := fun i => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with q hq
    rw [hq]; simp
  have h2 := he.sum_inner_products_le (hg.toLp g) (s := Finset.univ)
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _, ← eLpNorm_two_sq]
  refine (ENNReal.ofReal_le_ofReal (?_ : _ ≤ ‖hg.toLp g‖ ^ 2)).trans_eq ?_
  · simpa only [h1, Real.norm_eq_abs, sq_abs] using h2
  · rw [Lp.norm_toLp, ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hg.2.ne]

variable {N : ℕ} {Θ Q : Type*} [MeasurableSpace Θ] [MeasurableSpace Q]

/-- `‖∫ m(·,θ) τ(dθ)‖_r ≤ ‖m‖_r` for `r ≥ 1`. -/
theorem eLpNorm_avg_le {X : Type*} [MeasurableSpace X] (γ : Measure X) [IsProbabilityMeasure γ] (τ : Measure Θ) [IsProbabilityMeasure τ] {f : X → Θ → ℝ}
    (hf : Measurable fun p : X × Θ => f p.1 p.2) {r : ℝ} (hr : 1 ≤ r) :
    eLpNorm (fun x => ∫ θ, f x θ ∂τ) (ENNReal.ofReal r) γ ≤ eLpNorm (fun p : X × Θ => f p.1 p.2) (ENNReal.ofReal r) (γ.prod τ) := by
  have hr0 : 0 < r := one_pos.trans_le hr
  have e1 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr0).ne'
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal e1 ENNReal.ofReal_ne_top, eLpNorm_eq_lintegral_rpow_enorm_toReal e1 ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hr0.le, lintegral_prod _ (hf.enorm.pow_const r).aemeasurable]
  refine ENNReal.rpow_le_rpow (lintegral_mono fun x => ?_) (by positivity)
  have hfx : Measurable (f x) := hf.comp measurable_prodMk_left
  have h1 := eLpNorm_le_eLpNorm_of_exponent_le (μ := τ) (f := f x) (p := 1) (q := ENNReal.ofReal r) (by simpa using ENNReal.ofReal_le_ofReal hr) hfx.aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_enorm, eLpNorm_eq_lintegral_rpow_enorm_toReal e1 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr0.le] at h1
  have h2 := ENNReal.rpow_le_rpow ((enorm_integral_le_lintegral_enorm (f x)).trans h1) hr0.le
  rwa [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hr0.ne', ENNReal.rpow_one] at h2

/-- The bound for one `u`. -/
theorem sum_ouSemi_le (τ : Measure Θ) [IsProbabilityMeasure τ] (ρ : Measure Q) [SigmaFinite ρ] {m : GSpace N → Θ → Q → ℝ}
    (hm : Measurable fun p : (GSpace N × Θ) × Q => m p.1.1 p.1.2 p.2) {B : ℝ} (h0 : ∀ x θ q, 0 ≤ m x θ q) (hB : ∀ x θ q, m x θ q ≤ B)
    {Q₀ : Set Q} (hQ₀ : MeasurableSet Q₀) (hρ : ρ Q₀ ≠ ∞) (hs : ∀ x θ, ∀ q ∉ Q₀, m x θ q = 0) {e : Fin N → Lp ℝ 2 ρ} (he : Orthonormal ℝ e)
    {u : ℝ} (hu : 0 ≤ u) :
    ∑ i, eLpNorm (ouSemi u fun x => ∫ q, (∫ θ, m x θ q ∂τ) * e i q ∂ρ) 2 (stdGaussian (GSpace N)) ^ 2 ≤
      ∫⁻ q, eLpNorm (fun p : GSpace N × Θ => m p.1 p.2 q) (ENNReal.ofReal (1 + Real.exp (-2 * u))) ((stdGaussian (GSpace N)).prod τ) ^ 2 ∂ρ := by
  set γ := stdGaussian (GSpace N) with hγ
  rcases isEmpty_or_nonempty Θ with hΘ | ⟨⟨θ₀⟩⟩
  · exact absurd (measure_univ (μ := τ)) (by simp [Measure.eq_zero_of_isEmpty τ])
  have hB0 : ∀ q : Q, 0 ≤ B := fun q => (h0 0 θ₀ q).trans (hB 0 θ₀ q)
  set mb : GSpace N → Q → ℝ := fun x q => ∫ θ, m x θ q ∂τ with hmb
  have hmbm : Measurable fun p : GSpace N × Q => mb p.1 p.2 := by
    have h : Measurable fun p : (GSpace N × Q) × Θ => m p.1.1 p.2 p.1.2 :=
      hm.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd)
    exact h.stronglyMeasurable.integral_prod_right'.measurable
  have hmb0 : ∀ x q, 0 ≤ mb x q := fun x q => integral_nonneg fun θ => h0 x θ q
  have hmbB : ∀ x q, mb x q ≤ B := fun x q => by
    refine (integral_mono_of_nonneg (ae_of_all _ fun θ => h0 x θ q) (integrable_const B) (ae_of_all _ fun θ => hB x θ q)).trans ?_
    simp
  have hmbs : ∀ x, ∀ q ∉ Q₀, mb x q = 0 := fun x q hq => by simp [hmb, hs x _ q hq]
  set a := Real.exp (-u)
  set b := √(1 - Real.exp (-2 * u))
  set G : GSpace N → Q → ℝ := fun x q => ouSemi u (fun x => mb x q) x with hG
  have hGeq : ∀ x q, G x q = ∫ y, mb (a • x + b • y) q ∂γ := fun x q => rfl
  have hj : Measurable fun p : (GSpace N × Q) × GSpace N => mb (a • p.1.1 + b • p.2) p.1.2 :=
    hmbm.comp (((measurable_fst.fst.const_smul a).add (measurable_snd.const_smul b)).prodMk measurable_fst.snd)
  have hGm : Measurable fun p : GSpace N × Q => G p.1 p.2 := hj.stronglyMeasurable.integral_prod_right'.measurable
  have hG0 : ∀ x q, 0 ≤ G x q := fun x q => integral_nonneg fun y => hmb0 _ q
  have hGB : ∀ x q, G x q ≤ B := fun x q => by
    rw [hGeq]
    refine (integral_mono_of_nonneg (ae_of_all _ fun θ => hmb0 _ q) (integrable_const B) (ae_of_all _ fun θ => hmbB _ q)).trans ?_
    simp
  have hGs : ∀ x, ∀ q ∉ Q₀, G x q = 0 := fun x q hq => by simp [hGeq, hmbs _ q hq]
  have hmem : ∀ {g : Q → ℝ}, Measurable g → (∀ q, 0 ≤ g q) → (∀ q, g q ≤ B) → (∀ q ∉ Q₀, g q = 0) → MemLp g 2 ρ := by
    intro g hg hg0 hgB hgs
    have h1 : MemLp (Q₀.indicator fun _ => B) 2 ρ := memLp_indicator_const 2 hQ₀ B (Or.inr hρ)
    refine h1.of_le hg.aestronglyMeasurable (ae_of_all _ fun q => ?_)
    by_cases hq : q ∈ Q₀
    · rw [indicator_of_mem hq, Real.norm_of_nonneg (hg0 q), Real.norm_of_nonneg (hB0 q)]; exact hgB q
    · rw [hgs q hq]; simp
  have hGL : ∀ x, MemLp (G x) 2 ρ := fun x => hmem (hGm.comp measurable_prodMk_left) (hG0 x) (hGB x) (hGs x)
  -- Fubini
  have hfub : ∀ i x, ouSemi u (fun x => ∫ q, mb x q * e i q ∂ρ) x = ∫ q, G x q * e i q ∂ρ := by
    intro i x
    have h1 : Integrable (fun p : GSpace N × Q => mb (a • x + b • p.1) p.2 * e i p.2) (γ.prod ρ) := by
      have hB1 : MemLp (Q₀.indicator fun _ => B) 2 ρ := memLp_indicator_const 2 hQ₀ B (Or.inr hρ)
      have h2 : Integrable (fun q => (Q₀.indicator (fun _ => B) q) * e i q) ρ := hB1.integrable_mul (Lp.memLp (e i))
      have h3 : Integrable (fun p : GSpace N × Q => (1 : ℝ) * ((Q₀.indicator (fun _ => B) p.2) * e i p.2)) (γ.prod ρ) := (integrable_const (1 : ℝ)).mul_prod h2
      refine h3.mono (((hmbm.comp (((measurable_const).add (measurable_fst.const_smul b)).prodMk measurable_snd)).aestronglyMeasurable).mul
        (Lp.aestronglyMeasurable (e i)).comp_snd) (ae_of_all _ fun p => ?_)
      rw [one_mul, norm_mul, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      by_cases hq : p.2 ∈ Q₀
      · rw [indicator_of_mem hq, Real.norm_of_nonneg (hmb0 _ _), Real.norm_of_nonneg (hB0 p.2)]; exact hmbB _ _
      · rw [hmbs _ _ hq]; simp
    have h2 : ouSemi u (fun x => ∫ q, mb x q * e i q ∂ρ) x = ∫ y, ∫ q, mb (a • x + b • y) q * e i q ∂ρ ∂γ := rfl
    rw [h2, integral_integral_swap h1]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    change ∫ y, mb (a • x + b • y) q * e i q ∂γ = G x q * e i q
    rw [integral_mul_const, hGeq]
  have hmeas : ∀ i, Measurable fun x => ENNReal.ofReal ((∫ q, G x q * e i q ∂ρ) ^ 2) := by
    intro i
    have h1 : StronglyMeasurable fun x => ∫ q, G x q * e i q ∂ρ := by
      have h2 : Measurable fun p : GSpace N × Q => G p.1 p.2 * e i p.2 := hGm.mul ((Lp.stronglyMeasurable (e i)).measurable.comp measurable_snd)
      exact h2.stronglyMeasurable.integral_prod_right'
    exact (h1.measurable.pow_const 2).ennreal_ofReal
  calc ∑ i, eLpNorm (ouSemi u fun x => ∫ q, mb x q * e i q ∂ρ) 2 γ ^ 2
      = ∑ i, ∫⁻ x, ENNReal.ofReal ((∫ q, G x q * e i q ∂ρ) ^ 2) ∂γ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [eLpNorm_two_sq]; simp only [hfub]
    _ = ∫⁻ x, ∑ i, ENNReal.ofReal ((∫ q, G x q * e i q ∂ρ) ^ 2) ∂γ := (lintegral_finsetSum _ fun i _ => hmeas i).symm
    _ ≤ ∫⁻ x, ∫⁻ q, ENNReal.ofReal (G x q ^ 2) ∂ρ ∂γ := lintegral_mono fun x => bessel he (hGL x)
    _ = ∫⁻ q, ∫⁻ x, ENNReal.ofReal (G x q ^ 2) ∂γ ∂ρ := lintegral_lintegral_swap (hGm.pow_const 2).ennreal_ofReal.aemeasurable
    _ ≤ _ := lintegral_mono fun q => by
        rw [← eLpNorm_two_sq]
        refine pow_le_pow_left' ((gaussian_hypercontractivity N hu (hmbm.comp measurable_prodMk_right) (fun x => hmb0 x q) ⟨B, fun x => hmbB x q⟩).trans ?_) 2
        exact eLpNorm_avg_le γ τ (hm.comp (measurable_id.prodMk measurable_const)) (by linarith [Real.exp_pos (-2 * u)])

/-- The function of `q` which is integrated in the bound for `V`. -/
def hypInt {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) : ℝ≥0∞ :=
  2 * ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-2 * u)) * eLpNorm f (ENNReal.ofReal (1 + Real.exp (-2 * u))) μ ^ 2

theorem gaussV_le (τ : Measure Θ) [IsProbabilityMeasure τ] (ρ : Measure Q) [SigmaFinite ρ] {m : GSpace N → Θ → Q → ℝ}
    (hm : Measurable fun p : (GSpace N × Θ) × Q => m p.1.1 p.1.2 p.2) {B : ℝ} (h0 : ∀ x θ q, 0 ≤ m x θ q) (hB : ∀ x θ q, m x θ q ≤ B)
    {Q₀ : Set Q} (hQ₀ : MeasurableSet Q₀) (hρ : ρ Q₀ ≠ ∞) (hs : ∀ x θ, ∀ q ∉ Q₀, m x θ q = 0) {e : Fin N → Lp ℝ 2 ρ} (he : Orthonormal ℝ e) :
    gaussV (fun x => WithLp.toLp 2 fun i => ∫ q, (∫ θ, m x θ q ∂τ) * e i q ∂ρ) ≤
      ∫⁻ q, hypInt ((stdGaussian (GSpace N)).prod τ) (fun p : GSpace N × Θ => m p.1 p.2 q) ∂ρ := by
  set μ := (stdGaussian (GSpace N)).prod τ
  have hN : ∀ u q, eLpNorm (fun p : GSpace N × Θ => m p.1 p.2 q) (ENNReal.ofReal (1 + Real.exp (-2 * u))) μ =
      (∫⁻ p, ‖m p.1 p.2 q‖ₑ ^ (1 + Real.exp (-2 * u)) ∂μ) ^ (1 / (1 + Real.exp (-2 * u))) := fun u q => by
    have h : 0 < 1 + Real.exp (-2 * u) := by positivity
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 h).ne' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal h.le]
  have hr : Measurable fun u : ℝ => 1 + Real.exp (-2 * u) := by fun_prop
  have hmeas : Measurable fun p : ℝ × Q => ENNReal.ofReal (Real.exp (-2 * p.1)) *
      eLpNorm (fun x : GSpace N × Θ => m x.1 x.2 p.2) (ENNReal.ofReal (1 + Real.exp (-2 * p.1))) μ ^ 2 := by
    simp only [hN]
    refine Measurable.mul (by fun_prop) (Measurable.pow_const ?_ 2)
    refine Measurable.pow ?_ (measurable_const.div (hr.comp measurable_fst))
    have h1 : Measurable fun x : (ℝ × Q) × (GSpace N × Θ) => ‖m x.2.1 x.2.2 x.1.2‖ₑ ^ (1 + Real.exp (-2 * x.1.1)) :=
      ((hm.comp (measurable_snd.prodMk measurable_fst.snd)).enorm).pow (hr.comp measurable_fst.fst)
    exact h1.lintegral_prod_right'
  unfold gaussV hypInt
  rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  refine mul_le_mul_right ?_ _
  have hswap := lintegral_lintegral_swap (μ := ρ) (ν := volume.restrict (Ioi (0 : ℝ))) (f := fun q u => ENNReal.ofReal (Real.exp (-2 * u)) *
      eLpNorm (fun x : GSpace N × Θ => m x.1 x.2 q) (ENNReal.ofReal (1 + Real.exp (-2 * u))) μ ^ 2) (hmeas.comp measurable_swap).aemeasurable
  rw [hswap]
  refine setLIntegral_mono' measurableSet_Ioi fun u hu => ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right (sum_ouSemi_le τ ρ hm h0 hB hQ₀ hρ hs he (le_of_lt hu)) _

end NonposCharge.Proofs.Mean
