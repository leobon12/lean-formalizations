import LBMHigherDim.GMC.Moments.Multifractal

/-!
# From the approximations to the GMC measure (blueprint L1, proofs of Thm L1.17, Prop L1.18; Lemma A.2)

`IsGMCLimitOf P X β μ`: for every `ψ ∈ C_c(ℝ^d)`, `∫ ψ ε^{β/2} e^{X_ε} dx → ∫ ψ dμ` in `P`-probability as `ε ↓ 0`.
With `X_ε = α h_ε` and `β = α²` this is literally the prototype's `IsGMCOf P α h univ μ` (Definition L0.5).

* `bumpBall z r n`: continuous bumps `0 ≤ ψ_n ≤ 1_{B(z,r)}`, `ψ_n ↑ 1_{B(z,r)}`;
* `IsGMCLimitOf.aemeasurable_ball`: `ω ↦ μ ω (B(z,r))` is a.e.-measurable;
* `IsGMCLimitOf.lintegral_ball_rpow_le`: `E μ(B(z,r))^q ≤ e^{qc/2} sup_ε E M_ε(B(z,r))^q` (Fatou along an a.s.
  subsequence, then monotone convergence in the bump);
* `IsGMCLimitOf.exists_lintegral_ball_rpow_le`: **Prop L1.18 (upper bound) for the GMC**.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace LBMHigherDim

open IsCGField

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {d : ℕ}

/-- `μ` is the GMC limit of the family `X` with parameter `β` (Definition L0.5 with `X_ε = α h_ε`, `β = α²`). -/
def IsGMCLimitOf (P : Measure Ω) (X : ℝ → Ω → EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (μ : Ω → Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ ψ : EuclideanSpace ℝ (Fin d) → ℝ, Continuous ψ → HasCompactSupport ψ →
    TendstoInMeasure P (fun (ε : ℝ) ω => ∫ x, ψ x * (ε ^ (β / 2) * Real.exp (X ε ω x))) (𝓝[>] 0)
      (fun ω => ∫ x, ψ x ∂(μ ω))

/-- The bump `ψ_n(x) = min(1, (n+1) · (r − |x − z|)₊)`. -/
noncomputable def bumpBall (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  min 1 ((n + 1) * max 0 (r - dist x z))

theorem continuous_bumpBall (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (n : ℕ) : Continuous (bumpBall z r n) := by
  unfold bumpBall; fun_prop

theorem bumpBall_nonneg (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ bumpBall z r n x :=
  le_min zero_le_one (mul_nonneg (by positivity) (le_max_left _ _))

theorem bumpBall_le_indicator (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    bumpBall z r n x ≤ (ball z r).indicator 1 x := by
  by_cases hx : x ∈ ball z r
  · rw [indicator_of_mem hx]; exact min_le_left _ _
  · rw [indicator_of_notMem hx, bumpBall]
    have : max 0 (r - dist x z) = 0 := max_eq_left (by rw [mem_ball] at hx; linarith)
    rw [this, mul_zero, min_eq_right zero_le_one]

theorem hasCompactSupport_bumpBall (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (n : ℕ) :
    HasCompactSupport (bumpBall z r n) := by
  refine HasCompactSupport.intro (isCompact_closedBall z r) fun x hx => ?_
  have : x ∉ ball z r := fun h => hx (ball_subset_closedBall h)
  exact le_antisymm (by simpa [this] using bumpBall_le_indicator z r n x) (bumpBall_nonneg z r n x)

theorem monotone_bumpBall (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Monotone fun n => bumpBall z r n x := fun m n hmn =>
  min_le_min le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hmn 1) (le_max_left _ _))

theorem tendsto_bumpBall (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun n => bumpBall z r n x) atTop (𝓝 ((ball z r).indicator 1 x)) := by
  by_cases hx : x ∈ ball z r
  · rw [indicator_of_mem hx, Pi.one_apply]
    have hpos : 0 < r - dist x z := by rw [mem_ball] at hx; linarith
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * max 0 (r - dist x z)) atTop atTop := by
      rw [max_eq_right hpos.le]
      exact Tendsto.atTop_mul_const hpos (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h1.eventually_ge_atTop 1] with n hn
    exact (min_eq_left hn).symm
  · rw [indicator_of_notMem hx]
    have : max 0 (r - dist x z) = 0 := max_eq_left (by rw [mem_ball] at hx; linarith)
    simp only [bumpBall, this, mul_zero, min_eq_right zero_le_one]
    exact tendsto_const_nhds

/-- Fatou in the form used twice below. -/
theorem lintegral_le_of_tendsto_ae {f : ℕ → Ω → ℝ≥0∞} {F : Ω → ℝ≥0∞} (hf : ∀ n, AEMeasurable (f n) P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 (F ω))) {B : ℝ≥0∞} (hB : ∀ n, ∫⁻ ω, f n ω ∂P ≤ B) :
    ∫⁻ ω, F ω ∂P ≤ B := by
  calc ∫⁻ ω, F ω ∂P = ∫⁻ ω, liminf (fun n => f n ω) atTop ∂P :=
        lintegral_congr_ae (hlim.mono fun ω h => h.liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ ω, f n ω ∂P) atTop := lintegral_liminf_le' hf
    _ ≤ B := liminf_le_of_frequently_le' (Frequently.of_forall hB)

theorem ofReal_integral_le_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : 0 ≤ᵐ[μ] f) : ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  by_cases hi : Integrable f μ
  · rw [ofReal_integral_eq_lintegral_ofReal hi hf]
  · rw [integral_undef hi, ENNReal.ofReal_zero]; exact zero_le

variable {X : ℝ → Ω → EuclideanSpace ℝ (Fin d) → ℝ}
  {C : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}

/-- `ε^{β/2} e^{X} ≤ e^{c/2} e^{X − C/2}` on `B̄(0,R)` (the diagonal of the log bound). -/
theorem IsLogCorrFamily.rpow_mul_exp_le (hX : IsLogCorrFamily P X C β) (R : ℝ) :
    ∃ c, 0 ≤ c ∧ ∀ ε, 0 < ε → ε ≤ 1 → ∀ ω, ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ R →
      ε ^ (β / 2) * Real.exp (X ε ω x) ≤ Real.exp (c / 2) * wick (C ε) (X ε ω) x := by
  obtain ⟨c, hc, hlog⟩ := hX.logBound R
  refine ⟨c, hc, fun ε hε hε1 ω x hx => ?_⟩
  have h := (abs_le.1 (hlog ε hε hε1 x x hx hx)).2
  simp only [sub_self, norm_zero, max_eq_left hε.le] at h
  rw [Real.rpow_def_of_pos hε, wick, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  rw [one_div, Real.log_inv] at h
  nlinarith

/-- **Transfer of moment bounds to the GMC** (blueprint L1, proofs of Thm L1.17 and Prop L1.18): if `μ` is the GMC limit
of the family and `E M_ε(B(z,r))^q ≤ K` for every `ε ∈ (0,1]`, then `ω ↦ μ ω (B(z,r))` is a.e.-measurable and
`E μ(B(z,r))^q ≤ e^{qc/2} K`, with `c` the diagonal constant of the log bound on `B̄(0,R)`. -/
theorem IsGMCLimitOf.lintegral_ball_rpow_le {μ : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsGMCLimitOf P X β μ) (hX : IsLogCorrFamily P X C β) (hlf : ∀ ω, IsLocallyFiniteMeasure (μ ω))
    (R : ℝ) : ∃ c, 0 ≤ c ∧ ∀ (z : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r → ‖z‖ + r ≤ R → ∀ {q : ℝ}, 1 ≤ q →
      ∀ K : ℝ≥0∞, (∀ ε, 0 < ε → ε ≤ 1 → ∫⁻ ω, chaosMass (volume.restrict (ball z r)) (C ε) (X ε ω) ^ q ∂P ≤ K) →
        AEMeasurable (fun ω => μ ω (ball z r)) P ∧
          ∫⁻ ω, μ ω (ball z r) ^ q ∂P ≤ ENNReal.ofReal (Real.exp (q * c / 2)) * K := by
  obtain ⟨c, hc, hw⟩ := hX.rpow_mul_exp_le R
  refine ⟨c, hc, fun z r hr hzr {q} hq K hK => ?_⟩
  have hq0 : 0 ≤ q := by linarith
  set ψ := bumpBall z r
  set Y : ℕ → ℝ → Ω → ℝ := fun n ε ω => ∫ x, ψ n x * (ε ^ (β / 2) * Real.exp (X ε ω x))
  set Yl : ℕ → Ω → ℝ := fun n ω => ∫ x, ψ n x ∂(μ ω)
  set εs : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 2)
  have hεs0 : ∀ k, 0 < εs k := fun k => by positivity
  have hεs1 : ∀ k, εs k ≤ 1 := fun k => by
    simp only [εs]; rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hεs : Tendsto εs atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hεs0⟩
    have h0 : Tendsto (fun k : ℕ => ((k : ℝ) + 2)) atTop atTop :=
      tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop h0
  -- measurability of the approximations in `ω`
  have hYm : ∀ n ε, 0 < ε → ε ≤ 1 → Measurable (Y n ε) := fun n ε hε hε1 => by
    have hj : StronglyMeasurable (fun p : Ω × EuclideanSpace ℝ (Fin d) =>
        ψ n p.2 * (ε ^ (β / 2) * Real.exp (X ε p.1 p.2))) :=
      (((continuous_bumpBall z r n).measurable.comp measurable_snd).mul (measurable_const.mul
        (Real.measurable_exp.comp (hX.field ε hε hε1).measurable))).stronglyMeasurable
    exact (hj.integral_prod_right' (ν := volume)).measurable
  -- (a) the bound at level `ε`
  have hYle : ∀ n ε, 0 < ε → ε ≤ 1 → ∀ ω, ENNReal.ofReal (Y n ε ω) ≤
      ENNReal.ofReal (Real.exp (c / 2)) * chaosMass (volume.restrict (ball z r)) (C ε) (X ε ω) := by
    intro n ε hε hε1 ω
    refine (ofReal_integral_le_lintegral (Eventually.of_forall fun x => mul_nonneg (bumpBall_nonneg z r n x)
      (by positivity))).trans ?_
    unfold chaosMass chaosMassAt
    simp only [id]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator measurableSet_ball]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ ball z r
    · rw [indicator_of_mem hx, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      have hxR : ‖x‖ ≤ R := by
        have := mem_ball.1 hx; rw [dist_eq_norm] at this; linarith [norm_sub_norm_le x z]
      calc ψ n x * (ε ^ (β / 2) * Real.exp (X ε ω x)) ≤ 1 * (ε ^ (β / 2) * Real.exp (X ε ω x)) :=
            mul_le_mul_of_nonneg_right ((bumpBall_le_indicator z r n x).trans (by simp [hx])) (by positivity)
        _ ≤ Real.exp (c / 2) * wick (C ε) (X ε ω) x := by rw [one_mul]; exact hw ε hε hε1 ω x hxR
    · rw [indicator_of_notMem hx]
      have : bumpBall z r n x = 0 :=
        le_antisymm (by simpa [hx] using bumpBall_le_indicator z r n x) (bumpBall_nonneg z r n x)
      simp only [ψ, this, zero_mul, ENNReal.ofReal_zero, le_refl]
  -- (b), (c): Fatou along an a.s.-convergent subsequence
  have hstep : ∀ n, AEMeasurable (Yl n) P ∧
      ∫⁻ ω, ENNReal.ofReal (Yl n ω) ^ q ∂P ≤ ENNReal.ofReal (Real.exp (q * c / 2)) * K := by
    intro n
    have hT := (hμ (ψ n) (continuous_bumpBall z r n) (hasCompactSupport_bumpBall z r n)).comp hεs
    obtain ⟨ns, -, hns⟩ := hT.exists_seq_tendsto_ae
    have hmeas : ∀ i, AEMeasurable (fun ω => Y n (εs (ns i)) ω) P := fun i =>
      (hYm n _ (hεs0 _) (hεs1 _)).aemeasurable
    have hYlm : AEMeasurable (Yl n) P := aemeasurable_of_tendsto_metrizable_ae atTop hmeas hns
    refine ⟨hYlm, lintegral_le_of_tendsto_ae (f := fun i ω => ENNReal.ofReal (Y n (εs (ns i)) ω) ^ q)
      (fun i => ((ENNReal.measurable_ofReal.comp (hYm n _ (hεs0 _) (hεs1 _))).pow_const q).aemeasurable)
      (hns.mono fun ω h => ((ENNReal.continuous_rpow_const.tendsto _).comp
        ((ENNReal.continuous_ofReal.tendsto _).comp h))) fun i => ?_⟩
    calc ∫⁻ ω, ENNReal.ofReal (Y n (εs (ns i)) ω) ^ q ∂P
        ≤ ∫⁻ ω, (ENNReal.ofReal (Real.exp (c / 2)) *
            chaosMass (volume.restrict (ball z r)) (C (εs (ns i))) (X (εs (ns i)) ω)) ^ q ∂P :=
          lintegral_mono fun ω => ENNReal.rpow_le_rpow (hYle n _ (hεs0 _) (hεs1 _) ω) hq0
      _ = ENNReal.ofReal (Real.exp (c / 2)) ^ q *
            ∫⁻ ω, chaosMass (volume.restrict (ball z r)) (C (εs (ns i))) (X (εs (ns i)) ω) ^ q ∂P := by
          simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq0]
          exact lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq0 ENNReal.ofReal_ne_top)
      _ ≤ ENNReal.ofReal (Real.exp (c / 2)) ^ q * K :=
          mul_le_mul_of_nonneg_left (hK _ (hεs0 _) (hεs1 _)) zero_le
      _ = ENNReal.ofReal (Real.exp (q * c / 2)) * K := by
          rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hq0, ← Real.exp_mul]; ring_nf
  -- (d): `ofReal (∫ ψ_n dμ) ↑ μ(B(z,r))`
  have hconv : ∀ ω, Tendsto (fun n => ENNReal.ofReal (Yl n ω)) atTop (𝓝 (μ ω (ball z r))) := by
    intro ω
    have hfin : ∀ n, ∫⁻ x, ENNReal.ofReal (ψ n x) ∂(μ ω) ≠ ⊤ := fun n => by
      refine ne_top_of_le_ne_top (measure_closedBall_lt_top (μ := μ ω) (x := z) (r := r)).ne ?_
      rw [← lintegral_indicator_one measurableSet_closedBall]
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ closedBall z r
      · rw [indicator_of_mem hx, Pi.one_apply, ENNReal.ofReal_le_one]
        exact (bumpBall_le_indicator z r n x).trans (by by_cases h : x ∈ ball z r <;> simp [h])
      · have hxb : x ∉ ball z r := fun h => hx (ball_subset_closedBall h)
        have : bumpBall z r n x = 0 := le_antisymm (by simpa [hxb] using bumpBall_le_indicator z r n x)
          (bumpBall_nonneg z r n x)
        simp only [ψ, this, ENNReal.ofReal_zero, indicator_of_notMem hx, le_refl]
    have hYl : ∀ n, ENNReal.ofReal (Yl n ω) = ∫⁻ x, ENNReal.ofReal (ψ n x) ∂(μ ω) := fun n => by
      simp only [Yl]
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (bumpBall_nonneg z r n))
        (continuous_bumpBall z r n).aestronglyMeasurable, ENNReal.ofReal_toReal (hfin n)]
    simp_rw [hYl]
    rw [← lintegral_indicator_one measurableSet_ball]
    refine lintegral_tendsto_of_tendsto_of_monotone
      (fun n => (ENNReal.measurable_ofReal.comp (continuous_bumpBall z r n).measurable).aemeasurable)
      (Eventually.of_forall fun x m n hmn => ENNReal.ofReal_le_ofReal (monotone_bumpBall z r x hmn))
      (Eventually.of_forall fun x => ?_)
    have := (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_bumpBall z r x)
    by_cases hx : x ∈ ball z r
    · simpa [ψ, hx, Function.comp_def] using this
    · simpa [ψ, hx, Function.comp_def] using this
  refine ⟨aemeasurable_of_tendsto_metrizable_ae atTop
    (fun n => ENNReal.measurable_ofReal.comp_aemeasurable (hstep n).1) (Eventually.of_forall hconv), ?_⟩
  exact lintegral_le_of_tendsto_ae (f := fun n ω => ENNReal.ofReal (Yl n ω) ^ q)
    (fun n => (ENNReal.measurable_ofReal.comp_aemeasurable (hstep n).1).pow_const q)
    (Eventually.of_forall fun ω => (ENNReal.continuous_rpow_const.tendsto _).comp (hconv ω))
    fun n => (hstep n).2

/-- **Prop L1.18 (upper bound) for the GMC** (`GMC-5`): `E μ(B(z,r))^q ≤ K r^{ξ(q)}` for `z ∈ B̄(0,R)`, `r ∈ (0,1]`,
`1 ≤ q`, `βq < 2d`; and `ω ↦ μ ω (B(z,r))` is a.e.-measurable. -/
theorem IsGMCLimitOf.exists_lintegral_ball_rpow_le {μ : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsGMCLimitOf P X β μ) (hX : IsLogCorrFamily P X C β) (hlf : ∀ ω, IsLocallyFiniteMeasure (μ ω))
    {q : ℝ} (hq : 1 ≤ q) (hqβ : β * q < 2 * d) (R : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : EuclideanSpace ℝ (Fin d), ‖z‖ ≤ R → ∀ r, 0 < r → r ≤ 1 →
      AEMeasurable (fun ω => μ ω (ball z r)) P ∧
        ∫⁻ ω, μ ω (ball z r) ^ q ∂P ≤ ENNReal.ofReal (K * r ^ xiExp d β q) := by
  obtain ⟨K₁, hK₁, hball⟩ := hX.exists_lintegral_chaosMass_ball_rpow_le hq hqβ R
  obtain ⟨c, hc, htr⟩ := hμ.lintegral_ball_rpow_le hX hlf (R + 1)
  refine ⟨Real.exp (q * c / 2) * K₁, by positivity, fun z hz r hr hr1 => ?_⟩
  obtain ⟨h1, h2⟩ := htr z r hr (by linarith) hq _ fun ε hε hε1 => hball z hz r hr hr1 ε hε hε1
  refine ⟨h1, h2.trans (le_of_eq ?_)⟩
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]

end LBMHigherDim
