import NonposCharge.Proofs.S08GaussTail
import NonposCharge.Proofs.S08GaussEnergy
import NonposCharge.Proofs.S08GaussInterp
import GaussianLQG.Probability.GaussianLp.Basic

/-!
# Lemma 8.4 (`lem:gauss`): averages over small events

* `gaussV_eq`: `gaussV M = gD M M` for bounded measurable `M`.
* `small_event_smooth`: the inequality for smooth `φ`, from `cov_formula`, `tail_part`, `mixed_part`, `neg_gD_le`.
* `small_event`: the inequality for measurable `φ`, by approximation in `L¹(γ)`.
* `gaussian_small_event_average`: the target.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open HigherDimLQGMetric.Gauss
open scoped NNReal ENNReal RealInnerProductSpace

namespace NonposCharge.Proofs

theorem stdGaussian_ac (N : ℕ) : stdGaussian (GSpace N) ≪ (volume : Measure (GSpace N)) := by
  rw [← map_pi_eq_stdGaussian, ← (PiLp.volume_preserving_toLp (Fin N)).map_eq]
  exact (GaussianLQG.GaussLp.gaussPi_absolutelyContinuous N).map (PiLp.volume_preserving_toLp (Fin N)).measurable

theorem gaussV_eq {N : ℕ} {M : GSpace N → GSpace N} (hM : Measurable M) {C : ℝ} (hMb : ∀ x, ‖M x‖ ≤ C) :
    gaussV M = ENNReal.ofReal (gD M M) := by
  set γ := stdGaussian (GSpace N) with hγ
  have hcomp : ∀ u i x, ouSemi u (fun x => M x i) x = gP u M x i := fun u i x =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (integrable_gAvg_integrand hM hMb _ _ x)
  have hsum : ∀ u, ∑ i, eLpNorm (ouSemi u fun x => M x i) 2 γ ^ 2 = ENNReal.ofReal (gPair M M u) := fun u => by
    have hm : Measurable (gP u M) := measurable_gAvg' _ _ hM
    have hb : ∀ x, ‖gP u M x‖ ≤ C := norm_gAvg_le hMb _ _
    have hmem : ∀ i, MemLp (fun x => gP u M x i) 2 γ := fun i =>
      MemLp.of_bound ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hm).aestronglyMeasurable C
        (ae_of_all _ fun x => (PiLp.norm_apply_le _ i).trans (hb x))
    have h1 : ∀ i, eLpNorm (ouSemi u fun x => M x i) 2 γ ^ 2 = ENNReal.ofReal (∫ x, gP u M x i ^ 2 ∂γ) := fun i => by
      rw [show (ouSemi u fun x => M x i) = fun x => gP u M x i from funext (hcomp u i),
        (hmem i).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num), ← ENNReal.ofReal_pow (by positivity)]
      congr 1
      simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, sq_abs]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun x => sq_nonneg _)]
      norm_num
    simp only [h1]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => integral_nonneg fun x => sq_nonneg _,
      ← integral_finsetSum _ fun i _ => (hmem i).integrable_sq, gPair]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq]
  have hi := integrableOn_gD hM hM hMb hMb
  rw [gD, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun v =>
    mul_nonneg (by positivity) (integral_nonneg fun x => real_inner_self_nonneg)), gaussV]
  simp only [← hγ, hsum]
  have hmm : Measurable fun u : ℝ => ENNReal.ofReal (Real.exp (-2 * u)) * ENNReal.ofReal (gPair M M u) :=
    (by fun_prop : Measurable fun u : ℝ => ENNReal.ofReal (Real.exp (-2 * u))).mul (measurable_gPair hM hM).ennreal_ofReal
  rw [← lintegral_const_mul _ hmm]
  refine lintegral_congr fun u => ?_
  rw [mul_assoc 2, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_ofNat]

section General
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The inequality for smooth `φ`. -/
theorem small_event_smooth {Z : E → ℝ} {L : ℝ≥0} (hZ : LipschitzWith L Z) {M R : E → E} (hM : Measurable M)
    (hR : Measurable R) {C Λ : ℝ} (hMb : ∀ x, ‖M x‖ ≤ C) (hRb : ∀ x, ‖R x‖ ≤ Λ)
    (hgrad : ∀ᵐ x ∂(stdGaussian E), HasGradientAt Z (M x + R x) x) {φ : E → ℝ} {Dφ : E → E} {D : ℝ}
    (hφ : HasBddGrad φ Dφ D) (h0 : ∀ x, 0 ≤ φ x) (h1 : ∀ x, φ x ≤ 1) {p : ℝ} (hp : ∫ x, φ x ∂(stdGaussian E) = p)
    (hp0 : 0 < p) :
    p * (∫ x, Z x ∂(stdGaussian E)) - ∫ x, Z x * φ x ∂(stdGaussian E) ≤
      Real.pi / 2 * (3 / 2 * Λ * (p * √(Real.log (Real.exp 1 / p)))) + √(gD M M * p) := by
  have hφb : ∀ x, |φ x| ≤ 1 := fun x => by rw [abs_of_nonneg (h0 x)]; exact h1 x
  have hφm := hφ.continuous.measurable
  have hcov := cov_formula hZ (hM.add hR) (C := C + Λ) (fun x => (norm_add_le _ _).trans (add_le_add (hMb x) (hRb x)))
    hgrad hφm hφb
  rw [hp] at hcov
  rw [hcov]
  set μ := (stdGaussian E).prod (stdGaussian E)
  -- integrability, for a bounded field
  have hdom : ∀ {G : E → E} {B : ℝ}, (∀ x, ‖G x‖ ≤ B) → ∀ θ (q : E × E),
      ‖φ (Real.cos θ • q.1 + (-Real.sin θ) • q.2) * ⟪G q.1, q.2⟫‖ ≤ B * (‖q.1‖ + ‖q.2‖) := fun {G B} hG θ q => by
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hφb _)).trans ((norm_inner_le_norm _ _).trans ?_)
    exact mul_le_mul (hG _) (by linarith [norm_nonneg q.1]) (norm_nonneg _) ((norm_nonneg _).trans (hG 0))
  have hmeas : ∀ {G : E → E}, Measurable G →
      Measurable fun z : ℝ × (E × E) => φ (Real.cos z.1 • z.2.1 + (-Real.sin z.1) • z.2.2) * ⟪G z.2.1, z.2.2⟫ := fun {G} hG =>
    (hφm.comp (by fun_prop)).mul ((hG.comp (by fun_prop)).inner (by fun_prop))
  have hint : ∀ {G : E → E} {B : ℝ}, Measurable G → (∀ x, ‖G x‖ ≤ B) → ∀ θ,
      Integrable (fun q : E × E => φ (Real.cos θ • q.1 + (-Real.sin θ) • q.2) * ⟪G q.1, q.2⟫) μ := fun {G B} hG hB θ =>
    (integrable_norm_add_norm_prod.const_mul B).mono' ((hmeas hG).comp measurable_prodMk_left).aestronglyMeasurable
      (ae_of_all _ fun q => hdom hB θ q)
  have hint2 : ∀ {G : E → E} {B : ℝ}, Measurable G → (∀ x, ‖G x‖ ≤ B) → IntervalIntegrable
      (fun θ => ∫ q, φ (Real.cos θ • q.1 + (-Real.sin θ) • q.2) * ⟪G q.1, q.2⟫ ∂μ) volume 0 (Real.pi / 2) :=
    fun {G B} hG hB => by
      refine (intervalIntegrable_const (c := ∫ q : E × E, B * (‖q.1‖ + ‖q.2‖) ∂μ)).mono_fun'
        ((hmeas hG).stronglyMeasurable.integral_prod_right).aestronglyMeasurable (ae_of_all _ fun θ => ?_)
      exact norm_integral_le_of_norm_le (integrable_norm_add_norm_prod.const_mul B) (ae_of_all _ fun q => hdom hB θ q)
  have hsplit : ∀ θ, ∫ q, φ (Real.cos θ • q.1 + (-Real.sin θ) • q.2) * ⟪M q.1 + R q.1, q.2⟫ ∂μ =
      ∫ q, φ (Real.cos θ • q.1 + (-Real.sin θ) • q.2) * ⟪M q.1, q.2⟫ ∂μ +
        ∫ q, φ (Real.cos θ • q.1 + (-Real.sin θ) • q.2) * ⟪R q.1, q.2⟫ ∂μ := fun θ => by
    rw [← integral_add (hint hM hMb θ) (hint hR hRb θ)]
    simp only [inner_add_left, mul_add]
  have hRpart : ∫ θ in (0 : ℝ)..(Real.pi / 2), ∫ q, φ (Real.cos θ • q.1 + (-Real.sin θ) • q.2) * ⟪R q.1, q.2⟫ ∂μ ≤
      Real.pi / 2 * (3 / 2 * Λ * (p * √(Real.log (Real.exp 1 / p)))) := by
    have h := intervalIntegral.integral_mono_on (a := 0) (b := Real.pi / 2) (by positivity) (hint2 hR hRb)
      intervalIntegrable_const (fun θ _ => tail_part θ hφm h0 h1 hp hp0 hR hRb)
    rwa [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
  simp only [Pi.add_apply, hsplit]
  rw [intervalIntegral.integral_add (hint2 hM hMb) (hint2 hR hRb), mixed_part hφ hφb hM hMb]
  linarith [neg_gD_le hφ h0 h1 hp hp0 hM hMb]

/-- The inequality for measurable `φ`. -/
theorem small_event {Z : E → ℝ} {L : ℝ≥0} (hZ : LipschitzWith L Z) {M R : E → E} (hM : Measurable M)
    (hR : Measurable R) {C Λ : ℝ} (hMb : ∀ x, ‖M x‖ ≤ C) (hRb : ∀ x, ‖R x‖ ≤ Λ)
    (hgrad : ∀ᵐ x ∂(stdGaussian E), HasGradientAt Z (M x + R x) x) {φ : E → ℝ} (hφ : Measurable φ)
    (h0 : ∀ x, 0 ≤ φ x) (h1 : ∀ x, φ x ≤ 1) {p : ℝ} (hp : ∫ x, φ x ∂(stdGaussian E) = p) (hp0 : 0 < p) :
    p * (∫ x, Z x ∂(stdGaussian E)) - ∫ x, Z x * φ x ∂(stdGaussian E) ≤
      Real.pi / 2 * (3 / 2 * Λ * (p * √(Real.log (Real.exp 1 / p)))) + √(gD M M * p) := by
  set γ := stdGaussian E
  -- smooth approximations
  let e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have he0 : ∀ n, 0 < e n := fun n => Nat.one_div_pos_of_nat
  have helim : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose g Dg δ D hδ hgδ hg1 hg hgφ using fun n => exists_smooth_approx γ hφ h0 h1 (he0 n)
  have hg0 : ∀ n x, 0 ≤ g n x := fun n x => (hδ n).le.trans (hgδ n x)
  have hgb : ∀ n x, ‖g n x‖ ≤ 1 := fun n x => by rw [Real.norm_of_nonneg (hg0 n x)]; exact hg1 n x
  have hφb : ∀ x, ‖φ x‖ ≤ 1 := fun x => by rw [Real.norm_of_nonneg (h0 x)]; exact h1 x
  have hgi : ∀ n, Integrable (g n) γ := fun n =>
    Integrable.of_bound (hg n).continuous.aestronglyMeasurable 1 (ae_of_all _ (hgb n))
  have hφi : Integrable φ γ := Integrable.of_bound hφ.aestronglyMeasurable 1 (ae_of_all _ hφb)
  have hdi : ∀ n, Integrable (fun x => |g n x - φ x|) γ := fun n => ((hgi n).sub hφi).abs
  have hZ2 := integrable_lip (E := E) hZ
  have hZ1 : Integrable Z γ := hZ2.integrable (by norm_num)
  have hZsq : Integrable (fun x => Z x ^ 2) γ := hZ2.integrable_sq
  -- the masses converge
  have hq : Tendsto (fun n => ∫ x, g n x ∂γ) atTop (𝓝 p) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) helim
    rw [← hp, ← integral_sub (hgi n) hφi]
    exact (norm_integral_le_integral_norm _).trans (hgφ n)
  -- the integrals against `Z` converge
  have hZq : Tendsto (fun n => ∫ x, Z x * g n x ∂γ) atTop (𝓝 (∫ x, Z x * φ x ∂γ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hslim : Tendsto (fun n => √(e n) * ((∫ x, Z x ^ 2 ∂γ) / 2 + 1 / 2)) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp helim
      rw [Real.sqrt_zero] at this
      simpa using this.mul_const ((∫ x, Z x ^ 2 ∂γ) / 2 + 1 / 2)
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hslim
    have hs : 0 < √(e n) := Real.sqrt_pos.2 (he0 n)
    rw [← integral_sub (hZ1.mul_bdd (c := 1) (hg n).continuous.aestronglyMeasurable (ae_of_all _ (hgb n)))
      (hZ1.mul_bdd (c := 1) hφ.aestronglyMeasurable (ae_of_all _ hφb))]
    refine (norm_integral_le_of_norm_le ((hZsq.const_mul (√(e n) / 2)).add ((hdi n).const_mul (1 / (2 * √(e n)))))
      (ae_of_all _ fun x => ?_)).trans ?_
    · have hd1 : |g n x - φ x| ≤ 1 := abs_le.2 ⟨by linarith [hg0 n x, h1 x], by linarith [hg1 n x, h0 x]⟩
      have hd0 := abs_nonneg (g n x - φ x)
      simp only [Pi.add_apply]
      rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, ← sq_abs (Z x)]
      have h3 : √(e n) / 2 * |Z x| ^ 2 + 1 / (2 * √(e n)) * |g n x - φ x| - |Z x| * |g n x - φ x| =
          1 / (2 * √(e n)) * ((√(e n) * |Z x| - |g n x - φ x|) ^ 2 + |g n x - φ x| * (1 - |g n x - φ x|)) := by
        field_simp; ring
      have h4 : 0 ≤ 1 / (2 * √(e n)) * ((√(e n) * |Z x| - |g n x - φ x|) ^ 2 + |g n x - φ x| * (1 - |g n x - φ x|)) :=
        mul_nonneg (by positivity) (add_nonneg (sq_nonneg _) (mul_nonneg hd0 (by linarith)))
      linarith
    · simp only [Pi.add_apply]
      rw [integral_add (hZsq.const_mul _) ((hdi n).const_mul _), integral_const_mul, integral_const_mul]
      have h5 : 1 / (2 * √(e n)) * ∫ x, |g n x - φ x| ∂γ ≤ √(e n) * (1 / 2) := by
        refine (mul_le_mul_of_nonneg_left (hgφ n) (by positivity)).trans (le_of_eq ?_)
        rw [div_mul_eq_mul_div, div_eq_iff (by positivity), one_mul]
        linear_combination -(Real.mul_self_sqrt (he0 n).le)
      linarith
  -- passage to the limit
  have hpos : ∀ᶠ n in atTop, 0 < ∫ x, g n x ∂γ := hq.eventually (lt_mem_nhds hp0)
  have hlog : Tendsto (fun n => √(Real.log (Real.exp 1 / ∫ x, g n x ∂γ))) atTop (𝓝 √(Real.log (Real.exp 1 / p))) :=
    (Real.continuous_sqrt.tendsto _).comp
      ((Real.continuousAt_log (by positivity)).tendsto.comp (tendsto_const_nhds.div hq hp0.ne'))
  refine le_of_tendsto_of_tendsto ((hq.mul_const _).sub hZq)
    ((((hq.mul hlog).const_mul (3 / 2 * Λ)).const_mul (Real.pi / 2)).add
      ((Real.continuous_sqrt.tendsto _).comp (hq.const_mul (gD M M)))) ?_
  filter_upwards [hpos] with n hn
  exact small_event_smooth hZ hM hR hMb hRb hgrad (hg n) (hg0 n) (hg1 n) rfl hn

end General

/-- **Lemma 8.4** (`lem:gauss`). -/
theorem gaussian_small_event_average :
    (∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (Z φ : GSpace N → ℝ) (M R : GSpace N → GSpace N) (Λ p : ℝ),
      (∃ L : ℝ≥0, LipschitzWith L Z) → Measurable M → Measurable R → (∃ b : ℝ, ∀ x, ‖M x‖ ≤ b) → (∀ x, ‖R x‖ ≤ Λ) →
      (∀ᵐ x ∂(volume : Measure (GSpace N)), HasGradientAt Z (M x + R x) x) →
      Measurable φ → (∀ x, φ x ∈ Icc (0 : ℝ) 1) → ∫ x, φ x ∂(stdGaussian (GSpace N)) = p → 0 < p →
      gaussV M < ∞ ∧ ∫ x, Z x ∂(stdGaussian (GSpace N)) ≤ 1 / p * ∫ x, Z x * φ x ∂(stdGaussian (GSpace N)) +
        C * Λ * √(Real.log (Real.exp 1 / p)) + √((gaussV M).toReal / p)) ∧
    ∀ {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (f : X → ℝ) (a b : ℝ), MemLp f 2 μ →
      eLpNorm f 1 μ ≤ ENNReal.ofReal b → eLpNorm f 2 μ ≤ ENNReal.ofReal a → 0 < b → b ≤ a →
      2 * ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-2 * u)) * eLpNorm f (ENNReal.ofReal (1 + Real.exp (-2 * u))) μ ^ 2 ≤
        ENNReal.ofReal (2 * a ^ 2 / (1 + Real.log (a / b))) := by
  refine ⟨⟨Real.pi / 2 * (3 / 2), by positivity, ?_⟩, fun μ _ f a b hf h1 h2 hb hba => gauss_interp μ f a b hf h1 h2 hb hba⟩
  rintro N Z φ M R Λ p ⟨L, hZ⟩ hM hR ⟨B, hMb⟩ hRb hgrad hφ hφ01 hp hp0
  rw [gaussV_eq hM hMb]
  refine ⟨ENNReal.ofReal_lt_top, ?_⟩
  rw [ENNReal.toReal_ofReal (gD_self_nonneg M)]
  have h := small_event hZ hM hR hMb hRb ((stdGaussian_ac N).ae_le hgrad) hφ (fun x => (hφ01 x).1) (fun x => (hφ01 x).2) hp hp0
  have hs : √(gD M M * p) = p * √(gD M M / p) := by
    rw [show gD M M * p = p ^ 2 * (gD M M / p) by field_simp, Real.sqrt_mul (sq_nonneg p), Real.sqrt_sq hp0.le]
  rw [hs] at h
  set I := ∫ x, Z x ∂(stdGaussian (GSpace N))
  set J := ∫ x, Z x * φ x ∂(stdGaussian (GSpace N))
  refine le_of_mul_le_mul_left ?_ hp0
  have e1 : p * (1 / p * J + Real.pi / 2 * (3 / 2) * Λ * √(Real.log (Real.exp 1 / p)) + √(gD M M / p)) =
      J + Real.pi / 2 * (3 / 2 * Λ * (p * √(Real.log (Real.exp 1 / p)))) + p * √(gD M M / p) := by
    field_simp
  rw [e1]; linarith

end NonposCharge.Proofs
