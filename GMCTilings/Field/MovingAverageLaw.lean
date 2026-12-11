import GMCTilings.Field.MovingAverage
import GMCTilings.Field.Discretize
import LQGMetric.Field.CircleAvgIndep

/-!
# The moving average of two-sided Brownian motion: Gaussianity and variance

`S = S_d(B)`, for `B` a two-sided Brownian motion, is a centered Gaussian process with `Var(S_t - S_s) = φ(|t-s|)`. The Gaussianity comes from a.s. limits of finite linear
combinations of `B`; the variance from Fubini, pathwise (no stochastic integral).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace GMCTilings

variable {d : ℕ}

/-! ### The total path map -/

lemma measurable_Sd_eval (d : ℕ) (t : ℝ) : Measurable fun f : C(ℝ, ℝ) => Sd d f t := by
  have hev : ∀ g : ℝ → ℝ, Continuous g → Measurable fun p : C(ℝ, ℝ) × ℝ => p.1 (g p.2) := fun g hg => by
    have : Continuous fun p : C(ℝ, ℝ) × ℝ => p.1 (g p.2) :=
      continuous_eval.comp (continuous_fst.prodMk (hg.comp continuous_snd))
    exact this.measurable
  have hm : Measurable fun p : C(ℝ, ℝ) × ℝ => qd d p.2 * (p.1 (t - p.2) - p.1 (-p.2)) :=
    (measurable_qd.comp measurable_snd).mul
      ((hev (fun u => t - u) (by fun_prop)).sub (hev (fun u => -u) (by fun_prop)))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))).measurable

lemma measurableSet_polyGrowth : MeasurableSet {f : C(ℝ, ℝ) | PolyGrowth f} := by
  have e : {f : C(ℝ, ℝ) | PolyGrowth f} =
      ⋃ C : ℕ, ⋃ N : ℕ, ⋂ t : ℝ, {f : C(ℝ, ℝ) | |f t| ≤ C * (1 + |t|) ^ N} := by
    ext f
    simp only [Set.mem_ofPred_eq, mem_iUnion, mem_iInter, PolyGrowth]
    constructor
    · rintro ⟨C, N, h⟩
      obtain ⟨m, hm⟩ := exists_nat_ge C
      refine ⟨m, N, fun t => (h t).trans ?_⟩
      exact mul_le_mul_of_nonneg_right hm (by positivity)
    · rintro ⟨C, N, h⟩
      exact ⟨C, N, h⟩
  rw [e]
  refine MeasurableSet.iUnion fun C => MeasurableSet.iUnion fun N => ?_
  have hcl : IsClosed (⋂ t : ℝ, {f : C(ℝ, ℝ) | |f t| ≤ C * (1 + |t|) ^ N}) :=
    isClosed_iInter fun t => isClosed_le (continuous_abs.comp (continuous_eval_const t)) continuous_const
  exact hcl.measurableSet

open Classical in
/-- The moving-average path `S_d(ω)`; junk `0` for paths without polynomial growth (a null event for Brownian motion). -/
noncomputable def maPath (d : ℕ) (ω : C(ℝ, ℝ)) : C(ℝ, ℝ) :=
  if h : 3 ≤ d ∧ PolyGrowth ω then ⟨Sd d ω, continuous_Sd h.1 ω.continuous h.2⟩ else 0

lemma maPath_apply (hd : 3 ≤ d) {ω : C(ℝ, ℝ)} (h : PolyGrowth ω) (t : ℝ) : maPath d ω t = Sd d ω t := by
  simp [maPath, hd, h]

lemma measurable_maPath (d : ℕ) : Measurable (maPath d) := by
  classical
  by_cases hd : 3 ≤ d
  · refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
    have e : (fun f : C(ℝ, ℝ) => maPath d f t) =
        fun f : C(ℝ, ℝ) => if PolyGrowth f then Sd d f t else 0 := by
      funext f
      by_cases h : PolyGrowth f
      · simp [maPath_apply hd h, h]
      · simp [maPath, h]
    rw [e]
    exact Measurable.ite measurableSet_polyGrowth (measurable_Sd_eval d t) measurable_const
  · have : maPath d = fun _ => 0 := by
      funext f
      simp [maPath, hd]
    rw [this]
    exact measurable_const

variable {Ω : Type*} [MeasurableSpace Ω] {B : Ω → C(ℝ, ℝ)} {P : Measure Ω}

lemma IsBMPath.ae_polyGrowth (hB : IsBMPath B P) : ∀ᵐ ω ∂P, PolyGrowth (B ω) := by
  filter_upwards [hB.ae_sublinear] with ω hω using hω.polyGrowth (B ω).continuous

/-! ### Discretization -/

/-- The weights of the discretization. -/
noncomputable def maWeight (d n j : ℕ) : ℝ :=
  ∫ u in id ⁻¹' gridCell n j, qd d u ∂(volume.restrict (Ioi (0 : ℝ)))

/-- The discretized moving average: a finite linear combination of `B`. -/
noncomputable def maApprox (d : ℕ) (B : Ω → C(ℝ, ℝ)) (n : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range ((n + 1) ^ 2), maWeight d n j * (B ω (t - gridPt n j) - B ω (-gridPt n j))

/-- A pathwise convergence, for a path of polynomial growth. -/
lemma tendsto_maApprox_path (hd : 3 ≤ d) {f : C(ℝ, ℝ)} (hf : PolyGrowth f) (t : ℝ) :
    Tendsto (fun n : ℕ => ∑ j ∈ Finset.range ((n + 1) ^ 2),
        maWeight d n j * (f (t - gridPt n j) - f (-gridPt n j))) atTop (𝓝 (Sd d f t)) := by
  obtain ⟨C, N, hC⟩ := hf
  have hC0 : 0 ≤ C := by
    have := (abs_nonneg _).trans (hC 0)
    simpa using this
  have hF : Continuous fun u : ℝ => f (t - u) - f (-u) := by fun_prop
  set G : ℝ → ℝ := fun u => 2 * C * (2 + |t|) ^ N * (1 + u) ^ N with hGdef
  have hbd : ∀ a τ u : ℝ, |a| ≤ |t| → 0 < u → u ≤ τ → τ ≤ u + 1 →
      |f (a - τ)| ≤ C * (2 + |t|) ^ N * (1 + u) ^ N := by
    intro a τ u ha hu h1 h2
    refine (hC _).trans ?_
    rw [mul_assoc, ← mul_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ N) hC0
    have h3 : |a - τ| ≤ |a| + |τ| := abs_sub _ _
    rw [abs_of_pos (by linarith : 0 < τ)] at h3
    nlinarith [abs_nonneg t, abs_nonneg a]
  have hG : IntegrableOn (fun u => qd d u * G u) (Ioi 0) :=
    integrableOn_qd_mul hd (C := 2 * C * (2 + |t|) ^ N) (N := N)
      (Measurable.aestronglyMeasurable (by fun_prop)) (fun u hu => by
        have hu0 : (0 : ℝ) < u := hu
        rw [abs_of_nonneg (by positivity)])
  have := tendsto_sum_gridCell (μ := volume.restrict (Ioi (0 : ℝ))) (w := qd d) (r := id) (G := G)
    (F := fun u => f (t - u) - f (-u)) measurable_id
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun u hu => hu)) hF.continuousOn
    (integrableOn_qd hd) hG
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun u hu _ τ h1 h2 => ?_))
  · exact this
  · have hu0 : (0 : ℝ) < u := hu
    simp only [id] at h1 h2
    have h3 := hbd t τ u le_rfl hu0 h1 h2
    have h4 := hbd 0 τ u (by simp) hu0 h1 h2
    rw [zero_sub] at h4
    calc |f (t - τ) - f (-τ)| ≤ |f (t - τ)| + |f (-τ)| := abs_sub _ _
      _ ≤ _ := by simp only [hGdef]; linarith

lemma ae_tendsto_maApprox (hd : 3 ≤ d) (hB : IsBMPath B P) (t : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun n => maApprox d B n t ω) atTop (𝓝 (Sd d (B ω) t)) := by
  filter_upwards [hB.ae_polyGrowth] with ω hω using tendsto_maApprox_path hd hω t

/-- The discretized process, as a Gaussian process. -/
lemma isGaussianProcess_maApprox (hB : IsBMPath B P) (n : ℕ) :
    IsGaussianProcess (fun t ω => maApprox d B n t ω) P := by
  classical
  have hincr : IsGaussianProcess (fun (p : ℝ × ℝ) ω => B ω p.1 - B ω p.2) P := by
    refine hB.gaussian.of_isGaussianProcess fun p => ?_
    let J : Finset ℝ := {p.1, p.2}
    exact ⟨J, { toFun := fun x => x ⟨p.1, by simp [J]⟩ - x ⟨p.2, by simp [J]⟩
                map_add' := fun x y => by simp only [Pi.add_apply]; ring
                map_smul' := fun c x => by
                  simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
                cont := by fun_prop }, fun ω => rfl⟩
  exact isGaussianProcess_finsetSum hincr (fun _ => Finset.range ((n + 1) ^ 2))
    (fun _ j => maWeight d n j) (fun t j => (t - gridPt n j, -gridPt n j)) (fun t ω => rfl)

lemma integral_maApprox (hB : IsBMPath B P) (n : ℕ) (t : ℝ) : P[maApprox d B n t] = 0 := by
  have := hB.isProbabilityMeasure
  have hI : ∀ a, Integrable (fun ω => B ω a) P := fun a => (hB.memLp_eval a).integrable one_le_two
  unfold maApprox
  rw [integral_finsetSum]
  · refine Finset.sum_eq_zero fun j _ => ?_
    rw [integral_const_mul, integral_sub (hI _) (hI _), hB.centered, hB.centered, sub_zero, mul_zero]
  · exact fun j _ => ((hI _).sub (hI _)).const_mul _

/-- **`S_d(B)` is a Gaussian process.** -/
theorem isGaussianProcess_Sd (hd : 3 ≤ d) (hB : IsBMPath B P) :
    IsGaussianProcess (fun t ω => Sd d (B ω) t) P :=
  have := hB.isProbabilityMeasure
  LQGMetric.CircleAvgIndep.isGaussianProcess_of_ae_tendsto (Yn := fun n t ω => maApprox d B n t ω)
    (fun n => isGaussianProcess_maApprox hB n) (fun n t => integral_maApprox hB n t)
    (fun t => (measurable_Sd_eval d t).comp hB.measurable) (fun t => ae_tendsto_maApprox hd hB t)

/-- **`S_d(B)` is centered.** -/
theorem integral_Sd (hd : 3 ≤ d) (hB : IsBMPath B P) (t : ℝ) : ∫ ω, Sd d (B ω) t ∂P = 0 := by
  have := hB.isProbabilityMeasure
  have hG : ∀ n, HasGaussianLaw (maApprox d B n t) P := fun n =>
    (isGaussianProcess_maApprox hB n).hasGaussianLaw_eval t
  exact (LQGMetric.CircleAvgIndep.gaussian_of_ae_tendsto hG (fun n => integral_maApprox hB n t)
    ((measurable_Sd_eval d t).comp hB.measurable).aemeasurable (ae_tendsto_maApprox hd hB t)).2.1

/-! ### The variance, by Fubini -/

lemma IsBMPath.measurable_uncurry (hB : IsBMPath B P) {g : ℝ → ℝ} (hg : Continuous g) :
    Measurable fun p : Ω × ℝ => B p.1 (g p.2) := by
  have h1 : Continuous fun p : C(ℝ, ℝ) × ℝ => p.1 (g p.2) :=
    continuous_eval.comp (continuous_fst.prodMk (hg.comp continuous_snd))
  exact h1.measurable.comp ((hB.measurable.comp measurable_fst).prodMk measurable_snd)

lemma IsBMPath.memLp_incr (hB : IsBMPath B P) (a b : ℝ) :
    MemLp (fun ω => B ω a - B ω b) 2 P := (hB.memLp_eval a).sub (hB.memLp_eval b)

lemma IsBMPath.integral_incr (hB : IsBMPath B P) (a b : ℝ) :
    ∫ ω, (B ω a - B ω b) ∂P = 0 := by
  have := hB.isProbabilityMeasure
  rw [integral_sub ((hB.memLp_eval a).integrable one_le_two) ((hB.memLp_eval b).integrable one_le_two),
    hB.centered, hB.centered, sub_zero]

lemma IsBMPath.integral_incr_sq (hB : IsBMPath B P) (a b : ℝ) :
    ∫ ω, (B ω a - B ω b) ^ 2 ∂P = |a - b| := by
  have hm : AEMeasurable (fun ω => B ω a - B ω b) P :=
    ((hB.measurable_eval a).sub (hB.measurable_eval b)).aemeasurable
  rw [← hB.variance_incr a b, variance_of_integral_eq_zero hm (hB.integral_incr a b)]

/-- The product of two increments. -/
lemma IsBMPath.integral_incr_mul (hB : IsBMPath B P) (a b c e : ℝ) :
    ∫ ω, (B ω a - B ω b) * (B ω c - B ω e) ∂P = (|a - e| + |b - c| - |a - c| - |b - e|) / 2 := by
  have := hB.isProbabilityMeasure
  rw [← hB.covariance_incr, covariance_eq_sub (hB.memLp_incr a b) (hB.memLp_incr c e)]
  have h1 : ∫ ω, (B ω a - B ω b) ∂P = 0 := hB.integral_incr a b
  simp only [Pi.mul_apply]
  rw [h1, zero_mul, sub_zero]

/-- **Fubini**: `E[Z ∫ q(u) X_u du] = ∫ q(u) E[Z X_u] du`, for `X_u = B(a-u) - B(b-u)`. -/
lemma integral_mul_integral_incr (hd : 3 ≤ d) (hB : IsBMPath B P) {Z : Ω → ℝ} (hZ : MemLp Z 2 P)
    (hZm : Measurable Z) (a b : ℝ) :
    ∫ ω, Z ω * (∫ u in Ioi (0 : ℝ), qd d u * (B ω (a - u) - B ω (b - u))) ∂P =
      ∫ u in Ioi (0 : ℝ), qd d u * ∫ ω, Z ω * (B ω (a - u) - B ω (b - u)) ∂P := by
  have := hB.isProbabilityMeasure
  set ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let X : Ω × ℝ → ℝ := fun p => B p.1 (a - p.2) - B p.1 (b - p.2)
  have hXm : Measurable X := (hB.measurable_uncurry (by fun_prop)).sub (hB.measurable_uncurry (by fun_prop))
  let f : Ω × ℝ → ℝ := fun p => Z p.1 * (qd d p.2 * X p)
  have hfm : Measurable f := (hZm.comp measurable_fst).mul ((measurable_qd.comp measurable_snd).mul hXm)
  set c : ℝ := (∫ ω, Z ω ^ 2 ∂P + |a - b|) / 2
  have hbd : ∀ u : ℝ, ∫ ω, |Z ω * (B ω (a - u) - B ω (b - u))| ∂P ≤ c := fun u => by
    have hsq : (a - u) - (b - u) = a - b := by ring
    have hX2 := hB.integral_incr_sq (a - u) (b - u)
    rw [hsq] at hX2
    have hi1 : Integrable (fun ω => Z ω ^ 2) P := hZ.integrable_sq
    have hi2 : Integrable (fun ω => (B ω (a - u) - B ω (b - u)) ^ 2) P :=
      (hB.memLp_incr _ _).integrable_sq
    have : ∫ ω, |Z ω * (B ω (a - u) - B ω (b - u))| ∂P ≤
        ∫ ω, (Z ω ^ 2 + (B ω (a - u) - B ω (b - u)) ^ 2) / 2 ∂P := by
      refine integral_mono ((hZ.integrable_mul (hB.memLp_incr _ _)).abs) ((hi1.add hi2).div_const 2)
        fun ω => ?_
      simp only
      rw [abs_mul]
      nlinarith [sq_nonneg (|Z ω| - |B ω (a - u) - B ω (b - u)|), sq_abs (Z ω),
        sq_abs (B ω (a - u) - B ω (b - u))]
    refine this.trans (le_of_eq ?_)
    rw [integral_div, integral_add hi1 hi2, hX2]
  have hint : Integrable f (P.prod ν) := by
    refine (integrable_prod_iff' hfm.aestronglyMeasurable).2 ⟨ae_of_all _ fun u => ?_, ?_⟩
    · have : Integrable (fun ω => Z ω * (B ω (a - u) - B ω (b - u))) P :=
        hZ.integrable_mul (hB.memLp_incr _ _)
      have h2 := this.const_mul (qd d u)
      refine h2.congr (ae_of_all _ fun ω => ?_)
      simp only [f, X]
      ring
    · have hmeas : Measurable fun u => ∫ ω, ‖f (ω, u)‖ ∂P :=
        (hfm.norm.stronglyMeasurable.integral_prod_left').measurable
      refine Integrable.mono' ((integrableOn_qd hd).mul_const c) hmeas.aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun u hu => ?_)
      have hu0 : (0 : ℝ) < u := hu
      have hq := qd_pos hd hu0
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have : ∫ ω, ‖f (ω, u)‖ ∂P = qd d u * ∫ ω, |Z ω * (B ω (a - u) - B ω (b - u))| ∂P := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        simp only [f, X]
        rw [Real.norm_eq_abs, show Z ω * (qd d u * (B ω (a - u) - B ω (b - u))) =
          qd d u * (Z ω * (B ω (a - u) - B ω (b - u))) by ring, abs_mul, abs_of_pos hq]
      rw [this]
      exact mul_le_mul_of_nonneg_left (hbd u) hq.le
  have hsw := integral_integral_swap (f := fun ω u => f (ω, u)) (μ := P) (ν := ν) hint
  have e1 : ∀ ω, ∫ u, f (ω, u) ∂ν = Z ω * ∫ u in Ioi (0 : ℝ), qd d u * (B ω (a - u) - B ω (b - u)) := fun ω => by
    rw [← integral_const_mul]
  have e2 : ∀ u, ∫ ω, f (ω, u) ∂P = qd d u * ∫ ω, Z ω * (B ω (a - u) - B ω (b - u)) ∂P := fun u => by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [f, X]
    ring
  simp_rw [e1, e2] at hsw
  exact hsw

/-! ### The deterministic double integral -/

/-- `EE(x) = ∫ q(v) E(v + x) dv`. -/
noncomputable def maEE (d : ℕ) (x : ℝ) : ℝ := ∫ v in Ioi (0 : ℝ), qd d v * maE d (v + x)

lemma integrable_prod_qd_abs (hd : 3 ≤ d) (x : ℝ) :
    Integrable (fun p : ℝ × ℝ => qd d p.1 * (qd d p.2 * |p.1 + x - p.2|))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have h1 : Integrable (fun v => qd d v * (1 + v)) (volume.restrict (Ioi (0 : ℝ))) :=
    integrableOn_qd_mul hd (C := 1) (N := 1) (Measurable.aestronglyMeasurable (by fun_prop))
      (fun v hv => by
        have hv0 : (0 : ℝ) < v := hv
        rw [abs_of_pos (by linarith)]; simp)
  have hg := (h1.mul_prod h1).const_mul (1 + |x|)
  refine Integrable.mono' hg (Measurable.aestronglyMeasurable ?_) ?_
  · exact (measurable_qd.comp measurable_fst).mul ((measurable_qd.comp measurable_snd).mul (by fun_prop))
  · rw [Measure.prod_restrict]
    refine (ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioi)).2 (ae_of_all _ fun p hp => ?_)
    have hv : 0 < p.1 := hp.1
    have hu : 0 < p.2 := hp.2
    have q1 := qd_pos hd hv
    have q2 := qd_pos hd hu
    rw [norm_mul, norm_mul, Real.norm_of_nonneg q1.le, Real.norm_of_nonneg q2.le, Real.norm_eq_abs,
      abs_abs]
    have h3 : |p.1 + x - p.2| ≤ (1 + |x|) * ((1 + p.1) * (1 + p.2)) := by
      have h4 : |p.1 + x - p.2| ≤ p.1 + |x| + p.2 := by
        have := abs_sub (p.1 + x) p.2
        rw [abs_of_pos hu] at this
        have h5 := abs_add_le p.1 x
        rw [abs_of_pos hv] at h5
        linarith
      have h6 : 0 ≤ p.1 * p.2 := by positivity
      nlinarith [abs_nonneg x, mul_nonneg (abs_nonneg x) hv.le, mul_nonneg (abs_nonneg x) hu.le,
        mul_nonneg (abs_nonneg x) h6]
    calc qd d p.1 * (qd d p.2 * |p.1 + x - p.2|)
        ≤ qd d p.1 * (qd d p.2 * ((1 + |x|) * ((1 + p.1) * (1 + p.2)))) := by gcongr
      _ = _ := by ring

/-- `EE` is even, by Fubini. -/
lemma maEE_neg (hd : 3 ≤ d) (x : ℝ) : maEE d (-x) = maEE d x := by
  have hsw := integral_integral_swap (μ := volume.restrict (Ioi (0 : ℝ))) (ν := volume.restrict (Ioi (0 : ℝ)))
    (f := fun v u => qd d v * (qd d u * |v + x - u|)) (integrable_prod_qd_abs hd x)
  have e : ∀ y, maEE d y = ∫ v in Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ), qd d v * (qd d u * |v + y - u|) := fun y => by
    unfold maEE maE
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    rw [integral_const_mul]
  rw [e, e, hsw]
  refine setIntegral_congr_fun measurableSet_Ioi fun a _ => ?_
  refine setIntegral_congr_fun measurableSet_Ioi fun b _ => ?_
  rw [show a + -x - b = -(b + x - a) by ring, abs_neg]
  ring

/-- The double integral of the Brownian covariance is `φ(|τ|)`. -/
lemma integral_integral_cov (hd : 3 ≤ d) (τ : ℝ) :
    ∫ v in Ioi (0 : ℝ), qd d v * ∫ u in Ioi (0 : ℝ), qd d u * ((|τ - v + u| + |-τ - v + u| - 2 * |u - v|) / 2) =
      phiMA d |τ| := by
  have hinner : ∀ v : ℝ, ∫ u in Ioi (0 : ℝ), qd d u * ((|τ - v + u| + |-τ - v + u| - 2 * |u - v|) / 2) =
      (1 / 2) * maE d (v + -τ) + (1 / 2) * maE d (v + τ) - maE d (v + 0) := fun v => by
    have i1 := integrableOn_qd_mul_abs_sub (d := d) hd (v + -τ)
    have i2 := integrableOn_qd_mul_abs_sub (d := d) hd (v + τ)
    have i3 := integrableOn_qd_mul_abs_sub (d := d) hd (v + 0)
    have hpt : ∀ u ∈ Ioi (0 : ℝ), qd d u * ((|τ - v + u| + |-τ - v + u| - 2 * |u - v|) / 2) =
        (1 / 2) * (qd d u * |v + -τ - u|) + (1 / 2) * (qd d u * |v + τ - u|) - qd d u * |v + 0 - u| :=
      fun u _ => by
        rw [show τ - v + u = -(v + -τ - u) by ring, abs_neg, show -τ - v + u = -(v + τ - u) by ring, abs_neg,
          show u - v = -(v + 0 - u) by ring, abs_neg]
        ring
    have i12 : Integrable (fun u => (1 / 2 : ℝ) * (qd d u * |v + -τ - u|) + (1 / 2) * (qd d u * |v + τ - u|))
        (volume.restrict (Ioi (0 : ℝ))) := (i1.const_mul _).add (i2.const_mul _)
    rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_sub i12 i3,
      integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul]
    rfl
  have i1 := integrableOn_qd_mul_maE_add (d := d) hd (-τ)
  have i2 := integrableOn_qd_mul_maE_add (d := d) hd τ
  have i3 := integrableOn_qd_mul_maE_add (d := d) hd 0
  have hpt : ∀ v ∈ Ioi (0 : ℝ), qd d v * ((1 / 2) * maE d (v + -τ) + (1 / 2) * maE d (v + τ) - maE d (v + 0)) =
      (1 / 2) * (qd d v * maE d (v + -τ)) + (1 / 2) * (qd d v * maE d (v + τ)) - qd d v * maE d (v + 0) :=
    fun v _ => by ring
  simp_rw [hinner]
  have i12 : Integrable (fun v => (1 / 2 : ℝ) * (qd d v * maE d (v + -τ)) + (1 / 2) * (qd d v * maE d (v + τ)))
      (volume.restrict (Ioi (0 : ℝ))) := (i1.const_mul _).add (i2.const_mul _)
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_sub i12 i3,
    integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul, phiMA_eq_sub hd]
  change (1 / 2) * maEE d (-τ) + (1 / 2) * maEE d τ - maEE d 0 = maEE d |τ| - maEE d 0
  rw [maEE_neg hd]
  rcases abs_cases τ with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  · ring
  · rw [maEE_neg hd]; ring

/-- **The variance of the moving average**: `Var(S_t - S_s) = φ(|t - s|)`. -/
theorem variance_Sd_sub (hd : 3 ≤ d) (hB : IsBMPath B P) (t s : ℝ) :
    Var[fun ω => Sd d (B ω) t - Sd d (B ω) s; P] = phiMA d |t - s| := by
  have := hB.isProbabilityMeasure
  have hG := isGaussianProcess_Sd hd hB
  set D : Ω → ℝ := fun ω => Sd d (B ω) t - Sd d (B ω) s with hD
  have hDm : Measurable D := ((measurable_Sd_eval d t).comp hB.measurable).sub
    ((measurable_Sd_eval d s).comp hB.measurable)
  have hDL : MemLp D 2 P := (hG.hasGaussianLaw_eval t).memLp_two.sub (hG.hasGaussianLaw_eval s).memLp_two
  have hD0 : ∫ ω, D ω ∂P = 0 := by
    rw [hD, integral_sub ((hG.hasGaussianLaw_eval t).memLp_two.integrable one_le_two)
      ((hG.hasGaussianLaw_eval s).memLp_two.integrable one_le_two), integral_Sd hd hB, integral_Sd hd hB, sub_zero]
  -- `D` is the integral of the increments, a.s.
  have hDI : ∀ᵐ ω ∂P, D ω = ∫ u in Ioi (0 : ℝ), qd d u * (B ω (t - u) - B ω (s - u)) := by
    filter_upwards [hB.ae_polyGrowth] with ω hω
    simp only [hD]
    rw [Sd_eq_sub hd (B ω).continuous hω, Sd_eq_sub hd (B ω).continuous hω, sub_sub_sub_cancel_right,
      ← integral_sub (integrableOn_qd_mul_path hd (B ω).continuous hω t)
        (integrableOn_qd_mul_path hd (B ω).continuous hω s)]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    ring
  rw [variance_of_integral_eq_zero hDm.aemeasurable hD0]
  have h1 : ∫ ω, D ω ^ 2 ∂P = ∫ ω, D ω * (∫ u in Ioi (0 : ℝ), qd d u * (B ω (t - u) - B ω (s - u))) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hDI] with ω hω
    rw [sq, ← hω]
  rw [h1, integral_mul_integral_incr hd hB hDL hDm t s]
  have hX : ∀ v : ℝ, ∫ ω, D ω * (B ω (t - v) - B ω (s - v)) ∂P =
      ∫ u in Ioi (0 : ℝ), qd d u * ((|t - s - v + u| + |-(t - s) - v + u| - 2 * |u - v|) / 2) := fun v => by
    have hXm : Measurable fun ω => B ω (t - v) - B ω (s - v) :=
      (hB.measurable_eval _).sub (hB.measurable_eval _)
    have h2 : ∫ ω, D ω * (B ω (t - v) - B ω (s - v)) ∂P =
        ∫ ω, (B ω (t - v) - B ω (s - v)) * (∫ u in Ioi (0 : ℝ), qd d u * (B ω (t - u) - B ω (s - u))) ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hDI] with ω hω
      rw [hω, mul_comm]
    rw [h2, integral_mul_integral_incr hd hB (hB.memLp_incr _ _) hXm t s]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    rw [hB.integral_incr_mul]
    have e1 : t - v - (s - u) = t - s - v + u := by ring
    have e2 : s - v - (t - u) = -(t - s) - v + u := by ring
    have e3 : t - v - (t - u) = u - v := by ring
    have e4 : s - v - (s - u) = u - v := by ring
    rw [e1, e2, e3, e4]
    congr 2
    ring
  simp_rw [hX]
  exact integral_integral_cov hd (t - s)

/-- The value at `0`. -/
lemma Sd_zero_eq (t : ℝ) (hB : IsBMPath B P) (hd : 3 ≤ d) :
    Var[fun ω => Sd d (B ω) t; P] = phiMA d |t| := by
  have := variance_Sd_sub hd hB t 0
  simpa [Sd_zero] using this

end GMCTilings
