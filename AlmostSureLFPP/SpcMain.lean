import AlmostSureLFPP.SpcVec
import NonposCharge.Proofs.S15Tra

/-!
# Step J8: one Gaussian field from a spectral density

`main : Skel.StJ8 d`. (a) `exists_field`: a continuous version of `x ↦ W(u_x)`. (c) `law_unique`: the finite-dimensional laws are determined by the covariance, and the evaluations generate the σ-algebra of `C(ℝ^d)`.
(b) `sup_le`: by (c) it is enough to treat the field of (a); there `NonposCharge.Proofs.exists_sup_tail` gives a Gaussian tail for `N/m`, `m² ≥ ∫(1+|ζ|)² s`, with constants of `d`, `R` only; sum over the levels `n = 0, 1, …`, and `m ↓ √M`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric NonposCharge
open AlmostSureLFPP.Skel
open HigherDimLFPP.DGZ (cbox)
open scoped ENNReal NNReal

namespace AlmostSureLFPP.Spc

variable {d : ℕ} {s : Space d → ℝ}

/-! ### The law is determined by the covariance -/

theorem measurable_eval {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → C(Space d, ℝ)} (h : IsCGauss P N) (x : Space d) : Measurable fun ω => N ω x :=
  ContinuousMap.measurable_iff_eval.1 h.measurable x

theorem memLp_eval {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → C(Space d, ℝ)} (h : IsCGauss P N) (x : Space d) : MemLp (fun ω => N ω x) 2 P :=
  (h.gaussian.hasGaussianLaw_eval x).memLp_two

/-- **J8(c)** -/
theorem law_unique {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {N : Ω → C(Space d, ℝ)} {N' : Ω' → C(Space d, ℝ)} (h : IsCGauss P N) (h' : IsCGauss P' N') (hc : ∀ x y, ∫ ω, N ω x * N ω y ∂P = ∫ ω, N' ω x * N' ω y ∂P') :
    P.map N = P'.map N' := by
  refine NonposCharge.Proofs.map_eq_of_map_comp_eq h.measurable h'.measurable (E := fun (f : C(Space d, ℝ)) (x : Space d) => f x)
    (measurable_pi_iff.2 fun x => ContinuousMap.measurable_iff_eval.1 measurable_id x) ?_ ?_
  · rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    refine iSup_le fun x => ?_
    rintro _ ⟨T, hT, rfl⟩
    exact ⟨(fun g : Space d → ℝ => g x) ⁻¹' T, measurable_pi_apply x hT, rfl⟩
  · refine LQGMetric.WhiteNoise.map_eq_of_forall_finset' (X := fun x ω => N ω x) (X' := fun x ω => N' ω x)
      (measurable_pi_iff.2 fun x => measurable_eval h x).aemeasurable (measurable_pi_iff.2 fun x => measurable_eval h' x).aemeasurable fun I => ?_
    refine QuantumZipper.WedgeRes.map_eq_of_gaussian_vec (ι := I) (U := fun i ω => N ω i) (V := fun i ω => N' ω i)
      (h.gaussian.hasGaussianLaw I) (h'.gaussian.hasGaussianLaw I) (fun i => measurable_eval h i) (fun i => measurable_eval h' i)
      (fun i => memLp_eval h i) (fun i => memLp_eval h' i) (fun i => h.centered i) (fun i => h'.centered i) fun i j => ?_
    rw [covariance_eq_sub (memLp_eval h i) (memLp_eval h j), covariance_eq_sub (memLp_eval h' i) (memLp_eval h' j), h.centered, h'.centered, h.centered, h'.centered]
    simpa using hc i j

/-! ### The field -/

/-- a continuous version of `x ↦ W(u_x)` -/
theorem exists_version {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (hs : IsSpec s) :
    ∃ N : Ω → C(Space d, ℝ), Measurable N ∧ ∀ x, (fun ω => N ω x) =ᵐ[P] W (vec hs x) := by
  obtain ⟨Y, hYc, hYm, hY⟩ := NonposCharge.Proofs.exists_version_of_lipschitz hW (fun q : Fin d → ℝ => vec hs (WithLp.toLp 2 q)) fun R =>
    ⟨2 * Real.pi * √(mass s) * √(d : ℝ), by positivity, fun q q' _ _ => by
      refine (norm_vec_sub_le hs (Real.sqrt_nonneg _) (Real.sq_sqrt (mass_nonneg hs)).ge _ _).trans ?_
      rw [← WithLp.toLp_sub, mul_assoc _ (√(d : ℝ))]
      exact mul_le_mul_of_nonneg_left (norm_toLp_le_sqrt_dim_mul_norm _) (by positivity)⟩
  refine ⟨fun ω => ⟨fun x => Y (WithLp.ofLp x) ω, (hYc ω).comp (PiLp.continuous_ofLp 2 _)⟩, ContinuousMap.measurable_iff_eval.2 fun x => hYm _, fun x => ?_⟩
  simpa using hY (WithLp.ofLp x)

/-- every such version has the spectral density `s` -/
theorem version_spec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WhiteNoiseIndex d → Ω → ℝ} (hW : IsWhiteNoise P W) (hs : IsSpec s)
    {N : Ω → C(Space d, ℝ)} (hm : Measurable N) (hN : ∀ x, (fun ω => N ω x) =ᵐ[P] W (vec hs x)) : IsCGauss P N ∧ HasSpec P N s := by
  have := hW.isProbabilityMeasure
  refine ⟨⟨hm, (hW.isGaussianProcess_comp (vec hs)).congr fun x => (hN x).symm, fun x => (integral_congr_ae (hN x)).trans (hW.integral_eq_zero _)⟩, fun x y => ?_⟩
  have h1 := hW.cov_eq (vec hs x) (vec hs y)
  rw [covariance_eq_sub (hW.memLp _ 2 ENNReal.ofNat_ne_top) (hW.memLp _ 2 ENNReal.ofNat_ne_top), hW.integral_eq_zero, zero_mul, sub_zero, inner_vec] at h1
  rw [← h1]
  refine integral_congr_ae ?_
  filter_upwards [hN x, hN y] with ω h2 h3
  simp only [h2, h3, Pi.mul_apply]

/-- **J8(a)**, on the space of the white noise -/
theorem exists_field (hs : IsSpec s) : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (N : Ω → C(Space d, ℝ)), IsCGauss P N ∧ HasSpec P N s := by
  obtain ⟨W, hW⟩ := HigherDimLFPP.exists_isWhiteNoise d
  obtain ⟨N, hm, hN⟩ := exists_version hW hs
  exact ⟨_, _, _, hW.isProbabilityMeasure, N, version_spec hW hs hm hN⟩

/-! ### The supremum -/

/-- `sup_{Q_R} |f|` -/
def supQ (R : ℝ) (f : C(Space d, ℝ)) : ℝ≥0∞ := ⨆ x ∈ cbox (0 : Space d) R, ENNReal.ofReal |f x|

theorem measurable_supQ (R : ℝ) : Measurable (supQ (d := d) R) := by
  refine LowerSemicontinuous.measurable (lowerSemicontinuous_iSup fun x => lowerSemicontinuous_iSup fun _ => Continuous.lowerSemicontinuous ?_)
  exact ENNReal.continuous_ofReal.comp (continuous_abs.comp (continuous_eval_const x))

theorem supQ_mono {R R' : ℝ} (h : R ≤ R') (f : C(Space d, ℝ)) : supQ R f ≤ supQ R' f :=
  biSup_mono fun _ hx i => (hx i).trans h

/-- a number is at most the number of the integers `n ≥ 0` below it -/
theorem le_tsum_ind (a : ℝ≥0∞) : a ≤ ∑' n : ℕ, if (n : ℝ≥0∞) < a then 1 else 0 := by
  refine le_of_forall_lt fun b hb => ?_
  have hbt : b ≠ ∞ := (hb.trans_le le_top).ne
  obtain ⟨n, hn, hn'⟩ : ∃ n : ℕ, b < n + 1 ∧ (n : ℝ≥0∞) ≤ b := by
    lift b to ℝ≥0 using hbt
    exact ⟨⌊b⌋₊, by exact_mod_cast Nat.lt_floor_add_one b, by exact_mod_cast Nat.floor_le (zero_le (a := b))⟩
  refine hn.trans_le (le_trans ?_ (ENNReal.sum_le_tsum (Finset.range (n + 1))))
  rw [Finset.sum_congr rfl fun k hk => ite_eq_left (lt_of_le_of_lt (le_trans (by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) hn') hb)]
  simp

theorem lintegral_le_tsum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {F : Ω → ℝ≥0∞} (hF : Measurable F) : ∫⁻ ω, F ω ∂P ≤ ∑' n : ℕ, P {ω | (n : ℝ≥0∞) < F ω} := by
  have hm : ∀ n : ℕ, MeasurableSet {ω | (n : ℝ≥0∞) < F ω} := fun n => measurableSet_lt measurable_const hF
  calc ∫⁻ ω, F ω ∂P ≤ ∫⁻ ω, ∑' n : ℕ, {ω | (n : ℝ≥0∞) < F ω}.indicator 1 ω ∂P := lintegral_mono fun ω => by
        simpa only [indicator_apply, Set.mem_ofPred_eq, Pi.one_apply] using le_tsum_ind (F ω)
    _ = _ := by
        rw [lintegral_tsum fun n => (measurable_one.indicator (hm n)).aemeasurable]
        exact tsum_congr fun n => lintegral_indicator_one (hm n)

theorem summable_gauss {c : ℝ} (hc : 0 < c) (C : ℝ) : Summable fun n : ℕ => C * Real.exp (-c * (n : ℝ) ^ 2) := by
  refine Summable.mul_left C (Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) (fun n => ?_)
    (summable_geometric_of_lt_one (Real.exp_pos (-c)).le (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith))))
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  have : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
  nlinarith

/-- **J8(b)** for `m² ≥ ∫(1+|ζ|)² s`, `m > 0` -/
theorem sup_le (d : ℕ) (R : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ {s : Space d → ℝ}, IsSpec s → ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → C(Space d, ℝ)},
    IsCGauss P N → HasSpec P N s → ∀ m : ℝ, 0 < m → mass s ≤ m ^ 2 → ∫⁻ ω, supQ R (N ω) ∂P ≤ ENNReal.ofReal (C * m) := by
  obtain ⟨c, C, hc, hC, H⟩ := NonposCharge.Proofs.exists_sup_tail d Real.two_pi_pos (abs_nonneg R)
  have hsum := summable_gauss hc C
  refine ⟨∑' n : ℕ, C * Real.exp (-c * (n : ℝ) ^ 2), hsum.tsum_pos (fun n => by positivity) 0 (by positivity), ?_⟩
  intro s hs Ω _ P _ N hN hsp m hm hM
  obtain ⟨W, hW⟩ := HigherDimLFPP.exists_isWhiteNoise d
  have := hW.isProbabilityMeasure
  obtain ⟨N', hm', hN'⟩ := exists_version hW hs
  obtain ⟨hG, hS⟩ := version_spec hW hs hm' hN'
  have hlaw := law_unique hN hG fun x y => (hsp x y).trans (hS x y).symm
  rw [← lintegral_map (measurable_supQ R) hN.measurable, hlaw, lintegral_map (measurable_supQ R) hm']
  have hmi : 0 < m⁻¹ := inv_pos.2 hm
  -- the tail of `N'/m`
  have hT : ∀ n : ℕ, LQGDimension.ExistAsm.stdP {ω | (n : ℝ≥0∞) < supQ R (m⁻¹ • N' ω)} ≤ ENNReal.ofReal (C * Real.exp (-c * (n : ℝ) ^ 2)) := fun n => by
    refine (measure_mono fun ω hω => ?_).trans (H hW (fun x => m⁻¹ • vec hs x) (fun x ω => (m⁻¹ • N' ω) x) (fun ω => (m⁻¹ • N' ω).continuous) (fun x => ?_)
      (fun x _ y _ => ?_) ?_ n (Nat.cast_nonneg n))
    · obtain ⟨x, hx⟩ := lt_iSup_iff.1 (Set.mem_ofPred_eq ▸ hω)
      obtain ⟨hxQ, hx⟩ := lt_iSup_iff.1 hx
      refine ⟨x, fun i => (hxQ i).trans (le_abs_self R), ?_⟩
      rw [← ENNReal.ofReal_natCast] at hx
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Nat.cast_nonneg n)).1 hx
    · filter_upwards [hN' x, hW.smul_ae m⁻¹ (vec hs x)] with ω h1 h2
      rw [h2, ← h1]; rfl
    · rw [← smul_sub, norm_smul, Real.norm_of_nonneg hmi.le]
      calc _ ≤ m⁻¹ * (2 * Real.pi * m * ‖x - y‖) := mul_le_mul_of_nonneg_left (norm_vec_sub_le hs hm.le hM x y) hmi.le
        _ = _ := by field_simp
    · rw [norm_smul, Real.norm_of_nonneg hmi.le]
      calc _ ≤ m⁻¹ * (2 * Real.pi * m) := mul_le_mul_of_nonneg_left (norm_vec_le hs hm.le hM 0) hmi.le
        _ = _ := by field_simp
  have hscale : ∀ ω, supQ R (N' ω) = ENNReal.ofReal m * supQ R (m⁻¹ • N' ω) := fun ω => by
    simp only [supQ, ENNReal.mul_iSup]
    refine iSup_congr fun x => iSup_congr fun _ => ?_
    rw [← ENNReal.ofReal_mul hm.le]
    congr 1
    rw [ContinuousMap.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hmi, mul_inv_cancel_left₀ hm.ne']
  have hmeas : Measurable fun ω => supQ R (m⁻¹ • N' ω) :=
    (measurable_supQ R).comp (ContinuousMap.measurable_iff_eval.2 fun x => (measurable_eval hG x).const_mul m⁻¹)
  simp only [hscale]
  rw [lintegral_const_mul _ hmeas, mul_comm _ m, ENNReal.ofReal_mul hm.le]
  gcongr
  refine (lintegral_le_tsum hmeas).trans ((ENNReal.tsum_le_tsum hT).trans_eq ?_)
  exact (ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum).symm

/-- **J8(b)** -/
theorem sup_le_sqrt (d : ℕ) (R : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ {s : Space d → ℝ}, IsSpec s → ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → C(Space d, ℝ)},
    IsCGauss P N → HasSpec P N s → ∫⁻ ω, supQ R (N ω) ∂P ≤ ENNReal.ofReal (C * √(mass s)) := by
  obtain ⟨C, hC, H⟩ := sup_le d R
  refine ⟨C, hC, fun {s} hs {Ω} _ {P} _ {N} hN hsp => ?_⟩
  have hlim : Tendsto (fun m : ℝ => ENNReal.ofReal (C * m)) (𝓝[>] √(mass s)) (𝓝 (ENNReal.ofReal (C * √(mass s)))) :=
    ((ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)).tendsto _).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun m (hm : √(mass s) < m) => ?_)
  refine H hs hN hsp m ((Real.sqrt_nonneg _).trans_lt hm) ?_
  rw [← Real.sq_sqrt (mass_nonneg hs)]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hm.le 2

/-- **Step J8.** -/
theorem main (d : ℕ) : StJ8 d := fun _ => by
  refine ⟨fun s hs => exists_field hs, fun R => ?_, fun P P' _ _ N N' h h' hc => law_unique h h' hc⟩
  obtain ⟨C, hC, H⟩ := sup_le_sqrt d R
  exact ⟨C, hC, fun s hs {Ω} _ P _ N hN hsp => H hs hN hsp⟩

end AlmostSureLFPP.Spc
