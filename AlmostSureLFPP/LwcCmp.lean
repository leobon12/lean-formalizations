import AlmostSureLFPP.LwcLaw
import AlmostSureLFPP.FatMain
import NonposCharge.Proofs.S02IndLocal

/-!
# Step C5 (`Lwc`), part 5: the comparison `Cmp` for the sharp cutoff (`d ≥ 3`) and for a second mollifier (`d = 2`)

`cmp_sharp`: for `d ≥ 3` and every `ϱ` there are `K`, `L`, `σ` such that `Cmp W' none L ϱ σ` for every white noise world with the kernel `K`. `cmp_mol`: field worlds with a mollifier `κ`, `|ϱ̂(t)| ≤ κ̂(2^{-L}t)`.
The cutoffs tend to `h` as distributions: for the sharp cutoff the difference is `W(fineVector K 2^{-v} φ)`, whose variance tends to `0` (`tendsto_fine`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set PositiveQMetric NonposCharge AlmostSureLFPP.Skel
open HigherDimLQGMetric (IsNormalizedLGF ofCont addFun)
open HigherDimLFPP.DGZ (cbox)

namespace AlmostSureLFPP.Lwc
variable {d : ℕ}

theorem dep_inv (v : ℝ) : ((dep v).1)⁻¹ = (2 : ℝ) ^ v := by change ((2 : ℝ) ^ (-v))⁻¹ = _; rw [Real.rpow_neg two_pos.le, inv_inv]

theorem dep_add (v : ℝ) (L : ℕ) : (dep (v + L)).1 = (dep v).1 * ((2 : ℝ) ^ L)⁻¹ := by
  change (2 : ℝ) ^ (-(v + L)) = (2 : ℝ) ^ (-v) * _
  rw [neg_add, Real.rpow_add two_pos, Real.rpow_neg two_pos.le (L : ℝ), Real.rpow_natCast]

/-- the law part of `Cmp`, from the densities -/
theorem law_of_spec (hd : 1 ≤ d) {c : ℝ} (hc : ∀ φ : HigherDimLQGMetric.TestRd0 d, HigherDimLQGMetric.logCovRd φ.1 φ.1 = c * ∫ ζ : Space d, ‖ζ‖ ^ (-(d : ℝ)) * ‖FourierTransform.fourier (fun x : Space d => (φ.1 x : ℂ)) ζ‖ ^ 2)
    {ϱ : Mollifier d} {s : Space d → ℝ} (hsi : ∀ w, Integrable fun ζ => osc w ζ * s ζ) (hs : IsSpec fun ζ => s ζ - mY c ϱ 1 ζ)
    {Ω₂ : Type} [MeasurableSpace Ω₂] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂] {N : Ω₂ → C(Space d, ℝ)} (hN : IsCGauss P₂ N) (hS : HasSpec P₂ N fun ζ => s ζ - mY c ϱ 1 ζ)
    {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → C(Space d, ℝ)} {v : ℝ} (hZ : Incr P' Z fun z => incV s (((dep v).1)⁻¹ • z))
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Distribution d) (hh : IsNormalizedLGF h P) :
    P'.map (fun ω => pin0 (Z ω)) = (P.prod P₂).map fun p => pin0 (mollifiedField ϱ (dep v) (h p.1) + dil ((2 : ℝ) ^ v) (N p.2)) := by
  refine Incr.law hZ (Incr.add (incr_mollify hc hh ϱ (dep v).2 (mul_one _).symm) (incr_noise hs hN hS _) fun z => ?_)
  rw [dep_inv, incV, incV, incV, ← integral_add (integrable_osc_mY hd c ϱ one_pos _) (((hsi _).sub (integrable_osc_mY hd c ϱ one_pos ((2 : ℝ) ^ v • z))).congr (ae_of_all _ fun ζ => (mul_sub _ _ _).symm))]
  exact integral_congr_ae (ae_of_all _ fun ζ => by ring)

/-! ### A second mollifier -/

/-- convergence as distributions of convolutions, in probability -/
theorem pair_field {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Distribution d} (hm : Measurable h) (κ : Mollifier d) (φ : Test d) {w : ℕ → ℝ} (hw : Tendsto w atTop atTop) :
    TendstoInMeasure P (fun n ω => ∫ x, φ x * mollifiedField κ (dep (w n)) (h ω) x) atTop fun ω => h ω φ := by
  refine tendstoInMeasure_of_tendsto_ae (fun n => ?_) (ae_of_all _ fun ω => tendsto_pair κ (h ω) φ (tendsto_dep hw))
  have h1 : Measurable fun p : Ω × Space d => φ p.2 * mollifiedField κ (dep (w n)) (h p.1) p.2 :=
    (φ.continuous.measurable.comp measurable_snd).mul (measurable_uncurry_eval ((measurable_mollifiedField κ _).comp hm))
  exact h1.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable

theorem cmp_mol [NeZero d] (hd : 2 ≤ d) (ϱ κ : Mollifier d) (L : ℕ) (hκ : ∀ t : Space d, |cosT ϱ.1 t| ≤ cosT κ.1 (((2 : ℝ) ^ L)⁻¹ • t)) :
    ∃ σ : ℝ, ∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P'] (W' : World (d := d) P'), W'.ker = none → Cmp W' (some κ) L ϱ σ := by
  obtain ⟨c, hc0, hc, _⟩ := exists_const d (by omega)
  have hr : (0 : ℝ) < ((2 : ℝ) ^ L)⁻¹ := by positivity
  have hs := isSpec_mol hd hc0 ϱ κ hr hκ
  obtain ⟨Ω₂, m₂, P₂, i₂, N, hN, hS⟩ := Spc.exists_field hs
  refine ⟨_, fun {Ω'} _ P' _ W' hk => ⟨Ω₂, m₂, P₂, i₂, N, micro_of_spec hs hN hS, fun v _ Ω _ P _ h hh => ?_, ?_⟩⟩
  · cases W' with
    | field h' hh' => exact law_of_spec (by omega) hc (integrable_osc_mY (by omega) c κ hr) hs hN hS (incr_mollify hc hh' κ (dep v).2 (dep_add v L)) P h hh
    | noise => exact absurd hk (by simp [World.ker])
  · cases W' with
    | field h' hh' => exact ⟨fun ε => (measurable_mollifiedField κ ε).comp hh'.1.measurable, fun φ w hw => pair_field hh'.1.measurable κ φ hw⟩
    | noise => exact absurd hk (by simp [World.ker])

/-! ### The sharp cutoff -/

/-- the variance of the scales `< b` in a pairing tends to `0` -/
theorem tendsto_fine [NeZero d] (K : NoiseKernel d) (φ : Test d) {b : ℕ → Scale} (hb : Tendsto (fun n => (b n).1) atTop (𝓝 0)) : Tendsto (fun n => ‖fineVector K (b n) φ‖ ^ 2) atTop (𝓝 0) := by
  have h0 : ∀ n, ‖fineVector K (b n) φ‖ ^ 2 = ∫ p, KernelBand.wnsFn K (Ioo 0 (b n).1) φ p ^ 2 := fun n => by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(KernelBand.memLp_wnsFn_fine K (b n).2 φ).coeFn_toLp] with p hp
    rw [fineVector, hp]
    simp only [RCLike.inner_apply, conj_trivial]; ring
  simp only [h0]
  have h1 := (KernelBand.memLp_wnsFn_fine K one_pos φ).integrable_sq
  suffices key : ∀ x : ℝ, x = ∫ _ : ℝ × Space d, (0 : ℝ) → Tendsto (fun n => ∫ p, KernelBand.wnsFn K (Ioo 0 (b n).1) φ p ^ 2) atTop (𝓝 x) from key 0 (integral_zero _ _).symm
  intro x hx
  rw [hx]
  refine tendsto_integral_filter_of_dominated_convergence (μ := volume) (f := fun _ => (0 : ℝ)) _ (Eventually.of_forall fun n => (KernelBand.memLp_wnsFn_fine K (b n).2 φ).integrable_sq.1) ?_ h1 (ae_of_all _ fun p => ?_)
  · filter_upwards [hb.eventually (gt_mem_nhds one_pos)] with n hn
    refine ae_of_all _ fun p => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simp only [KernelBand.wnsFn, indicator_apply]
    by_cases h2 : p.1 ∈ Ioo 0 (b n).1
    · rw [ite_eq_left h2, ite_eq_left (show p.1 ∈ Ioo (0 : ℝ) 1 from ⟨h2.1, h2.2.trans hn⟩)]
    · rw [ite_eq_right h2]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; exact sq_nonneg (_ : ℝ)
  · refine tendsto_const_nhds.congr' ?_
    by_cases hp : 0 < p.1
    · filter_upwards [hb.eventually (gt_mem_nhds hp)] with n hn
      simp only [KernelBand.wnsFn, indicator_apply]
      rw [ite_eq_right fun h => absurd h.2 (not_lt.2 hn.le)]; simp
    · refine Eventually.of_forall fun n => ?_
      simp only [KernelBand.wnsFn, indicator_apply]
      rw [ite_eq_right fun h => hp h.1]; simp

theorem measurable_hcut {K : NoiseKernel d} [NeZero d] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) (ε : ℝ) : Measurable (S.hcut .sphere ε) := by
  refine ContinuousMap.measurable_iff_eval.2 fun x => ?_
  exact ((ContinuousMap.measurable_iff_eval.1 (S.measurable_sharp _)) x).add ((ContinuousMap.measurable_iff_eval.1 (S.measurable_Gp .sphere)) x)

theorem pair_sharp [NeZero d] {K : NoiseKernel d} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (S : Setup K P) (φ : Test d) {w : ℕ → ℝ} (hw : Tendsto w atTop atTop) :
    TendstoInMeasure P (fun n ω => ∫ x, φ x * S.hcut .sphere (dep (w n)).1 ω x) atTop fun ω => S.hp .sphere ω φ := by
  have hφ : ∀ f : C(Space d, ℝ), Integrable fun x => φ x * f x := fun f => (φ.continuous.mul f.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_right
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hb := tendsto_dep hw
  have h0 : Tendsto (fun n => ENNReal.ofReal ((ε ^ 2)⁻¹ * ‖fineVector K (Proofs.scaleOf (w n)) φ‖ ^ 2)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal ((tendsto_fine K φ (b := fun n => Proofs.scaleOf (w n)) hb).const_mul (ε ^ 2)⁻¹)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hw.eventually (eventually_ge_atTop 0)] with n hn
  have h1 := Proofs.fineBelow_ae_eq S ⟨w n, hn⟩ φ
  have h2 : {ω | ε ≤ ‖(∫ x, φ x * S.hcut .sphere (dep (w n)).1 ω x) - S.hp .sphere ω φ‖} =ᵐ[P] {ω | ε ^ 2 ≤ S.W (fineVector K (Proofs.scaleOf (w n)) φ) ω ^ 2} := by
    filter_upwards [h1] with ω hω
    have e : (∫ x, φ x * S.hcut .sphere (dep (w n)).1 ω x) - S.hp .sphere ω φ = -S.W (fineVector K (Proofs.scaleOf (w n)) φ) ω := by
      have hc : cutT (dep (w n)).1 = ⟨w n, hn⟩ := cutT_two_rpow ⟨w n, hn⟩
      have e1 : ∀ x, φ x * S.hcut .sphere (dep (w n)).1 ω x = φ x * S.sharp ⟨w n, hn⟩ ω x + φ x * S.Gp .sphere ω x := fun x => by
        rw [Setup.hcut, hc, ContinuousMap.add_apply, mul_add]
      have e2 : S.hp .sphere ω φ = S.Hfine ω φ + ∫ x, φ x * S.Gp .sphere ω x := HigherDimLQGMetric.addFun_apply _ _ _
      have e3 : fineBelow (S.Hfine ω) (S.sharp ⟨w n, hn⟩ ω) φ = S.Hfine ω φ - ∫ x, φ x * S.sharp ⟨w n, hn⟩ ω x := by
        rw [← HigherDimLQGMetric.ofCont_apply]; rfl
      change fineBelow (S.Hfine ω) (S.sharp ⟨w n, hn⟩ ω) φ = S.W (fineVector K (Proofs.scaleOf (w n)) φ) ω at hω
      simp only [e1]
      rw [integral_add (hφ _) (hφ _), e2, ← hω, e3]; ring
    refine propext ?_
    rw [e, norm_neg, Real.norm_eq_abs, ← sq_abs (S.W _ ω), sq_le_sq₀ hε.le (abs_nonneg _)]
  rw [measure_congr h2]
  have hL := S.whiteNoise.memLp (fineVector K (Proofs.scaleOf (w n)) φ) 2 ENNReal.ofNat_ne_top
  have h3 := mul_meas_ge_le_integral_of_nonneg (μ := P) (f := fun ω => S.W (fineVector K (Proofs.scaleOf (w n)) φ) ω ^ 2) (Eventually.of_forall fun ω => sq_nonneg _) hL.integrable_sq (ε ^ 2)
  have h4 := S.whiteNoise.cov_eq (fineVector K (Proofs.scaleOf (w n)) φ) (fineVector K (Proofs.scaleOf (w n)) φ)
  rw [covariance_eq_sub hL hL, S.whiteNoise.integral_eq_zero, zero_mul, sub_zero, real_inner_self_eq_norm_sq] at h4
  have h5 : ∫ ω, S.W (fineVector K (Proofs.scaleOf (w n)) φ) ω ^ 2 ∂P = ‖fineVector K (Proofs.scaleOf (w n)) φ‖ ^ 2 := by
    rw [← h4]; exact integral_congr_ae (ae_of_all _ fun ω => by simp only [Pi.mul_apply]; ring)
  rw [h5] at h3
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_inv_mul_iff₀ (by positivity)]
  exact h3

theorem cmp_sharp [NeZero d] (h3 : 3 ≤ d) (ϱ : Mollifier d) :
    ∃ (K : NoiseKernel d) (L : ℕ) (σ : ℝ), ∀ {Ω' : Type} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P'] (W' : World (d := d) P'), W'.ker = some K → Cmp W' none L ϱ σ := by
  obtain ⟨c, hc0, hc, hK⟩ := exists_const d (by omega)
  obtain ⟨K, L, hs⟩ := exists_kernel h3 hc0 (hK h3) ϱ
  obtain ⟨Ω₂, m₂, P₂, i₂, N, hN, hS⟩ := Spc.exists_field hs
  have hr : (0 : ℝ) < ((2 : ℝ) ^ L)⁻¹ := by positivity
  refine ⟨K, L, _, fun {Ω'} _ P' _ W' hk => ⟨Ω₂, m₂, P₂, i₂, N, micro_of_spec hs hN hS, fun v hv Ω _ P _ h hh => ?_, ?_⟩⟩
  · cases W' with
    | field => exact absurd hk (by simp [World.ker])
    | noise hd K' S hS' =>
      obtain rfl : K' = K := by simpa [World.ker] using hk
      exact law_of_spec (by omega) hc (fun w => (incV_mZ (by omega) K' hr w).1) hs hN hS (incr_sharp (by omega) S (measurable_hcut S) (by positivity : 0 < v + L) (dep v).2 hr (dep_add v L)) P h hh
  · cases W' with
    | field => exact absurd hk (by simp [World.ker])
    | noise hd K' S hS' => exact ⟨fun ε => measurable_hcut S ε.1, fun φ w hw => pair_sharp S φ hw⟩

end AlmostSureLFPP.Lwc
