import NonposCharge.Proofs.S13HmeC

/-!
# Proposition 13.4 (`prop:hmeas`), fourth part: `limit_data`
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Hme13
open S10Loc S10Lim Glo12

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ}

/-- The law of the noise of a setup on the space of noises with the coordinates as noise. -/
theorem map_noise_eq {γ : Measure (Noise d)} (S : Setup K γ) (hW : S.W = fun v w => w v) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S' : Setup K P) :
    P.map (fun ω v => S'.W v ω) = γ := by
  have h : noiseLaw S' = noiseLaw S := S10Scl.noiseLaw_eq S S'
  have h1 : noiseLaw S = γ := by
    rw [noiseLaw, hW]; exact Measure.map_id
  exact h.trans h1

/-- A property of `h` which holds for a setup on the space of noises holds for the law of `h`. -/
theorem ae_law_of_ae (hd : 3 ≤ d) {γ : Measure (Noise d)} (S : Setup K γ) (hW : S.W = fun v w => w v) {A : Set (Distribution d)}
    (h : ∀ᵐ w ∂γ, S.h w ∈ A) : ∀ᵐ q ∂(γ.map S.h), q ∈ A := by
  have := S.isProbabilityMeasure
  refine ae_mem_of_noise hd (K := K) A (fun {Ω _ P} S' => ?_) S (γ.map S.h) id measurable_id Measure.map_id
  have hT := measurable_noise S'
  have hP := map_noise_eq S hW S'
  have h' : ∀ᵐ w ∂(P.map fun ω v => S'.W v ω), S.h w ∈ A := by rw [hP]; exact h
  filter_upwards [ae_of_ae_map hT.aemeasurable h', ae_transfer hT S' S hP fun f ω => by rw [hW]] with ω h1 h2
  rw [← h2.2]; exact h1

theorem limit_data (hd : 3 ≤ d) (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {Dinf : Noise d → ExtMetric (Space d)} (hD : IsLocalLimitMetric K ξ Dinf)
    {γ : Measure (Noise d)} (S : Setup K γ) (hW : S.W = fun v w => w v) {Ψ : ResidKernel K} {Y : ℝ≥0 → Noise d → C(Space d, ℝ)} (hY : IsResidField S Ψ Y)
    {t : ℕ → ℝ≥0} (htail : ∀ A : Set (Noise d),
      MeasurableSet[⨅ m : ℕ, ⨆ (n : ℕ) (_ : m ≤ n), MeasurableSpace.comap (fun ω => S.ht (t n) ω - Y (t n) ω) inferInstance] A → γ A = 0 ∨ γ A = 1)
    (hlim : ∀ᵐ ω ∂γ, TendstoSandwich ξ (fun n => S.dTilde ξ (t n) ω) (S.metD ξ Dinf ω)) :
    ∃ (Φ₀ : Distribution d → LSC d) (e : ℕ → C(Space d, ℝ)), @Measurable _ _ _ (borel (LSC d)) Φ₀ ∧ (∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (e n)) ∧
      (∀ᵐ ω ∂γ, ∀ p, S.metD ξ Dinf ω p = Φ₀ (S.h ω) p) ∧
      ∀ᵐ ω ∂γ, TendstoSandwich ξ (fun n => smulMet (toPos (S.a ξ (t n)))⁻¹ (pathMet ξ (Y (t n) ω + e n))) (S.metD ξ Dinf ω) := by
  have := S.isProbabilityMeasure
  have := S10Can.std (d := d)
  have := polish_C (d := d)
  have hreg : ∀ ω, IsLocallyRegular (S.metD ξ Dinf ω) := fun ω => weyl_Dinf_regular hD S (S.G ω) ω
  have hh : Measurable S.h := (S.isNormalizedLGF_h hd).1.measurable
  let c : ℕ → PosReal := fun n => (toPos (S.a ξ (t n)))⁻¹
  let η : Noise d → ℕ → C(Space d, ℝ) := fun ω n => S.ht (t n) ω - Y (t n) ω
  have hη : Measurable η := measurable_pi_iff.2 fun n => ((S.measurable_sharp (t n)).add (measurable_G S)).sub (hY.measurable (t n))
  have hind : IndepFun η S.h γ := by
    have h1 := S13Res.indepFun_resid hd hY
    have hg : Measurable fun (z : ℝ≥0 → C(Space d, ℝ)) (n : ℕ) => z (t n) := measurable_pi_iff.2 fun n => measurable_pi_apply (t n)
    exact h1.comp hg measurable_id
  choose y hy hyY using fun n : ℕ => exists_resid_fun hY (t n)
  have hyY : ∀ᵐ ω ∂γ, ∀ n, Y (t n) ω = y n (S.h ω) := ae_all_iff.2 hyY
  -- the field `Ψ_{t_n} * q + u_n`
  let U : (ℕ → C(Space d, ℝ)) × Distribution d → ℕ → C(Space d, ℝ) := fun p n => y n p.2 + p.1 n
  have hU : Measurable U := measurable_pi_iff.2 fun n => ((hy n).comp measurable_snd).add ((measurable_pi_apply n).comp measurable_fst)
  let Φ : (ℕ → C(Space d, ℝ)) × Distribution d → FamLSC d := fun p => lowerLim (seqFam ξ c (U p))
  have hΦ : Measurable Φ := (measurable_pi_iff.2 fun F => (measurable_lowerLim F).comp (measurable_seqFam hξ.le c)).comp hU
  obtain ⟨M₀, hM₀, hconst⟩ := exists_const_of_tail hη htail hΦ fun q m u u' h => lowerLim_congr ((eventually_ge_atTop m).mono fun n hn => by
    change (smulMet (c n) (pathMet ξ (y n q + u n))).fam = (smulMet (c n) (pathMet ξ (y n q + u' n))).fam
    rw [h n hn])
  have h1 : ∀ᵐ ω ∂γ, Φ (η ω, S.h ω) = M₀ (S.h ω) := ae_eq_of_indep hη hh hind hΦ hM₀ hconst
  have hUη : ∀ᵐ ω ∂γ, ∀ n, U (η ω, S.h ω) n = S.ht (t n) ω := hyY.mono fun ω h n => by
    change y n (S.h ω) + (S.ht (t n) ω - Y (t n) ω) = _
    rw [← h n]; abel
  have hmem : ∀ᵐ ω ∂γ, M₀ (S.h ω) ∈ sandwichSet (S.metD ξ Dinf ω) := by
    filter_upwards [h1, hUη, hlim] with ω h2 h3 h4
    have h5 := lowerLim_mem (hreg ω) (fun n => Cnf12.dTilde_isLocallyRegular S ξ (t n) ω) h4
    rw [← h2]
    have e : (fun n => (S.dTilde ξ (t n) ω).fam) = seqFam ξ c (U (η ω, S.h ω)) := funext fun n => by
      rw [seqFam, h3 n]; rfl
    rwa [e] at h5
  have hE : ∀ᵐ q ∂(γ.map S.h), IsLocallyRegular (famMet (M₀ q)) ∧ (famMet (M₀ q)).fam = psi (M₀ q) :=
    ae_law_of_ae hd S hW (A := {q | IsLocallyRegular (famMet (M₀ q)) ∧ (famMet (M₀ q)).fam = psi (M₀ q)})
      (hmem.mono fun ω h => famMet_props (hreg ω) h)
  obtain ⟨E, hEm, hEr, hEq⟩ := exists_regular_version hM₀ hE
  have hED : ∀ᵐ ω ∂γ, E (S.h ω) = S.metD ξ Dinf ω := by
    filter_upwards [ae_of_ae_map hh.aemeasurable hEq, hmem] with ω h2 h3
    rw [h2, famMet_of_mem (hreg ω) h3]
  -- the distances in (13.2)
  let f : MvPolynomial (Fin d) ℚ → ℕ → (ℕ → C(Space d, ℝ)) × Distribution d → ℝ := fun g n p =>
    rho (tiltMet ξ (polyC g) (smulMet (c n) (pathMet ξ (U p n)))).fam (sandwichSet (tiltMet ξ (polyC g) (E p.2)))
  have hf : ∀ g n, AEMeasurable (f g n) ((γ.map η).prod (γ.map S.h)) := fun g n => by
    have := metrizableSpace_famLSC (d := d)
    refine aemeasurable_dist_sandwich (metrizableSpaceMetric (FamLSC d)) rfl (E := fun p : (ℕ → C(Space d, ℝ)) × Distribution d => tiltMet ξ (polyC g) (E p.2))
      (x := fun p => (tiltMet ξ (polyC g) (smulMet (c n) (pathMet ξ (U p n)))).fam) ?_
      (fun p => weylMet_isLocallyRegular (hEr p.2) (ew_cont (ξ • polyC g)) (ew_pos (ξ • polyC g))) ?_
    · exact Win.aemeasurable_tilt hξ.le (g := fun _ => polyC g) aemeasurable_const (hEm.comp measurable_snd).aemeasurable (Eventually.of_forall fun p => hEr p.2)
    · simp only [tilt_path]
      exact ((continuous_dMet_fam (c n) hξ.le).measurable.comp (((measurable_pi_apply n).comp hU).add measurable_const)).aemeasurable
  have hfη : ∀ᵐ ω ∂γ, ∀ g, Tendsto (fun n => f g n (η ω, S.h ω)) atTop (𝓝 0) := by
    filter_upwards [hUη, hlim, hED] with ω h2 h3 h4 g
    have h5 := (tendstoSandwich_iff (hreg ω) _).1 h3 g
    refine h5.congr fun n => ?_
    change _ = rho (tiltMet ξ (polyC g) (smulMet (c n) (pathMet ξ (U (η ω, S.h ω) n)))).fam (sandwichSet (tiltMet ξ (polyC g) (E (S.h ω))))
    rw [h2 n, h4]; rfl
  have hsm : ∀ᵐ ω ∂γ, ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (η ω n) := ae_all_iff.2 fun n => by
    obtain ⟨Y₀, hY₀, h₀⟩ := S13Res.exists_isResidField Ψ hd S
    filter_upwards [S13Res.residField_unique Ψ hY hY₀ (t n), (h₀ (t n)).1] with ω h2 h3
    change ContDiff ℝ _ ⇑(S.ht (t n) ω - Y (t n) ω)
    rw [h2]; exact h3.2
  obtain ⟨ω₀, h2, h3⟩ := ((ae_ae_tendsto hη hh hind hf hfη).and hsm).exists
  refine ⟨fun q => dSharp (M₀ q), η ω₀, ?_, h3, ?_, ?_⟩
  · let _ : MeasurableSpace (LSC d) := borel _
    exact measurable_dSharp.comp hM₀
  · filter_upwards [hmem, ae_lsc_metD hd hξ hq hD S] with ω h4 h5 p
    exact (dSharp_of_mem (hreg ω) h5 h4 p).symm
  · filter_upwards [h2, hED, hyY] with ω h4 h5 h6
    refine (tendstoSandwich_iff (hreg ω) _).2 fun g => ?_
    refine (h4 g).congr fun n => ?_
    change rho (tiltMet ξ (polyC g) (smulMet (c n) (pathMet ξ (y n (S.h ω) + η ω₀ n)))).fam (sandwichSet (tiltMet ξ (polyC g) (E (S.h ω)))) = _
    rw [h5, ← h6 n]

end NonposCharge.Proofs.Hme13
