import LBMHigherDim.GMC.Ident.Bridge

/-!
# The canonical map is the spherical-average GMC, `L²` phase (blueprint L1, Corollary L1.9 (a), Theorem L1.22 (b))

GST proves `E(Λ_r(φ) − µ^r(φ))² → 0` (`Λ_r(φ) = ∫ φ r^{β²/2} e^{β h_r}`, `µ^r` its mollified mass) for `d ≥ 3`,
`β² + 2 < d`, but its proof only uses `d ≥ 2` and `β² < d`; it is re-run here on that range
(`kernel_limits_of_sq_lt`, `IsNormalizedLGF.tendsto_integral_sq_sphere_sub_gmcInt_of_sq_lt`). With
`IsNormalizedLGF.tendsto_eLpNorm_gmcApprox_sub_canonGMC` this gives `Λ_r(φ) → ∫ φ dΨ_β(h)` in `L²`
(`IsNormalizedLGF.tendsto_eLpNorm_sphere_sub_canonGMC`), hence the named input (N1) `CanonIsGMCOfInput d α` for
`α² < d` (`canonIsGMCOfInput_of_sq_lt`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace LBMHigherDim

open HigherDimLQGMetric GMCTilings
open HigherDimLFPP (Rd)

universe u

variable {d : ℕ}

/-- GST's `kernel_limits` on the range `d ≥ 2`, `β² < d`. -/
theorem kernel_limits_of_sq_lt (hd2 : 2 ≤ d) {β : ℝ} (hκ : β ^ 2 < d) {f g : Rd d → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) (hg : Continuous g) (hgc : HasCompactSupport g) :
    ((∀ᶠ r in 𝓝[>] (0 : ℝ), Integrable fun p : Rd d × Rd d => f p.1 * g p.2 * Real.exp (kSS β r p.1 p.2)) ∧
      Tendsto (fun r => ∫ p : Rd d × Rd d, f p.1 * g p.2 * Real.exp (kSS β r p.1 p.2)) (𝓝[>] 0)
        (𝓝 (∫ p : Rd d × Rd d, f p.1 * g p.2 * q2K β p.1 p.2))) ∧
    ((∀ᶠ r in 𝓝[>] (0 : ℝ), Integrable fun p : Rd d × Rd d => f p.1 * g p.2 * Real.exp (kSM β r r p.1 p.2)) ∧
      Tendsto (fun r => ∫ p : Rd d × Rd d, f p.1 * g p.2 * Real.exp (kSM β r r p.1 p.2)) (𝓝[>] 0)
        (𝓝 (∫ p : Rd d × Rd d, f p.1 * g p.2 * q2K β p.1 p.2))) ∧
    Tendsto (fun r => ∫ p : Rd d × Rd d, f p.1 * g p.2 * Real.exp (aK β r r p.1 p.2)) (𝓝[>] 0)
      (𝓝 (∫ p : Rd d × Rd d, f p.1 * g p.2 * q2K β p.1 p.2)) := by
  have hd1 : 1 ≤ d := by omega
  have hκ0 := sq_nonneg β
  have hI : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT one_pos
  refine ⟨tendsto_integral_kernel hd1 hκ0 hκ hf hfc hg hgc (hI.mono fun r hr => measurable_kSS hd2 β hr.1)
      (Eventually.of_forall fun r p => (Real.exp_pos _).le)
      (fun R => ⟨_, hI.mono fun r hr p h1 h2 h3 => exp_kSS_le hd2 β hr.1 hr.2 h1 h2 h3⟩) ?_,
    tendsto_integral_kernel hd1 hκ0 hκ hf hfc hg hgc (hI.mono fun r hr => measurable_kSM hd2 β hr.1)
      (Eventually.of_forall fun r p => (Real.exp_pos _).le)
      (fun R => ⟨_, hI.mono fun r hr p h1 h2 h3 => exp_kSM_le hd2 β hr.1 hr.2 hr.1 hr.2 h1 h2 h3⟩) ?_,
    (tendsto_integral_kernel hd1 hκ0 hκ hf hfc hg hgc (hI.mono fun r hr => measurable_exp_aK hd2 β hr.1)
      (Eventually.of_forall fun r p => (Real.exp_pos _).le)
      (fun R => ⟨_, hI.mono fun r hr p h1 h2 h3 => exp_aK_self_le hd2 β hr.1 hr.2 h1 h2 h3⟩) ?_).2⟩
  · filter_upwards [ae_fst_ne_snd hd1] with p hp
    exact tendsto_exp_kSS hd2 β hp
  · filter_upwards [ae_fst_ne_snd hd1] with p hp
    exact tendsto_exp_kSM hd2 β hp
  · filter_upwards [ae_fst_ne_snd hd1] with p hp
    exact tendsto_exp_aK hd2 β hp

section Normalized

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}

/-- GST's `tendsto_integral_sq_sphere_sub_gmcInt` on the range `d ≥ 2`, `β² < d`. -/
theorem _root_.HigherDimLQGMetric.IsNormalizedLGF.tendsto_integral_sq_sphere_sub_gmcInt_of_sq_lt
    (hH : IsNormalizedLGF h P) (hd2 : 2 ≤ d) {β : ℝ} (hβ : β ^ 2 < d) {φ : Rd d → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) :
    (∀ᶠ r in 𝓝[>] (0 : ℝ), Integrable (fun ω => ((∫ x, φ x * sphD β (h ω) r x) - gmcInt β (h ω) r φ) ^ 2) P) ∧
      Tendsto (fun r => ∫ ω, ((∫ x, φ x * sphD β (h ω) r x) - gmcInt β (h ω) r φ) ^ 2 ∂P) (𝓝[>] 0) (𝓝 0) := by
  have hC := IsNormalizedLGF.isCovField hd2 hH
  obtain ⟨⟨hi₁, hl₁⟩, ⟨hi₂, hl₂⟩, hl₃⟩ := kernel_limits_of_sq_lt hd2 hβ hφ hφc hφ hφc
  obtain ⟨⟨hn₁, -⟩, ⟨hn₂, -⟩, -⟩ := kernel_limits_of_sq_lt hd2 hβ hφ.norm hφc.norm hφ.norm hφc.norm
  have hI : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT one_pos
  have hkey : ∀ᶠ r in 𝓝[>] (0 : ℝ), Integrable (fun ω => ((∫ x, φ x * sphD β (h ω) r x) -
      gmcInt β (h ω) r φ) ^ 2) P ∧
      ∫ ω, ((∫ x, φ x * sphD β (h ω) r x) - gmcInt β (h ω) r φ) ^ 2 ∂P =
        (∫ p : Rd d × Rd d, φ p.1 * φ p.2 * Real.exp (kSS β r p.1 p.2)) -
          2 * (∫ p : Rd d × Rd d, φ p.1 * φ p.2 * Real.exp (kSM β r r p.1 p.2)) +
          ∫ p : Rd d × Rd d, φ p.1 * φ p.2 * Real.exp (aK β r r p.1 p.2) := by
    filter_upwards [hI, hn₁, hn₂] with r hr h1 h2
    have hS := IsNormalizedLGF.measurable_sphD_joint hH hd2 β r
    have hG := hC.measurable_gmcDens β hr.1
    obtain ⟨i1, e1⟩ := integral_mul_of_kernel (P := P) (D₁ := fun ω x => sphD β (h ω) r x)
      (D₂ := fun ω x => sphD β (h ω) r x) hS hS (fun ω x => sphD_nonneg β _ hr.1 x)
      (fun ω x => sphD_nonneg β _ hr.1 x) hφ hφ (K := fun p => Real.exp (kSS β r p.1 p.2))
      (fun p => (IsNormalizedLGF.integral_sphD_mul hH hd2 β hr.1 p.1 p.2).1)
      (fun p => (IsNormalizedLGF.integral_sphD_mul hH hd2 β hr.1 p.1 p.2).2) h1
    obtain ⟨i2, e2⟩ := integral_mul_of_kernel (P := P) (D₁ := fun ω x => sphD β (h ω) r x)
      (D₂ := fun ω x => gmcDens β (h ω) r x) hS hG (fun ω x => sphD_nonneg β _ hr.1 x)
      (fun ω x => (gmcDens_pos β _ hr.1 x).le) hφ hφ (K := fun p => Real.exp (kSM β r r p.1 p.2))
      (fun p => (IsNormalizedLGF.integral_sphD_mul_gmcDens hH hd2 β hr.1 hr.1 p.1 p.2).1)
      (fun p => (IsNormalizedLGF.integral_sphD_mul_gmcDens hH hd2 β hr.1 hr.1 p.1 p.2).2) h2
    obtain ⟨i3, -, e3⟩ := hC.integral_gmcInt_mul hd2 β hr.1 hr.2 hr.1 hr.2 hφ hφc hφ hφc
    have i2' : Integrable (fun ω => (∫ x, φ x * sphD β (h ω) r x) * gmcInt β (h ω) r φ) P := i2
    have e2' : ∫ ω, (∫ x, φ x * sphD β (h ω) r x) * gmcInt β (h ω) r φ ∂P =
        ∫ p : Rd d × Rd d, φ p.1 * φ p.2 * Real.exp (kSM β r r p.1 p.2) := e2
    have ex : ∀ ω, ((∫ x, φ x * sphD β (h ω) r x) - gmcInt β (h ω) r φ) ^ 2 =
        (∫ x, φ x * sphD β (h ω) r x) * (∫ x, φ x * sphD β (h ω) r x) -
          2 * ((∫ x, φ x * sphD β (h ω) r x) * gmcInt β (h ω) r φ) +
          gmcInt β (h ω) r φ * gmcInt β (h ω) r φ := fun ω => by ring
    simp_rw [ex]
    have i4 : Integrable (fun ω => (∫ x, φ x * sphD β (h ω) r x) * (∫ x, φ x * sphD β (h ω) r x) -
        2 * ((∫ x, φ x * sphD β (h ω) r x) * gmcInt β (h ω) r φ)) P := i1.sub (i2'.const_mul 2)
    refine ⟨i4.add i3, ?_⟩
    rw [integral_add i4 i3, integral_sub i1 (i2'.const_mul 2), integral_const_mul, e1, e2', e3]
  refine ⟨hkey.mono fun r hr => hr.1, ?_⟩
  have hlim := ((hl₁.sub (hl₂.const_mul 2)).add hl₃)
  have e0 : (∫ p : Rd d × Rd d, φ p.1 * φ p.2 * q2K β p.1 p.2) -
      2 * (∫ p : Rd d × Rd d, φ p.1 * φ p.2 * q2K β p.1 p.2) +
      ∫ p : Rd d × Rd d, φ p.1 * φ p.2 * q2K β p.1 p.2 = 0 := by ring
  rw [e0] at hlim
  refine hlim.congr' ?_
  filter_upwards [hkey] with r hr
  exact hr.2.symm

/-- **Corollary L1.9 (a), `L²` phase**: `∫ φ r^{β²/2} e^{β h_r} → ∫ φ dΨ_β(h)` in `L²(P)` as `r ↓ 0`, for every
normalized LGF, `d ≥ 2`, `β² < d`, `φ ∈ C_c`. -/
theorem _root_.HigherDimLQGMetric.IsNormalizedLGF.tendsto_eLpNorm_sphere_sub_canonGMC (hH : IsNormalizedLGF h P)
    (hd2 : 2 ≤ d) {β : ℝ} (hβ : β ^ 2 < d) {φ : Rd d → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    Tendsto (fun r => eLpNorm (fun ω => (∫ x, φ x * (r ^ (β ^ 2 / 2) * Real.exp (β * sphereAvg (h ω) r x))) -
      ∫ x, φ x ∂canonGMC β (h ω)) 2 P) (𝓝[>] 0) (𝓝 0) := by
  have hC := IsNormalizedLGF.isCovField hd2 hH
  obtain ⟨hiS, hlS⟩ := hH.tendsto_integral_sq_sphere_sub_gmcInt_of_sq_lt hd2 hβ hφ hφc
  have hM := hH.tendsto_eLpNorm_gmcApprox_sub_canonGMC hd2 hβ hφ hφc
  have hlf : ∀ ω, IsLocallyFiniteMeasure (canonGMC β (h ω)) := fun ω => isLocallyFiniteMeasure_canonGMC hd2 β (h ω)
  have hΨm : Measurable fun ω => canonGMC β (h ω) := (measurable_canonGMC' β).comp hC.measurable
  have hL := measurable_integral_of_measurable hΨm hlf hφ hφc
  have hlim1 : Tendsto (fun r => ENNReal.ofReal (Real.sqrt (∫ ω, ((∫ x, φ x * sphD β (h ω) r x) -
      gmcInt β (h ω) r φ) ^ 2 ∂P))) (𝓝[>] 0) (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (Real.continuous_sqrt.tendsto _ |>.comp hlS)
    simpa using this
  have hsum := hlim1.add hM
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum (Eventually.of_forall fun _ => bot_le) ?_
  have hI : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT one_pos
  filter_upwards [hI, hiS] with r hr hir
  have hJm : Measurable fun ω => gmcInt β (h ω) r φ := (measurable_gmcInt β hr.1 φ hφ.measurable).comp hC.measurable
  have hΛm : Measurable fun ω => ∫ x, φ x * sphD β (h ω) r x := by
    have hj : Measurable fun q : Ω × Rd d => φ q.2 * sphD β (h q.1) r q.2 :=
      (hφ.measurable.comp measurable_snd).mul (IsNormalizedLGF.measurable_sphD_joint hH hd2 β r)
    exact hj.stronglyMeasurable.integral_prod_right.measurable
  have e : (fun ω => (∫ x, φ x * (r ^ (β ^ 2 / 2) * Real.exp (β * sphereAvg (h ω) r x))) -
      ∫ x, φ x ∂canonGMC β (h ω)) = (fun ω => (∫ x, φ x * sphD β (h ω) r x) - gmcInt β (h ω) r φ) +
        fun ω => ∫ x, φ x ∂(gmcApprox β (h ω) r) - ∫ x, φ x ∂canonGMC β (h ω) := by
    funext ω
    simp only [Pi.add_apply, integral_gmcApprox β (h ω) hr.1, sphD]
    ring
  rw [e]
  refine (eLpNorm_add_le (hΛm.sub hJm).aestronglyMeasurable ?_ (by norm_num)).trans (add_le_add ?_ le_rfl)
  · have e2 : (fun ω => ∫ x, φ x ∂(gmcApprox β (h ω) r) - ∫ x, φ x ∂canonGMC β (h ω)) =
        fun ω => gmcInt β (h ω) r φ - ∫ x, φ x ∂canonGMC β (h ω) :=
      funext fun ω => by rw [integral_gmcApprox β (h ω) hr.1]
    rw [e2]
    exact (hJm.sub hL).aestronglyMeasurable
  · refine eLpNorm_two_le_of_integral_sq_le hir (Real.sqrt_nonneg _) ?_
    rw [Real.sq_sqrt (integral_nonneg fun ω => sq_nonneg _)]

/-- **The prototype `isGMCOf_canonGMC` in the `L²` phase**: the canonical map is the spherical-average GMC
(Definition L0.5) of every normalized LGF, for `d ≥ 2` and `α² < d` (Corollary L1.9 (a), Theorem L1.22 (b)). -/
theorem _root_.HigherDimLQGMetric.IsNormalizedLGF.isGMCOf_canonGMC_of_sq_lt (hH : IsNormalizedLGF h P)
    (hd2 : 2 ≤ d) {α : ℝ} (hα : α ^ 2 < d) : IsGMCOf P α h Set.univ fun ω => canonGMC α (h ω) := by
  intro ψ hψ hψc _
  have hC := IsNormalizedLGF.isCovField hd2 hH
  have hlf : ∀ ω, IsLocallyFiniteMeasure (canonGMC α (h ω)) := fun ω => isLocallyFiniteMeasure_canonGMC hd2 α (h ω)
  have hΨm : Measurable fun ω => canonGMC α (h ω) := (measurable_canonGMC' α).comp hC.measurable
  refine tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero (fun r => ?_)
    (measurable_integral_of_measurable hΨm hlf hψ hψc).aestronglyMeasurable
    (hH.tendsto_eLpNorm_sphere_sub_canonGMC hd2 hα hψ hψc)
  have hj : Measurable fun q : Ω × Rd d => ψ q.2 * sphD α (h q.1) r q.2 :=
    (hψ.measurable.comp measurable_snd).mul (IsNormalizedLGF.measurable_sphD_joint hH hd2 α r)
  exact hj.stronglyMeasurable.integral_prod_right.measurable.aestronglyMeasurable

end Normalized

/-- **The named input (N1) in the `L²` phase**: `CanonIsGMCOfInput d α` for `d ≥ 2` and `α² < d`. -/
theorem canonIsGMCOfInput_of_sq_lt (hd : 2 ≤ d) {α : ℝ} (hα : α ^ 2 < d) : CanonIsGMCOfInput.{u} d α :=
  fun hh => hh.isGMCOf_canonGMC_of_sq_lt hd hα

end LBMHigherDim
