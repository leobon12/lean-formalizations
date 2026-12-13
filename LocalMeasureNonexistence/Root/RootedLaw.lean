import LocalMeasureNonexistence.Defs.Scale
import LocalMeasureNonexistence.Adm.Basic
import LocalMeasureNonexistence.RepIndep.Main
import HigherDimLQGMetric.Modulus.Tilt
import HigherDimLQGMetric.LGF.Invariance
import GMCTilings.GMC.InsertWeights

/-!
# ROOTLAW: the rooted reference field near its root (packet P-LM-ROOTLAW)

LM: `source/higher-dimensional-local-measure-nonexistence.pdf` (`.txt` l. 374–381: "By Lemma 2.1(i), `X + QK = X + Qg +
Q log(1/|y|)`. On a bounded ball, the laws of the residual Gaussian fields `X + Qg` and `H + C` are equivalent. Adding
their common deterministic logarithmic singularity and restricting to the punctured ball preserves equivalence"; l. 462:
"The punctured field is admissible"). Plan `planning/PACKETS-LM.md`, card ROOTLAW (route GCR B3, Route R′ of
`blueprint/LM-B.md` §4.2, steps B5.6–B5.8); the two headlines are copied byte-for-byte from the normative probe
`planning/drafts/PLAN-LM/Probe.lean` (l. 421–423, 426–430).

The rooted field is `R_z = ĥ + insF Q z` with `insF Q z = Q C(z,·)`, `C(z,y) = −log|z−y| − ℓ(z) − ℓ(y) + κ`
(GMCTilings `covKer`; `ℓ = sphPot` is only known to be continuous). **Tilt trick** (LM-B §4.2): for a test density
`ρ` (`∫ρ = 1`), the covariance function `k_ρ = Cov(⟨h̄,ρ⟩, h̄(·))` is GMCTilings' `covLim ρ` (continuous), and
* `k_ρ` is a Cameron–Martin shift: `IsCMBounded (covLim ρ) √(covBil ρ ρ)` (`isCMBounded_covLim`; Fubini
  `integral_covLim_mul` and Cauchy–Schwarz for the covariance of the Gaussian process `⟨h̄,·⟩`,
  `rootLaw_abs_covariance_le`);
* `insF Q z = Q log(1/|·−z|) + s_z + Q k_ρ` with `s_z = Q(⟨ℓ,ρ⟩ − ℓ(z)) − Q (log(1/|·|) ∗ ρ)` smooth on `ℝ^d`
  (`insF_eq_add_covLim`): **ℓ cancels**.
Hence `Law(ĥ + insF Q z) ≪ Law(ĥ + Q log(1/|·−z|) + s_z)` (`hatHLaw_map_add_ac`, ADM's `hatHLaw_map_addFun_ac`). Near
any `x ≠ z` the remaining shift is smooth, so a cutoff (ADM `exists_cutoff_mul_isCMBounded`) gives admissibility
(`isAdmissible_rootField`); on the whole ball `B(z,r)` the smooth part `s_z` is a cutoff Cameron–Martin shift and
`hatHLaw ≪ Law(H(·−z) + C)` (RI `repIndep_main`); adding the common singularity and restricting to `B(z,r)∖{z}` is a
pushforward (`map_rootField_punc_ac`).

Graph nodes (route GCR B3, new route nodes): `LM:s5-rooted-admissible` — `isAdmissible_rootField`;
`LM:s5-rooted-law` — `map_rootField_punc_ac`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory Metric
open scoped ENNReal
open HigherDimLQGMetric
open HigherDimLFPP (Rd)

namespace LocalMeasureNonexistence.Root

variable {d : ℕ}

/-! ### Cauchy–Schwarz for covariances -/

/-- **Cauchy–Schwarz for the covariance** of two square-integrable real random variables (discriminant of
`t ↦ Var(X − tY) ≥ 0`). -/
theorem rootLaw_abs_covariance_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    |cov[X, Y; μ]| ≤ Real.sqrt (cov[X, X; μ]) * Real.sqrt (cov[Y, Y; μ]) := by
  have hq : ∀ t : ℝ, 0 ≤ cov[Y, Y; μ] * (t * t) + (-2 * cov[X, Y; μ]) * t + cov[X, X; μ] := by
    intro t
    have hY' : MemLp (t • Y) 2 μ := hY.const_smul t
    have hZ : MemLp (X - t • Y) 2 μ := hX.sub hY'
    have h0 : 0 ≤ cov[X - t • Y, X - t • Y; μ] := by
      rw [covariance_self hZ.aemeasurable]; exact variance_nonneg _ _
    rw [covariance_sub_left hX hY' hZ, covariance_sub_right hX hX hY', covariance_sub_right hY' hX hY'] at h0
    simp only [covariance_smul_left, covariance_smul_right] at h0
    rw [covariance_comm Y X] at h0
    nlinarith [h0]
  have hdisc := discrim_le_zero hq
  rw [discrim] at hdisc
  have hXX : 0 ≤ cov[X, X; μ] := by
    rw [covariance_self hX.aemeasurable]; exact variance_nonneg _ _
  rw [← Real.sqrt_mul hXX]
  apply Real.abs_le_sqrt
  nlinarith [hdisc]

/-! ### The covariance function `k_ρ = covLim ρ` is a Cameron–Martin shift -/

/-- **Fubini for the covariance function** (LM-B B5.7): `∫ k_ρ ψ = covBil ρ ψ` for all test functions, where
`k_ρ = covLim ρ = (log(1/|·|) ∗ ρ) − ⟨ℓ, ρ⟩ − (∫ρ) ℓ + (∫ρ) κ` (library `markov_logCovRd_eq_integral_logPot`,
`sphA_eq_integral`). -/
theorem integral_covLim_mul (hd : 2 ≤ d) (ρ ψ : TestRd d) :
    ∫ x, GMCTilings.covLim ρ x * ψ x = GMCTilings.covBil ρ ψ := by
  have hd1 : 1 ≤ d := by omega
  have hψ : Integrable (fun x => ψ x) := integrable_testOn ψ
  have h1 : Integrable (fun x => markovLogPot ρ x * ψ x) := by
    simpa only [mul_comm] using integrable_testOn_mul ψ (GMCTilings.continuous_markovLogPot hd1 ρ)
  have h2 : Integrable (fun x => ψ x * sphPot d x) := integrable_testOn_mul ψ (continuous_sphPot hd)
  have e : ∀ x, GMCTilings.covLim ρ x * ψ x =
      markovLogPot ρ x * ψ x + (-(GMCTilings.sphA ρ) + (∫ y, ρ y) * GMCTilings.kappaSphere d) * ψ x -
        (∫ y, ρ y) * (ψ x * sphPot d x) := by
    intro x; unfold GMCTilings.covLim; ring
  simp_rw [e]
  have hA : Integrable (fun x => markovLogPot ρ x * ψ x +
      (-(GMCTilings.sphA ρ) + (∫ y, ρ y) * GMCTilings.kappaSphere d) * ψ x) := h1.add (hψ.const_mul _)
  rw [integral_sub hA (h2.const_mul _), integral_add h1 (hψ.const_mul _),
    integral_const_mul, integral_const_mul, ← markov_logCovRd_eq_integral_logPot hd1,
    ← GMCTilings.sphA_eq_integral hd]
  unfold GMCTilings.covBil
  ring

/-- **The tilt direction is a Cameron–Martin shift** (LM-B B5.6, the key step of the card: `IsCMBounded k_ρ`): for
every test function `ρ`, the covariance function `k_ρ = Cov(⟨h̄,ρ⟩, h̄(·)) = covLim ρ` satisfies the dual
Cameron–Martin bound with constant `√(covBil ρ ρ) = √Var⟨h̄,ρ⟩`. Proof: for mean-zero `ψ`,
`∫ k_ρ ψ = covBil ρ ψ = Cov(⟨h̄,ρ⟩, ⟨h̄,ψ⟩)` (GMCTilings `IsNormalizedLGF.isCovField`) and Cauchy–Schwarz, with
`Var⟨h̄,ψ⟩ = covBil ψ ψ = logCovRd ψ ψ` since `∫ψ = 0`. -/
theorem isCMBounded_covLim (hd : 2 ≤ d) (ρ : TestRd d) :
    IsCMBounded (GMCTilings.covLim ρ) (Real.sqrt (GMCTilings.covBil ρ ρ)) := by
  obtain ⟨hprob, hnorm, -⟩ := normLGFLaw_spec d hd
  have := hprob
  have hC := GMCTilings.IsNormalizedLGF.isCovField hd hnorm
  intro ψ
  have hψ0 : ∫ x, ψ.1 x = 0 := ψ.2
  have hmem : ∀ φ : TestRd d, MemLp (fun g : DistRd d => (id g) φ) 2 (normLGFLaw d) :=
    fun φ => (hC.gaussian.hasGaussianLaw_eval φ).memLp_two
  rw [integral_covLim_mul hd ρ ψ.1, ← hC.cov ρ ψ.1]
  refine (rootLaw_abs_covariance_le (hmem ρ) (hmem ψ.1)).trans (le_of_eq ?_)
  rw [hC.cov ρ ρ, hC.cov ψ.1 ψ.1]
  congr 1
  unfold logNorm GMCTilings.covBil
  rw [hψ0]
  ring_nf

/-! ### Translations and cutoffs of the reference law -/

/-- Translation by a fixed distribution is measurable on `𝒟'(ℝ^d)`. -/
theorem rootLaw_measurable_add_right (T : DistRd d) : Measurable fun g : DistRd d => g + T := by
  rw [measurable_distOn_iff]
  intro φ
  simp only [add_apply]
  exact (measurable_distOn_apply φ).add_const _

/-- Adding a fixed distribution on an open set `W` is measurable on `𝒟'(W)`. -/
theorem rootLaw_measurable_distOn_add_right {W : TopologicalSpace.Opens (Rd d)} (T : DistOn W) :
    Measurable fun u : DistOn W => u + T := by
  rw [measurable_distOn_iff]
  intro φ
  simp only [add_apply]
  exact (measurable_distOn_apply φ).add_const _

/-- **A Cameron–Martin shift does not change the law class of a translate of `Ĥ`**: if `F` is `IsCMBounded`, then
`Law(Ĥ + T + F) ∼ Law(Ĥ + T)` for every fixed distribution `T` (ADM `hatHLaw_map_addFun_ac`, pushed forward by the
measurable translation by `T`). -/
theorem hatHLaw_map_add_ac (hd : 2 ≤ d) (T : DistRd d) (F : C(Rd d, ℝ)) {C : ℝ} (hF : IsCMBounded F C) :
    (hatHLaw d hd).map (fun g => g + (T + ofCont F)) ≪ (hatHLaw d hd).map (fun g => g + T) ∧
      (hatHLaw d hd).map (fun g => g + T) ≪ (hatHLaw d hd).map (fun g => g + (T + ofCont F)) := by
  have hT := rootLaw_measurable_add_right T
  have e : (fun g : DistRd d => g + (T + ofCont F)) = (fun g => g + T) ∘ (fun g => addFun g F) := by
    funext g
    simp only [Function.comp, addFun_def]
    abel
  have hcm := Adm.hatHLaw_map_addFun_ac hd F hF
  rw [e, ← Measure.map_map hT (measurable_addFun_left F)]
  exact ⟨hcm.1.map hT, hcm.2.map hT⟩

/-- On an open `V`, adding the distribution of `f` equals adding any continuous `ψ` that agrees with `f` on `V`
(the pattern of CDIM `restrictTo_add_insF_eq`, for any locally integrable `f`). -/
theorem rootLaw_restrictTo_add_distOfFun_eq {V : TopologicalSpace.Opens (Rd d)} (g : DistRd d) {f : Rd d → ℝ}
    (hf : LocallyIntegrable f) {ψ : C(Rd d, ℝ)} (hψ : ∀ u ∈ V, ψ u = f u) :
    restrictTo V (g + GMCTilings.distOfFun f) = restrictTo V (addFun g ψ) := by
  ext φ
  simp only [restrictTo_apply, add_apply, addFun_apply, GMCTilings.distOfFun_apply hf]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ V
  · simp only [hψ y hy]
  · have h0 : (testIncl V φ) y = 0 := by
      rw [testIncl_apply]
      exact image_eq_zero_of_notMem_tsupport fun h => hy (φ.tsupport_subset h)
    simp only [h0, zero_mul]

/-- **A shift smooth near a compact closure is a local Cameron–Martin shift**: if `f` is locally integrable and smooth
on an open `O ⊇ closure V` with `closure V` compact, then `Law((Ĥ + f)|_V) ≪ Law(Ĥ|_V)` (ADM
`exists_cutoff_mul_isCMBounded`: `χ f` agrees with `f` on `V` and is `IsCMBounded`). -/
theorem hatHLaw_map_restrictTo_add_distOfFun_ac (hd : 2 ≤ d) {V : TopologicalSpace.Opens (Rd d)} {O : Set (Rd d)}
    (hO : IsOpen O) (hVc : IsCompact (closure (V : Set (Rd d)))) (hVO : closure (V : Set (Rd d)) ⊆ O)
    {f : Rd d → ℝ} (hfl : LocallyIntegrable f) (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f O) :
    (hatHLaw d hd).map (fun g => restrictTo V (g + GMCTilings.distOfFun f)) ≪
      (hatHLaw d hd).map (restrictTo V) := by
  obtain ⟨χ, -, -, -, -, ⟨W, -, hKW, hχW⟩, hprod, -, C, -, hCM⟩ :=
    Adm.exists_cutoff_mul_isCMBounded (by omega) hVc hO hVO hf
  let F : C(Rd d, ℝ) := ⟨fun x => χ x * f x, hprod.continuous⟩
  have hFV : ∀ u ∈ V, F u = f u := fun u hu => by
    show χ u * f u = f u
    rw [hχW u (hKW (subset_closure hu)), one_mul]
  have e : (fun g => restrictTo V (g + GMCTilings.distOfFun f)) = restrictTo V ∘ fun g => addFun g F := by
    funext g
    exact rootLaw_restrictTo_add_distOfFun_eq g hfl hFV
  rw [e, ← Measure.map_map (measurable_restrictTo V) (measurable_addFun_left F)]
  exact (Adm.hatHLaw_map_addFun_ac hd F hCM).1.map (measurable_restrictTo V)

/-! ### The decomposition of the insertion (ℓ cancels) -/

/-- The fixed tilt density `ρ = m_1^0` (a smooth probability density, GMCTilings `mollTest`). -/
def rootRho (d : ℕ) : TestRd d := GMCTilings.mollTest 1 0

theorem integral_rootRho : ∫ y, rootRho d y = 1 := GMCTilings.integral_mollTest one_pos 0

/-- The smooth part `s_z(y) = Q(⟨ℓ,ρ⟩ − ℓ(z)) − Q (log(1/|·|) ∗ ρ)(y)` of `insF Q z − Q k_ρ − Q log(1/|·−z|)`. -/
def rootSmooth (d : ℕ) (Q : ℝ) (z : Rd d) (y : Rd d) : ℝ :=
  Q * (GMCTilings.sphA (rootRho d) - sphPot d z) - Q * markovLogPot (rootRho d) y

/-- The tilt direction `Q k_ρ` as a continuous function. -/
def rootTilt (hd : 2 ≤ d) (Q : ℝ) : C(Rd d, ℝ) :=
  ⟨fun y => Q * GMCTilings.covLim (rootRho d) y, continuous_const.mul (GMCTilings.continuous_covLim hd _)⟩

theorem contDiff_rootSmooth (hd : 2 ≤ d) (Q : ℝ) (z : Rd d) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (rootSmooth d Q z) :=
  contDiff_const.sub (contDiff_const.mul (markov_contDiff_logPot (by omega) _))

theorem locallyIntegrable_rootSmooth (hd : 2 ≤ d) (Q : ℝ) (z : Rd d) : LocallyIntegrable (rootSmooth d Q z) :=
  (contDiff_rootSmooth hd Q z).continuous.locallyIntegrable

theorem isCMBounded_rootTilt (hd : 2 ≤ d) (Q : ℝ) :
    IsCMBounded (rootTilt hd Q) (|Q| * Real.sqrt (GMCTilings.covBil (rootRho d) (rootRho d))) := by
  intro ψ
  have h := isCMBounded_covLim hd (rootRho d) ψ
  have e : (∫ x, rootTilt hd Q x * ψ.1 x) = Q * ∫ x, GMCTilings.covLim (rootRho d) x * ψ.1 x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show Q * GMCTilings.covLim (rootRho d) x * ψ.1 x = Q * (GMCTilings.covLim (rootRho d) x * ψ.1 x)
    ring
  rw [e, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg Q)

/-- The pointwise decomposition `Q C(z,y) = −Q log|y−z| + s_z(y) + Q k_ρ(y)` (`∫ρ = 1`; ℓ cancels). -/
theorem insFun_eq_add (hd : 2 ≤ d) (Q : ℝ) (z y : Rd d) :
    GMCTilings.Normalizer.insFun d Q z y =
      (GMCTilings.logIns Q z y + rootSmooth d Q z y) + rootTilt hd Q y := by
  show Q * GMCTilings.Normalizer.covKer d z y = _
  simp only [GMCTilings.Normalizer.covKer, GMCTilings.logIns, rootSmooth, rootTilt, ContinuousMap.coe_mk,
    GMCTilings.covLim, integral_rootRho, norm_sub_rev z y]
  ring

/-- `distOfFun` is additive on locally integrable functions. -/
theorem rootLaw_distOfFun_add {f g : Rd d → ℝ} (hf : LocallyIntegrable f) (hg : LocallyIntegrable g) :
    GMCTilings.distOfFun (fun y => f y + g y) = GMCTilings.distOfFun f + GMCTilings.distOfFun g := by
  ext φ
  have hfg : LocallyIntegrable (fun y => f y + g y) := hf.add hg
  rw [add_apply, GMCTilings.distOfFun_apply hfg, GMCTilings.distOfFun_apply hf,
    GMCTilings.distOfFun_apply hg, ← integral_add]
  · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [mul_add]
  · simpa only [smul_eq_mul] using hf.integrable_smul_left_of_hasCompactSupport φ.continuous φ.hasCompactSupport
  · simpa only [smul_eq_mul] using hg.integrable_smul_left_of_hasCompactSupport φ.continuous φ.hasCompactSupport

/-- **The insertion is the logarithmic singularity plus a smooth function plus a Cameron–Martin shift** (LM-B B5.7):
`insF Q z = Q log(1/|·−z|) + s_z + Q k_ρ`, with `s_z` smooth on `ℝ^d` and `Q k_ρ` `IsCMBounded`. -/
theorem insF_eq_add_covLim (hd : 2 ≤ d) (Q : ℝ) (z : Rd d) :
    GMCTilings.Normalizer.insF Q z =
      GMCTilings.distOfFun (fun y => GMCTilings.logIns Q z y + rootSmooth d Q z y) + ofCont (rootTilt hd Q) := by
  have hl := GMCTilings.locallyIntegrable_logIns (by omega : 1 ≤ d) Q z
  have hs := locallyIntegrable_rootSmooth hd Q z
  have hls : LocallyIntegrable (fun y => GMCTilings.logIns Q z y + rootSmooth d Q z y) := hl.add hs
  ext φ
  rw [GMCTilings.Normalizer.insF, add_apply,
    GMCTilings.distOfFun_apply (GMCTilings.Normalizer.locallyIntegrable_insFun hd Q z),
    GMCTilings.distOfFun_apply hls, ofCont_apply, ← integral_add]
  · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [insFun_eq_add hd Q z y, mul_add]
  · simpa only [smul_eq_mul] using hls.integrable_smul_left_of_hasCompactSupport φ.continuous
      φ.hasCompactSupport
  · exact integrable_testOn_mul φ (rootTilt hd Q).continuous

/-- `y ↦ −Q log|y − z|` is smooth on `ℝ^d ∖ {z}`. -/
theorem contDiffOn_logIns_compl (Q : ℝ) (z : Rd d) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (GMCTilings.logIns Q z) ({z}ᶜ : Set (Rd d)) := by
  intro x hx
  have hxz : x - z ≠ 0 := sub_ne_zero.2 hx
  refine ContDiffAt.contDiffWithinAt ?_
  have hn : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : Rd d => ‖y - z‖) x :=
    (contDiffAt_norm ℝ hxz).comp x (contDiffAt_id.sub contDiffAt_const)
  have hl : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Real.log ‖x - z‖ :=
    Real.contDiffAt_log.2 (norm_ne_zero_iff.2 hxz)
  exact (contDiffAt_const.mul (hl.comp x hn)).neg

/-! ### The rooted field -/

/-- The rooted reference field is measurable. -/
theorem rootLaw_measurable_rootField (Q : ℝ) (z : Rd d) : Measurable (rootField (d := d) Q z) :=
  (rootLaw_measurable_add_right _).comp Adm.measurable_hatField

/-- `Law(R_z|_V)` is the image of `hatHLaw` under `g ↦ (g + insF Q z)|_V`. -/
theorem map_restrictTo_rootField_eq (hd : 2 ≤ d) (Q : ℝ) (z : Rd d) (V : TopologicalSpace.Opens (Rd d)) :
    (hatP d).map (fun p => restrictTo V (rootField Q z p)) =
      (hatHLaw d hd).map (fun g => restrictTo V (g + GMCTilings.Normalizer.insF Q z)) := by
  have hm : Measurable fun g : DistRd d => restrictTo V (g + GMCTilings.Normalizer.insF Q z) :=
    (measurable_restrictTo V).comp (rootLaw_measurable_add_right _)
  rw [show hatHLaw d hd = (hatP d).map hatField from rfl, Measure.map_map hm Adm.measurable_hatField]
  rfl

/-- **The tilt** (LM-B §4.2, steps 2–3): `Law((Ĥ + insF Q z)|_V) ≪ Law((Ĥ + Q log(1/|·−z|) + s_z)|_V)` on every open
`V`: the difference `Q k_ρ` is a Cameron–Martin shift. -/
theorem map_restrictTo_rootField_ac_tilt (hd : 2 ≤ d) (Q : ℝ) (z : Rd d) (V : TopologicalSpace.Opens (Rd d)) :
    (hatP d).map (fun p => restrictTo V (rootField Q z p)) ≪
      (hatHLaw d hd).map (fun g => restrictTo V
        (g + GMCTilings.distOfFun (fun y => GMCTilings.logIns Q z y + rootSmooth d Q z y))) := by
  set T := GMCTilings.distOfFun (fun y => GMCTilings.logIns Q z y + rootSmooth d Q z y) with hT
  rw [map_restrictTo_rootField_eq hd Q z V, insF_eq_add_covLim hd Q z, ← hT]
  have h := (hatHLaw_map_add_ac hd T (rootTilt hd Q) (isCMBounded_rootTilt hd Q)).1.map (measurable_restrictTo V)
  rwa [Measure.map_map (measurable_restrictTo V) (rootLaw_measurable_add_right _),
    Measure.map_map (measurable_restrictTo V) (rootLaw_measurable_add_right _)] at h

/-- **Local law of the rooted field away from its root** (`LM:s5-rooted-admissible`, LM l. 462): on an open `V` with
compact closure inside an open `O ∌ z`, `Law(R_z|_V) ≪ Law(Ĥ|_V)`. -/
theorem map_restrictTo_rootField_ac (hd : 2 ≤ d) (Q : ℝ) (z : Rd d) {V : TopologicalSpace.Opens (Rd d)}
    {O : Set (Rd d)} (hO : IsOpen O) (hOz : O ⊆ ({z}ᶜ : Set (Rd d))) (hVc : IsCompact (closure (V : Set (Rd d))))
    (hVO : closure (V : Set (Rd d)) ⊆ O) :
    (hatP d).map (fun p => restrictTo V (rootField Q z p)) ≪ (hatHLaw d hd).map (restrictTo V) := by
  refine (map_restrictTo_rootField_ac_tilt hd Q z V).trans ?_
  refine hatHLaw_map_restrictTo_add_distOfFun_ac hd hO hVc hVO
    ((GMCTilings.locallyIntegrable_logIns (by omega : 1 ≤ d) Q z).add (locallyIntegrable_rootSmooth hd Q z)) ?_
  exact ((contDiffOn_logIns_compl Q z).mono hOz).add (contDiff_rootSmooth hd Q z).contDiffOn

/-- ROOTLAW (B5.6–B5.8, Route R′ form of `LM:prop4.1#G0-equiv` and `LM:s5-punctured-admissible`): the rooted
reference field restricted to `B(z,r)∖{z}` is admissible there. Closes the route node `LM:s5-rooted-admissible`
(route GCR B3; LM l. 374–381, 462). -/
theorem isAdmissible_rootField (hd : 2 ≤ d) (Q : ℝ) (z : Rd d) (r : ℝ) (hr : 0 < r) :
    IsAdmissible hd (puncBall hd z r hr).1 (hatP d) (fun p => restrictTo (puncBall hd z r hr).1 (rootField Q z p)) := by
  refine ⟨(measurable_restrictTo _).comp (rootLaw_measurable_rootField Q z), fun x hx => ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (puncBall hd z r hr).1.isOpen x hx
  let V : TopologicalSpace.Opens (Rd d) := ⟨ball x (ε / 2), isOpen_ball⟩
  have hcl : closure (V : Set (Rd d)) ⊆ closedBall x (ε / 2) := closure_ball_subset_closedBall
  have hcb : closedBall x (ε / 2) ⊆ ball x ε := closedBall_subset_ball (by linarith)
  have hVU : V ≤ (puncBall hd z r hr).1 := fun y hy => hball (ball_subset_ball (by linarith) hy)
  have hOz : ball x ε ⊆ ({z}ᶜ : Set (Rd d)) := fun y hy => (hball hy).2
  have hVc : IsCompact (closure (V : Set (Rd d))) :=
    (isCompact_closedBall x (ε / 2)).of_isClosed_subset isClosed_closure hcl
  refine ⟨V, hVU, show x ∈ ball x (ε / 2) from mem_ball_self (by linarith), hVc,
    (hcl.trans hcb).trans hball, ?_⟩
  have e : (fun p => restrictOn hVU (restrictTo (puncBall hd z r hr).1 (rootField Q z p))) =
      fun p => restrictTo V (rootField Q z p) := by
    funext p; exact restrictOn_restrictTo hVU _
  rw [e]
  exact map_restrictTo_rootField_ac hd Q z isOpen_ball hOz hVc (hcl.trans hcb)

/-! ### The rooted law on the whole punctured ball -/

/-- `H(· − z) + C` on `P ⊗ N(0,1)` dominates `hatHLaw` (RI `repIndep_main`; the translate of a whole-space LGF is a
whole-space LGF, HDLM `IsWholeSpaceLGF.affineComp`; the product-space transfer is library
`w3b_isWholeSpaceLGF_of_map_pairProc_eq`; `C = snd` is independent of `H ∘ fst`, Mathlib `indepFun_prod`). -/
theorem hatHLaw_ac_map_translate (hd : 2 ≤ d) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (H : Ω → DistRd d) (hH : IsWholeSpaceLGF H P) (z : Rd d) :
    hatHLaw d hd ≪
      (P.prod (gaussianReal 0 1)).map (fun p => addConst (affineComp 1 (-z) (H p.1)) p.2) := by
  have h1 := hH.affineComp one_pos (-z)
  have hH' : IsWholeSpaceLGF (fun p : Ω × ℝ => affineComp 1 (-z) (H p.1)) (P.prod (gaussianReal 0 1)) := by
    refine w3b_isWholeSpaceLGF_of_map_pairProc_eq h1 (h1.measurable.comp measurable_fst) ?_
    have e : pairProc (fun p : Ω × ℝ => affineComp 1 (-z) (H p.1)) =
        pairProc (fun ω => affineComp 1 (-z) (H ω)) ∘ Prod.fst := rfl
    rw [e, ← Measure.map_map (measurable_pairProc h1.measurable) measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul]
  have hClaw : (P.prod (gaussianReal 0 1)).map (fun p : Ω × ℝ => p.2) = gaussianReal 0 1 := by
    rw [show (fun p : Ω × ℝ => p.2) = Prod.snd from rfl, Measure.map_snd_prod, measure_univ, one_smul]
  have hind : IndepFun (fun p : Ω × ℝ => affineComp 1 (-z) (H p.1)) (fun p : Ω × ℝ => p.2)
      (P.prod (gaussianReal 0 1)) :=
    indepFun_prod (Y := id) h1.measurable measurable_id
  exact (RepIndep.repIndep_main d hd (P.prod (gaussianReal 0 1)) _ _ hH' measurable_snd hClaw hind).2

/-- ROOTLAW: `Law(rooted field|_{B(z,r)∖{z}}) ≪ Law(translated Φ_{·,C}|_{B(z,r)∖{z}})` for every LGF `H`. Closes the
route node `LM:s5-rooted-law` (route GCR B3; LM l. 374–381: "adding their common deterministic logarithmic singularity
and restricting to the punctured ball preserves equivalence"). -/
theorem map_rootField_punc_ac (hd : 2 ≤ d) (Q : ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (H : Ω → DistRd d) (hH : IsWholeSpaceLGF H P) (z : Rd d) (r : ℝ) (hr : 0 < r) :
    (hatP d).map (fun p => restrictTo (puncBall hd z r hr).1 (rootField Q z p)) ≪
      (P.prod (gaussianReal 0 1)).map (fun p => restrictTo (puncBall hd z r hr).1 (psiField Q z H p)) := by
  set W := (puncBall hd z r hr).1 with hW
  let B : TopologicalSpace.Opens (Rd d) := ⟨ball z r, isOpen_ball⟩
  have hWB : W ≤ B := fun y hy => hy.1
  set L : DistRd d := GMCTilings.distOfFun (GMCTilings.logIns Q z) with hL
  set S : DistRd d := GMCTilings.distOfFun (rootSmooth d Q z) with hS
  have hl := GMCTilings.locallyIntegrable_logIns (by omega : 1 ≤ d) Q z
  have hs := locallyIntegrable_rootSmooth hd Q z
  -- the pushforward `Ψ u = u|_W + L|_W` from `𝒟'(B)` to `𝒟'(W)`
  let Ψ : DistOn B → DistOn W := fun u => restrictOn hWB u + restrictTo W L
  have hΨ : Measurable Ψ :=
    (rootLaw_measurable_distOn_add_right (restrictTo W L)).comp (measurable_restrictOn hWB)
  have hΨe : ∀ g : DistRd d, Ψ (restrictTo B g) = restrictTo W (g + L) := fun g => by
    show restrictOn hWB (restrictTo B g) + restrictTo W L = _
    rw [restrictOn_restrictTo, restrictTo_add]
  -- step 1: the tilt
  have h1 := map_restrictTo_rootField_ac_tilt hd Q z W
  have eT : GMCTilings.distOfFun (fun y => GMCTilings.logIns Q z y + rootSmooth d Q z y) = S + L := by
    rw [rootLaw_distOfFun_add hl hs, add_comm]
  rw [eT] at h1
  -- step 2: factor through `𝒟'(B)`
  have e2 : (hatHLaw d hd).map (fun g => restrictTo W (g + (S + L))) =
      ((hatHLaw d hd).map (fun g => restrictTo B (g + S))).map Ψ := by
    have hm : Measurable fun g : DistRd d => restrictTo B (g + S) :=
      (measurable_restrictTo B).comp (rootLaw_measurable_add_right S)
    rw [Measure.map_map hΨ hm]
    congr 1
    funext g
    simp only [Function.comp, hΨe, add_assoc]
  rw [e2] at h1
  -- step 3: `s_z` is a Cameron–Martin shift on `B`
  have hBc : IsCompact (closure (B : Set (Rd d))) :=
    (isCompact_closedBall z r).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  have h3 := (hatHLaw_map_restrictTo_add_distOfFun_ac hd isOpen_univ hBc (subset_univ _) hs
    (contDiff_rootSmooth hd Q z).contDiffOn).map hΨ
  -- step 4: `hatHLaw ≪ Law(H(·−z) + C)`
  have hmeasH : Measurable fun p : Ω × ℝ => addConst (affineComp 1 (-z) (H p.1)) p.2 :=
    ((hH.affineComp one_pos (-z)).measurable.comp measurable_fst).addConst measurable_snd
  have h4 := (hatHLaw_ac_map_translate hd P H hH z).map (hΨ.comp (measurable_restrictTo B))
  rw [Measure.map_map (hΨ.comp (measurable_restrictTo B)) hmeasH] at h4
  have e4 : (Ψ ∘ restrictTo B) ∘ (fun p : Ω × ℝ => addConst (affineComp 1 (-z) (H p.1)) p.2) =
      fun p => restrictTo W (psiField Q z H p) := by
    funext p
    simp only [Function.comp, hΨe, psiField]
    rfl
  rw [e4] at h4
  rw [Measure.map_map hΨ (measurable_restrictTo B)] at h3
  exact h1.trans (h3.trans h4)

end LocalMeasureNonexistence.Root
