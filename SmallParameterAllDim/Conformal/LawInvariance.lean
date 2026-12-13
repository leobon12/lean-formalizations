import SmallParameterAllDim.Conformal.Pullback
import HigherDimLQGMetric.Frozen.IsWholeSpaceLGF
import HigherDimLQGMetric.Field.Measurable
import HigherDimLQGMetric.LGF.Invariance
import HigherDimLQGMetric.Markov.LogPot
import LQGMetric.Field.KilledHeatLaw
import Mathlib.MeasureTheory.Constructions.Projective

/-!
# Local law invariance of the whole-space LGF under Möbius pullback (packet C3 of `blueprint/C.md`)

Source: website note [C] (`source/inputs/refC-website-higher-dimensional-conformal-covariance.pdf`), Lemma 3.1 (local
Möbius invariance, p. 8), first part, via the distance identity (3.2) `|ψx − ψy| = |x − y| (J_ψ(x) J_ψ(y))^{1/(2d)}`.
Port of SmallGammaGeodesics' planar `SGG/CC/ExtensionMobius.lean` (`neg_log_norm_leftInv_sub`, `logCov_confPull_eq` :151,
`map_confPull_eq_of_isMobius` :256) and of the pattern of HigherDimLQGContinuity's `Rotation/Field.lean`
(`testRotPull0`, `logCovRd_testRotPull0`, `isWholeSpaceLGF_rotDistRd`, :121–154), with the Möbius class `IsMobNbhd`
(`Conformal/Defs.lean`) in place of a Möbius formula `(az + b)/(cz + d)`:

* `norm_sub_sq_eq_leftInv`, `neg_log_norm_leftInv_sub`: for `x, y ∈ ϕ(W)` and any left inverse `ψ` of `ϕ` on `W`,
  `‖x − y‖² = σ(ψx) σ(ψy) ‖ψx − ψy‖²`, hence `−log‖ψx − ψy‖ = −log‖x − y‖ + L(x) + L(y)` with `L = ½ log σ∘ψ`
  (`mobCorr`), continuous on `ϕ(W)`;
* `logCovRd_mobPull_eq`: `logCovRd τf τg = logCovRd f g` for mean-zero `f, g` supported in `ϕ(W)` and their pullbacks
  `τf, τg` (two changes of variables `IsMobPull.integral_mul'`; the `L`-terms die against the mean-zero tests);
* `map_mobPull_eq_family` (any index type) and **`map_mobPull_eq`** (indexed by the mean-zero tests supported in `ϕ(V)`,
  `MobTest0On d (ϕ '' V)`): for every whole-space LGF `h`, the processes `g ↦ ⟨h, τg⟩` and `g ↦ ⟨h, g⟩` have the same
  law (centred Gaussian processes with equal covariances; `LQGMetric.KilledHeat.map_restrict_eq_of_gaussian` on finite
  index sets, then `IsProjectiveLimit.unique`). `map_mobPullTest_eq` is the version with the explicit pullback
  `mobPullTest` of C2.

Every statement holds in every dimension `d` (in `d = 0` the log covariance vanishes, `logCovRd_dim_zero`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Function

namespace SmallParameterAllDim.Mob

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ} {ϕ ψ : Rd d → Rd d} {σ : Rd d → ℝ} {W V : Set (Rd d)}

/-! ## 1. The distance identity read through the left inverse -/

section Identity

/-- `‖x − y‖² = σ(ψx) σ(ψy) ‖ψx − ψy‖²` on `ϕ(W)` (the distance identity of `IsMobNbhd` at `ψx, ψy`). -/
theorem norm_sub_sq_eq_leftInv (hϕ : IsMobNbhd ϕ σ W V) (hψ : ∀ x ∈ W, ψ (ϕ x) = x) {x y : Rd d}
    (hx : x ∈ ϕ '' W) (hy : y ∈ ϕ '' W) :
    ‖x - y‖ ^ 2 = σ (ψ x) * σ (ψ y) * ‖ψ x - ψ y‖ ^ 2 := by
  have h := hϕ.dist_sq (ψ x) (leftInv_mem hψ hx) (ψ y) (leftInv_mem hψ hy)
  rwa [apply_leftInv hψ hx, apply_leftInv hψ hy] at h

/-- The correction `L = ½ log σ∘ψ` of the Möbius identity for the log kernel. -/
def mobCorr (σ : Rd d → ℝ) (ψ : Rd d → Rd d) (x : Rd d) : ℝ := Real.log (σ (ψ x)) / 2

/-- **The Möbius identity for the log kernel** ([C] (3.2), p. 8): `−log‖ψx − ψy‖ = −log‖x − y‖ + L(x) + L(y)` on
`ϕ(W)`, for `x ≠ y`, `L = mobCorr σ ψ`. -/
theorem neg_log_norm_leftInv_sub (hϕ : IsMobNbhd ϕ σ W V) (hψ : ∀ x ∈ W, ψ (ϕ x) = x) {x y : Rd d}
    (hx : x ∈ ϕ '' W) (hy : y ∈ ϕ '' W) (hxy : x ≠ y) :
    -Real.log ‖ψ x - ψ y‖ = -Real.log ‖x - y‖ + mobCorr σ ψ x + mobCorr σ ψ y := by
  have h := norm_sub_sq_eq_leftInv hϕ hψ hx hy
  have ha : σ (ψ x) ≠ 0 := (hϕ.scale_pos _ (leftInv_mem hψ hx)).ne'
  have hb : σ (ψ y) ≠ 0 := (hϕ.scale_pos _ (leftInv_mem hψ hy)).ne'
  have hc : ‖ψ x - ψ y‖ ≠ 0 := by
    intro h0
    rw [h0] at h
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, pow_eq_zero_iff,
      norm_eq_zero] at h
    exact hxy (sub_eq_zero.1 h)
  have hl := congrArg Real.log h
  rw [Real.log_pow, Real.log_mul (mul_ne_zero ha hb) (pow_ne_zero _ hc), Real.log_mul ha hb,
    Real.log_pow] at hl
  unfold mobCorr
  push_cast at hl
  linarith

/-- `L = ½ log σ∘ψ` is continuous on `ϕ(W)`. -/
theorem continuousOn_mobCorr (hϕ : IsMobNbhd ϕ σ W V) (hψ : ∀ x ∈ W, ψ (ϕ x) = x) :
    ContinuousOn (mobCorr σ ψ) (ϕ '' W) := by
  have hσψ : ContinuousOn (fun x => σ (ψ x)) (ϕ '' W) :=
    hϕ.contDiffOn_scale.continuousOn.comp (hϕ.continuousOn_leftInverse hψ) fun _ hx => leftInv_mem hψ hx
  exact (hσψ.log fun x hx => (hϕ.scale_pos _ (leftInv_mem hψ hx)).ne').div_const 2

end Identity

/-! ## 2. Invariance of the log covariance -/

section Cov

/-- `w ↦ g(w) (−log‖z − w‖)` is integrable for a test function `g` (`d ≥ 1`; the log kernel is locally integrable,
`HigherDimLQGMetric.markov_locallyIntegrable_log_norm`). -/
theorem integrable_mul_neg_log_norm_sub (hd : 1 ≤ d) (g : TestRd d) (z : Rd d) :
    Integrable fun w => g w * -Real.log ‖z - w‖ := by
  have hcs : HasCompactSupport fun u : Rd d => g (u + z) :=
    g.hasCompactSupport.comp_homeomorph (Homeomorph.addRight z)
  have hF : Integrable fun u : Rd d => g (u + z) • Real.log ‖u‖ :=
    (markov_locallyIntegrable_log_norm hd).integrable_smul_left_of_hasCompactSupport
      (g.continuous.comp (continuous_id.add continuous_const)) hcs
  refine (hF.comp_sub_right z).neg.congr (Eventually.of_forall fun w => ?_)
  simp only [Pi.neg_apply, smul_eq_mul, sub_add_cancel, norm_sub_rev w z]
  ring

/-- **Möbius invariance of the log covariance on mean-zero test functions** ([C] Lemma 3.1, p. 8; planar model
`SmallGammaGeodesics.CC.logCov_confPull_eq`): for `f, g` mean-zero and supported in `ϕ(W)` with pullbacks `τf, τg`
(`IsMobPull`), `logCovRd τf τg = logCovRd f g`. -/
theorem logCovRd_mobPull_eq (hϕ : IsMobNbhd ϕ σ W V) {f g τf τg : TestRd d}
    (hf : tsupport (f : Rd d → ℝ) ⊆ ϕ '' W) (hf0 : ∫ z, f z = 0)
    (hg : tsupport (g : Rd d → ℝ) ⊆ ϕ '' W) (hg0 : ∫ w, g w = 0)
    (hτf : IsMobPull ϕ σ W f τf) (hτg : IsMobPull ϕ σ W g τg) :
    logCovRd τf τg = logCovRd f g := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact (logCovRd_dim_zero _ _).trans (logCovRd_dim_zero _ _).symm
  have : NeZero d := ⟨hd.ne'⟩
  set ψ := invFunOn ϕ W with hψdef
  have hψ : ∀ z ∈ W, ψ (ϕ z) = z := fun _ hz => hϕ.injOn.leftInvOn_invFunOn hz
  have hWo : IsOpen (ϕ '' W) := hϕ.isOpen_image hϕ.isOpen_W subset_rfl
  -- step 1: two changes of variables
  have hcv : logCovRd τf τg = ∫ z, f z * ∫ w, g w * -Real.log ‖ψ z - ψ w‖ := by
    unfold logCovRd
    have hin : ∀ u : Rd d, ∫ v, τf u * -Real.log ‖u - v‖ * τg v =
        τf u * ∫ y, g y * -Real.log ‖u - ψ y‖ := by
      intro u
      have e : (fun v => τf u * -Real.log ‖u - v‖ * τg v) =
          fun v => τf u * (τg v * -Real.log ‖u - v‖) := by
        funext v
        ring
      rw [e, integral_const_mul, hτg.integral_mul' hϕ hψ hg (fun v => -Real.log ‖u - v‖)]
    simp_rw [hin]
    exact hτf.integral_mul' hϕ hψ hf (fun u => ∫ y, g y * -Real.log ‖u - ψ y‖)
  -- step 2: the inner integral
  set L := mobCorr σ ψ with hL
  set K : ℝ := ∫ w, g w * L w with hK
  have hgi : Integrable (g : Rd d → ℝ) := g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport
  have hfi : Integrable (f : Rd d → ℝ) := f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  have hgL : Integrable fun w => g w * L w := by
    have hcont : ContinuousOn (fun w => g w * L w) (ϕ '' W) :=
      g.continuous.continuousOn.mul (continuousOn_mobCorr hϕ hψ)
    refine Continuous.integrable_of_hasCompactSupport
      (hcont.continuous_of_tsupport_subset hWo ((tsupport_mul_subset_left).trans hg)) ?_
    exact g.hasCompactSupport.mul_right
  have hinner : ∀ z ∈ ϕ '' W,
      ∫ w, g w * -Real.log ‖ψ z - ψ w‖ = (∫ w, g w * -Real.log ‖z - w‖) + K := by
    intro z hz
    have hpt : (fun w => g w * -Real.log ‖ψ z - ψ w‖) =ᵐ[volume]
        fun w => g w * -Real.log ‖z - w‖ + (g w * L z + g w * L w) := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := (volume : Measure (Rd d))) z)]
        with w hw
      by_cases hwW : w ∈ ϕ '' W
      · have hzw : z ≠ w := fun h => hw (h ▸ rfl)
        rw [neg_log_norm_leftInv_sub hϕ hψ hz hwW hzw]
        ring
      · have hgw : g w = 0 := image_eq_zero_of_notMem_tsupport fun h => hwW (hg h)
        rw [hgw]
        ring
    have hI1 : Integrable fun w => g w * -Real.log ‖z - w‖ := integrable_mul_neg_log_norm_sub hd g z
    have hI2 : Integrable fun w => g w * L z := hgi.mul_const _
    have hI23 : Integrable fun w => g w * L z + g w * L w := hI2.add hgL
    rw [integral_congr_ae hpt, integral_add hI1 hI23, integral_add hI2 hgL,
      integral_mul_const, hg0, zero_mul, zero_add]
  -- step 3: the outer integral
  have houter : (fun z => f z * ∫ w, g w * -Real.log ‖ψ z - ψ w‖) =
      fun z => f z * K + f z * ∫ w, g w * -Real.log ‖z - w‖ := by
    funext z
    by_cases hz : z ∈ ϕ '' W
    · rw [hinner z hz]
      ring
    · have : f z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (hf h)
      rw [this]
      ring
  rw [hcv, houter, integral_add_of_integral_eq_zero (hfi.mul_const K)
    (by rw [integral_mul_const, hf0, zero_mul])]
  unfold logCovRd
  congr 1
  funext z
  rw [← integral_const_mul]
  congr 1
  funext w
  ring

end Cov

/-! ## 3. The law statement -/

section Law

/-- The mean-zero test functions supported in `U` (the index set of the pairing processes of C3). -/
def MobTest0On (d : ℕ) (U : Set (Rd d)) : Type := {g : TestRd0 d // tsupport (g.1 : Rd d → ℝ) ⊆ U}

/-- **C3, general index** ([C] Lemma 3.1, p. 8): for any family of mean-zero test functions `g i` supported in `ϕ(W)`
with pullbacks `τ i` (`IsMobPull`), and every whole-space LGF `h`, the processes `i ↦ ⟨h, τ i⟩` and `i ↦ ⟨h, g i⟩`
have the same law on `ι → ℝ`. -/
theorem map_mobPull_eq_family (hϕ : IsMobNbhd ϕ σ W V) {ι : Type*} (g τ : ι → TestRd d)
    (hg : ∀ i, tsupport (g i : Rd d → ℝ) ⊆ ϕ '' W) (hg0 : ∀ i, ∫ x, g i x = 0)
    (hτ : ∀ i, IsMobPull ϕ σ W (g i) (τ i)) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DistRd d} (hh : IsWholeSpaceLGF h P) :
    P.map (fun ω i => h ω (τ i)) = P.map (fun ω i => h ω (g i)) := by
  have : Nonempty (TestRd0 d) := ⟨⟨0, by simp⟩⟩
  have := hh.gaussian.isProbabilityMeasure
  let G0 : ι → TestRd0 d := fun i => ⟨g i, hg0 i⟩
  let T0 : ι → TestRd0 d := fun i => ⟨τ i, by rw [(hτ i).integral_eq hϕ (hg i), hg0 i]⟩
  have hX : IsGaussianProcess (fun i ω => h ω (T0 i).1) P := hh.gaussian.comp_right T0
  have hY : IsGaussianProcess (fun i ω => h ω (G0 i).1) P := hh.gaussian.comp_right G0
  have hm : ∀ i, ∫ ω, h ω (T0 i).1 ∂P = ∫ ω, h ω (G0 i).1 ∂P :=
    fun i => (hh.centered _).trans (hh.centered _).symm
  have hc : ∀ i j, cov[fun ω => h ω (T0 i).1, fun ω => h ω (T0 j).1; P] =
      cov[fun ω => h ω (G0 i).1, fun ω => h ω (G0 j).1; P] := by
    intro i j
    rw [hh.covariance_eq, hh.covariance_eq]
    exact logCovRd_mobPull_eq hϕ (hg i) (hg0 i) (hg j) (hg0 j) (hτ i) (hτ j)
  have hXm : Measurable fun ω (i : ι) => h ω (τ i) :=
    measurable_pi_iff.2 fun _ => (measurable_distOn_apply _).comp hh.measurable
  have hYm : Measurable fun ω (i : ι) => h ω (g i) :=
    measurable_pi_iff.2 fun _ => (measurable_distOn_apply _).comp hh.measurable
  have hfin : ∀ I : Finset ι,
      (P.map fun ω (i : ι) => h ω (τ i)).map I.restrict =
        (P.map fun ω (i : ι) => h ω (g i)).map I.restrict := by
    intro I
    rw [Measure.map_map (Finset.measurable_restrict I) hXm,
      Measure.map_map (Finset.measurable_restrict I) hYm]
    exact LQGMetric.KilledHeat.map_restrict_eq_of_gaussian hX hY hm hc I
  exact IsProjectiveLimit.unique
    (P := fun I => (P.map fun ω (i : ι) => h ω (g i)).map I.restrict) hfin (fun _ => rfl)

/-- **C3: local law invariance under Möbius pullback** ([C] Lemma 3.1, p. 8; planar model
`SmallGammaGeodesics.CC.map_confPull_eq_of_isMobius`). For `IsMobNbhd ϕ σ W V`, any choice `τ` of pullbacks
(`IsMobPull`; unique by `IsMobPull.eq`) and every whole-space LGF `h` on any probability space, the pairing processes
`g ↦ ⟨h, τg⟩` (the pairings of `h∘ϕ⁻¹` on `ϕ(V)`) and `g ↦ ⟨h, g⟩`, indexed by the mean-zero test functions supported
in `ϕ(V)`, have the same law. -/
theorem map_mobPull_eq (hϕ : IsMobNbhd ϕ σ W V) (τ : MobTest0On d (ϕ '' V) → TestRd d)
    (hτ : ∀ g, IsMobPull ϕ σ W g.1.1 (τ g)) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DistRd d} (hh : IsWholeSpaceLGF h P) :
    P.map (fun ω (g : MobTest0On d (ϕ '' V)) => h ω (τ g)) =
      P.map (fun ω (g : MobTest0On d (ϕ '' V)) => h ω g.1.1) :=
  map_mobPull_eq_family hϕ (fun g => g.1.1) τ (fun g => g.2.trans hϕ.image_subset) (fun g => g.1.2) hτ hh

/-- **C3 with the explicit pullback** `mobPullTest` of C2. -/
theorem map_mobPullTest_eq (hϕ : IsMobNbhd ϕ σ W V) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DistRd d} (hh : IsWholeSpaceLGF h P) :
    P.map (fun ω (g : MobTest0On d (ϕ '' V)) => h ω (mobPullTest hϕ g.1.1 (g.2.trans hϕ.image_subset))) =
      P.map (fun ω (g : MobTest0On d (ϕ '' V)) => h ω g.1.1) :=
  map_mobPull_eq hϕ _ (fun _ => isMobPull_mobPullTest hϕ _ _) hh

end Law

end SmallParameterAllDim.Mob
