import HigherDimLQGContinuity.Concentration.Shift
import HigherDimLQGContinuity.Param.Defs
import PositiveQMetric.Lit.CMEquivalence
import ConformalDimension.Inputs.Proper
import HigherDimLQGMetric.Sec8.Geod
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.BoundedVariation
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-!
# G Lemma 4.1 for the pair `(0, e₁)`: almost-sure uniqueness of the geodesic (packet PG-L41 of `planning/PLAN-G.md`)

G = `source/transverse-geodesics-every-dimension-2026-10-26.pdf`, Lemma 4.1 (p. 11–12, txt l. 583–604), global sentence,
pair `(0, e₁)` only (PLAN-G finding PG-S2), every fixed subcritical `ξ` (no smallness), every `d ≥ 2`.

Main result: `ae_existsUnique_constSpeedGeod`.

Route (G's proof, made explicit):
1. A countable family of smooth compactly supported bumps `bumpFn d n` (`n = ⟪k, m⟫`: centre `denseSeq k`, radii
   `1/(2(m+1)) < 1/(m+1)`) that detects points: for `x` and `r > 0` some bump is positive at `x` and vanishes off
   `B(x, r)` (`exists_bumpFn`). Each is replaced by its unit-sphere-pinned representative
   `psiOf φ = φ - ∫ φ d(unitSphereProb d)`, so that `shiftNorm g (t • φ) = g + t ψ` (`shiftNorm_smul_eq`).
2. On the Weyl event (axiom (III)), `t ↦ G_g(t) = log D_{g + tψ}(0, e₁)` is `ξ‖ψ‖_∞`-Lipschitz
   (`logShift_lipschitzWith`; HDC's `log_le_add_log_of_weylScale`), and for every constant-speed geodesic `η` of `D_g`
   the competitor bound `G_g(t) ≤ G_g(0) + ξ t ∫ψ dν_η + (ξ t ‖ψ‖_∞)²` holds (`logShift_le`; HDC's
   `weylScale_le_of_isConstSpeedGeod`), so where `G_g` is differentiable at `0` its derivative is `ξ ∫ψ dν_η` for EVERY
   such `η` (`hasDerivAt_logShift`; the HDC proof of `hasDerivAt_logRhoFrame_of_isConstSpeedGeod` with the frame
   vector replaced by `ψ`).
3. Almost surely `G_{h}` is differentiable at `0` (`ae_differentiableAt_logShift`): Rademacher on `ℝ` gives
   differentiability at a.e. `t` for each `ω`; differentiability at `t` is the event `g + tψ ∈ A`, where `A` is the
   MEASURABLE set of fields whose rational difference quotients at `0` converge (`hasDerivAt_of_tendsto_ratSlope`,
   `exists_tendsto_ratSlope_of_differentiableAt`; continuity of `G_g` makes the rational criterion exact), because
   `G_{g + tψ}(q) = G_g(t + q)` exactly (`addFun` is additive: no Weyl composition is needed here). Fubini on
   `Ω × ℝ` picks one `t₀` with `P(h + t₀ψ ∈ A) = 1`, and the Cameron–Martin equivalence of PositiveQMetric
   (`cameronMartin_observation_equivalence`, observation `id`) moves it to `t = 0`.
4. So all geodesics have the same `∫ ψ_n dν` for every `n`, hence the same `∫ φ_n dν`; a point of one geodesic off
   the other would be detected by a bump (`pathInt_pos`), so the images agree, and the constant-speed parametrization
   is determined by the image (`D(0, η t) = t D(0, e₁)`): `eq_of_pathInt_bump_eq`.
5. Existence: properness (`ConformalDimension.strong_proper`) and HDM's `sec8_exists_constSpeedGeod`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set

namespace SmallParameterAllDim.G

open HigherDimLQGMetric HigherDimLQGContinuity
open HigherDimLFPP (Rd e₁)

variable {d : ℕ}

/-! ## 1. Derivatives from rational difference quotients -/

/-- If `φ` is differentiable at `t`, its rational difference quotients at `t` converge. -/
theorem exists_tendsto_ratSlope_of_differentiableAt {φ : ℝ → ℝ} {t : ℝ}
    (hφ : DifferentiableAt ℝ φ t) :
    ∃ c : ℝ, Tendsto (fun q : ℚ => ((q : ℝ))⁻¹ * (φ (t + q) - φ t)) (𝓝[≠] 0) (𝓝 c) := by
  refine ⟨deriv φ t, ?_⟩
  have h1 := hasDerivAt_iff_tendsto_slope_zero.1 hφ.hasDerivAt
  have h2 : Tendsto (fun q : ℚ => (q : ℝ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h3 := (Rat.continuous_coe_real.tendsto (0 : ℚ)).mono_left
        (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℚ)))
      simpa using h3
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact Rat.cast_ne_zero.2 hq
  have h1' : Tendsto (fun s : ℝ => s⁻¹ * (φ (t + s) - φ t)) (𝓝[≠] 0) (𝓝 (deriv φ t)) := by
    simpa [smul_eq_mul] using h1
  exact h1'.comp h2

/-- For a continuous `φ`, convergence of the rational difference quotients at `t` gives the derivative. -/
theorem hasDerivAt_of_tendsto_ratSlope {φ : ℝ → ℝ} (hφ : Continuous φ) {t c : ℝ}
    (hc : Tendsto (fun q : ℚ => ((q : ℝ))⁻¹ * (φ (t + q) - φ t)) (𝓝[≠] 0) (𝓝 c)) :
    HasDerivAt φ c t := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [smul_eq_mul]
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hq⟩ := (Metric.tendsto_nhdsWithin_nhds.1 hc) (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun x hx hxδ => ?_⟩
  have hx0 : x ≠ 0 := hx
  set S : ℝ → ℝ := fun s => s⁻¹ * (φ (t + s) - φ t) with hS
  have hSc : ContinuousAt S x := by
    simp only [hS]
    exact (continuousAt_inv₀ hx0).mul
      ((hφ.comp (continuous_const.add continuous_id)).continuousAt.sub continuousAt_const)
  have hev : ∀ᶠ y in 𝓝 x, dist (S y) (S x) < ε / 2 ∧ y ≠ 0 ∧ dist y 0 < δ :=
    ((Metric.tendsto_nhds.1 hSc) (ε / 2) (half_pos hε)).and
      ((eventually_ne_nhds hx0).and (Metric.isOpen_ball.eventually_mem hxδ))
  obtain ⟨U, hUx, hU⟩ := hev.exists_mem
  obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.1 hUx
  obtain ⟨q, hqV⟩ := Rat.denseRange_cast.exists_mem_open hVo ⟨x, hxV⟩
  obtain ⟨h1, h2, h3⟩ := hU _ (hVU hqV)
  have hq0 : q ≠ 0 := fun e => h2 (by simp [e])
  have hqδ : dist q 0 < δ := by
    rw [← Rat.dist_cast]
    simpa using Metric.mem_ball.1 h3
  have h4 : dist (S q) c < ε / 2 := hq hq0 hqδ
  calc dist (S x) c ≤ dist (S x) (S q) + dist (S q) c := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by
        rw [dist_comm] at h1
        exact add_lt_add h1 h4
    _ = ε := add_halves ε

/-! ## 2. A countable family of detecting bumps -/

/-- The `n`-th bump, `n = ⟪k, m⟫`: centre `denseSeq k`, `rIn = 1/(2(m+1))`, `rOut = 1/(m+1)`. -/
def bump (d n : ℕ) : ContDiffBump (TopologicalSpace.denseSeq (Rd d) n.unpair.1) where
  rIn := 1 / ((n.unpair.2 : ℝ) + 1) / 2
  rOut := 1 / ((n.unpair.2 : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := half_lt_self (by positivity)

/-- The `n`-th bump as a continuous function. -/
def bumpFn (d n : ℕ) : C(Rd d, ℝ) := ⟨bump d n, (bump d n).continuous⟩

theorem bumpFn_contDiff (n : ℕ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (bumpFn d n) :=
  (bump d n).contDiff

theorem bumpFn_hasCompactSupport (n : ℕ) : HasCompactSupport (bumpFn d n) :=
  (bump d n).hasCompactSupport

theorem bumpFn_nonneg (n : ℕ) (x : Rd d) : 0 ≤ bumpFn d n x := (bump d n).nonneg

/-- The bumps detect points: for `x` and `r > 0` some bump is positive at `x` and vanishes off `B(x, r)`. -/
theorem exists_bumpFn (x : Rd d) {r : ℝ} (hr : 0 < r) :
    ∃ n : ℕ, 0 < bumpFn d n x ∧ ∀ y : Rd d, r ≤ dist y x → bumpFn d n y = 0 := by
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hr)
  set ρ : ℝ := 1 / ((m : ℝ) + 1) with hρ
  have hρ0 : 0 < ρ := by positivity
  obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq (Rd d)).exists_dist_lt x (half_pos hρ0)
  refine ⟨Nat.pair k m, ?_, ?_⟩
  · have h1 : bumpFn d (Nat.pair k m) x = 1 := by
      refine (bump d (Nat.pair k m)).one_of_mem_closedBall ?_
      rw [Metric.mem_closedBall]
      show dist x (TopologicalSpace.denseSeq (Rd d) (Nat.pair k m).unpair.1) ≤
        1 / (((Nat.pair k m).unpair.2 : ℝ) + 1) / 2
      rw [Nat.unpair_pair]
      exact hk.le
    rw [h1]
    exact one_pos
  · intro y hy
    refine (bump d (Nat.pair k m)).zero_of_le_dist ?_
    show 1 / (((Nat.pair k m).unpair.2 : ℝ) + 1) ≤
      dist y (TopologicalSpace.denseSeq (Rd d) (Nat.pair k m).unpair.1)
    simp only [Nat.unpair_pair]
    have h1 := dist_triangle y (TopologicalSpace.denseSeq (Rd d) k) x
    rw [dist_comm (TopologicalSpace.denseSeq (Rd d) k) x] at h1
    rw [← hρ]
    linarith

/-! ## 3. Path integrals and the separation of geodesics -/

/-- `∫ f dν_η = ∫_0^1 f(η(s)) ds` (the path measure of HDC, written as an interval integral). -/
def pathInt (f : C(Rd d, ℝ)) (η : C(unitInterval, Rd d)) : ℝ :=
  ∫ s in (0 : ℝ)..1, f (η (projIcc 0 1 zero_le_one s))

theorem continuous_pathInt_integrand (f : C(Rd d, ℝ)) (η : C(unitInterval, Rd d)) :
    Continuous fun s : ℝ => f (η (projIcc 0 1 zero_le_one s)) :=
  f.continuous.comp (continuous_pathParam η)

/-- A nonnegative `f` positive at a point of the path has positive path integral. -/
theorem pathInt_pos {f : C(Rd d, ℝ)} (hf0 : ∀ x, 0 ≤ f x) {η : C(unitInterval, Rd d)}
    {t : unitInterval} (ht : 0 < f (η t)) : 0 < pathInt f η := by
  have hFc := continuous_pathInt_integrand f η
  unfold pathInt
  rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun s => hf0 _)
    (hFc.intervalIntegrable 0 1)]
  refine ⟨zero_lt_one, ?_⟩
  set U := Function.support fun s : ℝ => f (η (projIcc 0 1 zero_le_one s)) with hU
  have hUo : IsOpen U := hFc.isOpen_support
  have htU : (t : ℝ) ∈ U := by
    show f (η (projIcc 0 1 zero_le_one (t : ℝ))) ≠ 0
    rw [projIcc_val zero_le_one t]
    exact ht.ne'
  have htcl : (t : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact t.2
  have hne : (U ∩ Ioo (0 : ℝ) 1).Nonempty := mem_closure_iff.1 htcl U hUo htU
  calc (0 : ENNReal) < volume (U ∩ Ioo (0 : ℝ) 1) := (hUo.inter isOpen_Ioo).measure_pos volume hne
    _ ≤ volume (U ∩ Ioc (0 : ℝ) 1) := measure_mono (inter_subset_inter_right _ Ioo_subset_Ioc_self)

/-- **Separation of geodesics** (deterministic): two constant-speed geodesics from `0` to `e₁` of the same metric with
equal path integrals of every bump are equal. -/
theorem eq_of_pathInt_bump_eq (hd : 1 ≤ d) {ρ : ContMetric d} {η η' : C(unitInterval, Rd d)}
    (hη : IsConstSpeedGeod ρ 0 (e₁ d) η) (hη' : IsConstSpeedGeod ρ 0 (e₁ d) η')
    (hI : ∀ n : ℕ, pathInt (bumpFn d n) η = pathInt (bumpFn d n) η') : η = η' := by
  have hL : 0 < ρ.1 (0, e₁ d) := ρ.apply_pos (HigherDimLFPP.e₁_ne_zero (by omega)).symm
  have hmem : ∀ t : unitInterval, ∃ t' : unitInterval, η t = η' t' := by
    intro t
    by_contra hne
    push Not at hne
    have hcl : IsClosed (range η') := (isCompact_range η'.continuous).isClosed
    have hx : η t ∈ (range η')ᶜ := fun ⟨t', ht'⟩ => hne t' ht'.symm
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl _ hx
    obtain ⟨n, hpos, hzero⟩ := exists_bumpFn (d := d) (η t) hr
    have h1 : pathInt (bumpFn d n) η' = 0 := by
      unfold pathInt
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s _ => ?_]
      · simp
      · refine hzero _ ?_
        by_contra hlt
        push Not at hlt
        exact hball (Metric.mem_ball.2 hlt) ⟨_, rfl⟩
    have h2 := pathInt_pos (bumpFn_nonneg n) hpos
    rw [hI n, h1] at h2
    exact lt_irrefl _ h2
  ext1 t
  obtain ⟨t', ht'⟩ := hmem t
  have e1 := hη.2.2 0 t
  have e2 := hη'.2.2 0 t'
  rw [hη.1] at e1
  rw [hη'.1, ← ht', e1] at e2
  have htt : (t : ℝ) = t' := by
    have h3 : |((0 : unitInterval) : ℝ) - t| = |((0 : unitInterval) : ℝ) - t'| :=
      mul_right_cancel₀ hL.ne' e2
    simp only [Set.Icc.coe_zero, zero_sub, abs_neg] at h3
    rwa [abs_of_nonneg t.2.1, abs_of_nonneg t'.2.1] at h3
  rw [ht', Subtype.ext htt]

/-! ## 4. Pinned shifts -/

/-- The unit-sphere-pinned representative `ψ = φ - ∫ φ d(unitSphereProb d)`. -/
def psiOf (φ : C(Rd d, ℝ)) : C(Rd d, ℝ) :=
  φ - ContinuousMap.const (Rd d) (∫ u, φ u ∂(unitSphereProb d))

theorem addFun_addFun (g : DistRd d) (f₁ f₂ : C(Rd d, ℝ)) :
    addFun (addFun g f₁) f₂ = addFun g (f₁ + f₂) := by
  simp only [addFun, ofCont_add, add_assoc]

/-- The normalized Cameron–Martin shift by `t φ` is the plain shift by `t ψ`. -/
theorem shiftNorm_smul_eq (g : DistRd d) (φ : C(Rd d, ℝ)) (t : ℝ) :
    shiftNorm g (t • φ) = addFun g (t • psiOf φ) := by
  unfold shiftNorm addConst
  rw [addFun_addFun]
  congr 1
  ext u
  simp only [psiOf, ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
    ContinuousMap.const_apply, smul_eq_mul, integral_const_mul]
  ring

theorem pathInt_psiOf (φ : C(Rd d, ℝ)) (η : C(unitInterval, Rd d)) :
    pathInt (psiOf φ) η = pathInt φ η - ∫ u, φ u ∂(unitSphereProb d) := by
  unfold pathInt psiOf
  simp only [ContinuousMap.sub_apply, ContinuousMap.const_apply]
  rw [intervalIntegral.integral_sub ((continuous_pathInt_integrand φ η).intervalIntegrable 0 1)
    intervalIntegrable_const, intervalIntegral.integral_const]
  simp

/-! ## 5. The log distance along a shift direction -/

/-- `G_g(s) = log D_{g + sψ}(0, e₁)`. -/
def logShift (D : DistRd d → ContMetric d) (ψ : C(Rd d, ℝ)) (g : DistRd d) (s : ℝ) : ℝ :=
  Real.log ((D (addFun g (s • ψ))).1 (0, e₁ d))

theorem logShift_shift (D : DistRd d → ContMetric d) (ψ : C(Rd d, ℝ)) (g : DistRd d) (t s : ℝ) :
    logShift D ψ (addFun g (t • ψ)) s = logShift D ψ g (t + s) := by
  unfold logShift
  rw [addFun_addFun, add_smul]

theorem logShift_zero (D : DistRd d → ContMetric d) (ψ : C(Rd d, ℝ)) (g : DistRd d) :
    logShift D ψ g 0 = Real.log ((D g).1 (0, e₁ d)) := by
  unfold logShift
  rw [zero_smul, addFun_zero]

theorem measurable_logShift {D : DistRd d → ContMetric d} (hD : Measurable D) (ψ : C(Rd d, ℝ)) :
    Measurable fun p : DistRd d × ℝ => logShift D ψ p.1 p.2 := by
  have hm : Measurable fun p : DistRd d × ℝ => addFun p.1 (p.2 • ψ) :=
    measurable_fst.addFun ((continuous_id.smul continuous_const).measurable.comp measurable_snd)
  exact Real.measurable_log.comp ((p2_measurable_contMetric_apply hD (0, e₁ d)).comp hm)

/-- **Lipschitz in the shift** on the Weyl event: `|G_g(s) - G_g(t)| ≤ ξ K |s - t|` when `|ψ| ≤ K`. -/
theorem abs_logShift_sub_le (hd : 1 ≤ d) {ξ : ℝ} (hξ : 0 ≤ ξ) {D : DistRd d → ContMetric d}
    {g : DistRd d} (hW : WeylAt ξ D g) {ψ : C(Rd d, ℝ)} {K : ℝ} (hK : ∀ x, |ψ x| ≤ K) (s t : ℝ) :
    |logShift D ψ g s - logShift D ψ g t| ≤ ξ * K * |s - t| := by
  have hne : (0 : Rd d) ≠ e₁ d := (HigherDimLFPP.e₁_ne_zero (by omega)).symm
  have hpos : ∀ u : ℝ, 0 < (D (addFun g (u • ψ))).1 (0, e₁ d) := fun u => ContMetric.apply_pos _ hne
  have hcmp : ∀ u v : ℝ, ∀ x, ξ * (u • ψ) x ≤ ξ * (v • ψ) x + ξ * K * |u - v| := by
    intro u v x
    simp only [ContinuousMap.smul_apply, smul_eq_mul]
    have h1 : (u - v) * ψ x ≤ |u - v| * K :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hK x) (abs_nonneg _))
    have h2 := mul_le_mul_of_nonneg_left h1 hξ
    nlinarith
  have h1 := log_le_add_log_of_weylScale (hcmp s t) (hpos s) (hpos t) (hW _ _ _) (hW _ _ _)
  have h2 := log_le_add_log_of_weylScale (hcmp t s) (hpos t) (hpos s) (hW _ _ _) (hW _ _ _)
  rw [abs_sub_comm t s] at h2
  unfold logShift
  rw [abs_sub_le_iff]
  constructor <;> linarith

theorem logShift_lipschitzWith (hd : 1 ≤ d) {ξ : ℝ} (hξ : 0 ≤ ξ) {D : DistRd d → ContMetric d}
    {g : DistRd d} (hW : WeylAt ξ D g) {ψ : C(Rd d, ℝ)} {K : ℝ} (hK : ∀ x, |ψ x| ≤ K) :
    LipschitzWith (Real.toNNReal (ξ * K)) (logShift D ψ g) := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  refine LipschitzWith.of_dist_le_mul fun s t => ?_
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (mul_nonneg hξ hK0)]
  exact abs_logShift_sub_le hd hξ hW hK s t

/-- **The competitor bound** (G (3.16), as in HDC's `logRhoFrame_shiftBy_single_le`): on the Weyl event, for every
constant-speed geodesic `η` of `D_g` from `0` to `e₁` and `|ξ t| K ≤ 1`,
`G_g(t) ≤ G_g(0) + ξ t ∫ψ dν_η + (ξ t K)²`. -/
theorem logShift_le (hd : 1 ≤ d) {ξ : ℝ} {D : DistRd d → ContMetric d} {g : DistRd d}
    (hW : WeylAt ξ D g) {ψ : C(Rd d, ℝ)} {K : ℝ} (hK : ∀ x, |ψ x| ≤ K)
    {η : C(unitInterval, Rd d)} (hη : IsConstSpeedGeod (D g) 0 (e₁ d) η) {t : ℝ}
    (ht : |ξ * t| * K ≤ 1) :
    logShift D ψ g t ≤ logShift D ψ g 0 + ξ * t * pathInt ψ η + (ξ * t * K) ^ 2 := by
  have hne : (0 : Rd d) ≠ e₁ d := (HigherDimLFPP.e₁_ne_zero (by omega)).symm
  set φ : ℝ → ℝ := fun s => ψ (η (projIcc 0 1 zero_le_one s)) with hφdef
  have hφc : Continuous φ := continuous_pathInt_integrand ψ η
  have hφM : ∀ s, |φ s| ≤ K := fun s => hK _
  set J := ∫ s in (0 : ℝ)..1, Real.exp (ξ * (t * φ s)) with hJdef
  have hexpc : Continuous fun s => Real.exp (ξ * (t * φ s)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.mul hφc))
  have hLpos : 0 < (D g).1 (0, e₁ d) := ContMetric.apply_pos _ hne
  have hDpos : 0 < (D (addFun g (t • ψ))).1 (0, e₁ d) := ContMetric.apply_pos _ hne
  have hJpos : 0 < J := intervalIntegral.intervalIntegral_pos_of_pos_on
    (hexpc.intervalIntegrable 0 1) (fun s _ => Real.exp_pos _) zero_lt_one
  have h1 : (D (addFun g (t • ψ))).1 (0, e₁ d) ≤ (D g).1 (0, e₁ d) * J := by
    have hWg := weylScale_le_of_isConstSpeedGeod hη ξ (t • ψ)
    rw [hW] at hWg
    have hint : (∫ s in (0 : ℝ)..1, Real.exp (ξ * (t • ψ) (η (projIcc 0 1 zero_le_one s)))) = J := by
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp only [hφdef, ContinuousMap.smul_apply, smul_eq_mul]
    rw [hint] at hWg
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hLpos.le hJpos.le)).1 hWg
  have hJle : J ≤ 1 + ξ * t * (∫ s in (0 : ℝ)..1, φ s) + (ξ * t * K) ^ 2 := by
    have hpt : ∀ s ∈ Icc (0 : ℝ) 1, Real.exp (ξ * (t * φ s)) ≤
        (1 + (ξ * t * K) ^ 2) + ξ * t * φ s := by
      intro s _
      have hy : |ξ * (t * φ s)| ≤ 1 := by
        rw [← mul_assoc, abs_mul]
        exact (mul_le_mul_of_nonneg_left (hφM s) (abs_nonneg _)).trans ht
      have h2 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le hy)).2
      have hsq : (ξ * (t * φ s)) ^ 2 ≤ (ξ * t * K) ^ 2 := by
        rw [← mul_assoc, mul_pow, mul_pow (ξ * t)]
        exact mul_le_mul_of_nonneg_left (sq_le_sq' (abs_le.1 (hφM s)).1 (abs_le.1 (hφM s)).2)
          (sq_nonneg _)
      have he : ξ * (t * φ s) = ξ * t * φ s := by ring
      rw [he] at h2 hsq ⊢
      linarith
    calc J ≤ ∫ s in (0 : ℝ)..1, ((1 + (ξ * t * K) ^ 2) + ξ * t * φ s) :=
          intervalIntegral.integral_mono_on zero_le_one (hexpc.intervalIntegrable 0 1)
            ((continuous_const.add (continuous_const.mul hφc)).intervalIntegrable 0 1) hpt
      _ = 1 + ξ * t * (∫ s in (0 : ℝ)..1, φ s) + (ξ * t * K) ^ 2 := by
          rw [intervalIntegral.integral_add intervalIntegrable_const
            ((hφc.intervalIntegrable 0 1).const_mul _), intervalIntegral.integral_const,
            intervalIntegral.integral_const_mul]
          simp only [sub_zero, one_smul]
          ring
  have hI : pathInt ψ η = ∫ s in (0 : ℝ)..1, φ s := rfl
  rw [hI, logShift_zero]
  have hlog : Real.log ((D (addFun g (t • ψ))).1 (0, e₁ d)) ≤
      Real.log ((D g).1 (0, e₁ d)) + (J - 1) := by
    calc Real.log ((D (addFun g (t • ψ))).1 (0, e₁ d))
        ≤ Real.log ((D g).1 (0, e₁ d) * J) := Real.log_le_log hDpos h1
      _ = Real.log ((D g).1 (0, e₁ d)) + Real.log J := Real.log_mul hLpos.ne' hJpos.ne'
      _ ≤ Real.log ((D g).1 (0, e₁ d)) + (J - 1) := by
          linarith [Real.log_le_sub_one_of_pos hJpos]
  show Real.log ((D (addFun g (t • ψ))).1 (0, e₁ d)) ≤ _
  linarith

/-- **The derivative identity** (G p. 12, "exactly as in (3.16)"): on the Weyl event, if `G_g` is differentiable at
`0`, its derivative is `ξ ∫ψ dν_η` for every constant-speed geodesic `η` of `D_g` from `0` to `e₁`. -/
theorem hasDerivAt_logShift (hd : 1 ≤ d) {ξ : ℝ} {D : DistRd d → ContMetric d} {g : DistRd d}
    (hW : WeylAt ξ D g) {ψ : C(Rd d, ℝ)} {K : ℝ} (hK : ∀ x, |ψ x| ≤ K)
    {η : C(unitInterval, Rd d)} (hη : IsConstSpeedGeod (D g) 0 (e₁ d) η)
    (hdiff : DifferentiableAt ℝ (logShift D ψ g) 0) :
    HasDerivAt (logShift D ψ g) (ξ * pathInt ψ η) 0 := by
  set G : ℝ → ℝ := logShift D ψ g with hG
  set a := ξ * pathInt ψ η with ha
  set c := (ξ * K) ^ 2 with hc
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have hden : 0 < |ξ| * K + 1 := by positivity
  have hmax : IsLocalMax (fun t => G t - a * t - c * t ^ 2) 0 := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) (one_div_pos.2 hden))
      fun t ht => ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    have ht' : |ξ * t| * K ≤ 1 := by
      rw [abs_mul]
      calc |ξ| * |t| * K = (|ξ| * K) * |t| := by ring
        _ ≤ (|ξ| * K + 1) * |t| :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (abs_nonneg t)
        _ ≤ (|ξ| * K + 1) * (1 / (|ξ| * K + 1)) :=
            mul_le_mul_of_nonneg_left ht.le hden.le
        _ = 1 := by field_simp
    have hle := logShift_le hd hW hK hη ht'
    have hct : (ξ * t * K) ^ 2 = c * t ^ 2 := by rw [hc]; ring
    have hat : ξ * t * pathInt ψ η = a * t := by rw [ha]; ring
    rw [hct, hat] at hle
    show G t - a * t - c * t ^ 2 ≤ G 0 - a * 0 - c * 0 ^ 2
    linarith
  have hderiv : HasDerivAt (fun t => G t - a * t - c * t ^ 2) (deriv G 0 - a - 0) 0 := by
    have h2 : HasDerivAt (fun t : ℝ => a * t) a 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul a
    have h3 : HasDerivAt (fun t : ℝ => c * t ^ 2) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_mul c
    exact (hdiff.hasDerivAt.sub h2).sub h3
  have h0 := hmax.hasDerivAt_eq_zero hderiv
  have hd' : deriv G 0 = a := by linarith
  rw [← hd']
  exact hdiff.hasDerivAt

/-! ## 6. Almost-sure differentiability at `0` (Rademacher, Fubini, Cameron–Martin) -/

theorem exists_abs_psiOf_le {φ : C(Rd d, ℝ)} (hφc : HasCompactSupport φ) :
    ∃ K : ℝ, ∀ x, |psiOf φ x| ≤ K := by
  obtain ⟨M, hM⟩ := hφc.exists_bound_of_continuous φ.continuous
  refine ⟨M + |∫ u, φ u ∂(unitSphereProb d)|, fun x => ?_⟩
  simp only [psiOf, ContinuousMap.sub_apply, ContinuousMap.const_apply]
  have h1 := hM x
  rw [Real.norm_eq_abs] at h1
  exact (abs_sub _ _).trans (by linarith)

/-- **Almost-sure differentiability at `0`** (G p. 12, "Fubini gives this at almost every `t`, and Cameron–Martin
equivalence transfers the conclusion to zero"): for a strong `D` at `(ξ, Q)` with `ξ ≥ 0`, a normalized LGF `h` and a
smooth compactly supported `φ`, almost surely `t ↦ log D_{h + t ψ}(0, e₁)` is differentiable at `0`,
`ψ = psiOf φ`. -/
theorem ae_differentiableAt_logShift (hd : 2 ≤ d) {ξ Q : ℝ} (hξ : 0 ≤ ξ)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ Q D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (hh : IsNormalizedLGF h P) (φ : C(Rd d, ℝ))
    (hφs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφc : HasCompactSupport φ) :
    ∀ᵐ ω ∂P, DifferentiableAt ℝ (logShift D (psiOf φ) (h ω)) 0 := by
  have hd1 : 1 ≤ d := by omega
  set ψ := psiOf φ with hψ
  obtain ⟨K, hK⟩ := exists_abs_psiOf_le hφc
  have hW : ∀ᵐ ω ∂P, WeylAt ξ D (h ω) := hD.weyl P h hh.1.isLGFPlusCont
  have hhm : Measurable h := hh.1.measurable
  -- the measurable set of fields whose rational difference quotients at `0` converge
  set A : Set (DistRd d) := {g | ∃ c : ℝ, Tendsto
    (fun q : ℚ => ((q : ℝ))⁻¹ * (logShift D ψ g q - logShift D ψ g 0)) (𝓝[≠] 0) (𝓝 c)} with hAdef
  have hmeasΦ : ∀ s : ℝ, Measurable fun g : DistRd d => logShift D ψ g s := fun s =>
    (measurable_logShift hD.measurable ψ).comp (measurable_id.prodMk measurable_const)
  have hAm : MeasurableSet A :=
    StronglyMeasurable.measurableSet_exists_tendsto fun q : ℚ =>
      (measurable_const.mul ((hmeasΦ q).sub (hmeasΦ 0))).stronglyMeasurable
  have hshm : Measurable fun p : Ω × ℝ => addFun (h p.1) (p.2 • ψ) :=
    (hhm.comp measurable_fst).addFun
      ((continuous_id.smul continuous_const).measurable.comp measurable_snd)
  -- for a.e. `ω`, for a.e. `t`, the shifted field lies in `A` (Rademacher)
  have h1 : ∀ᵐ ω ∂P, ∀ᵐ t ∂(volume : Measure ℝ), addFun (h ω) (t • ψ) ∈ A := by
    filter_upwards [hW] with ω hWω
    have hlip := logShift_lipschitzWith hd1 hξ hWω hK
    filter_upwards [hlip.ae_differentiableAt_real] with t ht
    obtain ⟨c, hc⟩ := exists_tendsto_ratSlope_of_differentiableAt ht
    refine ⟨c, ?_⟩
    simp only [logShift_shift, add_zero]
    exact hc
  -- Fubini: one deterministic `t₀`
  have h2 : ∀ᵐ t ∂(volume : Measure ℝ), ∀ᵐ ω ∂P, addFun (h ω) (t • ψ) ∈ A :=
    (Measure.ae_ae_comm (p := fun ω (t : ℝ) => addFun (h ω) (t • ψ) ∈ A) (hshm hAm)).1 h1
  obtain ⟨t₀, ht₀⟩ := h2.exists
  -- Cameron–Martin: from `t₀` to `0`
  have hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (t₀ • φ) := by
    rw [ContinuousMap.coe_smul]
    exact hφs.const_smul t₀
  have hsc : HasCompactSupport (t₀ • φ) := by
    rw [ContinuousMap.coe_smul]
    exact hφc.mono (Function.support_const_smul_subset t₀ _)
  have hCM := PositiveQMetric.Lit.cameronMartin_observation_equivalence hd hh (t₀ • φ) hsm hsc
    id measurable_id
  have hshift_m : Measurable fun ω => shiftNorm (h ω) (t₀ • φ) := by
    simp only [shiftNorm_smul_eq]
    exact (measurable_addFun_left _).comp hhm
  have hleft : P.map (fun ω => id (shiftNorm (h ω) (t₀ • φ))) Aᶜ = 0 := by
    show P.map (fun ω => shiftNorm (h ω) (t₀ • φ)) Aᶜ = 0
    rw [Measure.map_apply hshift_m hAm.compl]
    simp only [shiftNorm_smul_eq]
    exact ae_iff.1 ht₀
  have hright : P.map h Aᶜ = 0 := (hCM.2.2 Aᶜ).1 hleft
  rw [Measure.map_apply hhm hAm.compl] at hright
  have hA0 : ∀ᵐ ω ∂P, h ω ∈ A := ae_iff.2 hright
  filter_upwards [hA0, hW] with ω hA hWω
  obtain ⟨c, hc⟩ := hA
  have hcont : Continuous (logShift D ψ (h ω)) := (logShift_lipschitzWith hd1 hξ hWω hK).continuous
  refine (hasDerivAt_of_tendsto_ratSlope (t := 0) (c := c) hcont ?_).differentiableAt
  simpa only [zero_add] using hc

/-! ## 7. Lemma 4.1 for the pair `(0, e₁)` -/

/-- **G Lemma 4.1 (global sentence) for the pair `(0, e₁)`** (packet PG-L41): for every `d ≥ 2`, every subcritical
`ξ`, every strong assignment `D` at `(ξ, distExp d ξ)` and every normalized LGF `h` on any probability space, almost
surely there is exactly one constant-speed `D_h`-geodesic from `0` to `e₁`. -/
theorem ae_existsUnique_constSpeedGeod (hd : 2 ≤ d) {ξ : ℝ} (hξ : ξ ∈ subcritSet d)
    {D : DistRd d → ContMetric d} (hD : IsStrongExpMetric d ξ (distExp d ξ) D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {h : Ω → DistRd d}
    (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, ∃! η : C(unitInterval, Rd d), IsConstSpeedGeod (D (h ω)) 0 (e₁ d) η := by
  have hd1 : 1 ≤ d := by omega
  have hdiff : ∀ n : ℕ, ∀ᵐ ω ∂P, DifferentiableAt ℝ (logShift D (psiOf (bumpFn d n)) (h ω)) 0 :=
    fun n => ae_differentiableAt_logShift hd hξ.1.le hD P hh _ (bumpFn_contDiff n)
      (bumpFn_hasCompactSupport n)
  filter_upwards [ae_all_iff.2 hdiff, hD.weyl P h hh.1.isLGFPlusCont,
    ConformalDimension.strong_proper hd hξ.1 hξ.2 hD P h hh.1,
    hD.length P h hh.1.isLGFPlusCont] with ω hdω hWω hprop hlen
  obtain ⟨η, hη⟩ := sec8_exists_constSpeedGeod (D (h ω)) hlen 0 (e₁ d)
  refine ⟨η, hη, fun η' hη' => eq_of_pathInt_bump_eq hd1 hη' hη fun n => ?_⟩
  obtain ⟨K, hK⟩ := exists_abs_psiOf_le (bumpFn_hasCompactSupport (d := d) n)
  have e1 := hasDerivAt_logShift hd1 hWω hK hη' (hdω n)
  have e2 := hasDerivAt_logShift hd1 hWω hK hη (hdω n)
  have h3 : pathInt (psiOf (bumpFn d n)) η' = pathInt (psiOf (bumpFn d n)) η :=
    mul_left_cancel₀ hξ.1.ne' (e1.unique e2)
  rw [pathInt_psiOf, pathInt_psiOf] at h3
  linarith

end SmallParameterAllDim.G
