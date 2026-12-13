import ConformalDimension.Chaos.BandKernel
import ConformalDimension.Rooting.RFieldCoarse

/-!
# The rooted field shift `ψ_ζ` (packet RDEF; CD l. 1169–1180, blueprint CD-C §5.1)

Fix a root `x` and a continuous path `ζ` with `ζ₀ = 0` and linear growth. The field shift of the critical rooting is the
density `ψ_ζ(y) = ∫₀^∞ ∂_s c_{s,x}(y) dζ_s`, written by parts as `−∫₀^∞ ∂²_s c_{s,x}(y) ζ_s ds`
(`rootFieldDens`, with `c_{s,x}(y) = cTY s x y = G_s(y − x) − b_x(s)`).

* `kDer w s = ∂_s k(e^s w)` (`hasDerivAt_kk_expPos`); `kDer w s = 0` once `e^s ‖w‖ > 2`, `|kDer| ≤ M`.
* `deriv_deriv_cTY`: for `s > 0`, `∂²_s cTY s x y = kDer (y − x) s − sphD x s` with `sphD x s = ∫ kDer (u − x) s σ(du)`
  (`σ` the uniform probability on the unit sphere): the `G` part and the normalization part `∂²_s b_x(s) = sphD x s`
  (`deriv_deriv_bX`), differentiated under the sphere integral.
* **Decay of `∂_s b_x` and `∂²_s b_x`** (`abs_deriv_bX_le`, `abs_sphD_le`, `d ≥ 2`): `≤ C e^{−s}`, uniformly in `x`.
  For `x` on the unit sphere the true rate is only `e^{−(d−1)s}` (the cap `{u : |u − x| ≤ 2e^{−s}}` has
  `σ`-mass `≍ e^{−(d−1)s}`); off the sphere the derivative vanishes for large `s`. The uniform `e^{−s}` bound comes from
  `HigherDimLQGMetric.unitSphereProb_smallBall` and is all that is needed against `ζ_s = O(1 + s)`.
* `rootFieldDens_eq` (`d ≥ 2`): `ψ_ζ(y) = cX x ζ − psiA x ζ y`, with the constant `cX x ζ = ∫₀^∞ sphD x s ζ_s ds` and
  `psiA x ζ y = ∫₀^∞ kDer (y − x) s ζ_s ds`, which is `L¹(ℝ^d)` (`integrable_psiA`, Fubini and the scaling
  `∫ |kDer (w) s| dw = e^{−ds} ∫ |kDer · 0|`) and continuous off `x` (`continuousOn_psiA`: on `|y − x| > r` the
  integrand vanishes for `s ≥ 2/r`).
* **Headline** `continuousOn_rootFieldDens`: `ψ_ζ` is continuous off `x` and locally integrable (every `d ≥ 1`; if the
  normalization integral diverged — impossible for `d ≥ 2` — the Bochner convention makes `ψ_ζ ≡ 0`).
* Node `cd.prop.7.2#outer-field` (`outerField`, `outerField_contract`): the anchored outer field
  `O_x(z) = W′(coarse(δ_{x+z}) − coarse(δ_x))`, scales `r ≥ 1`, kernel `r^{−(d+1)/2} K(·/r)`, has a version jointly
  continuous in `(x, z)` for every `ω`, with `O_x(0) = 0` (CDL's Kolmogorov version `coarsePt`). The source's "jointly
  smooth" is requested as joint continuity (GCR in `planning/reports/P-CD-RDEF.md`; the consumers use continuity only).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Metric
open HigherDimLFPP (Rd WN IsWhiteNoise)
open HigherDimLQGMetric (unitSphereProb)

namespace CriticalCase.CD.Rooting

open ConformalDimension.Chaos (bandG bX cTY)
open ConformalDimension.Field (kk kdot)

variable {d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : WN d → Ω → ℝ}

/-- RDEF: the field-shift density `ψ_ζ(y) = ∫₀^∞ ∂_s cTY(s, x, y) dζ_s`, by parts (`ζ₀ = 0`). -/
def rootFieldDens (x : Rd d) (ζ : ℝ → ℝ) (y : Rd d) : ℝ :=
  -∫ s in Ioi (0 : ℝ), deriv (deriv fun s => cTY s x y) s * ζ s

/-! ## The scale derivative `kDer w s = ∂_s k(e^s w)` -/

/-- `kDer w s = ∂_s k(e^s w) = Dk(e^s w)(e^s w)`. -/
def kDer (w : Rd d) (s : ℝ) : ℝ := -kdot w (-s)

omit [NeZero d] in
theorem hasDerivAt_kk_expPos (w : Rd d) (s : ℝ) :
    HasDerivAt (fun t => kk d (Real.exp t • w)) (kDer w s) s := by
  have h := (ConformalDimension.Field.hasDerivAt_kk_exp w (-s)).comp s (hasDerivAt_neg s)
  simp only [Function.comp_def, neg_neg, mul_neg, mul_one] at h
  exact h

omit [NeZero d] in
theorem continuous_kDer : Continuous fun p : Rd d × ℝ => kDer p.1 p.2 :=
  (ConformalDimension.Field.continuous_kdot.comp (continuous_fst.prodMk continuous_snd.neg)).neg

omit [NeZero d] in
theorem kDer_zero_left (s : ℝ) : kDer (0 : Rd d) s = 0 := by
  simp only [kDer, ConformalDimension.Field.kdot_zero_left, neg_zero]

omit [NeZero d] in
/-- Scaling: `kDer w s = kDer (e^s w) 0`. -/
theorem kDer_eq_smul (w : Rd d) (s : ℝ) : kDer w s = kDer (Real.exp s • w) 0 := by
  simp only [kDer, kdot, neg_neg, neg_zero, Real.exp_zero, one_smul]

omit [NeZero d] in
/-- `|kDer| ≤ M`, and `kDer w s = 0` once `e^s ‖w‖ > 2`. -/
theorem exists_abs_kDer_le : ∃ M : ℝ, 0 ≤ M ∧ ∀ (w : Rd d) (s : ℝ),
    |kDer w s| ≤ M ∧ (2 < Real.exp s * ‖w‖ → kDer w s = 0) := by
  obtain ⟨C, hC0, hC⟩ := ConformalDimension.Field.exists_abs_kdot_le (d := d)
  refine ⟨C * 2 ^ 2, by positivity, fun w s => ?_⟩
  have h := hC w (-s)
  rw [neg_neg] at h
  refine ⟨?_, fun hs => by simp only [kDer, h.2 hs, neg_zero]⟩
  rw [kDer, abs_neg]
  rcases le_or_gt (Real.exp s * ‖w‖) 2 with h2 | h2
  · refine h.1.trans (mul_le_mul_of_nonneg_left ?_ hC0)
    exact pow_le_pow_left₀ (by positivity) h2 2
  · rw [h.2 h2, abs_zero]; positivity

omit [NeZero d] in
theorem kDer_eq_zero_of_le {w : Rd d} (hw : w ≠ 0) {s : ℝ} (hs : 2 / ‖w‖ ≤ s) : kDer w s = 0 := by
  obtain ⟨M, -, hM⟩ := exists_abs_kDer_le (d := d)
  refine (hM w s).2 ?_
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw
  have h1 : s + 1 ≤ Real.exp s := Real.add_one_le_exp s
  have h2 : 2 ≤ s * ‖w‖ := by rwa [div_le_iff₀ hw0] at hs
  nlinarith

/-! ## Derivatives of `G_s` and `b_x(s)` -/

omit [NeZero d] in
/-- `∂_s G_s(w) = k(e^s w)` for `s > 0`. -/
theorem hasDerivAt_bandG {s : ℝ} (hs : 0 < s) (w : Rd d) :
    HasDerivAt (fun t => bandG t w) (kk d (Real.exp s • w)) s := by
  have hc : Continuous fun u : ℝ => kk d (Real.exp u • w) :=
    ConformalDimension.Field.continuous_kk.comp (Real.continuous_exp.smul continuous_const)
  have h := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hs] with t ht
  exact ConformalDimension.Chaos.bandG_eq_integral_exp ht.le w

/-- `∂_s b_x(s) = ∫ k(e^s(u − x)) σ(du)`. -/
def sphKk (x : Rd d) (s : ℝ) : ℝ := ∫ u, kk d (Real.exp s • (u - x)) ∂(unitSphereProb d)

/-- `∂²_s b_x(s) = ∫ kDer (u − x) s σ(du)`. -/
def sphD (x : Rd d) (s : ℝ) : ℝ := ∫ u, kDer (u - x) s ∂(unitSphereProb d)

omit [NeZero d] in
theorem hasDerivAt_bX {s : ℝ} (hs : 0 < s) (x : Rd d) :
    HasDerivAt (fun t => bX t x) (sphKk x s) s := by
  have hcont : ∀ t, Continuous fun u : Rd d => kk d (Real.exp t • (u - x)) := fun t =>
    ConformalDimension.Field.continuous_kk.comp ((continuous_id.sub continuous_const).const_smul (Real.exp t))
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := unitSphereProb d)
    (F := fun t u => bandG t (u - x)) (F' := fun t u => kk d (Real.exp t • (u - x)))
    (bound := fun _ => 1) (x₀ := s) (s := Ioi 0) (Ioi_mem_nhds hs)
    (Eventually.of_forall fun t =>
      ((ConformalDimension.Chaos.continuous_bandG_left t).comp
        (continuous_id.sub continuous_const)).aestronglyMeasurable)
    (ConformalDimension.Chaos.integrable_bandG_sphere s x) (hcont s).aestronglyMeasurable
    (ae_of_all _ fun u t _ => by
      rw [Real.norm_of_nonneg (ConformalDimension.Field.kk_nonneg _)]
      exact ConformalDimension.Field.kk_le_one _)
    (integrable_const _)
    (ae_of_all _ fun u t ht => hasDerivAt_bandG ht (u - x))
  exact h.2

omit [NeZero d] in
theorem hasDerivAt_sphKk (x : Rd d) (s : ℝ) : HasDerivAt (fun t => sphKk x t) (sphD x s) s := by
  obtain ⟨M, -, hM⟩ := exists_abs_kDer_le (d := d)
  have hcont : ∀ t, Continuous fun u : Rd d => kk d (Real.exp t • (u - x)) := fun t =>
    ConformalDimension.Field.continuous_kk.comp ((continuous_id.sub continuous_const).const_smul (Real.exp t))
  have hcont' : Continuous fun u : Rd d => kDer (u - x) s :=
    continuous_kDer.comp ((continuous_id.sub continuous_const).prodMk continuous_const)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := unitSphereProb d)
    (F := fun t u => kk d (Real.exp t • (u - x))) (F' := fun t u => kDer (u - x) t)
    (bound := fun _ => M) (x₀ := s) (s := univ) univ_mem
    (Eventually.of_forall fun t => (hcont t).aestronglyMeasurable)
    (HigherDimLQGMetric.integrable_unitSphereProb_of_continuous (hcont s))
    hcont'.aestronglyMeasurable
    (ae_of_all _ fun u t _ => by rw [Real.norm_eq_abs]; exact (hM _ _).1)
    (integrable_const _)
    (ae_of_all _ fun u t _ => hasDerivAt_kk_expPos (u - x) t)
  exact h.2

omit [NeZero d] in
/-- `∂²_s b_x(s) = sphD x s` for `s > 0`. -/
theorem deriv_deriv_bX {s : ℝ} (hs : 0 < s) (x : Rd d) :
    deriv (deriv fun t => bX t x) s = sphD x s := by
  have h : deriv (fun t => bX t x) =ᶠ[𝓝 s] fun t => sphKk x t := by
    filter_upwards [lt_mem_nhds hs] with t ht
    exact (hasDerivAt_bX ht x).deriv
  rw [h.deriv_eq]
  exact (hasDerivAt_sphKk x s).deriv

omit [NeZero d] in
/-- **The second scale derivative of the covariance density**: for `s > 0`,
`∂²_s cTY s x y = kDer (y − x) s − sphD x s`. -/
theorem deriv_deriv_cTY {s : ℝ} (hs : 0 < s) (x y : Rd d) :
    deriv (deriv fun t => cTY t x y) s = kDer (y - x) s - sphD x s := by
  have h : deriv (fun t => cTY t x y) =ᶠ[𝓝 s] fun t => kk d (Real.exp t • (y - x)) - sphKk x t := by
    filter_upwards [lt_mem_nhds hs] with t ht
    exact ((hasDerivAt_bandG ht (y - x)).sub (hasDerivAt_bX ht x)).deriv
  rw [h.deriv_eq]
  exact ((hasDerivAt_kk_expPos (y - x) s).sub (hasDerivAt_sphKk x s)).deriv

/-! ## Decay of `∂_s b_x` and `∂²_s b_x` (`d ≥ 2`) -/

omit [NeZero d] in
/-- The cap estimate: `σ(B̄(x, 2e^{−s})) ≤ 2^{d+1} e^{−s}` (`d ≥ 2`). -/
theorem sphere_cap_le (hd : 2 ≤ d) (x : Rd d) (s : ℝ) :
    (unitSphereProb d).real (closedBall x (2 * Real.exp (-s))) ≤ 2 ^ d * 2 * Real.exp (-s) := by
  have h := HigherDimLQGMetric.unitSphereProb_smallBall hd x (2 * Real.exp (-s)) (by positivity)
  linarith

omit [NeZero d] in
theorem mem_closedBall_of_kDer_ne {u x : Rd d} {s : ℝ} (h : kDer (u - x) s ≠ 0) :
    u ∈ closedBall x (2 * Real.exp (-s)) := by
  obtain ⟨M, -, hM⟩ := exists_abs_kDer_le (d := d)
  rw [mem_closedBall, dist_eq_norm]
  by_contra hc
  rw [not_le] at hc
  refine h ((hM _ _).2 ?_)
  have := Real.exp_pos s
  have e : Real.exp s * (2 * Real.exp (-s)) = 2 := by
    rw [Real.exp_neg]; field_simp
  nlinarith

omit [NeZero d] in
/-- **Decay of `∂²_s b_x`** (`d ≥ 2`): `|sphD x s| ≤ C e^{−s}` for all `x`, `s`. On the unit sphere the true rate is
only `e^{−(d−1)s}`; the uniform `e^{−s}` bound suffices against `ζ_s = O(1 + s)`. -/
theorem abs_sphD_le (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Rd d) (s : ℝ), |sphD x s| ≤ C * Real.exp (-s) := by
  obtain ⟨M, hM0, hM⟩ := exists_abs_kDer_le (d := d)
  refine ⟨M * (2 ^ d * 2), by positivity, fun x s => ?_⟩
  have hpt : ∀ u, |kDer (u - x) s| ≤ (closedBall x (2 * Real.exp (-s))).indicator (fun _ => M) u := by
    intro u
    by_cases hu : u ∈ closedBall x (2 * Real.exp (-s))
    · rw [indicator_of_mem hu]; exact (hM _ _).1
    · rw [indicator_of_notMem hu]
      have : kDer (u - x) s = 0 := by
        by_contra hne; exact hu (mem_closedBall_of_kDer_ne hne)
      rw [this, abs_zero]
  have hint : Integrable ((closedBall x (2 * Real.exp (-s))).indicator (fun _ : Rd d => M)) (unitSphereProb d) :=
    (integrable_const M).indicator measurableSet_closedBall
  calc |sphD x s| = ‖∫ u, kDer (u - x) s ∂(unitSphereProb d)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ u, (closedBall x (2 * Real.exp (-s))).indicator (fun _ => M) u ∂(unitSphereProb d) :=
        norm_integral_le_of_norm_le hint (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact hpt u)
    _ = (unitSphereProb d).real (closedBall x (2 * Real.exp (-s))) * M := by
        rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul]
    _ ≤ (2 ^ d * 2 * Real.exp (-s)) * M := mul_le_mul_of_nonneg_right (sphere_cap_le hd x s) hM0
    _ = M * (2 ^ d * 2) * Real.exp (-s) := by ring

omit [NeZero d] in
/-- **Decay of `∂_s b_x`** (`d ≥ 2`): `|∂_s b_x(s)| ≤ 2^{d+1} e^{−s}` for `s > 0`. -/
theorem abs_deriv_bX_le (hd : 2 ≤ d) (x : Rd d) {s : ℝ} (hs : 0 < s) :
    |deriv (fun t => bX t x) s| ≤ 2 ^ d * 2 * Real.exp (-s) := by
  rw [(hasDerivAt_bX hs x).deriv]
  have hpt : ∀ u, |kk d (Real.exp s • (u - x))| ≤ (closedBall x (2 * Real.exp (-s))).indicator (fun _ => 1) u := by
    intro u
    by_cases hu : u ∈ closedBall x (2 * Real.exp (-s))
    · rw [indicator_of_mem hu, abs_of_nonneg (ConformalDimension.Field.kk_nonneg _)]
      exact ConformalDimension.Field.kk_le_one _
    · rw [indicator_of_notMem hu]
      rw [mem_closedBall, dist_eq_norm, not_le] at hu
      have e : Real.exp s * (2 * Real.exp (-s)) = 2 := by rw [Real.exp_neg]; field_simp
      have h2 : 2 ≤ ‖Real.exp s • (u - x)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos s).le]
        nlinarith [Real.exp_pos s]
      rw [ConformalDimension.Field.kk_eq_zero h2, abs_zero]
  have hint : Integrable ((closedBall x (2 * Real.exp (-s))).indicator (fun _ : Rd d => (1 : ℝ)))
      (unitSphereProb d) := (integrable_const 1).indicator measurableSet_closedBall
  calc |sphKk x s| = ‖∫ u, kk d (Real.exp s • (u - x)) ∂(unitSphereProb d)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ u, (closedBall x (2 * Real.exp (-s))).indicator (fun _ => (1 : ℝ)) u ∂(unitSphereProb d) :=
        norm_integral_le_of_norm_le hint (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact hpt u)
    _ = (unitSphereProb d).real (closedBall x (2 * Real.exp (-s))) := by
        rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, mul_one]
    _ ≤ 2 ^ d * 2 * Real.exp (-s) := sphere_cap_le hd x s

/-! ## The two pieces of `ψ_ζ` -/

/-- The `G` part: `psiA x ζ y = ∫₀^∞ kDer (y − x) s ζ_s ds`. -/
def psiA (x : Rd d) (ζ : ℝ → ℝ) (y : Rd d) : ℝ := ∫ s in Ioi (0 : ℝ), kDer (y - x) s * ζ s

/-- The normalization constant `cX x ζ = ∫₀^∞ ∂²_s b_x(s) ζ_s ds`. -/
def cX (x : Rd d) (ζ : ℝ → ℝ) : ℝ := ∫ s in Ioi (0 : ℝ), sphD x s * ζ s

omit [NeZero d] in
theorem rootFieldDens_eq_integral (x : Rd d) (ζ : ℝ → ℝ) (y : Rd d) :
    rootFieldDens x ζ y = -∫ s in Ioi (0 : ℝ), (kDer (y - x) s - sphD x s) * ζ s := by
  unfold rootFieldDens
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun s hs => by rw [deriv_deriv_cTY hs]

omit [NeZero d] in
/-- For every `w`, `s ↦ kDer w s ζ_s` is integrable on `(0, ∞)` (compact support in `s` for `w ≠ 0`). -/
theorem integrableOn_kDer_mul (w : Rd d) {ζ : ℝ → ℝ} (hζ : Continuous ζ) :
    IntegrableOn (fun s => kDer w s * ζ s) (Ioi 0) := by
  by_cases hw : w = 0
  · subst hw
    simp only [kDer_zero_left, zero_mul]
    exact integrableOn_zero
  have hc : Continuous fun s => kDer w s * ζ s :=
    (continuous_kDer.comp (continuous_const.prodMk continuous_id)).mul hζ
  refine IntegrableOn.of_forall_sdiff_eq_zero (hc.continuousOn.integrableOn_Icc (a := 0) (b := 2 / ‖w‖))
    measurableSet_Ioi fun s hs => ?_
  have hs' : 2 / ‖w‖ ≤ s := by
    by_contra h; exact hs.2 ⟨(mem_Ioi.1 hs.1).le, (not_le.1 h).le⟩
  rw [kDer_eq_zero_of_le hw hs', zero_mul]

omit [NeZero d] in
/-- `psiA x ζ` is continuous off `x`. -/
theorem continuousOn_psiA (x : Rd d) {ζ : ℝ → ℝ} (hζ : Continuous ζ) :
    ContinuousOn (psiA x ζ) {y | y ≠ x} := by
  intro y₀ hy₀
  refine ContinuousAt.continuousWithinAt ?_
  have hr : 0 < ‖y₀ - x‖ / 2 := by
    have : 0 < ‖y₀ - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hy₀)
    positivity
  set r := ‖y₀ - x‖ / 2 with hr_def
  set T := 2 / r with hT
  have hT0 : 0 ≤ T := by positivity
  have hcont : Continuous fun y : Rd d => ∫ s in (0 : ℝ)..T, kDer (y - x) s * ζ s := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (y : Rd d) (s : ℝ) => kDer (y - x) s * ζ s) ?_ 0 T
    exact (continuous_kDer.comp ((continuous_fst.sub continuous_const).prodMk continuous_snd)).mul
      (hζ.comp continuous_snd)
  refine hcont.continuousAt.congr ?_
  filter_upwards [ball_mem_nhds y₀ hr] with y hy
  have hyx : r < ‖y - x‖ := by
    have h1 : ‖y₀ - x‖ ≤ ‖y - x‖ + ‖y₀ - y‖ := by
      calc ‖y₀ - x‖ = ‖(y - x) + (y₀ - y)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    rw [mem_ball, dist_eq_norm, norm_sub_rev] at hy
    linarith
  have hyx0 : y - x ≠ 0 := by
    intro h; rw [h, norm_zero] at hyx; linarith
  rw [intervalIntegral.integral_of_le hT0, psiA]
  refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
    fun s hs => ?_).symm
  have hsT : T < s := by
    by_contra h; exact hs.2 ⟨mem_Ioi.1 hs.1, not_lt.1 h⟩
  have h2 : 2 / ‖y - x‖ ≤ s := by
    refine le_trans ?_ hsT.le
    rw [hT]
    exact div_le_div_of_nonneg_left (by norm_num) hr hyx.le
  rw [kDer_eq_zero_of_le hyx0 h2, zero_mul]

/-- `psiA x ζ ∈ L¹(ℝ^d)` (Fubini; `∫ |kDer (w) s| dw = e^{−ds} ∫ |kDer · 0|`, against `|ζ_s| ≤ C(1 + s)`). -/
theorem integrable_psiA (x : Rd d) {ζ : ℝ → ℝ} (hζ : Continuous ζ)
    (hζg : ∃ C : ℝ, ∀ s, |ζ s| ≤ C * (1 + |s|)) : Integrable (psiA x ζ) := by
  obtain ⟨C, hC⟩ := hζg
  have hC0 : 0 ≤ C := by have := hC 0; simp only [abs_zero, add_zero, mul_one] at this; linarith [abs_nonneg (ζ 0)]
  obtain ⟨M, -, hM⟩ := exists_abs_kDer_le (d := d)
  set G : Rd d → ℝ := fun v => kDer v 0 with hG_def
  have hGc : Continuous G := continuous_kDer.comp (continuous_id.prodMk continuous_const)
  have hGs : HasCompactSupport G := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Rd d) 2) fun v hv => ?_
    rw [mem_closedBall, dist_zero_right, not_le] at hv
    refine (hM v 0).2 ?_
    rwa [Real.exp_zero, one_mul]
  have hGi : Integrable G := hGc.integrable_of_hasCompactSupport hGs
  set K₀ : ℝ := ∫ v, |G v| with hK₀
  have hK₀0 : 0 ≤ K₀ := integral_nonneg fun v => abs_nonneg _
  set F : Rd d × ℝ → ℝ := fun p => kDer (p.1 - x) p.2 * ζ p.2 with hF_def
  have hFc : Continuous F :=
    (continuous_kDer.comp ((continuous_fst.sub continuous_const).prodMk continuous_snd)).mul
      (hζ.comp continuous_snd)
  have hFsec : ∀ s, (fun y => F (y, s)) = fun y => G (Real.exp s • (y - x)) * ζ s := by
    intro s; funext y; simp only [hF_def, hG_def]; rw [kDer_eq_smul]
  have hnorm : ∀ s, ∫ y, ‖F (y, s)‖ = |ζ s| * (|((Real.exp s) ^ d)⁻¹| * K₀) := by
    intro s
    have e : ∀ y, ‖F (y, s)‖ = |G (Real.exp s • (y - x))| * |ζ s| := fun y => by
      have h : F (y, s) = G (Real.exp s • (y - x)) * ζ s := congrFun (hFsec s) y
      rw [h, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    simp_rw [e]
    rw [integral_mul_const, mul_comm]
    congr 1
    rw [integral_sub_right_eq_self (fun y => |G (Real.exp s • y)|) x,
      Measure.integral_comp_smul volume (fun v => |G v|) (Real.exp s), HigherDimLQGMetric.finrank_rd, smul_eq_mul]
  have hprofile : IntegrableOn (fun s : ℝ => |ζ s| * (|((Real.exp s) ^ d)⁻¹| * K₀)) (Ioi 0) := by
    have hb : Integrable fun s : ℝ => C * K₀ * ((1 + |s|) * Real.exp (-|s|)) :=
      ConformalDimension.Field.integrable_one_add_abs_mul_exp_neg_abs.const_mul _
    refine hb.integrableOn.mono' (by fun_prop) ((ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun s hs => ?_))
    have hs0 : 0 < s := hs
    have he : |((Real.exp s) ^ d)⁻¹| ≤ Real.exp (-|s|) := by
      rw [abs_of_pos hs0, abs_of_pos (by positivity), Real.exp_neg]
      refine inv_anti₀ (Real.exp_pos s) ?_
      exact le_self_pow₀ (Real.one_le_exp hs0.le) (NeZero.ne d)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc |ζ s| * (|((Real.exp s) ^ d)⁻¹| * K₀) ≤ (C * (1 + |s|)) * (Real.exp (-|s|) * K₀) :=
          mul_le_mul (hC s) (mul_le_mul_of_nonneg_right he hK₀0) (by positivity) (by positivity)
      _ = C * K₀ * ((1 + |s|) * Real.exp (-|s|)) := by ring
  have hFi : Integrable F ((volume : Measure (Rd d)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [integrable_prod_iff' hFc.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun s => ?_, ?_⟩
    · rw [hFsec s]
      exact ((hGi.comp_smul (Real.exp_pos s).ne').comp_sub_right x).mul_const _
    · simp_rw [hnorm]
      exact hprofile
  exact hFi.integral_prod_left

omit [NeZero d] in
/-- **Identification** (`d ≥ 2`): `ψ_ζ(y) = cX x ζ − psiA x ζ y`, the normalization part being a finite constant. -/
theorem integrableOn_sphD_mul (hd : 2 ≤ d) (x : Rd d) {ζ : ℝ → ℝ} (hζ : Continuous ζ)
    (hζg : ∃ C : ℝ, ∀ s, |ζ s| ≤ C * (1 + |s|)) : IntegrableOn (fun s => sphD x s * ζ s) (Ioi 0) := by
  obtain ⟨C, hC⟩ := hζg
  obtain ⟨B, hB0, hB⟩ := abs_sphD_le (d := d) hd
  have hmeas : AEStronglyMeasurable (fun s => sphD x s * ζ s) (volume.restrict (Ioi (0 : ℝ))) := by
    refine AEStronglyMeasurable.mul ?_ hζ.aestronglyMeasurable
    have hc : Continuous fun s => sphKk x s := continuous_iff_continuousAt.2 fun s =>
      (hasDerivAt_sphKk x s).continuousAt
    have hd' : deriv (fun s => sphKk x s) = sphD x := funext fun s => (hasDerivAt_sphKk x s).deriv
    rw [← hd']
    exact (measurable_deriv _).aestronglyMeasurable
  have hb : Integrable fun s : ℝ => B * C * ((1 + |s|) * Real.exp (-|s|)) :=
    ConformalDimension.Field.integrable_one_add_abs_mul_exp_neg_abs.const_mul _
  refine hb.integrableOn.mono' hmeas ((ae_restrict_iff' measurableSet_Ioi).2
    (Eventually.of_forall fun s hs => ?_))
  have hs0 : 0 < s := hs
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hs0]
  have hC0 : 0 ≤ C := by have := hC 0; simp only [abs_zero, add_zero, mul_one] at this; linarith [abs_nonneg (ζ 0)]
  calc |sphD x s| * |ζ s| ≤ (B * Real.exp (-s)) * (C * (1 + s)) := by
        refine mul_le_mul (hB x s) ?_ (abs_nonneg _) (by positivity)
        simpa only [abs_of_pos hs0] using hC s
    _ = B * C * ((1 + s) * Real.exp (-s)) := by ring

omit [NeZero d] in
theorem rootFieldDens_eq_of_integrableOn (x : Rd d) {ζ : ℝ → ℝ} (hζ : Continuous ζ)
    (hB : IntegrableOn (fun s => sphD x s * ζ s) (Ioi 0)) (y : Rd d) :
    rootFieldDens x ζ y = cX x ζ - psiA x ζ y := by
  rw [rootFieldDens_eq_integral]
  simp_rw [sub_mul]
  rw [integral_sub (integrableOn_kDer_mul (y - x) hζ) hB, psiA, cX]
  ring

omit [NeZero d] in
/-- **`ψ_ζ = cX − psiA`** for `d ≥ 2`. -/
theorem rootFieldDens_eq (hd : 2 ≤ d) (x : Rd d) {ζ : ℝ → ℝ} (hζ : Continuous ζ)
    (hζg : ∃ C : ℝ, ∀ s, |ζ s| ≤ C * (1 + |s|)) (y : Rd d) :
    rootFieldDens x ζ y = cX x ζ - psiA x ζ y :=
  rootFieldDens_eq_of_integrableOn x hζ (integrableOn_sphD_mul hd x hζ hζg) y

omit [NeZero d] in
theorem rootFieldDens_eq_zero_of_not_integrableOn (x : Rd d) {ζ : ℝ → ℝ} (hζ : Continuous ζ)
    (hB : ¬ IntegrableOn (fun s => sphD x s * ζ s) (Ioi 0)) (y : Rd d) : rootFieldDens x ζ y = 0 := by
  rw [rootFieldDens_eq_integral, integral_undef, neg_zero]
  intro h
  refine hB ?_
  have e : (fun s => sphD x s * ζ s) = fun s => kDer (y - x) s * ζ s - (kDer (y - x) s - sphD x s) * ζ s := by
    funext s; ring
  rw [e]
  exact (integrableOn_kDer_mul (y - x) hζ).sub h

/-! ## Headline -/

/-- **RDEF headline** (CD l. 1169–1180, blueprint CD-C §5.1): the rooted field-shift density `ψ_ζ` is continuous off the
root and locally integrable. -/
theorem continuousOn_rootFieldDens (x : Rd d) {ζ : ℝ → ℝ} (hζ : Continuous ζ) (hζ0 : ζ 0 = 0)
    (hζg : ∃ C : ℝ, ∀ s, |ζ s| ≤ C * (1 + |s|)) :
    ContinuousOn (rootFieldDens x ζ) {y | y ≠ x} ∧ LocallyIntegrable (rootFieldDens x ζ) := by
  -- `ζ₀ = 0` is the boundary condition of the integration by parts in the definition; not needed below
  have _unused : ζ 0 = 0 := hζ0
  by_cases hB : IntegrableOn (fun s => sphD x s * ζ s) (Ioi 0)
  · have e : rootFieldDens x ζ = fun y => cX x ζ - psiA x ζ y :=
      funext (rootFieldDens_eq_of_integrableOn x hζ hB)
    rw [e]
    exact ⟨continuousOn_const.sub (continuousOn_psiA x hζ),
      (locallyIntegrable_const _).sub (integrable_psiA x hζ hζg).locallyIntegrable⟩
  · have e : rootFieldDens x ζ = fun _ => 0 := funext (rootFieldDens_eq_zero_of_not_integrableOn x hζ hB)
    rw [e]
    exact ⟨continuousOn_const, locallyIntegrable_const 0⟩

/-! ## Node `cd.prop.7.2#outer-field`: the anchored outer field -/

/-- The anchored outer field `O_x(z) = W′(coarse(δ_{x+z}) − coarse(δ_x))` (scales `r ≥ 1`), from CDL's continuous version
`coarsePt` of the coarse point field (`W′` any white noise; the source's outer noise is an independent copy). -/
def outerField (P : Measure Ω) (W : WN d → Ω → ℝ) (x z : Rd d) (ω : Ω) : ℝ :=
  ConformalDimension.Rooting.coarsePt P W (x + z) ω - ConformalDimension.Rooting.coarsePt P W x ω

/-- **Node `cd.prop.7.2#outer-field`** (contract `cd.prop.7.2#outer-field@crit-1`, CD l. 1169–1178; requested form,
GCR "smooth → continuous"). For a white noise `W′`, the anchored outer field
`O_x(z) = ∫_{r ≥ 1} ∫ r^{−(d+1)/2} [K((x + z − y)/r) − K((x − y)/r)] W′(dy, dr)` has a version that is jointly
continuous in `(x, z)` for every `ω` (hence uniformly continuous on compact root-coordinate sets), vanishes at `z = 0`, is
measurable, and equals `W′` of the white-noise vector with the displayed representative almost surely, for every
`(x, z)`. -/
theorem outerField_contract (hW : IsWhiteNoise P W) :
    (∀ ω, Continuous fun p : Rd d × Rd d => outerField P W p.1 p.2 ω) ∧
    (∀ x ω, outerField P W x 0 ω = 0) ∧
    (∀ x z, Measurable (outerField P W x z)) ∧
    ∀ x z, outerField P W x z =ᵐ[P] W (HigherDimLQGMetric.wnsPt 1 (x + z) - HigherDimLQGMetric.wnsPt 1 x) ∧
      ((HigherDimLQGMetric.wnsPt 1 (x + z) - HigherDimLQGMetric.wnsPt 1 x : WN d) : ℝ × Rd d → ℝ) =ᵐ[volume]
        fun p => (Ici (1 : ℝ)).indicator (fun r => HigherDimLFPP.scaleKernel (HigherDimLQGMetric.kappa0 d) r
          (x + z - p.2) - HigherDimLFPP.scaleKernel (HigherDimLQGMetric.kappa0 d) r (x - p.2)) p.1 := by
  refine ⟨fun ω => ?_, fun x ω => by simp [outerField], fun x z => ?_, fun x z => ⟨?_, ?_⟩⟩
  · exact ((ConformalDimension.Rooting.continuous_coarsePt P W ω).comp (continuous_fst.add continuous_snd)).sub
      ((ConformalDimension.Rooting.continuous_coarsePt P W ω).comp continuous_fst)
  · exact (ConformalDimension.Rooting.measurable_coarsePt hW (x + z)).sub
      (ConformalDimension.Rooting.measurable_coarsePt hW x)
  · filter_upwards [ConformalDimension.Rooting.coarsePt_ae hW (x + z), ConformalDimension.Rooting.coarsePt_ae hW x,
      hW.sub_ae (HigherDimLQGMetric.wnsPt 1 (x + z)) (HigherDimLQGMetric.wnsPt 1 x)] with ω h1 h2 h3
    rw [h3, outerField, h1, h2]
  · filter_upwards [Lp.coeFn_sub (HigherDimLQGMetric.wnsPt 1 (x + z)) (HigherDimLQGMetric.wnsPt 1 x),
      HigherDimLQGMetric.coeFn_wnsPt one_pos (x + z), HigherDimLQGMetric.coeFn_wnsPt one_pos x] with p h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
    simp only [HigherDimLQGMetric.wnsPtRep]
    by_cases hp : p.1 ∈ Ici (1 : ℝ)
    · simp only [indicator_of_mem hp]; ring
    · simp only [indicator_of_notMem hp]; ring

end CriticalCase.CD.Rooting
