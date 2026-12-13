import SmallParameterAllDim.G.Remainder.Energy
import SmallParameterAllDim.G.Remainder.GoodEvent
import SmallParameterAllDim.G.Height.Young
import SmallParameterAllDim.G.Chain.Euclid
import SmallParameterAllDim.G.Geometry.ApproxGeod
import SmallParameterAllDim.G.Geodesic.Unique
import HigherDimLQGMetric.Sec4.Lemma41Uniform

/-!
# G Proposition 7.5: growth of the height moments (packet G2-P7g of `planning/PLAN-G.md`)

G = `source/transverse-geodesics-every-dimension-2026-10-26.pdf`, Proposition 7.5, (7.10) (statement p. 21, proof
pp. 21–22): there is `C_d` such that for every fixed `p ≥ p₀ = 4(d+1)`, `limsup_{ξ↓0} ‖M_ξ‖_p / ξ^{2/3} ≤ C_d p^{1/3}`.
We prove the uniform form `m_p ≤ C p^{1/3} ξ^{2/3}` on a `p`-dependent window `(0, ξ₁]`, for every strong `D` and every
a.s. constant-speed geodesic family (`prop75_momentGrowth`), and its transfer to any probability space carrying the
pinned field (`prop75_momentGrowth_prob`).

Route (G Step 3, with Steps 1–2 packaged in Lemma 6.1's tracked form): `q = 2p`; shells `R_j = 2^j R₀`,
`R₀ = B p^{1/3} δ`, `δ = ξ^{2/3}`; on the good event of Lemma 4.2 (exceptional exponent `K = 2p`), a height in
`(R, 2R]` forces a point of a cylinder `C(J, R)` with Euclidean detour `≥ R²/(3τ)` (PG-AG `detour_lower`) and zero
metric defect, so Lemma 6.1 (accuracy `ε = 1/12`) gives `U + ξ V ≥ R²/(4τ)`; Markov at order `q`, `∑_J τ_J^q ≤ 8`,
the dyadic sums and absorption of the `m_p` term give (7.10) with constants independent of `p`.

## Inputs taken as named hypotheses
* `P75.ExponentStmt d` — G2-P7f's (1.11), the first conjunct of `SmallParameterAllDim.G.theoremB`
  (`G/Height/TheoremB.lean`, running), verbatim: discharged by `(theoremB hd h72 h74).1`.
* `P75.Lemma61TrackedStmt d` — G2-P6c's tracked Lemma 6.1 (`lemma61_endpointChains_tracked`, `G/Chain/Lemma61.lean`,
  running) **with one correction**: the coefficient of `ℓ = |1 − ξ Q_ξ|` in the bound for `‖U‖_q` is the
  `q`-independent constant `C` (G p. 22: "the deterministic power error costs `C_d ℓ r^{3/4}`"), not `C_q`. With `C_q ℓ`
  the input is unusable for (7.10): Theorem B only gives `ℓ ≤ C δ²` (and `ℓ ≍ δ²` is expected), so `C_q ℓ` is a
  `p`-dependent multiple of `δ²` and the shell sum yields only `m_p ≤ (C p^{1/3} + C_{2p}²/p) δ`. The corrected form is
  true: in (4.11) the power error `r^{a_ξ} − r` is deterministic, `|r^{a} − r| ≤ C_α ℓ r^α` on a fixed ball.
PG-L42 (`euclid_good_event`, `maxDev_moment_uniform`) and PG-L43's `mpNorm`, `omegaG` have landed and are used directly.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace SmallParameterAllDim.G

open HigherDimLQGMetric HigherDimLQGContinuity
open HigherDimLFPP (Rd e₁)
open HigherDimLFPP.Lower (horiz transv)

variable {d : ℕ}

namespace P75

/-! ## The inputs still being proved (planned statements, as named hypotheses) -/

/-- **G2-P7f, Theorem B (1.11)** (`SmallParameterAllDim.G.theoremB`, first conjunct, verbatim): `−Cξ² ≤ λ ≤ Cξ^{4/3}`,
`λ = 1 − ξ Q_ξ`, for small `ξ` and every strong `D`. -/
def ExponentStmt (d : ℕ) : Prop :=
  ∃ C ξ₁ : ℝ, 0 < ξ₁ ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₁,
    ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
      -C * ξ ^ 2 ≤ 1 - ξ * distExp d ξ ∧ 1 - ξ * distExp d ξ ≤ C * ξ ^ ((4 : ℝ) / 3)

/-- **G2-P6c, Lemma 6.1 with tracked constants, corrected** (G p. 22, Step 2): G2-P6c's
`lemma61_endpointChains_tracked` (same binders, same `U`, `V`, same inequality (6.2), same `V`-bound), except that the
`ℓ`-term of the `U`-bound carries the `q`-independent constant `C` instead of `C_q`:
`‖U‖_q ≤ C √q ξ √(m_{q/2}) + C ℓ + C_q (ξ √ω + ξ²)`, `‖V‖_q ≤ C √q √R`. -/
def Lemma61TrackedStmt (d : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ q₀ : ℝ, 2 ≤ q₀ → 32 * (d : ℝ) / 9 < q₀ →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ, q₀ ≤ q → ∃ ξ₃ Cq : ℝ, 0 < ξ₃ ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₃,
      ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
      ∀ η : DistRd d → C(unitInterval, Rd d),
        (∀ᵐ g ∂(normLGFLaw d), IsConstSpeedGeod (D g) 0 (e₁ d) (η g)) →
      ∀ (J : Set ℝ) (τ lo R : ℝ), 0 < τ → τ ≤ 1 → J ⊆ Icc lo (lo + τ) →
        (∀ t ∈ J, τ / 4 ≤ t ∧ τ / 4 ≤ 1 - t) → 0 < R → R ≤ τ →
      ∃ U V : DistRd d → ℝ≥0∞, Measurable U ∧ Measurable V ∧
        (∀ᵐ g ∂(normLGFLaw d), ∀ z ∈ Chain.cyl (d := d) J R,
          ENNReal.ofReal (‖z‖ + ‖z - e₁ d‖ - 1 - ε * R ^ 2 / τ -
            ((rho D g).1 (0, z) + (rho D g).1 (z, e₁ d) - (rho D g).1 (0, e₁ d))) ≤
            U g + ENNReal.ofReal ξ * V g) ∧
        eLpNorm U (ENNReal.ofReal q) (normLGFLaw d) ≤
          ENNReal.ofReal (C * Real.sqrt q * ξ * Real.sqrt (mpNorm (q / 2) η) + C * |1 - ξ * distExp d ξ| +
            Cq * (ξ * Real.sqrt (omegaG d ξ) + ξ ^ 2)) ∧
        eLpNorm V (ENNReal.ofReal q) (normLGFLaw d) ≤ ENNReal.ofReal (C * Real.sqrt q * Real.sqrt R)

/-! ## Geometry of a height shell (G p. 19; same argument as G2-P7c's draft `Prop72.shell_point`) -/

/-- The interval `J_k` of (6.1) (`bb = false`) or its reflection `1 - J_k` (`bb = true`). -/
def Jb (k : ℕ) (bb : Bool) : Set ℝ := if bb then (fun t => 1 - t) ⁻¹' Chain.Jint k else Chain.Jint k

theorem le_tauK_of_mem_Jint {k : ℕ} {t : ℝ} (ht : t ∈ Chain.Jint k) : t ≤ Chain.tauK k := by
  unfold Chain.Jint Chain.tauK at *
  split_ifs at ht ⊢ with hk
  · linarith [ht.2]
  · exact ht.2

theorem Jb_bounds {k : ℕ} {bb : Bool} {t : ℝ} (ht : t ∈ Jb k bb) :
    Chain.tauK k / 4 ≤ t ∧ Chain.tauK k / 4 ≤ 1 - t := by
  cases bb
  · exact Chain.Jint_bounds (by simpa [Jb] using ht)
  · exact Chain.Jint_bounds_refl (by simpa [Jb] using ht)

theorem Jb_subset (k : ℕ) (bb : Bool) : ∃ lo : ℝ, Jb k bb ⊆ Icc lo (lo + Chain.tauK k) := by
  obtain ⟨lo, hlo⟩ := Chain.Jint_subset k
  cases bb
  · exact ⟨lo, by simpa [Jb] using hlo⟩
  · refine ⟨1 - (lo + Chain.tauK k), fun t ht => ?_⟩
    have h := hlo (by simpa [Jb] using ht)
    exact ⟨by linarith [h.2], by linarith [h.1]⟩

/-- The distance to `[0, e₁]` dominates the transverse part. -/
theorem norm_transv_le_infDist (hd : 1 ≤ d) (z : Rd d) :
    ‖transv z‖ ≤ Metric.infDist z (segment ℝ (0 : Rd d) (e₁ d)) := by
  refine (Metric.le_infDist ⟨0, left_mem_segment ℝ _ _⟩).2 fun w hw => ?_
  rw [segment_eq_image] at hw
  obtain ⟨b, -, rfl⟩ := hw
  simp only [smul_zero, zero_add]
  rw [dist_eq_norm]
  have : transv (z - b • e₁ d) = transv z := by
    rw [HigherDimLFPP.Lower.transv_sub, HigherDimLFPP.Lower.transv_smul_e₁ hd, sub_zero]
  calc ‖transv z‖ = ‖transv (z - b • e₁ d)‖ := by rw [this]
    _ ≤ ‖z - b • e₁ d‖ := HigherDimLFPP.Lower.norm_transv_le hd _

theorem one_third_lt_sqrt_two_sub_one : (1 / 3 : ℝ) < Real.sqrt 2 - 1 := by
  have : (4 / 3 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

/-- **The geometric step of G p. 19** (the sentence before (7.4), (7.4) itself and the geodesic triangle equality): if
`η` is a `b`-Euclidean geodesic (`ApproxGeodRd`) and its height `M` lies in `[R, 2R]` with `9b ≤ R`, then a point `z`
of `η` attaining `M` lies in a cylinder `C(J, R)` (`J = J_k` or `1 - J_k`, `k ≠ 1`) with `R ≤ τ_k`, has Euclidean
detour at least `R²/(3τ_k)`, and satisfies `D(0,z) + D(z,e₁) - D(0,e₁) = 0`. -/
theorem shell_point (hd : 1 ≤ d) {D : Rd d × Rd d → ℝ} {η : C(unitInterval, Rd d)} {b R : ℝ}
    (hA : ApproxGeodRd d D η b) (hR : 0 < R) (hbR : 9 * b ≤ R)
    (hRM : R ≤ STG.maxDev d η) (hM2 : STG.maxDev d η ≤ 2 * R) :
    ∃ z : Rd d, ∃ k : ℕ, ∃ bb : Bool, k ≠ 1 ∧ R ≤ Chain.tauK k ∧ z ∈ Chain.cyl (Jb k bb) R ∧
      R ^ 2 / (3 * Chain.tauK k) ≤ ‖z‖ + ‖z - e₁ d‖ - 1 ∧
      D (0, z) + D (z, e₁ d) - D (0, e₁ d) = 0 := by
  set f : unitInterval → ℝ := fun t => Metric.infDist (η t) (segment ℝ (0 : Rd d) (e₁ d)) with hfdef
  have hfc : Continuous f := (Metric.continuous_infDist_pt _).comp η.continuous
  obtain ⟨t₀, -, ht₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hfc.continuousOn
  have hM : STG.maxDev d η = f t₀ :=
    le_antisymm (ciSup_le fun t => ht₀ (mem_univ t)) (le_ciSup (isCompact_range hfc).bddAbove t₀)
  set z := η t₀ with hz
  have hexc : ‖z‖ + ‖z - e₁ d‖ - 1 ≤ 3 * b := hA.norm_add_norm_sub_le hd t₀
  have hb0 : 0 ≤ b := hA.nonneg
  have hRf : R ≤ f t₀ := hM ▸ hRM
  have h0 : 0 ≤ horiz z := by
    by_contra hneg
    replace hneg := lt_of_not_ge hneg
    have h1 : f t₀ ≤ ‖z‖ := by
      have := Metric.infDist_le_dist_of_mem (x := z) (left_mem_segment ℝ (0 : Rd d) (e₁ d))
      rwa [dist_zero_right] at this
    have h2 := one_sub_horiz_le_norm hd z
    linarith
  have h1 : horiz z ≤ 1 := by
    by_contra hneg
    replace hneg := lt_of_not_ge hneg
    have h1 : f t₀ ≤ ‖z - e₁ d‖ := by
      have := Metric.infDist_le_dist_of_mem (x := z) (right_mem_segment ℝ (0 : Rd d) (e₁ d))
      rwa [dist_eq_norm] at this
    have h2 := horiz_le_norm hd z
    linarith
  have hfr : f t₀ ≤ ‖transv z‖ := by
    have := Metric.infDist_le_dist_of_mem (x := z) (smul_e₁_mem_segment (d := d) ⟨h0, h1⟩)
    rwa [dist_smul_horiz] at this
  have hrf : ‖transv z‖ ≤ f t₀ := norm_transv_le_infDist hd z
  have hsq := one_third_lt_sqrt_two_sub_one
  have hlt : ‖z‖ + ‖z - e₁ d‖ - 1 < (Real.sqrt 2 - 1) * ‖transv z‖ := by
    have : (1 / 3) * R < (Real.sqrt 2 - 1) * R := mul_lt_mul_of_pos_right hsq hR
    have : (Real.sqrt 2 - 1) * R ≤ (Real.sqrt 2 - 1) * ‖transv z‖ :=
      mul_le_mul_of_nonneg_left (hRf.trans hfr) (by linarith)
    linarith
  have hrh := lt_horiz_of_excess_lt hd hlt
  have hrh' := lt_one_sub_horiz_of_excess_lt hd hlt
  have hr0 : 0 ≤ ‖transv z‖ := norm_nonneg _
  have hh01 : horiz z ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  obtain ⟨k, hk1, hJ⟩ := Chain.Jint_cover hh01
  have hRr : R ≤ ‖transv z‖ := hRf.trans hfr
  have hcylr : ‖transv z‖ ≤ 2 * R := hrf.trans (hM ▸ hM2)
  have hT : D (0, z) + D (z, e₁ d) - D (0, e₁ d) = 0 := by
    rw [hz, hA.d_zero_eq t₀, hA.d_one_eq t₀]; ring
  rcases hJ with hJ | hJ
  · have hτ := le_tauK_of_mem_Jint hJ
    refine ⟨z, k, false, hk1, by linarith, ⟨by simpa [Jb] using hJ, hcylr⟩, ?_, hT⟩
    exact detour_lower hd hR.le hRr hrh.le hrh'.le ((min_le_left _ _).trans hτ)
  · have hτ := le_tauK_of_mem_Jint hJ
    refine ⟨z, k, true, hk1, by linarith, ⟨by simpa [Jb] using hJ, hcylr⟩, ?_, hT⟩
    exact detour_lower hd hR.le hRr hrh.le hrh'.le ((min_le_right _ _).trans hτ)

/-! ## Markov's inequality from `L^q` bounds -/

theorem lintegral_rpow_le_of_eLpNorm_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {U : α → ℝ≥0∞}
    {q u : ℝ} (hq : 0 < q) (hu : 0 ≤ u) (h : eLpNorm U (ENNReal.ofReal q) μ ≤ ENNReal.ofReal u) :
    ∫⁻ x, U x ^ q ∂μ ≤ ENNReal.ofReal (u ^ q) := by
  have hne : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq).ne'
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hne ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq.le] at h
  have h2 := ENNReal.rpow_le_rpow h hq.le
  rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hq.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg hu hq.le] at h2
  simpa only [enorm_eq_self] using h2

/-- Markov at order `q`: `μ{a ≤ W} ≤ (w/a)^q` when `∫ W^q ≤ w^q`. -/
theorem meas_ge_le_of_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α} {W : α → ℝ≥0∞}
    (hW : Measurable W) {q w a : ℝ} (hq : 0 < q) (hw : 0 ≤ w) (ha : 0 < a)
    (hint : ∫⁻ x, W x ^ q ∂μ ≤ ENNReal.ofReal (w ^ q)) :
    μ {x | ENNReal.ofReal a ≤ W x} ≤ ENNReal.ofReal ((w / a) ^ q) := by
  have hapos : 0 < a ^ q := Real.rpow_pos_of_pos ha q
  have hEa : ENNReal.ofReal a ^ q = ENNReal.ofReal (a ^ q) := ENNReal.ofReal_rpow_of_nonneg ha.le hq.le
  have hsub : {x | ENNReal.ofReal a ≤ W x} ⊆ {x | ENNReal.ofReal a ^ q ≤ W x ^ q} :=
    fun x hx => ENNReal.rpow_le_rpow hx hq.le
  calc μ {x | ENNReal.ofReal a ≤ W x}
      ≤ μ {x | ENNReal.ofReal a ^ q ≤ W x ^ q} := measure_mono hsub
    _ ≤ (∫⁻ x, W x ^ q ∂μ) / ENNReal.ofReal a ^ q :=
        meas_ge_le_lintegral_div (hW.pow_const q).aemeasurable
          (by rw [hEa]; exact (ENNReal.ofReal_pos.2 hapos).ne') (by rw [hEa]; exact ENNReal.ofReal_ne_top)
    _ ≤ ENNReal.ofReal (w ^ q) / ENNReal.ofReal (a ^ q) := by rw [hEa]; gcongr
    _ = ENNReal.ofReal ((w / a) ^ q) := by
        rw [← ENNReal.ofReal_div_of_pos hapos, Real.div_rpow hw ha.le]

/-- Markov for `U + x V` from `L^q` bounds: `μ{a ≤ U + xV} ≤ (2u/a)^q + (2xv/a)^q`. -/
theorem meas_le_add_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {U V : α → ℝ≥0∞}
    (hU : Measurable U) (hV : Measurable V) {q u v x a : ℝ} (hq : 0 < q) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hx : 0 ≤ x) (ha : 0 < a)
    (hUq : eLpNorm U (ENNReal.ofReal q) μ ≤ ENNReal.ofReal u)
    (hVq : eLpNorm V (ENNReal.ofReal q) μ ≤ ENNReal.ofReal v) :
    μ {g | ENNReal.ofReal a ≤ U g + ENNReal.ofReal x * V g} ≤
      ENNReal.ofReal ((2 * u / a) ^ q + (2 * x * v / a) ^ q) := by
  have ha2 : 0 < a / 2 := by linarith
  have hsub : {g | ENNReal.ofReal a ≤ U g + ENNReal.ofReal x * V g} ⊆
      {g | ENNReal.ofReal (a / 2) ≤ U g} ∪ {g | ENNReal.ofReal (a / 2) ≤ ENNReal.ofReal x * V g} := by
    intro g hg
    by_contra hn
    simp only [mem_union, Set.mem_ofPred_eq, not_or, not_le] at hn hg
    have : U g + ENNReal.ofReal x * V g < ENNReal.ofReal (a / 2) + ENNReal.ofReal (a / 2) :=
      ENNReal.add_lt_add hn.1 hn.2
    rw [← ENNReal.ofReal_add ha2.le ha2.le, add_halves] at this
    exact absurd hg (not_le.2 this)
  have h1 := meas_ge_le_of_lintegral (μ := μ) hU hq hu ha2 (lintegral_rpow_le_of_eLpNorm_le hq hu hUq)
  have hxv : ∫⁻ g, (ENNReal.ofReal x * V g) ^ q ∂μ ≤ ENNReal.ofReal ((x * v) ^ q) := by
    have hV' := lintegral_rpow_le_of_eLpNorm_le hq hv hVq
    calc ∫⁻ g, (ENNReal.ofReal x * V g) ^ q ∂μ = ∫⁻ g, ENNReal.ofReal (x ^ q) * V g ^ q ∂μ := by
          refine lintegral_congr fun g => ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ENNReal.ofReal_rpow_of_nonneg hx hq.le]
      _ = ENNReal.ofReal (x ^ q) * ∫⁻ g, V g ^ q ∂μ := lintegral_const_mul _ (hV.pow_const q)
      _ ≤ ENNReal.ofReal (x ^ q) * ENNReal.ofReal (v ^ q) := by gcongr
      _ = ENNReal.ofReal ((x * v) ^ q) := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hx q), Real.mul_rpow hx hv]
  have h2 := meas_ge_le_of_lintegral (μ := μ) (hV.const_mul (ENNReal.ofReal x)) hq (mul_nonneg hx hv) ha2 hxv
  calc μ {g | ENNReal.ofReal a ≤ U g + ENNReal.ofReal x * V g}
      ≤ μ {g | ENNReal.ofReal (a / 2) ≤ U g} +
          μ {g | ENNReal.ofReal (a / 2) ≤ ENNReal.ofReal x * V g} := (measure_mono hsub).trans
        (measure_union_le _ _)
    _ ≤ ENNReal.ofReal ((u / (a / 2)) ^ q) + ENNReal.ofReal ((x * v / (a / 2)) ^ q) := add_le_add h1 h2
    _ = ENNReal.ofReal ((2 * u / a) ^ q + (2 * x * v / a) ^ q) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 2
        · congr 1; field_simp
        · congr 1; field_simp

/-! ## Real inequalities -/

/-- `M^p ≤ ξ^p M^{2p} + ξ^{-p}` (split at `ξ M = 1`). -/
theorem rpow_le_mul_add_inv {M ξ p : ℝ} (hM : 0 ≤ M) (hξ : 0 < ξ) (hp : 0 < p) :
    M ^ p ≤ ξ ^ p * M ^ (2 * p) + (ξ ^ p)⁻¹ := by
  have hM2 : M ^ (2 * p) = M ^ p * M ^ p := by
    rw [two_mul, Real.rpow_add' hM (by linarith)]
  have hMp : 0 ≤ M ^ p := Real.rpow_nonneg hM p
  have hxp : 0 < ξ ^ p := Real.rpow_pos_of_pos hξ p
  rcases le_or_gt 1 (ξ * M) with h | h
  · have h1 : 1 ≤ ξ ^ p * M ^ p := by
      rw [← Real.mul_rpow hξ.le hM]; exact Real.one_le_rpow h hp.le
    have : M ^ p ≤ ξ ^ p * M ^ (2 * p) := by
      rw [hM2]; nlinarith
    linarith [inv_pos.2 hxp]
  · have hle : M ≤ ξ⁻¹ := by
      calc M = ξ * M * ξ⁻¹ := by field_simp
        _ ≤ 1 * ξ⁻¹ := mul_le_mul_of_nonneg_right h.le (inv_nonneg.2 hξ.le)
        _ = ξ⁻¹ := one_mul _
    have h1 : M ^ p ≤ (ξ ^ p)⁻¹ := by
      rw [← Real.inv_rpow hξ.le]; exact Real.rpow_le_rpow hM hle hp.le
    have h2 : 0 ≤ ξ ^ p * M ^ (2 * p) := by positivity
    linarith

/-- `(x + y)^r ≤ 2^r (x^r + y^r)`. -/
theorem add_rpow_le_two_mul {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 0 ≤ r) :
    (x + y) ^ r ≤ 2 ^ r * (x ^ r + y ^ r) := by
  have hm : x + y ≤ 2 * max x y := by
    rcases le_total x y with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have h1 : (x + y) ^ r ≤ (2 * max x y) ^ r := Real.rpow_le_rpow (by positivity) hm hr
  rw [Real.mul_rpow (by norm_num) (le_max_of_le_left hx)] at h1
  have h2 : max x y ^ r ≤ x ^ r + y ^ r := by
    rcases le_total x y with h | h
    · rw [max_eq_right h]; linarith [Real.rpow_nonneg hx r]
    · rw [max_eq_left h]; linarith [Real.rpow_nonneg hy r]
  calc (x + y) ^ r ≤ 2 ^ r * max x y ^ r := h1
    _ ≤ 2 ^ r * (x ^ r + y ^ r) := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- `τ_k^q ≤ 2 (1/2)^k` for `q ≥ 1`. -/
theorem tauK_rpow_le {q : ℝ} (hq : 1 ≤ q) (k : ℕ) : Chain.tauK k ^ q ≤ 2 * (1 / 2 : ℝ) ^ k := by
  unfold Chain.tauK
  split_ifs with hk
  · subst hk; simp
  · have h0 : 0 < (1 / 2 : ℝ) ^ k := by positivity
    have h1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have : ((1 / 2 : ℝ) ^ k) ^ q ≤ ((1 / 2 : ℝ) ^ k) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge h0 h1 hq
    rw [Real.rpow_one] at this
    linarith

theorem summable_tauK_rpow {q : ℝ} (hq : 1 ≤ q) : Summable fun k => Chain.tauK k ^ q :=
  Summable.of_nonneg_of_le (fun k => Real.rpow_nonneg (Chain.tauK_pos k).le q) (tauK_rpow_le hq)
    (summable_geometric_two.mul_left 2)

theorem tsum_tauK_rpow_le {q : ℝ} (hq : 1 ≤ q) : ∑' k, Chain.tauK k ^ q ≤ 4 := by
  calc ∑' k, Chain.tauK k ^ q ≤ ∑' k : ℕ, 2 * (1 / 2 : ℝ) ^ k :=
        Summable.tsum_le_tsum (tauK_rpow_le hq) (summable_tauK_rpow hq) (summable_geometric_two.mul_left 2)
    _ = 4 := by rw [tsum_mul_left, tsum_geometric_two]; norm_num

/-- `c a^p ≤ (c a)^p` for `c ≥ 1`, `a ≥ 0`, `p ≥ 1`. -/
theorem mul_rpow_le_rpow_mul {a c p : ℝ} (ha : 0 ≤ a) (hc : 1 ≤ c) (hp : 1 ≤ p) : c * a ^ p ≤ (c * a) ^ p := by
  rw [Real.mul_rpow (by linarith) ha]
  have : c ≤ c ^ p := by
    calc c = c ^ (1 : ℝ) := (Real.rpow_one c).symm
      _ ≤ c ^ p := Real.rpow_le_rpow_of_exponent_le hc hp
  exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg ha p)

/-- `(r^j)^p = (r^p)^j`. -/
theorem pow_rpow_comm {r : ℝ} (hr : 0 ≤ r) (j : ℕ) (p : ℝ) : (r ^ j) ^ p = (r ^ p) ^ j := by
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hr, ← Real.rpow_mul hr, mul_comm]

/-- **The dyadic shell sums**: for `k ≥ 1`, `p ≥ 1`, `c ≥ 0`, `R₀ > 0`,
`∑_j (c / (R₀ 2^j)^k)^p ≤ 2 (c / R₀^k)^p` (summable). -/
theorem tsum_geom_rpow_le {c R₀ p : ℝ} {k : ℕ} (hc : 0 ≤ c) (hR₀ : 0 < R₀) (hk : 1 ≤ k) (hp : 1 ≤ p) :
    Summable (fun j : ℕ => (c / (R₀ * 2 ^ j) ^ k) ^ p) ∧
      ∑' j : ℕ, (c / (R₀ * 2 ^ j) ^ k) ^ p ≤ 2 * (c / R₀ ^ k) ^ p := by
  set r : ℝ := ((1 / 2 : ℝ) ^ k) ^ p with hr
  have hr0 : 0 ≤ r := by positivity
  have hhalf : (1 / 2 : ℝ) ^ k ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      _ = 1 / 2 := pow_one _
  have hr1 : r ≤ 1 / 2 := by
    calc r ≤ ((1 / 2 : ℝ) ^ k) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by positivity) (hhalf.trans (by norm_num)) hp
      _ ≤ 1 / 2 := by rw [Real.rpow_one]; exact hhalf
  have he : ∀ j : ℕ, (c / (R₀ * 2 ^ j) ^ k) ^ p = (c / R₀ ^ k) ^ p * r ^ j := by
    intro j
    have : c / (R₀ * 2 ^ j) ^ k = (c / R₀ ^ k) * ((1 / 2 : ℝ) ^ k) ^ j := by
      rw [← pow_mul, mul_pow, ← pow_mul, one_div_pow, mul_comm k j]
      field_simp
    rw [this, Real.mul_rpow (by positivity) (by positivity), pow_rpow_comm (by positivity)]
  have hs : Summable fun j : ℕ => r ^ j := summable_geometric_of_lt_one hr0 (by linarith)
  refine ⟨?_, ?_⟩
  · simp_rw [he]; exact hs.mul_left _
  · simp_rw [he]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 (by linarith)]
    have h1 : (1 - r)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have h2 : 0 ≤ (c / R₀ ^ k) ^ p := by positivity
    nlinarith

/-- `ξ^{1/12} log(e/ξ) ≤ 13` for `0 < ξ ≤ 1`. -/
theorem rpow_twelfth_mul_logE_le {ξ : ℝ} (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) :
    ξ ^ ((1 : ℝ) / 12) * Real.log (Real.exp 1 / ξ) ≤ 13 := by
  have hlog : Real.log ξ⁻¹ ≤ (ξ⁻¹) ^ ((1 : ℝ) / 12) / (1 / 12) :=
    Real.log_le_rpow_div (by positivity) (by norm_num)
  have hinv : ξ ^ ((1 : ℝ) / 12) * (ξ⁻¹) ^ ((1 : ℝ) / 12) = 1 := by
    rw [Real.inv_rpow hξ.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hξ _).ne']
  have hLeq : Real.log (Real.exp 1 / ξ) = 1 + Real.log ξ⁻¹ := by
    rw [Real.log_div (Real.exp_pos 1).ne' hξ.ne', Real.log_exp, Real.log_inv]; ring
  have ha0 : 0 < ξ ^ ((1 : ℝ) / 12) := Real.rpow_pos_of_pos hξ _
  have ha1 : ξ ^ ((1 : ℝ) / 12) ≤ 1 := Real.rpow_le_one hξ.le hξ1 (by norm_num)
  have hal : ξ ^ ((1 : ℝ) / 12) * Real.log ξ⁻¹ ≤ 12 := by
    calc ξ ^ ((1 : ℝ) / 12) * Real.log ξ⁻¹ ≤ ξ ^ ((1 : ℝ) / 12) * ((ξ⁻¹) ^ ((1 : ℝ) / 12) / (1 / 12)) :=
          mul_le_mul_of_nonneg_left hlog ha0.le
      _ = 12 := by rw [← mul_div_assoc, hinv]; norm_num
  rw [hLeq, mul_add, mul_one]
  linarith

/-- **Absorption** (G p. 22, last display): if `m^p ≤ X₁^p + (a m)^p + X₂^p + X₃^p + X₄^p` with `a ≤ 1/2`, `p ≥ 1`
and every `X_i ≤ Y`, then `m ≤ 8 Y`. -/
theorem absorb {m a p Y X₁ X₂ X₃ X₄ : ℝ} (hm : 0 ≤ m) (ha : 0 ≤ a) (ha2 : a ≤ 1 / 2) (hp : 1 ≤ p)
    (h1 : 0 ≤ X₁) (h2 : 0 ≤ X₂) (h3 : 0 ≤ X₃) (h4 : 0 ≤ X₄)
    (hY1 : X₁ ≤ Y) (hY2 : X₂ ≤ Y) (hY3 : X₃ ≤ Y) (hY4 : X₄ ≤ Y)
    (h : m ^ p ≤ X₁ ^ p + (a * m) ^ p + X₂ ^ p + X₃ ^ p + X₄ ^ p) : m ≤ 8 * Y := by
  have hp0 : 0 < p := by linarith
  have hY : 0 ≤ Y := h1.trans hY1
  have hap : a ^ p ≤ 1 / 2 := by
    calc a ^ p ≤ (1 / 2 : ℝ) ^ p := Real.rpow_le_rpow ha ha2 hp0.le
      _ ≤ (1 / 2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hp
      _ = 1 / 2 := Real.rpow_one _
  have hmp : 0 ≤ m ^ p := Real.rpow_nonneg hm p
  have hb : ∀ X, 0 ≤ X → X ≤ Y → X ^ p ≤ Y ^ p := fun X hX hXY => Real.rpow_le_rpow hX hXY hp0.le
  have hk : m ^ p ≤ 8 * Y ^ p := by
    rw [Real.mul_rpow ha hm] at h
    have := hb X₁ h1 hY1; have := hb X₂ h2 hY2; have := hb X₃ h3 hY3; have := hb X₄ h4 hY4
    nlinarith
  have h8 : 8 * Y ^ p ≤ (8 * Y) ^ p := mul_rpow_le_rpow_mul hY (by norm_num) hp
  exact (Real.rpow_le_rpow_iff hm (by positivity) hp0).1 (hk.trans h8)

/-! ## One height shell (G p. 22, Step 3: the geodesic witness and the block sum) -/

/-- **The probability of one height shell on the good event** (G p. 19 / p. 22): suppose that on `Gset` the paths
`η g` are `b`-Euclidean geodesics of `ρ g`, `9b ≤ R`, and that for every block `(k, bb)` with `R ≤ τ_k` the chain
variables `U, V` of Lemma 6.1 (accuracy `1/12`) have `‖U‖_q ≤ u`, `‖V‖_q ≤ v`. Then
`μ{R < M ≤ 2R} ∩ Gset ≤ 8 ((8u/R²)^q + (8ξv/R²)^q)`. -/
theorem shell_prob_le (hd : 1 ≤ d) {μ : Measure (DistRd d)} {ρ : DistRd d → Rd d × Rd d → ℝ}
    {η : DistRd d → C(unitInterval, Rd d)} {Gset : Set (DistRd d)} {b R ξ q u v : ℝ}
    (hgeo : ∀ᵐ g ∂μ, g ∈ Gset → ApproxGeodRd d (ρ g) (η g) b)
    (hR : 0 < R) (hbR : 9 * b ≤ R) (hξ : 0 ≤ ξ) (hq : 1 ≤ q) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hUV : ∀ (k : ℕ) (bb : Bool), R ≤ Chain.tauK k → ∃ U V : DistRd d → ℝ≥0∞, Measurable U ∧ Measurable V ∧
      (∀ᵐ g ∂μ, ∀ z ∈ Chain.cyl (d := d) (Jb k bb) R,
        ENNReal.ofReal (‖z‖ + ‖z - e₁ d‖ - 1 - 1 / 12 * R ^ 2 / Chain.tauK k -
          (ρ g (0, z) + ρ g (z, e₁ d) - ρ g (0, e₁ d))) ≤ U g + ENNReal.ofReal ξ * V g) ∧
      eLpNorm U (ENNReal.ofReal q) μ ≤ ENNReal.ofReal u ∧ eLpNorm V (ENNReal.ofReal q) μ ≤ ENNReal.ofReal v) :
    μ ({g | R < STG.maxDev d (η g) ∧ STG.maxDev d (η g) ≤ 2 * R} ∩ Gset) ≤
      ENNReal.ofReal (8 * ((8 * u / R ^ 2) ^ q + (8 * ξ * v / R ^ 2) ^ q)) := by
  have hq0 : 0 < q := by linarith
  have hch : ∀ (k : ℕ) (bb : Bool), ∃ U V : DistRd d → ℝ≥0∞, R ≤ Chain.tauK k → (Measurable U ∧ Measurable V ∧
      (∀ᵐ g ∂μ, ∀ z ∈ Chain.cyl (d := d) (Jb k bb) R,
        ENNReal.ofReal (‖z‖ + ‖z - e₁ d‖ - 1 - 1 / 12 * R ^ 2 / Chain.tauK k -
          (ρ g (0, z) + ρ g (z, e₁ d) - ρ g (0, e₁ d))) ≤ U g + ENNReal.ofReal ξ * V g) ∧
      eLpNorm U (ENNReal.ofReal q) μ ≤ ENNReal.ofReal u ∧ eLpNorm V (ENNReal.ofReal q) μ ≤ ENNReal.ofReal v) := by
    intro k bb
    by_cases h : R ≤ Chain.tauK k
    · obtain ⟨U, V, hUV'⟩ := hUV k bb h
      exact ⟨U, V, fun _ => hUV'⟩
    · exact ⟨0, 0, fun h' => absurd h' h⟩
  choose U V hUV' using hch
  set W : ℝ := (8 * u / R ^ 2) ^ q + (8 * ξ * v / R ^ 2) ^ q with hWdef
  have hW0 : 0 ≤ W := by positivity
  set E : ℕ → Bool → Set (DistRd d) := fun k bb =>
    {g | R ≤ Chain.tauK k ∧ ENNReal.ofReal (R ^ 2 / (4 * Chain.tauK k)) ≤ U k bb g + ENNReal.ofReal ξ * V k bb g}
    with hEdef
  -- every block event has probability at most `τ_k^q W`
  have hE : ∀ k bb, μ (E k bb) ≤ ENNReal.ofReal (Chain.tauK k ^ q * W) := by
    intro k bb
    by_cases h : R ≤ Chain.tauK k
    · obtain ⟨hUm, hVm, -, hUq, hVq⟩ := hUV' k bb h
      have hτ := Chain.tauK_pos k
      have ha : 0 < R ^ 2 / (4 * Chain.tauK k) := by positivity
      refine (measure_mono fun g hg => hg.2).trans ((meas_le_add_le hUm hVm hq0 hu hv hξ ha hUq hVq).trans
        (le_of_eq ?_))
      congr 1
      have e1 : 2 * u / (R ^ 2 / (4 * Chain.tauK k)) = Chain.tauK k * (8 * u / R ^ 2) := by
        field_simp; ring
      have e2 : 2 * ξ * v / (R ^ 2 / (4 * Chain.tauK k)) = Chain.tauK k * (8 * ξ * v / R ^ 2) := by
        field_simp; ring
      rw [e1, e2, Real.mul_rpow hτ.le (by positivity), Real.mul_rpow hτ.le (by positivity), hWdef]
      ring
    · have : E k bb = ∅ := by
        ext g; simp only [hEdef, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        exact fun h' => absurd h' h
      rw [this, measure_empty]; exact bot_le
  -- the shell event is a.s. covered by the block events
  have hall : ∀ᵐ g ∂μ, ∀ (k : ℕ) (bb : Bool), R ≤ Chain.tauK k → ∀ z ∈ Chain.cyl (d := d) (Jb k bb) R,
      ENNReal.ofReal (‖z‖ + ‖z - e₁ d‖ - 1 - 1 / 12 * R ^ 2 / Chain.tauK k -
        (ρ g (0, z) + ρ g (z, e₁ d) - ρ g (0, e₁ d))) ≤ U k bb g + ENNReal.ofReal ξ * V k bb g := by
    rw [ae_all_iff]; intro k
    rw [ae_all_iff]; intro bb
    by_cases h : R ≤ Chain.tauK k
    · filter_upwards [(hUV' k bb h).2.2.1] with g hg
      exact fun _ => hg
    · exact Eventually.of_forall fun g h' => absurd h' h
  have hcov : ({g | R < STG.maxDev d (η g) ∧ STG.maxDev d (η g) ≤ 2 * R} ∩ Gset) ≤ᵐ[μ]
      (⋃ k, (E k false ∪ E k true) : Set (DistRd d)) := by
    filter_upwards [hgeo, hall] with g hg hg2 hmem
    obtain ⟨⟨hRM, hM2⟩, hG⟩ := hmem
    obtain ⟨z, k, bb, -, hRτ, hz, hdet, hdef⟩ := shell_point hd (hg hG) hR hbR hRM.le hM2
    have hτ := Chain.tauK_pos k
    have hin : g ∈ E k bb := by
      refine ⟨hRτ, le_trans (ENNReal.ofReal_le_ofReal ?_) (hg2 k bb hRτ z hz)⟩
      rw [hdef]
      have : R ^ 2 / (4 * Chain.tauK k) = R ^ 2 / (3 * Chain.tauK k) - 1 / 12 * R ^ 2 / Chain.tauK k := by
        field_simp; ring
      linarith
    simp only [mem_iUnion, mem_union]
    cases bb
    · exact ⟨k, Or.inl hin⟩
    · exact ⟨k, Or.inr hin⟩
  have hsum : Summable fun k => 2 * (Chain.tauK k ^ q * W) :=
    ((summable_tauK_rpow hq).mul_right W).mul_left 2
  calc μ ({g | R < STG.maxDev d (η g) ∧ STG.maxDev d (η g) ≤ 2 * R} ∩ Gset)
      ≤ μ (⋃ k, (E k false ∪ E k true)) := measure_mono_ae hcov
    _ ≤ ∑' k, μ (E k false ∪ E k true) := measure_iUnion_le _
    _ ≤ ∑' k, ENNReal.ofReal (2 * (Chain.tauK k ^ q * W)) := by
        refine ENNReal.tsum_le_tsum fun k => (measure_union_le _ _).trans ?_
        have h0 : 0 ≤ Chain.tauK k ^ q * W := mul_nonneg (Real.rpow_nonneg (Chain.tauK_pos k).le q) hW0
        rw [two_mul, ENNReal.ofReal_add h0 h0]
        exact add_le_add (hE k false) (hE k true)
    _ = ENNReal.ofReal (∑' k, 2 * (Chain.tauK k ^ q * W)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (by norm_num)
          (mul_nonneg (Real.rpow_nonneg (Chain.tauK_pos k).le q) hW0)) hsum).symm
    _ ≤ ENNReal.ofReal (8 * W) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [tsum_mul_left, tsum_mul_right]
        have := tsum_tauK_rpow_le hq
        nlinarith

/-! ## Dyadic layer cake -/

/-- **Dyadic layer cake** (G p. 22: "multiply (7.14) by `(2R)^p` and sum over `R = 2^j R₀`"): for a measurable
`f ≥ 0`, a measurable set `Gm` and `R₀ > 0`,
`∫ f^p ≤ R₀^p + ∑_j (2R_j)^p μ({R_j < f ≤ 2R_j} ∩ Gm) + ∫_{Gmᶜ} f^p`, `R_j = 2^j R₀`. -/
theorem lintegral_rpow_le_shells {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℝ} (hf : Measurable f) {Gm : Set α} (hGm : MeasurableSet Gm) {R₀ p : ℝ} (hR₀ : 0 < R₀)
    (hp : 0 < p) :
    ∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ ≤ ENNReal.ofReal (R₀ ^ p) +
      ∑' j : ℕ, ENNReal.ofReal ((2 * (R₀ * 2 ^ j)) ^ p) *
        μ ({x | R₀ * 2 ^ j < f x ∧ f x ≤ 2 * (R₀ * 2 ^ j)} ∩ Gm) +
      ∫⁻ x, Gmᶜ.indicator (fun x => ENNReal.ofReal (f x) ^ p) x ∂μ := by
  set S : ℕ → Set α := fun j => {x | R₀ * 2 ^ j < f x ∧ f x ≤ 2 * (R₀ * 2 ^ j)} ∩ Gm with hSdef
  have hS : ∀ j, MeasurableSet (S j) := fun j =>
    ((measurableSet_lt measurable_const hf).inter (measurableSet_le hf measurable_const)).inter hGm
  have hpt : ∀ x, ENNReal.ofReal (f x) ^ p ≤ ENNReal.ofReal (R₀ ^ p) +
      ∑' j : ℕ, (S j).indicator (fun _ => ENNReal.ofReal ((2 * (R₀ * 2 ^ j)) ^ p)) x +
      Gmᶜ.indicator (fun x => ENNReal.ofReal (f x) ^ p) x := by
    intro x
    by_cases hx : x ∈ Gm
    · by_cases hfx : f x ≤ R₀
      · have : ENNReal.ofReal (f x) ^ p ≤ ENNReal.ofReal (R₀ ^ p) := by
          rw [← ENNReal.ofReal_rpow_of_pos hR₀]
          exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hfx) hp.le
        exact this.trans (le_add_right (le_add_right le_rfl))
      · push Not at hfx
        have hex : ∃ n : ℕ, f x ≤ 2 * (R₀ * 2 ^ n) := by
          obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (f x / R₀) (by norm_num : (1 : ℝ) < 2)
          refine ⟨n, ?_⟩
          have : f x ≤ R₀ * 2 ^ n := by rw [div_lt_iff₀ hR₀] at hn; linarith
          nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]
        classical
        set n := Nat.find hex with hn
        have hn1 : f x ≤ 2 * (R₀ * 2 ^ n) := Nat.find_spec hex
        have hn0 : R₀ * 2 ^ n < f x := by
          rcases Nat.eq_zero_or_pos n with h0 | hpos
          · rw [h0, pow_zero, mul_one]; exact hfx
          · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hpos
            have hk' : n = k + 1 := by omega
            have := Nat.find_min hex (show k < Nat.find hex by omega)
            push Not at this
            rw [hk', pow_succ]; linarith
        have hxS : x ∈ S n := ⟨⟨hn0, hn1⟩, hx⟩
        have h1 : ENNReal.ofReal (f x) ^ p ≤ ENNReal.ofReal ((2 * (R₀ * 2 ^ n)) ^ p) := by
          have hfx0 : 0 ≤ f x := by linarith
          rw [ENNReal.ofReal_rpow_of_nonneg hfx0 hp.le]
          exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by linarith [hR₀]) hn1 hp.le)
        have h2 : ENNReal.ofReal ((2 * (R₀ * 2 ^ n)) ^ p) ≤
            ∑' j : ℕ, (S j).indicator (fun _ => ENNReal.ofReal ((2 * (R₀ * 2 ^ j)) ^ p)) x := by
          refine le_trans (le_of_eq ?_) (ENNReal.le_tsum n)
          rw [indicator_of_mem hxS]
        exact (h1.trans h2).trans ((le_add_left le_rfl).trans (le_add_right le_rfl))
    · rw [indicator_of_mem (show x ∈ Gmᶜ from hx)]
      exact le_add_left le_rfl
  have hm1 : Measurable fun x => ENNReal.ofReal (R₀ ^ p) +
      ∑' j : ℕ, (S j).indicator (fun _ => ENNReal.ofReal ((2 * (R₀ * 2 ^ j)) ^ p)) x :=
    measurable_const.add (Measurable.ennreal_tsum fun j => measurable_const.indicator (hS j))
  calc ∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ
      ≤ ∫⁻ x, (ENNReal.ofReal (R₀ ^ p) +
          ∑' j : ℕ, (S j).indicator (fun _ => ENNReal.ofReal ((2 * (R₀ * 2 ^ j)) ^ p)) x) +
          Gmᶜ.indicator (fun x => ENNReal.ofReal (f x) ^ p) x ∂μ := lintegral_mono hpt
    _ = ∫⁻ x, (ENNReal.ofReal (R₀ ^ p) +
          ∑' j : ℕ, (S j).indicator (fun _ => ENNReal.ofReal ((2 * (R₀ * 2 ^ j)) ^ p)) x) ∂μ +
          ∫⁻ x, Gmᶜ.indicator (fun x => ENNReal.ofReal (f x) ^ p) x ∂μ := lintegral_add_left hm1 _
    _ = ENNReal.ofReal (R₀ ^ p) + ∑' j : ℕ, ENNReal.ofReal ((2 * (R₀ * 2 ^ j)) ^ p) * μ (S j) +
          ∫⁻ x, Gmᶜ.indicator (fun x => ENNReal.ofReal (f x) ^ p) x ∂μ := by
        congr 1
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_tsum fun j => (measurable_const.indicator (hS j)).aemeasurable]
        congr 1
        refine tsum_congr fun j => ?_
        rw [lintegral_indicator_const (hS j)]

/-! ## The shell term -/

/-- **One term of the shell sum** (G (7.14) times `(2R)^p`), with `q = 2p`, `u = x + y`, `v = C √q √R`:
`(2R)^p · 8 ((8u/R²)^q + (8ξv/R²)^q) ≤ 8 (512 x²/R³)^p + 8 (512 y²/R³)^p + 8 (256 C² p ξ²/R²)^p`. -/
theorem shell_term_le {R p x y C ξ : ℝ} (hR : 0 < R) (hp : 0 < p) (hx : 0 ≤ x) (hy : 0 ≤ y) (hC : 0 ≤ C)
    (hξ : 0 ≤ ξ) :
    (2 * R) ^ p * (8 * ((8 * (x + y) / R ^ 2) ^ (2 * p) +
      (8 * ξ * (C * Real.sqrt (2 * p) * Real.sqrt R) / R ^ 2) ^ (2 * p))) ≤
      8 * (512 * x ^ 2 / R ^ 3) ^ p + 8 * (512 * y ^ 2 / R ^ 3) ^ p +
        8 * (256 * C ^ 2 * p * ξ ^ 2 / R ^ 2) ^ p := by
  have hsq : ∀ z : ℝ, 0 ≤ z → z ^ (2 * p) = (z ^ 2) ^ p := fun z hz => by
    rw [Real.rpow_mul hz, Real.rpow_two]
  rw [hsq _ (by positivity), hsq _ (by positivity)]
  have e1 : (2 * R) ^ p * ((8 * (x + y) / R ^ 2) ^ 2) ^ p = (128 * (x + y) ^ 2 / R ^ 3) ^ p := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1; field_simp; ring
  have e2 : (2 * R) ^ p * ((8 * ξ * (C * Real.sqrt (2 * p) * Real.sqrt R) / R ^ 2) ^ 2) ^ p =
      (256 * C ^ 2 * p * ξ ^ 2 / R ^ 2) ^ p := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    have h1 : Real.sqrt (2 * p) ^ 2 = 2 * p := Real.sq_sqrt (by positivity)
    have h2 : Real.sqrt R ^ 2 = R := Real.sq_sqrt hR.le
    field_simp
    rw [h1, h2]; ring
  have h3 : (128 * (x + y) ^ 2 / R ^ 3) ^ p ≤ (512 * x ^ 2 / R ^ 3) ^ p + (512 * y ^ 2 / R ^ 3) ^ p := by
    have hle : 128 * (x + y) ^ 2 / R ^ 3 ≤ 256 * x ^ 2 / R ^ 3 + 256 * y ^ 2 / R ^ 3 := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (x - y)]) (by positivity)
    calc (128 * (x + y) ^ 2 / R ^ 3) ^ p ≤ (256 * x ^ 2 / R ^ 3 + 256 * y ^ 2 / R ^ 3) ^ p :=
          Real.rpow_le_rpow (by positivity) hle hp.le
      _ ≤ 2 ^ p * ((256 * x ^ 2 / R ^ 3) ^ p + (256 * y ^ 2 / R ^ 3) ^ p) :=
          add_rpow_le_two_mul (by positivity) (by positivity) hp.le
      _ = (512 * x ^ 2 / R ^ 3) ^ p + (512 * y ^ 2 / R ^ 3) ^ p := by
          rw [mul_add, ← Real.mul_rpow (by norm_num) (by positivity),
            ← Real.mul_rpow (by norm_num) (by positivity)]
          congr 2 <;> ring
  calc (2 * R) ^ p * (8 * (((8 * (x + y) / R ^ 2) ^ 2) ^ p +
        ((8 * ξ * (C * Real.sqrt (2 * p) * Real.sqrt R) / R ^ 2) ^ 2) ^ p))
      = 8 * ((2 * R) ^ p * ((8 * (x + y) / R ^ 2) ^ 2) ^ p) +
          8 * ((2 * R) ^ p * ((8 * ξ * (C * Real.sqrt (2 * p) * Real.sqrt R) / R ^ 2) ^ 2) ^ p) := by ring
    _ = 8 * (128 * (x + y) ^ 2 / R ^ 3) ^ p + 8 * (256 * C ^ 2 * p * ξ ^ 2 / R ^ 2) ^ p := by rw [e1, e2]
    _ ≤ _ := by nlinarith

/-! ## Arithmetic for the window and the constants -/

/-- `ξ L ≤ 7 ξ^{1/6} ξ^{2/3}` for `0 < ξ ≤ 1` (`L = log(e/ξ)`). -/
theorem mul_logE_le_sixth {ξ : ℝ} (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) :
    ξ * Real.log (Real.exp 1 / ξ) ≤ 7 * ξ ^ ((1 : ℝ) / 6) * ξ ^ ((2 : ℝ) / 3) := by
  set a : ℝ := ξ ^ ((1 : ℝ) / 6) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos hξ _
  have ha1 : a ≤ 1 := Real.rpow_le_one hξ.le hξ1 (by norm_num)
  have hpow : ∀ k : ℕ, a ^ k = ξ ^ ((k : ℝ) / 6) := by
    intro k
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hξ.le]
    congr 1; ring
  have hξa : ξ = a ^ 6 := by rw [hpow]; norm_num
  have hδ : ξ ^ ((2 : ℝ) / 3) = a ^ 4 := by rw [hpow]; norm_num
  have hlog : Real.log ξ⁻¹ ≤ (ξ⁻¹) ^ ((1 : ℝ) / 6) / (1 / 6) :=
    Real.log_le_rpow_div (by positivity) (by norm_num)
  have hinv : a * (ξ⁻¹) ^ ((1 : ℝ) / 6) = 1 := by
    rw [ha, Real.inv_rpow hξ.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hξ _).ne']
  have hLeq : Real.log (Real.exp 1 / ξ) = 1 + Real.log ξ⁻¹ := by
    rw [Real.log_div (Real.exp_pos 1).ne' hξ.ne', Real.log_exp, Real.log_inv]; ring
  have hal : a * Real.log ξ⁻¹ ≤ 6 := by
    calc a * Real.log ξ⁻¹ ≤ a * ((ξ⁻¹) ^ ((1 : ℝ) / 6) / (1 / 6)) := mul_le_mul_of_nonneg_left hlog ha0.le
      _ = 6 := by rw [← mul_div_assoc, hinv]; norm_num
  rw [hLeq, hδ]
  have e : ξ * (1 + Real.log ξ⁻¹) = a ^ 6 + a ^ 5 * (a * Real.log ξ⁻¹) := by rw [hξa]; ring
  rw [e]
  have h5 : a ^ 5 * (a * Real.log ξ⁻¹) ≤ a ^ 5 * 6 := mul_le_mul_of_nonneg_left hal (by positivity)
  have h6 : a ^ 6 ≤ a ^ 5 := pow_le_pow_of_le_one ha0.le ha1 (by norm_num)
  nlinarith

/-- `ξ ≤ t^n` (`t ≥ 0`, `n ≥ 1`) gives `ξ^{1/n} ≤ t`. -/
theorem rpow_inv_le_of_le_pow {ξ t : ℝ} {n : ℕ} (hξ : 0 ≤ ξ) (ht : 0 ≤ t) (hn : n ≠ 0) (h : ξ ≤ t ^ n) :
    ξ ^ ((n : ℝ)⁻¹) ≤ t := by
  calc ξ ^ ((n : ℝ)⁻¹) ≤ (t ^ n) ^ ((n : ℝ)⁻¹) :=
        Real.rpow_le_rpow hξ h (inv_nonneg.2 (Nat.cast_nonneg n))
    _ = t := Real.pow_rpow_inv_natCast ht hn

/-- **The remainder terms are `o(δ²)` and `ℓ = O(δ²)`** (G p. 22, Step 1–2: `ξ√ω + ξ² + ξℓ = o(δ²)`, `ℓ ≤ C δ²`):
`C ℓ + C_q (ξ √ω + ξ²) ≤ ((C + 1) C_B + 1) ξ^{4/3}` once `ℓ ≤ C_B ξ^{4/3}`, Lemma 7.1 holds with `ε = 1/(C_q+1)`,
and `ξ^{1/12}` is small. -/
theorem remainder_arith {C Cq CB Ce ξ ℓ : ℝ} (hC : 0 ≤ C) (hCq : 0 ≤ Cq) (hCe : 0 ≤ Ce) (hξ : 0 < ξ)
    (hξ1 : ξ ≤ 1) (hℓ0 : 0 ≤ ℓ) (hℓB : ℓ ≤ CB * ξ ^ ((4 : ℝ) / 3))
    (hyoung : ξ * Real.sqrt (ℓ * Real.log (Real.exp 1 / ℓ)) ≤
      (Cq + 1)⁻¹ * ℓ + Ce * ξ ^ 2 * Real.log (Real.exp 1 / ξ))
    (hsmall : ((Cq + 1) * (2 + Ce) * 13) * ξ ^ ((1 : ℝ) / 12) ≤ 1) :
    C * ℓ + Cq * (ξ * Real.sqrt (ξ * Real.log (Real.exp 1 / ξ) ^ 2 + ℓ * Real.log (Real.exp 1 / ℓ)) + ξ ^ 2) ≤
      ((C + 1) * CB + 1) * ξ ^ ((4 : ℝ) / 3) := by
  set L := Real.log (Real.exp 1 / ξ) with hL
  have hL1 : 1 ≤ L := one_le_log_exp_div hξ hξ1
  set a : ℝ := ξ ^ ((1 : ℝ) / 12) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos hξ _
  have ha1 : a ≤ 1 := Real.rpow_le_one hξ.le hξ1 (by norm_num)
  have hpow : ∀ k : ℕ, a ^ k = ξ ^ ((k : ℝ) / 12) := by
    intro k
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hξ.le]
    congr 1; ring
  have hξa : ξ = a ^ 12 := by rw [hpow]; norm_num
  have h43 : ξ ^ ((4 : ℝ) / 3) = a ^ 16 := by rw [hpow]; norm_num
  have hsq : Real.sqrt ξ = a ^ 6 := by
    rw [Real.sqrt_eq_rpow, hpow]; norm_num
  have haL : a * L ≤ 13 := rpow_twelfth_mul_logE_le hξ hξ1
  have hCB : 0 ≤ CB * ξ ^ ((4 : ℝ) / 3) := hℓ0.trans hℓB
  -- `ξ √ω ≤ ξ^{3/2} L + ξ √(ℓ log(e/ℓ))`
  have hω : ξ * Real.sqrt (ξ * L ^ 2 + ℓ * Real.log (Real.exp 1 / ℓ)) ≤
      a ^ 18 * L + ξ * Real.sqrt (ℓ * Real.log (Real.exp 1 / ℓ)) := by
    have h1 := sqrt_add_le_of_nonneg (x := ξ * L ^ 2) (y := ℓ * Real.log (Real.exp 1 / ℓ)) (by positivity)
    have h2 : Real.sqrt (ξ * L ^ 2) = a ^ 6 * L := by
      rw [Real.sqrt_mul hξ.le, Real.sqrt_sq (by linarith), hsq]
    rw [h2] at h1
    calc ξ * Real.sqrt (ξ * L ^ 2 + ℓ * Real.log (Real.exp 1 / ℓ))
        ≤ ξ * (a ^ 6 * L + Real.sqrt (ℓ * Real.log (Real.exp 1 / ℓ))) := mul_le_mul_of_nonneg_left h1 hξ.le
      _ = a ^ 18 * L + ξ * Real.sqrt (ℓ * Real.log (Real.exp 1 / ℓ)) := by rw [hξa]; ring
  -- the `o(δ²)` part
  have hk : a ^ 18 * L ≤ 13 * a ^ 17 := by
    have : a ^ 18 * L = a ^ 17 * (a * L) := by ring
    rw [this]; nlinarith [pow_pos ha0 17]
  have h24 : ξ ^ 2 * L ≤ a ^ 18 * L := by
    rw [hξa]
    have : (a ^ 12) ^ 2 ≤ a ^ 18 := by rw [← pow_mul]; exact pow_le_pow_of_le_one ha0.le ha1 (by norm_num)
    exact mul_le_mul_of_nonneg_right this (by linarith)
  have h2' : ξ ^ 2 ≤ a ^ 18 * L := by
    have : ξ ^ 2 ≤ ξ ^ 2 * L := le_mul_of_one_le_right (by positivity) hL1
    linarith
  have hCq1 : Cq * (Cq + 1)⁻¹ ≤ 1 := by
    rw [mul_inv_le_iff₀ (by linarith)]; linarith
  have hmain : Cq * (ξ * Real.sqrt (ξ * L ^ 2 + ℓ * Real.log (Real.exp 1 / ℓ)) + ξ ^ 2) ≤
      ℓ + ((Cq + 1) * (2 + Ce) * 13) * a * a ^ 16 := by
    have e1 : Cq * (ξ * Real.sqrt (ξ * L ^ 2 + ℓ * Real.log (Real.exp 1 / ℓ)) + ξ ^ 2) ≤
        Cq * (a ^ 18 * L + ((Cq + 1)⁻¹ * ℓ + Ce * (ξ ^ 2 * L)) + ξ ^ 2) := by
      refine mul_le_mul_of_nonneg_left ?_ hCq
      have := hyoung
      nlinarith [hω]
    have e2 : Cq * (a ^ 18 * L + ((Cq + 1)⁻¹ * ℓ + Ce * (ξ ^ 2 * L)) + ξ ^ 2) ≤
        Cq * (Cq + 1)⁻¹ * ℓ + Cq * ((2 + Ce) * (a ^ 18 * L)) := by
      have : Ce * (ξ ^ 2 * L) ≤ Ce * (a ^ 18 * L) := mul_le_mul_of_nonneg_left h24 hCe
      nlinarith
    have e3 : Cq * ((2 + Ce) * (a ^ 18 * L)) ≤ ((Cq + 1) * (2 + Ce) * 13) * a * a ^ 16 := by
      have h0 : 0 ≤ a ^ 18 * L := by positivity
      have : Cq * ((2 + Ce) * (a ^ 18 * L)) ≤ (Cq + 1) * ((2 + Ce) * (13 * a ^ 17)) := by
        apply mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hk (by linarith)) (by positivity)
          (by linarith)
      calc Cq * ((2 + Ce) * (a ^ 18 * L)) ≤ (Cq + 1) * ((2 + Ce) * (13 * a ^ 17)) := this
        _ = ((Cq + 1) * (2 + Ce) * 13) * a * a ^ 16 := by ring
    have e4 : Cq * (Cq + 1)⁻¹ * ℓ ≤ ℓ := by nlinarith
    linarith
  have hsm : ((Cq + 1) * (2 + Ce) * 13) * a * a ^ 16 ≤ a ^ 16 := by
    have := mul_le_mul_of_nonneg_right hsmall (pow_pos ha0 16).le
    linarith
  rw [h43] at hℓB hCB ⊢
  have hCℓ : C * ℓ ≤ C * (CB * a ^ 16) := mul_le_mul_of_nonneg_left hℓB hC
  nlinarith

/-- **The final arithmetic of G p. 22** (geometric sums already done): with `R₀ = B s δ`, `s³ = p`, `δ³ = ξ²`,
`x² = 2 C² p ξ² m`, `y = A₁ δ²` and `B = 32768 (C² + 1)`, the inequality
`m^p ≤ R₀^p + 16 (512x²/R₀³)^p + 16 (512y²/R₀³)^p + 16 (256C²pξ²/R₀²)^p + δ^p` gives
`m ≤ 8 (B + 8192 A₁² + 4096 C² + 1) s δ`. -/
theorem final_arith {m p s δ ξ C A₁ x y : ℝ} (hm : 0 ≤ m) (hp : 1 ≤ p) (hs : s ^ 3 = p) (hs1 : 1 ≤ s)
    (hδ : 0 < δ) (hξ : 0 < ξ) (hδξ : δ ^ 3 = ξ ^ 2) (hC : 0 ≤ C) (hA : 0 ≤ A₁) (hy : y = A₁ * δ ^ 2)
    (hx2 : x ^ 2 = 2 * C ^ 2 * p * ξ ^ 2 * m)
    (h : m ^ p ≤ (32768 * (C ^ 2 + 1) * s * δ) ^ p +
      16 * (512 * x ^ 2 / (32768 * (C ^ 2 + 1) * s * δ) ^ 3) ^ p +
      16 * (512 * y ^ 2 / (32768 * (C ^ 2 + 1) * s * δ) ^ 3) ^ p +
      16 * (256 * C ^ 2 * p * ξ ^ 2 / (32768 * (C ^ 2 + 1) * s * δ) ^ 2) ^ p + δ ^ p) :
    m ≤ 8 * ((32768 * (C ^ 2 + 1) + 8192 * A₁ ^ 2 + 4096 * C ^ 2 + 1) * s * δ) := by
  set B : ℝ := 32768 * (C ^ 2 + 1) with hB
  have hB1 : 1 ≤ B := by nlinarith [sq_nonneg C]
  have hB0 : 0 < B := by linarith
  have hs0 : 0 < s := by linarith
  have hp0 : 0 < p := by linarith
  have hR : 0 < B * s * δ := by positivity
  set a : ℝ := 16384 * C ^ 2 / B ^ 3 with ha
  have ha0 : 0 ≤ a := by positivity
  have ha2 : a ≤ 1 / 2 := by
    rw [ha, div_le_iff₀ (by positivity)]
    have : B ≤ B ^ 3 := le_self_pow₀ hB1 (by norm_num)
    nlinarith
  have e1 : 8192 * x ^ 2 / (B * s * δ) ^ 3 = a * m := by
    rw [hx2, ha, ← hs]
    have : (B * s * δ) ^ 3 = B ^ 3 * s ^ 3 * ξ ^ 2 := by rw [← hδξ]; ring
    rw [this]; field_simp; ring
  set X₂ : ℝ := 8192 * y ^ 2 / (B * s * δ) ^ 3 with hX₂
  set X₃ : ℝ := 4096 * C ^ 2 * p * ξ ^ 2 / (B * s * δ) ^ 2 with hX₃
  have hX₂e : X₂ = 8192 * A₁ ^ 2 * δ / (B ^ 3 * s ^ 3) := by
    rw [hX₂, hy]; field_simp
  have hX₃e : X₃ = 4096 * C ^ 2 * s * δ / B ^ 2 := by
    rw [hX₃, ← hs, ← hδξ]; field_simp
  set Y : ℝ := (B + 8192 * A₁ ^ 2 + 4096 * C ^ 2 + 1) * s * δ with hY
  have hsδ : 0 < s * δ := mul_pos hs0 hδ
  have hδsδ : δ ≤ s * δ := le_mul_of_one_le_left hδ.le hs1
  have hYe : Y = B * (s * δ) + 8192 * A₁ ^ 2 * (s * δ) + 4096 * C ^ 2 * (s * δ) + s * δ := by rw [hY]; ring
  have hB' : 0 ≤ B * (s * δ) := by positivity
  have hA' : 0 ≤ 8192 * A₁ ^ 2 * (s * δ) := by positivity
  have hC' : 0 ≤ 4096 * C ^ 2 * (s * δ) := by positivity
  have hY0 : 0 ≤ Y := by positivity
  have hX₂Y : X₂ ≤ Y := by
    rw [hX₂e, div_le_iff₀ (by positivity)]
    have h1 : 1 ≤ B ^ 3 * s ^ 3 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB1) (one_le_pow₀ hs1)
    have h2 : 8192 * A₁ ^ 2 * δ ≤ 8192 * A₁ ^ 2 * (s * δ) :=
      mul_le_mul_of_nonneg_left hδsδ (by positivity)
    calc 8192 * A₁ ^ 2 * δ ≤ Y := by linarith
      _ ≤ Y * (B ^ 3 * s ^ 3) := le_mul_of_one_le_right hY0 h1
  have hX₃Y : X₃ ≤ Y := by
    rw [hX₃e, div_le_iff₀ (by positivity)]
    have h1 : 1 ≤ B ^ 2 := one_le_pow₀ hB1
    have h2 : 4096 * C ^ 2 * s * δ = 4096 * C ^ 2 * (s * δ) := by ring
    calc 4096 * C ^ 2 * s * δ ≤ Y := by linarith
      _ ≤ Y * B ^ 2 := le_mul_of_one_le_right hY0 h1
  have hX₁Y : B * s * δ ≤ Y := by
    have : B * s * δ = B * (s * δ) := by ring
    linarith
  have hX₄Y : δ ≤ Y := by linarith
  have k1 : 16 * (512 * x ^ 2 / (B * s * δ) ^ 3) ^ p ≤ (a * m) ^ p := by
    rw [← e1]
    have := mul_rpow_le_rpow_mul (a := 512 * x ^ 2 / (B * s * δ) ^ 3) (c := 16) (by positivity) (by norm_num) hp
    calc 16 * (512 * x ^ 2 / (B * s * δ) ^ 3) ^ p ≤ (16 * (512 * x ^ 2 / (B * s * δ) ^ 3)) ^ p := this
      _ = (8192 * x ^ 2 / (B * s * δ) ^ 3) ^ p := by congr 1; ring
  have k2 : 16 * (512 * y ^ 2 / (B * s * δ) ^ 3) ^ p ≤ X₂ ^ p := by
    have := mul_rpow_le_rpow_mul (a := 512 * y ^ 2 / (B * s * δ) ^ 3) (c := 16) (by positivity) (by norm_num) hp
    calc 16 * (512 * y ^ 2 / (B * s * δ) ^ 3) ^ p ≤ (16 * (512 * y ^ 2 / (B * s * δ) ^ 3)) ^ p := this
      _ = X₂ ^ p := by rw [hX₂]; congr 1; ring
  have k3 : 16 * (256 * C ^ 2 * p * ξ ^ 2 / (B * s * δ) ^ 2) ^ p ≤ X₃ ^ p := by
    have := mul_rpow_le_rpow_mul (a := 256 * C ^ 2 * p * ξ ^ 2 / (B * s * δ) ^ 2) (c := 16) (by positivity)
      (by norm_num) hp
    calc 16 * (256 * C ^ 2 * p * ξ ^ 2 / (B * s * δ) ^ 2) ^ p
        ≤ (16 * (256 * C ^ 2 * p * ξ ^ 2 / (B * s * δ) ^ 2)) ^ p := this
      _ = X₃ ^ p := by rw [hX₃]; congr 1; ring
  have h' : m ^ p ≤ (B * s * δ) ^ p + (a * m) ^ p + X₂ ^ p + X₃ ^ p + δ ^ p := by linarith
  exact absorb hm ha0 ha2 hp hR.le (by positivity) (by positivity) hδ.le hX₁Y hX₂Y hX₃Y hX₄Y h'

/-- **The contribution of the bad event** (G p. 22: "the contribution of `Gᶜ` is `o_p(δ^p)`"), in the SIMPLER form
`M^p ≤ ξ^p M^{2p} + ξ^{−p}`: `∫_{Gmᶜ} f^p ≤ (C_m + C_g) ξ^p` when `∫ f^{2p} ≤ C_m` and `μ(Gmᶜ) ≤ C_g ξ^{2p}`. -/
theorem off_good_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ} (hfm : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) {Gm : Set α} (hGm : MeasurableSet Gm) {ξ p Cm Cg : ℝ} (hξ0 : 0 < ξ) (hp0 : 0 < p)
    (hCm'0 : 0 ≤ Cm) (hCg : 0 ≤ Cg)
    (h2p : ∫⁻ x, ENNReal.ofReal (f x) ^ (2 * p) ∂μ ≤ ENNReal.ofReal Cm)
    (hPGmc : μ Gmᶜ ≤ ENNReal.ofReal (Cg * ξ ^ (2 * p))) :
    ∫⁻ x, Gmᶜ.indicator (fun x => ENNReal.ofReal (f x) ^ p) x ∂μ ≤ ENNReal.ofReal ((Cm + Cg) * ξ ^ p) := by
  have hξp : 0 < ξ ^ p := Real.rpow_pos_of_pos hξ0 p
  have hpt : ∀ g, Gmᶜ.indicator (fun g => ENNReal.ofReal (f g) ^ p) g ≤
      ENNReal.ofReal (ξ ^ p) * ENNReal.ofReal (f g) ^ (2 * p) +
        Gmᶜ.indicator (fun _ => ENNReal.ofReal ((ξ ^ p)⁻¹)) g := by
    intro g
    by_cases hg : g ∈ Gmᶜ
    · rw [indicator_of_mem hg, indicator_of_mem hg, ENNReal.ofReal_rpow_of_nonneg (hf0 g) hp0.le,
        ENNReal.ofReal_rpow_of_nonneg (hf0 g) (by linarith), ← ENNReal.ofReal_mul hξp.le,
        ← ENNReal.ofReal_add (mul_nonneg hξp.le (Real.rpow_nonneg (hf0 g) _)) (inv_nonneg.2 hξp.le)]
      exact ENNReal.ofReal_le_ofReal (rpow_le_mul_add_inv (hf0 g) hξ0 hp0)
    · rw [indicator_of_notMem hg]; exact bot_le
  have hFm : Measurable fun g => ENNReal.ofReal (f g) ^ (2 * p) :=
    (ENNReal.measurable_ofReal.comp hfm).pow_const _
  have hreal : ξ ^ p * Cm + (ξ ^ p)⁻¹ * (Cg * ξ ^ (2 * p)) = (Cm + Cg) * ξ ^ p := by
    have e : ξ ^ (2 * p) = ξ ^ p * ξ ^ p := by
      rw [two_mul, Real.rpow_add hξ0]
    rw [e]; field_simp
  calc ∫⁻ g, Gmᶜ.indicator (fun g => ENNReal.ofReal (f g) ^ p) g ∂μ
      ≤ ∫⁻ g, ENNReal.ofReal (ξ ^ p) * ENNReal.ofReal (f g) ^ (2 * p) +
          Gmᶜ.indicator (fun _ => ENNReal.ofReal ((ξ ^ p)⁻¹)) g ∂μ := lintegral_mono hpt
    _ = ENNReal.ofReal (ξ ^ p) * ∫⁻ g, ENNReal.ofReal (f g) ^ (2 * p) ∂μ +
          ENNReal.ofReal ((ξ ^ p)⁻¹) * μ Gmᶜ := by
        rw [lintegral_add_left (hFm.const_mul _), lintegral_const_mul _ hFm,
          lintegral_indicator_const hGm.compl]
    _ ≤ ENNReal.ofReal (ξ ^ p) * ENNReal.ofReal Cm +
          ENNReal.ofReal ((ξ ^ p)⁻¹) * ENNReal.ofReal (Cg * ξ ^ (2 * p)) := by
        gcongr
    _ = ENNReal.ofReal ((Cm + Cg) * ξ ^ p) := by
        rw [← ENNReal.ofReal_mul hξp.le, ← ENNReal.ofReal_mul (inv_nonneg.2 hξp.le),
          ← ENNReal.ofReal_add (mul_nonneg hξp.le hCm'0)
            (mul_nonneg (inv_nonneg.2 hξp.le) (mul_nonneg hCg (Real.rpow_nonneg hξ0.le _))), hreal]

/-- `(C_m + C_g) ξ^p ≤ δ^p`, `δ = ξ^{2/3}`, once `ξ^{1/3} ≤ 1/(C_m + C_g + 1)`, `ξ ≤ 1`, `p ≥ 1`. -/
theorem off_good_small {ξ p Cm Cg : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) (hp1 : 1 ≤ p) (hCm : 0 ≤ Cm) (hCg : 0 ≤ Cg)
    (h3 : ξ ^ ((1 : ℝ) / 3) ≤ (Cm + Cg + 1)⁻¹) :
    (Cm + Cg) * ξ ^ p ≤ (ξ ^ ((2 : ℝ) / 3)) ^ p := by
  set δ : ℝ := ξ ^ ((2 : ℝ) / 3) with hδdef
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos hξ0 _
  set r : ℝ := ξ ^ ((1 : ℝ) / 3) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hξ0 _
  have hr1 : r ≤ 1 := Real.rpow_le_one hξ0.le hξ1 (by norm_num)
  have hξr : ξ = δ * r := by
    rw [hδdef, hr, ← Real.rpow_add hξ0]; norm_num
  rw [hξr, Real.mul_rpow hδ0.le hr0.le]
  have hrp : r ^ p ≤ r := by
    calc r ^ p ≤ r ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hp1
      _ = r := Real.rpow_one r
  have hc : (Cm + Cg) * r ≤ 1 := by
    calc (Cm + Cg) * r ≤ (Cm + Cg) * (Cm + Cg + 1)⁻¹ := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ 1 := by rw [mul_inv_le_iff₀ (by positivity)]; linarith
  have hδp : 0 ≤ δ ^ p := Real.rpow_nonneg hδ0.le p
  have : (Cm + Cg) * r ^ p ≤ 1 := le_trans (mul_le_mul_of_nonneg_left hrp (by positivity)) hc
  nlinarith

end P75

/-! ## Proposition 7.5 -/

set_option maxHeartbeats 1000000 in
open P75 in
/-- **G Proposition 7.5, (7.10)** (packet G2-P7g; G p. 21, proof pp. 21–22), for every `d ≥ 2`, from Theorem B's
(1.11) (`P75.ExponentStmt d`, G2-P7f) and the corrected tracked Lemma 6.1 (`P75.Lemma61TrackedStmt d`, G2-P6c): there
is `C`, independent of `p`, such that for every real `p ≥ 4(d+1)` there is a window `(0, ξ₁]` on which
`m_p = ‖M‖_{L^p} ≤ C p^{1/3} ξ^{2/3}` for every strong `D` and every a.s. constant-speed geodesic family `η`. In
particular `limsup_{ξ↓0} m_p / ξ^{2/3} ≤ C p^{1/3}`. -/
theorem prop75_momentGrowth (hd : 2 ≤ d) (hB : P75.ExponentStmt d) (h61 : P75.Lemma61TrackedStmt d) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℝ, 4 * ((d : ℝ) + 1) ≤ p → ∃ ξ₁ : ℝ, 0 < ξ₁ ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₁,
      ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
      ∀ η : DistRd d → C(unitInterval, Rd d),
        (∀ᵐ g ∂(normLGFLaw d), IsConstSpeedGeod (D g) 0 (e₁ d) (η g)) →
        mpNorm p η ≤ C * p ^ ((1 : ℝ) / 3) * ξ ^ ((2 : ℝ) / 3) := by
  have hd1 : 1 ≤ d := by omega
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨CB, ξB, hξB, HB⟩ := hB
  set CB' : ℝ := |CB| with hCB'
  have hCB'0 : 0 ≤ CB' := abs_nonneg _
  obtain ⟨C, hC, H61⟩ := h61 (1 / 12) (by norm_num) (8 * ((d : ℝ) + 1)) (by linarith) (by linarith)
  set A₁ : ℝ := (C + 1) * CB' + 1 with hA₁
  have hA₁0 : 0 ≤ A₁ := by positivity
  set B : ℝ := 32768 * (C ^ 2 + 1) with hBdef
  have hB1 : 1 ≤ B := by nlinarith [sq_nonneg C]
  set K : ℝ := B + 8192 * A₁ ^ 2 + 4096 * C ^ 2 + 1 with hK
  refine ⟨8 * K, by positivity, fun p hp => ?_⟩
  have hp1 : 1 ≤ p := by linarith
  have hp0 : 0 < p := by linarith
  obtain ⟨ξ₃, Cq, hξ₃, H61q⟩ := H61 (2 * p) (by linarith)
  set Cq' : ℝ := max Cq 0 with hCq'
  have hCq'0 : 0 ≤ Cq' := le_max_right _ _
  obtain ⟨Ce, hCe⟩ := young71 ((Cq' + 1)⁻¹) (by positivity)
  set Ce' : ℝ := max Ce 0 with hCe'
  have hCe'0 : 0 ≤ Ce' := le_max_right _ _
  obtain ⟨ξg, Cg, hξg, hCg, Hg⟩ := euclid_good_event hd (2 * p) (by linarith)
  obtain ⟨ξm, Cm, hξm, Hm⟩ := maxDev_moment_uniform hd (2 * p) (by linarith)
  obtain ⟨ξm1, Cm1, hξm1, Hm1⟩ := maxDev_moment_uniform hd p hp1
  obtain ⟨ξl, hξl, Hl⟩ := logInt_all hd
  set Cm' : ℝ := max Cm 0 with hCm'
  have hCm'0 : 0 ≤ Cm' := le_max_right _ _
  have hs2d : 2 ≤ Real.sqrt (2 * d) := (Real.le_sqrt' (by norm_num)).2 (by nlinarith)
  set t₁ : ℝ := (700 * Cg)⁻¹ ^ 6 with ht₁
  set t₂ : ℝ := (Cm' + Cg + 1)⁻¹ ^ 3 with ht₂
  set t₃ : ℝ := ((Cq' + 1) * (2 + Ce') * 13 + 1)⁻¹ ^ 12 with ht₃
  set t₄ : ℝ := (4 * Real.sqrt (2 * d))⁻¹ with ht₄
  have ht₁0 : 0 < t₁ := by positivity
  have ht₂0 : 0 < t₂ := by positivity
  have ht₃0 : 0 < t₃ := by positivity
  have ht₄0 : 0 < t₄ := by positivity
  set ξ₁ : ℝ := min (min (min ξ₃ ξB) (min ξg ξm)) (min (min ξm1 ξl) (min (min t₁ t₂) (min t₃ t₄))) with hξ₁
  refine ⟨ξ₁, by positivity, fun ξ hξ D hD η hη => ?_⟩
  obtain ⟨hξ0, hξle⟩ := hξ
  have hξ₃' : ξ ≤ ξ₃ := hξle.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hξB' : ξ ≤ ξB := hξle.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hξg' : ξ ≤ ξg := hξle.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hξm' : ξ ≤ ξm := hξle.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hξm1' : ξ ≤ ξm1 := hξle.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hξl' : ξ ≤ ξl := hξle.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hξt₁ : ξ ≤ t₁ := hξle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_left _ _).trans (min_le_left _ _))))
  have hξt₂ : ξ ≤ t₂ := hξle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_left _ _).trans (min_le_right _ _))))
  have hξt₃ : ξ ≤ t₃ := hξle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))
  have hξt₄ : ξ ≤ t₄ := hξle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))))
  have ht₄8 : t₄ ≤ 1 / 8 := by
    rw [ht₄, inv_le_comm₀ (by positivity) (by norm_num)]; linarith
  have hξ8 : ξ ≤ 1 / 8 := hξt₄.trans ht₄8
  have hξ1 : ξ ≤ 1 := by linarith
  -- the probability space, the measurable geodesic family
  have hP : IsProbabilityMeasure (normLGFLaw d) := (normLGFLaw_spec_holds d hd).1
  have hid : IsNormalizedLGF id (normLGFLaw d) := (normLGFLaw_spec_holds d hd).2.1
  have hsub : ξ ∈ subcritSet d := (Hl ξ ⟨hξ0, hξl'⟩).1
  obtain ⟨η', hη'm, hηη', hη'geo⟩ := exists_measurable_ae_eq_geod hd hsub hD hη
  -- scales
  set δ : ℝ := ξ ^ ((2 : ℝ) / 3) with hδdef
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos hξ0 _
  have hδ1 : δ ≤ 1 := Real.rpow_le_one hξ0.le hξ1 (by norm_num)
  have hδ2 : δ ^ 2 = ξ ^ ((4 : ℝ) / 3) := by
    rw [hδdef, ← Real.rpow_natCast, ← Real.rpow_mul hξ0.le]; norm_num
  have hδ3 : δ ^ 3 = ξ ^ 2 := by
    rw [hδdef, ← Real.rpow_natCast, ← Real.rpow_mul hξ0.le]; norm_num
  set s : ℝ := p ^ ((1 : ℝ) / 3) with hsdef
  have hs3 : s ^ 3 = p := by
    rw [hsdef, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]; norm_num
  have hs1 : 1 ≤ s := Real.one_le_rpow hp1 (by norm_num)
  -- `ℓ`
  set ℓ : ℝ := |1 - ξ * distExp d ξ| with hℓdef
  have hℓ0 : 0 ≤ ℓ := abs_nonneg _
  have hℓs : ℓ ≤ Real.sqrt (2 * d) * ξ := by
    rw [hℓdef, abs_sub_comm]; exact F.abs_xi_mul_distExp_sub_one_le hd hξ0
  have hℓ12 : ℓ ≤ 1 / 2 := by
    have : Real.sqrt (2 * d) * ξ ≤ Real.sqrt (2 * d) * t₄ := mul_le_mul_of_nonneg_left hξt₄ (by positivity)
    have e : Real.sqrt (2 * d) * t₄ = 1 / 4 := by rw [ht₄]; field_simp
    linarith
  have hℓB : ℓ ≤ CB' * ξ ^ ((4 : ℝ) / 3) := by
    obtain ⟨hlo, hhi⟩ := HB ξ ⟨hξ0, hξB'⟩ D hD
    have h24 : ξ ^ 2 ≤ ξ ^ ((4 : ℝ) / 3) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hξ0 hξ1 (by norm_num)
    have hp43 : 0 ≤ ξ ^ ((4 : ℝ) / 3) := Real.rpow_nonneg hξ0.le _
    rw [hℓdef]
    rcases le_total 0 (1 - ξ * distExp d ξ) with h | h
    · rw [abs_of_nonneg h]
      exact hhi.trans (mul_le_mul_of_nonneg_right (le_abs_self CB) hp43)
    · rw [abs_of_nonpos h]
      have : CB * ξ ^ 2 ≤ CB' * ξ ^ ((4 : ℝ) / 3) := by
        have h1 : CB ≤ CB' := le_abs_self CB
        calc CB * ξ ^ 2 ≤ CB' * ξ ^ 2 := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ ≤ CB' * ξ ^ ((4 : ℝ) / 3) := mul_le_mul_of_nonneg_left h24 hCB'0
      linarith
  -- `m_p`
  set m : ℝ := mpNorm p η with hmdef
  have hm0 : 0 ≤ m := Real.rpow_nonneg ENNReal.toReal_nonneg _
  set I : ℝ≥0∞ := ∫⁻ g, ENNReal.ofReal (STG.maxDev d (η g)) ^ p ∂normLGFLaw d with hIdef
  have hItop : I ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (Hm1 ξ ⟨hξ0, hξm1'⟩ D hD (normLGFLaw d) id hid η hη)
  have hmp : m ^ p = I.toReal := by
    rw [hmdef, mpNorm, ← hIdef, ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hp0.ne',
      Real.rpow_one]
  set f : DistRd d → ℝ := fun g => STG.maxDev d (η' g) with hfdef
  have hfm : Measurable f := continuous_maxDev.measurable.comp hη'm
  have hf0 : ∀ g, 0 ≤ f g := fun g => GoodEvent.maxDev_nonneg _
  have hII : I = ∫⁻ g, ENNReal.ofReal (f g) ^ p ∂normLGFLaw d := by
    refine lintegral_congr_ae ?_
    filter_upwards [hηη'] with g hg; rw [hg]
  -- the `U`-bound: `‖U‖_q ≤ x + y`
  set x : ℝ := C * Real.sqrt (2 * p) * ξ * Real.sqrt m with hxdef
  set y : ℝ := A₁ * δ ^ 2 with hydef
  have hx0 : 0 ≤ x := by positivity
  have hy0 : 0 ≤ y := by positivity
  have hx2 : x ^ 2 = 2 * C ^ 2 * p * ξ ^ 2 * m := by
    rw [hxdef, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hm0]; ring
  have hubound : C * Real.sqrt (2 * p) * ξ * Real.sqrt (mpNorm (2 * p / 2) η) + C * ℓ +
      Cq * (ξ * Real.sqrt (omegaG d ξ) + ξ ^ 2) ≤ x + y := by
    have e2 : 2 * p / 2 = p := by ring
    rw [e2, ← hmdef]
    have hyoung := hCe ξ hξ0 (by linarith) ℓ hℓ0 hℓ12
    have hyoung' : ξ * Real.sqrt (ℓ * Real.log (Real.exp 1 / ℓ)) ≤
        (Cq' + 1)⁻¹ * ℓ + Ce' * ξ ^ 2 * Real.log (Real.exp 1 / ξ) := by
      have hL : 0 ≤ ξ ^ 2 * Real.log (Real.exp 1 / ξ) :=
        mul_nonneg (by positivity) (by linarith [one_le_log_exp_div hξ0 hξ1])
      have : Ce * ξ ^ 2 * Real.log (Real.exp 1 / ξ) ≤ Ce' * ξ ^ 2 * Real.log (Real.exp 1 / ξ) := by
        rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hL
      linarith
    have hsmall : ((Cq' + 1) * (2 + Ce') * 13) * ξ ^ ((1 : ℝ) / 12) ≤ 1 := by
      have h := rpow_inv_le_of_le_pow (n := 12) hξ0.le (by positivity) (by norm_num) hξt₃
      have e : ((12 : ℕ) : ℝ)⁻¹ = (1 : ℝ) / 12 := by norm_num
      rw [e] at h
      set c : ℝ := (Cq' + 1) * (2 + Ce') * 13 with hc
      have hc0 : 0 ≤ c := by positivity
      calc c * ξ ^ ((1 : ℝ) / 12) ≤ c * (c + 1)⁻¹ := mul_le_mul_of_nonneg_left h hc0
        _ ≤ 1 := by rw [mul_inv_le_iff₀ (by linarith)]; linarith
    have hra := remainder_arith hC hCq'0 hCe'0 hξ0 hξ1 hℓ0 hℓB hyoung' hsmall
    have hω0 : 0 ≤ ξ * Real.sqrt (omegaG d ξ) + ξ ^ 2 := by positivity
    have hCqle : Cq * (ξ * Real.sqrt (omegaG d ξ) + ξ ^ 2) ≤ Cq' * (ξ * Real.sqrt (omegaG d ξ) + ξ ^ 2) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hω0
    have : omegaG d ξ = ξ * Real.log (Real.exp 1 / ξ) ^ 2 + ℓ * Real.log (Real.exp 1 / ℓ) := rfl
    rw [← this] at hra
    rw [hydef, hδ2, hxdef]
    linarith
  -- the good event
  set L : ℝ := Real.log (Real.exp 1 / ξ) with hLdef
  set b : ℝ := Cg * ξ * L with hbdef
  have hL1 : 1 ≤ L := one_le_log_exp_div hξ0 hξ1
  have hb0 : 0 ≤ b := by positivity
  have hb100 : b ≤ δ / 100 := by
    have h1 := mul_logE_le_sixth hξ0 hξ1
    have h6 := rpow_inv_le_of_le_pow (n := 6) hξ0.le (by positivity) (by norm_num) hξt₁
    have e : ((6 : ℕ) : ℝ)⁻¹ = (1 : ℝ) / 6 := by norm_num
    rw [e] at h6
    calc b = Cg * (ξ * L) := by rw [hbdef]; ring
      _ ≤ Cg * (7 * ξ ^ ((1 : ℝ) / 6) * δ) := mul_le_mul_of_nonneg_left h1 hCg.le
      _ ≤ Cg * (7 * (700 * Cg)⁻¹ * δ) := by gcongr
      _ = δ / 100 := by field_simp; ring
  have hb1 : b ≤ 1 / 100 := by linarith
  have h9b : 9 * b ≤ δ := by linarith
  set G : Set (DistRd d) := {g | supDistLU d 3 (rho D g).1 (euclidDistC d) ≤ ENNReal.ofReal b} with hGdef
  set Gm : Set (DistRd d) := (toMeasurable (normLGFLaw d) Gᶜ)ᶜ with hGmdef
  have hGm : MeasurableSet Gm := (measurableSet_toMeasurable _ _).compl
  have hGmG : Gm ⊆ G := by
    intro g hg
    by_contra hn
    exact hg (subset_toMeasurable _ _ hn)
  have hPGmc : normLGFLaw d Gmᶜ ≤ ENNReal.ofReal (Cg * ξ ^ (2 * p)) := by
    rw [hGmdef, compl_compl, measure_toMeasurable]
    have e : Gᶜ = {g | ENNReal.ofReal (Cg * ξ * Real.log (Real.exp 1 / ξ)) <
        supDistLU d 3 (rho D g).1 (euclidDistC d)} := by
      ext g; simp [hGdef, hbdef, hLdef]
    rw [e]; exact Hg ξ ⟨hξ0, hξg'⟩ D hD
  have hgeo : ∀ᵐ g ∂(normLGFLaw d), g ∈ Gm → ApproxGeodRd d (rho D g).1 (η' g) b := by
    filter_upwards [hη'geo] with g hg hgm
    exact GoodEvent.approxGeodRd_of_supDistLU ((isConstSpeedGeod_rho_iff D g 0 (e₁ d) _).2 hg) hb0 hb1
      (hGmG hgm)
  -- shells
  set R₀ : ℝ := B * s * δ with hR₀
  have hR₀0 : 0 < R₀ := by positivity
  have hδR₀ : δ ≤ R₀ := by
    have : 1 ≤ B * s := one_le_mul_of_one_le_of_one_le hB1 hs1
    calc δ = 1 * δ := (one_mul δ).symm
      _ ≤ B * s * δ := mul_le_mul_of_nonneg_right this hδ0.le
  have hRj : ∀ j : ℕ, 0 < R₀ * 2 ^ j := fun j => by positivity
  have h9bj : ∀ j : ℕ, 9 * b ≤ R₀ * 2 ^ j := fun j => by
    have : R₀ ≤ R₀ * 2 ^ j := le_mul_of_one_le_right hR₀0.le (one_le_pow₀ (by norm_num))
    linarith
  have hshell : ∀ j : ℕ, normLGFLaw d ({g | R₀ * 2 ^ j < f g ∧ f g ≤ 2 * (R₀ * 2 ^ j)} ∩ Gm) ≤
      ENNReal.ofReal (8 * ((8 * (x + y) / (R₀ * 2 ^ j) ^ 2) ^ (2 * p) +
        (8 * ξ * (C * Real.sqrt (2 * p) * Real.sqrt (R₀ * 2 ^ j)) / (R₀ * 2 ^ j) ^ 2) ^ (2 * p))) := by
    intro j
    refine shell_prob_le hd1 hgeo (hRj j) (h9bj j) hξ0.le (by linarith) (by positivity) (by positivity) ?_
    intro k bb hRτ
    obtain ⟨lo, hlo⟩ := Jb_subset k bb
    obtain ⟨U, V, hU, hV, hineq, hUq, hVq⟩ := H61q ξ ⟨hξ0, hξ₃'⟩ D hD η hη (Jb k bb) (Chain.tauK k) lo
      (R₀ * 2 ^ j) (Chain.tauK_pos k) (Chain.tauK_le_one k) hlo (fun t ht => Jb_bounds ht) (hRj j) hRτ
    refine ⟨U, V, hU, hV, hineq, hUq.trans (ENNReal.ofReal_le_ofReal ?_), hVq⟩
    have : Cq * (ξ * Real.sqrt (omegaG d ξ) + ξ ^ 2) = Cq * (ξ * Real.sqrt (omegaG d ξ) + ξ ^ 2) := rfl
    linarith [hubound]
  -- the off-good-event term
  have hoff : ∫⁻ g, Gmᶜ.indicator (fun g => ENNReal.ofReal (f g) ^ p) g ∂normLGFLaw d ≤
      ENNReal.ofReal (δ ^ p) := by
    have h2p := (Hm ξ ⟨hξ0, hξm'⟩ D hD (normLGFLaw d) id hid η' hη'geo).trans
      (ENNReal.ofReal_le_ofReal (le_max_left Cm 0))
    refine (off_good_le hfm hf0 hGm hξ0 hp0 hCm'0 hCg.le h2p hPGmc).trans (ENNReal.ofReal_le_ofReal ?_)
    have h3 := rpow_inv_le_of_le_pow (n := 3) hξ0.le (by positivity) (by norm_num) hξt₂
    have e : ((3 : ℕ) : ℝ)⁻¹ = (1 : ℝ) / 3 := by norm_num
    rw [e] at h3
    exact off_good_small hξ0 hξ1 hp1 hCm'0 hCg.le h3
  -- the shell sum
  set T : ℕ → ℝ := fun j => 8 * (512 * x ^ 2 / (R₀ * 2 ^ j) ^ 3) ^ p + 8 * (512 * y ^ 2 / (R₀ * 2 ^ j) ^ 3) ^ p +
    8 * (256 * C ^ 2 * p * ξ ^ 2 / (R₀ * 2 ^ j) ^ 2) ^ p with hTdef
  obtain ⟨hs1x, hs1x'⟩ := tsum_geom_rpow_le (c := 512 * x ^ 2) (by positivity) hR₀0 (k := 3) (by norm_num) hp1
  obtain ⟨hs1y, hs1y'⟩ := tsum_geom_rpow_le (c := 512 * y ^ 2) (by positivity) hR₀0 (k := 3) (by norm_num) hp1
  obtain ⟨hs1z, hs1z'⟩ := tsum_geom_rpow_le (c := 256 * C ^ 2 * p * ξ ^ 2) (by positivity) hR₀0 (k := 2)
    (by norm_num) hp1
  have hTs : Summable T := ((hs1x.mul_left 8).add (hs1y.mul_left 8)).add (hs1z.mul_left 8)
  have hT0 : ∀ j, 0 ≤ T j := fun j => by positivity
  have hTsum : ∑' j, T j ≤ 16 * (512 * x ^ 2 / R₀ ^ 3) ^ p + 16 * (512 * y ^ 2 / R₀ ^ 3) ^ p +
      16 * (256 * C ^ 2 * p * ξ ^ 2 / R₀ ^ 2) ^ p := by
    rw [hTdef, Summable.tsum_add ((hs1x.mul_left 8).add (hs1y.mul_left 8)) (hs1z.mul_left 8),
      Summable.tsum_add (hs1x.mul_left 8) (hs1y.mul_left 8), tsum_mul_left, tsum_mul_left, tsum_mul_left]
    linarith
  have hsh : ∑' j : ℕ, ENNReal.ofReal ((2 * (R₀ * 2 ^ j)) ^ p) *
      normLGFLaw d ({g | R₀ * 2 ^ j < f g ∧ f g ≤ 2 * (R₀ * 2 ^ j)} ∩ Gm) ≤ ENNReal.ofReal (∑' j, T j) := by
    rw [ENNReal.ofReal_tsum_of_nonneg hT0 hTs]
    refine ENNReal.tsum_le_tsum fun j => ?_
    calc ENNReal.ofReal ((2 * (R₀ * 2 ^ j)) ^ p) *
          normLGFLaw d ({g | R₀ * 2 ^ j < f g ∧ f g ≤ 2 * (R₀ * 2 ^ j)} ∩ Gm)
        ≤ ENNReal.ofReal ((2 * (R₀ * 2 ^ j)) ^ p) *
          ENNReal.ofReal (8 * ((8 * (x + y) / (R₀ * 2 ^ j) ^ 2) ^ (2 * p) +
            (8 * ξ * (C * Real.sqrt (2 * p) * Real.sqrt (R₀ * 2 ^ j)) / (R₀ * 2 ^ j) ^ 2) ^ (2 * p))) := by
          gcongr; exact hshell j
      _ = ENNReal.ofReal ((2 * (R₀ * 2 ^ j)) ^ p *
          (8 * ((8 * (x + y) / (R₀ * 2 ^ j) ^ 2) ^ (2 * p) +
            (8 * ξ * (C * Real.sqrt (2 * p) * Real.sqrt (R₀ * 2 ^ j)) / (R₀ * 2 ^ j) ^ 2) ^ (2 * p)))) :=
          (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ ENNReal.ofReal (T j) :=
          ENNReal.ofReal_le_ofReal (shell_term_le (hRj j) hp0 hx0 hy0 hC hξ0.le)
  -- assemble
  have hlc := lintegral_rpow_le_shells (μ := normLGFLaw d) hfm hGm hR₀0 hp0
  rw [← hII] at hlc
  have htot : I ≤ ENNReal.ofReal (R₀ ^ p + ∑' j, T j + δ ^ p) := by
    refine hlc.trans ?_
    rw [ENNReal.ofReal_add (add_nonneg (Real.rpow_nonneg hR₀0.le p) (tsum_nonneg hT0))
      (Real.rpow_nonneg hδ0.le p), ENNReal.ofReal_add (Real.rpow_nonneg hR₀0.le p) (tsum_nonneg hT0)]
    exact add_le_add (add_le_add le_rfl hsh) hoff
  have hreal : m ^ p ≤ R₀ ^ p + 16 * (512 * x ^ 2 / R₀ ^ 3) ^ p + 16 * (512 * y ^ 2 / R₀ ^ 3) ^ p +
      16 * (256 * C ^ 2 * p * ξ ^ 2 / R₀ ^ 2) ^ p + δ ^ p := by
    rw [hmp]
    have := ENNReal.toReal_le_of_le_ofReal (by positivity) htot
    linarith
  have hfin := final_arith hm0 hp1 hs3 hs1 hδ0 hξ0 hδ3 hC hA₁0 hydef hx2 hreal
  calc m ≤ 8 * ((32768 * (C ^ 2 + 1) + 8192 * A₁ ^ 2 + 4096 * C ^ 2 + 1) * s * δ) := hfin
    _ = 8 * K * p ^ ((1 : ℝ) / 3) * ξ ^ ((2 : ℝ) / 3) := by rw [hK, hBdef]; ring


open P75 in
/-- **G Proposition 7.5, (7.10), on every probability space carrying the pinned field** (the form the frozen tail
anchors use): with the same `C` as `prop75_momentGrowth`, for every `p ≥ 4(d+1)` there is a window on which
`E M^p ≤ (C p^{1/3} ξ^{2/3})^p` for every strong `D`, every `(Ω, P, h)` with `IsNormalizedLGF h P` and every a.s.
constant-speed geodesic `η : Ω → C([0,1], ℝ^d)` (law transfer: a.s. uniqueness of the geodesic, PG-L41, the Borel
selector `exists_measurable_geodSelector`, and `P.map h = normLGFLaw d`). -/
theorem prop75_momentGrowth_prob (hd : 2 ≤ d) (hB : P75.ExponentStmt d) (h61 : P75.Lemma61TrackedStmt d) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℝ, 4 * ((d : ℝ) + 1) ≤ p → ∃ ξ₁ : ℝ, 0 < ξ₁ ∧ ∀ ξ ∈ Ioc (0 : ℝ) ξ₁,
      ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → DistRd d),
        IsNormalizedLGF h P → ∀ η : Ω → C(unitInterval, Rd d),
        (∀ᵐ ω ∂P, IsConstSpeedGeod (D (h ω)) 0 (e₁ d) (η ω)) →
        ∫⁻ ω, ENNReal.ofReal (STG.maxDev d (η ω)) ^ p ∂P ≤
          ENNReal.ofReal ((C * p ^ ((1 : ℝ) / 3) * ξ ^ ((2 : ℝ) / 3)) ^ p) := by
  obtain ⟨C, hC, H⟩ := prop75_momentGrowth hd hB h61
  obtain ⟨sel, hselm, hsel⟩ := exists_measurable_geodSelector (d := d) 0 (e₁ d)
  refine ⟨C, hC, fun p hp => ?_⟩
  have hp1 : 1 ≤ p := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  have hp0 : 0 < p := by linarith
  obtain ⟨ξ₁, hξ₁, H1⟩ := H p hp
  obtain ⟨ξm, Cm, hξm, Hm⟩ := maxDev_moment_uniform hd p hp1
  obtain ⟨ξl, hξl, Hl⟩ := logInt_all hd
  have hid : IsNormalizedLGF id (normLGFLaw d) := (normLGFLaw_spec_holds d hd).2.1
  have hPn : IsProbabilityMeasure (normLGFLaw d) := (normLGFLaw_spec_holds d hd).1
  refine ⟨min ξ₁ (min ξm ξl), lt_min hξ₁ (lt_min hξm hξl), fun ξ hξ D hD Ω _ P _ h hh η hη => ?_⟩
  obtain ⟨hξ0, hξle⟩ := hξ
  have hξ1' : ξ ≤ ξ₁ := hξle.trans (min_le_left _ _)
  have hξm' : ξ ≤ ξm := hξle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hξl' : ξ ≤ ξl := hξle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsub : ξ ∈ subcritSet d := (Hl ξ ⟨hξ0, hξl'⟩).1
  set η' : DistRd d → C(unitInterval, Rd d) := fun g => sel (D g).1 with hη'def
  have hη'm : Measurable η' := hselm.comp (measurable_subtype_coe.comp hD.measurable)
  have hη' : ∀ᵐ g ∂(normLGFLaw d), IsConstSpeedGeod (D g) 0 (e₁ d) (η' g) := by
    filter_upwards [ae_existsUnique_constSpeedGeod hd hsub hD (normLGFLaw d) hid] with g hg
    exact (hsel (D g) hg.exists).1
  have hηη' : ∀ᵐ ω ∂P, η ω = η' (h ω) := by
    filter_upwards [ae_existsUnique_constSpeedGeod hd hsub hD P hh, hη] with ω hω hω'
    exact hω.unique hω' (hsel (D (h ω)) hω.exists).1
  have hFm : Measurable fun g => ENNReal.ofReal (STG.maxDev d (η' g)) ^ p :=
    (ENNReal.measurable_ofReal.comp (continuous_maxDev.measurable.comp hη'm)).pow_const _
  have hI : ∫⁻ ω, ENNReal.ofReal (STG.maxDev d (η ω)) ^ p ∂P =
      ∫⁻ g, ENNReal.ofReal (STG.maxDev d (η' g)) ^ p ∂(normLGFLaw d) := by
    calc ∫⁻ ω, ENNReal.ofReal (STG.maxDev d (η ω)) ^ p ∂P
        = ∫⁻ ω, ENNReal.ofReal (STG.maxDev d (η' (h ω))) ^ p ∂P := by
          refine lintegral_congr_ae ?_
          filter_upwards [hηη'] with ω hω; rw [hω]
      _ = ∫⁻ g, ENNReal.ofReal (STG.maxDev d (η' g)) ^ p ∂(P.map h) :=
          (lintegral_map hFm hh.1.measurable).symm
      _ = ∫⁻ g, ENNReal.ofReal (STG.maxDev d (η' g)) ^ p ∂(normLGFLaw d) := by
          rw [l9b_map_eq_normLGFLaw hd hh]
  rw [hI]
  have hItop : ∫⁻ g, ENNReal.ofReal (STG.maxDev d (η' g)) ^ p ∂(normLGFLaw d) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (Hm ξ ⟨hξ0, hξm'⟩ D hD (normLGFLaw d) id hid η' hη')
  have hb := H1 ξ ⟨hξ0, hξ1'⟩ D hD η' hη'
  have hmp : mpNorm p η' ^ p = (∫⁻ g, ENNReal.ofReal (STG.maxDev d (η' g)) ^ p ∂(normLGFLaw d)).toReal := by
    rw [mpNorm, ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hp0.ne', Real.rpow_one]
  rw [← ENNReal.ofReal_toReal hItop, ← hmp]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (Real.rpow_nonneg ENNReal.toReal_nonneg _) hb hp0.le)

end SmallParameterAllDim.G
