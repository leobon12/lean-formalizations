import SmallParameterAllDim.F.SegPairing
import SmallParameterAllDim.F.Law

/-!
# G Lemma 5.2: a triangle of line integrals (packet PG-L52 of PLAN-G)

G (5.2), p. 15: for `a, b, c` in a fixed ball, `s = |a - c| > 0` and `H = dist(b, [a, c])`,
`‖L_ab + L_bc - L_ac‖_{L²} ≤ C √(s H) + C H √(log (e + 1/s))`, where `L_xy = segLenPairing h x y = |x - y| H_xy`
is the length-weighted segment pairing of F (frozen `SmallParameterAllDim.segLenPairing`).

Main results (namespace `SmallParameterAllDim.G`):
* `lemma52_triangle` — exactly the planned statement (PLAN-G §3, Layer D), under `normLGFLaw d`;
* `lemma52_triangle_nonneg` — the same with `0 ≤ C`;
* `lemma52_triangle_of` — the same on every probability space carrying a pinned LGF (`IsNormalizedLGF h P`).
Reusable intermediate results (namespace `SmallParameterAllDim.G.Triangle`):
* `ae_segPairing_split` — a.s., simultaneously for all `a ≠ c`, `τ ∈ (0, 1)`:
  `H(a, c) = τ H(a, a + τ(c - a)) + (1 - τ) H(a + τ(c - a), c)`;
* `segPairing_sub_spec` — `‖H_xy - H_x'y'‖₂ ≤ √M` from a uniform bound `M` on the log covariances of the
  mollified segment laws (Fatou in `L²`), and a.e. strong measurability of the difference;
* `eLpNorm_segPairing_sub_le_transport` — G Lemma 5.1 for two segments:
  `‖H_xy - H_x'y'‖₂² ≤ C (|x - x'| + |(y - x) - (y' - x')|) / min(|y - x|, |y' - x'|)`;
* `exists_eLpNorm_segPairing_le` — `‖H_xy‖₂ ≤ A √(log (e + 1/|x - y|))` on a ball (G's "direct integration on S");
* `logCov_le_of_growth`, `lintegral_log_inv_le_of_growth` — the logarithmic self-energy bound
  `∫ log⁺(1/|z - w|) dμ(w) ≤ B (log (1/r) + 1)` for a growth bound at scale `r ≤ 1` (layer cake).

Route (no PG-SPX hypothesis is needed): the pairings are a.s. limits of the mollified pairings
`⟨h, segMol 2^{-n} x y⟩` (`F.segPairing_spec`); second moments of differences of these are `logCov`s of the mollified
segment laws (`F.SegPair.sq_mol`); uniform bounds on those pass to the limit by Fatou
(`MeasureTheory.Lp.eLpNorm_le_of_ae_tendsto`). The pin enters once, through `‖H(0, e₁)‖₂² = d² · (1.11)`
(`FLaw.hasGaussianLaw_segPairing`). Near case `H ≤ s`: with `s_P = |a - b| + |b - c|`, `τ = |a - b|/s_P` and the
chord point `p = a + τ(c - a)` (G's normalized-arclength coupling, `|b - p| ≤ 4H`),
`L_ab + L_bc - L_ac = |a - b|(H_ab - H_ap) + |b - c|(H_bc - H_pc) + (s_P - s) H_ac` a.s. (segment splitting); the first two
terms are transport terms at scales `≥ |a - b|/3`, `≥ |b - c|/3`. Far case `H > s`: each of the three terms is bounded by
`2H √(log (e + 1/s))` separately. G's sub-case `s/4 < H ≤ s` needs no separate argument (the transport bound holds for
every displacement).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal

namespace SmallParameterAllDim.G.Triangle

open HigherDimLQGMetric
open HigherDimLFPP (Rd e₁)
open HigherDimLFPP.Upper (segMeasure)

variable {d : ℕ}

theorem ofReal_max_zero (x : ℝ) : ENNReal.ofReal (max 0 x) = ENNReal.ofReal x := by
  rcases le_total 0 x with h | h
  · rw [max_eq_right h]
  · rw [max_eq_left h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]

/-- **Layer cake with a growth bound at scale `r ≤ 1`**: `∫ log⁺ (1/|z - w|) dμ(w) ≤ B (log (1/r) + 1)`. -/
theorem lintegral_log_inv_le_of_growth {μ : Measure (Rd d)} [IsFiniteMeasure μ] {B r : ℝ}
    (hB : 0 ≤ B) (hr : 0 < r) (hr1 : r ≤ 1) (hμ : HigherDimLFPP.GrowthBound μ B r) (z : Rd d) :
    ∫⁻ w, ENNReal.ofReal (-Real.log ‖z - w‖) ∂μ ≤ ENNReal.ofReal (B * (Real.log r⁻¹ + 1)) := by
  have hm : Measurable fun w : Rd d => max 0 (-Real.log ‖z - w‖) :=
    measurable_const.max (measurable_const.sub measurable_id).norm.log.neg
  simp_rw [← ofReal_max_zero (-Real.log ‖z - _‖)]
  rw [lintegral_eq_lintegral_meas_lt (f := fun w => max 0 (-Real.log ‖z - w‖)) μ
    (Eventually.of_forall fun w => le_max_left _ _) hm.aemeasurable]
  have hsub : ∀ t > (0 : ℝ), {w : Rd d | t < max 0 (-Real.log ‖z - w‖)} ⊆
      closedBall z (Real.exp (-t)) := by
    intro t ht w hw
    simp only [mem_ofPred_eq] at hw
    have hw' : t < -Real.log ‖z - w‖ := by
      rcases le_total 0 (-Real.log ‖z - w‖) with h | h
      · rwa [max_eq_right h] at hw
      · rw [max_eq_left h] at hw
        exact absurd hw (not_lt.2 ht.le)
    have hpos : 0 < ‖z - w‖ := by
      by_contra hc
      have h0 : ‖z - w‖ = 0 := le_antisymm (not_lt.1 hc) (norm_nonneg _)
      rw [h0, Real.log_zero, neg_zero] at hw'
      exact absurd hw' (not_lt.2 ht.le)
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
    have : Real.log ‖z - w‖ < -t := by linarith
    exact ((Real.log_lt_iff_lt_exp hpos).1 this).le
  set T := Real.log r⁻¹ with hT
  have hT0 : 0 ≤ T := Real.log_nonneg (one_le_inv_iff₀.2 ⟨hr, hr1⟩)
  have hexpT : Real.exp (-T) = r := by
    rw [hT, Real.exp_neg, Real.exp_log (inv_pos.2 hr), inv_inv]
  calc ∫⁻ t in Ioi 0, μ {w | t < max 0 (-Real.log ‖z - w‖)}
      ≤ ∫⁻ t in Ioi 0, ENNReal.ofReal (B * min 1 (Real.exp (-t) / r)) := by
        refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
        calc μ {w | t < max 0 (-Real.log ‖z - w‖)} ≤ μ (closedBall z (Real.exp (-t))) :=
              measure_mono (hsub t ht)
          _ = ENNReal.ofReal (μ.real (closedBall z (Real.exp (-t)))) :=
              (ofReal_measureReal (measure_ne_top _ _)).symm
          _ ≤ ENNReal.ofReal (B * min 1 (Real.exp (-t) / r)) :=
              ENNReal.ofReal_le_ofReal (hμ z _ (Real.exp_pos _))
    _ = ∫⁻ t in Ioc 0 T ∪ Ioi T, ENNReal.ofReal (B * min 1 (Real.exp (-t) / r)) := by
        rw [Ioc_union_Ioi_eq_Ioi hT0]
    _ ≤ (∫⁻ t in Ioc 0 T, ENNReal.ofReal (B * min 1 (Real.exp (-t) / r))) +
          ∫⁻ t in Ioi T, ENNReal.ofReal (B * min 1 (Real.exp (-t) / r)) := lintegral_union_le _ _ _
    _ ≤ (∫⁻ _t in Ioc 0 T, ENNReal.ofReal B) +
          ∫⁻ t in Ioi T, ENNReal.ofReal (B / r * Real.exp (-t)) := by
        refine add_le_add (lintegral_mono fun t => ENNReal.ofReal_le_ofReal
          (mul_le_of_le_one_right hB (min_le_left _ _))) (lintegral_mono fun t => ?_)
        refine ENNReal.ofReal_le_ofReal ?_
        calc B * min 1 (Real.exp (-t) / r) ≤ B * (Real.exp (-t) / r) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) hB
          _ = B / r * Real.exp (-t) := by ring
    _ = ENNReal.ofReal B * ENNReal.ofReal T + ENNReal.ofReal B := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
        congr 1
        rw [← ofReal_integral_eq_lintegral_ofReal ((integrableOn_exp_neg_Ioi T).const_mul _)
          ((ae_restrict_iff' measurableSet_Ioi).2
            (Eventually.of_forall fun t _ => mul_nonneg (div_nonneg hB hr.le) (Real.exp_pos _).le)),
          integral_const_mul, integral_exp_neg_Ioi, hexpT, div_mul_cancel₀ _ hr.ne']
    _ = ENNReal.ofReal (B * (Real.log r⁻¹ + 1)) := by
        rw [← ENNReal.ofReal_mul hB, ← ENNReal.ofReal_add (mul_nonneg hB hT0) hB, mul_add, mul_one]

/-- `∫ f ≤ (∫⁻ f⁺)` for every real function (both sides are `0`-safe). -/
theorem integral_le_toReal_lintegral {α : Type*} [MeasurableSpace α] {ρ : Measure α} (f : α → ℝ) :
    ∫ x, f x ∂ρ ≤ (∫⁻ x, ENNReal.ofReal (f x) ∂ρ).toReal := by
  by_cases hf : Integrable f ρ
  · rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf]
    exact sub_le_self _ ENNReal.toReal_nonneg
  · rw [integral_undef hf]; exact ENNReal.toReal_nonneg

/-- The self-energy term: `∫∫ -log|z - w| dμ dμ ≤ B (log (1/r) + 1)`. -/
theorem integral_neg_log_self_le {μ : Measure (Rd d)} [IsProbabilityMeasure μ] {B r : ℝ}
    (hB : 0 ≤ B) (hr : 0 < r) (hr1 : r ≤ 1) (hμ : HigherDimLFPP.GrowthBound μ B r) :
    ∫ p, -Real.log ‖p.1 - p.2‖ ∂(μ.prod μ) ≤ B * (Real.log r⁻¹ + 1) := by
  have hT0 : 0 ≤ Real.log r⁻¹ := Real.log_nonneg (one_le_inv_iff₀.2 ⟨hr, hr1⟩)
  refine (integral_le_toReal_lintegral _).trans (ENNReal.toReal_le_of_le_ofReal (by positivity) ?_)
  have hf : Measurable fun p : Rd d × Rd d => ENNReal.ofReal (-Real.log ‖p.1 - p.2‖) :=
    (measurable_fst.sub measurable_snd).norm.log.neg.ennreal_ofReal
  rw [lintegral_prod _ hf.aemeasurable]
  calc ∫⁻ z, ∫⁻ w, ENNReal.ofReal (-Real.log ‖(z, w).1 - (z, w).2‖) ∂μ ∂μ
      ≤ ∫⁻ _z, ENNReal.ofReal (B * (Real.log r⁻¹ + 1)) ∂μ :=
        lintegral_mono fun z => lintegral_log_inv_le_of_growth hB hr hr1 hμ z
    _ = ENNReal.ofReal (B * (Real.log r⁻¹ + 1)) := by rw [lintegral_const, measure_univ, mul_one]

/-- The cross term: `-∫∫ -log|z - w| dμ dν ≤ log⁺ (2D)` for supports in `B̄(0, D)`. -/
theorem neg_integral_neg_log_le {μ ν : Measure (Rd d)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {D : ℝ} (sμ : ∀ᵐ z ∂μ, ‖z‖ ≤ D) (sν : ∀ᵐ z ∂ν, ‖z‖ ≤ D) :
    -∫ p, -Real.log ‖p.1 - p.2‖ ∂(μ.prod ν) ≤ max 0 (Real.log (2 * D)) := by
  rw [integral_neg, neg_neg]
  by_cases hf : Integrable (fun p : Rd d × Rd d => Real.log ‖p.1 - p.2‖) (μ.prod ν)
  · have hb : ∀ᵐ p ∂(μ.prod ν), Real.log ‖p.1 - p.2‖ ≤ max 0 (Real.log (2 * D)) := by
      filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae sμ,
        (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae sν] with p h1 h2
      have hle : ‖p.1 - p.2‖ ≤ 2 * D := (norm_sub_le _ _).trans (by linarith)
      rcases (norm_nonneg (p.1 - p.2)).eq_or_lt with h0 | hpos
      · rw [← h0, Real.log_zero]; exact le_max_left _ _
      · exact (Real.log_le_log hpos hle).trans (le_max_right _ _)
    calc ∫ p, Real.log ‖p.1 - p.2‖ ∂(μ.prod ν) ≤ ∫ _p, max 0 (Real.log (2 * D)) ∂(μ.prod ν) :=
          integral_mono_ae hf (integrable_const _) hb
      _ = max 0 (Real.log (2 * D)) := by simp
  · rw [integral_undef hf]; exact le_max_left _ _

/-- **Energy bound** for the difference of two probability measures with growth bounds at scales
`r, r' ≤ 1` and supports in `B̄(0, D)`. -/
theorem logCov_le_of_growth {μ ν : Measure (Rd d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {B r r' D : ℝ} (hB : 0 ≤ B) (hr : 0 < r) (hr1 : r ≤ 1) (hr' : 0 < r') (hr'1 : r' ≤ 1)
    (gμ : HigherDimLFPP.GrowthBound μ B r) (gν : HigherDimLFPP.GrowthBound ν B r')
    (sμ : ∀ᵐ z ∂μ, ‖z‖ ≤ D) (sν : ∀ᵐ z ∂ν, ‖z‖ ≤ D) :
    HigherDimLFPP.logCov μ ν μ ν ≤
      B * (Real.log r⁻¹ + 1) + B * (Real.log r'⁻¹ + 1) + 2 * max 0 (Real.log (2 * D)) := by
  unfold HigherDimLFPP.logCov
  have h1 := integral_neg_log_self_le hB hr hr1 gμ
  have h2 := integral_neg_log_self_le hB hr' hr'1 gν
  have h3 := neg_integral_neg_log_le sμ sν
  have h4 := neg_integral_neg_log_le sν sμ
  linarith

/-- `eLpNorm X 2 ≤ √M` from `E[X²] ≤ M`. -/
theorem eLpNorm_two_le_of_integral_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hi : Integrable (fun ω => X ω ^ 2) P) {M : ℝ}
    (hM : ∫ ω, X ω ^ 2 ∂P ≤ M) : eLpNorm X 2 P ≤ ENNReal.ofReal (Real.sqrt M) := by
  have hM0 : 0 ≤ M := (integral_nonneg fun ω => sq_nonneg (X ω)).trans hM
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num), ENNReal.toReal_ofNat]
  have e : ∫⁻ ω, ‖X ω‖ₑ ^ (2 : ℝ) ∂P = ENNReal.ofReal (∫ ω, X ω ^ 2 ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun ω => sq_nonneg (X ω))]
    refine lintegral_congr fun ω => ?_
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
      Real.rpow_two, sq_abs]
  rw [e, Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg hM0 (by norm_num)]
  exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hM) (by norm_num)

/-! ### Stage 2: `L²` bounds for segment pairings -/

/-- The dyadic mollification scale `2^{-n}`. -/
abbrev epsD (n : ℕ) : ℝ := ((2 : ℝ) ^ n)⁻¹

theorem epsD_pos (n : ℕ) : 0 < epsD n := by unfold epsD; positivity

theorem epsD_le_one (n : ℕ) : epsD n ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → DistRd d}

/-- Almost surely the mollified pairings `⟨h, segMol 2^{-n} x y⟩` converge to `segPairing` at every pair. -/
theorem ae_tendsto_segMol (hd : 2 ≤ d) (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, ∀ x y : Rd d, x ≠ y →
      Tendsto (fun n : ℕ => h ω (F.SegPair.segMol (epsD n) x y)) atTop (𝓝 (segPairing (h ω) x y)) := by
  filter_upwards [(F.segPairing_spec d hd P h hh).1] with ω hω x y hxy
  refine (hω.2 x y hxy).congr fun n => ?_
  exact F.SegPair.integral_segMeasure_eq_apply_segMol (h ω) n x y

/-- **`L²` bound for a difference of segment pairings** from a uniform bound on the log covariances of the
mollified segment laws; also the a.e. strong measurability of the difference. -/
theorem segPairing_sub_spec (hd : 2 ≤ d) (hh : IsNormalizedLGF h P) {x y x' y' : Rd d} (hxy : x ≠ y)
    (hxy' : x' ≠ y') :
    AEStronglyMeasurable (fun ω => segPairing (h ω) x y - segPairing (h ω) x' y') P ∧
      ∀ M : ℝ, (∀ n : ℕ, HigherDimLFPP.logCov (F.SegPair.segLaw x y (epsD n))
          (F.SegPair.segLaw x' y' (epsD n)) (F.SegPair.segLaw x y (epsD n))
          (F.SegPair.segLaw x' y' (epsD n)) ≤ M) →
        eLpNorm (fun ω => segPairing (h ω) x y - segPairing (h ω) x' y') 2 P ≤
          ENNReal.ofReal (Real.sqrt M) := by
  have : NeZero d := ⟨by omega⟩
  set Z : ℕ → Ω → ℝ := fun n ω => h ω (F.SegPair.segMol (epsD n) x y) -
    h ω (F.SegPair.segMol (epsD n) x' y') with hZ
  have hm : ∀ n, ∫ w, F.SegPair.segMol (epsD n) x y w = ∫ w, F.SegPair.segMol (epsD n) x' y' w :=
    fun n => by rw [F.SegPair.integral_segMol (epsD_pos n), F.SegPair.integral_segMol (epsD_pos n)]
  have hZm : ∀ n, AEStronglyMeasurable (Z n) P := fun n =>
    (hh.1.hasGaussianLaw_sub (hm n)).aemeasurable.aestronglyMeasurable
  have hconv : ∀ᵐ ω ∂P, Tendsto (fun n => Z n ω) atTop
      (𝓝 (segPairing (h ω) x y - segPairing (h ω) x' y')) := by
    filter_upwards [ae_tendsto_segMol hd hh] with ω hω
    exact (hω x y hxy).sub (hω x' y' hxy')
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop hZm hconv, fun M hM => ?_⟩
  refine Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall fun n => ?_) hZm hconv
  obtain ⟨hi, he⟩ := F.SegPair.sq_mol hh.1 (epsD_pos n) (epsD_pos n) x y x' y'
  exact eLpNorm_two_le_of_integral_sq_le hi (he.trans_le (hM n))

/-- `H(0, e₁)` is in `L²` with `‖H(0, e₁)‖₂ ≤ √(d² · (1.11))`, and is a.e. strongly measurable. -/
theorem segPairing_ref_spec (hd : 2 ≤ d) (hh : IsNormalizedLGF h P) :
    AEStronglyMeasurable (fun ω => segPairing (h ω) 0 (e₁ d)) P ∧
      eLpNorm (fun ω => segPairing (h ω) 0 (e₁ d)) 2 P ≤
        ENNReal.ofReal (Real.sqrt ((d : ℝ) ^ 2 * firstOrderVar d)) := by
  obtain ⟨hG, h0, hV⟩ := FLaw.hasGaussianLaw_segPairing hd hh
  refine ⟨hG.aemeasurable.aestronglyMeasurable, ?_⟩
  refine eLpNorm_two_le_of_integral_sq_le hG.memLp_two.integrable_sq (le_of_eq ?_)
  rw [← variance_of_integral_eq_zero hG.aemeasurable h0, hV]

/-- **Splitting a segment** (a.s., simultaneously for all splittings):
`H(a, c) = τ H(a, p) + (1 - τ) H(p, c)` for `p = a + τ (c - a)`, `0 < τ < 1`, `a ≠ c`. -/
theorem ae_segPairing_split (hd : 2 ≤ d) (hh : IsNormalizedLGF h P) :
    ∀ᵐ ω ∂P, ∀ a c : Rd d, a ≠ c → ∀ τ : ℝ, 0 < τ → τ < 1 →
      segPairing (h ω) a c = τ * segPairing (h ω) a (a + τ • (c - a)) +
        (1 - τ) * segPairing (h ω) (a + τ • (c - a)) c := by
  filter_upwards [(F.segPairing_spec d hd P h hh).1] with ω hω a c hac τ hτ0 hτ1
  set p := a + τ • (c - a) with hp
  have hap : a ≠ p := by
    intro e
    have : τ • (c - a) = 0 := by
      have := congrArg (fun z => z - a) e; simp only [hp, sub_self, add_sub_cancel_left] at this
      exact this.symm
    rcases smul_eq_zero.1 this with h1 | h1
    · exact hτ0.ne' h1
    · exact hac (sub_eq_zero.1 h1).symm
  have hpc : p ≠ c := by
    intro e
    have : (1 - τ) • (c - a) = 0 := by
      rw [sub_smul, one_smul]
      have := congrArg (fun z => z - a) e
      simp only [hp, add_sub_cancel_left] at this
      rw [this, sub_self]
    rcases smul_eq_zero.1 this with h1 | h1
    · exact (sub_pos.2 hτ1).ne' h1
    · exact hac (sub_eq_zero.1 h1).symm
  have key : ∀ n : ℕ, ∫ z, h ω (bumpTest n z) ∂(segMeasure a c) =
      τ * ∫ z, h ω (bumpTest n z) ∂(segMeasure a p) +
        (1 - τ) * ∫ z, h ω (bumpTest n z) ∂(segMeasure p c) := by
    intro n
    have hφ : Continuous fun z => h ω (bumpTest n z) := continuous_apply_bumpTest (h ω) n
    set t : ℕ → ℝ := fun i => if i = 0 then 0 else if i = 1 then τ else 1 with ht
    have hmono : ∀ i < 2, t i ≤ t (i + 1) := by
      intro i hi
      interval_cases i <;> simp [ht] <;> linarith
    have hsplit := HigherDimLFPP.Upper.segMeasure_split a c t hmono (by simp [ht]) (by simp [ht])
    have hW : ∀ i < 2, 0 ≤ t (i + 1) - t i := fun i hi => sub_nonneg.2 (hmono i hi)
    rw [hsplit, HigherDimLFPP.Upper.integral_segSum hφ hW, HigherDimLFPP.Upper.integral_segMeasure hφ,
      HigherDimLFPP.Upper.integral_segMeasure hφ]
    simp [Finset.sum_range_succ, ht, HigherDimLFPP.Upper.lin, hp]
  have l1 := hω.2 a c hac
  have l2 := ((hω.2 a p hap).const_mul τ).add ((hω.2 p c hpc).const_mul (1 - τ))
  exact tendsto_nhds_unique (l1.congr key) l2

/-! ### Stage 3: transport and absolute bounds -/

/-- The logarithmic factor `ℓ(t) = log (e + 1/t)`. -/
abbrev ell (t : ℝ) : ℝ := Real.log (Real.exp 1 + 1 / t)

theorem one_le_ell {t : ℝ} (ht : 0 < t) : 1 ≤ ell t := by
  unfold ell
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (Real.exp 1 + 1 / t) :=
      Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right (by positivity))

theorem log_inv_min_le_ell {t : ℝ} (ht : 0 < t) : Real.log (min t 1)⁻¹ ≤ ell t := by
  have hm : 0 < min t 1 := lt_min ht one_pos
  refine Real.log_le_log (inv_pos.2 hm) ?_
  have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  rcases le_total t 1 with h1 | h1
  · rw [min_eq_left h1, ← one_div]; linarith
  · rw [min_eq_right h1, inv_one]; have : 0 < 1 / t := by positivity
    linarith

theorem e₁_ne_zero' (hd : 2 ≤ d) : (0 : Rd d) ≠ e₁ d := by
  intro e
  have := HigherDimLFPP.norm_e₁ (d := d) (by omega)
  rw [← e, norm_zero] at this
  exact zero_ne_one this

/-- **Transport bound in `L²`** (G Lemma 5.1 for two segments): with `C` from
`F.SegPair.exists_abs_logCov_segLaw_le`,
`‖H(x, y) - H(x', y')‖₂² ≤ C (|x - x'| + |(y - x) - (y' - x')|) / min(|y - x|, |y' - x'|)`. -/
theorem eLpNorm_segPairing_sub_le_transport (hd : 2 ≤ d) (hh : IsNormalizedLGF h P) {C : ℝ}
    (hC : ∀ (x y : Rd d) (ε : ℝ) (x' y' : Rd d) (ε' : ℝ), x ≠ y → x' ≠ y' →
      |HigherDimLFPP.logCov (F.SegPair.segLaw x y ε) (F.SegPair.segLaw x' y' ε')
          (F.SegPair.segLaw x y ε) (F.SegPair.segLaw x' y' ε')| ≤
        C * F.SegPair.segCpl x y ε x' y' ε' / min ‖y - x‖ ‖y' - x'‖)
    {x y x' y' : Rd d} (hxy : x ≠ y) (hxy' : x' ≠ y') :
    eLpNorm (fun ω => segPairing (h ω) x y - segPairing (h ω) x' y') 2 P ≤
      ENNReal.ofReal (Real.sqrt (C * (‖x - x'‖ + ‖(y - x) - (y' - x')‖) / min ‖y - x‖ ‖y' - x'‖)) := by
  refine (segPairing_sub_spec hd hh hxy hxy').2 _ fun n => (le_abs_self _).trans ((hC _ _ _ _ _ _ hxy
    hxy').trans (le_of_eq ?_))
  simp [F.SegPair.segCpl]

/-- **Absolute `L²` bound** for segment pairings on a ball: `‖H(x, y)‖₂ ≤ A √(log (e + 1/|y - x|))`. -/
theorem exists_eLpNorm_segPairing_le (hd : 2 ≤ d) (R : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistRd d), IsNormalizedLGF h P → ∀ x y : Rd d, ‖x‖ ≤ R → ‖y‖ ≤ R → x ≠ y →
        AEStronglyMeasurable (fun ω => segPairing (h ω) x y) P ∧
        eLpNorm (fun ω => segPairing (h ω) x y) 2 P ≤
          ENNReal.ofReal (A * Real.sqrt (ell ‖y - x‖)) := by
  set K1 : ℝ := 4 + 2 * max 0 (Real.log (2 * (3 * R + 2))) with hK1
  set K0 : ℝ := Real.sqrt ((d : ℝ) ^ 2 * firstOrderVar d) with hK0
  have hK1' : 0 ≤ K1 := by positivity
  refine ⟨Real.sqrt (2 + K1) + K0, by positivity, ?_⟩
  intro Ω _ P _ h hh x y hx hy hxy
  have hR : 0 ≤ R := (norm_nonneg x).trans hx
  have h01 := e₁_ne_zero' hd
  have hr : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hxy))
  have hm0 : 0 < min ‖y - x‖ 1 := lt_min hr one_pos
  have hne1 : ‖e₁ d - 0‖ = 1 := by rw [sub_zero, HigherDimLFPP.norm_e₁ (by omega)]
  obtain ⟨m1, b1⟩ := segPairing_sub_spec hd hh hxy h01
  obtain ⟨m0, b0⟩ := segPairing_ref_spec hd hh
  have hb1 := b1 (2 * (Real.log (min ‖y - x‖ 1)⁻¹ + 1) + 2 * (Real.log (1 : ℝ)⁻¹ + 1) +
      2 * max 0 (Real.log (2 * (3 * R + 2)))) fun n => by
    refine logCov_le_of_growth zero_le_two hm0 (min_le_right _ _) one_pos le_rfl
      (HigherDimLQGMetric.growthBound_mono_scale (F.SegPair.growthBound_segLaw hxy _) zero_le_two hm0
        (min_le_left _ _)) ?_ ?_ ?_
    · have := F.SegPair.growthBound_segLaw h01 (epsD n)
      rwa [hne1] at this
    · filter_upwards [F.SegPair.ae_segLaw_norm_le x y (epsD n)] with z hz
      have h1 : ‖y - x‖ ≤ 2 * R := (norm_sub_le _ _).trans (by linarith)
      have h2 : |epsD n| ≤ 1 := by rw [abs_of_pos (epsD_pos n)]; exact epsD_le_one n
      linarith
    · filter_upwards [F.SegPair.ae_segLaw_norm_le 0 (e₁ d) (epsD n)] with z hz
      have h2 : |epsD n| ≤ 1 := by rw [abs_of_pos (epsD_pos n)]; exact epsD_le_one n
      rw [norm_zero, hne1] at hz
      linarith
  have hsplit : (fun ω => segPairing (h ω) x y) =
      (fun ω => segPairing (h ω) x y - segPairing (h ω) 0 (e₁ d)) +
        fun ω => segPairing (h ω) 0 (e₁ d) := by
    funext ω; simp
  have hℓ := one_le_ell hr
  have hlog := log_inv_min_le_ell hr
  refine ⟨by rw [hsplit]; exact m1.add m0, ?_⟩
  rw [hsplit]
  refine (eLpNorm_add_le m1 m0 (by norm_num)).trans ?_
  refine (add_le_add hb1 b0).trans ?_
  rw [← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hs : Real.sqrt (2 * (Real.log (min ‖y - x‖ 1)⁻¹ + 1) + 2 * (Real.log (1 : ℝ)⁻¹ + 1) +
      2 * max 0 (Real.log (2 * (3 * R + 2)))) ≤ Real.sqrt (2 + K1) * Real.sqrt (ell ‖y - x‖) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    rw [inv_one, Real.log_one, hK1]
    nlinarith
  have hs0 : K0 ≤ K0 * Real.sqrt (ell ‖y - x‖) :=
    le_mul_of_one_le_right (Real.sqrt_nonneg _) (Real.one_le_sqrt.2 hℓ)
  nlinarith

/-! ### Stage 4: scalar helpers -/

theorem mul_sqrt_le_sqrt {c X Y : ℝ} (hc : 0 ≤ c) (h : c ^ 2 * X ≤ Y) : c * Real.sqrt X ≤ Real.sqrt Y := by
  rw [← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg c)]
  exact Real.sqrt_le_sqrt h

theorem ell_le_of_le {t s : ℝ} (ht : 0 < t) (hts : s ≤ t) (hs : 0 < s) : ell t ≤ ell s := by
  unfold ell
  refine Real.log_le_log (by positivity) ?_
  have : 1 / t ≤ 1 / s := one_div_le_one_div_of_le hs hts
  linarith

theorem ell_le_add {t s : ℝ} (ht : 0 < t) (hts : t ≤ s) : ell t ≤ ell s + s / t := by
  have hs : 0 < s := ht.trans_le hts
  unfold ell
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have h1 : Real.exp 1 + 1 / t ≤ s / t * (Real.exp 1 + 1 / s) := by
    rw [mul_add, show s / t * (1 / s) = 1 / t by field_simp]
    have : Real.exp 1 ≤ s / t * Real.exp 1 := by
      refine le_mul_of_one_le_left he.le ?_
      rw [le_div_iff₀ ht]; linarith
    linarith
  calc Real.log (Real.exp 1 + 1 / t) ≤ Real.log (s / t * (Real.exp 1 + 1 / s)) :=
        Real.log_le_log (by positivity) h1
    _ = Real.log (s / t) + Real.log (Real.exp 1 + 1 / s) :=
        Real.log_mul (by positivity) (by positivity)
    _ ≤ s / t + Real.log (Real.exp 1 + 1 / s) := by
        have := Real.log_le_sub_one_of_pos (show 0 < s / t by positivity)
        linarith
    _ = _ := by ring

/-- `t √ℓ(t) ≤ 2H √ℓ(s)` for `0 < t ≤ 2H`, `0 < s ≤ H`. -/
theorem mul_sqrt_ell_le {t s H : ℝ} (ht : 0 < t) (htH : t ≤ 2 * H) (hs : 0 < s) (hsH : s ≤ H) :
    t * Real.sqrt (ell t) ≤ 2 * H * Real.sqrt (ell s) := by
  have hH : 0 < H := hs.trans_le hsH
  rw [show 2 * H * Real.sqrt (ell s) = Real.sqrt (4 * H ^ 2 * ell s) by
    rw [Real.sqrt_mul (by positivity), show 4 * H ^ 2 = (2 * H) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]]
  refine mul_sqrt_le_sqrt ht.le ?_
  have hℓs := one_le_ell hs
  rcases le_total s t with h | h
  · have := ell_le_of_le ht h hs
    have h0 : 0 ≤ ell s := zero_le_one.trans hℓs
    have ht2 : t ^ 2 ≤ 4 * H ^ 2 := by nlinarith
    calc t ^ 2 * ell t ≤ t ^ 2 * ell s := mul_le_mul_of_nonneg_left this (sq_nonneg t)
      _ ≤ 4 * H ^ 2 * ell s := mul_le_mul_of_nonneg_right ht2 h0
  · have := ell_le_add ht h
    have e : t ^ 2 * (s / t) = t * s := by field_simp
    have h2 : t ^ 2 * ell t ≤ t ^ 2 * ell s + t * s := by
      calc t ^ 2 * ell t ≤ t ^ 2 * (ell s + s / t) := mul_le_mul_of_nonneg_left this (sq_nonneg t)
        _ = t ^ 2 * ell s + t * s := by rw [mul_add, e]
    have h0 : 0 ≤ ell s := zero_le_one.trans hℓs
    have a1 : t ^ 2 ≤ H ^ 2 := by nlinarith
    have a2 : t * s ≤ H ^ 2 := by nlinarith
    have a3 : H ^ 2 ≤ H ^ 2 * ell s := le_mul_of_one_le_right (sq_nonneg H) hℓs
    have a4 : t ^ 2 * ell s ≤ H ^ 2 * ell s := mul_le_mul_of_nonneg_right a1 h0
    nlinarith

theorem eLpNorm_const_mul_le {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} {f : Ω' → ℝ} {c B : ℝ}
    (hc : 0 ≤ c) (hf : eLpNorm f 2 Q ≤ ENNReal.ofReal B) :
    eLpNorm (fun ω => c * f ω) 2 Q ≤ ENNReal.ofReal (c * B) := by
  have e : (fun ω => c * f ω) = c • f := rfl
  rw [e, eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_of_nonneg hc, ENNReal.ofReal_mul hc]
  gcongr

/-! ### Stage 5: the near and far cases -/

theorem eLpNorm_add3_le {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} {f g k : Ω' → ℝ}
    (hf : AEStronglyMeasurable f Q) (hg : AEStronglyMeasurable g Q) (hk : AEStronglyMeasurable k Q)
    {B1 B2 B3 : ℝ} (h1 : eLpNorm f 2 Q ≤ ENNReal.ofReal B1) (h2 : eLpNorm g 2 Q ≤ ENNReal.ofReal B2)
    (h3 : eLpNorm k 2 Q ≤ ENNReal.ofReal B3) (hB1 : 0 ≤ B1) (hB2 : 0 ≤ B2) (hB3 : 0 ≤ B3) :
    eLpNorm (f + g + k) 2 Q ≤ ENNReal.ofReal (B1 + B2 + B3) := by
  refine (eLpNorm_add_le (hf.add hg) hk (by norm_num)).trans ?_
  refine (add_le_add (eLpNorm_add_le hf hg (by norm_num)) h3).trans ?_
  rw [ENNReal.ofReal_add (by positivity) hB3, ENNReal.ofReal_add hB1 hB2]
  exact add_le_add (add_le_add h1 h2) le_rfl

/-- The scalar part of a transport term: `t √(C_T k u / m) ≤ √(6 k C_T) √(s H)` when `u ≤ 4H`,
`t/3 ≤ m`, `t ≤ 2s`. -/
theorem transport_scalar {CT t u m s H k : ℝ} (hCT : 0 ≤ CT) (ht : 0 < t) (hk : 0 ≤ k) (hu : u ≤ 4 * H)
    (hm : t / 3 ≤ m) (hts : t ≤ 2 * s) (hu0 : 0 ≤ u) :
    t * Real.sqrt (CT * (k * u) / m) ≤ Real.sqrt (24 * k * CT) * Real.sqrt (s * H) := by
  have hs : 0 ≤ s := by linarith
  have hH : 0 ≤ H := by linarith
  rw [← Real.sqrt_mul (by positivity)]
  refine mul_sqrt_le_sqrt ht.le ?_
  have hm0 : 0 < t / 3 := by positivity
  have hX : 0 ≤ CT * (k * u) := by positivity
  calc t ^ 2 * (CT * (k * u) / m) ≤ t ^ 2 * (CT * (k * u) / (t / 3)) := by
        gcongr
    _ = 3 * t * (CT * (k * u)) := by field_simp
    _ ≤ 3 * (2 * s) * (CT * (k * (4 * H))) := by
        have h1 : CT * (k * u) ≤ CT * (k * (4 * H)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu hk) hCT
        have h2 : 3 * t ≤ 3 * (2 * s) := by linarith
        exact mul_le_mul h2 h1 hX (by positivity)
    _ = 24 * k * CT * (s * H) := by ring

/-- Chord geometry: with `q = a + θ (c - a)`, `θ ∈ [0, 1]`, `H = |b - q|`, `s = |a - c|`:
`|a - b| ≤ θ s + H`, `|b - c| ≤ (1 - θ) s + H`, `θ s ≤ |a - b| + H`, `s ≤ |a - b| + |b - c|`. -/
theorem chord_facts {a b c : Rd d} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ‖a - b‖ ≤ θ * ‖a - c‖ + ‖b - (a + θ • (c - a))‖ ∧
      ‖b - c‖ ≤ (1 - θ) * ‖a - c‖ + ‖b - (a + θ • (c - a))‖ ∧
      θ * ‖a - c‖ ≤ ‖a - b‖ + ‖b - (a + θ • (c - a))‖ ∧ ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := by
  set q := a + θ • (c - a) with hq
  have haq : ‖a - q‖ = θ * ‖a - c‖ := by
    rw [hq, show a - (a + θ • (c - a)) = θ • (a - c) by module, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hθ0]
  have hqc : ‖q - c‖ = (1 - θ) * ‖a - c‖ := by
    rw [hq, show (a + θ • (c - a)) - c = (1 - θ) • (a - c) by module, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc ‖a - b‖ = ‖(a - q) + (q - b)‖ := by congr 1; abel
      _ ≤ ‖a - q‖ + ‖q - b‖ := norm_add_le _ _
      _ = θ * ‖a - c‖ + ‖b - q‖ := by rw [haq, norm_sub_rev q b]
  · calc ‖b - c‖ = ‖(b - q) + (q - c)‖ := by congr 1; abel
      _ ≤ ‖b - q‖ + ‖q - c‖ := norm_add_le _ _
      _ = (1 - θ) * ‖a - c‖ + ‖b - q‖ := by rw [hqc]; ring
  · calc θ * ‖a - c‖ = ‖(a - b) + (b - q)‖ := by rw [← haq]; congr 1; abel
      _ ≤ ‖a - b‖ + ‖b - q‖ := norm_add_le _ _
  · calc ‖a - c‖ = ‖(a - b) + (b - c)‖ := by congr 1; abel
      _ ≤ ‖a - b‖ + ‖b - c‖ := norm_add_le _ _

/-- The chord point at normalized arclength time is within `4H` of `b` (G p. 15). -/
theorem norm_sub_chordPt_le {a b c : Rd d} {θ τ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hτ0 : 0 ≤ τ)
    (hτ1 : τ ≤ 1) (hτsP : τ * (‖a - b‖ + ‖b - c‖) = ‖a - b‖)
    (hsPs : ‖a - b‖ + ‖b - c‖ - ‖a - c‖ ≤ 2 * ‖b - (a + θ • (c - a))‖) :
    ‖b - (a + τ • (c - a))‖ ≤ 4 * ‖b - (a + θ • (c - a))‖ := by
  obtain ⟨f1, -, f3, f4⟩ := chord_facts (b := b) hθ0 hθ1
  have hτs1 : ‖a - b‖ - τ * ‖a - c‖ = τ * (‖a - b‖ + ‖b - c‖ - ‖a - c‖) := by
    rw [mul_sub, hτsP]
  have hτs2 : τ * (‖a - b‖ + ‖b - c‖ - ‖a - c‖) ≤ ‖a - b‖ + ‖b - c‖ - ‖a - c‖ :=
    mul_le_of_le_one_left (by linarith) hτ1
  have hτs3 : 0 ≤ τ * (‖a - b‖ + ‖b - c‖ - ‖a - c‖) := mul_nonneg hτ0 (by linarith)
  have e : b - (a + τ • (c - a)) = (b - (a + θ • (c - a))) + (θ - τ) • (c - a) := by module
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, norm_sub_rev c a]
  have hab : |θ - τ| * ‖a - c‖ = |θ * ‖a - c‖ - τ * ‖a - c‖| := by
    rw [← sub_mul, abs_mul, abs_of_nonneg (norm_nonneg (a - c))]
  have : |θ * ‖a - c‖ - τ * ‖a - c‖| ≤ 3 * ‖b - (a + θ • (c - a))‖ := by
    rw [abs_le]; constructor <;> linarith
  linarith

/-- **Near case `H ≤ s`** of Lemma 5.2, through the chord point `p = a + τ (c - a)`,
`τ = |a - b| / (|a - b| + |b - c|)`: a.s. `L_ab + L_bc - L_ac = |a - b| (H_ab - H_ap) + |b - c| (H_bc - H_pc)
+ (|a - b| + |b - c| - |a - c|) H_ac`. -/
theorem near_case (hd : 2 ≤ d) (hh : IsNormalizedLGF h P) {CT : ℝ} (hCT0 : 0 ≤ CT)
    (hCT : ∀ (x y : Rd d) (ε : ℝ) (x' y' : Rd d) (ε' : ℝ), x ≠ y → x' ≠ y' →
      |HigherDimLFPP.logCov (F.SegPair.segLaw x y ε) (F.SegPair.segLaw x' y' ε')
          (F.SegPair.segLaw x y ε) (F.SegPair.segLaw x' y' ε')| ≤
        CT * F.SegPair.segCpl x y ε x' y' ε' / min ‖y - x‖ ‖y' - x'‖)
    {a b c : Rd d} {τ H : ℝ} (hac : a ≠ c) (hba : b ≠ a) (hbc : b ≠ c) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hτsP : τ * (‖a - b‖ + ‖b - c‖) = ‖a - b‖) (hbp : ‖b - (a + τ • (c - a))‖ ≤ 4 * H)
    (hsP3 : ‖a - b‖ + ‖b - c‖ ≤ 3 * ‖a - c‖) (hsab2 : ‖a - b‖ ≤ 2 * ‖a - c‖)
    (hsbc2 : ‖b - c‖ ≤ 2 * ‖a - c‖)
    (mac : AEStronglyMeasurable (fun ω => segPairing (h ω) a c) P) {Bac : ℝ} (hBac : 0 ≤ Bac)
    (bac : eLpNorm (fun ω => segPairing (h ω) a c) 2 P ≤ ENNReal.ofReal Bac) :
    eLpNorm (fun ω => segLenPairing (h ω) a b + segLenPairing (h ω) b c -
        segLenPairing (h ω) a c) 2 P ≤
      ENNReal.ofReal (Real.sqrt (24 * 1 * CT) * Real.sqrt (‖a - c‖ * H) +
        Real.sqrt (24 * 2 * CT) * Real.sqrt (‖a - c‖ * H) +
        (‖a - b‖ + ‖b - c‖ - ‖a - c‖) * Bac) := by
  set p := a + τ • (c - a) with hp
  set s := ‖a - c‖ with hs
  set sab := ‖a - b‖ with hsab
  set sbc := ‖b - c‖ with hsbc
  set sP := sab + sbc with hsP
  have hs0 : 0 < s := norm_pos_iff.2 (sub_ne_zero.2 hac)
  have hsab0 : 0 < sab := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hba))
  have hsbc0 : 0 < sbc := norm_pos_iff.2 (sub_ne_zero.2 hbc)
  have hu0 : 0 ≤ ‖b - p‖ := norm_nonneg _
  have hH0 : 0 ≤ H := by linarith
  have h1τsP : (1 - τ) * sP = sbc := by rw [sub_mul, one_mul, hτsP, hsP]; ring
  have hsPs : 0 ≤ sP - s := by
    have := (chord_facts (a := a) (b := b) (c := c) (θ := 0) le_rfl zero_le_one).2.2.2
    linarith
  have hpa : ‖p - a‖ = τ * s := by
    rw [hp, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hτ0, norm_sub_rev]
  have hcp : ‖c - p‖ = (1 - τ) * s := by
    rw [hp, show c - (a + τ • (c - a)) = (1 - τ) • (c - a) by module, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by linarith), norm_sub_rev]
  have hap : a ≠ p := by
    intro e; rw [← e, sub_self, norm_zero] at hpa
    exact (mul_pos hτ0 hs0).ne' hpa.symm
  have hpc : p ≠ c := by
    intro e; rw [e, sub_self, norm_zero] at hcp
    exact (mul_pos (by linarith) hs0).ne' hcp.symm
  -- transport terms
  have t1 := eLpNorm_segPairing_sub_le_transport hd hh hCT (Ne.symm hba) hap
  have t2 := eLpNorm_segPairing_sub_le_transport hd hh hCT hbc hpc
  have e1 : ‖a - a‖ + ‖(b - a) - (p - a)‖ = 1 * ‖b - p‖ := by
    rw [sub_self, norm_zero, zero_add, one_mul, sub_sub_sub_cancel_right]
  have e2 : ‖b - p‖ + ‖(c - b) - (c - p)‖ = 2 * ‖b - p‖ := by
    rw [show (c - b) - (c - p) = -(b - p) by abel, norm_neg]; ring
  rw [e1] at t1
  rw [e2] at t2
  have hm1 : sab / 3 ≤ min ‖b - a‖ ‖p - a‖ := by
    refine le_min (by rw [norm_sub_rev]; linarith) ?_
    rw [hpa]
    have : τ * sP ≤ τ * (3 * s) := mul_le_mul_of_nonneg_left hsP3 hτ0.le
    linarith
  have hm2 : sbc / 3 ≤ min ‖c - b‖ ‖c - p‖ := by
    refine le_min (by rw [norm_sub_rev]; linarith) ?_
    rw [hcp]
    have : (1 - τ) * sP ≤ (1 - τ) * (3 * s) := mul_le_mul_of_nonneg_left hsP3 (by linarith)
    linarith
  have k1 := transport_scalar hCT0 hsab0 zero_le_one hbp hm1 hsab2 hu0
  have k2 := transport_scalar hCT0 hsbc0 zero_le_two hbp hm2 hsbc2 hu0
  have b1 := eLpNorm_const_mul_le hsab0.le t1
  have b2 := eLpNorm_const_mul_le hsbc0.le t2
  have b3 := eLpNorm_const_mul_le hsPs bac
  have m1 := (segPairing_sub_spec hd hh (Ne.symm hba) hap).1
  have m2 := (segPairing_sub_spec hd hh hbc hpc).1
  -- the a.s. identity
  have hid : (fun ω => segLenPairing (h ω) a b + segLenPairing (h ω) b c - segLenPairing (h ω) a c)
      =ᵐ[P] (fun ω => sab * (segPairing (h ω) a b - segPairing (h ω) a p)) +
        (fun ω => sbc * (segPairing (h ω) b c - segPairing (h ω) p c)) +
        (fun ω => (sP - s) * segPairing (h ω) a c) := by
    filter_upwards [ae_segPairing_split hd hh] with ω hω
    have hsp := hω a c hac τ hτ0 hτ1
    rw [← hp] at hsp
    simp only [Pi.add_apply, segLenPairing, dist_eq_norm]
    rw [← hsab, ← hsbc, ← hs]
    linear_combination (-sP) * hsp - segPairing (h ω) a p * hτsP -
      segPairing (h ω) p c * h1τsP
  rw [eLpNorm_congr_ae hid]
  refine (eLpNorm_add3_le (m1.const_mul _) (m2.const_mul _) (mac.const_mul _) b1 b2 b3
    (by positivity) (by positivity) (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
  linarith

omit [IsProbabilityMeasure P] in
/-- **Far case `H > s`**: each length-weighted pairing is bounded separately. -/
theorem far_case {A : ℝ} (hA0 : 0 ≤ A) {a b c : Rd d} {s H : ℝ} (hs : ‖a - c‖ = s) (hs0 : 0 < s)
    (hHs : s ≤ H) (hab2 : ‖a - b‖ ≤ 2 * H) (hbc2 : ‖b - c‖ ≤ 2 * H) (hba : b ≠ a) (hbc : b ≠ c)
    (mab : AEStronglyMeasurable (fun ω => segPairing (h ω) a b) P)
    (mbc : AEStronglyMeasurable (fun ω => segPairing (h ω) b c) P)
    (mac : AEStronglyMeasurable (fun ω => segPairing (h ω) a c) P)
    (bab : eLpNorm (fun ω => segPairing (h ω) a b) 2 P ≤ ENNReal.ofReal (A * Real.sqrt (ell ‖a - b‖)))
    (bbc : eLpNorm (fun ω => segPairing (h ω) b c) 2 P ≤ ENNReal.ofReal (A * Real.sqrt (ell ‖b - c‖)))
    (bac : eLpNorm (fun ω => segPairing (h ω) a c) 2 P ≤ ENNReal.ofReal (A * Real.sqrt (ell s))) :
    eLpNorm (fun ω => segLenPairing (h ω) a b + segLenPairing (h ω) b c -
        segLenPairing (h ω) a c) 2 P ≤ ENNReal.ofReal (6 * A * H * Real.sqrt (ell s)) := by
  have hsab0 : 0 < ‖a - b‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hba))
  have hsbc0 : 0 < ‖b - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hbc)
  have e : (fun ω => segLenPairing (h ω) a b + segLenPairing (h ω) b c - segLenPairing (h ω) a c) =
      (fun ω => ‖a - b‖ * segPairing (h ω) a b) + (fun ω => ‖b - c‖ * segPairing (h ω) b c) +
        (fun ω => (-s) * segPairing (h ω) a c) := by
    funext ω; simp only [Pi.add_apply, segLenPairing, dist_eq_norm, hs]; ring
  have b3 : eLpNorm (fun ω => (-s) * segPairing (h ω) a c) 2 P ≤
      ENNReal.ofReal (s * (A * Real.sqrt (ell s))) := by
    have e3 : (fun ω => (-s) * segPairing (h ω) a c) = -fun ω => s * segPairing (h ω) a c := by
      funext ω; simp
    rw [e3, eLpNorm_neg]
    exact eLpNorm_const_mul_le hs0.le bac
  rw [e]
  refine (eLpNorm_add3_le (mab.const_mul _) (mbc.const_mul _) (mac.const_mul _)
    (eLpNorm_const_mul_le hsab0.le bab) (eLpNorm_const_mul_le hsbc0.le bbc) b3
    (by positivity) (by positivity) (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
  have g1 := mul_sqrt_ell_le hsab0 hab2 hs0 hHs
  have g2 := mul_sqrt_ell_le hsbc0 hbc2 hs0 hHs
  have g3 := mul_sqrt_ell_le hs0 (by linarith) hs0 hHs
  calc ‖a - b‖ * (A * Real.sqrt (ell ‖a - b‖)) + ‖b - c‖ * (A * Real.sqrt (ell ‖b - c‖)) +
        s * (A * Real.sqrt (ell s))
      = A * (‖a - b‖ * Real.sqrt (ell ‖a - b‖)) + A * (‖b - c‖ * Real.sqrt (ell ‖b - c‖)) +
        A * (s * Real.sqrt (ell s)) := by ring
    _ ≤ A * (2 * H * Real.sqrt (ell s)) + A * (2 * H * Real.sqrt (ell s)) +
        A * (2 * H * Real.sqrt (ell s)) := by gcongr
    _ = 6 * A * H * Real.sqrt (ell s) := by ring

/-! ### G Lemma 5.2 -/

end SmallParameterAllDim.G.Triangle

namespace SmallParameterAllDim.G

open HigherDimLQGMetric Triangle
open HigherDimLFPP (Rd e₁)

variable {d : ℕ}

/-- **G Lemma 5.2 on every probability space carrying a pinned LGF** (G (5.2), p. 15): for `a, b, c` in a ball
`B̄_R`, `s = |a - c| > 0`, `H = dist(b, [a, c])`:
`‖L_ab + L_bc - L_ac‖₂ ≤ C √(s H) + C H √(log (e + 1/s))`, with `L = segLenPairing`. -/
theorem lemma52_triangle_of (hd : 2 ≤ d) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistRd d), IsNormalizedLGF h P → ∀ a b c : Rd d,
        a ∈ closedBall (0 : Rd d) R → b ∈ closedBall (0 : Rd d) R → c ∈ closedBall (0 : Rd d) R →
        a ≠ c →
        eLpNorm (fun ω => segLenPairing (h ω) a b + segLenPairing (h ω) b c -
            segLenPairing (h ω) a c) 2 P ≤
          ENNReal.ofReal (C * Real.sqrt (‖a - c‖ * infDist b (segment ℝ a c)) +
            C * infDist b (segment ℝ a c) *
              Real.sqrt (Real.log (Real.exp 1 + 1 / ‖a - c‖))) := by
  obtain ⟨CT, hCT0, hCT⟩ := F.SegPair.exists_abs_logCov_segLaw_le d
  obtain ⟨A, hA0, hA⟩ := exists_eLpNorm_segPairing_le hd R
  refine ⟨Real.sqrt (24 * 1 * CT) + Real.sqrt (24 * 2 * CT) + 6 * A, by positivity, ?_⟩
  intro Ω _ P _ h hh a b c ha hb hc hac
  rw [mem_closedBall, dist_zero_right] at ha hb hc
  have hs0 : 0 < ‖a - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hac)
  have hH0 : 0 ≤ infDist b (segment ℝ a c) := infDist_nonneg
  change _ ≤ ENNReal.ofReal (_ * Real.sqrt (‖a - c‖ * infDist b (segment ℝ a c)) +
    _ * infDist b (segment ℝ a c) * Real.sqrt (ell ‖a - c‖))
  have hsqL : 0 ≤ Real.sqrt (ell ‖a - c‖) := Real.sqrt_nonneg _
  have hsqsH : 0 ≤ Real.sqrt (‖a - c‖ * infDist b (segment ℝ a c)) := Real.sqrt_nonneg _
  -- degenerate cases
  by_cases hba : b = a
  · subst hba
    have e : (fun ω => segLenPairing (h ω) b b + segLenPairing (h ω) b c -
        segLenPairing (h ω) b c) = 0 := by funext ω; simp [segLenPairing]
    rw [e, eLpNorm_zero]; exact bot_le
  by_cases hbc : b = c
  · subst hbc
    have e : (fun ω => segLenPairing (h ω) a b + segLenPairing (h ω) b b -
        segLenPairing (h ω) a b) = 0 := by funext ω; simp [segLenPairing]
    rw [e, eLpNorm_zero]; exact bot_le
  -- the nearest point of the chord
  have hcpt : IsCompact (segment ℝ a c) := by
    rw [segment_eq_image']
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨q, hq, hqd⟩ := hcpt.exists_infDist_eq_dist ⟨a, left_mem_segment ℝ a c⟩ b
  rw [segment_eq_image'] at hq
  obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := hq
  rw [dist_eq_norm] at hqd
  beta_reduce at hqd
  generalize hH : infDist b (segment ℝ a c) = H at hqd hH0 hsqsH ⊢
  obtain ⟨f1, f2, f3, f4⟩ := chord_facts (a := a) (b := b) (c := c) hθ0 hθ1
  rw [← hqd] at f1 f2 f3
  have hθs : θ * ‖a - c‖ ≤ ‖a - c‖ := mul_le_of_le_one_left hs0.le hθ1
  have hθs0 : 0 ≤ θ * ‖a - c‖ := mul_nonneg hθ0 hs0.le
  have hθ2 : (1 - θ) * ‖a - c‖ = ‖a - c‖ - θ * ‖a - c‖ := by ring
  rw [hθ2] at f2
  have hsab0 : 0 < ‖a - b‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hba))
  have hsbc0 : 0 < ‖b - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hbc)
  obtain ⟨mac, bac⟩ := hA P h hh a c ha hc hac
  rw [norm_sub_rev] at bac
  rcases le_or_gt H ‖a - c‖ with hHs | hHs
  · -- near case
    set sP := ‖a - b‖ + ‖b - c‖ with hsP
    have hsP0 : 0 < sP := by positivity
    set τ := ‖a - b‖ / sP with hτ
    have hτsP : τ * sP = ‖a - b‖ := div_mul_cancel₀ _ hsP0.ne'
    have hτ0 : 0 < τ := div_pos hsab0 hsP0
    have hτ1 : τ < 1 := by rw [hτ, div_lt_one hsP0]; linarith
    have hbp := norm_sub_chordPt_le hθ0 hθ1 hτ0.le hτ1.le hτsP (by rw [← hqd]; linarith)
    rw [← hqd] at hbp
    have hnear := near_case hd hh hCT0 hCT hac hba hbc hτ0 hτ1 hτsP hbp
      (by linarith) (by linarith) (by linarith) mac (by positivity) bac
    refine hnear.trans (ENNReal.ofReal_le_ofReal ?_)
    have k3 : (sP - ‖a - c‖) * (A * Real.sqrt (ell ‖a - c‖)) ≤
        2 * H * (A * Real.sqrt (ell ‖a - c‖)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have k4 : 2 * H * (A * Real.sqrt (ell ‖a - c‖)) ≤
        6 * A * (H * Real.sqrt (ell ‖a - c‖)) := by
      have : 0 ≤ A * (H * Real.sqrt (ell ‖a - c‖)) := by positivity
      nlinarith
    have k5 : 0 ≤ 6 * A * (H * Real.sqrt (ell ‖a - c‖)) := by positivity
    have k6 : 0 ≤ (Real.sqrt (24 * 1 * CT) + Real.sqrt (24 * 2 * CT)) *
        (H * Real.sqrt (ell ‖a - c‖)) := by positivity
    have k7 : 0 ≤ 6 * A * Real.sqrt (‖a - c‖ * H) := by positivity
    nlinarith
  · -- far case
    obtain ⟨mab, bab⟩ := hA P h hh a b ha hb (Ne.symm hba)
    obtain ⟨mbc, bbc⟩ := hA P h hh b c hb hc hbc
    rw [norm_sub_rev] at bab bbc
    have hfar := far_case hA0 rfl hs0 hHs.le (by linarith) (by linarith) hba hbc mab mbc mac bab bbc bac
    refine hfar.trans (ENNReal.ofReal_le_ofReal ?_)
    have k6 : 0 ≤ (Real.sqrt (24 * 1 * CT) + Real.sqrt (24 * 2 * CT)) *
        (H * Real.sqrt (ell ‖a - c‖)) := by positivity
    have k7 : 0 ≤ (Real.sqrt (24 * 1 * CT) + Real.sqrt (24 * 2 * CT) + 6 * A) *
        Real.sqrt (‖a - c‖ * H) := by positivity
    nlinarith

/-- **G Lemma 5.2** (packet PG-L52; G (5.2), p. 15), the planned statement under the law `normLGFLaw d` of the pinned
LGF, with a nonnegative constant: for `a, b, c ∈ B̄_R`, `a ≠ c`, `s = |a - c|`, `H = dist(b, [a, c])`,
`‖L_ab + L_bc - L_ac‖_{L²} ≤ C √(s H) + C H √(log (e + 1/s))`. -/
theorem lemma52_triangle_nonneg (hd : 2 ≤ d) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b c : Rd d,
      a ∈ closedBall (0 : Rd d) R → b ∈ closedBall (0 : Rd d) R → c ∈ closedBall (0 : Rd d) R → a ≠ c →
      eLpNorm (fun g : DistRd d => segLenPairing g a b + segLenPairing g b c - segLenPairing g a c) 2
          (normLGFLaw d) ≤
        ENNReal.ofReal (C * Real.sqrt (‖a - c‖ * infDist b (segment ℝ a c)) +
          C * infDist b (segment ℝ a c) * Real.sqrt (Real.log (Real.exp 1 + 1 / ‖a - c‖))) := by
  obtain ⟨C, hC0, hC⟩ := lemma52_triangle_of hd R
  obtain ⟨hP, hN, -⟩ := normLGFLaw_spec_holds d hd
  exact ⟨C, hC0, fun a b c ha hb hc hac => hC (normLGFLaw d) id hN a b c ha hb hc hac⟩

/-- **G Lemma 5.2** (packet PG-L52), exactly the planned statement (PLAN-G §3, Layer D). -/
theorem lemma52_triangle (hd : 2 ≤ d) (R : ℝ) :
    ∃ C : ℝ, ∀ a b c : Rd d,
      a ∈ closedBall (0 : Rd d) R → b ∈ closedBall (0 : Rd d) R → c ∈ closedBall (0 : Rd d) R → a ≠ c →
      eLpNorm (fun g : DistRd d => segLenPairing g a b + segLenPairing g b c - segLenPairing g a c) 2
          (normLGFLaw d) ≤
        ENNReal.ofReal (C * Real.sqrt (‖a - c‖ * infDist b (segment ℝ a c)) +
          C * infDist b (segment ℝ a c) * Real.sqrt (Real.log (Real.exp 1 + 1 / ‖a - c‖))) := by
  obtain ⟨C, -, hC⟩ := lemma52_triangle_nonneg hd R
  exact ⟨C, hC⟩

end SmallParameterAllDim.G

#print axioms SmallParameterAllDim.G.lemma52_triangle
#print axioms SmallParameterAllDim.G.lemma52_triangle_nonneg
#print axioms SmallParameterAllDim.G.lemma52_triangle_of
#print axioms SmallParameterAllDim.G.Triangle.ae_segPairing_split
#print axioms SmallParameterAllDim.G.Triangle.exists_eLpNorm_segPairing_le
