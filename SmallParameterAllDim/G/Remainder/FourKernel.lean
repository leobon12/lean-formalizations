import HigherDimLQGContinuity.Concentration.PathMeasure
import HigherDimLFPP.Field.LogCov
import HigherDimLFPP.Upper.PolygonMeasure
import HigherDimLFPP.Paths.DistOn
import SmallGammaGeodesics.Variance.FourKernel
import Mathlib.Geometry.Euclidean.Inversion.Basic

/-!
# G: the deterministic four-kernel bound (4.6)–(4.8) on `ℝ^d` (packet PG-FK of PLAN-G)

Source: G (`source/transverse-geodesics-every-dimension-2026-10-26.pdf`), §4, (4.6)–(4.8) (the energy of the
geodesic occupation measure against the unit segment). Port of `SmallGammaGeodesics.lemma31`
(`SGG/Variance/Lemma31.lean`) and of its kernels (`SGG/Variance/{FourKernel,KernelBounds}.lean`) from `ℂ` to
`Rd d = EuclideanSpace ℝ (Fin d)`, every `d ≥ 1`:

* the planar cross-ratio identity is replaced by **Ptolemy's inequality**
  `EuclideanGeometry.mul_dist_le_mul_dist_add_mul_dist` (`fourKernel_le_log_cross`), which gives the same pointwise
  bound `Φ ≤ log(1 + r²/(|p-q||t-v|))` for `Φ = K(p,q) - K(p,v) - K(t,q) + K(t,v)`, `K = -log|·-·|`;
* the energy `‖μ - λ‖²` is HigherDimLFPP's `logCov μ λ μ λ` (`HDF/Field/LogCov.lean:59`): with
  `logCov μ ν μ' ν' = ∫K d(μ⊗μ') - ∫K d(μ⊗ν') - ∫K d(ν⊗μ') + ∫K d(ν⊗ν')`, the argument order
  `(pathMeasure η) (segMeasure 0 e₁) (pathMeasure η) (segMeasure 0 e₁)` is `∬ K d(μ-λ)^{⊗2}`;
* the one-dimensional integrals over `[0,1]²` (near band, far kernel, layer cake for `λ`) are reused verbatim from
  SmallGammaGeodesics (`integral_near_le`, `integral_far_le`, `integral_posLog_seg_le`), since
  `‖t e₁ - v e₁‖ = |t - v| = ‖(t : ℂ) - v‖`.

The planned statement uses the hypothesis `infDist (η t) [0, e₁] ≤ M` instead of the planar `maxDev`; the planar
step `|η t - t| ≤ 2(M + Δ) ≤ 1` used `maxDev ≤ 2/5`, which is not available for an arbitrary upper bound `M`. Here
`r := min (2(M + Δ)) 1` is used instead, with `‖η t - t e₁‖ ≤ 1` from Stewart's identity
`‖x - t e₁‖² = (1-t)‖x‖² + t‖x - e₁‖² - t(1-t)` (`norm_sub_smul_le_one`). The constant is `C₀ = 66`, as in the plane.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal Real

namespace SmallParameterAllDim.G

open HigherDimLFPP (Rd e₁ logCov)

/-- Lebesgue measure on `[0,1]`. -/
local notation "Leb01" => (volume.restrict (Icc (0 : ℝ) 1) : Measure ℝ)

/-- Lebesgue measure on `[0,1]²`. -/
local notation "Leb2" =>
  (Measure.prod (volume.restrict (Icc (0 : ℝ) 1)) (volume.restrict (Icc (0 : ℝ) 1)) :
    Measure (ℝ × ℝ))

namespace FourKernelRd

variable {d : ℕ}

/-! ## Occupation measures of paths `ℝ → ℝ^d` -/

/-- The occupation measure `P_* Leb|_{[0,1]}` of a path `P : ℝ → ℝ^d`. -/
def occ (P : ℝ → Rd d) : Measure (Rd d) := Measure.map P Leb01

instance isProbabilityMeasure_occ (P : ℝ → Rd d) : IsProbabilityMeasure (occ P) := by
  unfold occ
  infer_instance

/-- The unit segment parametrization `t ↦ t e₁`. -/
def segPar (d : ℕ) (t : ℝ) : Rd d := t • e₁ d

theorem measurable_segPar (d : ℕ) : Measurable (segPar d) := by
  unfold segPar
  fun_prop

theorem norm_segPar_sub (hd : 0 < d) (t v : ℝ) : ‖segPar d t - segPar d v‖ = ‖(t : ℂ) - (v : ℂ)‖ := by
  rw [segPar, segPar, ← sub_smul, norm_smul, HigherDimLFPP.norm_e₁ hd, mul_one, Real.norm_eq_abs,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

theorem pathMeasure_eq_occ (η : C(unitInterval, Rd d)) :
    HigherDimLQGContinuity.pathMeasure η = occ fun t => η (projIcc 0 1 zero_le_one t) :=
  rfl

theorem segMeasure_eq_occ (d : ℕ) : HigherDimLFPP.Upper.segMeasure 0 (e₁ d) = occ (segPar d) := by
  unfold HigherDimLFPP.Upper.segMeasure occ segPar
  congr 1
  funext s
  simp

/-- The occupation measure only depends on the path on `[0,1]`. -/
theorem occ_congr {P Q : ℝ → Rd d} (h : ∀ t ∈ Icc (0 : ℝ) 1, P t = Q t) : occ P = occ Q := by
  unfold occ
  exact Measure.map_congr ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ h))

theorem occ_prod_eq {f g : ℝ → Rd d} (hf : Measurable f) (hg : Measurable g) :
    (occ f).prod (occ g) = Measure.map (Prod.map f g) Leb2 :=
  Measure.map_prod_map _ _ hf hg

theorem integral_occ_prod {f g : ℝ → Rd d} (hf : Measurable f) (hg : Measurable g)
    {F : Rd d × Rd d → ℝ} (hF : Measurable F) :
    ∫ p, F p ∂((occ f).prod (occ g)) = ∫ q, F (f q.1, g q.2) ∂Leb2 := by
  rw [occ_prod_eq hf hg, integral_map (hf.prodMap hg).aemeasurable hF.aestronglyMeasurable]
  rfl

/-! ## Layer cake on `ℝ^d` -/

/-- Layer cake for the logarithmic singularity (port of `GaussianLQG.lintegral_posLog_div_le`). -/
theorem lintegral_posLog_div_le (ν : Measure (Rd d)) (z : Rd d) {ρ : ℝ} (hρ : 0 < ρ)
    {g : ℝ → ℝ≥0∞} (hg : ∀ t : ℝ, 0 < t → ν (ball z (ρ * Real.exp (-t))) ≤ g t) :
    ∫⁻ w, ENNReal.ofReal (log⁺ (ρ / ‖z - w‖)) ∂ν ≤ ∫⁻ t in Ioi 0, g t := by
  have hm : Measurable fun w : Rd d => log⁺ (ρ / ‖z - w‖) := by fun_prop
  rw [lintegral_eq_lintegral_meas_lt ν (ae_of_all _ fun w => Real.posLog_nonneg) hm.aemeasurable]
  refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
  have ht : 0 < t := ht
  refine (measure_mono fun w hw => ?_).trans (hg t ht)
  simp only [mem_ofPred_eq] at hw
  have h1 : t < Real.log (ρ / ‖z - w‖) := by
    rw [Real.posLog_apply] at hw
    rcases lt_max_iff.1 hw with h | h
    · linarith
    · exact h
  have hpos : 0 < ‖z - w‖ := by
    rcases (norm_nonneg (z - w)).lt_or_eq with h | h
    · exact h
    · rw [← h, div_zero, Real.log_zero] at h1
      linarith
  rw [Real.lt_log_iff_exp_lt (div_pos hρ hpos), lt_div_iff₀ hpos] at h1
  rw [mem_ball', dist_eq_norm, Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos t)]
  linarith [mul_comm (Real.exp t) ‖z - w‖]

/-- Layer cake with a two-regime ball bound `ν(B_u(z)) ≤ min{A u^s, c₁ u + K}` (port of
`SmallGammaGeodesics.lintegral_posLog_div_le_of_minBound`). -/
theorem lintegral_posLog_div_le_of_minBound (ν : Measure (Rd d)) [IsFiniteMeasure ν] (z : Rd d)
    {r A s c₁ K : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hA : 0 ≤ A) (hs : 0 < s) (hc₁ : 0 ≤ c₁)
    (hK : 0 ≤ K)
    (hb : ∀ u : ℝ, 0 < u → u ≤ 1 → (ν (ball z u)).toReal ≤ min (A * u ^ s) (c₁ * u + K)) :
    ∫⁻ w, ENNReal.ofReal (log⁺ (r / ‖z - w‖)) ∂ν ≤
      ENNReal.ofReal (c₁ * r) + ENNReal.ofReal (K / s * (1 + log⁺ A + log⁺ (1 / K))) := by
  have hrs : 0 ≤ A * r ^ s := mul_nonneg hA (Real.rpow_nonneg hr.le s)
  have hg : ∀ a : ℝ, 0 < a → ν (ball z (r * Real.exp (-a))) ≤
      ENNReal.ofReal (c₁ * r * Real.exp (-1 * a)) +
        ENNReal.ofReal (min K (A * r ^ s * Real.exp (-s * a))) := by
    intro a ha
    have hu : 0 < r * Real.exp (-a) := mul_pos hr (Real.exp_pos _)
    have hu1 : r * Real.exp (-a) ≤ 1 := by
      have he : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      calc r * Real.exp (-a) ≤ 1 * 1 := mul_le_mul hr1 he (Real.exp_pos _).le zero_le_one
        _ = 1 := one_mul 1
    have hpow : A * (r * Real.exp (-a)) ^ s = A * r ^ s * Real.exp (-s * a) := by
      rw [Real.mul_rpow hr.le (Real.exp_pos _).le, ← Real.exp_mul,
        show -a * s = -s * a by ring, mul_assoc]
    have h1 := hb _ hu hu1
    rw [hpow] at h1
    have hsplit : min (A * r ^ s * Real.exp (-s * a)) (c₁ * (r * Real.exp (-a)) + K) ≤
        c₁ * r * Real.exp (-1 * a) + min K (A * r ^ s * Real.exp (-s * a)) := by
      have hc : 0 ≤ c₁ * r * Real.exp (-1 * a) := by positivity
      have e : c₁ * (r * Real.exp (-a)) = c₁ * r * Real.exp (-1 * a) := by
        rw [neg_one_mul, mul_assoc]
      rw [e]
      rcases le_total K (A * r ^ s * Real.exp (-s * a)) with hk | hk
      · rw [min_eq_left hk]
        exact min_le_right _ _
      · rw [min_eq_right hk]
        linarith [min_le_left (A * r ^ s * Real.exp (-s * a)) (c₁ * r * Real.exp (-1 * a) + K)]
    calc ν (ball z (r * Real.exp (-a))) = ENNReal.ofReal (ν (ball z (r * Real.exp (-a)))).toReal :=
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (c₁ * r * Real.exp (-1 * a) + min K (A * r ^ s * Real.exp (-s * a))) :=
          ENNReal.ofReal_le_ofReal (h1.trans hsplit)
      _ ≤ _ := ENNReal.ofReal_add_le
  refine (lintegral_posLog_div_le ν z hr hg).trans ?_
  have hmeas : Measurable fun a : ℝ => ENNReal.ofReal (c₁ * r * Real.exp (-1 * a)) := by
    fun_prop
  rw [lintegral_add_left hmeas,
    GaussianLQG.lintegral_ofReal_mul_exp_Ioi (by positivity) one_pos, div_one]
  gcongr
  refine (SmallGammaGeodesics.lintegral_min_exp_le hK hrs hs).trans (ENNReal.ofReal_le_ofReal ?_)
  have hl := SmallGammaGeodesics.posLog_mul_rpow_div_le (A := A) (K := K) hr.le hr1 hs.le
  have hKs : 0 ≤ K / s := div_nonneg hK hs.le
  have : 1 + log⁺ (A * r ^ s / K) ≤ 1 + log⁺ A + log⁺ (1 / K) := by linarith
  exact mul_le_mul_of_nonneg_left this hKs

/-- Tonelli on `[0,1]²` with the layer cake: `∬ log⁺(r/|f t - g v|) dt dv ≤ c₁ r + (K/s)(…)` when the occupation
measure of `g` satisfies `ν_g(B_u(z)) ≤ min{A u^s, c₁ u + K}`. -/
theorem lintegral_posLog_occ_le {f g : ℝ → Rd d} (hf : Measurable f) (hg : Measurable g)
    {r A s c₁ K : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hA : 0 ≤ A) (hs : 0 < s) (hc₁ : 0 ≤ c₁)
    (hK : 0 ≤ K)
    (hb : ∀ z : Rd d, ∀ u : ℝ, 0 < u → u ≤ 1 →
      ((occ g) (ball z u)).toReal ≤ min (A * u ^ s) (c₁ * u + K)) :
    ∫⁻ q, ENNReal.ofReal (log⁺ (r / ‖f q.1 - g q.2‖)) ∂Leb2 ≤
      ENNReal.ofReal (c₁ * r) + ENNReal.ofReal (K / s * (1 + log⁺ A + log⁺ (1 / K))) := by
  have hFq : Measurable fun q : ℝ × ℝ => ENNReal.ofReal (log⁺ (r / ‖f q.1 - g q.2‖)) := by
    fun_prop
  rw [lintegral_prod _ hFq.aemeasurable]
  calc ∫⁻ t, ∫⁻ v, ENNReal.ofReal (log⁺ (r / ‖f t - g v‖)) ∂Leb01 ∂Leb01
      ≤ ∫⁻ _t, (ENNReal.ofReal (c₁ * r) +
          ENNReal.ofReal (K / s * (1 + log⁺ A + log⁺ (1 / K)))) ∂Leb01 := by
        refine lintegral_mono fun t => ?_
        have hm : Measurable fun w : Rd d => ENNReal.ofReal (log⁺ (r / ‖f t - w‖)) := by fun_prop
        have e : ∫⁻ v, ENNReal.ofReal (log⁺ (r / ‖f t - g v‖)) ∂Leb01 =
            ∫⁻ w, ENNReal.ofReal (log⁺ (r / ‖f t - w‖)) ∂(occ g) := by
          unfold occ
          rw [lintegral_map hm hg]
        rw [e]
        exact lintegral_posLog_div_le_of_minBound (occ g) (f t) hr hr1 hA hs hc₁ hK (hb (f t))
    _ = ENNReal.ofReal (c₁ * r) + ENNReal.ofReal (K / s * (1 + log⁺ A + log⁺ (1 / K))) := by
        rw [lintegral_const, measure_univ, mul_one]

/-- A ball bound `ν(B_u(z)) ≤ B u^α` (`0 < u ≤ 1`) in the two-regime form with `c₁ = 0`, `K = B`. -/
theorem minBound_of_ballBound {ν : Measure (Rd d)} {B α : ℝ} (hB : 0 ≤ B) (hα : 0 < α)
    (hb : ∀ z : Rd d, ∀ u : ℝ, 0 < u → u ≤ 1 → (ν (ball z u)).toReal ≤ B * u ^ α) :
    ∀ z : Rd d, ∀ u : ℝ, 0 < u → u ≤ 1 → (ν (ball z u)).toReal ≤ min (B * u ^ α) (0 * u + B) := by
  intro z u hu hu1
  have h1 : u ^ α ≤ 1 := Real.rpow_le_one hu.le hu1 hα.le
  have h2 : B * u ^ α ≤ 0 * u + B := by nlinarith
  rw [min_eq_left h2]
  exact hb z u hu hu1

/-- `-log|f t - g v|` is integrable on `[0,1]²` when `f, g` are bounded on `[0,1]` and the occupation measure of `g`
has a power ball bound. -/
theorem integrable_neg_log {f g : ℝ → Rd d} (hf : Measurable f) (hg : Measurable g) {R B α : ℝ}
    (hfR : ∀ t ∈ Icc (0 : ℝ) 1, ‖f t‖ ≤ R) (hgR : ∀ t ∈ Icc (0 : ℝ) 1, ‖g t‖ ≤ R) (hB : 0 ≤ B)
    (hα : 0 < α)
    (hb : ∀ z : Rd d, ∀ u : ℝ, 0 < u → u ≤ 1 → ((occ g) (ball z u)).toReal ≤ B * u ^ α) :
    Integrable (fun q : ℝ × ℝ => -Real.log ‖f q.1 - g q.2‖) Leb2 := by
  have hm1 : Measurable fun q : ℝ × ℝ => log⁺ (1 / ‖f q.1 - g q.2‖) := by fun_prop
  have hm2 : Measurable fun q : ℝ × ℝ => log⁺ ‖f q.1 - g q.2‖ := by fun_prop
  have i1 : Integrable (fun q : ℝ × ℝ => log⁺ (1 / ‖f q.1 - g q.2‖)) Leb2 := by
    have hnn : 0 ≤ᵐ[Leb2] fun q : ℝ × ℝ => log⁺ (1 / ‖f q.1 - g q.2‖) :=
      ae_of_all _ fun q => Real.posLog_nonneg
    refine ⟨hm1.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn).2 ?_⟩
    refine (lintegral_posLog_occ_le hf hg one_pos le_rfl hB hα le_rfl hB
      (minBound_of_ballBound hB hα hb)).trans_lt ?_
    exact ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩
  have i2 : Integrable (fun q : ℝ × ℝ => log⁺ ‖f q.1 - g q.2‖) Leb2 := by
    refine Integrable.of_bound hm2.aestronglyMeasurable (2 * R) ?_
    filter_upwards [GaussianLQG.ae_mem_Icc_prod] with q hq
    rw [Real.norm_of_nonneg Real.posLog_nonneg]
    refine (Real.posLog_le_abs _).trans ?_
    rw [abs_norm]
    calc ‖f q.1 - g q.2‖ ≤ ‖f q.1‖ + ‖g q.2‖ := norm_sub_le _ _
      _ ≤ 2 * R := by linarith [hfR q.1 hq.1, hgR q.2 hq.2]
  refine (i1.sub i2).congr (ae_of_all _ fun q => ?_)
  simp only [Pi.sub_apply]
  rw [GaussianLQG.neg_log_eq_posLog_sub_posLog]

/-- A finite measure with a power ball bound has no atoms. -/
theorem measure_singleton_eq_zero {ν : Measure (Rd d)} [IsFiniteMeasure ν] {B α : ℝ} (hα : 0 < α)
    (hb : ∀ z : Rd d, ∀ u : ℝ, 0 < u → u ≤ 1 → (ν (ball z u)).toReal ≤ B * u ^ α) (x : Rd d) :
    ν {x} = 0 := by
  have hle : ∀ u : ℝ, 0 < u → u ≤ 1 → (ν {x}).toReal ≤ B * u ^ α := fun u hu hu1 =>
    (ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (singleton_subset_iff.2 (mem_ball_self hu)))).trans (hb x u hu hu1)
  have hlim : Filter.Tendsto (fun u : ℝ => B * u ^ α) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have h0 : Filter.Tendsto (fun u : ℝ => u ^ α) (nhds 0) (nhds 0) := by
      have := Real.continuousAt_rpow_const 0 α (Or.inr hα.le)
      rwa [ContinuousAt, Real.zero_rpow hα.ne'] at this
    simpa using (h0.const_mul B).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ u in nhdsWithin (0 : ℝ) (Ioi 0), (ν {x}).toReal ≤ B * u ^ α := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with u hu
    exact hle u hu.1 hu.2.le
  have h0 : (ν {x}).toReal ≤ 0 := ge_of_tendsto hlim hev
  have := ENNReal.toReal_nonneg (a := ν {x})
  exact (ENNReal.toReal_eq_zero_iff _).1 (le_antisymm h0 this) |>.resolve_right (measure_ne_top _ _)

/-- Off-diagonal a.e. on `[0,1]²` when the occupation measure of `g` has no atoms. -/
theorem ae_ne {f g : ℝ → Rd d} (hf : Measurable f) (hg : Measurable g)
    (hatom : ∀ x : Rd d, occ g {x} = 0) : ∀ᵐ q ∂Leb2, f q.1 ≠ g q.2 := by
  rw [ae_iff]
  have hS : MeasurableSet {q : ℝ × ℝ | ¬ f q.1 ≠ g q.2} := by
    simp only [ne_eq, not_not]
    exact measurableSet_eq_fun (hf.comp measurable_fst) (hg.comp measurable_snd)
  rw [Measure.prod_apply hS]
  have e : ∀ t : ℝ, Leb01 (Prod.mk t ⁻¹' {q : ℝ × ℝ | ¬ f q.1 ≠ g q.2}) = occ g {f t} := by
    intro t
    unfold occ
    rw [Measure.map_apply hg (measurableSet_singleton _)]
    congr 1
    ext v
    simp [eq_comm]
  simp only [e, hatom, lintegral_zero]

/-- Ball bound for a co-Lipschitz path: `|t - t'| ≤ K |P t - P t'|` on `[0,1]` gives `ν_P(B_u(z)) ≤ 2Ku`. -/
theorem occ_ball_le_of_coLipschitz {P : ℝ → Rd d} (hP : Measurable P) {K : ℝ} (hK : 0 ≤ K)
    (hlow : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, |t - t'| ≤ K * ‖P t - P t'‖) (z : Rd d)
    {u : ℝ} (hu : 0 ≤ u) : ((occ P) (ball z u)).toReal ≤ 2 * K * u := by
  unfold occ
  rw [Measure.map_apply hP measurableSet_ball, Measure.restrict_apply (hP measurableSet_ball)]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  refine (Real.volume_le_diam _).trans (Metric.ediam_le_of_forall_dist_le fun t ht t' ht' => ?_)
  rw [Real.dist_eq]
  have h2 : ‖P t - P t'‖ ≤ 2 * u := by
    have a : dist (P t) z < u := ht.1
    have b : dist (P t') z < u := ht'.1
    rw [← dist_eq_norm]
    linarith [dist_triangle_right (P t) (P t') z]
  calc |t - t'| ≤ K * ‖P t - P t'‖ := hlow t ht.2 t' ht'.2
    _ ≤ K * (2 * u) := mul_le_mul_of_nonneg_left h2 hK
    _ = 2 * K * u := by ring

/-- `ν_λ(B_u(z)) ≤ 2u` for the unit segment. -/
theorem occ_segPar_ball_le (hd : 0 < d) (z : Rd d) {u : ℝ} (hu : 0 ≤ u) :
    ((occ (segPar d)) (ball z u)).toReal ≤ 2 * u := by
  have := occ_ball_le_of_coLipschitz (measurable_segPar d) zero_le_one
    (fun t _ t' _ => by
      rw [norm_segPar_sub hd, GaussianLQG.norm_ofReal_sub_ofReal, one_mul]) z hu
  linarith

/-! ## The pointwise four-kernel bound (Ptolemy) -/

/-- Ptolemy's inequality in the form `|p - v| |t - q| ≤ |p - q| |t - v| + |p - t| |q - v|`. -/
theorem ptolemy (p q t v : Rd d) :
    ‖p - v‖ * ‖t - q‖ ≤ ‖p - q‖ * ‖t - v‖ + ‖p - t‖ * ‖q - v‖ := by
  have h := EuclideanGeometry.mul_dist_le_mul_dist_add_mul_dist p q v t
  simp only [dist_eq_norm] at h
  rw [norm_sub_rev q t, norm_sub_rev v t] at h
  linarith [mul_comm ‖q - v‖ ‖p - t‖]

/-- `Φ ≤ log(1 + r²/(|p-q||t-v|))` (Ptolemy replaces the planar cross-ratio identity). -/
theorem fourKernel_le_log_cross {p q t v : Rd d} {r : ℝ} (hpq : p ≠ q) (hpv : p ≠ v) (htq : t ≠ q)
    (htv : t ≠ v) (hpt : ‖p - t‖ ≤ r) (hqv : ‖q - v‖ ≤ r) :
    -Real.log ‖p - q‖ - -Real.log ‖p - v‖ - -Real.log ‖t - q‖ + -Real.log ‖t - v‖ ≤
      Real.log (1 + r ^ 2 / (‖p - q‖ * ‖t - v‖)) := by
  have ha : 0 < ‖p - q‖ := norm_pos_iff.2 (sub_ne_zero.2 hpq)
  have hb : 0 < ‖p - v‖ := norm_pos_iff.2 (sub_ne_zero.2 hpv)
  have hc : 0 < ‖t - q‖ := norm_pos_iff.2 (sub_ne_zero.2 htq)
  have he : 0 < ‖t - v‖ := norm_pos_iff.2 (sub_ne_zero.2 htv)
  have hX : 0 < ‖p - q‖ * ‖t - v‖ := mul_pos ha he
  have hY : 0 < ‖p - v‖ * ‖t - q‖ := mul_pos hb hc
  have hYX : ‖p - v‖ * ‖t - q‖ ≤ ‖p - q‖ * ‖t - v‖ + r ^ 2 := by
    have hr0 : 0 ≤ r := (norm_nonneg _).trans hpt
    calc ‖p - v‖ * ‖t - q‖ ≤ ‖p - q‖ * ‖t - v‖ + ‖p - t‖ * ‖q - v‖ := ptolemy p q t v
      _ ≤ ‖p - q‖ * ‖t - v‖ + r * r := by gcongr
      _ = ‖p - q‖ * ‖t - v‖ + r ^ 2 := by ring
  have hlhs : -Real.log ‖p - q‖ - -Real.log ‖p - v‖ - -Real.log ‖t - q‖ + -Real.log ‖t - v‖ =
      Real.log (‖p - v‖ * ‖t - q‖) - Real.log (‖p - q‖ * ‖t - v‖) := by
    rw [Real.log_mul hb.ne' hc.ne', Real.log_mul ha.ne' he.ne']
    ring
  have hrhs : Real.log (1 + r ^ 2 / (‖p - q‖ * ‖t - v‖)) =
      Real.log (‖p - q‖ * ‖t - v‖ + r ^ 2) - Real.log (‖p - q‖ * ‖t - v‖) := by
    rw [← Real.log_div (by positivity) hX.ne']
    congr 1
    field_simp
  rw [hlhs, hrhs]
  have := Real.log_le_log hY hYX
  linarith

/-- **Pointwise four-kernel bound on `ℝ^d`** (port of `SmallGammaGeodesics.fourKernel_pointwise`). -/
theorem fourKernel_pointwise {p q t v : Rd d} {r : ℝ} (hr : 0 < r) (hpq : p ≠ q) (hpv : p ≠ v)
    (htq : t ≠ q) (htv : t ≠ v) (hpt : ‖p - t‖ ≤ r) (hqv : ‖q - v‖ ≤ r) :
    -Real.log ‖p - q‖ - -Real.log ‖p - v‖ - -Real.log ‖t - q‖ + -Real.log ‖t - v‖ ≤
      (if ‖t - v‖ ≤ 4 * r then 2 * Real.log 2 else 0) +
        17 / 8 * (r ^ 2 / (r ^ 2 + ‖t - v‖ ^ 2)) + log⁺ (r / ‖p - q‖) + log⁺ (r / ‖t - v‖) := by
  have ha : 0 < ‖p - q‖ := norm_pos_iff.2 (sub_ne_zero.2 hpq)
  have he : 0 < ‖t - v‖ := norm_pos_iff.2 (sub_ne_zero.2 htv)
  have hX : 0 < ‖p - q‖ * ‖t - v‖ := mul_pos ha he
  have hmain := fourKernel_le_log_cross hpq hpv htq htv hpt hqv
  have hP1 : 0 ≤ log⁺ (r / ‖p - q‖) := Real.posLog_nonneg
  have hP2 : 0 ≤ log⁺ (r / ‖t - v‖) := Real.posLog_nonneg
  have hF : 0 ≤ 17 / 8 * (r ^ 2 / (r ^ 2 + ‖t - v‖ ^ 2)) := by positivity
  split_ifs with hnear
  · have hprod : 1 + r ^ 2 / (‖p - q‖ * ‖t - v‖) ≤ (1 + r / ‖p - q‖) * (1 + r / ‖t - v‖) := by
      have e : (1 + r / ‖p - q‖) * (1 + r / ‖t - v‖) =
          1 + r ^ 2 / (‖p - q‖ * ‖t - v‖) + (r / ‖p - q‖ + r / ‖t - v‖) := by
        field_simp
        ring
      rw [e]
      have : 0 ≤ r / ‖p - q‖ + r / ‖t - v‖ := by positivity
      linarith
    have hlog : Real.log (1 + r ^ 2 / (‖p - q‖ * ‖t - v‖)) ≤
        Real.log (1 + r / ‖p - q‖) + Real.log (1 + r / ‖t - v‖) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      exact Real.log_le_log (by positivity) hprod
    have h1 := SmallGammaGeodesics.log_one_add_le_log_two_add_posLog (x := r / ‖p - q‖)
      (by positivity)
    have h2 := SmallGammaGeodesics.log_one_add_le_log_two_add_posLog (x := r / ‖t - v‖)
      (by positivity)
    linarith
  · push Not at hnear
    have hpq_ge : ‖t - v‖ / 2 ≤ ‖p - q‖ := by
      have tri : ‖t - v‖ ≤ ‖t - p‖ + ‖p - q‖ + ‖q - v‖ := by
        calc ‖t - v‖ ≤ ‖t - q‖ + ‖q - v‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ ‖t - p‖ + ‖p - q‖ + ‖q - v‖ := by
              gcongr
              exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      rw [norm_sub_rev t p] at tri
      linarith
    have hX2 : ‖t - v‖ ^ 2 / 2 ≤ ‖p - q‖ * ‖t - v‖ := by
      have := mul_le_mul_of_nonneg_right hpq_ge he.le
      nlinarith
    have hlog : Real.log (1 + r ^ 2 / (‖p - q‖ * ‖t - v‖)) ≤ r ^ 2 / (‖p - q‖ * ‖t - v‖) := by
      have := Real.log_le_sub_one_of_pos (x := 1 + r ^ 2 / (‖p - q‖ * ‖t - v‖)) (by positivity)
      linarith
    have hfar1 : r ^ 2 / (‖p - q‖ * ‖t - v‖) ≤ 2 * r ^ 2 / ‖t - v‖ ^ 2 := by
      rw [div_le_div_iff₀ hX (by positivity)]
      nlinarith
    have hfar2 : 2 * r ^ 2 / ‖t - v‖ ^ 2 ≤ 17 / 8 * (r ^ 2 / (r ^ 2 + ‖t - v‖ ^ 2)) := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have h16 : 16 * r ^ 2 ≤ ‖t - v‖ ^ 2 := by nlinarith
      nlinarith
    linarith

/-! ## The four-kernel lemma on `ℝ^d` -/

/-- `∬_{[0,1]²} log⁺(r/|P t - P v|) ≤ c₁ r + (c₂Δ/s)(1 + log⁺ A + log⁺(1/(c₂Δ)))` (port of
`SmallGammaGeodesics.integral_posLog_path_le`). -/
theorem integral_posLog_path_le {P : ℝ → Rd d} (hP : Measurable P) {r A s c₁ c₂ Δ : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1) (hA : 0 ≤ A) (hs : 0 < s) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hΔ : 0 ≤ Δ)
    (hball : ∀ z : Rd d, ∀ u : ℝ, 0 < u → u ≤ 1 →
      ((occ P) (ball z u)).toReal ≤ min (A * u ^ s) (c₁ * u + c₂ * Δ)) :
    Integrable (fun q : ℝ × ℝ => log⁺ (r / ‖P q.1 - P q.2‖)) Leb2 ∧
      ∫ q, log⁺ (r / ‖P q.1 - P q.2‖) ∂Leb2 ≤
        c₁ * r + c₂ * Δ / s * (1 + log⁺ A + log⁺ (1 / (c₂ * Δ))) := by
  have hm : Measurable fun q : ℝ × ℝ => log⁺ (r / ‖P q.1 - P q.2‖) := by fun_prop
  have hnn : 0 ≤ᵐ[Leb2] fun q : ℝ × ℝ => log⁺ (r / ‖P q.1 - P q.2‖) :=
    ae_of_all _ fun q => Real.posLog_nonneg
  have hlin := lintegral_posLog_occ_le hP hP hr hr1 hA hs hc₁ (mul_nonneg hc₂ hΔ) hball
  have hX : 0 ≤ c₂ * Δ / s * (1 + log⁺ A + log⁺ (1 / (c₂ * Δ))) := by
    have : 0 ≤ 1 + log⁺ A + log⁺ (1 / (c₂ * Δ)) := by
      linarith [Real.posLog_nonneg (x := A), Real.posLog_nonneg (x := 1 / (c₂ * Δ))]
    exact mul_nonneg (div_nonneg (mul_nonneg hc₂ hΔ) hs.le) this
  have hfin : ENNReal.ofReal (c₁ * r) +
      ENNReal.ofReal (c₂ * Δ / s * (1 + log⁺ A + log⁺ (1 / (c₂ * Δ)))) < ∞ :=
    ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩
  refine ⟨⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn).2 (hlin.trans_lt hfin)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hm.aestronglyMeasurable]
  calc (∫⁻ q, ENNReal.ofReal (log⁺ (r / ‖P q.1 - P q.2‖)) ∂Leb2).toReal
      ≤ (ENNReal.ofReal (c₁ * r) +
          ENNReal.ofReal (c₂ * Δ / s * (1 + log⁺ A + log⁺ (1 / (c₂ * Δ))))).toReal :=
        ENNReal.toReal_mono hfin.ne hlin
    _ = c₁ * r + c₂ * Δ / s * (1 + log⁺ A + log⁺ (1 / (c₂ * Δ))) := by
        rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hX]

theorem norm_segPar_le_one (hd : 0 < d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖segPar d t‖ ≤ 1 := by
  rw [segPar, norm_smul, HigherDimLFPP.norm_e₁ hd, mul_one, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact ht.2

/-- **Four-kernel lemma on `ℝ^d`** (port of `SmallGammaGeodesics.energyDistSq_pathMeasure_le`, Ptolemy for the
cross-ratio identity). Let `P : ℝ → ℝ^d` be measurable with `|P(t) - t e₁| ≤ r ≤ 1` on `[0,1]`, and let
`μ = P_* Leb|_{[0,1]}` satisfy `μ(B_u(z)) ≤ min{A u^s, c₁ u + c₂ Δ}` for `0 < u ≤ 1`. Then, with `λ` the uniform
measure on `[0, e₁]`, `∬ log|x-y|⁻¹ (μ-λ)^{⊗2} ≤ (2 + 16 log 2 + 17π/8 + c₁) r + (c₂Δ/s)(1 + log⁺ A + log⁺(1/(c₂Δ)))`. -/
theorem logCov_occ_le (hd : 0 < d) {P : ℝ → Rd d} (hP : Measurable P) {r A s c₁ c₂ Δ : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hA : 0 ≤ A) (hs : 0 < s) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hΔ : 0 ≤ Δ)
    (hdisp : ∀ t ∈ Icc (0 : ℝ) 1, ‖P t - segPar d t‖ ≤ r)
    (hball : ∀ z : Rd d, ∀ u : ℝ, 0 < u → u ≤ 1 →
      ((occ P) (ball z u)).toReal ≤ min (A * u ^ s) (c₁ * u + c₂ * Δ)) :
    logCov (occ P) (occ (segPar d)) (occ P) (occ (segPar d)) ≤
      (2 + 16 * Real.log 2 + 17 / 8 * π + c₁) * r +
        c₂ * Δ / s * (1 + log⁺ A + log⁺ (1 / (c₂ * Δ))) := by
  set L := segPar d with hLdef
  have hL : Measurable L := measurable_segPar d
  have hLR : ∀ t ∈ Icc (0 : ℝ) 1, ‖L t‖ ≤ 2 := fun t ht => by
    linarith [norm_segPar_le_one hd ht]
  have hPR : ∀ t ∈ Icc (0 : ℝ) 1, ‖P t‖ ≤ 2 := fun t ht => by
    have h1 := hdisp t ht
    have h2 := norm_segPar_le_one hd ht
    have h3 := norm_sub_norm_le (P t) (L t)
    linarith
  have hbP : ∀ z : Rd d, ∀ u : ℝ, 0 < u → u ≤ 1 → ((occ P) (ball z u)).toReal ≤ A * u ^ s :=
    fun z u hu hu1 => (hball z u hu hu1).trans (min_le_left _ _)
  have hbL : ∀ z : Rd d, ∀ u : ℝ, 0 < u → u ≤ 1 → ((occ L) (ball z u)).toReal ≤ 2 * u ^ (1 : ℝ) :=
    fun z u hu _ => by
      rw [Real.rpow_one]
      exact occ_segPar_ball_le hd z hu.le
  have hatP : ∀ x : Rd d, occ P {x} = 0 := measure_singleton_eq_zero hs hbP
  have hatL : ∀ x : Rd d, occ L {x} = 0 := measure_singleton_eq_zero one_pos hbL
  have i11 := integrable_neg_log hP hP hPR hPR hA hs hbP
  have i12 := integrable_neg_log hP hL hPR hLR (by norm_num : (0 : ℝ) ≤ 2) one_pos hbL
  have i21 := integrable_neg_log hL hP hLR hPR hA hs hbP
  have i22 := integrable_neg_log hL hL hLR hLR (by norm_num : (0 : ℝ) ≤ 2) one_pos hbL
  have hK : Measurable fun p : Rd d × Rd d => -Real.log ‖p.1 - p.2‖ := by fun_prop
  have I11 : ∫ p, -Real.log ‖p.1 - p.2‖ ∂((occ P).prod (occ P)) =
      ∫ q, -Real.log ‖P q.1 - P q.2‖ ∂Leb2 := integral_occ_prod hP hP hK
  have I12 : ∫ p, -Real.log ‖p.1 - p.2‖ ∂((occ P).prod (occ L)) =
      ∫ q, -Real.log ‖P q.1 - L q.2‖ ∂Leb2 := integral_occ_prod hP hL hK
  have I21 : ∫ p, -Real.log ‖p.1 - p.2‖ ∂((occ L).prod (occ P)) =
      ∫ q, -Real.log ‖L q.1 - P q.2‖ ∂Leb2 := integral_occ_prod hL hP hK
  have I22 : ∫ p, -Real.log ‖p.1 - p.2‖ ∂((occ L).prod (occ L)) =
      ∫ q, -Real.log ‖L q.1 - L q.2‖ ∂Leb2 := integral_occ_prod hL hL hK
  have i112 : Integrable (fun q : ℝ × ℝ => -Real.log ‖P q.1 - P q.2‖ -
      -Real.log ‖P q.1 - L q.2‖) Leb2 := i11.sub i12
  have i1123 : Integrable (fun q : ℝ × ℝ => -Real.log ‖P q.1 - P q.2‖ -
      -Real.log ‖P q.1 - L q.2‖ - -Real.log ‖L q.1 - P q.2‖) Leb2 := i112.sub i21
  have hΦ : logCov (occ P) (occ L) (occ P) (occ L) =
      ∫ q, (-Real.log ‖P q.1 - P q.2‖ - -Real.log ‖P q.1 - L q.2‖ -
        -Real.log ‖L q.1 - P q.2‖ + -Real.log ‖L q.1 - L q.2‖) ∂Leb2 := by
    unfold logCov
    rw [I11, I12, I21, I22, ← integral_sub i11 i12, ← integral_sub i112 i21,
      ← integral_add i1123 i22]
  have hΦint := i1123.add i22
  obtain ⟨i1, J1⟩ := SmallGammaGeodesics.integral_near_le hr.le
  obtain ⟨i2, J2⟩ := SmallGammaGeodesics.integral_far_le hr
  obtain ⟨i3, J3⟩ := integral_posLog_path_le hP hr hr1 hA hs hc₁ hc₂ hΔ hball
  obtain ⟨i4, J4⟩ := SmallGammaGeodesics.integral_posLog_seg_le hr hr1
  have hae : ∀ᵐ q ∂Leb2,
      -Real.log ‖P q.1 - P q.2‖ - -Real.log ‖P q.1 - L q.2‖ - -Real.log ‖L q.1 - P q.2‖ +
          -Real.log ‖L q.1 - L q.2‖ ≤
        (if ‖(q.1 : ℂ) - q.2‖ ≤ 4 * r then 2 * Real.log 2 else 0) +
          17 / 8 * (r ^ 2 / (r ^ 2 + ‖(q.1 : ℂ) - q.2‖ ^ 2)) + log⁺ (r / ‖P q.1 - P q.2‖) +
            log⁺ (r / ‖(q.1 : ℂ) - q.2‖) := by
    filter_upwards [GaussianLQG.ae_mem_Icc_prod, ae_ne hP hP hatP, ae_ne hP hL hatL,
      ae_ne hL hP hatP, ae_ne hL hL hatL] with q hq h1 h2 h3 h4
    have := fourKernel_pointwise hr h1 h2 h3 h4 (hdisp q.1 hq.1) (hdisp q.2 hq.2)
    rw [hLdef, norm_segPar_sub hd] at this ⊢
    exact this
  have i12' : Integrable (fun q : ℝ × ℝ =>
      (if ‖(q.1 : ℂ) - q.2‖ ≤ 4 * r then 2 * Real.log 2 else 0) +
        17 / 8 * (r ^ 2 / (r ^ 2 + ‖(q.1 : ℂ) - q.2‖ ^ 2))) Leb2 := i1.add i2
  have i123 : Integrable (fun q : ℝ × ℝ =>
      (if ‖(q.1 : ℂ) - q.2‖ ≤ 4 * r then 2 * Real.log 2 else 0) +
        17 / 8 * (r ^ 2 / (r ^ 2 + ‖(q.1 : ℂ) - q.2‖ ^ 2)) + log⁺ (r / ‖P q.1 - P q.2‖)) Leb2 :=
    i12'.add i3
  rw [hΦ]
  calc ∫ q, (-Real.log ‖P q.1 - P q.2‖ - -Real.log ‖P q.1 - L q.2‖ -
          -Real.log ‖L q.1 - P q.2‖ + -Real.log ‖L q.1 - L q.2‖) ∂Leb2
      ≤ ∫ q, ((if ‖(q.1 : ℂ) - q.2‖ ≤ 4 * r then 2 * Real.log 2 else 0) +
          17 / 8 * (r ^ 2 / (r ^ 2 + ‖(q.1 : ℂ) - q.2‖ ^ 2)) + log⁺ (r / ‖P q.1 - P q.2‖) +
            log⁺ (r / ‖(q.1 : ℂ) - q.2‖)) ∂Leb2 :=
        integral_mono_ae hΦint (i123.add i4) hae
    _ = (∫ q, (if ‖(q.1 : ℂ) - q.2‖ ≤ 4 * r then 2 * Real.log 2 else 0) ∂Leb2) +
          (∫ q, 17 / 8 * (r ^ 2 / (r ^ 2 + ‖(q.1 : ℂ) - q.2‖ ^ 2)) ∂Leb2) +
          (∫ q, log⁺ (r / ‖P q.1 - P q.2‖) ∂Leb2) +
          ∫ q, log⁺ (r / ‖(q.1 : ℂ) - q.2‖) ∂Leb2 := by
        rw [integral_add i123 i4, integral_add i12' i3, integral_add i1 i2]
    _ ≤ 16 * Real.log 2 * r + 17 / 8 * π * r +
          (c₁ * r + c₂ * Δ / s * (1 + log⁺ A + log⁺ (1 / (c₂ * Δ)))) + 2 * r := by
        gcongr
    _ = (2 + 16 * Real.log 2 + 17 / 8 * π + c₁) * r +
          c₂ * Δ / s * (1 + log⁺ A + log⁺ (1 / (c₂ * Δ))) := by ring

/-! ## Approximate constant-speed geodesics on `ℝ^d` -/

/-- The standing hypotheses of Lemma 3.1′ on `ℝ^d`: `D` is any function with additive Euclidean error at most
`Δ ∈ [0, 1/100]` on `B̄₃(0)`, and `η` is a constant-speed `D`-geodesic from `0` to `e₁` (`‖e₁‖ = 1`). -/
structure AGHyp (D : Rd d × Rd d → ℝ) (η : C(unitInterval, Rd d)) (Δ : ℝ) : Prop where
  unit : ‖e₁ d‖ = 1
  nonneg : 0 ≤ Δ
  le : Δ ≤ 1 / 100
  err : ∀ z w : Rd d, ‖z‖ ≤ 3 → ‖w‖ ≤ 3 → |D (z, w) - ‖z - w‖| ≤ Δ
  zero : η 0 = 0
  one : η 1 = e₁ d
  geod : ∀ s t : unitInterval, D (η s, η t) = |(t : ℝ) - s| * D (0, e₁ d)

namespace AGHyp

variable {D : Rd d × Rd d → ℝ} {η : C(unitInterval, Rd d)} {Δ : ℝ}

theorem norm_e₁_le_three (h : AGHyp D η Δ) : ‖e₁ d‖ ≤ 3 := by
  rw [h.unit]
  norm_num

theorem abs_d01_sub_one_le (h : AGHyp D η Δ) : |D (0, e₁ d) - 1| ≤ Δ := by
  have h1 := h.err 0 (e₁ d) (by simp) h.norm_e₁_le_three
  rwa [zero_sub, norm_neg, h.unit] at h1

theorem d01_le (h : AGHyp D η Δ) : D (0, e₁ d) ≤ 1 + Δ := by
  have := (abs_le.1 h.abs_d01_sub_one_le).2
  linarith

theorem le_d01 (h : AGHyp D η Δ) : 1 - Δ ≤ D (0, e₁ d) := by
  have := (abs_le.1 h.abs_d01_sub_one_le).1
  linarith

theorem d_zero_eq (h : AGHyp D η Δ) (t : unitInterval) : D (0, η t) = t * D (0, e₁ d) := by
  have h1 := h.geod 0 t
  rwa [h.zero, Set.Icc.coe_zero, sub_zero, abs_of_nonneg t.2.1] at h1

theorem d_one_eq (h : AGHyp D η Δ) (t : unitInterval) :
    D (η t, e₁ d) = (1 - t) * D (0, e₁ d) := by
  have h1 := h.geod t 1
  rwa [h.one, Set.Icc.coe_one, abs_of_nonneg (sub_nonneg.2 t.2.2)] at h1

/-- `|η t| < 2`: a first visit of the sphere `|z| = 2` would cost more than `D(0, e₁)`. -/
theorem norm_lt_two (h : AGHyp D η Δ) (t : unitInterval) : ‖η t‖ < 2 := by
  by_contra hcon
  have hcon : 2 ≤ ‖η t‖ := le_of_not_gt hcon
  have hcont : Continuous fun s : unitInterval => ‖η s‖ := continuous_norm.comp η.continuous
  have h2mem : (2 : ℝ) ∈ Icc ‖η 0‖ ‖η t‖ := ⟨by rw [h.zero, norm_zero]; norm_num, hcon⟩
  obtain ⟨τ, hτ⟩ := intermediate_value_univ 0 t hcont h2mem
  simp only at hτ
  have hτ3 : ‖η τ‖ ≤ 3 := by rw [hτ]; norm_num
  have e1 := h.err 0 (η τ) (by simp) hτ3
  have e2 := h.err (η τ) (e₁ d) hτ3 h.norm_e₁_le_three
  have n1 : ‖(0 : Rd d) - η τ‖ = 2 := by rw [zero_sub, norm_neg, hτ]
  have n2 : 1 ≤ ‖η τ - e₁ d‖ := by
    have := norm_sub_norm_le (η τ) (e₁ d)
    rw [hτ, h.unit] at this
    linarith
  rw [n1] at e1
  have hsum : D (0, η τ) + D (η τ, e₁ d) = D (0, e₁ d) := by
    rw [h.d_zero_eq τ, h.d_one_eq τ]
    ring
  linarith [(abs_le.1 e1).1, (abs_le.1 e2).1, h.d01_le, h.le]

theorem norm_le_three (h : AGHyp D η Δ) (t : unitInterval) : ‖η t‖ ≤ 3 :=
  (h.norm_lt_two t).le.trans (by norm_num)

theorem abs_mul_d01_sub_le (h : AGHyp D η Δ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |t * D (0, e₁ d) - t| ≤ Δ := by
  rw [show t * D (0, e₁ d) - t = t * (D (0, e₁ d) - 1) by ring, abs_mul, abs_of_nonneg ht0]
  calc t * |D (0, e₁ d) - 1| ≤ 1 * Δ :=
        mul_le_mul ht1 h.abs_d01_sub_one_le (abs_nonneg _) zero_le_one
    _ = Δ := one_mul Δ

/-- `||η t| - t| ≤ 2Δ`. -/
theorem abs_norm_sub_le (h : AGHyp D η Δ) (t : unitInterval) : |‖η t‖ - t| ≤ 2 * Δ := by
  have e := h.err 0 (η t) (by simp) (h.norm_le_three t)
  rw [zero_sub, norm_neg, h.d_zero_eq t] at e
  have e2 := h.abs_mul_d01_sub_le t.2.1 t.2.2
  calc |‖η t‖ - t| = |(‖η t‖ - t * D (0, e₁ d)) + (t * D (0, e₁ d) - t)| := by ring_nf
    _ ≤ |‖η t‖ - t * D (0, e₁ d)| + |t * D (0, e₁ d) - t| := abs_add_le _ _
    _ ≤ Δ + Δ := by rw [abs_sub_comm]; exact add_le_add e e2
    _ = 2 * Δ := by ring

/-- `||η t - e₁| - (1 - t)| ≤ 2Δ`. -/
theorem abs_norm_sub_e₁_sub_le (h : AGHyp D η Δ) (t : unitInterval) :
    |‖η t - e₁ d‖ - (1 - t)| ≤ 2 * Δ := by
  have e := h.err (η t) (e₁ d) (h.norm_le_three t) h.norm_e₁_le_three
  rw [h.d_one_eq t] at e
  have e2 := h.abs_mul_d01_sub_le (sub_nonneg.2 t.2.2) (by linarith [t.2.1] : 1 - (t : ℝ) ≤ 1)
  calc |‖η t - e₁ d‖ - (1 - t)|
      = |(‖η t - e₁ d‖ - (1 - t) * D (0, e₁ d)) + ((1 - t) * D (0, e₁ d) - (1 - t))| := by
        ring_nf
    _ ≤ |‖η t - e₁ d‖ - (1 - t) * D (0, e₁ d)| + |(1 - t) * D (0, e₁ d) - (1 - t)| :=
        abs_add_le _ _
    _ ≤ Δ + Δ := by rw [abs_sub_comm]; exact add_le_add e e2
    _ = 2 * Δ := by ring

/-- `|η t - t e₁| ≤ 2(M + Δ)` whenever `dist(η t, [0, e₁]) ≤ M`. -/
theorem norm_sub_smul_le_two_mul (h : AGHyp D η Δ) {M : ℝ}
    (hM : ∀ t : unitInterval, infDist (η t) (segment ℝ 0 (e₁ d)) ≤ M) (t : unitInterval) :
    ‖η t - (t : ℝ) • e₁ d‖ ≤ 2 * (M + Δ) := by
  have key : ∀ w ∈ segment ℝ (0 : Rd d) (e₁ d),
      ‖η t - (t : ℝ) • e₁ d‖ ≤ 2 * dist (η t) w + 2 * Δ := by
    intro w hw
    rw [segment_eq_image] at hw
    obtain ⟨a, ha, rfl⟩ := hw
    simp only [smul_zero, zero_add]
    have h1 : ‖η t - (t : ℝ) • e₁ d‖ ≤ ‖η t - a • e₁ d‖ + |a - t| := by
      calc ‖η t - (t : ℝ) • e₁ d‖ ≤ ‖η t - a • e₁ d‖ + ‖a • e₁ d - (t : ℝ) • e₁ d‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = ‖η t - a • e₁ d‖ + |a - t| := by
            rw [← sub_smul, norm_smul, h.unit, mul_one, Real.norm_eq_abs]
    have h2 : |a - t| ≤ ‖η t - a • e₁ d‖ + 2 * Δ := by
      have e1 : |a - ‖η t‖| ≤ ‖η t - a • e₁ d‖ := by
        have := abs_norm_sub_norm_le (a • e₁ d) (η t)
        rwa [norm_smul, h.unit, mul_one, Real.norm_eq_abs, abs_of_nonneg ha.1,
          norm_sub_rev] at this
      have e2 := h.abs_norm_sub_le t
      calc |a - t| = |(a - ‖η t‖) + (‖η t‖ - t)| := by ring_nf
        _ ≤ |a - ‖η t‖| + |‖η t‖ - t| := abs_add_le _ _
        _ ≤ ‖η t - a • e₁ d‖ + 2 * Δ := add_le_add e1 e2
    rw [dist_eq_norm]
    linarith
  by_contra hcon
  have hcon : 2 * (M + Δ) < ‖η t - (t : ℝ) • e₁ d‖ := lt_of_not_ge hcon
  have hlt : infDist (η t) (segment ℝ (0 : Rd d) (e₁ d)) < (‖η t - (t : ℝ) • e₁ d‖ - 2 * Δ) / 2 := by
    have := hM t
    linarith
  obtain ⟨w, hw, hwd⟩ := (infDist_lt_iff ⟨0, left_mem_segment ℝ 0 (e₁ d)⟩).1 hlt
  have := key w hw
  linarith

/-- Stewart's identity `‖x - t e‖² = (1-t)‖x‖² + t‖x - e‖² - t(1-t)` for `‖e‖ = 1`. -/
theorem stewart {x e : Rd d} (he : ‖e‖ = 1) (t : ℝ) :
    ‖x - t • e‖ ^ 2 = (1 - t) * ‖x‖ ^ 2 + t * ‖x - e‖ ^ 2 - t * (1 - t) := by
  rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right, norm_smul, he, Real.norm_eq_abs,
    mul_one, sq_abs]
  ring

/-- `|η t - t e₁| ≤ 1` (in fact `≤ √(2Δ + 4Δ²)`), by Stewart's identity. -/
theorem norm_sub_smul_le_one (h : AGHyp D η Δ) (t : unitInterval) :
    ‖η t - (t : ℝ) • e₁ d‖ ≤ 1 := by
  have hst := stewart (x := η t) h.unit (t : ℝ)
  have ha := abs_le.1 (h.abs_norm_sub_le t)
  have hb := abs_le.1 (h.abs_norm_sub_e₁_sub_le t)
  have ht0 : (0 : ℝ) ≤ t := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have hΔ0 := h.nonneg
  have hΔ1 := h.le
  have hA2 : ‖η t‖ ^ 2 ≤ ((t : ℝ) + 2 * Δ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
  have hB2 : ‖η t - e₁ d‖ ^ 2 ≤ (1 - (t : ℝ) + 2 * Δ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
  have hA3 : (1 - (t : ℝ)) * ‖η t‖ ^ 2 ≤ (1 - (t : ℝ)) * ((t : ℝ) + 2 * Δ) ^ 2 :=
    mul_le_mul_of_nonneg_left hA2 (by linarith)
  have hB3 : (t : ℝ) * ‖η t - e₁ d‖ ^ 2 ≤ (t : ℝ) * (1 - (t : ℝ) + 2 * Δ) ^ 2 :=
    mul_le_mul_of_nonneg_left hB2 ht0
  have hpoly : (1 - (t : ℝ)) * ((t : ℝ) + 2 * Δ) ^ 2 + (t : ℝ) * (1 - (t : ℝ) + 2 * Δ) ^ 2 -
      (t : ℝ) * (1 - t) ≤ 1 := by
    have e : (1 - (t : ℝ)) * ((t : ℝ) + 2 * Δ) ^ 2 + (t : ℝ) * (1 - (t : ℝ) + 2 * Δ) ^ 2 -
        (t : ℝ) * (1 - t) = 8 * ((t : ℝ) * (1 - t)) * Δ + 4 * Δ ^ 2 := by ring
    have h1 : (t : ℝ) * (1 - t) ≤ 1 := by nlinarith
    have h2 : 0 ≤ (t : ℝ) * (1 - t) := mul_nonneg ht0 (by linarith)
    rw [e]
    nlinarith
  have hsq : ‖η t - (t : ℝ) • e₁ d‖ ^ 2 ≤ 1 := by linarith
  nlinarith [norm_nonneg (η t - (t : ℝ) • e₁ d)]

/-- First/last visit (no metric needed): `ν_η(F) ≤ tmax - tmin`. -/
theorem pathMeasure_toReal_le_of_isLeast_isGreatest (η : C(unitInterval, Rd d)) {F : Set (Rd d)}
    (hF : IsClosed F) {tmin tmax : unitInterval} (hmin : IsLeast (η ⁻¹' F) tmin)
    (hmax : IsGreatest (η ⁻¹' F) tmax) :
    (HigherDimLQGContinuity.pathMeasure η F).toReal ≤ (tmax : ℝ) - tmin := by
  have hle : (tmin : ℝ) ≤ tmax := hmin.2 hmax.1
  refine ENNReal.toReal_le_of_le_ofReal (sub_nonneg.2 hle) ?_
  rw [HigherDimLQGContinuity.pathMeasure_apply η hF.measurableSet, ← Real.volume_Icc]
  refine measure_mono fun t ht => ?_
  obtain ⟨htF, ht01⟩ := ht
  have hmem : (⟨t, ht01⟩ : unitInterval) ∈ η ⁻¹' F := by
    simpa only [mem_preimage, projIcc_of_mem _ ht01] using htF
  exact ⟨Subtype.coe_le_coe.2 (hmin.2 hmem), Subtype.coe_le_coe.2 (hmax.2 hmem)⟩

/-- First/last visit: `ν_η(B_u(z)) ≤ (2u + Δ)/(1 - Δ) ≤ 3u + 2Δ`. -/
theorem pathMeasure_ball_le (h : AGHyp D η Δ) (z : Rd d) {u : ℝ} (hu : 0 < u) :
    (HigherDimLQGContinuity.pathMeasure η (ball z u)).toReal ≤ 3 * u + 2 * Δ := by
  have hmono : (HigherDimLQGContinuity.pathMeasure η (ball z u)).toReal ≤
      (HigherDimLQGContinuity.pathMeasure η (closedBall z u)).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ball_subset_closedBall)
  by_cases hne : (closedBall z u ∩ range η).Nonempty
  · obtain ⟨tmin, tmax, hmin, hmax⟩ :=
      HigherDimLQGContinuity.exists_isLeast_isGreatest_preimage_path η isClosed_closedBall hne
    have hle := pathMeasure_toReal_le_of_isLeast_isGreatest η isClosed_closedBall hmin hmax
    have hlt : (tmin : ℝ) ≤ tmax := hmin.2 hmax.1
    have hgeo := h.geod tmin tmax
    rw [abs_of_nonneg (sub_nonneg.2 hlt)] at hgeo
    have herr := h.err (η tmin) (η tmax) (h.norm_le_three tmin) (h.norm_le_three tmax)
    have hdist : ‖η tmin - η tmax‖ ≤ 2 * u := by
      have h1 : dist (η tmin) z ≤ u := hmin.1
      have h2 : dist (η tmax) z ≤ u := hmax.1
      rw [← dist_eq_norm]
      linarith [dist_triangle_right (η tmin) (η tmax) z]
    have hx0 : 0 ≤ (tmax : ℝ) - tmin := sub_nonneg.2 hlt
    have hx1 : (tmax : ℝ) - tmin ≤ 1 := by linarith [tmax.2.2, tmin.2.1]
    have h3 : ((tmax : ℝ) - tmin) * D (0, e₁ d) ≤ 2 * u + Δ := by
      rw [← hgeo]
      linarith [(abs_le.1 herr).2]
    have h4 : ((tmax : ℝ) - tmin) * (1 - Δ) ≤ ((tmax : ℝ) - tmin) * D (0, e₁ d) :=
      mul_le_mul_of_nonneg_left h.le_d01 hx0
    have h5 : ((tmax : ℝ) - tmin) * Δ ≤ 1 * Δ := mul_le_mul_of_nonneg_right hx1 h.nonneg
    have h6 := h.le
    calc (HigherDimLQGContinuity.pathMeasure η (ball z u)).toReal ≤ (tmax : ℝ) - tmin :=
          hmono.trans hle
      _ ≤ 3 * u + 2 * Δ := by nlinarith
  · have h0 : HigherDimLQGContinuity.pathMeasure η (closedBall z u) = 0 :=
      measure_mono_null (fun x hx hxr => hne ⟨x, hx, hxr⟩)
        (HigherDimLQGContinuity.pathMeasure_compl_range η)
    rw [h0, ENNReal.toReal_zero] at hmono
    linarith [h.nonneg]

end AGHyp

/-- `log⁺ A = log (max 1 A)` for `A ≥ 0`. -/
theorem posLog_eq_log_max_one {A : ℝ} (hA : 0 ≤ A) : log⁺ A = Real.log (max 1 A) := by
  rcases le_total A 1 with h | h
  · rw [max_eq_left h, Real.log_one, Real.posLog_eq_zero_iff, abs_of_nonneg hA]
    exact h
  · rw [max_eq_right h, Real.posLog_eq_log (by rw [abs_of_nonneg hA]; exact h)]

/-- `log⁺(1/(2Δ)) ≤ |log Δ|` for `0 ≤ Δ ≤ 1` (copy of `SmallGammaGeodesics.posLog_one_div_two_mul_le`,
`SGG/Variance/Lemma31.lean`, to avoid importing that module). -/
theorem posLog_one_div_two_mul_le {Δ : ℝ} (hΔ0 : 0 ≤ Δ) :
    log⁺ (1 / (2 * Δ)) ≤ |Real.log Δ| := by
  rcases hΔ0.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero, div_zero, Real.posLog_zero]
    exact abs_nonneg _
  rw [Real.posLog_apply]
  refine max_le (abs_nonneg _) ?_
  calc Real.log (1 / (2 * Δ)) ≤ Real.log (1 / Δ) :=
        Real.log_le_log (by positivity) (one_div_le_one_div_of_le hpos (by linarith))
    _ = -Real.log Δ := by rw [one_div, Real.log_inv]
    _ ≤ |Real.log Δ| := neg_le_abs _

/-- `2 + 16 log 2 + 17π/8 + 3 ≤ 33` (copy of `SmallGammaGeodesics.lemma31_const_le`). -/
theorem lemma31_const_le : 2 + 16 * Real.log 2 + 17 / 8 * π + 3 ≤ 33 := by
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := 2) (by norm_num)
    linarith
  linarith [Real.pi_le_four]

end FourKernelRd

open FourKernelRd in
/-- **Lemma 3.1′ on `ℝ^d`, every `d ≥ 1`** (G (4.6)–(4.8); port of `SmallGammaGeodesics.lemma31`, constant
`C₀ = 66`). Deterministic: `D` is any function (no metric axiom is used) with additive Euclidean error `Δ ≤ 1/100`
on `B̄₃(0)`, `η` a constant-speed `D`-geodesic from `0` to `e₁`, `M` an upper bound for the distance of `η` to the
segment `[0, e₁]`, and `A r^s` a Frostman bound for the occupation measure of `η`. Then
`∬ log|x-y|⁻¹ (ν_η - λ)^{⊗2} ≤ 66 M + (66 + 2/s) Δ (1 + log max(1, A) + |log Δ|)`. -/
theorem lemma31_rd_of_pos {d : ℕ} (hd : 0 < d) :
    ∀ (D : Rd d × Rd d → ℝ) (η : C(unitInterval, Rd d)) (Δ M A s : ℝ),
      0 ≤ Δ → Δ ≤ 1 / 100 → 0 < s → s ≤ 1 → 0 < A →
      (∀ z w : Rd d, ‖z‖ ≤ 3 → ‖w‖ ≤ 3 → |D (z, w) - ‖z - w‖| ≤ Δ) →
      η 0 = 0 → η 1 = e₁ d → (∀ s t : unitInterval, D (η s, η t) = |(t : ℝ) - s| * D (0, e₁ d)) →
      (∀ t, Metric.infDist (η t) (segment ℝ 0 (e₁ d)) ≤ M) →
      (∀ u : Rd d, ∀ r : ℝ, 0 < r → r ≤ 1 →
        (HigherDimLQGContinuity.pathMeasure η (Metric.ball u r)).toReal ≤ A * r ^ s) →
      logCov (HigherDimLQGContinuity.pathMeasure η) (HigherDimLFPP.Upper.segMeasure 0 (e₁ d))
          (HigherDimLQGContinuity.pathMeasure η) (HigherDimLFPP.Upper.segMeasure 0 (e₁ d)) ≤
        66 * M + (66 + 2 / s) * Δ * (1 + Real.log (max 1 A) + |Real.log Δ|) := by
  intro D η Δ M A s hΔ0 hΔ hs _ hA hD h0 h1 hgeo hM hfr
  have h : AGHyp D η Δ := ⟨HigherDimLFPP.norm_e₁ hd, hΔ0, hΔ, hD, h0, h1, hgeo⟩
  set P : ℝ → Rd d := fun t => η (projIcc 0 1 zero_le_one t) with hP_def
  have hPc : Continuous P := HigherDimLQGContinuity.continuous_pathParam η
  set B := 1 + Real.log (max 1 A) + |Real.log Δ| with hB_def
  have hM0 : 0 ≤ M := infDist_nonneg.trans (hM 0)
  have hB1 : 1 ≤ B := by
    rw [hB_def]
    linarith [Real.log_nonneg (le_max_left 1 A), abs_nonneg (Real.log Δ)]
  have hRHS : 0 ≤ 66 * M + (66 + 2 / s) * Δ * B := by positivity
  set r := min (2 * (M + Δ)) 1 with hr_def
  have hdisp : ∀ t ∈ Icc (0 : ℝ) 1, ‖P t - segPar d t‖ ≤ r := fun t ht => by
    have e : P t = η ⟨t, ht⟩ := by simp only [hP_def, projIcc_of_mem _ ht]
    rw [e, segPar]
    exact le_min (h.norm_sub_smul_le_two_mul hM ⟨t, ht⟩) (h.norm_sub_smul_le_one ⟨t, ht⟩)
  rw [pathMeasure_eq_occ, segMeasure_eq_occ]
  rcases (show 0 ≤ r by positivity).eq_or_lt with hr0 | hrpos
  · -- `r = 0`: the path is the segment and the two measures coincide
    have hP : ∀ t ∈ Icc (0 : ℝ) 1, P t = segPar d t := fun t ht => by
      have := hdisp t ht
      rw [← hr0] at this
      exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
    rw [occ_congr hP]
    have : logCov (occ (segPar d)) (occ (segPar d)) (occ (segPar d)) (occ (segPar d)) = 0 := by
      unfold logCov
      ring
    rw [this]
    exact hRHS
  · have hr1 : r ≤ 1 := min_le_right _ _
    have hball : ∀ z : Rd d, ∀ u : ℝ, 0 < u → u ≤ 1 →
        ((occ P) (ball z u)).toReal ≤ min (A * u ^ s) (3 * u + 2 * Δ) := fun z u hu hu1 =>
      le_min (hfr z u hu hu1) (h.pathMeasure_ball_le z hu)
    have hFK := logCov_occ_le hd hPc.measurable hrpos hr1 hA.le hs (by norm_num : (0 : ℝ) ≤ 3)
      (by norm_num : (0 : ℝ) ≤ 2) hΔ0 hdisp hball
    refine hFK.trans ?_
    have e1 : (2 + 16 * Real.log 2 + 17 / 8 * π + 3) * r ≤ 33 * r :=
      mul_le_mul_of_nonneg_right lemma31_const_le hrpos.le
    have e2 : 2 * Δ / s * (1 + log⁺ A + log⁺ (1 / (2 * Δ))) ≤ 2 * Δ / s * B := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [hB_def, ← posLog_eq_log_max_one hA.le]
      linarith [posLog_one_div_two_mul_le hΔ0]
    have e3 : r ≤ 2 * (M + Δ) := min_le_left _ _
    have e4 : 66 * Δ ≤ 66 * Δ * B := by nlinarith
    calc (2 + 16 * Real.log 2 + 17 / 8 * π + 3) * r +
          2 * Δ / s * (1 + log⁺ A + log⁺ (1 / (2 * Δ)))
        ≤ 33 * r + 2 * Δ / s * B := add_le_add e1 e2
      _ ≤ 33 * (2 * (M + Δ)) + 2 * Δ / s * B := by linarith
      _ = 66 * M + 66 * Δ + 2 / s * Δ * B := by ring
      _ ≤ 66 * M + 66 * Δ * B + 2 / s * Δ * B := by linarith
      _ = 66 * M + (66 + 2 / s) * Δ * B := by ring

/-- **PG-FK, Lemma 3.1′ on `ℝ^d`** (the statement of PLAN-G §3, `2 ≤ d`; `C₀ = 66`). -/
theorem lemma31_rd {d : ℕ} (hd : 2 ≤ d) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (D : Rd d × Rd d → ℝ) (η : C(unitInterval, Rd d)) (Δ M A s : ℝ),
      0 ≤ Δ → Δ ≤ 1 / 100 → 0 < s → s ≤ 1 → 0 < A →
      (∀ z w : Rd d, ‖z‖ ≤ 3 → ‖w‖ ≤ 3 → |D (z, w) - ‖z - w‖| ≤ Δ) →
      η 0 = 0 → η 1 = e₁ d → (∀ s t : unitInterval, D (η s, η t) = |(t : ℝ) - s| * D (0, e₁ d)) →
      (∀ t, Metric.infDist (η t) (segment ℝ 0 (e₁ d)) ≤ M) →
      (∀ u : Rd d, ∀ r : ℝ, 0 < r → r ≤ 1 →
        (HigherDimLQGContinuity.pathMeasure η (Metric.ball u r)).toReal ≤ A * r ^ s) →
      HigherDimLFPP.logCov (HigherDimLQGContinuity.pathMeasure η)
          (HigherDimLFPP.Upper.segMeasure 0 (e₁ d))
          (HigherDimLQGContinuity.pathMeasure η) (HigherDimLFPP.Upper.segMeasure 0 (e₁ d)) ≤
        C₀ * M + (C₀ + 2 / s) * Δ * (1 + Real.log (max 1 A) + |Real.log Δ|) :=
  ⟨66, by norm_num, lemma31_rd_of_pos (by omega)⟩

end SmallParameterAllDim.G
