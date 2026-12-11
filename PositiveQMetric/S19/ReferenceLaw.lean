import PositiveQMetric.S19.Rescaling
import PositiveQMetric.S19.LineMonotone
import PositiveQMetric.S19.ReferenceMeasurable
import PositiveQMetric.Lit.CMEquivalence
import HigherDimLQGMetric.Field.SphereAvgBasic
import SupercriticalLQGUniqueness.B2.Median.MedianUniqueness
import LQGMetric.Prob.Median
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# SV-19.6–SV-19.8: atomless law and unique median of the reference distance

Lemma 13.34, paper p. 86, text lines 4555–4573: "The internal distance
`E_h(0,e₁;B₂)` has an atomless law with a unique median. ... Thus each good
affine Gaussian line maps continuously and strictly increasingly onto `(L,∞)`
for some `L ≥ 0`. Disintegrate the pinned field along `f` and its independent
orthogonal complement. ... Conditional distributions have no atoms and give
positive mass to every interval meeting `(L,∞)`. The unconditional
distribution is atomless and strictly increasing above the essential infimum of
the conditional lower endpoints. Its median is unique."

Blueprint `SV-19.6`, `SV-19.7`, `SV-19.8`.

**SIMPLER (recorded in the report).** The independent decomposition
`h = h_⊥ + Z f` of SV-19.6 is not needed. Its only use is to integrate the
pathwise line facts against a nondegenerate Gaussian coefficient. Instead we
integrate the line parameter against Lebesgue measure on `ℝ` (Tonelli on
`normLGFLaw ⊗ volume`) and return to the original law at one fixed parameter by
the Cameron–Martin equivalence of the laws of `h + tF` and `h` (LIT-CM,
`Lit.cameronMartin_observation_equivalence`; the bump vanishes on the unit
sphere, so the pinned shift is the plain shift). This proves atomlessness and
the no-gap property directly, without a disintegration theorem, an essential
infimum of lower endpoints, or an independence statement.

Pathwise facts on one probability-one event (simultaneous Weyl rule, length
property, Euclidean boundedness of metric-bounded sets, finiteness of the
reference distance): `s19_reference_line_eq` identifies
`t ↦ E_{h+tF}(0,e₁;B₂)` with the weighted path infimum of `LineMonotone.lean`,
which is finite, strictly increasing, `e^{ξ|t-s|}`-continuous and unbounded.

Main theorem: `s19_reference_law_regular`, i.e. `Assembly.ReferenceLawRegular`.
Its two remaining hypotheses are the §12 geometry of a canonical rule
(`Assembly.Geometry`, interface I16: SV-11.14–11.17, SV-12.5) and Borel
measurability of the reference variable (A.2 on the bounded cube composed with
the Borel rule).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open Assembly

/-! ## The bump direction -/

/-- The smooth bump of SV-19.6: equal to one on the closed Euclidean ball of
radius `1/8`, supported in the ball of radius `1/4`, values in `[0,1]`. -/
def s19Bump (d : ℕ) : ContDiffBump (0 : Space d) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

/-- The bump as a continuous function. -/
def s19BumpFun (d : ℕ) : C(Space d, ℝ) := ⟨s19Bump d, (s19Bump d).continuous⟩

theorem s19BumpFun_apply (d : ℕ) (z : Space d) : s19BumpFun d z = s19Bump d z := rfl

theorem s19BumpFun_nonneg (d : ℕ) (z : Space d) : 0 ≤ s19BumpFun d z := (s19Bump d).nonneg

theorem s19BumpFun_le_one (d : ℕ) (z : Space d) : s19BumpFun d z ≤ 1 := (s19Bump d).le_one

theorem s19BumpFun_eq_one (d : ℕ) (z : Space d) (hz : ‖z‖ ≤ 1 / 8) : s19BumpFun d z = 1 :=
  (s19Bump d).one_of_mem_closedBall (by simpa [s19Bump, Metric.mem_closedBall, dist_zero_right] using hz)

theorem s19BumpFun_eq_zero (d : ℕ) (z : Space d) (hz : 1 / 4 ≤ ‖z‖) : s19BumpFun d z = 0 :=
  (s19Bump d).zero_of_le_dist (by simpa [s19Bump, dist_zero_right] using hz)

theorem s19_smul_bump_contDiff (d : ℕ) (t : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (t • s19BumpFun d) := by
  have h : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => t * s19Bump d z) :=
    contDiff_const.mul (s19Bump d).contDiff
  have e : (⇑(t • s19BumpFun d) : Space d → ℝ) = fun z => t * s19Bump d z := by
    funext z; simp [s19BumpFun]
  rw [e]; exact h

theorem s19_smul_bump_hasCompactSupport (d : ℕ) (t : ℝ) :
    HasCompactSupport (t • s19BumpFun d) := by
  have h : HasCompactSupport (s19Bump d : Space d → ℝ) := (s19Bump d).hasCompactSupport
  have e : (⇑(t • s19BumpFun d) : Space d → ℝ) = fun z => t * s19Bump d z := by
    funext z; simp [s19BumpFun]
  rw [e]
  exact h.mul_left

/-- The bump vanishes on the unit pinning sphere, so the pinned Cameron–Martin
shift is the plain shift. -/
theorem s19_shiftNorm_smul_bump {d : ℕ} (g : Distribution d) (t : ℝ) :
    HigherDimLQGMetric.shiftNorm g (t • s19BumpFun d) =
      HigherDimLQGMetric.addFun g (t • s19BumpFun d) := by
  have hint : ∫ u, (t • s19BumpFun d) u ∂(HigherDimLQGMetric.unitSphereProb d) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [HigherDimLQGMetric.ae_unitSphereProb_norm_eq_one d] with u hu
    simp only [ContinuousMap.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [s19BumpFun_eq_zero d u (by rw [hu]; norm_num), mul_zero]
  rw [HigherDimLQGMetric.shiftNorm, hint, neg_zero, HigherDimLQGMetric.addConst_zero]

/-! ## The pathwise line -/

/-- The cube `B₂(0)` as an open set. -/
def s19CubeOpens (d : ℕ) : TopologicalSpace.Opens (Space d) :=
  ⟨HigherDimLFPP.cube d, HigherDimLFPP.isOpen_cube d⟩

/-- The good event for the pinned field: simultaneous Weyl rule, Euclidean
boundedness of metric-bounded sets, and finiteness of the reference distance. -/
def S19LineGood (p : Parameters) (D : Rule p) (h : Distribution p.d) : Prop :=
  (∀ (f : C(Space p.d, ℝ)) (x y : Space p.d),
      D (HigherDimLQGMetric.addFun h f) (x, y) =
        (D h).toExtMetric.weightedDistOn (fun z => Real.exp (p.ξ.1 * f z)) univ (x, y)) ∧
    BoundedSetsEuclideanBounded (D h) ∧ reference D h < ∞

theorem s19_ae_lineGood (p : Parameters) (D : Rule p) (hPre : PreStrong p D)
    (hGeo : Geometry p D) :
    ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d, S19LineGood p D h := by
  have := s19_normLGFLaw_prob p
  have hid := s19_isLGFPlusCont_id p
  have hN := s19_isNormalizedLGF_id p
  have hcon : IsConnected ((s19CubeOpens p.d : Set (Space p.d))) :=
    (HigherDimLFPP.convex_cube p.d).isConnected ⟨0, HigherDimLFPP.zero_mem_cube p.d⟩
  filter_upwards [hPre.weyl _ id hid, (hGeo _ id hN).1,
    (hGeo _ id hN).2 (s19CubeOpens p.d) hcon 0 (HigherDimLFPP.e₁ p.d)
      (HigherDimLFPP.zero_mem_cube p.d) (HigherDimLFPP.e₁_mem_cube p.d)] with h hw hg hf
  exact ⟨hw, hg.2, hf⟩

/-- Metric-bounded sets Euclidean bounded gives continuity of the identity map
from the metric topology to the Euclidean one. -/
theorem s19_continuous_val {p : Parameters} (D : MetricValue p)
    (hB : BoundedSetsEuclideanBounded D) : Continuous D.toExtMetric.val := by
  apply LSCMetric.continuous_val_of_bounded_balls
  intro x
  apply hB
  refine ⟨2, fun y hy z hz => ?_⟩
  calc D (y, z) ≤ D (y, x) + D (x, z) := D.toExtMetric.triangle _ _ _
    _ = D (y, x) + D (z, x) := by
        have : D (x, z) = D (z, x) := D.toExtMetric.comm x z
        rw [this]
    _ ≤ 1 + 1 := add_le_add hy hz
    _ = ((2 : NNReal) : ℝ≥0∞) := by norm_num

/-- On the good event, the reference distance along the Gaussian line is the
weighted path infimum of `LineMonotone.lean`. -/
theorem s19_reference_line_eq (p : Parameters) (D : Rule p) {h : Distribution p.d}
    (hh : S19LineGood p D h) (t : ℝ) :
    reference D (HigherDimLQGMetric.addFun h (t • s19BumpFun p.d)) =
      s19LineDist (D h).toExtMetric p.ξ.1 (s19BumpFun p.d) (HigherDimLFPP.cube p.d) 0
        (HigherDimLFPP.e₁ p.d) t := by
  set w : Space p.d → ℝ := fun z => Real.exp (p.ξ.1 * (t • s19BumpFun p.d) z)
  have hval := s19_continuous_val (D h) hh.2.1
  have hw : Continuous (w ∘ (D h).toExtMetric.val) :=
    (Real.continuous_exp.comp (continuous_const.mul (t • s19BumpFun p.d).continuous)).comp hval
  have hpos : ∀ z, 0 < w z := fun z => Real.exp_pos _
  have hmetric : (D (HigherDimLQGMetric.addFun h (t • s19BumpFun p.d))).toExtMetric =
      (D h).toExtMetric.weighted w hw hpos := by
    apply ExtMetric.ext
    rintro ⟨x, y⟩
    exact hh.1 _ x y
  have h0 : (0 : Space p.d) ∈ HigherDimLFPP.cube p.d := HigherDimLFPP.zero_mem_cube p.d
  have h1 : HigherDimLFPP.e₁ p.d ∈ HigherDimLFPP.cube p.d := HigherDimLFPP.e₁_mem_cube p.d
  have hint := (D h).toExtMetric.internal_weighted w hw hpos (HigherDimLFPP.cube p.d)
    ⟨0, h0⟩ ⟨HigherDimLFPP.e₁ p.d, h1⟩
  unfold reference internal
  rw [hmetric]
  unfold ExtMetric.internal at hint
  rw [hint]
  unfold s19LineDist
  congr 1

section LineFacts

variable (p : Parameters) (D : Rule p) {h : Distribution p.d}

/-- The line function on a good field. -/
def s19Line (h : Distribution p.d) (t : ℝ) : ℝ≥0∞ :=
  reference D (HigherDimLQGMetric.addFun h (t • s19BumpFun p.d))

theorem s19Line_zero (h : Distribution p.d) : s19Line p D h 0 = reference D h := by
  simp [s19Line, HigherDimLQGMetric.addFun_zero]

theorem s19Line_le_mul (hh : S19LineGood p D h) (s t : ℝ) :
    s19Line p D h t ≤ ENNReal.ofReal (Real.exp (p.ξ.1 * |t - s|)) * s19Line p D h s := by
  simp only [s19Line, s19_reference_line_eq p D hh]
  exact s19_lineDist_le_mul _ p.ξ.2.le _ (s19BumpFun_nonneg p.d) (s19BumpFun_le_one p.d) _ _ _ s t

theorem s19Line_lt_top (hh : S19LineGood p D h) (t : ℝ) : s19Line p D h t < ∞ := by
  refine lt_of_le_of_lt (s19Line_le_mul p D hh 0 t) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
  rw [s19Line_zero]; exact hh.2.2

/-- The crossing constant of the line. -/
def s19LineCrossing (h : Distribution p.d) : ℝ≥0∞ :=
  ⨅ z ∈ {z : Space p.d | 1 / 8 ≤ ‖z‖}, D h (0, z)

theorem s19LineCrossing_pos (hh : S19LineGood p D h) : 0 < s19LineCrossing p D h :=
  s19_iInf_far_pos (D h) hh.2.1 (by norm_num)

theorem s19Line_band (hh : S19LineGood p D h) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    s19Line p D h t₁ + ENNReal.ofReal (Real.exp (p.ξ.1 * t₂) - Real.exp (p.ξ.1 * t₁)) *
      s19LineCrossing p D h ≤ s19Line p D h t₂ := by
  simp only [s19Line, s19_reference_line_eq p D hh]
  have hval := s19_continuous_val (D h) hh.2.1
  have hy : (1 / 8 : ℝ) < ‖HigherDimLFPP.e₁ p.d‖ := by
    rw [HigherDimLFPP.norm_e₁ (by have := p.dimension; omega)]; norm_num
  exact s19_line_band_inequality (D h).toExtMetric hval p.ξ.2 _ (s19BumpFun_nonneg p.d)
    (by norm_num) (s19BumpFun_eq_one p.d) _ hy ht

/-- SV-19.7: the line is strictly increasing. -/
theorem s19Line_strictMono (hh : S19LineGood p D h) : StrictMono (s19Line p D h) := by
  intro t₁ t₂ ht
  have hb := s19Line_band p D hh ht.le
  have hfin := (s19Line_lt_top p D hh t₁).ne
  have hexp : 0 < Real.exp (p.ξ.1 * t₂) - Real.exp (p.ξ.1 * t₁) :=
    sub_pos.mpr (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left ht p.ξ.2))
  have hpos : ENNReal.ofReal (Real.exp (p.ξ.1 * t₂) - Real.exp (p.ξ.1 * t₁)) *
      s19LineCrossing p D h ≠ 0 :=
    mul_ne_zero (ENNReal.ofReal_pos.mpr hexp).ne' (s19LineCrossing_pos p D hh).ne'
  exact lt_of_lt_of_le (ENNReal.lt_add_right hfin hpos) hb

/-- SV-19.7: the line is unbounded. -/
theorem s19Line_unbounded (hh : S19LineGood p D h) (a : ℝ) :
    ∃ T : ℝ, 0 ≤ T ∧ ENNReal.ofReal a < s19Line p D h T := by
  have hY := s19LineCrossing_pos p D hh
  by_cases hYtop : s19LineCrossing p D h = ∞
  · refine ⟨1, zero_le_one, ?_⟩
    have hb := s19Line_band p D hh zero_le_one
    have hexp : 0 < Real.exp (p.ξ.1 * 1) - Real.exp (p.ξ.1 * 0) := by
      rw [mul_zero, Real.exp_zero, mul_one]
      have := p.ξ.2
      linarith [Real.add_one_lt_exp (p.ξ.2.ne')]
    rw [hYtop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hexp).ne', add_top] at hb
    rw [top_le_iff.mp hb]; exact ENNReal.ofReal_lt_top
  · set Y := (s19LineCrossing p D h).toReal
    have hYpos : 0 < Y := ENNReal.toReal_pos hY.ne' hYtop
    have hYeq : s19LineCrossing p D h = ENNReal.ofReal Y := (ENNReal.ofReal_toReal hYtop).symm
    set A := max a 0
    have hA : 0 ≤ A := le_max_right a 0
    set T := Real.log (A / Y + 2) / p.ξ.1
    have hexpT : Real.exp (p.ξ.1 * T) = A / Y + 2 := by
      simp only [T]
      rw [mul_div_cancel₀ _ p.ξ.2.ne', Real.exp_log (by positivity)]
    have hT0 : 0 ≤ T := div_nonneg (Real.log_nonneg (by
      have : 0 ≤ A / Y := div_nonneg hA hYpos.le
      linarith)) p.ξ.2.le
    refine ⟨T, hT0, ?_⟩
    have hb := s19Line_band p D hh hT0
    rw [mul_zero, Real.exp_zero, hYeq] at hb
    have hE : 0 < Real.exp (p.ξ.1 * T) - 1 := by
      rw [hexpT]; have : 0 ≤ A / Y := div_nonneg hA hYpos.le; linarith
    have key : a < (Real.exp (p.ξ.1 * T) - 1) * Y := by
      have h1 : A / Y < Real.exp (p.ξ.1 * T) - 1 := by rw [hexpT]; linarith
      have h2 := (div_lt_iff₀ hYpos).mp h1
      linarith [le_max_left a 0]
    calc ENNReal.ofReal a < ENNReal.ofReal ((Real.exp (p.ξ.1 * T) - 1) * Y) :=
          (ENNReal.ofReal_lt_ofReal_iff (mul_pos hE hYpos)).mpr key
      _ = ENNReal.ofReal (Real.exp (p.ξ.1 * T) - 1) * ENNReal.ofReal Y :=
          ENNReal.ofReal_mul hE.le
      _ ≤ s19Line p D h 0 + ENNReal.ofReal (Real.exp (p.ξ.1 * T) - 1) * ENNReal.ofReal Y :=
          le_add_self
      _ ≤ s19Line p D h T := hb

end LineFacts

/-! ## SV-19.8: the law -/

/-- A deterministic interval lemma: a strictly increasing, `e^{ξ|t-s|}`-continuous
unbounded line starting at or below `a` spends positive Lebesgue time in `(a,b)`. -/
theorem s19_interval_pos_of_line {X : ℝ → ℝ≥0∞} {ξ : ℝ} (hξ : 0 < ξ)
    (hmono : StrictMono X)
    (hcont : ∀ s t, X t ≤ ENNReal.ofReal (Real.exp (ξ * |t - s|)) * X s)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hunb : ∃ T, ENNReal.ofReal a < X T)
    (h0 : X 0 ≤ ENNReal.ofReal a) :
    0 < (volume : Measure ℝ) {t | ENNReal.ofReal a < X t ∧ X t < ENNReal.ofReal b} := by
  set S : Set ℝ := {t | X t ≤ ENNReal.ofReal a}
  have h0S : (0 : ℝ) ∈ S := h0
  obtain ⟨T, hT⟩ := hunb
  have hbdd : BddAbove S := ⟨T, fun t ht => by
    by_contra hlt
    exact absurd (lt_of_lt_of_le hT (hmono.monotone (le_of_lt (not_le.mp hlt)))) (not_lt.mpr ht)⟩
  set s := sSup S
  have hev : ∀ᶠ δ in 𝓝 (0 : ℝ), Real.exp (ξ * δ) * a < b := by
    have hc : Continuous fun δ : ℝ => Real.exp (ξ * δ) * a := by fun_prop
    have h := hc.tendsto 0
    simp only [mul_zero, Real.exp_zero, one_mul] at h
    exact h (gt_mem_nhds hab)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hsub : Ioo s (s + ε) ⊆ {t | ENNReal.ofReal a < X t ∧ X t < ENNReal.ofReal b} := by
    intro t ht
    constructor
    · by_contra hle
      have htS : t ∈ S := not_lt.mp hle
      exact absurd (le_csSup hbdd htS) (not_le.mpr ht.1)
    · obtain ⟨t', ht'S, ht'⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ (by linarith [ht.2] : t - ε < s)
      have ht's : t' ≤ s := le_csSup hbdd ht'S
      have hdist : dist (|t - t'|) 0 < ε := by
        rw [Real.dist_eq, sub_zero, abs_abs, abs_of_pos (by linarith [ht.1])]
        linarith
      have hlt := hball hdist
      calc X t ≤ ENNReal.ofReal (Real.exp (ξ * |t - t'|)) * X t' := hcont t' t
        _ ≤ ENNReal.ofReal (Real.exp (ξ * |t - t'|)) * ENNReal.ofReal a := by gcongr; exact ht'S
        _ = ENNReal.ofReal (Real.exp (ξ * |t - t'|) * a) :=
            (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
        _ < ENNReal.ofReal b :=
            (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (by positivity) hlt)).mpr hlt
  calc (0 : ℝ≥0∞) < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
    _ = volume (Ioo s (s + ε)) := by rw [Real.volume_Ioo]; congr 1; ring
    _ ≤ _ := measure_mono hsub

section Law

variable (p : Parameters) (D : Rule p)

theorem s19_measurable_line_joint :
    Measurable (fun q : Distribution p.d × ℝ =>
      HigherDimLQGMetric.addFun q.1 (q.2 • s19BumpFun p.d)) := by
  apply HigherDimLQGMetric.Measurable.addFun measurable_fst
  apply ContinuousMap.measurable_iff_eval.2
  intro x
  simp only [ContinuousMap.smul_apply, smul_eq_mul]
  exact measurable_snd.mul_const _

/-- Cameron–Martin: the laws of `h+tF` and `h` have the same null sets for the
reference observable (LIT-CM). -/
theorem s19_cm_null_iff (hMeas : Measurable (reference D)) (t : ℝ)
    {A : Set ℝ≥0∞} (hA : MeasurableSet A) :
    HigherDimLQGMetric.normLGFLaw p.d
        {h | reference D (HigherDimLQGMetric.addFun h (t • s19BumpFun p.d)) ∈ A} = 0 ↔
      HigherDimLQGMetric.normLGFLaw p.d {h | reference D h ∈ A} = 0 := by
  have := s19_normLGFLaw_prob p
  obtain ⟨-, -, hnull⟩ := Lit.cameronMartin_observation_equivalence (s19_two_le_dim p)
    (s19_isNormalizedLGF_id p) (t • s19BumpFun p.d) (s19_smul_bump_contDiff p.d t)
    (s19_smul_bump_hasCompactSupport p.d t) (reference D) hMeas
  have h1 := hnull A
  have hm : Measurable (fun h : Distribution p.d =>
      reference D (HigherDimLQGMetric.addFun h (t • s19BumpFun p.d))) :=
    hMeas.comp (HigherDimLQGMetric.measurable_addFun_left _)
  simp only [id, s19_shiftNorm_smul_bump] at h1
  rw [Measure.map_apply hm hA, Measure.map_apply hMeas hA] at h1
  exact h1

/-- Tonelli in the two orders for a measurable set of (field, parameter). -/
theorem s19_prod_null_swap {E : Set (Distribution p.d × ℝ)} (hE : MeasurableSet E) :
    (HigherDimLQGMetric.normLGFLaw p.d).prod (volume : Measure ℝ) E = 0 ↔
      (volume : Measure ℝ).prod (HigherDimLQGMetric.normLGFLaw p.d) (Prod.swap ⁻¹' E) = 0 := by
  have := s19_normLGFLaw_prob p
  have hset : Prod.swap ⁻¹' (Prod.swap ⁻¹' E) = E := by ext q; simp
  rw [← Measure.prod_swap (μ := HigherDimLQGMetric.normLGFLaw p.d) (ν := (volume : Measure ℝ)),
    Measure.map_apply measurable_swap (measurable_swap hE), hset]

/-- **SV-19.8, atomlessness.** -/
theorem s19_reference_atomless (hPre : PreStrong p D) (hGeo : Geometry p D)
    (hMeas : Measurable (reference D)) (a : ℝ≥0∞) :
    HigherDimLQGMetric.normLGFLaw p.d {h | reference D h = a} = 0 := by
  have := s19_normLGFLaw_prob p
  set μ := HigherDimLQGMetric.normLGFLaw p.d
  set Φ : Distribution p.d × ℝ → ℝ≥0∞ := fun q =>
    reference D (HigherDimLQGMetric.addFun q.1 (q.2 • s19BumpFun p.d))
  have hΦ : Measurable Φ := hMeas.comp (s19_measurable_line_joint p)
  set E := Φ ⁻¹' {a}
  have hE : MeasurableSet E := hΦ (measurableSet_singleton a)
  have h1 : μ.prod (volume : Measure ℝ) E = 0 := by
    rw [Measure.measure_prod_null hE]
    filter_upwards [s19_ae_lineGood p D hPre hGeo] with h hh
    show (volume : Measure ℝ) (Prod.mk h ⁻¹' E) = 0
    apply Set.Subsingleton.measure_zero
    intro s hs t ht
    exact (s19Line_strictMono p D hh).injective (hs.trans ht.symm)
  have h2 := (Measure.measure_prod_null (measurable_swap hE)).mp
    ((s19_prod_null_swap p hE).mp h1)
  obtain ⟨t, ht⟩ := h2.exists
  have ht' : μ {h | reference D (HigherDimLQGMetric.addFun h (t • s19BumpFun p.d)) ∈
      ({a} : Set ℝ≥0∞)} = 0 := ht
  have := (s19_cm_null_iff p D hMeas t (measurableSet_singleton a)).mp ht'
  exact this

/-- **SV-19.8, no gaps.** For real `0 ≤ a < b`, positive mass at or below `a`
forces positive mass in `(a,b)`. -/
theorem s19_reference_noGap (hPre : PreStrong p D) (hGeo : Geometry p D)
    (hMeas : Measurable (reference D)) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hpos : 0 < HigherDimLQGMetric.normLGFLaw p.d {h | reference D h ≤ ENNReal.ofReal a}) :
    0 < HigherDimLQGMetric.normLGFLaw p.d
      {h | ENNReal.ofReal a < reference D h ∧ reference D h < ENNReal.ofReal b} := by
  have := s19_normLGFLaw_prob p
  set μ := HigherDimLQGMetric.normLGFLaw p.d
  set A : Set ℝ≥0∞ := Ioo (ENNReal.ofReal a) (ENNReal.ofReal b)
  have hA : MeasurableSet A := measurableSet_Ioo
  apply pos_iff_ne_zero.mpr
  intro hzero
  have hzero' : μ {h | reference D h ∈ A} = 0 := hzero
  set Φ : Distribution p.d × ℝ → ℝ≥0∞ := fun q =>
    reference D (HigherDimLQGMetric.addFun q.1 (q.2 • s19BumpFun p.d))
  have hΦ : Measurable Φ := hMeas.comp (s19_measurable_line_joint p)
  set E := Φ ⁻¹' A
  have hE : MeasurableSet E := hΦ hA
  have hsec : ∀ t : ℝ, μ (Prod.mk t ⁻¹' (Prod.swap ⁻¹' E)) = 0 := fun t =>
    (s19_cm_null_iff p D hMeas t hA).mpr hzero'
  have h2 : (volume : Measure ℝ).prod μ (Prod.swap ⁻¹' E) = 0 :=
    (Measure.measure_prod_null (measurable_swap hE)).mpr (Eventually.of_forall hsec)
  have h1 := (Measure.measure_prod_null hE).mp ((s19_prod_null_swap p hE).mpr h2)
  have hcontra : μ {h | reference D h ≤ ENNReal.ofReal a} = 0 := by
    have hae : ∀ᵐ h ∂μ, ¬ (reference D h ≤ ENNReal.ofReal a) := by
      filter_upwards [h1, s19_ae_lineGood p D hPre hGeo] with h hv hg hh
      have hpos' := s19_interval_pos_of_line p.ξ.2 (s19Line_strictMono p D hg)
        (s19Line_le_mul p D hg) ha hab (by
          obtain ⟨T, -, hT⟩ := s19Line_unbounded p D hg a
          exact ⟨T, hT⟩) (by rw [s19Line_zero]; exact hh)
      exact hpos'.ne' hv
    rw [ae_iff] at hae
    simpa using hae
  exact hpos.ne' hcontra

/-- Existence of a median for an a.s. finite variable (the argument of
`SupercriticalLQGUniqueness`'s `NV1Evidence.exists_median_of_ae_lt_top`). -/
theorem s19_exists_median {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (L : Ω → ℝ≥0∞)
    (hL : AEMeasurable L P) (hfinite : ∀ᵐ ω ∂P, L ω < ∞) :
    ∃ m : ℝ≥0∞, SupercriticalLQGUniqueness.IsMedian P L m := by
  let Y : Ω → ℝ := fun ω => (L ω).toReal
  have hY : AEMeasurable Y P := hL.ennreal_toReal
  letI : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY).2 inferInstance
  obtain ⟨q, hq⟩ := LQGMetric.exists_isMedian (μ := P.map Y)
  have hlevel := (LQGMetric.isMedian_map_iff hY).1 hq
  have hq0 : 0 ≤ q := by
    by_contra hn
    have hneg : q < 0 := lt_of_not_ge hn
    have hevent : {ω | Y ω ≤ q} = (∅ : Set Ω) := by
      ext ω
      simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le hneg ENNReal.toReal_nonneg
    have hmass := hlevel.1
    rw [hevent, measure_empty] at hmass
    exact (not_le_of_gt LQGMetric.inv_two_pos') hmass
  have hlow : {ω | L ω ≤ ENNReal.ofReal q} =ᵐ[P] {ω | Y ω ≤ q} :=
    hfinite.mono fun ω hω => by
      change (L ω ≤ ENNReal.ofReal q) = (Y ω ≤ q)
      exact propext (ENNReal.le_ofReal_iff_toReal_le hω.ne hq0)
  have hupper : {ω | ENNReal.ofReal q ≤ L ω} =ᵐ[P] {ω | q ≤ Y ω} :=
    hfinite.mono fun ω hω => by
      change (ENNReal.ofReal q ≤ L ω) = (q ≤ Y ω)
      exact propext (ENNReal.ofReal_le_iff_le_toReal hω.ne)
  refine ⟨ENNReal.ofReal q, hL, ?_, ?_⟩
  · rw [measure_congr hlow]; exact hlevel.1
  · rw [measure_congr hupper]; exact hlevel.2

/-- **Lemma 13.34 (SV-19.6–SV-19.8).** The reference internal distance of a
canonical `PreStrong` rule with the §12 geometry is a.s. positive and finite,
has an atomless law, and has exactly one median. -/
theorem s19_reference_law_regular (hPre : PreStrong p D) (hGeo : Geometry p D)
    (hMeas : Measurable (reference D)) : ReferenceLawRegular D := by
  have := s19_normLGFLaw_prob p
  set μ := HigherDimLQGMetric.normLGFLaw p.d
  have hd0 : 0 < p.d := by have := p.dimension; omega
  have hposfin : ∀ᵐ h ∂μ, 0 < reference D h ∧ reference D h < ∞ := by
    filter_upwards [s19_ae_lineGood p D hPre hGeo] with h hh
    refine ⟨?_, hh.2.2⟩
    have hle : D h (0, HigherDimLFPP.e₁ p.d) ≤ reference D h :=
      LQGMetric.MetricGeometry.edist_le_internalEDist
        ((D h).toExtMetric.pt '' HigherDimLFPP.cube p.d) ((D h).toExtMetric.pt 0)
        ((D h).toExtMetric.pt (HigherDimLFPP.e₁ p.d))
    refine lt_of_lt_of_le (pos_iff_ne_zero.mpr fun h0 => ?_) hle
    exact HigherDimLFPP.e₁_ne_zero hd0
      ((((D h).toExtMetric.eq_zero_iff 0 _).mp h0).symm)
  refine ⟨hMeas.aemeasurable, hposfin, s19_reference_atomless p D hPre hGeo hMeas, ?_⟩
  obtain ⟨m, hm⟩ := s19_exists_median μ (reference D) hMeas.aemeasurable
    (hposfin.mono fun h hh => hh.2)
  refine ⟨m, hm, fun m' hm' => ?_⟩
  refine SupercriticalLQGUniqueness.B2.Median.eq_of_noGap_medians μ (reference D) ?_ hm' hm
  intro x y hxy hx
  have hxtop : x ≠ ∞ := (lt_of_lt_of_le hxy le_top).ne
  set a := x.toReal
  have hxa : x = ENNReal.ofReal a := (ENNReal.ofReal_toReal hxtop).symm
  obtain ⟨b, hab, hby⟩ : ∃ b : ℝ, a < b ∧ ENNReal.ofReal b ≤ y := by
    by_cases hytop : y = ∞
    · exact ⟨a + 1, by linarith, by rw [hytop]; exact le_top⟩
    · refine ⟨y.toReal, ?_, (ENNReal.ofReal_toReal hytop).le⟩
      exact (ENNReal.toReal_lt_toReal hxtop hytop).mpr hxy
  rw [hxa] at hx
  have := s19_reference_noGap p D hPre hGeo hMeas ENNReal.toReal_nonneg hab hx
  refine lt_of_lt_of_le this (measure_mono fun h hh => ⟨?_, ?_⟩)
  · rw [hxa]; exact hh.1
  · exact lt_of_lt_of_le hh.2 hby

/-- **Lemma 13.34** with the measurability hypothesis discharged by A.2 and the
Borel rule (`s19_measurable_reference`). -/
theorem s19_reference_law_regular_of_geometry (hPre : PreStrong p D) (hGeo : Geometry p D) :
    ReferenceLawRegular D :=
  s19_reference_law_regular p D hPre hGeo (s19_measurable_reference p D hPre.borel)

end Law

/-- **Lemma 13.34 in the assembly interface form (I13).** The only remaining
input is the §12 geometry of canonical rules (interface I16, SV-11.14–11.17,
SV-12.5); exact covariance is not needed by this proof. -/
theorem s19_reference_law_statement (p : Parameters)
    (hGeo : ∀ D : Rule p, Canonical p D → Geometry p D) : ReferenceLawStatement p :=
  fun D hD hPre _ => s19_reference_law_regular_of_geometry p D hPre (hGeo D hD)

/-- I13 from the architecture's I16 interface and its I06/I07 predecessors. -/
theorem s19_reference_law_statement_of_geometryStatement (p : Parameters)
    (hG : GeometryStatement p) (hU : UniformEstimates p) (hC : ConnectorEstimates p) :
    ReferenceLawStatement p :=
  s19_reference_law_statement p fun D hD => hG hU hC D hD

end PositiveQMetric

#print axioms PositiveQMetric.s19_reference_line_eq
#print axioms PositiveQMetric.s19Line_strictMono
#print axioms PositiveQMetric.s19Line_unbounded
#print axioms PositiveQMetric.s19_reference_atomless
#print axioms PositiveQMetric.s19_reference_noGap
#print axioms PositiveQMetric.s19_reference_law_regular
#print axioms PositiveQMetric.s19_reference_law_statement
#print axioms PositiveQMetric.s19_reference_law_statement_of_geometryStatement
