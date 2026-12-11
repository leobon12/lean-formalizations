import PositiveQMetric.Metric.Internal
import PositiveQMetric.Metric.LowerSemicontinuous
import PositiveQMetric.S12.Inputs
import Mathlib.MeasureTheory.Measure.MeasureSpace

/-!
# SV-21.8: deterministic parts of the localization of strict discrepancies

Theorem 13.46, paper p. 96, text lines 5048–5072. The pieces proved here:

* `s21_discrepancy_thresholds`: a strict discrepancy `E(x,y) < C D(x,y)` at an
  `E`-finite pair yields rational `0 < c' < C` and a finite rational threshold
  `a > 0` with `E(x,y) < c' a` and `a < D(x,y)`, **including `D(x,y) = ∞`**.
* `s21_lsc_product_neighborhoods`: lower semicontinuity gives Euclidean open
  neighborhoods of `x` and `y` on whose product `D > a`.
* `s21_local_tests_imply_global_lower`: the confined endpoint lower test and
  the endpoint-to-exit-strip lower test inside a larger open set imply the
  global lower bound `D(x,y) ≥ a`, provided every curve from `x` that leaves
  the buffer first reaches the exit strip while staying in the open set
  (the "pay an exit cost before gaining access outside" property).
* `s21_exists_positive_template`: a countable family of templates covering a
  positive-probability event contains one of positive probability (outer
  measure; no measurability needed).

The construction of the finite rational-endpoint `E` path (intrinsic rational
density, Proposition 12.7), the choice of rational annuli and exit strips
(coercivity, §13.1), stub deletion and covariance transport remain to be
assembled; see the report.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open scoped ENNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

variable {X : Type*}

/-- SV-21.8, thresholds. On the attained-comparison event, a strict discrepancy
at an `E`-finite pair gives rational `0 < c' < C` and a rational threshold
`0 < a` with `E < c' a` and `a < D`; the case `D = ∞` is included. -/
theorem s21_discrepancy_thresholds {e δD : ℝ≥0∞} {C : ℝ} (hC : 0 < C) (he : e ≠ ⊤)
    (hlt : e < ENNReal.ofReal C * δD) :
    ∃ c' a : ℚ, 0 < (c' : ℝ) ∧ (c' : ℝ) < C ∧ 0 < (a : ℝ) ∧
      e < ENNReal.ofReal ((c' : ℝ) * a) ∧ ENNReal.ofReal a < δD := by
  by_cases hD : δD = ⊤
  · obtain ⟨c', hc'0, hc'C⟩ := exists_rat_btwn hC
    obtain ⟨a, ha⟩ := exists_rat_gt (e.toReal / c' + 1)
    have hepos : 0 ≤ e.toReal / c' := div_nonneg ENNReal.toReal_nonneg hc'0.le
    have ha0 : (0 : ℝ) < a := by linarith
    refine ⟨c', a, hc'0, hc'C, ha0, ?_, by rw [hD]; exact ENNReal.ofReal_lt_top⟩
    rw [← ENNReal.ofReal_toReal he]
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    have : e.toReal / c' < a := by linarith
    rwa [div_lt_iff₀ hc'0, mul_comm] at this
  · have hreal : e.toReal < C * δD.toReal := by
      have h := (ENNReal.toReal_lt_toReal he (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD)).mpr hlt
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le] at h
    have hDpos : 0 < δD.toReal := by
      by_contra hn
      have h0 : δD.toReal = 0 := le_antisymm (not_lt.mp hn) ENNReal.toReal_nonneg
      rw [h0, mul_zero] at hreal
      exact absurd hreal (not_lt.mpr ENNReal.toReal_nonneg)
    have hratio : max (e.toReal / δD.toReal) 0 < C :=
      max_lt ((div_lt_iff₀ hDpos).mpr hreal) hC
    obtain ⟨c', hc'1, hc'C⟩ := exists_rat_btwn hratio
    have hc'0 : (0 : ℝ) < c' := (le_max_right _ _).trans_lt hc'1
    have hec : e.toReal / c' < δD.toReal := by
      rw [div_lt_iff₀ hc'0]
      have := (div_lt_iff₀ hDpos).mp ((le_max_left _ _).trans_lt hc'1)
      linarith
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn hec
    have ha0 : (0 : ℝ) < a :=
      (div_nonneg ENNReal.toReal_nonneg hc'0.le).trans_lt ha1
    refine ⟨c', a, hc'0, hc'C, ha0, ?_, ?_⟩
    · rw [← ENNReal.ofReal_toReal he]
      apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      rwa [div_lt_iff₀ hc'0, mul_comm] at ha1
    · rw [← ENNReal.ofReal_toReal hD]
      exact (ENNReal.ofReal_lt_ofReal_iff hDpos).mpr ha2

/-- SV-21.8, open lower tests: lower semicontinuity of `D` on the product gives
open neighborhoods of `x` and `y` on whose product `D > a`. -/
theorem s21_lsc_product_neighborhoods [TopologicalSpace X] (D : LSCMetric X) {x y : X}
    {a : ℝ≥0∞} (hxy : a < D (x, y)) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ ∀ u ∈ U, ∀ v ∈ V, a < D (u, v) := by
  have hnhds : {p : X × X | a < D p} ∈ 𝓝 (x, y) := D.lowerSemicontinuous (x, y) a hxy
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hnhds
  obtain ⟨U', hU'U, hU'o, hxU'⟩ := mem_nhds_iff.mp hU
  obtain ⟨V', hV'V, hV'o, hyV'⟩ := mem_nhds_iff.mp hV
  exact ⟨U', V', hU'o, hV'o, hxU', hyV', fun u hu v hv => hUV ⟨hU'U hu, hV'V hv⟩⟩

/-- **SV-21.8, local tests imply the global lower bound.** `B` is the closed
annular buffer containing both endpoints, `O` the slightly larger open
annulus and `Σ` the union of the exit strips. If every metric curve starting
at `x` that leaves `B` reaches `Σ` while staying in `O` (topological exit
property of the annulus), then the confined endpoint test
`D[B](x,y) ≥ a` and the confined exit test `D(x, σ; O) ≥ a` (`σ ∈ Σ`) imply
`D(x,y) ≥ a` for a length metric `D`. Confined paths pay the first test; any
exiting path pays the second before gaining access outside. -/
theorem s21_local_tests_imply_global_lower (D : ExtMetric X) (hD : D.IsLength)
    {B O S : Set X} {x y : X} {a : ℝ≥0∞}
    (hexit : ∀ (P : ℝ → X) (s t : ℝ), D.IsCurve P s t → P s = x →
      (∃ τ ∈ Icc s t, P τ ∉ B) → ∃ σ ∈ Icc s t, P σ ∈ S ∧ MapsTo P (Icc s σ) O)
    (hconf : a ≤ internalEDist (D.pt '' B) (D.pt x) (D.pt y))
    (hstrip : ∀ z ∈ S, a ≤ internalEDist (D.pt '' O) (D.pt x) (D.pt z)) :
    a ≤ D (x, y) := by
  rw [← D.internal_univ hD x y, D.internal_eq_iInf_len]
  refine le_iInf fun P => le_iInf fun s => le_iInf fun t => le_iInf fun hP =>
    le_iInf fun _ => le_iInf fun hs => le_iInf fun ht => ?_
  change a ≤ curveLength (D.pt ∘ P) s t
  by_cases hstay : MapsTo P (Icc s t) B
  · have h := internalEDist_le_curveLength (Y := D.pt '' B) hP.1 hP.2
      (fun τ hτ => ⟨P τ, hstay hτ, rfl⟩)
    simp only [Function.comp] at h
    rw [hs, ht] at h
    exact hconf.trans h
  · have hleave : ∃ τ ∈ Icc s t, P τ ∉ B := by
      by_contra hno
      push Not at hno
      exact hstay hno
    obtain ⟨σ, hσ, hσS, hσO⟩ := hexit P s t hP hs hleave
    have h := internalEDist_le_curveLength (Y := D.pt '' O) hσ.1
      (hP.2.mono (Icc_subset_Icc le_rfl hσ.2)) (fun τ hτ => ⟨P τ, hσO hτ, rfl⟩)
    simp only [Function.comp] at h
    rw [hs] at h
    exact (hstrip _ hσS).trans (h.trans (curveLength_mono _ le_rfl hσ.2))

/-- SV-21.8, countable coding: if a countable family of template events covers
(almost surely) an event of positive probability, one fixed template has
positive (outer) probability. -/
theorem s21_exists_positive_template {Ω T : Type*} [MeasurableSpace Ω] [Countable T]
    (μ : Measure Ω) (F : Set Ω) (tmpl : T → Set Ω)
    (hcover : ∀ᵐ ω ∂μ, ω ∈ F → ∃ τ, ω ∈ tmpl τ) (hF : 0 < μ F) :
    ∃ τ, 0 < μ (tmpl τ) := by
  by_contra hall
  push Not at hall
  have hnull : μ (⋃ τ, tmpl τ) = 0 :=
    measure_iUnion_null fun τ => le_antisymm (hall τ) bot_le
  have hsub : F ⊆ (⋃ τ, tmpl τ) ∪ {ω | ¬ (ω ∈ F → ∃ τ, ω ∈ tmpl τ)} := by
    intro ω hω
    by_cases h : ∃ τ, ω ∈ tmpl τ
    · exact Or.inl (mem_iUnion.mpr h)
    · exact Or.inr fun himp => h (himp hω)
  have hzero : μ F = 0 := by
    apply le_antisymm _ bot_le
    calc μ F ≤ μ ((⋃ τ, tmpl τ) ∪ {ω | ¬ (ω ∈ F → ∃ τ, ω ∈ tmpl τ)}) := measure_mono hsub
      _ ≤ μ (⋃ τ, tmpl τ) + μ {ω | ¬ (ω ∈ F → ∃ τ, ω ∈ tmpl τ)} := measure_union_le _ _
      _ = 0 := by rw [hnull, zero_add]; exact ae_iff.mp hcover
  exact hF.ne' hzero

/-- The rational-pair discrepancy templates of SV-21.8's first paragraph: a
rational ratio `c'' < C`, a rational threshold `a > 0` and rational points
`q₁, q₂` with `E(q₁,q₂) < c'' a` and `D(q₁,q₂) > a`. -/
def s21RationalPairTemplate {d : ℕ} {Ω : Type*} (D E : Ω → ExtMetric (Space d)) (C : ℝ)
    (τ : (Fin d → ℚ) × (Fin d → ℚ) × ℚ × ℚ) : Set Ω :=
  {ω | ((τ.2.2.1 : ℚ) : ℝ) < C ∧ (0 : ℝ) < (τ.2.2.2 : ℝ) ∧
    E ω (HigherDimLFPP.ratPt τ.1, HigherDimLFPP.ratPt τ.2.1) <
      ENNReal.ofReal ((τ.2.2.1 : ℝ) * τ.2.2.2) ∧
    ENNReal.ofReal (τ.2.2.2 : ℝ) < D ω (HigherDimLFPP.ratPt τ.1, HigherDimLFPP.ratPt τ.2.1)}

/-- **SV-21.8, first paragraph (deterministic, one outcome).** If `D` is lower
semicontinuous and `E` has intrinsic rational density (Proposition 12.7,
`LocalIntrinsicRationalDensityInput`), every strict discrepancy
`E(x,y) < C D(x,y)` with `E(x,y) < ∞` (including `D(x,y) = ∞`) produces
rational `q₁, q₂`, a rational ratio `c'' < C` and a rational `a > 0` with
`E(q₁,q₂) < c'' a` and `a < D(q₁,q₂)`. No finiteness of `D` at deterministic
points is used. -/
theorem s21_rational_pair_of_discrepancy {d : ℕ} (D : LSCMetric (Space d))
    (E : ExtMetric (Space d)) (hdens : LocalIntrinsicRationalDensityInput E) {C : ℝ}
    (hC : 0 < C) {x y : Space d} (hfin : E (x, y) ≠ ⊤)
    (hlt : E (x, y) < ENNReal.ofReal C * D (x, y)) :
    ∃ τ : (Fin d → ℚ) × (Fin d → ℚ) × ℚ × ℚ,
      ((τ.2.2.1 : ℚ) : ℝ) < C ∧ (0 : ℝ) < (τ.2.2.2 : ℝ) ∧
      E (HigherDimLFPP.ratPt τ.1, HigherDimLFPP.ratPt τ.2.1) <
        ENNReal.ofReal ((τ.2.2.1 : ℝ) * τ.2.2.2) ∧
      ENNReal.ofReal (τ.2.2.2 : ℝ) < D (HigherDimLFPP.ratPt τ.1, HigherDimLFPP.ratPt τ.2.1) := by
  obtain ⟨c', a, hc'0, hc'C, ha0, hEa, haD⟩ := s21_discrepancy_thresholds hC hfin hlt
  obtain ⟨c'', hc'c'', hc''C⟩ := exists_rat_btwn hc'C
  obtain ⟨U, V, hUo, hVo, hxU, hyV, hUV⟩ := s21_lsc_product_neighborhoods D haD
  have hxy : x ≠ y := by
    rintro rfl
    have : D (x, x) = 0 := D.toExtMetric.self x
    rw [this] at haD
    exact not_lt_zero haD
  have hxs : E.Nonsingular x := ⟨y, hxy.symm, lt_of_le_of_ne le_top hfin⟩
  have hys : E.Nonsingular y := ⟨x, hxy, by
    change E (y, x) < ⊤
    rw [E.comm]; exact lt_of_le_of_ne le_top hfin⟩
  set η : ℝ := ((c'' : ℝ) - c') * a / 2 with hη
  have hηpos : 0 < η := by
    have : (0 : ℝ) < (c'' : ℝ) - c' := sub_pos.mpr hc'c''
    positivity
  obtain ⟨q₁, hq₁U, hq₁⟩ := hdens U hUo x hxU hxs η hηpos
  obtain ⟨q₂, hq₂V, hq₂⟩ := hdens V hVo y hyV hys η hηpos
  have h1 : E (x, HigherDimLFPP.ratPt q₁) < ENNReal.ofReal η :=
    (E.le_internal U (⟨x, hxU⟩, ⟨_, hq₁U⟩)).trans_lt hq₁
  have h2 : E (y, HigherDimLFPP.ratPt q₂) < ENNReal.ofReal η :=
    (E.le_internal V (⟨y, hyV⟩, ⟨_, hq₂V⟩)).trans_lt hq₂
  refine ⟨(q₁, q₂, c'', a), hc''C, ha0, ?_, hUV _ hq₁U _ hq₂V⟩
  calc E (HigherDimLFPP.ratPt q₁, HigherDimLFPP.ratPt q₂)
      ≤ E (HigherDimLFPP.ratPt q₁, x) + E (x, HigherDimLFPP.ratPt q₂) := E.triangle _ _ _
    _ ≤ E (HigherDimLFPP.ratPt q₁, x) + (E (x, y) + E (y, HigherDimLFPP.ratPt q₂)) :=
        add_le_add le_rfl (E.triangle _ _ _)
    _ < ENNReal.ofReal η + (ENNReal.ofReal ((c' : ℝ) * a) + ENNReal.ofReal η) := by
        rw [E.comm]
        exact ENNReal.add_lt_add h1 (ENNReal.add_lt_add hEa h2)
    _ = ENNReal.ofReal ((c'' : ℝ) * a) := by
        rw [← ENNReal.ofReal_add (by positivity) hηpos.le,
          ← ENNReal.ofReal_add hηpos.le (by positivity)]
        congr 1
        rw [hη]; ring

/-- **SV-21.8, countable localization by rational-pair templates.** On every
outcome where `D ω` is lower semicontinuous and `E ω` has intrinsic rational
density, every strict discrepancy at an `E`-finite pair lies in one of the
countably many rational-pair template events; hence
`S21DiscrepancyLocalization`'s covering property holds for this family
(the remaining localization to field-local annular tests is not done here). -/
theorem s21_rational_pair_localization {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (D : Ω → LSCMetric (Space d)) (E : Ω → ExtMetric (Space d)) {C : ℝ}
    (hC : 0 < C) (hdens : ∀ᵐ ω ∂μ, LocalIntrinsicRationalDensityInput (E ω)) :
    ∀ᵐ ω ∂μ, ∀ x y, E ω (x, y) ≠ ⊤ → E ω (x, y) < ENNReal.ofReal C * D ω (x, y) →
      ∃ τ, ω ∈ s21RationalPairTemplate (fun ω => (D ω).toExtMetric) E C τ := by
  filter_upwards [hdens] with ω hω x y hfin hlt
  exact s21_rational_pair_of_discrepancy (D ω) (E ω) hω hC hfin hlt

end PositiveQMetric

#print axioms PositiveQMetric.s21_discrepancy_thresholds
#print axioms PositiveQMetric.s21_lsc_product_neighborhoods
#print axioms PositiveQMetric.s21_local_tests_imply_global_lower
#print axioms PositiveQMetric.s21_exists_positive_template
#print axioms PositiveQMetric.s21_rational_pair_of_discrepancy
#print axioms PositiveQMetric.s21_rational_pair_localization
