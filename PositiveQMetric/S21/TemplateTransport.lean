import PositiveQMetric.S21.LocalTemplates
import PositiveQMetric.S19.ReferenceMeasurable
import PositiveQMetric.S14.B_Scaling
import PositiveQMetric.S13.CrossingLaw

/-!
# SV-21.8: covariance transport of the field-local template

Theorem 13.46, paper p. 96, text lines 5071–5072: "Translate and dilate that
fixed annular template to locate its trials inside the designated boxes. Exact
covariance transports its positive probability to every scale."

* `s21_measurableSet_template`: the template predicate is a Borel set of
  metric pairs in the A.4 epigraph topology (A.2: compactly constrained
  internal distances are jointly lower semicontinuous; the strip test is a
  minimum over the compact strips).
* `s21_template_scale_iff`: if `D(z + r x, z + r y) = lam D'(x, y)` and the same for
  `E, E'`, the template of `(D, E)` at the dilated geometry with threshold `lam a`
  holds iff the template of `(D', E')` holds at the original geometry with
  threshold `a` (actual internal distances transform by the same factor,
  `S14.internal_image_of_dist_eq`).
* `s21_template_transport`: for strong assignments, under the canonical law,
  the template at centre `z`, scale `r`, with threshold `a · s_r(z)` in the
  local unit `s_r(z) = r^{ξQ} exp(ξ h_r(z))`, has exactly the probability of
  the unit template (exact covariance, `S13.ae_strong_similarity`, and the
  scaling law of the normalized field).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

open Assembly HigherDimLQGMetric

section Measurable

variable {d : ℕ}

attribute [local instance] s19_metricTopology s19_metricMeasurableSpace

local instance s21LscMetricBorel : BorelSpace (LSCMetric (Space d)) := ⟨rfl⟩

theorem s21_lscMetric_eval_lsc :
    LowerSemicontinuous (fun p : LSCMetric (Space d) × (Space d × Space d) => p.1 p.2) := by
  have he : Continuous (s19_metricEpigraph (X := Space d)) := continuous_induced_dom
  exact Appendix.EpigraphFun.lowerSemicontinuous_eval.comp (he.prodMap continuous_id)

/-- A.2: compactly constrained internal distances are jointly lower
semicontinuous in the metric (epigraph topology) and the endpoints. -/
theorem s21_internal_compact_joint_lsc {K : Set (Space d)} (hK : IsCompact K) :
    LowerSemicontinuous (fun p : LSCMetric (Space d) × (Space d × Space d) =>
      internalEDist (p.1.toExtMetric.pt '' K) (p.1.toExtMetric.pt p.2.1)
        (p.1.toExtMetric.pt p.2.2)) := by
  let m : LSCMetric (Space d) → EMetricSpace (Space d) :=
    fun D => (inferInstance : EMetricSpace D.toExtMetric.Space)
  have hm : LowerSemicontinuous (fun p : LSCMetric (Space d) × (Space d × Space d) =>
      Appendix.testedDistance (m p.1) p.2.1 p.2.2) := s21_lscMetric_eval_lsc
  have h := Appendix.lemmaA2_compact_internal_lsc m hm hK
  convert h using 2 with p
  unfold Appendix.testedInternalDistance
  congr 1
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hy
    exact ⟨y, hy, rfl⟩

theorem s21_strips_isCompact (c : Space d) (ρin ρout : ℝ) : IsCompact (s21Strips c ρin ρout) := by
  have hf : Continuous (fun x : Space d => cubicalRadius (x - c)) :=
    continuous_cubicalRadius.comp (continuous_id.sub continuous_const)
  apply (s21Ann_isCompact c (min ρin ρout) (max ρin ρout)).of_isClosed_subset
    ((isClosed_eq hf continuous_const).union (isClosed_eq hf continuous_const))
  intro x hx
  rcases hx with h | h
  · exact ⟨h ▸ min_le_left _ _, h ▸ le_max_left _ _⟩
  · exact ⟨h ▸ min_le_right _ _, h ▸ le_max_right _ _⟩

/-- The strip test equals a strict lower bound on a minimum over the compact strips. -/
theorem s21_strip_test_iff (D : LSCMetric (Space d)) (c q : Space d) {W : Set (Space d)}
    (hW : IsCompact W) (ρin ρout a : ℝ) :
    (∀ σ ∈ s21Strips c ρin ρout, ENNReal.ofReal a <
      internalEDist (D.toExtMetric.pt '' W) (D.toExtMetric.pt q) (D.toExtMetric.pt σ)) ↔
    ENNReal.ofReal a < ⨅ σ : s21Strips c ρin ρout,
      internalEDist (D.toExtMetric.pt '' W) (D.toExtMetric.pt q) (D.toExtMetric.pt (σ : Space d)) := by
  constructor
  · intro h
    rcases (s21Strips c ρin ρout).eq_empty_or_nonempty with hemp | hne
    · haveI : IsEmpty (s21Strips c ρin ρout) := by rw [hemp]; infer_instance
      rw [iInf_of_empty]
      exact ENNReal.ofReal_lt_top
    · have hlsc : LowerSemicontinuousOn (fun σ => internalEDist (D.toExtMetric.pt '' W)
          (D.toExtMetric.pt q) (D.toExtMetric.pt σ)) (s21Strips c ρin ρout) :=
        ((S15.lowerSemicontinuous_internalEDist_compact D hW).comp
          (continuous_const.prodMk continuous_id)).lowerSemicontinuousOn _
      obtain ⟨σ₀, hσ₀, hmin⟩ := hlsc.exists_isMinOn hne (s21_strips_isCompact c ρin ρout)
      exact lt_of_lt_of_le (h σ₀ hσ₀) (le_iInf fun σ => hmin σ.2)
  · intro h σ hσ
    exact lt_of_lt_of_le h (iInf_le_of_le ⟨σ, hσ⟩ le_rfl)

/-- The strip minimum is lower semicontinuous in the metric. -/
theorem s21_strip_min_lsc (c q : Space d) {W : Set (Space d)} (hW : IsCompact W) (ρin ρout : ℝ) :
    LowerSemicontinuous (fun D : LSCMetric (Space d) => ⨅ σ : s21Strips c ρin ρout,
      internalEDist (D.toExtMetric.pt '' W) (D.toExtMetric.pt q) (D.toExtMetric.pt (σ : Space d))) := by
  haveI : CompactSpace (s21Strips c ρin ρout) :=
    isCompact_iff_compactSpace.mp (s21_strips_isCompact c ρin ρout)
  exact Appendix.lowerSemicontinuous_iInf_compact_parameter
    (f := fun p : LSCMetric (Space d) × s21Strips c ρin ρout =>
      internalEDist (p.1.toExtMetric.pt '' W) (p.1.toExtMetric.pt q)
        (p.1.toExtMetric.pt (p.2 : Space d)))
    ((s21_internal_compact_joint_lsc hW).comp
      (continuous_fst.prodMk (continuous_const.prodMk (continuous_subtype_val.comp continuous_snd))))

/-- **The template predicate is Borel** in the pair of metrics. -/
theorem s21_measurableSet_template (q₁ q₂ c : Space d) (c'' a ρin ρout : ℝ) :
    MeasurableSet {DE : LSCMetric (Space d) × LSCMetric (Space d) |
      S21LocalTemplate DE.1.toExtMetric DE.2.toExtMetric q₁ q₂ c c'' a ρin ρout} := by
  have hB := s21Ann_isCompact c ρin ρout
  have hB' := s21Ann_isCompact c (ρin / 2) (2 * ρout)
  have hf (K : Set (Space d)) (hK : IsCompact K) (x y : Space d) :
      Measurable (fun D : LSCMetric (Space d) =>
        internalEDist (D.toExtMetric.pt '' K) (D.toExtMetric.pt x) (D.toExtMetric.pt y)) :=
    ((s21_internal_compact_joint_lsc hK).comp
      (continuous_id.prodMk (continuous_const (y := (x, y))))).measurable
  have hset : {DE : LSCMetric (Space d) × LSCMetric (Space d) |
      S21LocalTemplate DE.1.toExtMetric DE.2.toExtMetric q₁ q₂ c c'' a ρin ρout} =
      {DE | internalEDist (DE.2.toExtMetric.pt '' s21Ann c (ρin / 2) (2 * ρout))
          (DE.2.toExtMetric.pt q₁) (DE.2.toExtMetric.pt q₂) < ENNReal.ofReal (c'' * a)} ∩
      ({DE | ENNReal.ofReal a < internalEDist (DE.1.toExtMetric.pt '' s21Ann c ρin ρout)
          (DE.1.toExtMetric.pt q₁) (DE.1.toExtMetric.pt q₂)} ∩
      ({DE | ENNReal.ofReal a < ⨅ σ : s21Strips c ρin ρout,
          internalEDist (DE.1.toExtMetric.pt '' s21Ann c (ρin / 2) (2 * ρout))
            (DE.1.toExtMetric.pt q₁) (DE.1.toExtMetric.pt (σ : Space d))} ∩
       {DE | ENNReal.ofReal a < ⨅ σ : s21Strips c ρin ρout,
          internalEDist (DE.1.toExtMetric.pt '' s21Ann c (ρin / 2) (2 * ρout))
            (DE.1.toExtMetric.pt q₂) (DE.1.toExtMetric.pt (σ : Space d))})) := by
    ext DE
    simp only [mem_ofPred_eq, mem_inter_iff, S21LocalTemplate]
    rw [← s21_strip_test_iff DE.1 c q₁ hB' ρin ρout a,
      ← s21_strip_test_iff DE.1 c q₂ hB' ρin ρout a]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, fun σ hσ => (h3 σ hσ).1, fun σ hσ => (h3 σ hσ).2⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, fun σ hσ => ⟨h3 σ hσ, h4 σ hσ⟩⟩
  rw [hset]
  refine (measurableSet_lt ((hf _ hB' q₁ q₂).comp measurable_snd) measurable_const).inter
    ((measurableSet_lt measurable_const ((hf _ hB q₁ q₂).comp measurable_fst)).inter
      ((measurableSet_lt measurable_const
        ((s21_strip_min_lsc c q₁ hB' ρin ρout).measurable.comp measurable_fst)).inter
       (measurableSet_lt measurable_const
        ((s21_strip_min_lsc c q₂ hB' ρin ρout).measurable.comp measurable_fst))))

/-- The template event of a pair of Borel rules is a measurable set of fields. -/
theorem s21_measurableSet_template_rule (p : Parameters) (D E : Rule p) (hD : BorelRule D)
    (hE : BorelRule E) (q₁ q₂ c : Space p.d) (c'' a ρin ρout : ℝ) :
    MeasurableSet {h : Distribution p.d |
      S21LocalTemplate (D h).toExtMetric (E h).toExtMetric q₁ q₂ c c'' a ρin ρout} := by
  have hm : Measurable (fun h : Distribution p.d => (D h, E h)) :=
    (s19_measurable_rule p D hD).prodMk (s19_measurable_rule p E hE)
  exact hm (s21_measurableSet_template q₁ q₂ c c'' a ρin ρout)

end Measurable

/-- The dilation `x ↦ z + r x` as an equivalence. -/
def s21Dilation {d : ℕ} (r : Scale) (z : Space d) : Space d ≃ Space d where
  toFun x := z + r.1 • x
  invFun y := r.1⁻¹ • (y - z)
  left_inv x := by simp [smul_smul, inv_mul_cancel₀ r.2.ne']
  right_inv y := by simp [smul_smul, mul_inv_cancel₀ r.2.ne']

theorem s21_cubicalRadius_smul {d : ℕ} {r : ℝ} (hr : 0 < r) (v : Space d) :
    cubicalRadius (r • v) = r * cubicalRadius v := by
  unfold cubicalRadius
  have : (fun i : Fin d => (r • v) i) = r • (fun i : Fin d => v i) := by
    funext i; simp
  rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos hr]

theorem s21_dilation_sub {d : ℕ} (r : Scale) (z x y : Space d) :
    s21Dilation r z x - s21Dilation r z y = r.1 • (x - y) := by
  simp [s21Dilation, smul_sub]

theorem s21_dilation_image_ann {d : ℕ} (r : Scale) (z c : Space d) (ρin ρout : ℝ) :
    s21Dilation r z '' s21Ann c ρin ρout =
      s21Ann (s21Dilation r z c) (r.1 * ρin) (r.1 * ρout) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp only [s21Ann, mem_ofPred_eq, s21_dilation_sub, s21_cubicalRadius_smul r.2]
    exact ⟨mul_le_mul_of_nonneg_left hx.1 r.2.le, mul_le_mul_of_nonneg_left hx.2 r.2.le⟩
  · intro hy
    refine ⟨(s21Dilation r z).symm y, ?_, (s21Dilation r z).apply_symm_apply y⟩
    have hsub := s21_dilation_sub r z ((s21Dilation r z).symm y) c
    rw [(s21Dilation r z).apply_symm_apply y] at hsub
    simp only [s21Ann, mem_ofPred_eq] at hy ⊢
    rw [hsub, s21_cubicalRadius_smul r.2] at hy
    exact ⟨le_of_mul_le_mul_left hy.1 r.2, le_of_mul_le_mul_left hy.2 r.2⟩

theorem s21_dilation_mem_strips {d : ℕ} (r : Scale) (z c x : Space d) (ρin ρout : ℝ) :
    s21Dilation r z x ∈ s21Strips (s21Dilation r z c) (r.1 * ρin) (r.1 * ρout) ↔
      x ∈ s21Strips c ρin ρout := by
  simp only [s21Strips, mem_ofPred_eq, s21_dilation_sub, s21_cubicalRadius_smul r.2]
  constructor
  · rintro (h | h)
    · exact Or.inl (mul_left_cancel₀ r.2.ne' h)
    · exact Or.inr (mul_left_cancel₀ r.2.ne' h)
  · rintro (h | h)
    · exact Or.inl (by rw [h])
    · exact Or.inr (by rw [h])

/-- **Scaling of the template.** -/
theorem s21_template_scale_iff (p : Parameters) (D D' E E' : MetricValue p) (r : Scale)
    (z : Space p.d) {lam : ℝ} (hlam : 0 < lam)
    (hD : ∀ x y, D (s21Dilation r z x, s21Dilation r z y) = ENNReal.ofReal lam * D' (x, y))
    (hE : ∀ x y, E (s21Dilation r z x, s21Dilation r z y) = ENNReal.ofReal lam * E' (x, y))
    (q₁ q₂ c : Space p.d) (c'' a ρin ρout : ℝ) :
    S21LocalTemplate D.toExtMetric E.toExtMetric (s21Dilation r z q₁) (s21Dilation r z q₂)
        (s21Dilation r z c) c'' (lam * a) (r.1 * ρin) (r.1 * ρout) ↔
      S21LocalTemplate D'.toExtMetric E'.toExtMetric q₁ q₂ c c'' a ρin ρout := by
  have hlam0 : ENNReal.ofReal lam ≠ 0 := (ENNReal.ofReal_pos.mpr hlam).ne'
  have hlamt : ENNReal.ofReal lam ≠ ⊤ := ENNReal.ofReal_ne_top
  set e := s21Dilation r z
  have hint (F F' : MetricValue p) (hF : ∀ x y, F (e x, e y) = ENNReal.ofReal lam * F' (x, y))
      (U : Set (Space p.d)) (x y : Space p.d) :
      internalEDist (F.toExtMetric.pt '' (e '' U)) (F.toExtMetric.pt (e x)) (F.toExtMetric.pt (e y)) =
        ENNReal.ofReal lam * internalEDist (F'.toExtMetric.pt '' U) (F'.toExtMetric.pt x)
          (F'.toExtMetric.pt y) :=
    S14.internal_image_of_dist_eq F' F e hlam0 hlamt hF U x y
  have hB : s21Ann (e c) (r.1 * ρin) (r.1 * ρout) = e '' s21Ann c ρin ρout :=
    (s21_dilation_image_ann r z c ρin ρout).symm
  have hB' : s21Ann (e c) (r.1 * ρin / 2) (2 * (r.1 * ρout)) = e '' s21Ann c (ρin / 2) (2 * ρout) := by
    rw [s21_dilation_image_ann r z c (ρin / 2) (2 * ρout)]
    congr 1 <;> ring
  have hscale (x : ℝ) : ENNReal.ofReal (lam * x) = ENNReal.ofReal lam * ENNReal.ofReal x := by
    rcases le_or_gt 0 x with hx | hx
    · exact ENNReal.ofReal_mul hlam.le
    · rw [ENNReal.ofReal_of_nonpos (by nlinarith), ENNReal.ofReal_of_nonpos hx.le, mul_zero]
  have hlt (x : ℝ) (X : ℝ≥0∞) :
      ENNReal.ofReal (lam * x) < ENNReal.ofReal lam * X ↔ ENNReal.ofReal x < X := by
    rw [hscale]; exact ENNReal.mul_lt_mul_iff_right hlam0 hlamt
  have hlt' (x : ℝ) (X : ℝ≥0∞) :
      ENNReal.ofReal lam * X < ENNReal.ofReal (lam * x) ↔ X < ENNReal.ofReal x := by
    rw [hscale]; exact ENNReal.mul_lt_mul_iff_right hlam0 hlamt
  unfold S21LocalTemplate
  rw [hB', hB, hint E E' hE, hint D D' hD,
    show c'' * (lam * a) = lam * (c'' * a) by ring, hlt' (c'' * a), hlt a]
  apply and_congr_right'
  apply and_congr_right'
  constructor
  · intro h σ hσ
    have := h (e σ) ((s21_dilation_mem_strips r z c σ ρin ρout).mpr hσ)
    rw [hint D D' hD, hint D D' hD, hlt a, hlt a] at this
    exact this
  · intro h σ' hσ'
    obtain ⟨σ, rfl⟩ := e.surjective σ'
    have hσ := (s21_dilation_mem_strips r z c σ ρin ρout).mp hσ'
    rw [hint D D' hD, hint D D' hD, hlt a, hlt a]
    exact h σ hσ

/-- **SV-21.8, covariance transport.** For strong assignments `D, E`, under the
canonical law, the template at centre `z`, scale `r` (points, centre and radii
dilated) with threshold `a · s_r(z)` in the local unit
`s_r(z) = r^{ξQ} exp(ξ h_r(z))` has exactly the probability of the unit
template. -/
theorem s21_template_transport (p : Parameters) (D E : Rule p) (hD : Strong p D)
    (hE : Strong p E) (r : Scale) (z : Space p.d) (q₁ q₂ c : Space p.d) (c'' a ρin ρout : ℝ) :
    HigherDimLQGMetric.normLGFLaw p.d {h | S21LocalTemplate (D h).toExtMetric (E h).toExtMetric
        (s21Dilation r z q₁) (s21Dilation r z q₂) (s21Dilation r z c) c''
        ((r.1 ^ (p.ξ.1 * Q p) * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h r.1 z)) * a)
        (r.1 * ρin) (r.1 * ρout)} =
      HigherDimLQGMetric.normLGFLaw p.d {h | S21LocalTemplate (D h).toExtMetric (E h).toExtMetric
        q₁ q₂ c c'' a ρin ρout} := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, hnorm, hplus⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  haveI := hprob
  set μ := HigherDimLQGMetric.normLGFLaw p.d
  set g : Distribution p.d → Distribution p.d := fun h =>
    HigherDimLQGMetric.addConst (HigherDimLQGMetric.affineComp r.1 z h)
      (-HigherDimLQGMetric.sphereAvg h r.1 z) with hgdef
  have hsimD := S13.ae_strong_similarity p D hD.2.1 (Q p) μ id hnorm r z (hD.2.2 μ id hplus r z)
  have hsimE := S13.ae_strong_similarity p E hE.2.1 (Q p) μ id hnorm r z (hE.2.2 μ id hplus r z)
  have hg : Measurable g := (hnorm.1.measurable.affineComp r.1 z).addConst
    ((HigherDimLQGMetric.measurable_sphereAvg_left r.1 z).comp hnorm.1.measurable).neg
  have hmap : μ.map g = μ := by
    have := hnorm.map_affineComp_sub_sphereAvg hd2 r.2 z
    simpa [Measure.map_id] using this
  set S := {h : Distribution p.d | S21LocalTemplate (D h).toExtMetric (E h).toExtMetric
    q₁ q₂ c c'' a ρin ρout} with hS
  have hSm : MeasurableSet S :=
    s21_measurableSet_template_rule p D E hD.2.1.borel hE.2.1.borel q₁ q₂ c c'' a ρin ρout
  have hae : {h | S21LocalTemplate (D h).toExtMetric (E h).toExtMetric
        (s21Dilation r z q₁) (s21Dilation r z q₂) (s21Dilation r z c) c''
        ((r.1 ^ (p.ξ.1 * Q p) * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h r.1 z)) * a)
        (r.1 * ρin) (r.1 * ρout)} =ᵐ[μ] g ⁻¹' S := by
    filter_upwards [hsimD, hsimE] with h hDh hEh
    have hlam : 0 < r.1 ^ (p.ξ.1 * Q p) * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h r.1 z) :=
      mul_pos (Real.rpow_pos_of_pos r.2 _) (Real.exp_pos _)
    have := s21_template_scale_iff p (D h) (D (g h)) (E h) (E (g h)) r z hlam
      (fun x y => hDh x y) (fun x y => hEh x y) q₁ q₂ c c'' a ρin ρout
    exact propext this
  rw [measure_congr hae, ← Measure.map_apply hg hSm, hmap]

end PositiveQMetric

#print axioms PositiveQMetric.s21_internal_compact_joint_lsc
#print axioms PositiveQMetric.s21_strip_test_iff
#print axioms PositiveQMetric.s21_measurableSet_template
#print axioms PositiveQMetric.s21_measurableSet_template_rule
#print axioms PositiveQMetric.s21_template_scale_iff
#print axioms PositiveQMetric.s21_template_transport
