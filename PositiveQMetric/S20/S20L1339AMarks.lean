import PositiveQMetric.S20.S20Block
import PositiveQMetric.S21.TemplateTransport
import PositiveQMetric.Prelim.E24LocalVersion
import PositiveQMetric.Field.AnnularCount

/-!
# S20-L1339A (helpers): strict local marks, amplified, as local events

Paper: Lemma 13.39 (p. 89–90, text 4712–4777): its premise "a strict local mark of the form
(13.13) has positive probability" (4712) and its amplification sentence "Amplify local marked
configurations in every catalog box as in Lemma 13.28, with total failure as small as desired"
(4749–4750).

Field 3's premise is the positive probability of the local template `i15S21Template`
(`S21LocalTemplate`: canonical internal distance `< c'' a`, competitor internal distance `> a`,
exit strips, around the far centre `N e₁`, radii `1, 3N`). This file proves:

* **Locality modulo constants** (`s20l_template_local`): the unit template is a.e. equal to an
  event of the field modulo constants on any open `J` containing the unit averaging sphere and the
  template's buffer (PreStrong locality + Lemma A.8, `e24_localVersion_of_fiber`).
* **Transport** (`s20l_templateAt_local`): by exact covariance the template at centre `z` and
  scale `r` (`s20lTemplateAt`, threshold `a s_r(z)`) has the unit probability and is local to
  `affinePt r z '' J`.
* **Lemma 2.3 across separated scales** (`s20l_all_fail`, `s20l_ae_exists_success`): events local
  to `ann x (a₀ r_i) (b₀ r_i)`, `r_i = r₀ 2^{-L i}`, each failing with probability `≤ q < 1`, all
  fail with probability `≤ q^{n/2}`; so one of them succeeds almost surely. No smallness of `q`.
* **Dense marks** (`s20l_ae_marks`): almost surely, near every rational point and below every
  scale, a transported template occurs.
* **The marks package** (`S20L1339AMarks`, `s20l_marks_of_template`) for field 3's template,
  with Lemma 2.3's centre at the hole point `s20lHole = N e₁ + e₁/4`.
* **Finite catalogs** (`s20l_marks_catalog`): for any finite catalog of rational points and scale
  caps, finitely many trials give one event of the field modulo constants near the catalog, of
  failure `≤ ε`, on which every catalog entry carries a mark.

See `planning/reports/S20-L1339A.md`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-- Two fields with the same restriction to `V`, both satisfying the locality identity of a
rule on `V`, have the same internal metric on `V`. -/
theorem s20l_sameInternal (p : Parameters) (R : Rule p) (V : TopologicalSpace.Opens (Space p.d))
    (FR : HigherDimLQGMetric.DistOn V → (V × V → ℝ≥0∞)) {h h' : Distribution p.d}
    (hh : ∀ z : V × V, internal (R h) V z.1 z.2 = FR (restrictTo V h) z)
    (hh' : ∀ z : V × V, internal (R h') V z.1 z.2 = FR (restrictTo V h') z)
    (hres : restrictTo V h = restrictTo V h') :
    E24SameInternal (R h).toExtMetric (R h').toExtMetric (V : Set (Space p.d)) := by
  intro x hx y hy
  have e1 := hh (⟨x, hx⟩, ⟨y, hy⟩)
  have e2 := hh' (⟨x, hx⟩, ⟨y, hy⟩)
  rw [hres] at e1
  exact e1.trans e2.symm

/-- **Locality of the unit template** (modulo constants). For PreStrong rules `D, E`, the
field-local template event at unit scale (threshold `a` in the unit of the normalized field) is
almost surely equal to an event of the field modulo constants on any open `J` containing the
unit averaging sphere and an open `V ⊆ J` containing the template's buffer annulus. -/
theorem s20l_template_local (p : Parameters) (D E : Rule p) (hD : PreStrong p D)
    (hE : PreStrong p E) (q₁ q₂ c : Space p.d) (c'' a ρin ρout : ℝ) (hρin : 0 < ρin)
    (J V : TopologicalSpace.Opens (Space p.d)) (hVJ : V ≤ J)
    (hS : Metric.sphere (0 : Space p.d) 1 ⊆ J)
    (hAV : s21Ann c (ρin / 2) (2 * ρout) ⊆ V) :
    ∃ F : Set (Distribution p.d),
      MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d) J] F ∧
      {h : Distribution p.d | S21LocalTemplate (D h).toExtMetric (E h).toExtMetric
        q₁ q₂ c c'' a ρin ρout} =ᵐ[normLGFLaw p.d] F := by
  set Ev := {h : Distribution p.d | S21LocalTemplate (D h).toExtMetric (E h).toExtMetric
    q₁ q₂ c c'' a ρin ρout} with hEv
  have hmeas : NullMeasurableSet Ev (i11Law p) :=
    (s21_measurableSet_template_rule p D E hD.borel hE.borel q₁ q₂ c c'' a ρin ρout).nullMeasurableSet
  have hid := i11_isNormalizedLGF_id p
  obtain ⟨FD, -, hFD⟩ := hD.locality (i11Law p) id hid.1.isLGFPlusCont V
  obtain ⟨FE, -, hFE⟩ := hE.locality (i11Law p) id hid.1.isLGFPlusCont V
  let Good : Distribution p.d → Prop := fun h => sphereAvg h 1 0 = 0 ∧
    (∀ z : V × V, internal (D h) V z.1 z.2 = FD (restrictTo V h) z) ∧
    (∀ z : V × V, internal (E h) V z.1 z.2 = FE (restrictTo V h) z)
  have hGood : ∀ᵐ h ∂i11Law p, Good h := by
    filter_upwards [hid.2, hFD, hFE] with h h0 h1 h2
    exact ⟨h0, h1, h2⟩
  have hBA : s21Ann c ρin ρout ⊆ s21Ann c (ρin / 2) (2 * ρout) := by
    intro x hx
    have h1 := hx.1
    have h2 := hx.2
    have h0 : 0 ≤ cubicalRadius (x - c) := norm_nonneg _
    exact ⟨by linarith, by linarith⟩
  have hBV : s21Ann c ρin ρout ⊆ V := hBA.trans hAV
  obtain ⟨F, hFm, hFeq⟩ := e24_localVersion_of_fiber p hVJ 0 one_pos hS Ev hmeas Good hGood
    (by
      intro h h' hg hg' hrec
      have hres : restrictTo V h = restrictTo V h' := by
        have h0 := hrec
        simp only [e24Recentered, hg.1, hg'.1, neg_zero, addConst_zero] at h0
        exact h0
      have sD := s20l_sameInternal p D V FD hg.2.1 hg'.2.1 hres
      have sE := s20l_sameInternal p E V FE hg.2.2 hg'.2.2 hres
      have eDA : ∀ x y, internalEDist ((D h').toExtMetric.pt '' s21Ann c (ρin / 2) (2 * ρout))
          ((D h').toExtMetric.pt x) ((D h').toExtMetric.pt y) =
          internalEDist ((D h).toExtMetric.pt '' s21Ann c (ρin / 2) (2 * ρout))
          ((D h).toExtMetric.pt x) ((D h).toExtMetric.pt y) :=
        fun x y => e24_internal_eq_of_sameInternal hAV sD x y
      have eDB : ∀ x y, internalEDist ((D h').toExtMetric.pt '' s21Ann c ρin ρout)
          ((D h').toExtMetric.pt x) ((D h').toExtMetric.pt y) =
          internalEDist ((D h).toExtMetric.pt '' s21Ann c ρin ρout)
          ((D h).toExtMetric.pt x) ((D h).toExtMetric.pt y) :=
        fun x y => e24_internal_eq_of_sameInternal hBV sD x y
      have eEA : ∀ x y, internalEDist ((E h').toExtMetric.pt '' s21Ann c (ρin / 2) (2 * ρout))
          ((E h').toExtMetric.pt x) ((E h').toExtMetric.pt y) =
          internalEDist ((E h).toExtMetric.pt '' s21Ann c (ρin / 2) (2 * ρout))
          ((E h).toExtMetric.pt x) ((E h).toExtMetric.pt y) :=
        fun x y => e24_internal_eq_of_sameInternal hAV sE x y
      simp only [hEv, mem_ofPred_eq, S21LocalTemplate, eDA, eDB, eEA])
  exact ⟨F, hFm, hFeq⟩

/-! ### Transport to every centre and scale -/

/-- The pulled-back test function of a function supported in `S` is supported in the image of
`S` under `x ↦ r x + w`. -/
theorem s20l_support_pull {d : ℕ} {r : ℝ} (hr : 0 < r) (w : Space d) {S : Set (Space d)}
    (φ : TestRd0 d) (hs : tsupport (φ.1 : Space d → ℝ) ⊆ S) :
    tsupport ((testAffinePull0 r w φ).1 : Space d → ℝ) ⊆ affinePt r w '' S := by
  rw [testAffinePull0_val, tsupport_testAffinePull hr.ne']
  exact image_mono hs

/-- **Locality of the rescaled field, any determining set.** The preimage under
`g ↦ g(r · + w) + f g` of an event of the field modulo constants on `S` is an event of the field
modulo constants on `r S + w`. -/
theorem s20l_rescaled_local {d : ℕ} {r : ℝ} (hr : 0 < r) (w : Space d) {S : Set (Space d)}
    (f : Distribution d → ℝ) {G : Set (Distribution d)}
    (hG : MeasurableSet[restrictionSigma (id : Distribution d → Distribution d) S] G) :
    MeasurableSet[restrictionSigma (id : Distribution d → Distribution d) (affinePt r w '' S)]
      ((fun g => addConst (affineComp r w g) (f g)) ⁻¹' G) := by
  obtain ⟨T, hT, rfl⟩ := hG
  have hsrc : Measurable[restrictionSigma (id : Distribution d → Distribution d)
      (affinePt r w '' S)]
      (fun g (ψ : {ψ : TestRd0 d // tsupport (ψ.1 : Space d → ℝ) ⊆ affinePt r w '' S}) =>
        id g ψ.1.1) := Measurable.of_comap_le le_rfl
  have hm : Measurable[restrictionSigma (id : Distribution d → Distribution d)
      (affinePt r w '' S)]
      (fun g (φ : {φ : TestRd0 d // tsupport (φ.1 : Space d → ℝ) ⊆ S}) =>
        id (addConst (affineComp r w g) (f g)) φ.1.1) := by
    refine (@measurable_pi_iff _ _ _
      (restrictionSigma (id : Distribution d → Distribution d) (affinePt r w '' S)) _ _).2
      fun φ => ?_
    let ψ : {ψ : TestRd0 d // tsupport (ψ.1 : Space d → ℝ) ⊆ affinePt r w '' S} :=
      ⟨testAffinePull0 r w φ.1, s20l_support_pull hr w φ.1 φ.2⟩
    have heq : (fun g => id (addConst (affineComp r w g) (f g)) φ.1.1) =
        fun g : Distribution d => (r ^ d)⁻¹ * (id g : Distribution d) ψ.1.1 := by
      funext g
      simp only [id]
      rw [addConst_apply_testRd0, affineComp_apply]
      rfl
    rw [heq]
    exact ((measurable_pi_apply ψ).comp hsrc).const_mul _
  exact hm hT

/-- The image of a Euclidean annulus under `x ↦ r x + w`. -/
theorem s20l_affine_image_ann {d : ℕ} {r : ℝ} (hr : 0 < r) (w x₀ : Space d) (a b : ℝ) :
    affinePt r w '' ann x₀ a b ⊆ ann (r • x₀ + w) (a * r) (b * r) := by
  rintro y ⟨x, hx, rfl⟩
  have heq : ‖affinePt r w x - (r • x₀ + w)‖ = r * ‖x - x₀‖ := by
    rw [affinePt_apply, show r • x + w - (r • x₀ + w) = r • (x - x₀) by
      rw [smul_sub]; abel, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  change a * r < ‖affinePt r w x - (r • x₀ + w)‖ ∧ ‖affinePt r w x - (r • x₀ + w)‖ < b * r
  rw [heq]
  have h := hx
  change a < ‖x - x₀‖ ∧ ‖x - x₀‖ < b at h
  constructor <;> nlinarith [h.1, h.2]

/-- The recentred rescaled field `h ↦ h(r · + z) - h_r(z)`; its law is the normalized law. -/
def s20lRecentre {d : ℕ} (r : ℝ) (z : Space d) (h : Distribution d) : Distribution d :=
  addConst (affineComp r z h) (-sphereAvg h r z)

/-- The field-local template transported to centre `z` and scale `r`: points, far centre and radii
dilated by `x ↦ z + r x`, threshold `a s_r(z)` in the local unit
`s_r(z) = r^{ξQ} e^{ξ h_r(z)}` (exactly the transported event of `s21_template_transport`). -/
def s20lTemplateAt (p : Parameters) (D E : Rule p) (q₁ q₂ c : Space p.d) (c'' a ρin ρout : ℝ)
    (r : Scale) (z : Space p.d) : Set (Distribution p.d) :=
  {h | S21LocalTemplate (D h).toExtMetric (E h).toExtMetric
    (s21Dilation r z q₁) (s21Dilation r z q₂) (s21Dilation r z c) c''
    ((r.1 ^ (p.ξ.1 * Q p) * Real.exp (p.ξ.1 * sphereAvg h r.1 z)) * a)
    (r.1 * ρin) (r.1 * ρout)}

/-- The unit template event. -/
def s20lTemplate (p : Parameters) (D E : Rule p) (q₁ q₂ c : Space p.d) (c'' a ρin ρout : ℝ) :
    Set (Distribution p.d) :=
  {h | S21LocalTemplate (D h).toExtMetric (E h).toExtMetric q₁ q₂ c c'' a ρin ρout}

/-- The recentred rescaled field is measurable and has the normalized law. -/
theorem s20l_recentre_mp (p : Parameters) (r : Scale) (z : Space p.d) :
    MeasurePreserving (s20lRecentre r.1 z) (normLGFLaw p.d) (normLGFLaw p.d) := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, hnorm, hplus⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have hg : Measurable (s20lRecentre (d := p.d) r.1 z) :=
    (hnorm.1.measurable.affineComp r.1 z).addConst
      ((HigherDimLQGMetric.measurable_sphereAvg_left r.1 z).comp hnorm.1.measurable).neg
  refine ⟨hg, ?_⟩
  have := hnorm.map_affineComp_sub_sphereAvg hd2 r.2 z
  simp only [Measure.map_id] at this
  exact this

/-- **Transport identity.** For strong rules, the transported template is almost surely the
preimage of the unit template under the recentred rescaling (exact covariance). -/
theorem s20l_templateAt_ae (p : Parameters) (D E : Rule p) (hD : Strong p D) (hE : Strong p E)
    (q₁ q₂ c : Space p.d) (c'' a ρin ρout : ℝ) (r : Scale) (z : Space p.d) :
    s20lTemplateAt p D E q₁ q₂ c c'' a ρin ρout r z =ᵐ[normLGFLaw p.d]
      s20lRecentre r.1 z ⁻¹' s20lTemplate p D E q₁ q₂ c c'' a ρin ρout := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, hnorm, hplus⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  set μ := HigherDimLQGMetric.normLGFLaw p.d
  have hsimD := S13.ae_strong_similarity p D hD.2.1 (Q p) μ id hnorm r z (hD.2.2 μ id hplus r z)
  have hsimE := S13.ae_strong_similarity p E hE.2.1 (Q p) μ id hnorm r z (hE.2.2 μ id hplus r z)
  filter_upwards [hsimD, hsimE] with h hDh hEh
  have hlam : 0 < r.1 ^ (p.ξ.1 * Q p) * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg h r.1 z) :=
    mul_pos (Real.rpow_pos_of_pos r.2 _) (Real.exp_pos _)
  have := s21_template_scale_iff p (D h) (D (s20lRecentre r.1 z h)) (E h)
    (E (s20lRecentre r.1 z h)) r z hlam
    (fun x y => hDh x y) (fun x y => hEh x y) q₁ q₂ c c'' a ρin ρout
  exact propext this

/-- **Local version of the transported template.** If the unit template is almost surely an event
of the field modulo constants on `J`, the template at `(z, r)` is almost surely an event of the
field modulo constants on `r J + z`, with the same probability. -/
theorem s20l_templateAt_local (p : Parameters) (D E : Rule p) (hD : Strong p D)
    (hE : Strong p E) (q₁ q₂ c : Space p.d) (c'' a ρin ρout : ℝ) {J : Set (Space p.d)}
    {F₀ : Set (Distribution p.d)}
    (hF₀ : MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d) J] F₀)
    (hT₀ : s20lTemplate p D E q₁ q₂ c c'' a ρin ρout =ᵐ[normLGFLaw p.d] F₀)
    (r : Scale) (z : Space p.d) :
    MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
        (affinePt r.1 z '' J)] (s20lRecentre r.1 z ⁻¹' F₀) ∧
      s20lTemplateAt p D E q₁ q₂ c c'' a ρin ρout r z =ᵐ[normLGFLaw p.d]
        s20lRecentre r.1 z ⁻¹' F₀ ∧
      normLGFLaw p.d (s20lRecentre r.1 z ⁻¹' F₀) = normLGFLaw p.d F₀ := by
  have hmp := s20l_recentre_mp p r z
  have hF₀m : MeasurableSet F₀ :=
    restrictionSigma_le_ambient measurable_id _ _ hF₀
  refine ⟨s20l_rescaled_local r.2 z (fun h => -sphereAvg h r.1 z) hF₀, ?_, hmp.measure_preimage
    hF₀m.nullMeasurableSet⟩
  exact (s20l_templateAt_ae p D E hD hE q₁ q₂ c c'' a ρin ρout r z).trans
    (hmp.quasiMeasurePreserving.preimage_ae_eq hT₀)

/-! ### Lemma 2.3: all separated scales fail with geometrically small probability -/

/-- The radii `r₀ 2^{-L i}`. -/
def s20lRad (r₀ : ℝ) (L i : ℕ) : ℝ := r₀ * (1 / 2 : ℝ) ^ (L * i)

theorem s20lRad_pos {r₀ : ℝ} (hr₀ : 0 < r₀) (L i : ℕ) : 0 < s20lRad r₀ L i := by
  unfold s20lRad; positivity

/-- **Lemma 2.3, all-fail form** (`annular_bounded_shifted` + `blockBound_bad_intersection`): for
events of the field modulo constants on the annuli `ann x (a₀ r_i) (b₀ r_i)`, `r_i = r₀ 2^{-L i}`,
with failure probabilities `≤ q`, all of the first `n` fail with probability `≤ q^{n/2}`.
`L` depends only on `(a₀, b₀)`. -/
theorem s20l_all_fail (p : Parameters) {a₀ b₀ : ℝ} (ha₀ : 0 < a₀) (hab : a₀ < b₀) :
    ∃ L : ℕ, ∀ (x : Space p.d) (r₀ : ℝ), 0 < r₀ → ∀ (F : ℕ → Set (Distribution p.d)),
      (∀ i, MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
        (ann x (a₀ * s20lRad r₀ L i) (b₀ * s20lRad r₀ L i))] (F i)) →
      ∀ q : ℝ, 0 ≤ q → q ≤ 1 → (∀ i, (normLGFLaw p.d).real (F i)ᶜ ≤ q) → ∀ n : ℕ,
        (normLGFLaw p.d).real {h | ∀ i < n, h ∉ F i} ≤ q ^ ((n : ℝ) / 2) := by
  have hd1 : 1 ≤ p.d := le_trans (by norm_num) p.dimension
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨κ, hκ, L, hL⟩ := annular_bounded_shifted hd1 ha₀ hab (p := 2) (by norm_num)
  refine ⟨L, fun x r₀ hr₀ F hF q hq hq1 hFq n => ?_⟩
  obtain ⟨hprob, hnorm, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  have hid := hnorm.1
  set r : ℕ → ℝ := fun i => s20lRad r₀ L i with hr
  have hpos : ∀ i, 0 < r i := fun i => s20lRad_pos hr₀ L i
  have hstep : ∀ i, r (i + 1) ≤ (1 / 2 : ℝ) ^ L * r i := by
    intro i
    simp only [hr, s20lRad]
    rw [mul_add, mul_one, pow_add]
    apply le_of_eq
    ring
  have hz : ∀ i, ‖(fun _ : ℕ => x) i - x‖ ≤ κ * r i := by
    intro i
    simp only [sub_self, norm_zero]
    exact (mul_pos hκ (hpos i)).le
  set U : Fin n → Set (Space p.d) := fun i => ann x (a₀ * r i) (b₀ * r i) with hU
  have hunit : ∀ Fn : Fin n → Distribution p.d → ℝ,
      (∀ i, Measurable[restrictionSigma (id : Distribution p.d → Distribution p.d) (U i)]
        (Fn i)) →
      (∀ i ω, 0 ≤ Fn i ω ∧ Fn i ω ≤ 1) →
      ∫ ω, ∏ i, Fn i ω ∂(normLGFLaw p.d) ≤
        ∏ i, (∫ ω, Fn i ω ^ (2 : ℝ) ∂(normLGFLaw p.d)) ^ (2 : ℝ)⁻¹ :=
    fun Fn hFm hF01 => hL (normLGFLaw p.d) id hid x (fun _ => x) r hpos hstep hz n U Fn
      (fun i => subset_rfl) hFm hF01
  have hb := blockBound_bad_intersection (normLGFLaw p.d)
    (fun i : Fin n => restrictionSigma (id : Distribution p.d → Distribution p.d) (U i))
    (fun i => restrictionSigma_le_ambient hid.measurable (U i)) (p := 2) two_pos hq hunit
    (fun i => (F i)ᶜ) (fun i => (hF i).compl) (fun i => hFq i) Finset.univ
  have hset : {h : Distribution p.d | ∀ i < n, h ∉ F i} =
      {ω | ∀ i ∈ (Finset.univ : Finset (Fin n)), ω ∈ (fun i : Fin n => (F i)ᶜ) i} := by
    ext h
    simp only [mem_ofPred_eq, Finset.mem_univ, true_implies, mem_compl_iff]
    constructor
    · intro hh i
      exact hh i i.2
    · intro hh i hi
      exact hh ⟨i, hi⟩
  rw [hset]
  simpa [Finset.card_univ, Fintype.card_fin] using hb

/-- `q^{n/2} → 0` for `0 ≤ q < 1`. -/
theorem s20l_tendsto_rpow_half {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) :
    Tendsto (fun n : ℕ => q ^ ((n : ℝ) / 2)) atTop (𝓝 0) := by
  have hs : 0 ≤ q ^ ((1 : ℝ) / 2) := Real.rpow_nonneg hq _
  have hs1 : q ^ ((1 : ℝ) / 2) < 1 := Real.rpow_lt_one hq hq1 (by norm_num)
  have heq : (fun n : ℕ => q ^ ((n : ℝ) / 2)) = fun n : ℕ => (q ^ ((1 : ℝ) / 2)) ^ n := by
    funext n
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq]
    congr 1
    ring
  rw [heq]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one hs hs1

/-- **Almost surely some separated scale succeeds.** -/
theorem s20l_ae_exists_success (p : Parameters) (F : ℕ → Set (Distribution p.d)) {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (hbound : ∀ n : ℕ, (normLGFLaw p.d).real {h | ∀ i < n, h ∉ F i} ≤ q ^ ((n : ℝ) / 2)) :
    ∀ᵐ h ∂normLGFLaw p.d, ∃ i, h ∈ F i := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, -, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  set μ := normLGFLaw p.d
  have hle : ∀ n : ℕ, μ {h | ∀ i, h ∉ F i} ≤ ENNReal.ofReal (q ^ ((n : ℝ) / 2)) := by
    intro n
    calc μ {h | ∀ i, h ∉ F i} ≤ μ {h | ∀ i < n, h ∉ F i} :=
          measure_mono fun h hh i _ => hh i
      _ = ENNReal.ofReal (μ.real {h | ∀ i < n, h ∉ F i}) := (ofReal_measureReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (q ^ ((n : ℝ) / 2)) := ENNReal.ofReal_le_ofReal (hbound n)
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (q ^ ((n : ℝ) / 2))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (s20l_tendsto_rpow_half hq hq1)
  have h0 : μ {h | ∀ i, h ∉ F i} = 0 :=
    le_antisymm (ge_of_tendsto' hlim hle) zero_le
  rw [ae_iff]
  simpa only [not_exists] using h0

/-! ### Geometry of the far-centre template -/

section Geometry

variable {d : ℕ}

theorem s20l_cubicalRadius_triangle (u v : Space d) :
    cubicalRadius u ≤ cubicalRadius (u - v) + cubicalRadius v := by
  unfold cubicalRadius
  have : (fun i : Fin d => u i) = (fun i : Fin d => (u - v) i) + (fun i : Fin d => v i) := by
    funext i; simp
  rw [this]
  exact norm_add_le _ _

theorem s20l_cubicalRadius_continuous : Continuous (cubicalRadius : Space d → ℝ) := by
  unfold cubicalRadius
  fun_prop

/-- The centre of the Lemma 2.3 annuli in normalized coordinates: a point of the hole of the
template annulus about the far centre, off the unit averaging sphere. -/
def s20lHole (hd : 1 ≤ d) (N : ℕ) : Space d :=
  s21FarCentre hd N + (1 / 4 : ℝ) • EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)

/-- The outer radius of the determining annulus of the template about `s20lHole`. -/
def s20lOut (d N : ℕ) : ℝ := 12 * N * Real.sqrt d + N + 2

/-- The open set carrying the template's internal metrics. -/
def s20lV (hd : 1 ≤ d) (N : ℕ) : TopologicalSpace.Opens (Space d) :=
  ⟨s21OpenAnn (s21FarCentre hd N) (3 / 8) (12 * N),
    (isOpen_lt continuous_const (s20l_cubicalRadius_continuous.comp
      (continuous_id.sub continuous_const))).inter
    (isOpen_lt (s20l_cubicalRadius_continuous.comp (continuous_id.sub continuous_const))
      continuous_const)⟩

theorem s20l_norm_single (hd : 1 ≤ d) : ‖EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)‖ = 1 := by
  simp

theorem s20lHole_eq (hd : 1 ≤ d) (N : ℕ) :
    s20lHole hd N = ((N : ℝ) + 1 / 4) • EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ) := by
  rw [s20lHole, s21FarCentre, add_smul]

theorem s20lHole_norm (hd : 1 ≤ d) (N : ℕ) : ‖s20lHole hd N‖ = N + 1 / 4 := by
  rw [s20lHole_eq, norm_smul, s20l_norm_single, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]

theorem s20lHole_sub (hd : 1 ≤ d) (N : ℕ) :
    ‖s20lHole hd N - s21FarCentre hd N‖ = 1 / 4 := by
  rw [s20lHole, add_sub_cancel_left, norm_smul, s20l_norm_single, mul_one, Real.norm_eq_abs,
    abs_of_pos (by norm_num)]

/-- The template's open buffer lies in the determining annulus about the hole point. -/
theorem s20l_V_subset (hd : 1 ≤ d) {N : ℕ} (hN : 0 < N) :
    ((s20lV hd N : TopologicalSpace.Opens (Space d)) : Set (Space d)) ⊆
      ann (s20lHole hd N) (1 / 8) (s20lOut d N) := by
  intro y hy
  obtain ⟨h1, h2⟩ := hy
  set c := s21FarCentre hd N
  set x₀ := s20lHole hd N
  have hcx : cubicalRadius (x₀ - c) ≤ 1 / 4 :=
    (s21_cubicalRadius_le_norm _).trans (s20lHole_sub hd N).le
  have htri := s20l_cubicalRadius_triangle (y - c) (x₀ - c)
  rw [show y - c - (x₀ - c) = y - x₀ by abel] at htri
  have hlow : 1 / 8 < ‖y - x₀‖ := by
    have := s21_cubicalRadius_le_norm (y - x₀)
    linarith
  have hsq : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hup1 : ‖y - c‖ ≤ Real.sqrt d * (12 * N) := by
    have := norm_le_sqrt_mul_cubicalRadius (y - c)
    have h2' : cubicalRadius (y - c) ≤ 12 * N := h2.le
    calc ‖y - c‖ ≤ Real.sqrt d * cubicalRadius (y - c) := this
      _ ≤ Real.sqrt d * (12 * N) := mul_le_mul_of_nonneg_left h2' hsq
  have hup : ‖y - x₀‖ < s20lOut d N := by
    have htr : ‖y - x₀‖ ≤ ‖y - c‖ + ‖x₀ - c‖ := by
      have := norm_sub_le (y - c) (x₀ - c)
      rwa [show y - c - (x₀ - c) = y - x₀ by abel] at this
    rw [s20lHole_sub] at htr
    unfold s20lOut
    nlinarith
  exact ⟨hlow, hup⟩

/-- The unit averaging sphere lies in the determining annulus about the hole point. -/
theorem s20l_sphere_subset (hd : 1 ≤ d) {N : ℕ} (hN : 0 < N) :
    Metric.sphere (0 : Space d) 1 ⊆ ann (s20lHole hd N) (1 / 8) (s20lOut d N) := by
  intro y hy
  have hy1 : ‖y‖ = 1 := by simpa using hy
  have hx := s20lHole_norm hd N
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hsq : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  constructor
  · have := norm_sub_norm_le (s20lHole hd N) y
    rw [norm_sub_rev] at this
    linarith
  · have := norm_sub_le y (s20lHole hd N)
    unfold s20lOut
    nlinarith

/-- The template's compact buffer `{1/2 ≤ |x - c|∞ ≤ 6N}` lies in the open set `s20lV`. -/
theorem s20l_buffer_subset (hd : 1 ≤ d) {N : ℕ} (hN : 0 < N) :
    s21Ann (s21FarCentre hd N) (1 / 2) (2 * (3 * N)) ⊆
      ((s20lV hd N : TopologicalSpace.Opens (Space d)) : Set (Space d)) := by
  intro y hy
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

end Geometry

/-! ### Strict local marks almost surely near every rational point at arbitrarily small scales -/

/-- The scale `r₀ 2^{-L i}` with `r₀ = 1/(m+1)`, as a positive scale. -/
def s20lScale (L m i : ℕ) : Scale := ⟨s20lRad (1 / ((m : ℝ) + 1)) L i, s20lRad_pos (by positivity) L i⟩

/-- **Strict local marks are dense in space and scale (general geometry).** Suppose the unit
template of the strong pair `(D, E)` has positive probability, its buffer lies in an open `V`, and
`V` and the unit averaging sphere lie in the Euclidean annulus `ann x₀ a₀ b₀`. Then there is `L`
such that almost surely, for every rational point `x` and every `m`, the template transported to
the scale `r_i = (m+1)⁻¹ 2^{-L i}` and centre `x - r_i x₀` (so that its determining annulus is
`ann x (a₀ r_i) (b₀ r_i)`) occurs for some `i`. Paper: Lemma 13.39's premise "a strict local mark
… has positive probability" (text 4712) and the amplification of Lemma 13.28 (text 4747–4750),
here by exact covariance and Lemma 2.3 across the separated scales `r_i`. -/
theorem s20l_ae_marks (p : Parameters) (D E : Rule p) (hD : Strong p D) (hE : Strong p E)
    (q₁ q₂ c : Space p.d) (c'' a ρin ρout : ℝ) (hρin : 0 < ρin) {x₀ : Space p.d} {a₀ b₀ : ℝ}
    (ha₀ : 0 < a₀) (hab : a₀ < b₀) (V : TopologicalSpace.Opens (Space p.d))
    (hVJ : (V : Set (Space p.d)) ⊆ ann x₀ a₀ b₀)
    (hS : Metric.sphere (0 : Space p.d) 1 ⊆ ann x₀ a₀ b₀)
    (hAV : s21Ann c (ρin / 2) (2 * ρout) ⊆ V)
    (hpos : 0 < normLGFLaw p.d (s20lTemplate p D E q₁ q₂ c c'' a ρin ρout)) :
    ∃ L : ℕ, ∀ᵐ h ∂normLGFLaw p.d, ∀ (x : Fin p.d → ℚ) (m : ℕ), ∃ i : ℕ,
      h ∈ s20lTemplateAt p D E q₁ q₂ c c'' a ρin ρout (s20lScale L m i)
        (HigherDimLFPP.ratPt x - (s20lScale L m i).1 • x₀) := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, -, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  set μ := normLGFLaw p.d
  let J : TopologicalSpace.Opens (Space p.d) := ⟨ann x₀ a₀ b₀, isOpen_ann x₀ a₀ b₀⟩
  obtain ⟨F₀, hF₀m, hF₀⟩ := s20l_template_local p D E hD.2.1 hE.2.1 q₁ q₂ c c'' a ρin ρout hρin
    J V hVJ hS hAV
  have hF₀amb : MeasurableSet F₀ := restrictionSigma_le_ambient measurable_id _ _ hF₀m
  obtain ⟨L, hL⟩ := s20l_all_fail p ha₀ hab
  refine ⟨L, ?_⟩
  set q : ℝ := μ.real F₀ᶜ with hqdef
  have hq0 : 0 ≤ q := measureReal_nonneg
  have hq1 : q < 1 := by
    have hP : 0 < μ F₀ := by rw [← measure_congr hF₀]; exact hpos
    have hc : μ.real F₀ᶜ = 1 - μ.real F₀ := by
      rw [measureReal_compl hF₀amb, probReal_univ]
    have hpos' : 0 < μ.real F₀ := ENNReal.toReal_pos hP.ne' (measure_ne_top _ _)
    rw [hqdef, hc]
    linarith
  have hq1' : q ≤ 1 := hq1.le
  rw [ae_all_iff]
  intro x
  rw [ae_all_iff]
  intro m
  set r₀ : ℝ := 1 / ((m : ℝ) + 1) with hr₀
  have hr₀pos : 0 < r₀ := by positivity
  set z : ℕ → Space p.d := fun i => HigherDimLFPP.ratPt x - (s20lScale L m i).1 • x₀ with hz
  set F : ℕ → Set (Distribution p.d) := fun i => s20lRecentre (s20lScale L m i).1 (z i) ⁻¹' F₀
    with hF
  have hloc : ∀ i, MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
        (affinePt (s20lScale L m i).1 (z i) '' (J : Set (Space p.d)))] (F i) ∧
      s20lTemplateAt p D E q₁ q₂ c c'' a ρin ρout (s20lScale L m i) (z i) =ᵐ[μ] F i ∧
      μ (F i) = μ F₀ := fun i =>
    s20l_templateAt_local p D E hD hE q₁ q₂ c c'' a ρin ρout hF₀m hF₀ (s20lScale L m i) (z i)
  have hFm : ∀ i, MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
      (ann (HigherDimLFPP.ratPt x) (a₀ * s20lRad r₀ L i) (b₀ * s20lRad r₀ L i))] (F i) := by
    intro i
    refine restrictionSigma_mono id ?_ _ (hloc i).1
    have hsub := s20l_affine_image_ann (s20lScale L m i).2 (z i) x₀ a₀ b₀
    have hc : (s20lScale L m i).1 • x₀ + z i = HigherDimLFPP.ratPt x := by
      simp only [hz]; abel
    rw [hc] at hsub
    exact hsub
  have hFamb : ∀ i, MeasurableSet (F i) := fun i =>
    restrictionSigma_le_ambient measurable_id _ _ (hFm i)
  have hFq : ∀ i, μ.real (F i)ᶜ ≤ q := by
    intro i
    rw [hqdef, measureReal_compl (hFamb i), measureReal_compl hF₀amb, measureReal_def (s := F i),
      measureReal_def (s := F₀), (hloc i).2.2]
  have hsucc := s20l_ae_exists_success p F hq0 hq1
    (hL (HigherDimLFPP.ratPt x) r₀ hr₀pos F hFm q hq0 hq1' hFq)
  have heq : ∀ᵐ h ∂μ, ∀ i, (h ∈ s20lTemplateAt p D E q₁ q₂ c c'' a ρin ρout (s20lScale L m i)
      (z i) ↔ h ∈ F i) := by
    rw [ae_all_iff]
    intro i
    filter_upwards [(hloc i).2.1] with h hh
    exact Iff.of_eq hh
  filter_upwards [hsucc, heq] with h ⟨i, hi⟩ hiff
  exact ⟨i, (hiff i).2 hi⟩

/-! ### The marks package, the named hypothesis and the reduction -/

/-- **Strict local marks of ratio `c''`, amplified** — the proved form of Lemma 13.39's premise
(this file). The template of the strong pair `(Dcomp, Ecan)` (`S21LocalTemplate`: canonical
internal distance `< c'' a`, competitor internal distance `> a`, exit strips) transported to any
centre `z` and scale `r` (threshold `a s_r(z)`, `s21Dilation`) is
* almost surely an event of the field modulo constants on `ann (r x₀ + z) (a₀ r) (b₀ r)`
  (`local_at`),
* of the same positive probability as at unit scale (`prob_at`, `prob_pos`), and
* almost surely, near every rational point `x` and below every scale `1/(m+1)`, it occurs at one of
  the separated scales `r_i = (m+1)⁻¹ 2^{-L i}` with centre `x - r_i x₀` (`dense`), so that its
  determining annulus is `ann x (a₀ r_i) (b₀ r_i)`. -/
structure S20L1339AMarks (p : Parameters) (Ecan Dcomp : Rule p) (q₁ q₂ c : Space p.d)
    (c'' a ρin ρout : ℝ) (x₀ : Space p.d) (a₀ b₀ : ℝ) (L : ℕ) : Prop where
  a_pos : 0 < a
  ρin_pos : 0 < ρin
  ρ_lt : ρin < ρout
  q₁_mem : q₁ ∈ s21OpenAnn c ρin ρout
  q₂_mem : q₂ ∈ s21OpenAnn c ρin ρout
  a₀_pos : 0 < a₀
  a₀_lt : a₀ < b₀
  local_at : ∀ (r : Scale) (z : Space p.d), ∃ F : Set (Distribution p.d),
    MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
      (ann (r.1 • x₀ + z) (a₀ * r.1) (b₀ * r.1))] F ∧
    s20lTemplateAt p Dcomp Ecan q₁ q₂ c c'' a ρin ρout r z =ᵐ[normLGFLaw p.d] F
  prob_at : ∀ (r : Scale) (z : Space p.d),
    normLGFLaw p.d (s20lTemplateAt p Dcomp Ecan q₁ q₂ c c'' a ρin ρout r z) =
      normLGFLaw p.d (s20lTemplate p Dcomp Ecan q₁ q₂ c c'' a ρin ρout)
  prob_pos : 0 < normLGFLaw p.d (s20lTemplate p Dcomp Ecan q₁ q₂ c c'' a ρin ρout)
  dense : ∀ᵐ h ∂normLGFLaw p.d, ∀ (x : Fin p.d → ℚ) (m : ℕ), ∃ i : ℕ,
    h ∈ s20lTemplateAt p Dcomp Ecan q₁ q₂ c c'' a ρin ρout (s20lScale L m i)
      (HigherDimLFPP.ratPt x - (s20lScale L m i).1 • x₀)

/-- **The marks package from a positive-probability template (general geometry).** -/
theorem s20l_marks_of_pos (p : Parameters) (Ecan Dcomp : Rule p) (hE : Strong p Ecan)
    (hD : Strong p Dcomp) (q₁ q₂ c : Space p.d) (c'' a ρin ρout : ℝ) (ha : 0 < a)
    (hρin : 0 < ρin) (hρ : ρin < ρout) (hq₁ : q₁ ∈ s21OpenAnn c ρin ρout)
    (hq₂ : q₂ ∈ s21OpenAnn c ρin ρout) {x₀ : Space p.d} {a₀ b₀ : ℝ}
    (ha₀ : 0 < a₀) (hab : a₀ < b₀) (V : TopologicalSpace.Opens (Space p.d))
    (hVJ : (V : Set (Space p.d)) ⊆ ann x₀ a₀ b₀)
    (hS : Metric.sphere (0 : Space p.d) 1 ⊆ ann x₀ a₀ b₀)
    (hAV : s21Ann c (ρin / 2) (2 * ρout) ⊆ V)
    (hpos : 0 < normLGFLaw p.d (s20lTemplate p Dcomp Ecan q₁ q₂ c c'' a ρin ρout)) :
    ∃ L : ℕ, S20L1339AMarks p Ecan Dcomp q₁ q₂ c c'' a ρin ρout x₀ a₀ b₀ L := by
  obtain ⟨L, hL⟩ := s20l_ae_marks p Dcomp Ecan hD hE q₁ q₂ c c'' a ρin ρout hρin ha₀ hab V hVJ
    hS hAV hpos
  let J : TopologicalSpace.Opens (Space p.d) := ⟨ann x₀ a₀ b₀, isOpen_ann x₀ a₀ b₀⟩
  obtain ⟨F₀, hF₀m, hF₀⟩ := s20l_template_local p Dcomp Ecan hD.2.1 hE.2.1 q₁ q₂ c c'' a ρin ρout
    hρin J V hVJ hS hAV
  refine ⟨L, ha, hρin, hρ, hq₁, hq₂, ha₀, hab, fun r z => ?_, fun r z => ?_, hpos, hL⟩
  · obtain ⟨hm, hae, -⟩ := s20l_templateAt_local p Dcomp Ecan hD hE q₁ q₂ c c'' a ρin ρout
      hF₀m hF₀ r z
    exact ⟨_, restrictionSigma_mono id (s20l_affine_image_ann r.2 z x₀ a₀ b₀) _ hm, hae⟩
  · exact s21_template_transport p Dcomp Ecan hD hE r z q₁ q₂ c c'' a ρin ρout

/-- **The marks package for field 3's template** (`i15S21Template`, far centre `N e₁`, radii
`1, 3N`): Lemma 2.3's centre is the hole point `s20lHole`, the determining annulus
`ann s20lHole (1/8) (s20lOut d N)`. -/
theorem s20l_marks_of_template (p : Parameters) (Ecan Dcomp : Rule p) (hE : Strong p Ecan)
    (hD : Strong p Dcomp) (C : ℝ) (τ : (Fin p.d → ℚ) × (Fin p.d → ℚ) × ℚ × ℚ × ℕ)
    (hτ : 0 < normLGFLaw p.d (Interfaces.i15S21Template p Ecan Dcomp C τ)) :
    ∃ L : ℕ, S20L1339AMarks p Ecan Dcomp (HigherDimLFPP.ratPt τ.1) (HigherDimLFPP.ratPt τ.2.1)
      (s21FarCentre (le_trans (by norm_num) p.dimension) τ.2.2.2.2) (τ.2.2.1 : ℝ)
      (τ.2.2.2.1 : ℝ) 1 (3 * τ.2.2.2.2)
      (s20lHole (le_trans (by norm_num) p.dimension) τ.2.2.2.2) (1 / 8) (s20lOut p.d τ.2.2.2.2) L
    := by
  have hd1 : 1 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨ω, hω⟩ := nonempty_of_measure_ne_zero hτ.ne'
  obtain ⟨-, ha, hN, hq₁, hq₂, -⟩ := hω
  have hNr : (1 : ℝ) ≤ τ.2.2.2.2 := by exact_mod_cast hN
  have hsub : Interfaces.i15S21Template p Ecan Dcomp C τ ⊆
      s20lTemplate p Dcomp Ecan (HigherDimLFPP.ratPt τ.1) (HigherDimLFPP.ratPt τ.2.1)
        (s21FarCentre hd1 τ.2.2.2.2) (τ.2.2.1 : ℝ) (τ.2.2.2.1 : ℝ) 1 (3 * τ.2.2.2.2) :=
    fun ω hω => hω.2.2.2.2.2
  have hout : (1 / 8 : ℝ) < s20lOut p.d τ.2.2.2.2 := by
    unfold s20lOut
    have : 0 ≤ 12 * (τ.2.2.2.2 : ℝ) * Real.sqrt p.d := by positivity
    have : (0 : ℝ) ≤ τ.2.2.2.2 := by positivity
    linarith
  exact s20l_marks_of_pos p Ecan Dcomp hE hD _ _ _ _ _ 1 _ ha one_pos (by linarith) hq₁ hq₂
    (by norm_num) hout (s20lV hd1 τ.2.2.2.2) (s20l_V_subset hd1 hN) (s20l_sphere_subset hd1 hN)
    (s20l_buffer_subset hd1 hN) ((measure_pos_of_superset hsub hτ.ne'))

/-- The determining annulus of the mark at `(x, m, i)` lies in the ball of radius `b₀/(m+1)`
about `x`. -/
theorem s20l_markAnn_subset_ball {d : ℕ} (x : Space d) {a₀ b₀ : ℝ} (L m i : ℕ) :
    ann x (a₀ * (s20lScale L m i).1) (b₀ * (s20lScale L m i).1) ⊆
      Metric.ball x (b₀ / ((m : ℝ) + 1)) := by
  intro y hy
  have hy' : a₀ * (s20lScale L m i).1 < ‖y - x‖ ∧ ‖y - x‖ < b₀ * (s20lScale L m i).1 := hy
  have hr : (s20lScale L m i).1 ≤ 1 / ((m : ℝ) + 1) := by
    change 1 / ((m : ℝ) + 1) * (1 / 2 : ℝ) ^ (L * i) ≤ 1 / ((m : ℝ) + 1)
    have h1 : (1 / 2 : ℝ) ^ (L * i) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h2 : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
    nlinarith
  have hb₀ : 0 ≤ b₀ := by
    by_contra hneg
    replace hneg : b₀ < 0 := not_le.mp hneg
    have := (s20lScale L m i).2
    nlinarith [norm_nonneg (y - x), hy'.2]
  rw [Metric.mem_ball, dist_eq_norm]
  calc ‖y - x‖ < b₀ * (s20lScale L m i).1 := hy'.2
    _ ≤ b₀ * (1 / ((m : ℝ) + 1)) := mul_le_mul_of_nonneg_left hr hb₀
    _ = b₀ / ((m : ℝ) + 1) := by ring

/-- **Amplified marks in a finite catalog, as one local event of high probability** (paper text
4747–4750: "Amplify local marked configurations in every catalog box as in Lemma 13.28, with total
failure as small as desired"). For a finite catalog `S` of rational points `x` with scale caps
`1/(m+1)` and any `ε > 0`, finitely many trials `i ≤ I` suffice: there is an event `F` of the field
modulo constants on `⋃_{(x,m) ∈ S} B(x, b₀/(m+1))`, of failure probability `≤ ε`, on which almost
surely every catalog entry carries a mark at some scale `r_i ≤ 1/(m+1)`, `i ≤ I`, with determining
annulus `ann x (a₀ r_i) (b₀ r_i)`. -/
theorem s20l_marks_catalog {p : Parameters} {Ecan Dcomp : Rule p} {q₁ q₂ c : Space p.d}
    {c'' a ρin ρout : ℝ} {x₀ : Space p.d} {a₀ b₀ : ℝ} {L : ℕ}
    (hM : S20L1339AMarks p Ecan Dcomp q₁ q₂ c c'' a ρin ρout x₀ a₀ b₀ L)
    (S : Finset ((Fin p.d → ℚ) × ℕ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ I : ℕ, ∃ F : Set (Distribution p.d),
      MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
        (⋃ y ∈ S, Metric.ball (HigherDimLFPP.ratPt y.1) (b₀ / ((y.2 : ℝ) + 1)))] F ∧
      (normLGFLaw p.d).real Fᶜ ≤ ε ∧
      ∀ᵐ h ∂normLGFLaw p.d, h ∈ F → ∀ y ∈ S, ∃ i ≤ I,
        h ∈ s20lTemplateAt p Dcomp Ecan q₁ q₂ c c'' a ρin ρout (s20lScale L y.2 i)
          (HigherDimLFPP.ratPt y.1 - (s20lScale L y.2 i).1 • x₀) := by
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, -, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  set μ := normLGFLaw p.d
  set U : Set (Space p.d) :=
    ⋃ y ∈ S, Metric.ball (HigherDimLFPP.ratPt y.1) (b₀ / ((y.2 : ℝ) + 1)) with hU
  set T : (Fin p.d → ℚ) × ℕ → ℕ → Set (Distribution p.d) := fun y i =>
    s20lTemplateAt p Dcomp Ecan q₁ q₂ c c'' a ρin ρout (s20lScale L y.2 i)
      (HigherDimLFPP.ratPt y.1 - (s20lScale L y.2 i).1 • x₀) with hT
  have hloc : ∀ y i, ∃ F : Set (Distribution p.d),
      MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
        (ann (HigherDimLFPP.ratPt y.1) (a₀ * (s20lScale L y.2 i).1)
          (b₀ * (s20lScale L y.2 i).1))] F ∧ T y i =ᵐ[μ] F := by
    intro y i
    obtain ⟨F, hFm, hFe⟩ := hM.local_at (s20lScale L y.2 i)
      (HigherDimLFPP.ratPt y.1 - (s20lScale L y.2 i).1 • x₀)
    have hc : (s20lScale L y.2 i).1 • x₀ +
        (HigherDimLFPP.ratPt y.1 - (s20lScale L y.2 i).1 • x₀) = HigherDimLFPP.ratPt y.1 := by
      abel
    rw [hc] at hFm
    exact ⟨F, hFm, hFe⟩
  choose F' hF'm hF'e using hloc
  -- the local version of "some trial `i ≤ I` succeeds for every catalog entry"
  set G : ℕ → Set (Distribution p.d) := fun I => ⋂ y ∈ S, ⋃ i ∈ Finset.range (I + 1), F' y i
    with hG
  have hGm : ∀ I, MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d) U]
      (G I) := by
    intro I
    refine Finset.measurableSet_biInter _ fun y hy => Finset.measurableSet_biUnion _ fun i _ => ?_
    refine restrictionSigma_mono id ?_ _ (hF'm y i)
    exact (s20l_markAnn_subset_ball _ L y.2 i).trans
      (Set.subset_biUnion_of_mem (u := fun y : (Fin p.d → ℚ) × ℕ =>
        Metric.ball (HigherDimLFPP.ratPt y.1) (b₀ / ((y.2 : ℝ) + 1))) hy)
  have hGamb : ∀ I, MeasurableSet (G I) := fun I =>
    restrictionSigma_le_ambient measurable_id _ _ (hGm I)
  have hiff : ∀ᵐ h ∂μ, ∀ y i, (h ∈ T y i ↔ h ∈ F' y i) := by
    rw [ae_all_iff]; intro y
    rw [ae_all_iff]; intro i
    filter_upwards [hF'e y i] with h hh
    exact Iff.of_eq hh
  -- almost surely some finite stage succeeds
  have hsucc : ∀ᵐ h ∂μ, ∃ I, h ∈ G I := by
    filter_upwards [hM.dense, hiff] with h hd hh
    choose ih hih using fun y : (Fin p.d → ℚ) × ℕ => hd y.1 y.2
    refine ⟨S.sup ih, ?_⟩
    simp only [hG, Set.mem_iInter, Set.mem_iUnion, Finset.mem_range]
    intro y hy
    exact ⟨ih y, Nat.lt_succ_of_le (Finset.le_sup hy), (hh y (ih y)).1 (hih y)⟩
  have hmono : Monotone G := by
    intro I I' hII' h hh
    simp only [hG, Set.mem_iInter, Set.mem_iUnion, Finset.mem_range] at hh ⊢
    intro y hy
    obtain ⟨i, hi, hhi⟩ := hh y hy
    exact ⟨i, by omega, hhi⟩
  have hlim : Tendsto (fun I => μ (G I)ᶜ) atTop (𝓝 0) := by
    have h0 : μ (⋂ I, (G I)ᶜ) = 0 := by
      rw [← Set.compl_iUnion]
      rw [ae_iff] at hsucc
      have : (⋃ I, G I)ᶜ = {h | ¬ ∃ I, h ∈ G I} := by ext h; simp
      rw [this]; exact hsucc
    have ht := tendsto_measure_iInter_atTop (μ := μ) (s := fun I => (G I)ᶜ)
      (fun I => (hGamb I).compl.nullMeasurableSet) (fun I I' hII' => Set.compl_subset_compl.2
        (hmono hII')) ⟨0, measure_ne_top _ _⟩
    rw [h0] at ht
    exact ht
  have hεe : (0 : ℝ≥0∞) < ENNReal.ofReal ε := ENNReal.ofReal_pos.2 hε
  obtain ⟨I, hI⟩ := (hlim.eventually (gt_mem_nhds hεe)).exists
  refine ⟨I, G I, hGm I, ?_, ?_⟩
  · rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal hε.le hI.le
  · filter_upwards [hiff] with h hh hGI y hy
    simp only [hG, Set.mem_iInter, Set.mem_iUnion, Finset.mem_range] at hGI
    obtain ⟨i, hi, hhi⟩ := hGI y hy
    exact ⟨i, Nat.le_of_lt_succ hi, (hh y i).2 hhi⟩

end PositiveQMetric
