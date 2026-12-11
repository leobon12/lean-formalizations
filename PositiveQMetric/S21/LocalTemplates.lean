import PositiveQMetric.S21.Localization
import PositiveQMetric.S21.Uniqueness
import PositiveQMetric.S21.BufferedExtraction
import PositiveQMetric.S21.ShiftInvariance
import PositiveQMetric.S18.CappedDensity
import PositiveQMetric.S18.NormalizedExit
import PositiveQMetric.S15.ContactCarrier
import PositiveQMetric.S11.SimpleArc

/-!
# SV-21.8: field-local annular templates with exit strips

Theorem 13.46, paper p. 96, text lines 5060–5072 ("Here is the localization
needed for a field-measurable finite trial ... This gives a fixed rational
annular buffer: any path from an endpoint that leaves it must first pay one of
the two exit costs above `a`. The constrained endpoint lower test and these
confined exit-strip tests are consequently local and imply the global lower
bound.").

The annulus is the closed sup-norm annulus `B = {ρ_in ≤ |x - c|∞ ≤ ρ_out}` about a
far rational centre `c = N e₁`; the buffer is the compact annulus
`O = {ρ_in/2 ≤ |x-c|∞ ≤ 2ρ_out}` (compact so that A.2's endpoint lower
semicontinuity applies; it lies in the open annulus `(ρ_in/4, 4ρ_out)`);
the exit strips are the two boundary spheres. The local template
`S21LocalTemplate` records only actual internal distances in `O` and `B`:

* `E(q₁,q₂; O) < c'' a` (a finite canonical path confined to the buffer);
* `D[B](q₁,q₂) > a` (the constrained endpoint test);
* `D(q_i, σ; O) > a` for every strip point `σ` (the exit tests).

Results:
* `s21_annulus_exit`: a Euclidean-continuous path from inside `B` that leaves
  `B` reaches a strip while staying in `B` (intermediate value argument).
* `s21_localTemplate_global`: the local tests imply `E(q₁,q₂) < c''a` and
  `D(q₁,q₂) ≥ a` (length metric `D` whose curves are ambient-continuous).
* `s21_exists_localTemplate`: conversely, for a canonical length metric `E` with
  ambient-continuous curves and a competitor `D` whose metric-bounded sets are
  Euclidean bounded (coercivity, Lemma 13.1), a global rational-pair
  discrepancy `E(q₁,q₂) < c''a < c'' D(q₁,q₂)` passes all local tests for some
  centre `N e₁` (`ρ_in = 1`, `ρ_out = 3N`), including `D(q₁,q₂) = ∞`.
* `s21_local_template_localization`: for strong assignments, almost surely
  every strict discrepancy lies in one of countably many field-local templates
  (rational `q₁, q₂, c'', a`, natural `N`); with Prop. 12.7's rational density.

* `s21_protectedMark_of_localTemplate`, `s21_localTemplateEvent_mark`: deleting
  short end stubs of a *simple* confined canonical arc (Lemma 12.6, S11) gives a
  protected mark in Proposition 13.42's format on every template outcome.

Not done: covariance transport of the fixed template to every scale.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open scoped ENNReal
open LQGMetric.MetricGeometry

namespace PositiveQMetric

/-- Closed sup-norm annulus. -/
def s21Ann {d : ℕ} (c : Space d) (ρin ρout : ℝ) : Set (Space d) :=
  {x | ρin ≤ cubicalRadius (x - c) ∧ cubicalRadius (x - c) ≤ ρout}

/-- Open sup-norm annulus. -/
def s21OpenAnn {d : ℕ} (c : Space d) (ρin ρout : ℝ) : Set (Space d) :=
  {x | ρin < cubicalRadius (x - c) ∧ cubicalRadius (x - c) < ρout}

/-- The two exit strips (boundary spheres of the closed annulus). -/
def s21Strips {d : ℕ} (c : Space d) (ρin ρout : ℝ) : Set (Space d) :=
  {x | cubicalRadius (x - c) = ρin ∨ cubicalRadius (x - c) = ρout}

/-- The field-local template: confined canonical path, constrained competitor
endpoint test, and the two endpoint-to-strip tests, all with actual internal
distances in the buffer. -/
def S21LocalTemplate {d : ℕ} (D E : ExtMetric (Space d)) (q₁ q₂ c : Space d)
    (c'' a ρin ρout : ℝ) : Prop :=
  internalEDist (E.pt '' s21Ann c (ρin / 2) (2 * ρout)) (E.pt q₁) (E.pt q₂) <
      ENNReal.ofReal (c'' * a) ∧
    ENNReal.ofReal a < internalEDist (D.pt '' s21Ann c ρin ρout) (D.pt q₁) (D.pt q₂) ∧
    ∀ σ ∈ s21Strips c ρin ρout,
      ENNReal.ofReal a < internalEDist (D.pt '' s21Ann c (ρin / 2) (2 * ρout)) (D.pt q₁) (D.pt σ) ∧
      ENNReal.ofReal a < internalEDist (D.pt '' s21Ann c (ρin / 2) (2 * ρout)) (D.pt q₂) (D.pt σ)

theorem s21Ann_subset_openAnn {d : ℕ} (c : Space d) {ρin ρout : ℝ} (hρ : 0 < ρin) :
    s21Ann c ρin ρout ⊆ s21OpenAnn c (ρin / 2) (2 * ρout) := by
  intro x hx
  constructor
  · linarith [hx.1]
  · have : 0 < ρout := hρ.trans_le (hx.1.trans hx.2)
    linarith [hx.2]

theorem s21Ann_subset_buffer {d : ℕ} (c : Space d) {ρin ρout : ℝ} (hρ : 0 < ρin) :
    s21Ann c ρin ρout ⊆ s21Ann c (ρin / 2) (2 * ρout) :=
  fun x hx => ⟨((s21Ann_subset_openAnn c hρ) hx).1.le, ((s21Ann_subset_openAnn c hρ) hx).2.le⟩

/-- Closed sup-norm annuli are compact. -/
theorem s21Ann_isCompact {d : ℕ} (c : Space d) (ρin ρout : ℝ) : IsCompact (s21Ann c ρin ρout) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · exact (isClosed_le continuous_const (continuous_cubicalRadius.comp (continuous_id.sub
      continuous_const))).inter (isClosed_le (continuous_cubicalRadius.comp (continuous_id.sub
      continuous_const)) continuous_const)
  · rw [Metric.isBounded_iff_subset_closedBall c]
    refine ⟨Real.sqrt d * ρout, fun x hx => ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (norm_le_sqrt_mul_cubicalRadius _).trans
      (mul_le_mul_of_nonneg_left hx.2 (Real.sqrt_nonneg _))

/-- **Exit property of the annulus.** -/
theorem s21_annulus_exit {d : ℕ} {c : Space d} {ρin ρout : ℝ} (P : ℝ → Space d) {s t : ℝ}
    (hP : ContinuousOn P (Icc s t)) (hs : P s ∈ s21Ann c ρin ρout)
    (hleave : ∃ τ ∈ Icc s t, P τ ∉ s21Ann c ρin ρout) :
    ∃ σ ∈ Icc s t, P σ ∈ s21Strips c ρin ρout ∧ MapsTo P (Icc s σ) (s21Ann c ρin ρout) := by
  set f : ℝ → ℝ := fun τ => cubicalRadius (P τ - c) with hf
  have hfc : ContinuousOn f (Icc s t) :=
    continuous_cubicalRadius.comp_continuousOn (hP.sub continuousOn_const)
  set Z : Set ℝ := Icc s t ∩ f ⁻¹' {y | y ≤ ρin ∨ ρout ≤ y} with hZ
  have hZc : IsClosed Z :=
    hfc.preimage_isClosed_of_isClosed isClosed_Icc
      ((isClosed_le continuous_id continuous_const).union (isClosed_le continuous_const continuous_id))
  obtain ⟨τ, hτ, hτB⟩ := hleave
  have hτZ : τ ∈ Z := by
    refine ⟨hτ, ?_⟩
    simp only [s21Ann, mem_ofPred_eq, not_and_or, not_le] at hτB
    rcases hτB with h | h
    · exact Or.inl h.le
    · exact Or.inr h.le
  have hZne : Z.Nonempty := ⟨τ, hτZ⟩
  have hZbdd : BddBelow Z := ⟨s, fun u hu => hu.1.1⟩
  set σ := sInf Z with hσ
  have hσZ : σ ∈ Z := hZc.csInf_mem hZne hZbdd
  have hsσ : s ≤ σ := hσZ.1.1
  have hbefore : ∀ u ∈ Ico s σ, ρin < f u ∧ f u < ρout := by
    intro u hu
    have hut : u ∈ Icc s t := ⟨hu.1, hu.2.le.trans hσZ.1.2⟩
    have hnot : u ∉ Z := fun huZ => absurd (csInf_le hZbdd huZ) (not_le.mpr hu.2)
    simp only [hZ, mem_inter_iff, mem_preimage, mem_ofPred_eq, not_and, not_or, not_le] at hnot
    exact hnot hut
  have hfσ : ρin ≤ f σ ∧ f σ ≤ ρout := by
    rcases eq_or_lt_of_le hsσ with heq | hlt
    · rw [← heq]; exact hs
    · have hcl : σ ∈ closure (Ico s σ) := by
        rw [closure_Ico hlt.ne]; exact right_mem_Icc.mpr hlt.le
      have hcw : ContinuousWithinAt f (Ico s σ) σ :=
        (hfc σ hσZ.1).mono (fun u hu => ⟨hu.1, hu.2.le.trans hσZ.1.2⟩)
      have hmem := hcw.mem_closure_image hcl
      have hsub : f '' Ico s σ ⊆ Icc ρin ρout := by
        rintro _ ⟨u, hu, rfl⟩
        exact ⟨(hbefore u hu).1.le, (hbefore u hu).2.le⟩
      exact (isClosed_Icc.closure_subset_iff.mpr hsub) hmem
  refine ⟨σ, hσZ.1, ?_, ?_⟩
  · rcases hσZ.2 with h | h
    · exact Or.inl (le_antisymm h hfσ.1)
    · exact Or.inr (le_antisymm hfσ.2 h)
  · intro u hu
    rcases eq_or_lt_of_le hu.2 with heq | hlt
    · rw [heq]; exact hfσ
    · exact ⟨(hbefore u ⟨hu.1, hlt⟩).1.le, (hbefore u ⟨hu.1, hlt⟩).2.le⟩

/-- **Local tests imply the global bounds.** -/
theorem s21_localTemplate_global {d : ℕ} (D E : ExtMetric (Space d)) (hD : D.IsLength)
    (hval : Continuous D.val) {q₁ q₂ c : Space d} {c'' a ρin ρout : ℝ} (hρ : 0 < ρin)
    (hq₁ : q₁ ∈ s21Ann c ρin ρout)
    (hT : S21LocalTemplate D E q₁ q₂ c c'' a ρin ρout) :
    E (q₁, q₂) < ENNReal.ofReal (c'' * a) ∧ ENNReal.ofReal a ≤ D (q₁, q₂) := by
  obtain ⟨hE, hconf, hstrip⟩ := hT
  refine ⟨(edist_le_internalEDist _ (E.pt q₁) (E.pt q₂)).trans_lt hE, ?_⟩
  apply s21_local_tests_imply_global_lower D hD (B := s21Ann c ρin ρout)
    (O := s21Ann c (ρin / 2) (2 * ρout)) (S := s21Strips c ρin ρout) _ hconf.le
    (fun σ hσ => (hstrip σ hσ).1.le)
  intro P s t hP hPs hleave
  have hPc : ContinuousOn P (Icc s t) := hval.comp_continuousOn hP.2
  obtain ⟨σ, hσ, hσS, hmaps⟩ := s21_annulus_exit P hPc (hPs ▸ hq₁) hleave
  exact ⟨σ, hσ, hσS, hmaps.mono_right (s21Ann_subset_buffer c hρ)⟩

/-- The far centres `N e₁`. -/
def s21FarCentre {d : ℕ} (hd : 1 ≤ d) (N : ℕ) : Space d :=
  (N : ℝ) • EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)

theorem s21_farCentre_norm {d : ℕ} (hd : 1 ≤ d) (N : ℕ) : ‖s21FarCentre hd N‖ = N := by
  simp [s21FarCentre, norm_smul]

/-- Lower bound of the sup-radius about the far centre. -/
theorem s21_farCentre_radius_ge {d : ℕ} (hd : 1 ≤ d) (N : ℕ) (y : Space d) :
    (N : ℝ) - ‖y‖ ≤ cubicalRadius (y - s21FarCentre hd N) := by
  have h0 := s21_abs_apply_le_cubicalRadius (y - s21FarCentre hd N) ⟨0, hd⟩
  have hy0 : |y ⟨0, hd⟩| ≤ ‖y‖ := PiLp.norm_apply_le y _
  have hc0 : (s21FarCentre hd N) ⟨0, hd⟩ = N := by simp [s21FarCentre]
  have : (y - s21FarCentre hd N) ⟨0, hd⟩ = y ⟨0, hd⟩ - N := by simp [hc0]
  rw [this] at h0
  have h1 : (N : ℝ) - y ⟨0, hd⟩ ≤ |y ⟨0, hd⟩ - N| := by
    rw [abs_sub_comm]; exact le_abs_self _
  linarith [(abs_le.mp hy0).2]

/-- **Global rational-pair discrepancy ⇒ local template** (one outcome). -/
theorem s21_exists_localTemplate {d : ℕ} (hd : 1 ≤ d) (D E : ExtMetric (Space d))
    (hE : E.IsLength) (hEval : Continuous E.val)
    (hDbdd : ∀ A : Set (Space d), (∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ x ∈ A, ∀ y ∈ A, D (x, y) ≤ B) →
      Bornology.IsBounded A)
    {q₁ q₂ : Space d} {c'' a : ℝ} (ha : 0 < a)
    (hE12 : E (q₁, q₂) < ENNReal.ofReal (c'' * a)) (hD12 : ENNReal.ofReal a < D (q₁, q₂)) :
    ∃ N : ℕ, 0 < N ∧ q₁ ∈ s21OpenAnn (s21FarCentre hd N) 1 (3 * N) ∧
      q₂ ∈ s21OpenAnn (s21FarCentre hd N) 1 (3 * N) ∧
      S21LocalTemplate D E q₁ q₂ (s21FarCentre hd N) c'' a 1 (3 * N) := by
  -- a finite canonical curve from `q₁` to `q₂`
  have hlt : E.internal univ (⟨q₁, mem_univ _⟩, ⟨q₂, mem_univ _⟩) < ENNReal.ofReal (c'' * a) := by
    rw [E.internal_univ hE]; exact hE12
  rw [E.internal_eq_iInf_len] at hlt
  simp only [iInf_lt_iff] at hlt
  obtain ⟨P, s, t, hP, -, hPs, hPt, hlen⟩ := hlt
  have hPc : ContinuousOn P (Icc s t) := hEval.comp_continuousOn hP.2
  obtain ⟨M₀, hM₀⟩ := ((isCompact_Icc.image_of_continuousOn hPc).isBounded).exists_norm_le
  -- coercivity of the competitor
  have hball (q : Space d) : ∃ M : ℝ, 0 ≤ M ∧ ∀ y, D (q, y) ≤ ENNReal.ofReal a → ‖y‖ ≤ M := by
    have hb := hDbdd {y | D (q, y) ≤ ENNReal.ofReal a} ⟨ENNReal.ofReal a + ENNReal.ofReal a,
      ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩, fun x hx y hy => by
        calc D (x, y) ≤ D (x, q) + D (q, y) := D.triangle _ _ _
          _ ≤ _ := by
            refine add_le_add ?_ hy
            rw [D.comm]; exact hx⟩
    obtain ⟨M, hM⟩ := hb.exists_norm_le
    exact ⟨max M 0, le_max_right _ _, fun y hy => (hM y hy).trans (le_max_left _ _)⟩
  obtain ⟨M₁, hM₁0, hM₁⟩ := hball q₁
  obtain ⟨M₂, hM₂0, hM₂⟩ := hball q₂
  set M := max M₀ 0 with hMdef
  have hM0 : 0 ≤ M := le_max_right _ _
  have hPM : ∀ τ ∈ Icc s t, ‖P τ‖ ≤ M := fun τ hτ =>
    (hM₀ _ (mem_image_of_mem P hτ)).trans (le_max_left _ _)
  obtain ⟨N, hN⟩ := exists_nat_ge (M + M₁ + M₂ + Real.sqrt d + 3)
  have hsd : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  have hNpos : (0 : ℝ) < N := by linarith
  set c := s21FarCentre hd N with hc
  have hcn : ‖c‖ = N := s21_farCentre_norm hd N
  -- points of the canonical curve lie well inside the annulus
  have hin (y : Space d) (hy : ‖y‖ ≤ M) : 1 < cubicalRadius (y - c) ∧
      cubicalRadius (y - c) < 3 * N := by
    have h1 := s21_farCentre_radius_ge hd N y
    have h2 : cubicalRadius (y - c) ≤ ‖y - c‖ := s21_cubicalRadius_le_norm _
    have h3 : ‖y - c‖ ≤ ‖y‖ + ‖c‖ := norm_sub_le _ _
    constructor <;> linarith
  have hq₁M : ‖q₁‖ ≤ M := by
    have := hPM s ⟨le_rfl, hP.1⟩; rwa [hPs] at this
  have hq₂M : ‖q₂‖ ≤ M := by
    have := hPM t ⟨hP.1, le_rfl⟩; rwa [hPt] at this
  -- strip points are far from both endpoints
  have hfar (σ : Space d) (hσ : σ ∈ s21Strips c 1 (3 * N)) : M₁ + M₂ + 1 ≤ ‖σ‖ := by
    rcases hσ with h | h
    · have h1 : ‖σ - c‖ ≤ Real.sqrt d * cubicalRadius (σ - c) := norm_le_sqrt_mul_cubicalRadius _
      rw [h, mul_one] at h1
      have h2 : ‖c‖ ≤ ‖σ‖ + ‖σ - c‖ := by
        have := norm_sub_le σ (σ - c); simpa using this
      linarith
    · have h1 : cubicalRadius (σ - c) ≤ ‖σ - c‖ := s21_cubicalRadius_le_norm _
      have h2 : ‖σ - c‖ ≤ ‖σ‖ + ‖c‖ := norm_sub_le _ _
      linarith
  have hstripD (q : Space d) (M' : ℝ) (hM' : ∀ y, D (q, y) ≤ ENNReal.ofReal a → ‖y‖ ≤ M')
      (hM'le : M' + 1 ≤ M₁ + M₂ + 1) (σ : Space d) (hσ : σ ∈ s21Strips c 1 (3 * N)) :
      ENNReal.ofReal a < internalEDist (D.pt '' s21Ann c (1 / 2) (2 * (3 * N))) (D.pt q) (D.pt σ) := by
    have hD : ENNReal.ofReal a < D (q, σ) := by
      by_contra hle
      push Not at hle
      have := hM' σ hle
      linarith [hfar σ hσ]
    exact hD.trans_le (edist_le_internalEDist _ (D.pt q) (D.pt σ))
  refine ⟨N, by exact_mod_cast hNpos, hin q₁ hq₁M, hin q₂ hq₂M, ?_, ?_, ?_⟩
  · -- the confined canonical path
    have hmaps : ∀ τ ∈ Icc s t, P τ ∈ s21Ann c (1 / 2) (2 * (3 * N)) := by
      intro τ hτ
      have h := hin (P τ) (hPM τ hτ)
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    have h := internalEDist_le_curveLength (Y := E.pt '' s21Ann c (1 / 2) (2 * (3 * N)))
      hP.1 hP.2 (fun τ hτ => ⟨P τ, hmaps τ hτ, rfl⟩)
    simp only [Function.comp] at h
    rw [hPs, hPt] at h
    exact h.trans_lt hlen
  · exact hD12.trans_le (edist_le_internalEDist _ (D.pt q₁) (D.pt q₂))

  · intro σ hσ
    exact ⟨hstripD q₁ M₁ hM₁ (by linarith) σ hσ, hstripD q₂ M₂ hM₂ (by linarith) σ hσ⟩

/-- The countable family of field-local template events. -/
def s21LocalTemplateEvent {d : ℕ} (hd : 1 ≤ d) {Ω : Type*} (D E : Ω → ExtMetric (Space d))
    (C : ℝ) (τ : (Fin d → ℚ) × (Fin d → ℚ) × ℚ × ℚ × ℕ) : Set Ω :=
  {ω | ((τ.2.2.1 : ℚ) : ℝ) < C ∧ (0 : ℝ) < (τ.2.2.2.1 : ℝ) ∧ 0 < τ.2.2.2.2 ∧
    HigherDimLFPP.ratPt τ.1 ∈ s21OpenAnn (s21FarCentre hd τ.2.2.2.2) 1 (3 * τ.2.2.2.2) ∧
    HigherDimLFPP.ratPt τ.2.1 ∈ s21OpenAnn (s21FarCentre hd τ.2.2.2.2) 1 (3 * τ.2.2.2.2) ∧
    S21LocalTemplate (D ω) (E ω) (HigherDimLFPP.ratPt τ.1) (HigherDimLFPP.ratPt τ.2.1)
      (s21FarCentre hd τ.2.2.2.2) (τ.2.2.1 : ℝ) (τ.2.2.2.1 : ℝ) 1 (3 * τ.2.2.2.2)}

/-- Each field-local template event is a strict discrepancy event for the
deterministic pair `(q₁,q₂)` (`E < c''a ≤ c'' D`, `c'' < C`), on the outcomes
where `D` is a length metric with ambient-continuous curves. -/
theorem s21_localTemplateEvent_discrepancy {d : ℕ} (hd : 1 ≤ d) {Ω : Type*}
    (D E : Ω → ExtMetric (Space d)) (C : ℝ) (τ : (Fin d → ℚ) × (Fin d → ℚ) × ℚ × ℚ × ℕ)
    {ω : Ω} (hω : ω ∈ s21LocalTemplateEvent hd D E C τ) (hD : (D ω).IsLength)
    (hval : Continuous (D ω).val) :
    E ω (HigherDimLFPP.ratPt τ.1, HigherDimLFPP.ratPt τ.2.1) <
        ENNReal.ofReal ((τ.2.2.1 : ℝ) * τ.2.2.2.1) ∧
      ENNReal.ofReal (τ.2.2.2.1 : ℝ) ≤ D ω (HigherDimLFPP.ratPt τ.1, HigherDimLFPP.ratPt τ.2.1) :=
  s21_localTemplate_global (D ω) (E ω) hD hval one_pos
    ⟨hω.2.2.2.1.1.le, hω.2.2.2.1.2.le⟩ hω.2.2.2.2.2

/-- **SV-21.8, field-local localization.** For strong assignments (competitor
`D`, canonical `E` with Prop. 12.7's rational density), almost surely every
strict discrepancy at an `E`-finite pair lies in one of the countably many
field-local template events. -/
theorem s21_local_template_localization (p : Assembly.Parameters) (Dcomp Ecan : Assembly.Rule p)
    (hD : Assembly.Strong p Dcomp) (hE : Assembly.Strong p Ecan)
    (hdens : ∀ᵐ g ∂HigherDimLQGMetric.normLGFLaw p.d,
      LocalIntrinsicRationalDensityInput (Ecan g).toExtMetric) {C : ℝ} (hC : 0 < C) :
    S21DiscrepancyLocalization (HigherDimLQGMetric.normLGFLaw p.d)
      (fun g => (Dcomp g).toExtMetric) (fun g => (Ecan g).toExtMetric) C
      (s21LocalTemplateEvent (le_trans (by norm_num) p.dimension)
        (fun g => (Dcomp g).toExtMetric) (fun g => (Ecan g).toExtMetric) C) := by
  have hd : 1 ≤ p.d := le_trans (by norm_num) p.dimension
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, hnorm, hplus⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  have := hprob
  have hloc := s21_rational_pair_localization (HigherDimLQGMetric.normLGFLaw p.d)
    (fun g => Dcomp g) (fun g => (Ecan g).toExtMetric) hC hdens
  have hgeomD := (S13.lemma13_1 p Dcomp hD.2.1 hD.1 hD.2.2 _ id hnorm).1
  have hlenE := hE.2.1.length _ id hplus
  have hvalE := s21_continuous_val_ae p Ecan hE _ id hnorm
  filter_upwards [hloc, hgeomD, hlenE, hvalE] with g hg hgD hgE hgv x y hfin hlt
  obtain ⟨⟨q₁, q₂, c'', a⟩, hc'', ha, hE12, hD12⟩ := hg x y hfin hlt
  obtain ⟨N, hN, hq₁, hq₂, hT⟩ := s21_exists_localTemplate hd (Dcomp (id g)).toExtMetric
    (Ecan g).toExtMetric hgE hgv hgD.2.1 ha hE12 hD12
  exact ⟨(q₁, q₂, c'', a, N), hc'', ha, hN, hq₁, hq₂, hT⟩

/-- **Lemma 12.6 applied**: a finite constrained internal distance between
distinct points is approached by a *simple* metric arc on `[0,1]` inside the
constraint. -/
theorem s21_simple_arc_of_internal {d : ℕ} (E : ExtMetric (Space d)) {W : Set (Space d)}
    {q₁ q₂ : Space d} (hq₁ : q₁ ∈ W) (hq₂ : q₂ ∈ W) (hne : q₁ ≠ q₂) {L : ℝ≥0∞}
    (hlt : internalEDist (E.pt '' W) (E.pt q₁) (E.pt q₂) < L) :
    ∃ (γ : ℝ → Space d) (s t : ℝ), s < t ∧ E.IsCurve γ s t ∧ InjOn γ (Icc s t) ∧
      MapsTo γ (Icc s t) W ∧ γ s = q₁ ∧ γ t = q₂ ∧ E.len γ s t < L := by
  obtain ⟨γ₀, s, t, hγ₀, hγ₀W, hγ₀s, hγ₀t, hlen₀⟩ :=
    exists_constrained_curve_lt E W (⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩) hlt
  obtain ⟨π, hπlen, hπrange⟩ := exists_path_of_curve hγ₀.1 hγ₀.2
  have h1 : E.pt q₁ = (E.pt ∘ γ₀) s := by simp only [Function.comp]; rw [hγ₀s]
  have h2 : E.pt q₂ = (E.pt ∘ γ₀) t := by simp only [Function.comp]; rw [hγ₀t]
  let π' : Path (E.pt q₁) (E.pt q₂) := π.cast h1 h2
  have hπ'len : pathLength π' = E.len γ₀ s t := hπlen
  obtain ⟨δ, hinj, hrange, hδlen⟩ := E.exists_simple_arc_in_path_image hne π'
    (hπ'len.trans_lt (hlen₀.trans_le le_top))
  refine ⟨fun τ => E.val (δ.extend τ), 0, 1, zero_lt_one,
    ⟨zero_le_one, δ.continuous_extend.continuousOn⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    have h := congrArg E.pt hxy
    simp only [ExtMetric.pt_val] at h
    rw [Path.extend_apply δ hx, Path.extend_apply δ hy] at h
    exact congrArg Subtype.val (hinj h)
  · intro τ hτ
    have hmem : δ.extend τ ∈ range π' := by
      rw [Path.extend_apply δ hτ]; exact hrange (mem_range_self _)
    obtain ⟨u, hu⟩ := hmem
    have hu' : π u ∈ (E.pt ∘ γ₀) '' Icc s t := hπrange (mem_range_self u)
    obtain ⟨w, hw, hww⟩ := hu'
    have : E.val (δ.extend τ) = γ₀ w := by
      rw [← hu]
      change E.val (π u) = γ₀ w
      rw [← hww]; rfl
    show E.val (δ.extend τ) ∈ W
    rw [this]
    exact hγ₀W hw
  · change E.val (δ.extend 0) = q₁
    rw [Path.extend_zero]; rfl
  · change E.val (δ.extend 1) = q₂
    rw [Path.extend_one]; rfl
  · calc E.len (fun τ => E.val (δ.extend τ)) 0 1 = pathLength δ := rfl
      _ ≤ pathLength π' := hδlen
      _ = E.len γ₀ s t := hπ'len
      _ < L := hlen₀

/-- The competitor part of the local tests at a pair `(x, y)` with threshold `a`:
constrained endpoint test in `B` and both endpoint-to-strip tests in the buffer. -/
def S21LocalLowerTests {d : ℕ} (D : ExtMetric (Space d)) (x y c : Space d)
    (a ρin ρout : ℝ) : Prop :=
  ENNReal.ofReal a < internalEDist (D.pt '' s21Ann c ρin ρout) (D.pt x) (D.pt y) ∧
    ∀ σ ∈ s21Strips c ρin ρout,
      ENNReal.ofReal a < internalEDist (D.pt '' s21Ann c (ρin / 2) (2 * ρout)) (D.pt x) (D.pt σ) ∧
      ENNReal.ofReal a < internalEDist (D.pt '' s21Ann c (ρin / 2) (2 * ρout)) (D.pt y) (D.pt σ)

/-- The protected mark of Proposition 13.42 (SV-20's definition): a finite
simple canonical arc `γ` on `[s,t]` in the buffer, with
nonempty unprotected end stubs `[s,u)`, `(v,t]` and closed interior middle
`[u,v]` of canonical length `< c₀ a_R`, whose endpoints lie in the annulus and pass
the field-local competitor tests at a threshold `a' > a_R` (hence
`D(γ u, γ v) > a_R`, `s21_protectedMark_lower`). -/
def S21ProtectedMark {d : ℕ} (D E : ExtMetric (Space d)) (c : Space d) (ρin ρout c₀ aR : ℝ)
    (γ : ℝ → Space d) (s u v t : ℝ) : Prop :=
  s < u ∧ u < v ∧ v < t ∧ 0 < aR ∧ E.IsCurve γ s t ∧ ContinuousOn γ (Icc s t) ∧
    InjOn γ (Icc s t) ∧ MapsTo γ (Icc s t) (s21Ann c (ρin / 2) (2 * ρout)) ∧
    E.len γ u v < ENNReal.ofReal (c₀ * aR) ∧
    γ u ∈ s21Ann c ρin ρout ∧ γ v ∈ s21Ann c ρin ρout ∧
    ∃ a' : ℝ, aR < a' ∧ S21LocalLowerTests D (γ u) (γ v) c a' ρin ρout

/-- A protected mark carries the strict global discrepancy of its middle. -/
theorem s21_protectedMark_lower {d : ℕ} (D E : ExtMetric (Space d)) (hD : D.IsLength)
    (hval : Continuous D.val) {c : Space d} {ρin ρout c₀ aR : ℝ} (hρ : 0 < ρin)
    {γ : ℝ → Space d} {s u v t : ℝ} (hM : S21ProtectedMark D E c ρin ρout c₀ aR γ s u v t) :
    ENNReal.ofReal aR < D (γ u, γ v) ∧ E.len γ u v < ENNReal.ofReal (c₀ * aR) := by
  obtain ⟨-, -, -, haR, -, -, -, -, hlen, hu, -, a', ha', hconf, hstrip⟩ := hM
  refine ⟨lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (haR.trans ha')).mpr ha') ?_, hlen⟩
  apply s21_local_tests_imply_global_lower D hD (B := s21Ann c ρin ρout)
    (O := s21Ann c (ρin / 2) (2 * ρout)) (S := s21Strips c ρin ρout) _ hconf.le
    (fun σ hσ => (hstrip σ hσ).1.le)
  intro P s' t' hP hPs hleave
  have hPc : ContinuousOn P (Icc s' t') := hval.comp_continuousOn hP.2
  obtain ⟨σ, hσ, hσS, hmaps⟩ := s21_annulus_exit P hPc (hPs ▸ hu) hleave
  exact ⟨σ, hσ, hσS, hmaps.mono_right (s21Ann_subset_buffer c hρ)⟩

/-- **SV-21.8, deletion of short end stubs.** On a field-local template with
`0 < c'' < c₀` and endpoints strictly inside the annulus, the confined canonical
path, after deleting short end stubs, is a protected mark with ratio `c₀`:
lower semicontinuity of the compact-constrained competitor distances (A.2)
keeps the local tests at a slightly smaller threshold near the endpoints. -/
theorem s21_protectedMark_of_localTemplate {d : ℕ} (D : LSCMetric (Space d))
    (E : ExtMetric (Space d)) (hEval : Continuous E.val)
    {q₁ q₂ c : Space d} {c'' c₀ a ρin ρout : ℝ} (ha : 0 < a) (hc'' : 0 < c'') (hc₀ : c'' < c₀)
    (hρ : 0 < ρin)
    (hq₁ : q₁ ∈ s21OpenAnn c ρin ρout) (hq₂ : q₂ ∈ s21OpenAnn c ρin ρout)
    (hT : S21LocalTemplate D.toExtMetric E q₁ q₂ c c'' a ρin ρout) :
    ∃ (γ : ℝ → Space d) (s u v t aR : ℝ),
      S21ProtectedMark D.toExtMetric E c ρin ρout c₀ aR γ s u v t := by
  obtain ⟨hEpath, hconf, hstrip⟩ := hT
  set B := s21Ann c ρin ρout with hB
  set B' := s21Ann c (ρin / 2) (2 * ρout) with hB'
  have hc₀pos : 0 < c₀ := hc''.trans hc₀
  -- thresholds
  set m := c'' * a / c₀ with hm
  have hma : m < a := by
    rw [hm, div_lt_iff₀ hc₀pos]; nlinarith
  have hm0 : 0 < m := by positivity
  set a' := (m + a) / 2 with ha'
  set aR := (m + a') / 2 with haR
  have hq₁B : q₁ ∈ B := ⟨hq₁.1.le, hq₁.2.le⟩
  have hq₁B' : q₁ ∈ B' := s21Ann_subset_buffer c hρ hq₁B
  have hq₂B' : q₂ ∈ B' := s21Ann_subset_buffer c hρ ⟨hq₂.1.le, hq₂.2.le⟩
  have hq₁₂ : q₁ ≠ q₂ := by
    rintro rfl
    have h0 : internalEDist (D.toExtMetric.pt '' B) (D.toExtMetric.pt q₁) (D.toExtMetric.pt q₁) = 0 :=
      internalEDist_self ⟨q₁, hq₁B, rfl⟩
    rw [h0] at hconf
    exact not_lt_zero hconf
  -- the confined simple canonical arc (Lemma 12.6)
  obtain ⟨γ, s, t, hst, hγ, hγinj, hγB', hγs', hγt', hγlen⟩ :=
    s21_simple_arc_of_internal E hq₁B' hq₂B' hq₁₂ hEpath
  have hγc : ContinuousOn γ (Icc s t) := hEval.comp_continuousOn hγ.2
  -- lower semicontinuity of the tests
  have hlsc1 := S15.lowerSemicontinuous_internalEDist_compact D (s21Ann_isCompact c ρin ρout)
  have hlsc2 := S15.lowerSemicontinuous_internalEDist_compact D
    (s21Ann_isCompact c (ρin / 2) (2 * ρout))
  have hSsub : s21Strips c ρin ρout ⊆ B := by
    intro x hx
    have hle : ρin ≤ ρout := (hq₁.1.trans hq₁.2).le
    rcases hx with h | h
    · exact ⟨h.ge, h ▸ hle⟩
    · exact ⟨h ▸ hle, h.le⟩
  have hScl : IsClosed (s21Strips c ρin ρout) := by
    have hf : Continuous (fun x : Space d => cubicalRadius (x - c)) :=
      continuous_cubicalRadius.comp (continuous_id.sub continuous_const)
    exact (isClosed_eq hf continuous_const).union (isClosed_eq hf continuous_const)
  haveI : CompactSpace (s21Strips c ρin ρout) :=
    isCompact_iff_compactSpace.mp ((s21Ann_isCompact c ρin ρout).of_isClosed_subset hScl hSsub)
  set hfun : Space d → ℝ≥0∞ := fun x => ⨅ σ : s21Strips c ρin ρout,
    internalEDist (D.toExtMetric.pt '' B') (D.toExtMetric.pt x) (D.toExtMetric.pt (σ : Space d))
  have hhlsc : LowerSemicontinuous hfun :=
    Appendix.lowerSemicontinuous_iInf_compact_parameter (S := Space d)
      (T := s21Strips c ρin ρout)
      (f := fun p => internalEDist (D.toExtMetric.pt '' B') (D.toExtMetric.pt p.1)
        (D.toExtMetric.pt (p.2 : Space d)))
      (hlsc2.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  have hhq (q : Space d) (hq : ∀ σ ∈ s21Strips c ρin ρout, ENNReal.ofReal a <
      internalEDist (D.toExtMetric.pt '' B') (D.toExtMetric.pt q) (D.toExtMetric.pt σ)) :
      ENNReal.ofReal a' < hfun q :=
    lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff ha).mpr (by linarith))
      (le_iInf fun σ => (hq σ σ.2).le)
  have hopenAnn : IsOpen (s21OpenAnn c ρin ρout) := by
    have hf : Continuous (fun x : Space d => cubicalRadius (x - c)) :=
      continuous_cubicalRadius.comp (continuous_id.sub continuous_const)
    exact (isOpen_lt continuous_const hf).inter (isOpen_lt hf continuous_const)
  -- neighbourhoods of the two endpoints on which the tests hold at threshold `a'`
  have hpair : {p : Space d × Space d | ENNReal.ofReal a' <
      internalEDist (D.toExtMetric.pt '' B) (D.toExtMetric.pt p.1) (D.toExtMetric.pt p.2)} ∈
      nhds (q₁, q₂) :=
    hlsc1 (q₁, q₂) _ (lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff ha).mpr (by linarith)) hconf.le)
  obtain ⟨U₀, hU₀, V₀, hV₀, hUV⟩ := mem_nhds_prod_iff.mp hpair
  have hU : U₀ ∩ ({x | ENNReal.ofReal a' < hfun x} ∩ s21OpenAnn c ρin ρout) ∈ nhds q₁ :=
    Filter.inter_mem hU₀ (Filter.inter_mem (hhlsc q₁ _ (hhq q₁ fun σ hσ => (hstrip σ hσ).1))
      (hopenAnn.mem_nhds hq₁))
  have hV : V₀ ∩ ({x | ENNReal.ofReal a' < hfun x} ∩ s21OpenAnn c ρin ρout) ∈ nhds q₂ :=
    Filter.inter_mem hV₀ (Filter.inter_mem (hhlsc q₂ _ (hhq q₂ fun σ hσ => (hstrip σ hσ).2))
      (hopenAnn.mem_nhds hq₂))
  -- times near the ends
  have hcs : ContinuousWithinAt γ (Icc s t) s := hγc s (left_mem_Icc.mpr hst.le)
  have hct : ContinuousWithinAt γ (Icc s t) t := hγc t (right_mem_Icc.mpr hst.le)
  rw [← hγs'] at hU
  rw [← hγt'] at hV
  obtain ⟨δ₁, hδ₁, hδ₁U⟩ := Metric.mem_nhdsWithin_iff.mp (hcs hU)
  obtain ⟨δ₂, hδ₂, hδ₂V⟩ := Metric.mem_nhdsWithin_iff.mp (hct hV)
  set e₁ := min δ₁ ((t - s) / 3) / 2 with he₁
  set e₂ := min δ₂ ((t - s) / 3) / 2 with he₂
  have he₁pos : 0 < e₁ := by have : 0 < (t - s) / 3 := by linarith
                             positivity
  have he₂pos : 0 < e₂ := by have : 0 < (t - s) / 3 := by linarith
                             positivity
  have he₁le : e₁ ≤ (t - s) / 6 := by
    have := min_le_right δ₁ ((t - s) / 3); rw [he₁]; linarith
  have he₂le : e₂ ≤ (t - s) / 6 := by
    have := min_le_right δ₂ ((t - s) / 3); rw [he₂]; linarith
  have he₁δ : e₁ < δ₁ := by
    have := min_le_left δ₁ ((t - s) / 3); rw [he₁]; linarith
  have he₂δ : e₂ < δ₂ := by
    have := min_le_left δ₂ ((t - s) / 3); rw [he₂]; linarith
  set u := s + e₁
  set v := t - e₂
  have huI : u ∈ Icc s t := ⟨by linarith, by linarith⟩
  have hvI : v ∈ Icc s t := ⟨by linarith, by linarith⟩
  have hub : u ∈ Metric.ball s δ₁ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith : u - s > 0)]
    linarith
  have hvb : v ∈ Metric.ball t δ₂ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith : v - t < 0)]
    linarith
  have hγu := hδ₁U ⟨hub, huI⟩
  have hγv := hδ₂V ⟨hvb, hvI⟩
  have haR0 : 0 < aR := by rw [haR]; linarith
  refine ⟨γ, s, u, v, t, aR, by linarith, by linarith, by linarith, haR0, hγ, hγc, hγinj, hγB', ?_,
    ⟨hγu.2.2.1.le, hγu.2.2.2.le⟩, ⟨hγv.2.2.1.le, hγv.2.2.2.le⟩, a', (by rw [haR]; linarith),
    hUV (Set.mk_mem_prod hγu.1 hγv.1), fun σ hσ => ⟨?_, ?_⟩⟩
  · calc E.len γ u v ≤ E.len γ s t := curveLength_mono _ huI.1 hvI.2
      _ < ENNReal.ofReal (c'' * a) := hγlen
      _ ≤ ENNReal.ofReal (c₀ * aR) := by
          apply ENNReal.ofReal_le_ofReal
          have : c'' * a = c₀ * m := by rw [hm]; field_simp
          rw [this]
          exact mul_le_mul_of_nonneg_left (by rw [haR, ha']; linarith) hc₀pos.le
  · exact lt_of_lt_of_le hγu.2.1 (iInf_le_of_le ⟨σ, hσ⟩ le_rfl)
  · exact lt_of_lt_of_le hγv.2.1 (iInf_le_of_le ⟨σ, hσ⟩ le_rfl)


/-- **SV-21.8, protected marks on every template event.** For an `LSCMetric`
competitor and a canonical metric with ambient-continuous curves, every
outcome of a field-local template event with ratio `c'' < c₀` carries a
protected mark of ratio `c₀` (Proposition 13.42's input format, up to
simplicity of the arc). -/
theorem s21_localTemplateEvent_mark {d : ℕ} (hd : 1 ≤ d) {Ω : Type*}
    (D : Ω → LSCMetric (Space d)) (E : Ω → ExtMetric (Space d)) (C c₀ : ℝ)
    (τ : (Fin d → ℚ) × (Fin d → ℚ) × ℚ × ℚ × ℕ) {ω : Ω}
    (hω : ω ∈ s21LocalTemplateEvent hd (fun ω => (D ω).toExtMetric) E C τ)
    (hc'' : 0 < ((τ.2.2.1 : ℚ) : ℝ)) (hc₀ : ((τ.2.2.1 : ℚ) : ℝ) < c₀)
    (hEval : Continuous (E ω).val) :
    ∃ (γ : ℝ → Space d) (s u v t aR : ℝ),
      S21ProtectedMark (D ω).toExtMetric (E ω) (s21FarCentre hd τ.2.2.2.2) 1 (3 * τ.2.2.2.2)
        c₀ aR γ s u v t :=
  s21_protectedMark_of_localTemplate (D ω) (E ω) hEval hω.2.1 hc'' hc₀ one_pos
    hω.2.2.2.1 hω.2.2.2.2.1 hω.2.2.2.2.2


/-- **Theorem 13.46 (SV-21.19) with field-local templates.** The localization
hypothesis is discharged by `s21_local_template_localization` for the countable
family `s21LocalTemplateEvent` (field-local annular tests with exit strips);
the only SV-21-internal hypothesis left is `hsupp` for these field-local
templates. -/
theorem s21_strongRigidity_of_local_templates (p : Assembly.Parameters)
    (hlawStmt : Assembly.ReferenceLawStatement p)
    (hcomparison : ∀ Ecan Dcomp : Assembly.Rule p, Assembly.Canonical p Ecan →
      Assembly.Strong p Ecan → Assembly.Strong p Dcomp →
      S21UpperComparisonInput (HigherDimLQGMetric.normLGFLaw p.d)
        (fun g => (Dcomp g).toExtMetric) (fun g => (Ecan g).toExtMetric))
    (hdens : ∀ Ecan : Assembly.Rule p, Assembly.Canonical p Ecan → Assembly.Strong p Ecan →
      ∀ᵐ g ∂HigherDimLQGMetric.normLGFLaw p.d,
        LocalIntrinsicRationalDensityInput (Ecan g).toExtMetric)
    (hsupp : ∀ Ecan Dcomp : Assembly.Rule p, Assembly.Canonical p Ecan →
      Assembly.Strong p Ecan → Assembly.Strong p Dcomp → ∀ C : ℝ, 0 < C →
      (∀ᵐ g ∂HigherDimLQGMetric.normLGFLaw p.d, ∀ x y,
        (Ecan g).toExtMetric (x, y) ≤ ENNReal.ofReal C * (Dcomp g).toExtMetric (x, y)) →
      (∀ c : ℝ, 0 < c → c < C → 0 < HigherDimLQGMetric.normLGFLaw p.d
        {g | ∃ x y, ENNReal.ofReal c * (Dcomp g).toExtMetric (x, y) <
          (Ecan g).toExtMetric (x, y)}) →
      ∀ τ, 0 < HigherDimLQGMetric.normLGFLaw p.d
          (s21LocalTemplateEvent (le_trans (by norm_num) p.dimension)
            (fun g => (Dcomp g).toExtMetric) (fun g => (Ecan g).toExtMetric) C τ) →
        S21SuppressionData (HigherDimLQGMetric.normLGFLaw p.d)
          (fun g => (Dcomp g).toExtMetric) (fun g => (Ecan g).toExtMetric) C) :
    Assembly.StrongRigidityStatement p :=
  s21_strongRigidity p hlawStmt hcomparison
    (fun Ecan Dcomp C τ => s21LocalTemplateEvent (le_trans (by norm_num) p.dimension)
      (fun g => (Dcomp g).toExtMetric) (fun g => (Ecan g).toExtMetric) C τ)
    (fun Ecan Dcomp hCan hE hD C hC _ _ =>
      s21_local_template_localization p Dcomp Ecan hD hE (hdens Ecan hCan hE) hC)
    hsupp

end PositiveQMetric

#print axioms PositiveQMetric.s21_annulus_exit
#print axioms PositiveQMetric.s21_localTemplate_global
#print axioms PositiveQMetric.s21_exists_localTemplate
#print axioms PositiveQMetric.s21_localTemplateEvent_discrepancy
#print axioms PositiveQMetric.s21_local_template_localization
#print axioms PositiveQMetric.s21_strongRigidity_of_local_templates
#print axioms PositiveQMetric.s21_simple_arc_of_internal
#print axioms PositiveQMetric.s21_protectedMark_lower
#print axioms PositiveQMetric.s21_protectedMark_of_localTemplate
#print axioms PositiveQMetric.s21_localTemplateEvent_mark
