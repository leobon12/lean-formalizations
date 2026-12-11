import PositiveQMetric.S20.S20cObstacleBEvent
import PositiveQMetric.S21.F3Close
import PositiveQMetric.S20.S20cSupBorel

/-!
# S20c-ObstacleB: field 3's last input from the geodesic moduli alone

Target: `S20cObstacleClassInput p` (`S20/S20CoreCompact.lean`), the compact obstacle class of
Lemma 13.39 (paper pp. 89–90, text 4718–4777). Packet S20c-ObstacleB; see
`planning/reports/S20c-ObstacleB.md`.

S20c-Obstacle (`S20/S20cObstacleCover.lean`) reduced the target to the moduli event
`S20cModuliEventInput p` (`s20cObstacleClassInput_of_moduli`). Its sample `S20cModuliSample` has
two halves:

* the **metric half**: the crossing bounds `c₁` (spheres `3`, `2`) and `c₂` (spheres `2`,
  `3/2`), and the global inverse Hölder bound on `{1 ≤ r ≤ 4}`. It is PROVED here on
  completed-local events with deterministic constants (`s20ob_lowEvent`, `s20ob_moduli_of_low`):
  the global lower bounds follow
  from internal-distance lower bounds in the open annulus `ann 0 (1/4) b₂` (crossing lemma), whose
  event is Borel through S20c-SupBorel's jointly Borel internal distances, local by PreStrong
  locality, and of probability `→ 1` by lower semicontinuity and SV-13.16;
* the **geodesic half**: Lemma 13.37's span cap and the occupation modulus (13.34, second
  inequality) along relevant geodesic pieces. This is the one named hypothesis `S20obGeoInput`.

* `s20ob_moduliEventInput`: `S20cModuliEventInput p` from `S20obGeoInput p`;
* `s20ob_obstacleClassInput`: the target from `S20obGeoInput p`;
* `s20ob_field3_of_geo`: field 3 (`Asm6TransferCountField p`) from `0 < Q p` and
  `S20obGeoInput p`, through `t21r5_field3_of_two` and `s20cSupBorelInput_holds`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal
open LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (obox)

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-- **The geodesic half of `S20cModuliSample`** (its last conjunct): for every relevant geodesic
piece, the span cap `A` between visits to the collector `{r ≤ 3}` (Lemma 13.37) and the occupation
modulus `E ≤ M |·|^β` on the shell `{9/8 ≤ r ≤ 23/8}` ((13.34), second inequality). -/
def S20obGeoSample {d : ℕ} (E : ExtMetric (Space d)) (A M β : ℝ) : Prop :=
  ∀ J c e t, S20cRelevant E J c e t →
    (∀ u ∈ Icc c e, ∀ v ∈ Icc c e, s20Rad (J u) ≤ 3 → s20Rad (J v) ≤ 3 →
      E (J u, J v) ≤ ENNReal.ofReal A) ∧
    (∀ u ∈ Icc c e, ∀ v ∈ Icc c e, J u ∈ s20cKocc d → J v ∈ s20cKocc d →
      (E (J u, J v)).toReal ≤ M * dist (J u) (J v) ^ β)

/-- **The named hypothesis (geodesic moduli on a completed-local event).** For a canonical strong
normalized rule there is an annulus `ann 0 a b` (`0 < a < 1 < b`) such that for every `ε > 0`
deterministic `A, M, β > 0` satisfy the geodesic half of the moduli sample on a completed-local
event of probability `≥ 1 - ε`. -/
def S20obGeoInput (p : Parameters) : Prop :=
  ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → Normalized Ecan →
    ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 1 < b ∧ ∀ ε : ℝ, 0 < ε →
      ∃ A M β : ℝ, 0 < β ∧ ∃ G : Set (Distribution p.d), S20cCL p a b G ∧
        (normLGFLaw p.d).real Gᶜ ≤ ε ∧
        ∀ᵐ g ∂normLGFLaw p.d, g ∈ G → S20obGeoSample (Ecan g).toExtMetric A M β

variable {p : Parameters}

/-- Completed-local events stay completed-local in a larger annulus. -/
theorem s20ob_CL_mono {a b a' b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b')
    {Ev : Set (Distribution p.d)} (h : S20cCL p a b Ev) : S20cCL p a' b' Ev := by
  obtain ⟨V, Good, hV, h1, h2, h3⟩ := h
  refine ⟨V, Good, fun x hx => ?_, h1, h2, h3⟩
  obtain ⟨h4, h5⟩ := hV hx
  exact ⟨lt_of_le_of_lt ha h4, lt_of_lt_of_le h5 hb⟩

/-- **The moduli event from the geodesic half.** -/
theorem s20ob_moduliEventInput (p : Parameters) (H : S20obGeoInput p) :
    S20cModuliEventInput p := by
  intro Ecan hCan hE hNorm
  have hd2 : 2 ≤ p.d := le_trans (by norm_num) p.dimension
  obtain ⟨hprob, -, -⟩ := s21_normLGFLaw_isLGFPlusCont hd2
  set μ := normLGFLaw p.d with hμ
  obtain ⟨a₁, b₁, ha₁, ha₁1, hb₁, hgeo⟩ := H Ecan hCan hE hNorm
  obtain ⟨b₂, α, hb₂, hα, hU, hlow⟩ := s20ob_lowEvent p hCan hE
  obtain ⟨Dk₀, hDk₀⟩ := Metric.isBounded_iff.mp (isCompact_s20cShell (d := p.d) 1 4).isBounded
  set Dk : ℝ := max Dk₀ 0 with hDk
  have hdiam : ∀ x ∈ s20cShell p.d 1 4, ∀ y ∈ s20cShell p.d 1 4, ‖x - y‖ ≤ Dk := by
    intro x hx y hy
    rw [← dist_eq_norm]
    exact (hDk₀ hx hy).trans (le_max_left _ _)
  set a : ℝ := min a₁ (1 / 4) with hadef
  set b : ℝ := max b₁ b₂ with hbdef
  have ha : 0 < a := lt_min ha₁ (by norm_num)
  have ha1 : a < 1 := (min_le_left _ _).trans_lt ha₁1
  have hb1 : 1 < b := hb₁.trans_le (le_max_left _ _)
  have hann : s20Annulus p.d ⊆ ann 0 a b := by
    intro x hx
    have hx1 : 1 < s20Rad x := hx.1
    have hx2 : s20Rad x < 4 := hx.2
    obtain ⟨h1, h2⟩ := hU x (by linarith) (by linarith)
    exact ⟨lt_of_le_of_lt (min_le_right _ _) h1, lt_of_lt_of_le h2 (le_max_right _ _)⟩
  refine ⟨a, b, ha, ha1, hb1, hann, fun ε hε => ?_⟩
  obtain ⟨A, M, β, hβ, G₁, hG₁, hG₁P, hG₁ae⟩ := hgeo (ε / 2) (half_pos hε)
  obtain ⟨n, G₂, hG₂, hG₂P, hG₂ae⟩ := hlow (ε / 2) (half_pos hε)
  set c : ℝ := 1 / ((n : ℝ) + 1) with hcdef
  have hc : 0 < c := by positivity
  set Mi : ℝ := ((n : ℝ) + 1) + Dk * (c ^ α)⁻¹ with hMi
  set M' : ℝ := max M Mi with hM'
  obtain ⟨F₁, hF₁, hF₁e⟩ := s20c_CL_version ha1 hb1
    (s20ob_CL_mono (min_le_left _ _) (le_max_left _ _) hG₁)
  obtain ⟨F₂, hF₂, hF₂e⟩ := s20c_CL_version ha1 hb1
    (s20ob_CL_mono (min_le_right _ _) (le_max_right _ _) hG₂)
  set F : Set (Distribution p.d) := F₁ ∩ F₂ with hF
  have hFm : MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
      (ann 0 a b)] F := hF₁.inter hF₂
  have hFe : G₁ ∩ G₂ =ᵐ[μ] F := hF₁e.inter hF₂e
  refine ⟨A, M', α, β, c, c, hα, hβ, hc, hc, F, s20c_CL_of_measurable hFm, ?_, ?_⟩
  · -- failure probability
    have hcF : Fᶜ =ᵐ[μ] (G₁ ∩ G₂)ᶜ := hFe.symm.compl
    rw [measureReal_def, measure_congr hcF]
    have hle : μ (G₁ ∩ G₂)ᶜ ≤ μ G₁ᶜ + μ G₂ᶜ := by
      rw [compl_inter]; exact measure_union_le _ _
    have h1' : μ G₁ᶜ ≤ ENNReal.ofReal (ε / 2) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ G₁ᶜ)]
      exact ENNReal.ofReal_le_ofReal hG₁P
    have h2' : μ G₂ᶜ ≤ ENNReal.ofReal (ε / 2) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ G₂ᶜ)]
      exact ENNReal.ofReal_le_ofReal hG₂P
    have htot : μ (G₁ ∩ G₂)ᶜ ≤ ENNReal.ofReal ε := by
      refine hle.trans ((add_le_add h1' h2').trans_eq ?_)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring
    exact ENNReal.toReal_le_of_le_ofReal hε.le htot
  · -- the moduli sample on the success event
    filter_upwards [hG₁ae, hG₂ae, hFe, s20c_ae_sample p hCan hE,
      i16_ae_isLength_of_preStrong hE.2.1] with g h1g h2g hgF hcont hlen hgFm
    have hgEv : g ∈ G₁ ∩ G₂ := by rw [hgF]; exact hgFm
    have hlowg := h2g hgEv.2
    have hgeog := h1g hgEv.1
    obtain ⟨hc1, hc2, hinv⟩ := s20ob_moduli_of_low (Ecan g).toExtMetric hcont.1 hlen hU hα hc
      (by positivity) (le_max_right _ _) hdiam hlowg
    refine ⟨hc1, hc2, fun x hx y hy => (hinv x hx y hy).trans ?_, fun J c' e t hrel => ?_⟩
    · exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _
    · obtain ⟨hspan, hocc⟩ := hgeog J c' e t hrel
      refine ⟨hspan, fun u hu v hv hu' hv' => (hocc u hu v hv hu' hv').trans ?_⟩
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg dist_nonneg _)

/-- **S20c-ObstacleB (CONDITIONAL on `S20obGeoInput`): field 3's last input.** -/
theorem s20ob_obstacleClassInput (p : Parameters) (H : S20obGeoInput p) :
    S20cObstacleClassInput p :=
  s20cObstacleClassInput_of_moduli p (s20ob_moduliEventInput p H)

/-- **Consumer check: field 3 from `0 < Q p` and the geodesic half alone.** -/
theorem s20ob_field3_of_geo (p : Parameters) (hQ : 0 < Q p) (H : S20obGeoInput p) :
    Asm6TransferCountField p :=
  t21r5_field3_of_two p hQ (s20ob_obstacleClassInput p H) (s20cSupBorelInput_holds p)

end PositiveQMetric

#print axioms PositiveQMetric.s20ob_curve_cross
#print axioms PositiveQMetric.s20ob_moduli_of_low
#print axioms PositiveQMetric.s20ob_lowEvent
#print axioms PositiveQMetric.s20ob_moduliEventInput
#print axioms PositiveQMetric.s20ob_obstacleClassInput
#print axioms PositiveQMetric.s20ob_field3_of_geo
