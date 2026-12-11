import PositiveQMetric.S20.S20cModuliSpan
import PositiveQMetric.S20.S20cObstacleB

/-!
# S20c-Moduli: field 3's last input, the moduli event, PROVED

Target: `S20cModuliEventInput p` (`S20/S20cObstacleCover.lean`). Packet S20c-Moduli; see
`planning/reports/S20c-Moduli.md`.

* the **metric half** (crossings, inverse Hölder) is S20c-ObstacleB's `s20ob_lowEvent` (and,
  independently, `s20mod_crossEvent` in `S20cModuliCross.lean`);
* the **span cap** (clause (iii), Lemma 13.37 on a local event with a deterministic constant):
  `s20mod_spanCapInput_holds` (`S20cModuliSpan.lean`), packaged here as `s20mod_spanCap`;
* the **occupation modulus** (clause (iv)): the local window event `s20mod_occEvent`
  (T08-GA's lattice vertex shells, E-24's concentration) and the deterministic bound
  `s20mod_occ_clause` (Lemma 13.13 at one fixed scale, explicit constants, from the span cap).

Results: `s20cModuliEventInput_holds`, `s20mod_obstacleClassInput_holds`, `s20mod_field3_holds`;
the intermediate reductions `s20mod_geoInput_of_spanCap` (S20c-ObstacleB's `S20obGeoInput`) and
`s20cModuliEventInput_of_spanCap`.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal
open LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (obox cbox)

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-- **Lemma 13.37's span cap on a completed-local event** (proved: `s20mod_spanCap`). For a
canonical strong normalized rule there is an annulus `ann 0 a b` (`0 < a < 1 < b`) such that for every
`ε > 0` a deterministic `A` bounds, on a completed-local event of probability `≥ 1 - ε`, the
distance between any two visits of a relevant geodesic piece to `{r ≤ 3}`. This is the first
clause of `S20obGeoSample`, word for word. -/
def S20modSpanCapInput (p : Parameters) : Prop :=
  ∀ Ecan : Rule p, Canonical p Ecan → Strong p Ecan → Normalized Ecan →
    ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 1 < b ∧ ∀ ε : ℝ, 0 < ε →
      ∃ A : ℝ, ∃ G : Set (Distribution p.d), S20cCL p a b G ∧
        (normLGFLaw p.d).real Gᶜ ≤ ε ∧
        ∀ᵐ g ∂normLGFLaw p.d, g ∈ G → ∀ J c e t, S20cRelevant (Ecan g).toExtMetric J c e t →
          ∀ u ∈ Icc c e, ∀ v ∈ Icc c e, s20Rad (J u) ≤ 3 → s20Rad (J v) ≤ 3 →
            (Ecan g).toExtMetric (J u, J v) ≤ ENNReal.ofReal A

variable {d : ℕ}

/-- **The geodesic half of the moduli sample from the span cap** (the occupation modulus is
proved: `s20mod_occEvent`, `s20mod_occ_clause`). -/
theorem s20mod_geoInput_of_spanCap (p : Parameters) (H : S20modSpanCapInput p) :
    S20obGeoInput p := by
  intro Ecan hCan hE hNorm
  set μ := normLGFLaw p.d with hμ
  obtain ⟨a₁, b₁, ha₁, ha₁1, hb₁, hcap⟩ := H Ecan hCan hE hNorm
  obtain ⟨C, hC, hocc⟩ := s20mod_occEvent p hCan hE
  have ha : 0 < min a₁ (1 / 4) := lt_min ha₁ (by norm_num)
  have ha1 : min a₁ (1 / 4) < 1 := (min_le_left _ _).trans_lt ha₁1
  have hb1 : 1 < max b₁ (8 * (p.d : ℝ)) := hb₁.trans_le (le_max_left _ _)
  refine ⟨min a₁ (1 / 4), max b₁ (8 * (p.d : ℝ)), ha, ha1, hb1, fun ε hε => ?_⟩
  obtain ⟨A, G₁, hG₁, hG₁P, hG₁ae⟩ := hcap (ε / 2) (half_pos hε)
  obtain ⟨M₀, F₂, hF₂m, hF₂P, hF₂ae⟩ := hocc (ε / 2) (half_pos hε)
  obtain ⟨F₁, hF₁, hF₁e⟩ := s20c_CL_version ha1 hb1
    (s20ob_CL_mono (min_le_left _ _) (le_max_left _ _) hG₁)
  have hsubann : ann (0 : Space p.d) (1 / 4) (8 * p.d) ⊆
      ann 0 (min a₁ (1 / 4)) (max b₁ (8 * (p.d : ℝ))) := fun x hx =>
    ⟨lt_of_le_of_lt (min_le_right _ _) hx.1, lt_of_lt_of_le hx.2 (le_max_right _ _)⟩
  have hF₂' : MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
      (ann 0 (min a₁ (1 / 4)) (max b₁ (8 * (p.d : ℝ))))] F₂ :=
    restrictionSigma_mono _ hsubann _ hF₂m
  refine ⟨A, s20modOccM A C M₀, s20modβ C, s20modβ_pos hC, F₁ ∩ F₂,
    s20c_CL_of_measurable (hF₁.inter hF₂'), ?_, ?_⟩
  · -- failure probability
    have hcF : (F₁ ∩ F₂)ᶜ =ᵐ[μ] (G₁ ∩ F₂)ᶜ := (hF₁e.symm.inter (EventuallyEq.refl _ _)).compl
    rw [measureReal_def, measure_congr hcF]
    have hle : μ (G₁ ∩ F₂)ᶜ ≤ μ G₁ᶜ + μ F₂ᶜ := by
      rw [compl_inter]; exact measure_union_le _ _
    have h1' : μ G₁ᶜ ≤ ENNReal.ofReal (ε / 2) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ G₁ᶜ)]
      exact ENNReal.ofReal_le_ofReal hG₁P
    have htot : μ (G₁ ∩ F₂)ᶜ ≤ ENNReal.ofReal ε := by
      refine hle.trans ((add_le_add h1' hF₂P).trans_eq ?_)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring
    exact ENNReal.toReal_le_of_le_ofReal hε.le htot
  · -- the geodesic half on the success event
    filter_upwards [hG₁ae, hF₁e, hF₂ae, s20c_ae_sample p hCan hE,
      i16_ae_isLength_of_preStrong hE.2.1] with g h1g hgF h2g hcont hlen hgFm
    have hG : g ∈ G₁ := by
      have : (g ∈ G₁) = (g ∈ F₁) := hgF
      rw [this]; exact hgFm.1
    have hsh := h2g hgFm.2
    intro J c e t hrel
    have hspan := h1g hG J c e t hrel
    refine ⟨hspan, ?_⟩
    exact s20mod_occ_clause hcont.1 hlen hC hsh hrel.1
      (s20mod_four_le_of_not_mem hrel.2.2.2.1) (s20mod_four_le_of_not_mem hrel.2.2.2.2) hspan

/-- The moduli event from the span cap. -/
theorem s20cModuliEventInput_of_spanCap (p : Parameters) (H : S20modSpanCapInput p) :
    S20cModuliEventInput p :=
  s20ob_moduliEventInput p (s20mod_geoInput_of_spanCap p H)

/-- The obstacle class (S20c-Obstacle's target) from the span cap. -/
theorem s20mod_obstacleClassInput_of_spanCap (p : Parameters) (H : S20modSpanCapInput p) :
    S20cObstacleClassInput p :=
  s20cObstacleClassInput_of_moduli p (s20cModuliEventInput_of_spanCap p H)

/-- Field 3 from `0 < Q p` and the span cap. -/
theorem s20mod_field3_of_spanCap (p : Parameters) (hQ : 0 < Q p) (H : S20modSpanCapInput p) :
    Asm6TransferCountField p :=
  s20ob_field3_of_geo p hQ (s20mod_geoInput_of_spanCap p H)

/-- **The span cap, PROVED** (`s20mod_spanCapInput_holds`, annulus `ann 0 (1/4) (8d)`). -/
theorem s20mod_spanCap (p : Parameters) : S20modSpanCapInput p := by
  intro Ecan hCan hE hNorm
  have hd1 : (1 : ℝ) ≤ p.d := by exact_mod_cast le_trans (by norm_num) p.dimension
  exact ⟨1 / 4, 8 * p.d, by norm_num, by norm_num, by linarith,
    s20mod_spanCapInput_holds p Ecan hCan hE hNorm⟩

/-- **S20c-Moduli (PROVED): field 3's last input, the moduli event with deterministic constants
on a completed-local event.** -/
theorem s20cModuliEventInput_holds (p : Parameters) : S20cModuliEventInput p :=
  s20cModuliEventInput_of_spanCap p (s20mod_spanCap p)

/-- The compact obstacle class of Lemma 13.39 (S20c-Obstacle's target), unconditionally. -/
theorem s20mod_obstacleClassInput_holds (p : Parameters) : S20cObstacleClassInput p :=
  s20cObstacleClassInput_of_moduli p (s20cModuliEventInput_holds p)

/-- **Consumer check: field 3 (`Asm6TransferCountField p`) from `0 < Q p` alone**, through
`t21r5_field3_of_two` and `s20cSupBorelInput_holds`. -/
theorem s20mod_field3_holds (p : Parameters) (hQ : 0 < Q p) : Asm6TransferCountField p :=
  t21r5_field3_of_two p hQ (s20mod_obstacleClassInput_holds p) (s20cSupBorelInput_holds p)

end PositiveQMetric

#print axioms PositiveQMetric.s20mod_crossEvent
#print axioms PositiveQMetric.s20mod_occ_clause
#print axioms PositiveQMetric.s20mod_occEvent
#print axioms PositiveQMetric.s20mod_geoInput_of_spanCap
#print axioms PositiveQMetric.s20cModuliEventInput_of_spanCap
#print axioms PositiveQMetric.s20mod_obstacleClassInput_of_spanCap
#print axioms PositiveQMetric.s20mod_field3_of_spanCap
#print axioms PositiveQMetric.s20mod_spanCapInput_holds
#print axioms PositiveQMetric.s20mod_spanCap
#print axioms PositiveQMetric.s20cModuliEventInput_holds
#print axioms PositiveQMetric.s20mod_obstacleClassInput_holds
#print axioms PositiveQMetric.s20mod_field3_holds
