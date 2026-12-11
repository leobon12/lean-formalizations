import PositiveQMetric.S19.FixedRadius
import PositiveQMetric.S19.ReferenceMeasurable
import SupercriticalLQGUniqueness.B2.Median.MedianTransfer
import PositiveQMetric.S12.IntrinsicCompact
import PositiveQMetric.S12.OriginalSpaceExtraction

/-!
# SV-19.9: the actual internal normalizing variable converges, median one

Theorem 13.35, paper p. 87, text lines 4586–4591: "Weak uniqueness already gives
dilation invariance modulo a scalar, so Lemma 13.32 applies at `R = 2`. Buffered
recovery gives the upper limit for internal distances with rational endpoints.
Compact extraction of near-minimizers in `B̄₂` gives the lower limit, identified
with the open-ball distance by (13.32). Consequently the prelimit internal
normalizing variable converges along every enhanced subsequence to the actual
internal distance of its metric limit. Its prelimit median is one; Portmanteau
makes one a limiting median."

Blueprint `SV-19.9`. The assembly's `Coupling`/`IsCoupledLimit` carries only
global epigraph convergence, which (XR-1, SV-19 survey) does not control the
internal normalizing variable. The *enhanced* coupled subsequence is therefore
taken as an abstract probability space with the limit metric `D(field)` and the
prelimit variables `Y n`, and the two §12 facts used by the source are explicit
hypotheses about it, exactly as stated in the blueprint:
`hrec` (Lemma 12.8 / SV-11.18–11.19, buffered recovery with the fixed rational
endpoints `0,e₁`: upper limit at most the open-cube internal distance) and
`hext` (Lemma 12.5 / SV-11.12, compact extraction of near-minimizers: lower
limit at least the closed-cube constrained distance). The in-packet content is
the identification of the closed-cube distance with the open one at the fixed
radius `R=2` (SV-19.3, `s19_fixed_radius_open_eq_closed`, using SV-19.4's
shape law) and the median transfer (`isMedian_of_ae_tendsto`, R9).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
open HigherDimLFPP.DGZ (obox cbox obox_subset_cbox)

namespace PositiveQMetric

open Assembly

theorem s19_cube_eq_obox (d : ℕ) : HigherDimLFPP.cube d = obox (0 : Space d) 2 := by
  ext x; simp [HigherDimLFPP.cube, HigherDimLFPP.DGZ.obox]

/-- **SV-19.9.** Along an enhanced coupled subsequence (abstract carrier with
the recovery and extraction properties of §12), the prelimit internal
normalizing variables converge a.s. to the actual open-cube reference distance
of the limit metric. -/
theorem s19_internal_variable_tendsto (p : Parameters) (D : Rule p) (hPre : PreStrong p D)
    (hscale : ∀ s : ℝ, 0 < s → ∃ k : ℝ, 0 < k ∧ S19TransformIdentity p D s k)
    (haccess : ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d,
      S19IntrinsicRationalAccessInput (D h).toExtMetric)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (field : Ω → Distribution p.d) (hfield : Measurable field)
    (hlaw : P.map field = HigherDimLQGMetric.normLGFLaw p.d)
    (Y : ℕ → Ω → ℝ≥0∞)
    (hrec : ∀ᵐ ω ∂P, limsup (fun n => Y n ω) atTop ≤ reference D (field ω))
    (hext : ∀ᵐ ω ∂P,
      LQGMetric.MetricGeometry.internalEDist
          ((D (field ω)).toExtMetric.pt '' cbox (0 : Space p.d) 2)
          ((D (field ω)).toExtMetric.pt 0) ((D (field ω)).toExtMetric.pt (HigherDimLFPP.e₁ p.d))
        ≤ liminf (fun n => Y n ω) atTop) :
    ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 (reference D (field ω))) := by
  have hfix := s19_fixed_radius_open_eq_closed p D hPre hscale haccess two_pos
  have hfixP : ∀ᵐ ω ∂P, s19_cubeEqualityEvent (D (field ω)).toExtMetric 2 :=
    ae_of_ae_map hfield.aemeasurable (by rw [hlaw]; exact hfix)
  filter_upwards [hrec, hext, hfixP] with ω h1 h2 h3
  have h0 : (0 : Space p.d) ∈ obox (0 : Space p.d) 2 := by
    rw [← s19_cube_eq_obox]; exact HigherDimLFPP.zero_mem_cube p.d
  have he : HigherDimLFPP.e₁ p.d ∈ obox (0 : Space p.d) 2 := by
    rw [← s19_cube_eq_obox]; exact HigherDimLFPP.e₁_mem_cube p.d
  have heq := h3 ⟨0, h0⟩ ⟨_, he⟩
  unfold ExtMetric.internal at heq
  have href : reference D (field ω) =
      LQGMetric.MetricGeometry.internalEDist
          ((D (field ω)).toExtMetric.pt '' cbox (0 : Space p.d) 2)
          ((D (field ω)).toExtMetric.pt 0) ((D (field ω)).toExtMetric.pt (HigherDimLFPP.e₁ p.d)) := by
    unfold reference internal
    rw [s19_cube_eq_obox]
    exact heq
  rw [← href] at h2
  exact tendsto_of_le_liminf_of_limsup_le h2 h1

/-- **SV-19.9, median one.** If every prelimit variable has median one (the
definition (2.8) of `a_ε` with positive normalization), the limit reference
distance has median one, i.e. `Assembly.Normalized D`. -/
theorem s19_normalized_of_enhanced (p : Parameters) (D : Rule p) (hPre : PreStrong p D)
    (hscale : ∀ s : ℝ, 0 < s → ∃ k : ℝ, 0 < k ∧ S19TransformIdentity p D s k)
    (haccess : ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d,
      S19IntrinsicRationalAccessInput (D h).toExtMetric)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (field : Ω → Distribution p.d) (hfield : Measurable field)
    (hlaw : P.map field = HigherDimLQGMetric.normLGFLaw p.d)
    (Y : ℕ → Ω → ℝ≥0∞) (hYm : ∀ n, AEMeasurable (Y n) P)
    (hYmed : ∀ n, SupercriticalLQGUniqueness.IsMedian P (Y n) 1)
    (hrec : ∀ᵐ ω ∂P, limsup (fun n => Y n ω) atTop ≤ reference D (field ω))
    (hext : ∀ᵐ ω ∂P,
      LQGMetric.MetricGeometry.internalEDist
          ((D (field ω)).toExtMetric.pt '' cbox (0 : Space p.d) 2)
          ((D (field ω)).toExtMetric.pt 0) ((D (field ω)).toExtMetric.pt (HigherDimLFPP.e₁ p.d))
        ≤ liminf (fun n => Y n ω) atTop) :
    Normalized D := by
  have hconv := s19_internal_variable_tendsto p D hPre hscale haccess P field hfield hlaw Y
    hrec hext
  have hmeas := s19_measurable_reference p D hPre.borel
  have hmedP := SupercriticalLQGUniqueness.B2.Median.isMedian_of_ae_tendsto P Y
    (fun ω => reference D (field ω)) hYm (hmeas.comp hfield).aemeasurable hconv 1 hYmed
  have := s19_normLGFLaw_prob p
  refine ⟨hmeas.aemeasurable, ?_, ?_⟩
  · have h1 := hmedP.2.1
    rw [← hlaw, Measure.map_apply hfield (measurableSet_le hmeas measurable_const)]
    exact h1
  · have h2 := hmedP.2.2
    rw [← hlaw, Measure.map_apply hfield (measurableSet_le measurable_const hmeas)]
    exact h2


/-! ## The deterministic form of SV-19.9 from the §12 inputs -/

/-- **SV-19.9, upper limit** (blueprint: "Buffered finite-path recovery with
fixed rational endpoints gives `limsup Y_ε ≤ X+δ`"). Deterministic, for one
realization, from Lemma 12.8 (`FinitePathRecoveryInput`). -/
theorem s19_internal_limsup_le_of_recovery {d : ℕ} (Dn : ℕ → ExtMetric (Space d))
    (D : ExtMetric (Space d)) (hrec : FinitePathRecoveryInput Dn D) {U : Set (Space d)}
    (hU : IsOpen U) (p q : Fin d → ℚ) (hp : HigherDimLFPP.ratPt p ∈ U)
    (hq : HigherDimLFPP.ratPt q ∈ U) :
    limsup (fun n => (Dn n).internal U (⟨_, hp⟩, ⟨_, hq⟩)) atTop ≤
      D.internal U (⟨_, hp⟩, ⟨_, hq⟩) := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro r hr
  obtain ⟨P, a, b, hP, hPU, hPa, hPb, hlen⟩ := D.exists_curve_of_internal_lt _ _ hr
  obtain ⟨Qn, hQ, -, hQlen, hQa, hQb⟩ := hrec P a b hP (lt_of_lt_of_le hlen le_top) U hU hPU
  have hle : ∀ n, (Dn n).internal U (⟨_, hp⟩, ⟨_, hq⟩) ≤ (Dn n).len (Qn n) a b := by
    intro n
    have h := (Dn n).internal_le_len U (hQ n).1 (hQ n).2
    have e1 : (⟨Qn n a, (hQ n).2 (left_mem_Icc.mpr (hQ n).1.1)⟩ : U) = ⟨_, hp⟩ :=
      Subtype.ext ((hQa p hPa n).trans hPa)
    have e2 : (⟨Qn n b, (hQ n).2 (right_mem_Icc.mpr (hQ n).1.1)⟩ : U) = ⟨_, hq⟩ :=
      Subtype.ext ((hQb q hPb n).trans hPb)
    rw [e1, e2] at h
    exact h
  have hlt : ∀ᶠ n in atTop, (Dn n).len (Qn n) a b < r := hQlen (gt_mem_nhds hlen)
  have hev : ∀ᶠ n in atTop, (Dn n).internal U (⟨_, hp⟩, ⟨_, hq⟩) ≤ r :=
    hlt.mono fun n hn => (hle n).trans hn.le
  exact limsup_le_of_le (by isBoundedDefault) hev

/-- **SV-19.9, deterministic form.** For one realization: if the prelimit
metrics (continuous for the Euclidean topology) converge epigraphically to `D`
(Proposition 12.3), satisfy the recovery of Lemma 12.8, and `D` satisfies
(13.32) at `R = 2` (SV-19.3), then the prelimit open-cube internal distance
between two rational points of `B₂` converges to the limit's actual one. The
lower limit uses only epigraph convergence (`compactPathExtractionInput_of_epigraph`
and `intrinsic_le_liminf_of_compact_buffer`, SV-12.2/12.4). -/
theorem s19_internal_tendsto_of_epigraph_recovery {d : ℕ} (Dn : ℕ → ExtMetric (Space d))
    (D : LSCMetric (Space d)) (hvaln : ∀ n, Continuous (Dn n).val)
    (hepi : EpigraphConvergenceInput Dn D.toExtMetric)
    (hrec : FinitePathRecoveryInput Dn D.toExtMetric)
    (hcube : s19_cubeEqualityEvent D.toExtMetric 2)
    (p q : Fin d → ℚ) (hp : HigherDimLFPP.ratPt p ∈ obox (0 : Space d) 2)
    (hq : HigherDimLFPP.ratPt q ∈ obox (0 : Space d) 2) :
    Tendsto (fun n => (Dn n).internal (obox (0 : Space d) 2) (⟨_, hp⟩, ⟨_, hq⟩)) atTop
      (𝓝 (D.toExtMetric.internal (obox (0 : Space d) 2) (⟨_, hp⟩, ⟨_, hq⟩))) := by
  have hext := compactPathExtractionInput_of_epigraph D Dn hvaln hepi
  have hK : IsCompact (cbox (0 : Space d) 2) := by
    have := S13.isCompact_linfDist_sublevel (0 : Space d) 2
    rwa [show {x | HigherDimLQGMetric.DGZ.linfDist (0 : Space d) x ≤ 2} = cbox (0 : Space d) 2 from
      Set.ext fun _ => HigherDimLQGMetric.DGZ.linfDist_le_iff (by norm_num : (0 : ℝ) ≤ 2)] at this
  have hlow := intrinsic_le_liminf_of_compact_buffer Dn D.toExtMetric hext
    hK (obox_subset_cbox 0 2) subset_rfl
    ⟨_, hp⟩ ⟨_, hq⟩
  have hup := s19_internal_limsup_le_of_recovery Dn D.toExtMetric hrec
    (HigherDimLFPP.DGZ.isOpen_obox 0 2) p q hp hq
  have heq := hcube ⟨_, hp⟩ ⟨_, hq⟩
  rw [← heq] at hlow
  exact tendsto_of_le_liminf_of_limsup_le hlow hup

end PositiveQMetric

#print axioms PositiveQMetric.s19_internal_variable_tendsto
#print axioms PositiveQMetric.s19_normalized_of_enhanced
#print axioms PositiveQMetric.s19_internal_limsup_le_of_recovery
#print axioms PositiveQMetric.s19_internal_tendsto_of_epigraph_recovery
