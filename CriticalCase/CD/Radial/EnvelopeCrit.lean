import CriticalCase.CD.Radial.InterfacesMark
import CriticalCase.CD.Radial.Envelope

/-!
# ENV44: Proposition 4.4 at `a = 0` for the repaired marks `critMark` (PLAN-CD-ENDGAME, packet P-CD-E-ENV44)

Source: CD Proposition 4.4, l. 617–656. Normative statement: `planning/drafts/PLAN-CD-ENDGAME/Probe.lean`
(`-- STEP ENV44`).

* **(a) The count (4.8)** for any mark process follows from Lemma 4.3 for it by R9's measure- and mark-generic core
  `Envelope.envelopeCount_gen` (`envelopeCount_of_marksBuffered`, the probe's proved term).
* **(b) The geometry** (`c_E = 5`) holds for any jointly measurable mark process `mk ≥ 1`
  (`envelopeGeometryM_of_mark`): on `critGood`, the deterministic `PB10.envelope_geometry_abstract` with the change of
  variables `Envelope.ofReal_jInt_mul_lintegral_tClock_crit` (mark-free) — the landed proof of
  `Envelope.envelope_geometry_pathwise_crit` with `mk` for `Marks.envMark L 0 γ ξ`. `critMark` is jointly measurable
  (`measurable_critMark`) and `≥ 1` (it is a `markRaw`).

**Headline.** M43 (`marksBuffered_critMark`) is not landed, so by rule D-6 the headline is `envelope_critMark_of`, with
M43's probe conclusion as the hypothesis `hMB`. Plug once M43 lands:
`envelope_critMark_of hd hξ hD hL (marksBuffered_critMark hd hξ hD hL)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace CriticalCase.CD.Radial

open ConformalDimension ConformalDimension.Radial HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ} [NeZero d] {ξ : ℝ}

/-- **Proposition 4.4 (a) for any mark process** from Lemma 4.3 for it (R9's generic core; the probe's term). -/
theorem envelopeCount_of_marksBuffered (hξ : 0 < ξ) {mk : ℝ → envSpace d → ℝ≥0∞}
    (h : MarksBufferedStatementM d ξ mk) : EnvelopeCountStatementM d ξ mk :=
  Envelope.envelopeCount_gen (critLaw d ξ (Field.residualLaw d)) (fun ω u => mk (tClock ξ 0 ω u) ω) hξ h

omit [NeZero d] in
/-- `J_{t(u)} R(u) = ∫_{−∞}^{t(u)} e^{ξ w(s)} mk(s) ds` on `critGood` (the `envRM` copy of
`Envelope.ofReal_jInt_mul_envR_crit`; the change of variables does not see the mark). -/
theorem ofReal_jInt_mul_envRM_crit (hξ : 0 < ξ) {ω : envSpace d} (hω : ω ∈ critGood d ξ)
    (mk : ℝ → envSpace d → ℝ≥0∞) (u : ℝ) :
    ENNReal.ofReal (jInt ξ ω (tClock ξ 0 ω u)) * envRM ξ mk ω u =
      ∫⁻ s in Iic (tClock ξ 0 ω u), ENNReal.ofReal (Real.exp (ξ * ω.1 s)) * mk s ω :=
  Envelope.ofReal_jInt_mul_lintegral_tClock_crit hξ hω (fun s => mk s ω) u

omit [NeZero d] in
/-- **Proposition 4.4 (b), pathwise, for any measurable mark process `mk ≥ 1`** (`c_E = 5`): on `critGood`, for a
proper length metric whose cell marks are `mk`. Twin of `Envelope.envelope_geometry_pathwise_crit`. -/
theorem envelope_geometry_pathwise_mark (hd : 2 ≤ d) (hξ : 0 < ξ) {mk : ℝ → envSpace d → ℝ≥0∞}
    (hmk : Measurable fun q : ℝ × envSpace d => mk q.1 q.2) (hmk1 : ∀ t ω, 1 ≤ mk t ω)
    {D : ContMetric d} (hDL : D.IsLength) [ProperSpace D.Space] {ω : envSpace d} (hω : ω ∈ critGood d ξ)
    (hmark : ∀ t : ℝ, mk t ω = Marks.cellMark D (Marks.envPhase ω) ⌈t - Marks.envPhase ω⌉ (-ξ * ω.1 t)) (u : ℝ) :
    (∀ q : Rd d, Real.exp (tClock ξ 0 ω u + 5) ≤ ‖q‖ →
        ENNReal.ofReal (jInt ξ ω (tClock ξ 0 ω u)) ≤ envRM ξ mk ω u * ENNReal.ofReal (D.1 (0, q))) ∧
      (∀ ρ : ℝ, ENNReal.ofReal (jInt ξ ω (tClock ξ 0 ω u)) * envRM ξ mk ω u ≤ ENNReal.ofReal ρ →
        Metric.ball (0 : Rd d) (Real.exp (tClock ξ 0 ω u - 5)) ⊆ Hull.hullClosed D 0 ρ) := by
  have h1 : Measurable fun s : ℝ => ((s, ω) : ℝ × envSpace d) := measurable_id.prodMk measurable_const
  have hMm : Measurable fun s => mk s ω := hmk.comp h1
  have hJ0 : ENNReal.ofReal (jInt ξ ω (tClock ξ 0 ω u)) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (jInt_pos_crit hω _)).ne'
  have hJ := Envelope.ofReal_jInt_eq_lintegral_crit hω (tClock ξ 0 ω u)
  have hW := ofReal_jInt_mul_envRM_crit hξ hω mk u
  exact PB10.envelope_geometry_abstract (ξ := ξ) (Θ := Marks.envPhase ω) (t := tClock ξ 0 ω u)
    (w := fun s => ω.1 s) (M := fun s => mk s ω)
    (J := ENNReal.ofReal (jInt ξ ω (tClock ξ 0 ω u))) (R := envRM ξ mk ω u)
    hd hDL ω.1.continuous hMm (fun s => hmk1 s ω) hmark hJ0 ENNReal.ofReal_ne_top hJ hW

/-- **Proposition 4.4 (b) under `critLaw` for any measurable mark process `mk ≥ 1`**, `c_E = 5`. -/
theorem envelopeGeometryM_of_mark (hd : 2 ≤ d) (hξ : 0 < ξ) {mk : ℝ → envSpace d → ℝ≥0∞}
    (hmk : Measurable fun q : ℝ × envSpace d => mk q.1 q.2) (hmk1 : ∀ t ω, 1 ≤ mk t ω) :
    EnvelopeGeometryStatementM d ξ mk := by
  refine ⟨5, by norm_num, fun D' hD' => ?_⟩
  filter_upwards [hD'.mark_eq, hD'.isLength, hD'.proper,
    (ae_critGood_critLaw (μG := Field.residualLaw d) hξ).2] with ω hm hl hp hg u
  exact envelope_geometry_pathwise_mark hd hξ hmk hmk1 hl hg hm u

variable {D L : DistRd d → ContMetric d}

/-- **Proposition 4.4 at `a = 0` for `critMark`** (step ENV44 of PLAN-CD-ENDGAME; CD l. 617–656), conditional on
M43's probe statement `hMB` (rule D-6: M43 not landed). `hD`, `hL` enter only through `critMark`. -/
theorem envelope_critMark_of (hd : 2 ≤ d) (hξ : 0 < ξ)
    (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D)
    (hL : Covariant.IsCovariantVersion d ξ (Real.sqrt (2 * d)) D L)
    (hMB : MarksBufferedStatementM d ξ (critMark hL hD (Real.sqrt (2 * d)))) :
    EnvelopeStatementM d ξ (critMark hL hD (Real.sqrt (2 * d))) :=
  ⟨envelopeCount_of_marksBuffered hξ hMB,
    envelopeGeometryM_of_mark hd hξ (measurable_critMark hL hD _) fun _ _ => Marks.one_le_markRaw _⟩

end CriticalCase.CD.Radial
