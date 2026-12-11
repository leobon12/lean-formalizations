import PositiveQMetric.S18.Inputs
import PositiveQMetric.S13.Unconditional
import PositiveQMetric.S13.CrossingLaw
import PositiveQMetric.Field.Spectral
import PositiveQMetric.Interfaces.TransferInputs

/-!
# Discharges of SV-18 inputs whose producers have landed

* **Proposition 12.7** (SV-11.14, SV-11.16): `S18LengthMetricInput` holds a.s.
  for every `PreStrong` rule along any LGF-plus-continuous field (the rule's
  length clause, `s18_lengthMetric_ae_of_preStrong`), and for canonical rules
  under XFER-1's transfer of §§11–12 (`s18_lengthMetric_ae_canonical`);
  `S18IntrinsicRationalDensityInput` holds a.s. for canonical rules
  (`s18_intrinsicRationalDensity_ae_canonical`, XFER-1's
  `xfer_ae_localIntrinsicRationalDensity`).
* **Lemma 13.2** (§13.1, S13; SV-13.3 for the middle shell): the lower quantile
  `S18MiddleCrossingQuantileInput` follows from any uniform negative moment of
  the middle-shell crossing in the unit (`middleCrossingQuantile_of_negMoment`,
  Markov), and holds with **no input** for strong rules in their own unit
  `r^{ξQ} e^{ξ h_r(0)}` (`middleCrossingQuantile_strong`, from
  `S13.lemma13_2_base_moments`). For canonical rules in the raw unit
  `c_r e^{ξ h_r(0)}` the moment hypothesis is SV-13.3's canonical crossing
  moment, uniform in the radius.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open Assembly

/-! ## Proposition 12.7 -/

/-- SV-11.14 (Proposition 12.7) through the rule's length clause. -/
theorem s18_lengthMetric_ae_of_preStrong (p : Parameters) {D : Rule p} (hD : PreStrong p D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (g : Ω → Distribution p.d) (hg : HigherDimLQGMetric.IsLGFPlusCont g P) :
    ∀ᵐ ω ∂P, S18LengthMetricInput (D (g ω)).toExtMetric :=
  hD.length P g hg

/-- SV-11.14 for canonical rules under the pinned law (XFER-1). -/
theorem s18_lengthMetric_ae_canonical {p : Parameters} (H : Interfaces.XferS11Inputs p)
    {D : Rule p} (hD : Canonical p D) :
    ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d, S18LengthMetricInput (D h).toExtMetric :=
  Interfaces.xfer_ae_isLength H hD

/-- SV-11.16 for canonical rules under the pinned law (XFER-1). -/
theorem s18_intrinsicRationalDensity_ae_canonical {p : Parameters}
    (H : Interfaces.XferS11Inputs p) {D : Rule p} (hD : Canonical p D) :
    ∀ᵐ h ∂HigherDimLQGMetric.normLGFLaw p.d,
      S18IntrinsicRationalDensityInput (D h).toExtMetric :=
  Interfaces.xfer_ae_localIntrinsicRationalDensity H hD

/-! ## Lemma 13.2: the middle-shell crossing quantile -/

theorem mem_lsph_of_cubicalRadius {d : ℕ} {x z : Space d} {r : ℝ} (hr : 0 < r)
    (h : cubicalRadius (x - z) = r) : x ∈ HigherDimLQGMetric.DGZ.lsph z r := by
  rw [← S13.level_linfDist_eq_lsph z hr]
  exact h

/-- The literal crossing of S13 bounds every middle-shell pair. -/
theorem middleShell_of_cross {d : ℕ} (A : ExtMetric (Space d)) {R m : ℝ} (hR : 0 < R)
    (h : ENNReal.ofReal m ≤ S13.cross A 0 R (2 * R)) : MiddleShellLowerCrossing A 0 R m := by
  intro x y hx hy
  refine h.trans ?_
  unfold S13.cross
  exact (iInf₂_le x (mem_lsph_of_cubicalRadius hR hx)).trans
    (iInf₂_le y (mem_lsph_of_cubicalRadius (by positivity) hy))

/-- SV-18.6's crossing quantile from a negative moment of the middle-shell
crossing in the unit, uniform in the radius (Markov). -/
theorem middleCrossingQuantile_of_negMoment {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A : Ω → ExtMetric (Space d)) (s : ℝ → Space d → Ω → ℝ)
    {κq : ℝ} (hκq : 0 < κq) {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (hmeas : ∀ R : ℝ, 0 < R → AEMeasurable
      (fun ω => (ENNReal.ofReal (s R 0 ω) / S13.cross (A ω) 0 R (2 * R)) ^ κq) P)
    (hmom : ∀ R : ℝ, 0 < R →
      ∫⁻ ω, (ENNReal.ofReal (s R 0 ω) / S13.cross (A ω) 0 R (2 * R)) ^ κq ∂P ≤ K) :
    S18MiddleCrossingQuantileInput P A s := by
  intro q hq
  set k : ℝ := K.toReal with hk
  have hk0 : 0 ≤ k := ENNReal.toReal_nonneg
  set t : ℝ := q / 8 / (k + 1) with ht
  have htpos : 0 < t := by positivity
  set aH : ℝ := t ^ (1 / κq) with haH
  have haHpos : 0 < aH := Real.rpow_pos_of_pos htpos _
  have haHpow : aH ^ κq = t := by
    rw [haH, ← Real.rpow_mul htpos.le, one_div_mul_cancel hκq.ne', Real.rpow_one]
  refine ⟨aH, haHpos, fun R hR => ?_⟩
  set f : Ω → ℝ≥0∞ := fun ω =>
    (ENNReal.ofReal (s R 0 ω) / S13.cross (A ω) 0 R (2 * R)) ^ κq with hf
  set T : ℝ≥0∞ := ENNReal.ofReal (aH⁻¹ ^ κq) with hT
  have hsub : {ω | ¬ MiddleShellLowerCrossing (A ω) 0 R (aH * s R 0 ω)} ⊆ {ω | T ≤ f ω} := by
    intro ω hω
    simp only [mem_ofPred_eq] at hω ⊢
    have hlt : S13.cross (A ω) 0 R (2 * R) < ENNReal.ofReal (aH * s R 0 ω) := by
      by_contra hle
      exact hω (middleShell_of_cross (A ω) hR (not_lt.mp hle))
    have hne_top : S13.cross (A ω) 0 R (2 * R) ≠ ⊤ := ne_top_of_lt hlt
    have hspos : 0 < s R 0 ω := by
      by_contra hs
      have h0 : ENNReal.ofReal (aH * s R 0 ω) = 0 :=
        ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonneg_of_nonpos haHpos.le (not_lt.mp hs))
      rw [h0] at hlt
      exact (ENNReal.not_lt_zero hlt).elim
    have hs_ne : ENNReal.ofReal (s R 0 ω) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hspos
    have hbase : ENNReal.ofReal aH⁻¹ ≤
        ENNReal.ofReal (s R 0 ω) / S13.cross (A ω) 0 R (2 * R) := by
      rw [ENNReal.le_div_iff_mul_le (Or.inr hs_ne) (Or.inl hne_top)]
      calc ENNReal.ofReal aH⁻¹ * S13.cross (A ω) 0 R (2 * R)
          ≤ ENNReal.ofReal aH⁻¹ * ENNReal.ofReal (aH * s R 0 ω) := by gcongr
        _ = ENNReal.ofReal (s R 0 ω) := by
          rw [← ENNReal.ofReal_mul (inv_pos.mpr haHpos).le, ← mul_assoc,
            inv_mul_cancel₀ haHpos.ne', one_mul]
    calc T = ENNReal.ofReal aH⁻¹ ^ κq := by
          rw [hT, ENNReal.ofReal_rpow_of_nonneg (inv_pos.mpr haHpos).le hκq.le]
      _ ≤ f ω := ENNReal.rpow_le_rpow hbase hκq.le
  have hmarkov : T * P {ω | T ≤ f ω} ≤ K :=
    (mul_meas_ge_le_lintegral₀ (hmeas R hR) T).trans (hmom R hR)
  have hTt : ENNReal.ofReal t * T = 1 := by
    rw [hT, ← ENNReal.ofReal_mul htpos.le, Real.inv_rpow haHpos.le, haHpow,
      mul_inv_cancel₀ htpos.ne', ENNReal.ofReal_one]
  have hKk : K ≤ ENNReal.ofReal (k + 1) := by
    rw [hk, ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_toReal hK]
    exact le_self_add
  calc P {ω | ¬ MiddleShellLowerCrossing (A ω) 0 R (aH * s R 0 ω)}
      ≤ P {ω | T ≤ f ω} := measure_mono hsub
    _ = ENNReal.ofReal t * (T * P {ω | T ≤ f ω}) := by rw [← mul_assoc, hTt, one_mul]
    _ ≤ ENNReal.ofReal t * K := by gcongr
    _ ≤ ENNReal.ofReal t * ENNReal.ofReal (k + 1) := by gcongr
    _ = ENNReal.ofReal (q / 8) := by
        rw [← ENNReal.ofReal_mul htpos.le, ht, div_mul_cancel₀ _ (by positivity)]

/-- **SV-18.6's crossing quantile for strong rules, with no input**: Lemma 13.2's
base inverse crossing moments (`S13.lemma13_2_base_moments`, any probability
space carrying a normalized field) at the shell `(R, 2R)`, in the strong unit
`R^{ξQ} e^{ξ h_R(0)}`. -/
theorem middleCrossingQuantile_strong (p : Parameters) (D : Rule p) (hD : PreStrong p D)
    {Q : ℝ} (hQ : 0 < Q) (hc : S13.StrongCovarianceAt p Q D)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Distribution p.d) (hh : HigherDimLQGMetric.IsNormalizedLGF h P) :
    S18MiddleCrossingQuantileInput P (fun ω => (D (h ω)).toExtMetric)
      (fun r z ω => r ^ (p.ξ.1 * Q) * Real.exp (p.ξ.1 * HigherDimLQGMetric.sphereAvg (h ω) r z)) := by
  obtain ⟨C, hC, hbd⟩ := S13.lemma13_2_base_moments p D hD hQ hc (standardNoiseKernel p.d)
    one_pos one_lt_two P h hh 1 one_pos
  refine middleCrossingQuantile_of_negMoment P _ _ one_pos hC.ne ?_ ?_
  · intro R hR
    have hm : Measurable (fun g : Distribution p.d =>
        (ENNReal.ofReal (R ^ (p.ξ.1 * Q) * Real.exp (p.ξ.1 *
          HigherDimLQGMetric.sphereAvg g R 0)) /
          S13.cross (D g).toExtMetric 0 R (2 * R)) ^ (1 : ℝ)) := by
      refine (Measurable.div (ENNReal.measurable_ofReal.comp ?_)
        (S13.measurable_cross_rule p D hD.borel 0 _ _)).pow_const _
      exact measurable_const.mul (Real.measurable_exp.comp
        (measurable_const.mul (HigherDimLQGMetric.measurable_sphereAvg_left R 0)))
    exact (hm.comp hh.1.measurable).aemeasurable
  · intro R hR
    have := hbd ⟨R, hR⟩ 0
    simpa [S13.crossingUnit, one_mul] using this

/-! ## Proposition 13.10 (I09): output events as sets of fields -/

/-- Field determination turns events of the metrics and the field into sets of
fields, almost surely: if `D ω = Dg (h ω)` and `E ω = Eg (h ω)` a.s., then an
event `Φ(D ω, E ω, h ω)` agrees a.s. with `h ω ∈ {g : Φ(Dg g, Eg g, g)}`. This
is how SV-18.19's completed output events become the sets `A ⊆ Distribution d`
of `S18AssemblyData`. -/
theorem s18_event_ae_iff_of_fieldDetermined {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (h : Ω → Distribution d) (D E : Ω → ExtMetric (Space d))
    (Dg Eg : Distribution d → ExtMetric (Space d))
    (hD : ∀ᵐ ω ∂P, D ω = Dg (h ω)) (hE : ∀ᵐ ω ∂P, E ω = Eg (h ω))
    (Φ : ExtMetric (Space d) → ExtMetric (Space d) → Distribution d → Prop) :
    ∀ᵐ ω ∂P, (Φ (D ω) (E ω) (h ω) ↔ h ω ∈ {g | Φ (Dg g) (Eg g) g}) := by
  filter_upwards [hD, hE] with ω h1 h2
  rw [h1, h2]

/-- **Proposition 13.10 (interface I09) for SV-18.19's events.** For a coupled
joint LFPP limit, the Borel rule of `FieldDeterminationStatement` (I09's
`i09_holds`) represents every event of the limit metric and the field as a set
of fields, a.s. -/
theorem s18_events_fieldDetermined (p : Parameters) (hFD : FieldDeterminationStatement p)
    (ε : ℕ → Scale) (C : Coupling p) (hC : IsCoupledLimit p ε C) :
    ∃ D : Rule p, BorelRule D ∧
      ∀ Φ : ExtMetric (Space p.d) → Distribution p.d → Prop,
        ∀ᵐ ω ∂C.P, (Φ (C.metric ω).toExtMetric (C.field ω) ↔
          C.field ω ∈ {g | Φ (D g).toExtMetric g}) := by
  obtain ⟨D, hB, hae⟩ := hFD ε C hC
  refine ⟨D, hB, fun Φ => ?_⟩
  filter_upwards [hae] with ω hω
  rw [← hω]

end PositiveQMetric

#print axioms PositiveQMetric.s18_lengthMetric_ae_of_preStrong
#print axioms PositiveQMetric.s18_lengthMetric_ae_canonical
#print axioms PositiveQMetric.s18_intrinsicRationalDensity_ae_canonical
#print axioms PositiveQMetric.middleShell_of_cross
#print axioms PositiveQMetric.middleCrossingQuantile_of_negMoment
#print axioms PositiveQMetric.middleCrossingQuantile_strong
#print axioms PositiveQMetric.s18_event_ae_iff_of_fieldDetermined
#print axioms PositiveQMetric.s18_events_fieldDetermined
