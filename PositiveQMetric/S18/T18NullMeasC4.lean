import PositiveQMetric.S18.PathInsertFieldDC4
import PositiveQMetric.S18.T18D1R4Meas
import PositiveQMetric.S18.T18WorkR4
import PositiveQMetric.S18.AssemblyMeasurable

/-!
# F4-NullMeas: null-measurability of the shifted crossing event and of the certificates

Field 4's repaired record `S18PairPredecessorDataRPdC4` (R6-F4Record, ruling Q44) left one named
hypothesis, `S18ShiftedCrossingNullMeas p`, and one additive record field, `hCertM`. This file
discharges both.

* **The crossing event is Borel** (`s18_measurableSet_middleShellLowerCrossing`). For any Borel
  rule `D`, any measurable field map `Φ` and any measurable charge `m`, the event
  `{g | MiddleShellLowerCrossing (D (Φ g)).toExtMetric z r (m g)}` is a Borel set. The crossing
  clause is `ofReal (m g) ≤ ⨅ (x, y) ∈ S_r × S_{2r}, D_{Φ g}(x, y)`, where `S_ρ` is the cubical
  sphere `{ρ(· − z) = ρ}` (`s18_middleShellLowerCrossing_iff`). The pair of spheres is compact
  (`s18_isCompact_shellPairs`). Evaluation is jointly lower semicontinuous on `LSCMetric × (X × X)`
  (Lemma A.4, `s18_lowerSemicontinuous_eval`). So the infimum over the compact pair is lower
  semicontinuous in the metric (`Appendix.lowerSemicontinuous_iInf_compact_parameter`), hence
  Borel (`s18_lowerSemicontinuous_shellCrossInf`). Composing with the Borel rule and the field map
  gives the event.
* **`s18ShiftedCrossingNullMeas_holds`**: the named hypothesis, with `Φ g = g − F`
  (`measurable_addFun_left`). Neither `Canonical` nor anything beyond `PreStrong.borel` is used,
  and the event is Borel, not just null-measurable.
* **`t18Cert_nullMeasurable`**: the record field `hCertM`, from D1-R4's
  `t18d1r4_nullMeasurable_event` for data satisfying `Admissible` and `T18D1R4ArmAdm`
  (T18-WL's good fields `t18wl_rule_good` give the a.s. continuity of the recentred metrics). The
  canonical form `t18Cert_nullMeasurable_canonical` takes the field theorem's own binder
  `I13CanonicalBoundedBallsInput p`. `t18ElR4_measurableSet` covers `Admissible.hEl` for the
  binding R-El instantiation.
* **`s18_asm5PairPredecessorField_of_pathMenusPdC4N`**: the field theorem with `hmeas` removed.
-/

set_option autoImplicit false

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-! ## The pair of boundary spheres of the middle shell -/

/-- The pairs `(x, y)` on the inner and outer boundary spheres of the middle shell of `(z, r)`. -/
def s18ShellPairs {d : ℕ} (z : Space d) (r : ℝ) : Set (Space d × Space d) :=
  {xy | cubicalRadius (xy.1 - z) = r ∧ cubicalRadius (xy.2 - z) = 2 * r}

/-- A cubical sphere is compact (empty for `r < 0`). -/
theorem s18_isCompact_cubicalSphere {d : ℕ} (z : Space d) (r : ℝ) :
    IsCompact {x : Space d | cubicalRadius (x - z) = r} := by
  have hc : Continuous fun x : Space d => cubicalRadius (x - z) :=
    continuous_cubicalRadius.comp (continuous_id.sub continuous_const)
  refine (isCompact_cappedConstraint z |r|).of_isClosed_subset
    (isClosed_eq hc continuous_const) ?_
  intro x hx
  have hx' : cubicalRadius (x - z) = r := hx
  have h0 : 0 ≤ r := by
    rw [← hx']
    exact norm_nonneg _
  rw [abs_of_nonneg h0]
  show r / 4 ≤ cubicalRadius (x - z) ∧ cubicalRadius (x - z) ≤ 4 * r
  rw [hx']
  constructor <;> linarith

/-- The pair of boundary spheres is compact. -/
theorem s18_isCompact_shellPairs {d : ℕ} (z : Space d) (r : ℝ) :
    IsCompact (s18ShellPairs z r) := by
  have e : s18ShellPairs z r =
      {x : Space d | cubicalRadius (x - z) = r} ×ˢ {y : Space d | cubicalRadius (y - z) = 2 * r} :=
    rfl
  rw [e]
  exact (s18_isCompact_cubicalSphere z r).prod (s18_isCompact_cubicalSphere z (2 * r))

/-! ## The least distance across the middle shell -/

/-- The least `M`-distance between the inner and the outer boundary sphere of the middle shell
of `(z, r)`. -/
def s18ShellCrossInf {d : ℕ} (z : Space d) (r : ℝ) (M : LSCMetric (Space d)) : ℝ≥0∞ :=
  ⨅ t : s18ShellPairs z r, M.toExtMetric (t : Space d × Space d)

/-- **The least distance across the shell is lower semicontinuous in the metric** (A.4's joint
lower semicontinuity of evaluation, infimum over a compact parameter set). -/
theorem s18_lowerSemicontinuous_shellCrossInf {d : ℕ} (z : Space d) (r : ℝ) :
    LowerSemicontinuous (s18ShellCrossInf (d := d) z r) := by
  have : CompactSpace (s18ShellPairs z r) :=
    isCompact_iff_compactSpace.mp (s18_isCompact_shellPairs z r)
  exact Appendix.lowerSemicontinuous_iInf_compact_parameter
    (f := fun q : LSCMetric (Space d) × s18ShellPairs z r =>
      q.1.toExtMetric (q.2 : Space d × Space d))
    ((s18_lowerSemicontinuous_eval d).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))

/-- The least distance across the shell is Borel in the metric. -/
theorem s18_measurable_shellCrossInf {d : ℕ} (z : Space d) (r : ℝ) :
    Measurable (s18ShellCrossInf (d := d) z r) :=
  (s18_lowerSemicontinuous_shellCrossInf z r).measurable

/-- **The lower crossing clause is a bound on the least distance across the shell.** -/
theorem s18_middleShellLowerCrossing_iff {d : ℕ} (M : LSCMetric (Space d)) (z : Space d)
    (r m : ℝ) :
    MiddleShellLowerCrossing M.toExtMetric z r m ↔ ENNReal.ofReal m ≤ s18ShellCrossInf z r M := by
  unfold MiddleShellLowerCrossing s18ShellCrossInf
  constructor
  · intro h
    exact le_iInf fun t => h t.1.1 t.1.2 t.2.1 t.2.2
  · intro h x y hx hy
    exact h.trans (iInf_le (fun t : s18ShellPairs z r => M.toExtMetric (t : Space d × Space d))
      ⟨(x, y), hx, hy⟩)

/-! ## The crossing event is Borel -/

/-- **The crossing event is Borel** for a Borel rule, a measurable field map and a measurable
charge. -/
theorem s18_measurableSet_middleShellLowerCrossing {p : Parameters} {D : Rule p}
    (hD : BorelRule D) {Φ : Distribution p.d → Distribution p.d} (hΦ : Measurable Φ)
    (z : Space p.d) (r : ℝ) {m : Distribution p.d → ℝ} (hm : Measurable m) :
    MeasurableSet {g | MiddleShellLowerCrossing (D (Φ g)).toExtMetric z r (m g)} := by
  have hI : Measurable fun g => s18ShellCrossInf z r (D (Φ g)) :=
    (s18_measurable_shellCrossInf z r).comp ((s18_measurable_rule hD).comp hΦ)
  have hm' : Measurable fun g => ENNReal.ofReal (m g) := ENNReal.measurable_ofReal.comp hm
  have heq : {g | MiddleShellLowerCrossing (D (Φ g)).toExtMetric z r (m g)} =
      {g | ENNReal.ofReal (m g) ≤ s18ShellCrossInf z r (D (Φ g))} := by
    ext g
    exact s18_middleShellLowerCrossing_iff _ z r _
  rw [heq]
  exact measurableSet_le hm' hI

/-- The shifted crossing event (the field `g − F`) is Borel for every Borel rule. -/
theorem s18_measurableSet_shiftedCrossing {p : Parameters} {D : Rule p} (hD : BorelRule D)
    (F : C(Space p.d, ℝ)) (z : Space p.d) (r : ℝ) {m : Distribution p.d → ℝ}
    (hm : Measurable m) :
    MeasurableSet {g | MiddleShellLowerCrossing (D (addFun g (-F))).toExtMetric z r (m g)} :=
  s18_measurableSet_middleShellLowerCrossing hD (measurable_addFun_left (-F)) z r hm

/-- **F4-NullMeas, target 1: the named hypothesis of the field theorem holds**
(`S18ShiftedCrossingNullMeas`, `S18/PathInsertFieldDC4.lean`). -/
theorem s18ShiftedCrossingNullMeas_holds (p : Parameters) : S18ShiftedCrossingNullMeas p :=
  fun _ _ hDpre F z r _ hm =>
    (s18_measurableSet_shiftedCrossing hDpre.borel F z r hm).nullMeasurableSet

/-! ## The certificates (`hCertM`) -/

/-- **F4-NullMeas, target 2: the record field `hCertM`** for label data satisfying T18-WL's
`Admissible` and D1-R4's `T18D1R4ArmAdm` (compact arm constraint, Borel ends), for `PreStrong`
rules with a.s. bounded balls (D1-R4's `t18d1r4_nullMeasurable_event` on T18-WL's good fields). -/
theorem t18Cert_nullMeasurable (p : Parameters) {D E : Rule p} (hDpre : PreStrong p D)
    (hEpre : PreStrong p E) (hBD : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (D h).toExtMetric)
    (hBE : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (E h).toExtMetric) {Lab : Type}
    (zR : Lab → Space p.d) (radR : Lab → ℝ) (Θ : Lab → T18PDc3bArmData p.d)
    (hΘ : ∀ i, (Θ i).base.Admissible) (hΘa : ∀ i, T18D1R4ArmAdm (Θ i)) :
    ∀ i, NullMeasurableSet (t18Cert D E zR radR Θ i) (i11Law p) := by
  obtain ⟨GD, hGD, hvD, -⟩ := t18wl_rule_good p D hDpre hBD
  obtain ⟨GE, hGE, hvE, -⟩ := t18wl_rule_good p E hEpre hBE
  intro i
  exact t18d1r4_nullMeasurable_event p D E hDpre.borel hEpre.borel (fun h => GD h ∧ GE h)
    (hGD.and hGE) (radR i) (zR i) (fun h hh => hvD h hh.1 _ _) (fun h hh => hvE h hh.2 _ _)
    (Θ i) (hΘ i) (hΘa i)

/-- `hCertM` for canonical `PreStrong` rules, from the field theorem's binder
`I13CanonicalBoundedBallsInput p`. -/
theorem t18Cert_nullMeasurable_canonical (p : Parameters) (hB : I13CanonicalBoundedBallsInput p)
    {D E : Rule p} (hD : Canonical p D) (hDpre : PreStrong p D) (hE : Canonical p E)
    (hEpre : PreStrong p E) {Lab : Type} (zR : Lab → Space p.d) (radR : Lab → ℝ)
    (Θ : Lab → T18PDc3bArmData p.d) (hΘ : ∀ i, (Θ i).base.Admissible)
    (hΘa : ∀ i, T18D1R4ArmAdm (Θ i)) :
    ∀ i, NullMeasurableSet (t18Cert D E zR radR Θ i) (i11Law p) :=
  t18Cert_nullMeasurable p hDpre hEpre (hB D hD) (hB E hE) zR radR Θ hΘ hΘa

/-- R-El (`(Θ i).base.El := t18ElR4 Hm αm βm`, `0 < βm`) is Borel, the `hEl` clause of
`Admissible`. -/
theorem t18ElR4_measurableSet {d : ℕ} (H α β : ℝ) (hβ : 0 < β) :
    MeasurableSet (t18ElR4 H α β : Set (S17.ArmCode (Space d) × S17.ArmCode (Space d))) :=
  (t18ElR4_isClosed H α β hβ).measurableSet

/-! ## The field theorem without the named hypothesis -/

open Classical in
/-- **Field 4 from the record with R-D4, `hmeas` discharged**: the binders of
`s18_asm5PairPredecessorField_of_pathMenusPdC4` without `hmeas`. -/
theorem s18_asm5PairPredecessorField_of_pathMenusPdC4N (p : Parameters)
    (hB : I13CanonicalBoundedBallsInput p) (hcor : S18PairCor139Input p)
    (pt₁ pt₂ : Rule p → (ℝ → ℝ) → ℝ → (Fin p.d → ℚ) → Space p.d)
    (U₁ U₂ : Rule p → (ℝ → ℝ) → ℝ → Set (Space p.d))
    (hmenu : ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
      ∀ c : ℝ → ℝ, (∀ r, 0 ≤ c r) → I11RescalingProfile p E c →
      S08CollarGeodesicMenuInput p D c (pt₁ D c) (pt₂ D c) (U₁ D c) (U₂ D c))
    (hdata : ∀ D E : Rule p, Canonical p D → PreStrong p D → Canonical p E → PreStrong p E →
      ∀ c : ℝ → ℝ, (∀ r, 0 ≤ c r) → I11RescalingProfile p E c →
      ∀ p₀ A₀ : ℝ, 0 < p₀ → 0 < A₀ →
      ∃ AUp pUp ARev pRev : ℝ, A₀ ≤ AUp ∧ 0 < pUp ∧ pUp ≤ p₀ ∧ A₀ ≤ ARev ∧ 0 < pRev ∧
        pRev ≤ p₀ ∧ ∀ (Wm₁ Wm₂ : ℝ → Finset (Fin p.d → ℚ)) (Cm K₀ δ₀ : ℝ),
          S18MenuOutputG p D c AUp pUp (pt₁ D c) (pt₂ D c) (U₁ D c) (U₂ D c) Wm₁ Wm₂ Cm K₀ δ₀ →
          ∀ b₂ : ℝ, (i11Upper p D E)⁻¹ < b₂ → i11Upper p E D / 2 ≤ b₂ → b₂ < i11Upper p E D →
          S18PairPredecessorDataRPdC4 p D E c AUp pUp ARev pRev (pt₁ D c) (pt₂ D c) (U₁ D c)
            (U₂ D c) Wm₁ Wm₂ Cm K₀ δ₀ b₂) :
    S01.ASM5PairPredecessorField p :=
  s18_asm5PairPredecessorField_of_pathMenusPdC4 p (s18ShiftedCrossingNullMeas_holds p) hB hcor
    pt₁ pt₂ U₁ U₂ hmenu hdata

end PositiveQMetric

#print axioms PositiveQMetric.s18_isCompact_cubicalSphere
#print axioms PositiveQMetric.s18_isCompact_shellPairs
#print axioms PositiveQMetric.s18_lowerSemicontinuous_shellCrossInf
#print axioms PositiveQMetric.s18_measurable_shellCrossInf
#print axioms PositiveQMetric.s18_middleShellLowerCrossing_iff
#print axioms PositiveQMetric.s18_measurableSet_middleShellLowerCrossing
#print axioms PositiveQMetric.s18_measurableSet_shiftedCrossing
#print axioms PositiveQMetric.s18ShiftedCrossingNullMeas_holds
#print axioms PositiveQMetric.t18Cert_nullMeasurable
#print axioms PositiveQMetric.t18Cert_nullMeasurable_canonical
#print axioms PositiveQMetric.t18ElR4_measurableSet
#print axioms PositiveQMetric.s18_asm5PairPredecessorField_of_pathMenusPdC4N
