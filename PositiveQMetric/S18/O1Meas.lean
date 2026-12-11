import PositiveQMetric.S18.O1MeasChart

/-!
# O1-Meas: measurability of Lemma 13.28's certificate events through countable certificate codes

The certified set `o1slackGood … Λ κ` (`S18/O1CertSSplit3.lean`) is an existential over arbitrary templates and
arbitrary `S17.WallCertificate`s (arbitrary sets, arbitrary coordinate functions). The paper never bounds such a
set: Lemma 13.27 "makes no assertion about measurability of the existential set of all finite certificates"
(AUD-SPLIT2, N1). The route is the paper's: countably many certificate codes (4157–4158, Lemma 13.26).

* `S18/O1MeasRelax.lean` — monotonicity, the strict relaxation `G⁺`, the equivalence of the inputs with `G⁺`, the
  abstract coding step, and null-measurability off a countable set of every anti-diagonal line.
* `S18/O1MeasLower.lean` — certified set = ⋃ over admissible pairs of fixed-certificate events
  (`o1meas_good_iff`); soundness of codes (`o1meas_fixed_sound`); fixed event = pinning ∩ lower ∩ upper
  (`o1meas_fixed_eq`); the **lower half** (comparison, three lower tests) is null-measurable
  (`o1meas_lower_nullMeasurable`).
* `S18/O1MeasRoute.lean`, `S18/O1MeasUpper.lean` — the **three actual routes** are null-measurable
  (`o1meas_routesEv_nullMeasurable`: attainment on compact constraints, compact exhaustion of open ones);
  upper = routes ∩ rest (`o1meas_upper_eq`).
* `S18/O1MeasChart.lean` — the **two gate charts** are null-measurable (`o1meas_chartsEv_nullMeasurable`: refined
  arclength codes, code forms of the charts, Borel code relations, co-analytic "for all codes"); rest = charts ∩
  insertion (`o1meas_rest_eq`).
* this file — the fixed event of a regular code is null-measurable as soon as its **insertion** event (insertion
  for some contact set containing the eligible contacts, continuous coordinate map of the recentred `D`) is
  (`o1meas_fixed_nullMeasurable`); the coding input `O1MeasCodedInput` (one named hypothesis); the main theorem
  `o1meas_certEvent_nullMeasurable`.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric S17

/-! ## §1. The fixed-certificate event of a regular code -/

/-- **Regular codes**: the deterministic regularity under which the lower half, the routes and the charts are
measurable (compact cut neighbourhoods, Borel cut contact locations and anchors, open network buffer, open
`upperTube ∩ U`, Borel holes, compact cut chart data). -/
structure O1MeasReg {d : ℕ} (cert : S17.WallCertificate (Space d)) : Prop where
  lower : O1MeasLowerReg cert
  route : O1MeasRouteReg cert
  chart : O1MeasChartReg cert

/-- **The fixed-certificate event of a regular code is null-measurable once its insertion event is** (the lower
half, the routes and the charts are proved; `PreStrong` rules, `E` with almost surely bounded balls). -/
theorem o1meas_fixed_nullMeasurable (p : Parameters) (D E : Rule p) (hDpre : PreStrong p D)
    (hEpre : PreStrong p E) (hEB : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (E h).toExtMetric)
    (c : ℝ → ℝ) (c₁ : ℝ) (v : ℤ → Space p.d) (σ j : ℤ) (z : Space p.d)
    (τ : T18C7Consts × (T18O1Template p.d × Set (Space p.d))) (cert : S17.WallCertificate (Space p.d))
    (hreg : O1MeasReg cert)
    (hins : NullMeasurableSet (o1measIns p D E c c₁ v σ j z τ cert) (i11Law p)) :
    NullMeasurableSet (o1measFixed p D E c c₁ v σ j z τ cert) (i11Law p) := by
  rw [o1meas_fixed_eq, o1meas_upper_eq, o1meas_rest_eq]
  have hpin : NullMeasurableSet {_h : Distribution p.d |
      O1MeasPin (o1certPlaceC7S p.ξ.1 c c₁ τ (z + v (j + σ)) ((64 : ℝ) ^ (j + σ))) cert} (i11Law p) :=
    (MeasurableSet.const _).nullMeasurableSet
  exact (hpin.inter (o1meas_lower_nullMeasurable p D E hDpre.borel hEpre.borel v σ j z cert hreg.lower)).inter
    ((o1meas_routesEv_nullMeasurable p E hEpre hEB v σ j z cert hreg.route).inter
      ((o1meas_chartsEv_nullMeasurable p E hEpre hEB v σ j z cert hreg.chart).inter hins))

/-! ## §2. The coding input -/

/-- **The coding input at `(j, z, σ)`** (named hypothesis; AUD-SPLIT2 N1, paper 4157–4158 and Lemma 13.26):
a countable family of template–certificate pairs `(τc k, certc k)` with parameters `(Λc k, κc k)` such that
* (codes) every pair is metric-free admissible at its parameters, and every certificate is regular;
* (insertion) for every code, the insertion event — the insertion clause for some contact set containing the
  eligible contacts, with a continuous coordinate map for the recentred `D` — is null-measurable;
* (completeness) almost surely, whenever the realization is certified at `(Λ₁, κ₁)`, it is certified by a code with
  strictly better parameters than any given strictly weaker `(Λ₂, κ₂)` (`Λ₁ < Λ₂`, `κ₂ < κ₁`): the approximation
  uses only part of the slack and of the bound. -/
def O1MeasCodedInput (p : Parameters) (D E : Rule p) (c : ℝ → ℝ) (c₁ : ℝ) (K₀ : T18C7Consts)
    (v : ℤ → Space p.d) (σ j : ℤ) (z : Space p.d) : Prop :=
  ∃ (ι : Type) (_ : Countable ι) (τc : ι → T18C7Consts × (T18O1Template p.d × Set (Space p.d)))
    (certc : ι → S17.WallCertificate (Space p.d)) (Λc κc : ι → ℝ),
    (∀ k, O1MeasAdm p K₀ ((64 : ℝ) ^ (j + σ)) (Λc k) (κc k) (τc k) (certc k) ∧ O1MeasReg (certc k)) ∧
    (∀ k, NullMeasurableSet (o1measIns p D E c c₁ v σ j z (τc k) (certc k)) (i11Law p)) ∧
    ∀ᵐ h ∂(i11Law p), ∀ Λ₁ Λ₂ κ₁ κ₂ : ℝ, Λ₁ < Λ₂ → κ₂ < κ₁ →
      h ∈ o1slackGood p D E c c₁ K₀ v σ j z Λ₁ κ₁ →
      ∃ k, Λc k < Λ₂ ∧ κ₂ < κc k ∧ h ∈ o1measFixed p D E c c₁ v σ j z (τc k) (certc k)

/-! ## §3. The main theorem -/

/-- **O1-Meas, main theorem.** For `PreStrong` rules `D`, `E` (`E` with almost surely bounded balls) and the coding
input at `(j, z, σ)`:
1. every strictly relaxed certified set `G⁺(Λ, κ) = ⋃ₙ G(Λ - 1/(n+1), κ + 1/(n+1))` is null-measurable for the law
   of the field, at every `Λ, κ` (it is a.e. the countable union of the codes with strictly better parameters,
   and each code's event is null-measurable: lower half, routes and charts proved, insertion from the input);
2. the certified set `G(Λ', κ')` itself is null-measurable at all but countably many points of every anti-diagonal
   line `s ↦ (Λ - s, κ + s)`.
By `o1meas_uniform_iff` / `o1meas_perReal_iff`, (1) is the measurability that the uniformity (Lemma 13.27's finite
prefix) and the per-realization clause need. -/
theorem o1meas_certEvent_nullMeasurable (p : Parameters) (D E : Rule p) (hDpre : PreStrong p D)
    (hEpre : PreStrong p E) (hEB : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (E h).toExtMetric)
    (c : ℝ → ℝ) (c₁ : ℝ) (K₀ : T18C7Consts) (v : ℤ → Space p.d) (σ j : ℤ) (z : Space p.d)
    (H : O1MeasCodedInput p D E c c₁ K₀ v σ j z) :
    (∀ Λ κ : ℝ, NullMeasurableSet (o1measGoodPlus p D E c c₁ K₀ v σ j z Λ κ) (i11Law p)) ∧
    ∀ Λ κ : ℝ, {s : ℝ | ¬ NullMeasurableSet (o1slackGood p D E c c₁ K₀ v σ j z (Λ - s) (κ + s))
      (i11Law p)}.Countable := by
  obtain ⟨ι, hι, τc, certc, Λc, κc, hadm, hins, hcomp⟩ := H
  have hmeas : ∀ k, NullMeasurableSet (o1measFixed p D E c c₁ v σ j z (τc k) (certc k)) (i11Law p) :=
    fun k => o1meas_fixed_nullMeasurable p D E hDpre hEpre hEB c c₁ v σ j z (τc k) (certc k)
      (hadm k).2 (hins k)
  have hplus : ∀ Λ κ : ℝ, NullMeasurableSet (o1measGoodPlus p D E c c₁ K₀ v σ j z Λ κ) (i11Law p) :=
    fun Λ κ => o1meas_plus_nullMeasurable_codes (o1meas_good_mono p D E c c₁ K₀ v σ j z)
      (fun k => o1measFixed p D E c c₁ v σ j z (τc k) (certc k)) Λc κc hmeas
      (fun k => o1meas_fixed_sound p D E c c₁ K₀ v σ j z (hadm k).1) hcomp Λ κ
  exact ⟨hplus, fun Λ κ => o1meas_good_line_countable p D E c c₁ K₀ v σ j z hplus Λ κ⟩

/-- **The coded union is a null-measurable inner set of the certified set** (the form Lemma 13.27's finite prefix
uses: a.e. equal to `G⁺(Λ, κ) ⊆ G(Λ, κ)`, and containing every strictly stronger certified set). -/
theorem o1meas_coded_inner (p : Parameters) (D E : Rule p) (hDpre : PreStrong p D)
    (hEpre : PreStrong p E) (hEB : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (E h).toExtMetric)
    (c : ℝ → ℝ) (c₁ : ℝ) (K₀ : T18C7Consts) (v : ℤ → Space p.d) (σ j : ℤ) (z : Space p.d)
    (H : O1MeasCodedInput p D E c c₁ K₀ v σ j z) (Λ κ : ℝ) :
    ∃ M : Set (Distribution p.d), NullMeasurableSet M (i11Law p) ∧
      M ⊆ o1slackGood p D E c c₁ K₀ v σ j z Λ κ ∧
      ∀ Λ' κ', Λ' < Λ → κ < κ' → o1slackGood p D E c c₁ K₀ v σ j z Λ' κ' ⊆ M :=
  ⟨o1measGoodPlus p D E c c₁ K₀ v σ j z Λ κ,
    (o1meas_certEvent_nullMeasurable p D E hDpre hEpre hEB c c₁ K₀ v σ j z H).1 Λ κ,
    o1meas_goodPlus_subset p D E c c₁ K₀ v σ j z Λ κ,
    fun _ _ hΛ hκ => o1meas_subset_goodPlus p D E c c₁ K₀ v σ j z hΛ hκ⟩

end PositiveQMetric

#print axioms PositiveQMetric.o1meas_fixed_nullMeasurable
#print axioms PositiveQMetric.o1meas_certEvent_nullMeasurable
#print axioms PositiveQMetric.o1meas_coded_inner
